"""Batched, restartable residue sieve. Each logged residual is rechecked on CPU."""

from sieve import *
import itertools
from math import gcd


@lru_cache(1024)
def roots(q):
    v=[[] for _ in range(q)]
    for b in range(q):
        v[b*b%q].append(b)
    return v


def witness(s,t):
    if not 0<=t<(s+1)//2:
        raise ArithmeticError((s,t))
    n=s*s+4*t+2
    for q in range(3,min(4095,s)+1,2):
        if q<=1023:
            bs=roots(q)[n%q]
        else:
            target=n%q
            bs=(b for b in range(q) if b*b%q==target)
        for b in bs:
            j=(s-b)%q
            if j%2:
                a=s-j
                c=(n-a*a)//q
                v,w=(c+q)//2,(c-q)//2
                if a*a+v*v-w*w!=n or max(abs(a),abs(v),abs(w))>s:
                    raise ArithmeticError(('bad witness',s,t,q))
                return (q,j)
    return None


def limits(start,stop,k):
    return [{"lo":a,"hi":min(stop,a+k)} for a in range(start,stop,k)]


def progress(lo,hi,step):
    a=lo
    while a<hi:
        b=min(hi,a+step)
        yield a,b
        a=b


def run_scan(opt):
    joint=opt.m0*opt.m1
    if not 0.05<=opt.duty<=1:
        raise ValueError("Duty must be in [0.05, 1]")
    dest=Path(opt.log)
    config={'lo':opt.lo,'hi':opt.hi,'cut':opt.cut,'b':opt.b,'m0':opt.m0,'m1':opt.m1}
    at=opt.lo
    written=0
    unfixed=0
    start=time.perf_counter()
    with Device(opt.gpu) as d:
        run=make_plan(d,opt.m0,opt.m1,opt.cut,opt.b)
        config.update(kernel=run.hash)
        if dest.exists():
            with dest.open('r',encoding='ascii') as f:
                if json.loads(next(f))!=config:
                    raise RuntimeError("Search configuration changed")
                for line in f:
                    e=json.loads(line)
                    if e["lo"]!=at or e["hi"]<=at:
                        raise RuntimeError("Discontinuous log")
                    at=e["hi"]
                    written+=len(e["residuals"])
                    unfixed+=sum(r[2] is None for r in e["residuals"])
        else:
            with dest.open('x',encoding='ascii') as f:
                f.write(json.dumps(config,separators=(',',':'))+'\n')
        print('begin',d.name,config,'restart',at,flush=True)
        last=start
        total=0
        dev_time=0.
        with dest.open('a',encoding='ascii',buffering=1) as f:
            while at<opt.hi:
                block_start=at
                report_end=min(opt.hi,at+opt.rows)
                values=[]
                while at<report_end:
                    chunks=(report_end//2+joint*32-1)//(joint*32)
                    max_step=(2**32-1)//(chunks*run.maxrow*run.maxsecond*32)
                    count=min(report_end-at,max_step,4096)
                    if count<1:
                        raise RuntimeError("Row too large")
                    hits,dt=run(at,at+count)
                    dev_time+=dt
                    values.extend(hits)
                    total+=((at+count)**2//4-at**2//4)
                    at+=count
                    if opt.duty<1:
                        time.sleep((1/opt.duty-1)*dt)
                if any(not block_start<=s<at for s,t in values) or len(values)!=len(set(values)):
                    raise ArithmeticError("Invalid enumeration")
                residuals=[(s,t,witness(s,t)) for s,t in values]
                written+=len(residuals)
                extra=[(s,t) for s,t,a in residuals if a is None]
                unfixed+=len(extra)
                line={"lo":block_start,"hi":at,"residuals":residuals}
                f.write(json.dumps(line,separators=(',',':'))+'\n')
                now=time.perf_counter()
                if now>last+24 or extra or at==opt.hi:
                    print(f"through {at:,} | raw cells {total:,} | residuals {written} | unresolved {unfixed} | GPU {dev_time:.2f}s | elapsed {now-start:.2f}s",flush=True)
                    if extra:
                        print("Unresolved",extra[:8],flush=True)
                    last=now
        if unfixed:
            raise RuntimeError("Outstanding residuals")
    print("complete", hashlib.sha256(dest.read_bytes()).hexdigest(),flush=True)


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('lo',type=int)
    a.add_argument('hi',type=int)
    a.add_argument('log')
    a.add_argument('--gpu',default='NVIDIA')
    a.add_argument('--m0',type=int,default=15015)
    a.add_argument('--m1',type=int,default=17)
    a.add_argument('--rows',type=int,default=100000)
    a.add_argument('--cut',type=int,default=251)
    a.add_argument('--b',type=int,default=0)
    a.add_argument('--duty',type=float,default=.30)
    run_scan(a.parse_args())
