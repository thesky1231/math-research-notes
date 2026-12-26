"""Independent replay of all row-sieve survivors with a single wheel.

The first pass uses 32-bit steps of 255255 and masks in the parameter t.
This implementation uses 64-bit steps of 15015 and masks in n itself.
A bit is removed by enumerating modular roots, with no inverse-of-four
formula. Every survivor is checked against the first pass, then verified
by a separate equality of ordinary integers.
"""
from array import array
from pathlib import Path
from math import isqrt
import argparse, hashlib, json, time
from clwrap import Device

W=15015
CAP=65536
HERE=Path(__file__).resolve().parent
MODULI=[q for q in range(17,252) if not any(q%p==0 for p in range(2,isqrt(q)+1))]


def require(ok,msg):
    if not ok:
        raise ArithmeticError(msg)


def generate():
    table=array('Q')
    steps=[]
    for i,q in enumerate(MODULI):
        at=len(table)
        for r in range(q):
            rejected={b*b%q for b in range(q) if ((r-b)%q)%2}
            good=[x not in rejected for x in range(q)]
            # Lifting t by W changes the represented integer by 4W.
            a=4*W%q
            w=sum(int(good[a*j%q])<<j for j in range(q+63))
            row=[None]*q
            for j in range(q):
                row[(a*j)%q]=(w>>j)&((1<<64)-1)
            table.extend(row)
        # Reduce the row index and evaluate n from the reduced s and
        # unrestricted t. All products in the expression fit in 32 bits.
        steps.append(f"  {{ uint r=s%{q}u; bits &= mask[{at}u+r*{q}u+(r*r+4u*t+2u)%{q}u]; }}")
        if i==0:
            steps.append("  if(i==0 && get_global_id(1)==0 && get_global_id(2)==0) {out[1]=s; out[2]=(uint)bits; out[3]=(uint)(bits>>32);}")
        if i in (5,8,11,14,18,22,27,32,40):
            steps.append("  if(bits==0ul) return;")
    src="""
__kernel void replay(
    __global const uint *offset, __global const ushort *residues,
    __global const ulong *mask, __global uint *out, uint start) {
  uint s=start+(uint)get_global_id(1);
  uint row=s%15015u;
  uint i=(uint)get_global_id(0), pos=offset[row]+i;
  if(pos>=offset[row+1])return;
  uint t=residues[pos]+64u*15015u*(uint)get_global_id(2);
  if(2*t+1>s) return;
  ulong bits=~(ulong)0;
  // ROOT_TESTS
  if(!bits) return;
  uint k=atomic_inc((volatile __global uint*)out);
  if(k<65536u) {
    out[k*4+4]=s;
    out[k*4+5]=t;
    out[k*4+6]=(uint)bits;
    out[k*4+7]=(uint)(bits>>32);
  }
}
""".replace("  // ROOT_TESTS","\n".join(steps))
    return table,src


class Replay:
    def __init__(self,dev):
        self.dev=dev
        raw=(HERE/"w15015.bin").read_bytes()
        o=array('I')
        o.frombytes(raw[-(W+1)*4:])
        v=array('H')
        v.frombytes(raw[:-(W+1)*4])
        require(len(v)==13423727 and len(o)==W+1 and o[-1]==len(v),'wheel size')
        self.first=[v[o[i]] for i in range(W)]
        require(max(self.first)<W//2,"first mask exists")
        self.width=128*((max(y-x for x,y in zip(o,o[1:]))+127)//128)
        tab,source=generate()
        self.proof=hashlib.sha256(source.encode("ascii")+tab.tobytes()).hexdigest()
        self.kernel=dev.kernel(source,"replay")
        self.out=dev.buffer((CAP+1)*16)
        self.args=[dev.buffer(o),dev.buffer(v),dev.buffer(tab),self.out]

    def batch(self,a,b):
        require(W<=a<b<=256_000_000,"range")
        chunks=(b//2+64*W-1)//(64*W)
        require(self.width*(b-a)*chunks<2**32,'counter range')
        header=array('I',[0,0,0,0])
        self.dev.access(self.out,header,write=True)
        t0=time.perf_counter()
        self.dev.run(self.kernel,self.args+[a],(self.width,b-a,chunks),(128,1,1))
        dt=time.perf_counter()-t0
        self.dev.access(self.out,header)
        require(header[0]<=CAP and header[1]==a,'counter or marker')
        # Compare one computed mask against direct integer divisions.
        t=self.first[a%W]
        bad={((a-j)**2)%17 for j in range(1,17,2)}
        target=sum(1<<i for i in range(64) if (a*a+2+4*(t+i*W))%17 not in bad)
        require(target==header[2]+(header[3]<<32),'challenge')
        hits=[]
        if header[0]:
            raw=array('I',[0])*(4*header[0]+4)
            self.dev.access(self.out,raw)
            for s,t,l,h in zip(raw[4::4],raw[5::4],raw[6::4],raw[7::4]):
                require(a<=s<b,'unexpected row')
                bits=l+(h<<32)
                while bits:
                    i=(bits&-bits).bit_length()-1
                    u=t+W*i
                    if 4*u+2<=2*s:
                        hits.append((s,u))
                    bits&=bits-1
        return hits,dt


def certify(s,t,q,j):
    n=s*s+4*t+2
    require(s==isqrt(n) and 0<j<q<=s and q%2==j%2==1,'residual data')
    y=s-j
    x=(q*q+n-y*y)//(2*q)
    z=x-q
    require(x*x+y*y-z*z==n and max(abs(x),abs(y),abs(z))<=s,'residual witness')
    return n


def read_rows(paths):
    end=W
    for file in paths:
        with Path(file).open(encoding='ascii') as f:
            info=json.loads(next(f))
            require(info['lo']==end and info['cut']==251 and info['b']==0,'row header')
            for line in f:
                record=json.loads(line)
                require(record['lo']==end and end<record['hi']<=info['hi'],'cover')
                end=record['hi']
                candidates=[]
                for s,t,v in record['residuals']:
                    require(record['lo']<=s<end,'residual range')
                    certify(s,t,*v)
                    candidates.append((s,t))
                require(len(candidates)==len(set(candidates)),'duplicate')
                yield record['lo'],end,sorted(candidates)
            require(end==info['hi'],'incomplete input')
    require(end==256_000_000,'upper endpoint')


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("files",nargs='+')
    ap.add_argument("--gpu",default="NVIDIA")
    ap.add_argument("--duty",type=float,default=.3)
    ap.add_argument("--resume",type=int,default=W)
    ap.add_argument("--end",type=int,default=256_000_000)
    args=ap.parse_args()
    require(0.02<=args.duty<=1,'duty')
    with Device(args.gpu) as dev:
        replay=Replay(dev)
        print("kernel and table",replay.proof,flush=True)
        start=last=time.perf_counter()
        count=0
        digest=hashlib.sha256()
        boundary=args.resume
        total=0.
        for lo,hi,expected in read_rows(args.files):
            if hi<=args.resume: continue
            if lo>=args.end:break
            require(lo==boundary,'restart boundary')
            found=[]
            a=lo
            while a<hi:
                b=min(hi,a+min(4096,125_000_000//(replay.width*(1+hi//(128*W)))))
                rows,dt=replay.batch(a,b)
                total+=dt
                found.extend(rows)
                a=b
                if args.duty<1:
                    time.sleep(dt*(1/args.duty-1))
            found.sort()
            if found!=expected:
                raise ArithmeticError((lo,hi,len(found),len(expected),
                                       sorted(set(found)^set(expected))[:5]))
            for s,t in found:
                digest.update(f"{s},{t}\n".encode("ascii"))
            count+=len(found)
            boundary=hi
            now=time.perf_counter()
            if now-last>=25:
                print(f"through {hi:,} | matched {count:,} | GPU {total:.2f}s | wall {now-start:.2f}s",flush=True)
                last=now
        require(boundary==args.end,'end boundary')
        print(args.resume,boundary,"matched",count,digest.hexdigest(),flush=True)


if __name__=='__main__':
    main()
