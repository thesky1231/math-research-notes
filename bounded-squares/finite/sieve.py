"""An exact modular sieve for bounded three-square exceptions.

The wheel and masks remove only numbers for which a constructive divisor
criterion succeeds. The host independently verifies all residual cases.
All ranges are half-open in floor(sqrt(n)). Uses standard-library ctypes.
"""
from array import array
from functools import lru_cache
from itertools import islice
from pathlib import Path
from math import isqrt, gcd
import argparse
import hashlib
import json
import os
import struct
import sys
import time
from clwrap import Device

HERE=Path(__file__).resolve().parent
CAP=1<<18
WIDTH=128
WORD=32


def primes(n):
    return [p for p in range(3,n+1,2)
            if all(p%d for d in range(3,isqrt(p)+1,2))]


def load_wheel(m, analytic):
    name=f'w{m}'+(f'_{analytic}' if analytic else '')+'.bin'
    buf=(HERE/name).read_bytes()
    offsets=array('I')
    offsets.frombytes(buf[-4*(m+1):])
    values=array('H')
    values.frombytes(buf[:-4*(m+1)])
    if (sys.byteorder!='little' or offsets.itemsize!=4 or values.itemsize!=2 or
        len(values)!=offsets[-1] or offsets[0]!=0 or
        any(j<i for i,j in zip(offsets,offsets[1:]))):
        raise ArithmeticError(name)
    return offsets,values


def rules(m, stride, analytic):
    """For every s and starting t residue store 32 legal bits."""
    data=array('I')
    inv4=pow(4,-1,m)
    scale=stride%m
    for s in range(m):
        if analytic:
            bad={((j*j-s*s-2)*inv4)%m for j in range(1,m//2+1)}
        else:
            bad={((j*j-2*j*s-2)*inv4)%m for j in range(1,m,2)}
        # Also remove all direct modular hits in the analytic variant.
        if analytic:
            bad.update(((j*j-2*j*s-2)*inv4)%m for j in range(1,m,2))
        row=[0]*m
        if gcd(m,scale)==1:
            w=sum(1<<i for i in range(m+31) if (i*scale)%m not in bad)
            for i in range(m):
                row[(i*scale)%m]=(w>>i)&0xffffffff
        else:
            row=[sum(1<<i for i in range(32) if (t+i*scale)%m not in bad)
                 for t in range(m)]
        data.extend(row)
    return data


def build_source(m0,m1,checks,offsets,maxrow):
    # Every work item handles one candidate of wheel 0 and one group of
    # 32 consecutive lifts. It loops over the candidates of wheel 1.
    joint=m0*m1
    body=[]
    for i,p in enumerate(checks):
        offset=offsets[i]
        body.append(f'    bits &= mask[{offset}u + (s%{p}u)*{p}u + (t%{p}u)];')
        if i in (4,7,10,13,16,19,22,25,29,35,43):
            body.append('    if(!bits) continue;')
    src = """
__kernel void filter_rows(
    __global const uint *o0, __global const ushort *b0,
    __global const uint *o1, __global const ushort *b1,
    __global const uint *mask, __global uint *out, uint lo) {
  uint s=lo+(uint)get_global_id(1), end=(s+1u)/2u;
  uint id=(uint)get_global_id(0);
  uint r=s%M0, first=o0[r]+id%WIDTH0;
  if(first>=o0[r+1]) return;
  uint base=b0[first];
  uint a=s%M1, count=o1[a+1];
  uint shift=(id/WIDTH0)*(32u*STRIDE);
  if(shift+base>=end) return;
  for(uint i=o1[a]; i<count; ++i) {
    uint res=b1[i];
    uint crt=((res+M1-base%M1)*INV)%M1;
    uint t=base+crt*M0+shift;
    if(t>=end) continue;
    uint bits=0xffffffffu;
    // PER_DIVISOR
    if(!bits) continue;
    while(bits) {
      uint j=31u-clz(bits);
      bits^=1u<<j;
      uint z=t+STRIDE*j;
      if(z>=end) continue;
      uint k=atomic_inc((volatile __global uint*)out);
      if(k<CAP) {out[2*k+1]=s;out[2*k+2]=z;}
    }
  }
}
"""
    defs={'M0':m0,'M1':m1,'STRIDE':joint,'INV':pow(m0,-1,m1),
          'WIDTH0':maxrow,'CAP':CAP}
    return (''.join(f'#define {k} {v}u\n' for k,v in defs.items())
            +src.replace('    // PER_DIVISOR','\n'.join(body)))


def make_plan(dev, m0, m1, cutoff=251, b=0):
    if b and b<17:
        raise ValueError("The analytic variant requires b>=17")
    o0,v0=load_wheel(m0, 13 if b else 0)
    o1,v1=load_wheel(m1, 17 if b else 0)
    stride=m0*m1
    if gcd(m0,m1)!=1 or max(m0,m1)>65535:
        raise ValueError((m0,m1))
    checks=[p for p in primes(cutoff) if stride%p]
    maxrow=max(c-d for c,d in zip(o0[1:],o0))
    stops=[]
    masks=array('I')
    for q in checks:
        stops.append(len(masks))
        masks.extend(rules(q,stride,q<=b))
    args=[dev.buffer(x) for x in (o0,v0,o1,v1,masks)]
    out=dev.buffer(4*(2*CAP+1))
    args.append(out)
    code=build_source(m0,m1,checks,stops,maxrow)
    kr=dev.kernel(code,"filter_rows")
    def run(lo,hi):
        if not (max(m0,m1,cutoff)<=lo<hi<=2**31-1):
            raise ValueError((lo,hi))
        # t runs from 0 to floor((s-1)/2).
        chunks=(hi//2+32*stride-1)//(32*stride)
        width=((maxrow*chunks+WIDTH-1)//WIDTH)*WIDTH
        # The first buffer word is an unsigned 32-bit atomic counter.
        # Kept below 2^32 even if every output bit survives.
        raw_bound=(hi-lo)*chunks*maxrow*max(c-d for c,d in zip(o1[1:],o1))*32
        if raw_bound >= 2**32:
            raise ValueError('batch too large')
        w=array('I',[0])
        dev.access(out,w,write=True)
        start=time.perf_counter()
        dev.run(kr, args+[lo], (width,hi-lo),(WIDTH,1))
        elapsed=time.perf_counter()-start
        dev.access(out,w)
        if w[0] > CAP:
            raise ValueError(f'output overflow at {lo}..{hi}, use smaller steps')
        raw=array('I',[0])*(2*w[0]+1)
        dev.access(out,raw)
        return sorted(zip(raw[1::2],raw[2::2])),elapsed
    run.maxrow = maxrow
    run.maxsecond = max(c-d for c,d in zip(o1[1:],o1))
    run.hash = hashlib.sha256(code.encode("ascii")).hexdigest()
    return run


def direct_rows(lo,hi,m0,m1,cutoff,b=0):
    """Independent reference for a few full rows via arithmetic progression strikes."""
    divisors=sorted(set(primes(cutoff)) | {q for q in range(3,max(m0,m1)+1,2)
                                         if m0%q==0 or m1%q==0})
    result=[]
    for s in range(lo,hi):
        end=(s+1)//2
        allowed=bytearray(b'\1')*end
        for q in divisors:
            steps=range(1,q,2)
            if b and q<=b and q in primes(b):
                steps=range(q)
            for j in steps:
                if b and j%2==0 and (s-j)%q==0:
                    continue
                t=((s-j)**2-s*s-2)*pow(4,-1,q)%q
                if t<end:
                    allowed[t::q]=bytes((end-t-1)//q+1)
        result.extend((s,i) for i,v in enumerate(allowed) if v)
    return result


def compare(dev, m0, m1, cut, b, lo, count):
    run=make_plan(dev,m0,m1,cut,b)
    found,dt=run(lo,lo+count)
    expected=direct_rows(lo,lo+count,m0,m1,cut,b)
    if found!=expected:
        raise ArithmeticError((len(found),len(expected),list(islice(set(expected)^set(found),5))))
    print(f"Direct comparison at {lo}..{lo+count}, cutoff {cut}, B={b}, {len(found)} survivors, GPU {dt*1e3:.2f} ms",flush=True)


if __name__=='__main__':
    with Device("NVIDIA") as dev:
        print(dev.name,flush=True)
        for b in (0,19):
            compare(dev,15015,17,29,b,4000000,1)
            compare(dev,15015,17,43,b,17431192,1)
        run=make_plan(dev,15015,17)
        for lo,count in [(4000000,256),(16000000,256),(32000000,256),(64000000,256)]:
            a,dt=run(lo,lo+count)
            actual=lo*count//2
            print(lo,count,len(a),round(dt*1e3,3),round(actual/dt/1e9,3),flush=True)
            time.sleep(min(0.2,dt*3))
