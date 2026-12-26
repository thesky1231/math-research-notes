"""Audit the mask constants of both row kernels without using the GPU.

Only the code-generation functions are read. Verify each word via bit
zero and an overlap identity with another word from the same row.
"""
from array import array
from ast import parse, FunctionDef, Module
from math import gcd,isqrt
from pathlib import Path
import sys
import hashlib

if not __debug__:
    raise SystemExit("Run without -O.")
M=15015
W=M
STRIDE=17*M
CAP=2**18
MODULI=[p for p in range(17,252) if all(p%d for d in range(2,isqrt(p)+1))]

def load_code(path,functions):
    body=parse(path.read_text(encoding="utf8")).body
    nodes=[n for n in body if isinstance(n,FunctionDef) and n.name in functions]
    assert len(nodes)==len(functions)
    unit=Module(body=nodes,type_ignores=[])
    env=globals().copy()
    exec(compile(unit,str(path),'exec'),env)
    return [env[n] for n in functions]

def verify(table,p,step,bits,by_n):
    assert len(table)==p*p and table.itemsize*8==bits
    # p is prime. Every square residue has exactly one centered
    # absolute root. Apply the size and parity test to that root.
    roots=[-1]*p
    for r in range((p+1)//2):
        assert roots[r*r%p]==-1
        roots[r*r%p]=r
    low_mask=(1<<(bits-1))-1
    for s in range(p):
        row=table[s*p:(s+1)*p]
        for z,k in enumerate(row):
            n=z if by_n else (s*s+4*z+2)%p
            b=roots[n]
            accept=(b<0 or (b<=min(s,p-1-s) and (b-s)%2==0))
            assert bool(k&1)==accept
            # Overlap recurrence determines every higher bit inductively.
            assert (k>>1)==(row[(z+step)%p]&low_mask)

def main(d):
    rules,source=load_code(d/"sieve.py",['rules','build_source'])
    generate,=load_code(d/"replay_rows.py",['generate'])
    offsets=[]
    size=0
    for p in MODULI[1:]:
        offsets.append(size)
        table=rules(p,STRIDE,False)
        verify(table,p,STRIDE,32,False)
        size+=p*p
    code=source(M,17,MODULI[1:],offsets,1419)
    for p,o in zip(MODULI[1:],offsets):
        assert f"bits &= mask[{o}u + (s%{p}u)*{p}u + (t%{p}u)];" in code
    print("primary",len(MODULI)-1,"primes",size,"32-bit words",hashlib.sha256(code.encode("ascii")).hexdigest())
    arr,code2=generate()
    at=0
    for p in MODULI:
        verify(arr[at:at+p*p],p,4*M,64,True)
        assert f"uint r=s%{p}u; bits &= mask[{at}u+r*{p}u+(r*r+4u*t+2u)%{p}u];" in code2
        at+=p*p
    assert at==len(arr)
    sha=hashlib.sha256(code2.encode("ascii"))
    sha.update(memoryview(arr).cast('B'))
    print("replay",len(MODULI),"primes",at,"64-bit words",sha.hexdigest())

if __name__=="__main__":main(Path(sys.argv[1]))
