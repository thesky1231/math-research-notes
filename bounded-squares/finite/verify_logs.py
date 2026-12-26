"""Check row boundaries and reconstruct square witnesses for stored hits.

This quick check is for the published residuals. Rebuilding the wheel and
running replay_rows.py verifies that the residual list is exhaustive.
"""
import argparse
import hashlib
from math import isqrt
from pathlib import Path
import json


def require(condition,data):
    if not condition:
        raise ArithmeticError(data)


def check(inputs):
    count=0
    early=15015
    cursor=early
    largest=0
    cells=0
    positions=hashlib.sha256()
    witnesses=hashlib.sha256()
    for item in inputs:
        ncase=0
        begin=cursor
        with Path(item).open(encoding="ascii") as f:
            config=json.loads(next(f))
            require(config['lo']==cursor and config['cut']==251 and config['b']==0,config)
            require(config['m0']==15015 and config['m1']==17,config)
            for line in f:
                d=json.loads(line)
                L,U=d['lo'],d['hi']
                require(L==cursor and L<U<=config['hi'],(cursor,L,U))
                cells+=U**2//4-L**2//4
                prev=-1
                for s,t,cert in d['residuals']:
                    require(L<=s<U and 0<=t<(s+1)//2 and cert is not None,(s,t,cert))
                    q,j=cert
                    require(q%2==j%2==1 and 0<j<q<=s,(s,t,q,j))
                    n=s*s+4*t+2
                    y=s-j
                    c,m=divmod(n-y*y,q)
                    require(n>prev and s==isqrt(n) and not m and c%2==1,n)
                    x=(c+q)//2
                    z=(q-c)//2
                    require(x*x+y*y-z*z==n and max(x*x,y*y,z*z)<=n,(x,y,z,n))
                    largest=max(largest,q)
                    positions.update(f"{s},{t}\n".encode('ascii'))
                    witnesses.update(f"{n},{x},{y},{z}\n".encode('ascii'))
                    count+=1
                    ncase+=1
                    prev=n
                cursor=U
            require(cursor==config['hi'],cursor)
        print(f"[{begin}, {cursor})     {(cursor**2//4-begin**2//4):,} cells     {ncase:,} residuals")
    require(cursor==256_000_000 and cells==cursor**2//4-early**2//4,(cursor,cells))
    print("Covered parameter cells",cells)
    print("Checked residual witnesses",count)
    print("Largest witness modulus",largest)
    print("Position digest",positions.hexdigest())
    print("Witness digest",witnesses.hexdigest())


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('logs',nargs='+')
    check(parser.parse_args().logs)
