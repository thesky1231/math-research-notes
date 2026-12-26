#!/usr/bin/env python3
"""Independent arithmetic smoke test for SEVEN.md. Standard library only."""
from itertools import product
from math import log

def accepted(n):
    return '010' not in ('0'+bin(n)[2:]+'0')

def rank(a):
    n=len(a)
    rows=[row[:] for row in a]
    r=0
    for j in range(n):
        pivot=next((i for i in range(r,n) if rows[i][j]%17),None)
        if pivot is None:
            continue
        rows[pivot],rows[r]=rows[r],rows[pivot]
        scale=pow(rows[r][j],-1,17)
        for i in range(r+1,n):
            if rows[i][j]%17:
                k=scale*rows[i][j]
                rows[i]=[(x-k*y)%17 for x,y in zip(rows[i],rows[r])]
        r+=1
    return r

def verify():
    if not __debug__:
        raise RuntimeError('Run without -O')
    b=[1,0,0,0,0,0,0,-1]
    c=[1,0,0,0,0,0,0,-1,0,0,0,0,0,0,-1,1]
    def circ(p):
        return [[p[i-j]for j in range(len(p))]for i in range(len(p))]
    z=[j for j in range(1,17) if sum(k*j**i for i,k in enumerate(c))%17==0]
    assert z==[1,5,10,16]
    A=[[b[i%8-j%8]*c[i//8-j//8] for j in range(128)]for i in range(128)]
    assert (rank(circ(b)),rank(circ(c)),rank(A))==(7,12,84)
    differences=set()
    nonzero=0
    for i,j,e in product(range(128),range(128),range(2)):
        if A[i][j]:
            nonzero+=1
            d=(i-j-e)%128
            differences.add(d)
            assert accepted(d)
    assert all(A[i][i]==1 for i in range(128))
    assert nonzero==2048
    assert 84**12 < 128**11
    assert all(11*(128*11**i-8*i-25)+235+60*i <= 128*11**(i+1)-8*(i+1)-25 for i in range(30))
    print('Ranks 7,12,84. Four roots',z)
    print('Verified',nonzero,'nonzero block/borrow cases. Allowed outputs',sorted(differences))
    print('beta',log(84)/log(128/84))
    print('delta',log(128/84)/log(128))

if __name__=='__main__':
    verify()
