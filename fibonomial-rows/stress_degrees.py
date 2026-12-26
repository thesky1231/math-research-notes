#!/usr/bin/env python3
"""Exact checks of the local identities and abstract degree tests in DegreeGap.md.
No computer algebra package is required. These tests are independent of the Lean code.
"""
from math import gcd, lcm
from functools import lru_cache
from collections import Counter
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def add(a,b,p):
    c = [0]*max(len(a),len(b))
    for i,x in enumerate(a):
        c[i] = x % p
    for i,x in enumerate(b):
        c[i] = (c[i]+x) % p
    return trim(c)


def scale(a,b,p):
    return trim([x*b % p for x in a])


def mul(a,b,p):
    if not (a and b):
        return []
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[i+j] += x*y
    return trim([x%p for x in c])


def compose(a,b,p):
    c=[]
    for x in a[::-1]:
        c=add(mul(c,b,p),[x],p)
    return c


def divide(a,b,p):
    assert b
    r=a[:]
    q=[0]*max(0,len(r)-len(b)+1)
    inv=pow(b[-1],-1,p)
    while len(r)>=len(b):
        i=len(r)-len(b)
        v=r[-1]*inv%p
        q[i]=v
        for j,x in enumerate(b):
            r[i+j]=(r[i+j]-v*x)%p
        trim(r)
    return trim(q),r


def pgcd(a,b,p):
    while b:
        a,b=b,divide(a,b,p)[1]
    return scale(a,pow(a[-1],-1,p),p)


def factor_degrees(a,p):
    """Return the irreducible degree multiset over F_p, with multiplicity."""
    if len(a)<=1:
        return []
    derivative=trim([(i*x)%p for i,x in enumerate(a)][1:])
    if not derivative:
        assert all(x==0 for i,x in enumerate(a) if i%p)
        return factor_degrees(a[::p],p)*p
    repeated=pgcd(a,derivative,p)
    f,r=divide(a,repeated,p)
    assert not r
    result=factor_degrees(repeated,p)
    x=[0,1]
    y=x[:]
    k=1
    while 2*k<=len(f)-1:
        power=[0]*((len(y)-1)*p+1)
        power[::p]=y
        y=divide(power,f,p)[1]
        h=pgcd(f,add(y,[0,-1],p),p)
        assert (len(h)-1)%k==0
        result.extend([k]*((len(h)-1)//k))
        f,r=divide(f,h,p)
        assert not r
        k+=1
    if len(f)>1:
        result.append(len(f)-1)
    assert sum(result)==len(a)-1
    return result


def signed_lucas(n):
    w=[1,-4]
    for _ in range(n-2):
        w.append(-3*w[-1]-w[-2])
    return w[:n]


def pair_step(u,v,w,j,p):
    sig=(-1)**j
    lucas=sig*w
    return (add(scale(u,lucas,p),[0]+scale(v,sig,p),p),
            add(scale(v,lucas,p),scale(u,sig,p),p))


def norm_polynomial(u,v,p):
    return add(mul(u,u,p),[0]+mul(v,v,p),p)


def norm_shift(R,a,d,v):
    Z=compose(R,[a,2**d],2**(v+2))
    assert all(x%2**v==0 for x in Z)
    H=trim([x//2**v for x in Z])
    assert any(x%2 for x in H)
    return H


def scaled_products(w,t,d):
    """Compute the pair from the signed Lucas factors independently modulo four."""
    vals=[]
    for sig in (1,-1):
        P=[1]
        exponent=0
        for v in w:
            g=gcd(v+sig*t,2**d)
            exponent+=g.bit_length()-1
            P=mul(P,[(v+sig*t)//g,sig*(2**d//g)],4)
        vals.append((exponent,P))
    (a,A),(b,B)=sorted(vals,key=lambda v:v[0])
    return a,b,A,B


def radical_check(H,e):
    """The reduction is the (2e)-th power of a squarefree polynomial G.
    No factor of G can occur in both normalized integer factors.
    """
    h=trim([x%2 for x in H])
    assert all(x==0 for i,x in enumerate(h) if i%(2*e))
    G=h[::2*e]
    if len(G)<=1:
        assert G==[1]
        return []
    derivative=trim([(i*x)%2 for i,x in enumerate(G)][1:])
    assert pgcd(G,derivative,2)==[1]
    r=divide(H,G,4)[1]
    assert not any(x%2 for x in r)
    assert pgcd(G,[x//2 for x in r],2)==[1]
    return factor_degrees(G,2)


@lru_cache(None)
def divisors(n):
    return tuple(d for d in range(1,n+1) if n%d==0)


@lru_cache(None)
def totient(n):
    return sum(gcd(i,n)==1 for i in range(n))


@lru_cache(None)
def order(b,n,sign=False):
    assert gcd(b,n)==1
    for k in range(1,n+1):
        x=pow(b,k,n)
        if x==1%n or (sign and x==n-1):
            return k
    raise ArithmeticError(n)


def mod_five_degrees(m):
    e=m&-m
    b=m//e
    h=1
    while b%5==0:
        b//=5
        h*=5
    out=[]
    for j in divisors(b):
        d=lcm(e,order(5,j))
        assert (h*e*totient(j))%d==0
        out.extend([d]*(h*e*totient(j)//d))
    assert sum(out)==m
    return sorted(out)


def binary_degrees(E,even_class):
    e=E&-E
    ds=[]
    for j in divisors(E//e):
        if j==1:
            continue
        d=order(2,j,even_class)
        mult=2*d if even_class else d
        assert totient(j)%mult==0
        ds.extend([d]*(totient(j)//mult))
    return sorted(ds)


def local_checks(bound):
    w=signed_lucas(bound)
    u,v=[1],[]
    precision=2**(2*bound+12)
    u5,v5=[1],[]
    n_factors=0
    for m in range(1,bound+1):
        u,v=pair_step(u,v,w[m-1],m-1,precision)
        u5,v5=pair_step(u5,v5,w[m-1],m-1,5)
        if m<3:
            continue
        E=(m+1)//3
        O=m-E
        e=E&-E
        R=norm_polynomial(u,v,precision)
        assert len(R)==m+1 and R[-1]==1
        R5=norm_polynomial(u5,v5,5)
        assert sum(R5)**2%5==4
        deg5=factor_degrees(R5,5)
        assert sorted(deg5)==mod_five_degrees(m),(m,deg5)
        T=w[:m]
        assert all(x%5==1 for x in T)
        h=norm_shift(R,16,6,6*E-1)
        a,b,A,B=scaled_products(T,4,3)
        assert a==b==3*E
        assert compose(h,[0,1,1],4)==add(mul(A,A,4),mul(B,B,4),4)
        deg=radical_check(h,e)
        assert sorted(deg)==binary_degrees(E,True)
        n_factors+=len(deg)
        if m%3==0:
            h=norm_shift(R,1,3,6*E-1)
            a,b,A,B=scaled_products(T,1,2)
            assert a==b==3*E
            assert compose(h,[0,1,2],4)==add(mul(A,A,4),mul(B,B,4),4)
            deg=radical_check(h,e)
            assert sorted(deg)==binary_degrees(E,False)
            n_factors+=len(deg)
        else:
            k=(O-1)//2
            t=1 if sum(x%8==1 for x in T)==k else 11
            assert sum(x%8==t%8 for x in T)==k
            h=norm_shift(R,t*t,3,6*k+1)
            h8=compose(R,[t*t,8],2**(6*k+4))
            assert trim([x%2 for x in h])==[0]*(2*k)+[1]
            assert h8[0]==2**(6*k+3)
            a,b,A,B=scaled_products(T,t,2)
            assert a==3*k+1 and b==a+1
            assert compose(h,[0,t,2],4)==mul(A,A,4)
    print("Verified all local polynomial identities from m=3 through",bound)
    print("Total number of binary radical factors checked:",n_factors)

def sums(weights):
    a=1
    for w,n in Counter(weights).items():
        power=1
        while n:
            t=min(power,n)
            a|=a<<(w*t)
            n-=t
            power*=2
    return a


def has(bits,n):
    return ((bits>>n)&1)==1


def compatible(m):
    E=(m+1)//3
    e=E&-E
    O=m-E
    D5=sums(mod_five_degrees(m))
    even=sums([2*e*x for x in binary_degrees(E,True)])
    if m%3==0:
        odd=sums([2*e*x for x in binary_degrees(E,False)])
    else:
        odd=(1<<(O-1))|1
    candidates=set()
    for u in range(0,E-e+1,2*e):
        if not has(even,u):
            continue
        for v in range(0,O+1,2) if m%3==0 else [0,O-1]:
            if not has(odd,v):
                continue
            d=u+v
            if d<2 or d>m-2 or d%(2*(m&-m)) or not has(D5,d):
                continue
            candidates.add((d,u,v))
    return candidates


def profile_checks(bound):
    closed=Counter()
    examples=[]
    for m in range(11,bound+1):
        E=(m+1)//3
        O=m-E
        e=E&-E
        allowed=compatible(m)
        if m%3:
            assert all(min(d,m-d)<=E+1 for d,u,v in allowed)
            assert all(min(d,m-d)<=E-e for d,u,v in allowed if u)
            assert all((d,m-d)==(O-1,E+1) for d,u,v in allowed if not u)
            assert all(m%2 or m%12==2 for d,u,v in allowed if not u)
            if m>11 and len(divisors(m))==2:
                t=order(5,m)
                if 2*t>=m-1 or (e==E and (m==3*E-1 or t%3==0)):
                    assert not allowed,(m,allowed)
        elif E==e:
            assert not allowed
        if not allowed:
            closed[m%3]+=1
            if m%3==0 and E!=e:
                examples.append(m)
    print("Indices excluded solely by the combined local degree tests for 11 <= m <=",bound)
    print("m mod 3 = 0,1,2:",[closed[i] for i in (0,1,2)],"total",sum(closed.values()))
    print("Multiples of three outside the dyadic family:",examples[:20])


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions are required.")
    local_checks(int(sys.argv[1]) if len(sys.argv)>1 else 120)
    profile_checks(int(sys.argv[2]) if len(sys.argv)>2 else 2000)
