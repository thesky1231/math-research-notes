"""Alternative rational audit of four small-prime tests.

Read only the witness lists from check_small_p.py. Do not import or run it.
Uses directed dyadic errors for logarithms and powers, rational arithmetic
for all remaining operations, and a finite direct slope integral.
"""
from fractions import Fraction as R
from math import isqrt
from ast import parse, Assign, literal_eval
from pathlib import Path

if not __debug__:
    raise SystemExit("Do not run with -O.")

# log(2^k(1-u)) = k*log(2) - sum u^j/j, 0 <= u <= 1/2.
# Round down at every term. The tail after 64 terms costs <1 dyadic unit.
Q = 2**64
def series(a,k):
    assert 0<=2*a<=2**k
    return sum((Q*a**j)//(j<<(k*j)) for j in range(1,65))
unit=series(1,1)
def log(x):
    assert x>=1
    k=x.bit_length()
    part=series(2**k-x,k)
    return R(k*unit-part-65,Q), R(k*(unit+65)-part,Q)

dl=2*(log(21)[0]-log(20)[1])
dh=2*(log(21)[1]-log(20)[0])
assert dl>0
def C_lower():
    # pi = 4*(atan(1/2)+atan(1/3))
    pi=4*sum(R((-1)**j,(2*j+1)*m**(2*j+1))
             for j in range(12) for m in [2,3])
    eu=sum(R(1,j) for j in range(1,501))-log(501)[1]
    log8pi=log((8*pi).numerator)[0]-log((8*pi).denominator)[1]
    assert 2*eu+2*log8pi+pi>R("10.74")
C_lower()

# All arguments inside the support, by direct division.
M=96
base=R(21,20)
end=base**(2*M)
assert 11704<end<11705
def powers():
    for p in range(2,int(end)+1):
        if any(p%f==0 for f in range(2,isqrt(p)+1)):
            continue
        j=0
        data=[]
        q=p
        while q<=end:
            while base**(2*(j+1))<q: j+=1
            assert base**(2*j)<q<base**(2*j+2)
            x,y=log(q)
            r=isqrt(q*Q**2)
            data.append((j,x/dh-j,y/dl-j,R(Q,r+1),R(Q,r)))
            q*=p
        yield p,log(p),data
allprimes=list(powers())

# Precompute one-sided dyadic approximations to r_l^j for direct integration.
N=160
def geometric(l):
    n,d=20**(1+4*l),21**(1+4*l)
    num,den=Q,1
    values=[]
    for j in range(M+1):
        values.append(num//den)
        if num<den: break
        num*=n
        den*=d
    return values+[0]*(M+1-len(values))
rr=[geometric(l) for l in range(N)]

def arc(v,norm,c):
    # f(v)=v_i on [i delta,(i+1) delta).
    # The antisymmetry turns the product of its two Laplace transforms
    # into a negative square times (21/20)^(1-M).
    z=sum(x*base**i for i,x in enumerate(v))
    pole=-8*(base-1)**2*z*z/(base**M*norm*dh)
    # c_j are *unnormalized* sample values. Integration by parts once:
    # integral (1-F(t)) exp(-lambda t) dt
    # = sum d_j*(r^j-r^(j+1))/(norm*delta*lambda^2).
    d=[a-b for a,b in zip(c,c[1:])]
    error=sum(map(abs,d))
    I=R(0)
    for l,row in enumerate(rr):
        est=sum(z*(a-b) for z,a,b in zip(d,row,row[1:]))
        I+=R(4*(est+error),Q*(4*l+1)**2)
    # Since 1-F(t) <= max(d_j) t/(delta*norm), all later terms together
    # are at most max(d_j) sum_{l>=N} (2l+1/2)^(-2) before rescaling.
    I+=R(max(d),4*N-3)
    assert I>=0
    return pole,4*I/(dl*norm)

def prime_side(P, norm, c):
    alpha=0
    carry=R(0)
    which=0
    for p,(logL,logU),terms in allprimes:
        # Make direct columns for the ramified, split and inert possibilities.
        ram=split=inert=extra=R(0)
        for a,(j,x,y,r,s) in enumerate(terms,1):
            lo=c[j]+(c[j+1]-c[j])*x
            hi=c[j]+(c[j+1]-c[j])*y
            buckets=[-2*t*u/norm for t in [lo,hi] for u in [r,s]]
            upper=max(buckets)
            ram+=upper
            split+=2*upper
            if a%2==0:
                inert+=2*upper
                extra-=min(buckets)
            else:
                extra+=upper
        if p==2: price=ram
        elif p>P: price=max(split,ram,inert)
        else:
            price=inert
            # split vs inert surplus is twice the odd-power term, charged
            # to 2 log p. For p<=P it is possible only if p^2 divides n.
            odd=ram-inert/2
            if max(extra,odd)>alpha:
                alpha=max(extra,odd)
                which=p
        carry+=max(price*logL,price*logU)
    return carry,alpha,which

def decimal(r):
    # Display upward to ten digits after the point.
    n= -((-r.numerator*10**10)//r.denominator)
    return ("-" if n<0 else "")+"%d.%010d"%divmod(abs(n),10**10)

def test(S,P,cap,half):
    assert log(4*(S+1)**2)[1]<R(cap,100)
    v=list(half)+[-x for x in reversed(half)]
    assert len(v)==M
    norm=sum(x*x for x in v)
    def sample(j):
        # Polarization identity on zero-padded shifts.
        dist=sum((a-b)**2 for a,b in zip([0]*j+v,v+[0]*j))
        assert dist%2==0
        return norm-dist//2
    c=[sample(j) for j in range(M+1)]
    assert c[0]==norm and c[-1]==0
    pole,gamma=arc(v,norm,c)
    prime,alpha,where=prime_side(P,norm,c)
    L=R(cap,100)
    total=L-R("10.74")+pole+gamma+prime+alpha*(L-2*log(2)[0])
    assert total<0
    print(S,P,decimal(pole),decimal(gamma),decimal(prime),decimal(alpha),where,decimal(total))

if __name__=="__main__":
    inp=Path(__file__).resolve().parent/"check_small_p.py"
    data=[literal_eval(node.value) for node in parse(inp.read_text(encoding="utf8")).body
          if isinstance(node,Assign) and getattr(node.targets[0],"id","")=="TESTS"]
    assert len(data)==1 and [(p,L) for p,L,_ in data[0]]==[
        (1700,4043),(1750,4101),(1880,4284),(2500,4980)]
    print("s_cap P pole gamma prime alpha maximizer final_upper")
    for S,arg in zip([300000000,400000000,1000000000,32570000000],data[0]):
        test(S,*arg)
