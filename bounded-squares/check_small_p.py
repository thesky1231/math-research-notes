"""Pure-integer verifier for the autocorrelation prime test.
Python 3.9+ and its standard library suffice. No floating-point computation
is used in the proof decisions. All scalar intervals use scale D below.
"""
from math import isqrt

D = 10**18
M = 96
NUM, DEN = 21, 20
N = 10000

def require(ok):
    if not ok:
        raise ArithmeticError("certificate failed")

def add(a,b):
    return a[0]+b[0],a[1]+b[1]

def neg(x):
    return -x[1],-x[0]

def sub(a,b):
    return add(a,neg(b))

def mul(a,b):
    q=(a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1])
    return min(q)//D,-((-max(q))//D)

def scale(a,n):
    return (n*a[0],n*a[1]) if n>=0 else (n*a[1],n*a[0])

def frac(n,d=1):
    require(d>0)
    return n*D//d,-((-n*D)//d)

def inv(x):
    require(x[0]>0)
    return D**2//x[1],-((-D**2)//x[0])

def logarithm_unit(x,y):
    # For 1 <= x/y <= 2, u=(x-y)/(x+y) lies in [0,1/3].
    require(y<=x<=2*y)
    a,b=x-y,x+y
    lo=hi=0
    u,v=a,b
    for j in range(22):
        t=2*j+1
        l,h=frac(2*u,v*t)
        lo+=l
        hi+=h
        u*=a*a
        v*=b*b
    # 2 * sum_{j>=22} (1/3)^(2j+1) / (2j+1)
    # <= 2 / (45 * 3^45) * 9/8 < 1/D.
    require(18*D < 8*45*3**45)
    return lo,hi+1

LN2=logarithm_unit(2,1)
DELTA=scale(logarithm_unit(NUM,DEN),2)
STEP_INV=inv(DELTA)
ONE=frac(1)
ZERO=frac(0)
LIMIT=NUM**(2*M)//DEN**(2*M)

def logint(x):
    k=x.bit_length()-1
    return add(scale(LN2,k),logarithm_unit(x,2**k))

def primes(n):
    flags=bytearray([1])*(n+1)
    for p in range(2,n+1):
        if flags[p]:
            yield p
            for j in range(p*p,n+1,p):
                flags[j]=0

def autocorrelation(left):
    H=left+[-x for x in left[::-1]]
    require(len(H)==M and all(type(x)==int for x in H))
    norm=sum(x*x for x in H)
    return [frac(sum(x*y for x,y in zip(H,H[j:])),norm) for j in range(M+1)]

def value(c,logt):
    x=mul(logt,STEP_INV)
    j=x[0]//D
    require(0<=j<M and x[1] <= (j+1)*D)
    return add(c[j],mul(sub(c[j+1],c[j]),sub(x,frac(j))))

def cosh(j):
    a,b=NUM**j,DEN**j
    return frac(a*a+b*b,2*a*b)

def pole(c):
    s=ONE
    for j in range(1,M):
        s=add(s,scale(mul(c[j],cosh(j)),2))
    return scale(mul(mul(sub(cosh(1),ONE),s),STEP_INV),16)

def gamma_upper(c):
    # r_l = (20/21)^(1+4l), t_l = 1/2+2l.
    # Integral term is 4/delta * sum_l [(1-r_l)
    #   -(1-r_l)^2 sum_{j>=1} c[j] r_l^(j-1)] / t_l^2.
    z=ZERO
    r=frac(DEN,NUM)
    step=frac(DEN**4,NUM**4)
    partial=sub(ONE,c[1])
    for l in range(N):
        if l<250:
            u=ZERO
            for v in c[M-1:0:-1]:
                u=add(mul(u,r),v)
            d=sub(ONE,r)
            S=sub(d,mul(mul(d,d),u))
            r=mul(r,step)
        else:
            # |S - (1-c[1])| <= r + 2r + (1-r)^2*r/(1-r) <= 4r.
            require(r[1] <= 5)
            S=partial[0]-20,partial[1]+20
        z=add(z,mul(S,frac(4,(1+4*l)**2)))
    # For the omitted tail use |1-F(t)| <= 2*t/delta, and
    # sum_{l>=N} 1/(1/2+2*l)^2 <= 1/(4*N-3).
    return mul(STEP_INV,add(scale(z,4),frac(8,4*N-3)))[1]

def prime_upper(c,P):
    require(P*P>LIMIT)
    total=ZERO
    cost=0
    where=0
    for p in primes(LIMIT):
        u=v=ZERO
        logp=logint(p)
        k=1
        power=p
        while power<=LIMIT:
            w=value(c,scale(logp,k))
            r=isqrt(D**2//power)
            term=scale(mul(w,(r,r+1)),-2)
            if k%2:
                u=add(u,term)
            else:
                v=add(v,term)
            power*=p
            k+=1
        if p==2:
            total=add(total,mul(logp,add(u,v)))
        elif p<=P:
            total=add(total,mul(logp,scale(v,2)))
            price=max(0,u[1],sub(u,v)[1])
            if price>cost:
                cost,where=price,p
        else:
            require(v==ZERO)
            total=add(total,mul(logp,(0,2*max(0,u[1]))))
    return total[1],cost,where

def show(k):
    return ('-' if k<0 else '')+'%d.%018d'%divmod(abs(k),D)

def test(P,cap,left):
    c=autocorrelation(left)
    main=pole(c)[1]
    gam=gamma_upper(c)
    prime,pen,where=prime_upper(c,P)
    L=frac(cap,100)
    # 2*EulerGamma+2*log(8*pi)+pi > 10.74.
    C=frac(1074,100)[0]
    out=L[1]-C+main+gam+prime+mul((0,pen),sub(L,scale(LN2,2)))[1]
    print(P,show(L[1]),show(main),show(gam),show(prime),show(pen),where,show(out))
    return out

TESTS = [
    (1700, 4043, [-15949, 12622, 64713, 72429, -40114, -311384, -719959, -1202439, -1682906, -2106594, -2437707, -2663265, -2786004, -2809016, -2747916, -2630473, -2486249, -2341435, -2207774, -2083863, -1963156, -1844494, -1728072, -1613291, -1500586, -1391457, -1287164, -1188165, -1094100, -1003738, -915393, -828351, -743488, -662937, -588589, -522963, -468031, -425200, -394677, -373535, -356976, -337421, -308047, -265291, -210292, -148713, -86856, -28274]),
    (1750, 4101, [16329, -20075, -71571, -67192, 66322, 358775, 782205, 1268432, 1743933, 2156653, 2473516, 2684354, 2793996, 2804456, 2733448, 2610322, 2464273, 2320336, 2188505, 2065891, 1945648, 1827888, 1712389, 1598472, 1486642, 1378582, 1275541, 1177807, 1084832, 995315, 907686, 821380, 737344, 657549, 583711, 518581, 464180, 421893, 391905, 371078, 354434, 334495, 304930, 262511, 208370, 147703, 86453, 28154]),
    (1880, 4284, [17679, -36962, -80353, -37319, 156140, 504879, 961646, 1448031, 1902647, 2279234, 2553627, 2727828, 2801911, 2781182, 2687344, 2553009, 2405899, 2266979, 2141379, 2019938, 1901524, 1785873, 1672548, 1560758, 1451196, 1345945, 1246036, 1151483, 1061142, 973478, 887333, 802614, 720676, 643304, 571731, 508999, 457063, 417190, 389510, 370222, 353826, 332652, 301385, 257764, 203646, 144057, 84908, 27959]),
    (2500, 4980, [-53800, -74383, 39582, 314555, 714953, 1180235, 1647241, 2057702, 2380304, 2609585, 2740195, 2773746, 2724500, 2616217, 2477024, 2335481, 2206784, 2085143, 1967341, 1853083, 1742300, 1634367, 1528815, 1426276, 1327801, 1234141, 1145178, 1060087, 977504, 896008, 815013, 735238, 658382, 585669, 519584, 462796, 416750, 381712, 357001, 340061, 324840, 305977, 278845, 240118, 190214, 134136, 79115, 26186]),
]

def constants():
    # Machin's formula: 16 atan(1/5) - 4 atan(1/239) = pi.
    def partial(q,n):
        s=ZERO
        for j in range(n):
            s=add(s,frac((-1)**j,(2*j+1)*q**(2*j+1)))
        return s
    pi_lo=16*partial(5,6)[0]-4*partial(239,3)[1]
    eu_lo=sum(D//j for j in range(1,10001))-logint(10001)[1]
    log_8pi_lo=4*LN2[0]+logarithm_unit(pi_lo,2*D)[0]
    require(2*eu_lo+2*log_8pi_lo+pi_lo>frac(1074,100)[1])
    require(LIMIT==11704)

S_CAPS = [300000000, 400000000, 1000000000, 32570000000]

if __name__=='__main__':
    constants()
    print("s_cap P L_cap pole gamma prime alpha maximizer final_upper")
    require(len(TESTS)==len(S_CAPS))
    for S,(p,cap,v) in zip(S_CAPS,TESTS):
        require(logint(4*(S+1)**2)[1] <= frac(cap,100)[0])
        print(S,end=" ")
        require(test(p,cap,v)<0)
