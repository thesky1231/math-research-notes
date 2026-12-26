"""Independent arithmetic audit of the exact lower range and recorded residuals.
Run with a directory holding first4.jsonl start64.jsonl middle256.jsonl.
A full replay of the batches is needed separately to verify exhaustiveness.
"""
import json,sys
from math import isqrt
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O.")
END=15015
FIRST=6563
def small_range():
    sums=0
    holes=[]
    for s in range(1,82):
        sums|=sum(1<<(s*s+i*i) for i in range(s+1))
        # The missing bit for 0+0 cannot represent a positive integer.
        possible=0
        for z in range(s+1):
            possible|=sums>>(z*z)
        holes.extend(n for n in range(s*s,min(FIRST+1,(s+1)**2))
                     if not (possible>>n)&1)
    assert len(holes)==77 and holes[-1]==FIRST
    print("Exceptions",len(holes),*holes)

    # The root test is equivalent to the existence of an odd j in [1,q)
    # satisfying 4 t = j^2 - 2 j s - 2 (mod q). Work with periodic bitsets.
    width=END//2
    masks={}
    for q in range(3,164,2):
        repeat=sum(1<<i for i in range(0,width,q))
        rows=[]
        for r in range(q):
            occ={(j*j-2*j*r-2)*pow(4,-1,q)%q for j in range(1,q,2)}
            pattern=sum(1<<u for u in occ)
            rows.append(pattern*repeat)
        masks[q]=rows
    pairs=largest=0
    for s in range(81,END):
        active=(1<<((s+1)//2))-1
        if s==81:active-=1 # 6563 itself
        pairs+=(s+1)//2-int(s==81)
        for q in range(3,min(163,s)+1,2):
            active &= ~masks[q][s%q]
            if not active:break
        assert active==0,(s,active)
        largest=max(largest,q)
    assert pairs==END*END//4-81*81//4-1
    print("Low interval",81,END,"tabulated cells",pairs,"largest modulus",largest)

def roots_at(q):
    roots=[[] for _ in range(q)]
    for x in range(q):
        roots[(x*x)%q].append(x)
    return roots

def residuals(root):
    # All prime masks and the divisors of the first wheel. At s>=15015
    # every modulus here is at most s.
    divisors={q for q in range(3,END+1,2) if END%q==0}
    primes={q for q in range(3,252,2) if all(q%d for d in range(2,isqrt(q)+1))}
    moduli=sorted(primes|divisors)
    tables={q:roots_at(q) for q in moduli}
    print("Root moduli",len(moduli))
    pos=END
    seen=rows=largest=0
    for name,last in [("first4",4000000),("start64",64000000),("middle256",256000000)]:
        with (root/(name+".jsonl")).open(encoding='ascii') as f:
            head=json.loads(next(f))
            assert (head['lo'],head['hi'],head['m0'],head['m1'],head['cut'],head['b'])==(
                pos,last,15015,17,251,0)
            count=0
            for row in f:
                obj=json.loads(row)
                assert obj['lo']==pos<obj['hi']<=last
                rows+=1
                visited=set()
                for s,t,(q,j) in obj['residuals']:
                    assert all(type(x)==int for x in [s,t,q,j])
                    assert pos<=s<obj['hi'] and 0<=t and 2*t+1<=s
                    n=s*s+4*t+2
                    assert isqrt(n)==s and n not in visited
                    visited.add(n)
                    assert 1<=j<q<=s and j%2==q%2==1
                    # Recompute a factorization and verify the integer identity.
                    delta=n-(s-j)**2
                    b,r=divmod(delta,q)
                    assert not r and b>0 and b%2==1 and q+b<=2*s
                    x,y,z=(q+b)//2,s-j,abs(q-b)//2
                    assert max(x,y,z)<=s and n==x*x+y*y-z*z
                    largest=max(largest,q)
                    # Every retained integer should pass the root test for
                    # each mask, even the composite moduli dividing the wheel.
                    for m in moduli:
                        for v in tables[m][n%m]:
                            assert ((s-v)%m)%2==0
                    count+=1
                pos=obj['hi']
            print(name,"end",pos,"expected",last,"residuals",count,flush=True)
            assert pos==last
            seen+=count
    print("Batches",rows,"residuals",seen,"largest witness modulus",largest)
    print("Parameter pairs",pos**2//4-END**2//4)

if __name__=="__main__":
    small_range()
    if len(sys.argv)>1:residuals(Path(sys.argv[1]))
