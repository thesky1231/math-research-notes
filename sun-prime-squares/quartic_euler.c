/*
 * Independent check of the quartic half-block. ISO C99.
 * Computes i^((p-1)/4) for 1 <= i <= (p-1)/2 by multiplicativity and
 * binary powering at prime arguments. No fourth-difference recurrence.
 * A scalar loop for each y accumulates all four Euler values directly.
 */
extern int printf(const char *, ...);
typedef unsigned long long u64;
typedef unsigned int u32;
enum { MAX = 31*31*31*31, STOP = 128 };
static u32 divisor[MAX];
static unsigned char exponent[MAX/2+2];

static u32 mul(u32 a, u32 b, u32 p) {
    return (u32)(((u64)a*b)%p);
}
static u32 mod_pow(u32 a, u32 m, u32 p) {
    u32 result = 1;
    while (m) {
        if (m%2) result = mul(result,a,p);
        m /= 2;
        if (m) a = mul(a,a,p);
    }
    return result;
}

static int audit(u32 p) {
    u32 h = (p-1)/2, q = (p-1)/4;
    u32 root = 2;
    while (root < p && mul(root,root,p) != p-1) ++root;
    if (root == p) return -1;
    /* The labels are powers of this order-four element. */
    exponent[1] = 0;
    for (u32 i=2; i<=h; ++i) {
        u32 a = divisor[i];
        if (a) {
            exponent[i] = (exponent[a]+exponent[i/a])&3;
        } else {
            u32 z = mod_pow(i,q,p);
            if (z == 1) exponent[i] = 0;
            else if (z == root) exponent[i] = 1;
            else if (z == p-1) exponent[i] = 2;
            else if (z == p-root) exponent[i] = 3;
            else return -2;
        }
    }
    const u32 last = h<STOP?h:STOP;
    /* Use (2d)!/(d!)^2 and Euler's criterion for the factorial factors. */
    u32 code[STOP+1];
    u32 fact = 1, square = 1;
    for (u32 d=0; d<=last; ++d) {
        if (d) {
            fact = mul(fact, mul(2*d-1,2*d,p), p);
            square = mul(square, mul(d,d,p), p);
        }
        u32 residue = mod_pow(mul(fact, mod_pow(square,p-2,p), p),q,p);
        if (residue == 1) code[d]=0;
        else if (residue == root) code[d]=1;
        else if (residue == p-1) code[d]=2;
        else if (residue == p-root) code[d]=3;
        else return -3;
    }
    u32 worst = 0, minus = (q%2)*2;
    for (u32 y=0; y<=h; ++y) {
        u32 flags = 0;
        u32 d=0;
        for (; d<=last; ++d) {
            if (d==y) continue;
            u32 digit = d<y ? exponent[y-d]+minus : exponent[d-y];
            flags |= 1u << ((digit+4-code[d])&3);
            if (flags==15) break;
        }
        if (flags!=15) return -4;
        if (d>worst) worst=d;
    }
    return (int)worst;
}
int main(void) {
    if (sizeof(u64)!=8 || sizeof(u32)!=4) return 1;
    for (u32 i=2; i<MAX; ++i) {
        if (!divisor[i])
            for (u32 j=i+i; j<MAX; j+=i) divisor[j]=i;
    }
    printf("p,max_d\n");
    for (u32 p=43;p<MAX;++p) {
        if (divisor[p] || p%4!=1) continue;
        int n=audit(p);
        if (n<0) { printf("failure,p=%u,error=%d\n",p,n); return 2; }
        printf("%u,%d\n",p,n);
    }
    return 0;
}
