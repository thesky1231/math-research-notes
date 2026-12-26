/*
 * Exhaustive finite check of the fourth-power cosets in the shifted
 * half-block for primes p = 1 mod 4, 43 <= p < 31^4.
 * ISO C99. Uses one thread. No math library or large-integer dependencies.
 */
extern int printf(const char *, ...);
typedef unsigned int u32;
typedef unsigned long long u64;

enum { LIMIT = 31*31*31*31, TRIALS = 128, PAD = 128 };
static unsigned char composite[LIMIT], label[LIMIT];
static u64 mask[4][(LIMIT/2 + PAD + 128)/64];

static u32 mul_mod(u32 a, u32 b, u32 p) {
    return (u32)((u64)a*b % p);
}
static u32 add_mod(u32 a, u32 b, u32 p) {
    u32 s = a + b;
    return s >= p ? s - p : s;
}
static u32 pow_mod(u32 a, u32 n, u32 p) {
    u32 ans = 1;
    for (; n; n >>= 1, a = mul_mod(a,a,p))
        if (n & 1) ans = mul_mod(ans,a,p);
    return ans;
}
/* Label the four cosets 0,1,2,3 via powers of one quadratic nonresidue.
 * The nonzero fourth powers are visited by x=1,...,(p-1)/2 since
 * x^4=(-x)^4. The forward differences of x^4 start at 1,15,50,60,24.
 */
static int make_labels(u32 p) {
    const u32 h = p/2;
    u32 a = 2;
    while (a < p && pow_mod(a,h,p) != p-1) ++a;
    if (a == p) return 1;
    for (u32 i=0; i<p; ++i) label[i] = 255;
    u32 v = 1, d1 = 15, d2 = 50%p, d3 = 60%p;
    for (u32 i=1; i<=h; ++i) {
        if (label[v] == 255) {
            u32 w = v;
            for (u32 j=0; j<4; ++j) {
                if (!w || label[w] != 255) return 2;
                label[w] = (unsigned char)j;
                w = mul_mod(w,a,p);
            }
        } else if (label[v] != 0) return 3;
        v = add_mod(v,d1,p);
        d1 = add_mod(d1,d2,p);
        d2 = add_mod(d2,d3,p);
        d3 = add_mod(d3,24,p);
    }
    u32 counts[4] = {0,0,0,0};
    for (u32 i=1; i<p; ++i) {
        if (label[i] >= 4) return 4;
        ++counts[label[i]];
    }
    for (u32 j=0; j<4; ++j)
        if (counts[j] != p/4) return 5;
    return 0;
}

/* A bit at PAD+r in mask[j] means -r has coset label j.
 * The offset accounts for negative r when d>y. No bit is set for zero.
 */
static void make_masks(u32 p) {
    u32 h = p/2;
    for (u32 j=0; j<4; ++j)
        for (u32 k=0; k<=(PAD+h)/64+1; ++k) mask[j][k]=0;
    for (int r=-(int)(h<PAD?h:PAD); r<=(int)h; ++r) {
        if (r == 0) continue;
        u32 w = r < 0 ? (u32)(-r) : p-(u32)r;
        u32 bit = (u32)(PAD+r);
        mask[label[w]][bit>>6] |= 1ULL << (bit & 63);
    }
}

static u64 read_mask(u32 j, u32 start) {
    u32 block = start >> 6, m = start & 63;
    if (!m) return mask[j][block];
    return (mask[j][block] >> m) | (mask[j][block+1] << (64-m));
}

static int test_prime(u32 p) {
    const u32 h = p/2, end = h < TRIALS ? h : TRIALS;
    int err = make_labels(p);
    if (err) return -err;
    make_masks(p);
    /* The central binomial factors satisfy C_d/C_(d-1)=(4d-2)/d. */
    u32 bin[TRIALS+1];
    bin[0] = 0;
    for (u32 d=1; d<=end; ++d)
        bin[d] = (bin[d-1] + label[(4*d-2)%p] + 4 - label[d]) & 3;
    u32 max_d = 0;
    for (u32 y=0; y<=h; y+=64) {
        u32 bits = h-y+1;
        u64 all = bits >= 64 ? ~0ULL : ((1ULL << bits)-1);
        u64 todo[4] = {all, all, all, all};
        u32 d=0;
        for (; d<=end; ++d) {
            /* Each set bit marks a y for which (d-y)/C_d is in class j. */
            for (u32 j=0; j<4; ++j)
                todo[j] &= ~read_mask((j+bin[d])&3, PAD+y-d);
            if (!(todo[0]|todo[1]|todo[2]|todo[3])) break;
        }
        if (d>end) {
            printf("uncovered,p=%u,block=%u,%llx,%llx,%llx,%llx\n",p,y,
                   todo[0],todo[1],todo[2],todo[3]);
            return -6;
        }
        if (d>max_d) max_d=d;
    }
    return (int)max_d;
}

int main(void) {
    if (sizeof(u32)!=4 || sizeof(u64)!=8) return 10;
    for (u32 i=2; i*i<LIMIT; ++i)
        if (!composite[i])
            for (u32 j=i*i; j<LIMIT; j+=i) composite[j]=1;
    printf("p,max_d\n");
    for (u32 p=45; p<LIMIT; p+=4) {
        if (composite[p]) continue;
        int d=test_prime(p);
        if (d<0) {
            printf("failed,p=%u,error=%d\n",p,d);
            return 11;
        }
        printf("%u,%d\n",p,d);
    }
    return 0;
}
