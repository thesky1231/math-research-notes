/*
  Finite weighted prime-power test for the signed-square problem.
  Compile as C99 or later with optimization. Run without arguments.
  All decisions use nonnegative integers. No external data files.
*/
#ifdef _WIN32
extern int printf(const char *, ...);
#else
#include <stdio.h>
#endif
typedef unsigned int u32;
typedef unsigned long long u64;
enum { LIMIT = 9000000, MAXP = 2500, HALF = 1251, SCALE = 1024 };
static unsigned char mark[LIMIT+1];
static u32 powers[1000000], count;
static u32 lower[HALF][HALF], upper[HALF][HALF], total[HALF];

static int prepare(void) {
    for (u32 k=3; k<=LIMIT/k; k+=2)
        if (!mark[k])
            for (u32 j=k*k; j<=LIMIT; j+=2*k) mark[j]=1;
    for (u32 k=3; k<=LIMIT/k; k+=2)
        if (!mark[k])
            for (u64 j=(u64)k*k; j<=LIMIT; j*=k) mark[j]=2;
    for (u32 k=3; k<=LIMIT; k+=2)
        if (mark[k]!=1) {
            if (count>=1000000) return 0;
            powers[count++]=k;
        }
    return 1;
}

static u32 ceiling_root(u32 n) {
    u32 a=0, b=10000;
    while (b-a>1) {
        u32 m=(a+b)/2;
        if (m*m<n) a=m;
        else b=m;
    }
    return b;
}

static u32 lower_index(u32 x) {
    u32 a=0, b=count;
    while (a<b) {
        u32 m=(a+b)/2;
        if (powers[m]<x) a=m+1;
        else b=m;
    }
    return a;
}

/* An upper bound on 100000*log(x), for 1 <= x <= 30000000000. */
static u32 log_upper(u64 x) {
    u64 base=1;
    u32 e=0;
    while (2*base<=x) { base*=2; ++e; }
    u64 y=(100000*(x-base)+(x+base)-1)/(x+base);
    return (u32)(69315*e + 2*y + (3*y*y*y+39999999999ull)/40000000000ull);
}

static u32 centered(u32 x,u32 p) {
    u32 r=x%p;
    return r<=p/2 ? r : p-r;
}

/* Returns 1 on a strict contradiction, 0 if the bound does not
   suffice, and -1 for an internal range failure. */
static int trial(u64 S,u64 U,u32 p,u64 *gap) {
    /* T = A/B, h = 1/4. */
    u64 A=19*S, B=20*p;
    u32 lo=(u32)((7*A)/(9*B)), hi=(u32)((9*A)/(7*B));
    if (lo<2 || hi>LIMIT || 2*(u64)lo*p<=U || (u64)hi*p>=2*S)
        return -1;
    u32 m=(p-1)/2, dmax=(m+1)/2;
    for (u32 i=0; i<=m; ++i) total[i]=0;
    for (u32 i=lower_index(lo); i<count && powers[i]<=hi; ++i) {
        u32 q=powers[i], r=centered(q,p);
        if (!r) continue; /* The full cost 2 log p is added separately. */
        u64 C=B*q;
        if (9*C<7*A || 9*A<7*C) continue;
        u64 num=C<A ? 9*C-7*A : 9*A-7*C;
        u32 wt=(u32)((num*SCALE+2*C-1)/(2*C));
        if (wt>SCALE) return -1;
        u32 v=(u32)(U/q), w=(u32)((S+q-1)/q);
        if (v>p) lower[r][v-p>m ? m : v-p]+=wt;
        if (w<p) upper[r][p-w>dmax ? dmax : p-w]+=wt;
    }
    for (u32 r=1; r<=m; ++r) {
        u32 prefix=0;
        for (u32 j=m; j>=1; --j) {
            prefix+=lower[r][j];
            lower[r][j]=0;
            if (prefix) total[centered(r*j,p)]+=prefix;
        }
        prefix=0;
        for (u32 j=dmax; j>=1; --j) {
            prefix+=upper[r][j];
            upper[r][j]=0;
            if (prefix) {
                u32 a=centered(r*j,p), b=centered(r*(m+1-j),p);
                total[a]+=prefix;
                if (b!=a) total[b]+=prefix;
            }
        }
    }
    u32 maximum=0;
    for (u32 i=1; i<=m; ++i) if (total[i]>maximum) maximum=total[i];
    u32 floorT=(u32)(A/B), t=ceiling_root(floorT+1);
    u32 ell=log_upper(floorT+1)+25000, L=2*log_upper(2*U);
    if (ell>1600000 || L>4900000) return -1;
    u64 left=(u64)100000*(floorT/4)*SCALE;
    u64 right=((u64)(L+50500+(ell+15)/16)*t + 8200000ull)*SCALE
             + 2ull*ell*maximum;
    if (left<=right) return 0;
    *gap=left-right;
    return 1;
}

struct band {
    u32 start, stop, bound, step;
};
static const struct band bands[]={
    /* Endpoints in millions, maximum relative step in thousandths. */
    {256,300,1700,8},
    {300,400,1750,12},
    {400,500,1880,20},
    {500,700,1880,32},
    {700,1000,1880,42},
    {1000,1500,2500,34},
    {1500,2500,2500,45},
    {2500,4500,2500,55},
    {4500,15000,2500,65}
};

int main(void) {
    if (sizeof(u32)!=4 || sizeof(u64)!=8 || !prepare()) return 1;
    printf("Odd prime powers up to %u: %u\n",LIMIT,count);
    u64 S=1000000ull*bands[0].start;
    for (u32 i=0; i<sizeof(bands)/sizeof(bands[0]); ++i) {
        struct band b=bands[i];
        if (1000000ull*b.start!=S || b.stop<=b.start ||
            b.bound>MAXP || b.bound<1700 ||
            b.stop>15000 || b.step<1 || b.step>100) return 2;
        u64 end=1000000ull*b.stop;
        u32 intervals=0, trials=0;
        u64 mingap=~(u64)0;
        while (S<end) {
            u64 U=S+S*b.step/1000;
            if (U>end) U=end;
            if (S>=U) return 3;
            for (u32 p=(u32)(S/6000000)+1; p<=b.bound; ++p) {
                if (!(p%2) || mark[p]) continue;
                u64 gap=0;
                if (trial(S,U,p,&gap)!=1) {
                    printf("Failed at S=%llu, p=%u\n",S,p);
                    return 4;
                }
                if (gap<mingap) mingap=gap;
                ++trials;
            }
            ++intervals;
            S=U;
        }
        if (!trials) return 5;
        printf("[%uM,%uM) p <= %u, %u intervals, %u trials, gap >= %llu/102400000\n",
            b.start,b.stop,b.bound,intervals,trials,mingap);
    }
    return S==15000000000ull ? 0 : 6;
}
