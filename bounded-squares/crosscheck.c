/*
   A second arithmetic check of the prime-power windows.
   Compile as C99 and run with no arguments. One CPU thread.
   Standard Windows LLP64 or Unix LP64 integer widths.
   No external tables, no floating point, no logging of individual roots.
*/
#ifdef _WIN32
extern int printf(const char *, ...);
#else
#include <stdio.h>
#endif
typedef unsigned long long N;
enum {MAX=10000000, MAXHALF=1250, K=1024, TICKS=100000};
static unsigned char composite[MAX/16+1];
static unsigned int prime[680000], high[2000], nprime, nhigh;
static int jump[MAXHALF+1][MAXHALF+2];
static unsigned int sum[MAXHALF+1];
static int oddcomp(unsigned int x) {
    unsigned int m=x/2;
    return (composite[m/8]>>(m%8))&1;
}
static int seed(void){
    /* Sundaram's sieve of odd integers. A marked index i+j+2ij
       corresponds to the composite (2i+1)(2j+1). */
    for(unsigned int i=1; 2*i*(i+1)<MAX/2; ++i)
        for (unsigned int j=2*i*(i+1); j<MAX/2; j+=2*i+1)
            composite[j/8]|=(unsigned char)(1u<<(j%8));
    for(unsigned int x=3;x<MAX;x+=2)if (!oddcomp(x)){
        if(nprime>=680000)return 0;
        prime[nprime++]=x;
        if(x<=MAX/x)for(N y=(N)x*x;y<=MAX;y*=x){
            if(nhigh>=2000)return 0;
            high[nhigh++]=(unsigned int)y;
        }
    }
    return nprime+nhigh<682000;
}
static N ceildiv(N a,N b){return a/b+(a%b!=0);}
static N ub_log(N x){
    /* 10^5 log x, rounded up. Sum through the ninth power with
       an upward rounding after every multiplication. */
    N k=0,b=1;
    while (b<=x/2){b*=2;++k;}
    const N D=100000000;
    N v=ceildiv(D*(x-b),x+b),v2=ceildiv(v*v,D),t=v,A=0;
    for(N m=1;m<=9;m+=2){
        A+=ceildiv(2*t,m);
        t=ceildiv(t*v2,D);
    }
    /* 2 sum_{m odd >= 11} (1/3)^m/m <= 18/(8*11*3^11) < 2e-6 */
    return k*69315 + ceildiv(A+200,1000);
}
static N ub_sqrt(N a,N b){
    /* Ceiling of 100 sqrt(a/b). */
    N x=1;
    while(x*x<(10000*a)/b) x*=2;
    x*=2;
    N lo=0;
    while(lo+1<x){
        N m=(lo+x)/2;
        if(m*m*b>=10000*a)x=m;
        else lo=m;
    }
    return x;
}
static void observe(unsigned int p,unsigned int q,N S,N U,N a,N b) {
    N c=b*q;
    if(9*c<7*a || 9*a<7*c)return;
    unsigned int d=q%p;
    if(!d)return;
    int m=p/2;
    int r=d>(unsigned)m?p-d:d;
    int low=(int)((U-1)/q)-(int)p;
    int hi=(int)p-(int)ceildiv(S,q);
    /* The union of the two parity windows for this q is
       u <= max(low,hi) or u >= m+1-hi,  1 <= u <= m. */
    int through=low>hi?low:hi;
    if(through<1)return;
    int top=m+1-hi;
    if(top<=through+1 || through>=m)through=m;
    N num=a>c?9*c-7*a:9*a-7*c;
    int w=(int)ceildiv(K*num,2*c);
    jump[r][1]+=w;
    jump[r][through+1]-=w;
    if(through<m && top<=m)jump[r][top]+=w;
}
static int trial(unsigned int p,N S,N U,N *margin){
    N a=19*S,b=20*p;
    N lo=ceildiv(7*a,9*b),hi=(9*a)/(7*b);
    if(hi>=MAX || lo<2 || lo*p*2<=U || hi*p>=2*S)return -1;
    unsigned int left=0,right=nprime;
    while(left<right){
        unsigned int mid=(left+right)/2;
        if(prime[mid]>=lo)right=mid;
        else left=mid+1;
    }
    while(left<nprime && prime[left]<=hi){
        observe(p,prime[left],S,U,a,b);
        left++;
    }
    for(unsigned int i=0;i<nhigh;i++)if(high[i]>=lo && high[i]<=hi)
        observe(p,high[i],S,U,a,b);
    unsigned int m=p/2;
    for(unsigned int r=1;r<=m;r++){
        int running=0;
        unsigned int a0=0;
        for(unsigned int u=1;u<=m;u++){
            running+=jump[r][u];
            jump[r][u]=0;
            a0+=r;
            a0-=p*(a0>=p);
            sum[a0>m?p-a0:a0]+=(unsigned int)running;
        }
        jump[r][m+1]=0;
    }
    unsigned int best=0;
    for(unsigned int r=1;r<=m;r++){
        if(sum[r]>best)best=sum[r];
        sum[r]=0;
    }
    N w=ub_log(ceildiv(a,b))+25000;
    N L=2*ub_log(2*U);
    N tau=ub_sqrt(a,b);
    if(L>4950000 || w>1700000 || tau>330000 || best>682000u*K)return -1;
    /* Compare in units 1/(100000*1024).
       2 log(4)-2.77+2B < 0.505, 2B+L+ell+2 log(p) < 84.
       The latter uses L<=49.5, ell<=17, p<=2500. */
    N lhs=25000*K*(a/b);
    N rhs=K*(ceildiv(tau*(L+50500+ceildiv(w,16)),100)+8400000)
          + 2*w*best;
    if(lhs<=rhs)return 0;
    *margin=lhs-rhs;
    return 1;
}
struct band {unsigned int a,b,ceiling,steps;};
static const struct band bands[]={
    {256,300,1700,26},{300,400,1750,32},
    {400,500,1880,15},{500,700,1880,15},{700,1000,1880,14},
    {1000,1500,2500,17},{1500,2500,2500,18},
    {2500,4500,2500,18},{4500,7000,2500,10},
    {7000,10000,2500,8},{10000,15000,2500,9}
};
int main(void){
    if(sizeof(int)!=4 || sizeof(N)!=8 || !seed())return 2;
    printf("Odd primes %u, proper odd prime powers %u, limit %d\n",nprime,nhigh,MAX);
    N prior=256000000ull;
    for(unsigned int j=0;j<sizeof(bands)/sizeof(bands[0]);j++){
        struct band g=bands[j];
        N A=1000000ull*g.a,B=1000000ull*g.b,diff=B-A,lowgap=~(N)0;
        if(A!=prior || A>=B || g.ceiling>2500 || !g.steps)return 3;
        unsigned int runs=0;
        for(unsigned int t=0;t<g.steps;t++){
            N S=A+(diff*t)/g.steps,U=A+(diff*(t+1))/g.steps;
            if(S!=prior || U<=S)return 4;
            for(unsigned int p=((unsigned int)(S/6000000)+1u)|1u;p<=g.ceiling;p+=2)if(!oddcomp(p)){
                N gap=0;
                int z=trial(p,S,U,&gap);
                if(z!=1){printf("failure %d, S=%llu, U=%llu, p=%u\n",z,S,U,p);return 5;}
                runs++;
                if(gap<lowgap)lowgap=gap;
            }
            prior=U;
        }
        printf("%u %u %u %u %u %llu\n",g.a,g.b,g.ceiling,g.steps,runs,lowgap);
    }
    return prior!=15000000000ull;
}
