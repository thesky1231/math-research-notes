/* Replay of the ten-row circuit search for Brualdi--Shen.
   Standard C11, no third-party libraries. Run witness.py five first.
   Define AUDIT for a second traversal using different deletion and
   refinement orders, modular rank tests and a separate profile encoder. */
typedef unsigned long long u64;
#if __has_include(<stdio.h>)
#include <stdio.h>
#include <stdlib.h>
#else
/* The bundled Lean/Clang toolchain may provide a C runtime without headers. */
#define NULL ((void*)0)
extern int printf(const char*,...);
extern int fflush(void*);
extern void *calloc(u64,u64);
extern void free(void*);
extern void exit(int);
#endif
#include "five.h"

static void require(int ok){
 if(!ok){printf("verification error\n");exit(1);}
}
static u64 ht[32768];
static int M[252],digit[32];
static int bh(u64 v){return (v*0x9e3779b97f4a7c15ULL)>>49;}
static void init(void){
 int n=0;
 for(int i=0;i<1024;i++)if(__builtin_popcount(i)==5)M[n++]=i;
 require(n==252);
 n=0;
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)digit[(1<<i)+(1<<j)]=n++;
 require(sizeof(accept)/sizeof(u64)==10332);
 for(int k=0;k<10332;k++){
  int i=bh(accept[k]);while(ht[i])i=(i+1)&32767;
  ht[i]=accept[k]+1;  /* reserve zero for empty buckets */
 }
}
static int good(int a,int b,int c,int d,int e){
#ifdef AUDIT
 int hist[2][10]={{0}},cols[5]={a,b,c,d,e};
 for(int j=0;j<10;j++){
   int p=0;
   for(int i=0;i<5;i++)p|=((cols[i]>>j)&1)<<i;
   int size=__builtin_popcount(p);
   if(size<2||size>3)return 0;
   hist[size-2][digit[size==2?p:(31-p)]]++;
 }
 u64 k=0;
 for(int i=0;i<2;i++)for(int j=0;j<10;j++)for(int t=0;t<hist[i][j];t++)k=k*16+j;
#else
 int x=a^b^c, y=(a&b)|(b&c)|(a&c),z=d^e,w=d&e;
 if((y^w^(x&z))!=1023)return 0;
 // Adding five bits never exceeds 5, so the second bit by itself suffices.
 int r[2][5],n[2]={0,0};
 for(int i=0;i<10;i++){
  int v=(a&1)|((b&1)<<1)|((c&1)<<2)|((d&1)<<3)|((e&1)<<4);
  a>>=1;b>>=1;c>>=1;d>>=1;e>>=1;
  int q=__builtin_parity(v);
  require(n[q]<5);
  r[q][n[q]++]=digit[q?31-v:v];
 }
 u64 k=0;
 for(int q=0;q<2;q++){
   for(int i=1;i<5;i++){
    int t=r[q][i],j=i;
    while(j>0 && r[q][j-1]>t){r[q][j]=r[q][j-1];j--;}
    r[q][j]=t;
   }
   for(int j=0;j<5;j++)k=(k<<4)+r[q][j];
 }
#endif
 for(int i=bh(k);ht[i];i=(i+1)&32767)if(ht[i]==k+1)return 1;
 return 0;
}
static int test5(int *L,int n){
 for(int a=0;a<n;a++)for(int b=0;b<a;b++)for(int c=0;c<b;c++)for(int d=0;d<c;d++)for(int e=0;e<d;e++)
  if(good(L[a],L[b],L[c],L[d],L[e]))return 1;
 return 0;
}

// The 126 indices label the unordered bipartitions with five points in each part.
// Each index represents a complementary pair of masks.
static int idx[1024],metric[10][10];
static int lab[10],cn;
static u64 best;

static void recCanon(int depth,int *perm,int *starts){
 require(depth<=20);
 // Equivariant refinement of row order by distance histograms, then
 // individualization of one row in the smallest remaining class.
 int cut[11],next[10],n=0;
 for(int i=0;i<10;i++)next[i]=perm[i];
 for(int t=0;starts[t]<10;t++){
  int lo=starts[t],hi=starts[t+1];
  cut[n++]=lo;
  if(hi==lo+1)continue;
  u64 hashes[10];
  for(int k=lo;k<hi;k++){
   int v=perm[k];u64 h=0;
   for(int q=0;starts[q]<10;q++){
    u64 key=0;
    for(int a=starts[q];a<starts[q+1];a++)key+=((u64)1<<(4*metric[v][perm[a]]));
    #ifdef AUDIT
    h=h*368221ULL+(key^49157);
#else
    h=h*1315423911ULL+key;
#endif
   }
   hashes[v]=h;
   int j=k;
   while(j>lo && h<hashes[next[j-1]]){next[j]=next[j-1];j--;}
   next[j]=v;
  }
  for(int k=lo+1;k<hi;k++)if(hashes[next[k]]!=hashes[next[k-1]])cut[n++]=k;
 }
 cut[n]=10;
 {
  int old=0;while(starts[old]<10)old++;
  if(old!=n){recCanon(depth+1,next,cut);return;}
 }
 int L=-1,W=11;
 for(int i=0;i<n;i++){
  int w=cut[i+1]-cut[i];
  if(w<=1||w>=W)continue;
  int same=1;for(int j=cut[i]+1;j<cut[i+1];j++)if(lab[next[j]]!=lab[next[cut[i]]])same=0;
  if(!same){L=i;W=w;}
 }
 if(L>=0){
  int lo=cut[L],newcut[11];for(int j=0;j<=L;j++)newcut[j]=cut[j];
  newcut[L+1]=lo+1;for(int j=L+1;j<=n;j++)newcut[j+1]=cut[j];
  for(int i=lo;i<lo+W;i++){
   int dup=0;for(int j=lo;j<i;j++)if(lab[next[j]]==lab[next[i]])dup=1;
   if(dup)continue;
   int t=next[i];next[i]=next[lo];next[lo]=t;
   recCanon(depth+1,next,newcut);
   next[lo]=next[i];next[i]=t;
  }
  return;
 }
 int ids[10];
 for(int p=0;p<cn;p++){
  int v=0;for(int j=0;j<10;j++)v|=((lab[next[j]]>>p)&1)<<j;
  v=idx[v];int q=p;while(q&&ids[q-1]>v){ids[q]=ids[q-1];q--;}ids[q]=v;
 }
 u64 code=0;for(int i=0;i<cn;i++)code=(code<<7)+ids[i]+1;
 if(code<best)best=code;
}
/* The precise choice of representative is irrelevant for coverage.
   Every key explicitly packs a row-permuted set of column indices in
   increasing order in 7-bit fields. Keys fit in 63 bits. */
static u64 canonical(int *L,int t){
 cn=t;best=(u64)-1;
 for(int j=0;j<10;j++){lab[j]=0;for(int i=0;i<t;i++)lab[j]|=((L[i]>>j)&1)<<i;}
 for(int i=0;i<10;i++)for(int j=0;j<i;j++)metric[i][j]=metric[j][i]=__builtin_popcount(lab[i]^lab[j]);
 int perm[10]={0,1,2,3,4,5,6,7,8,9},start[11]={0,10};
 recCanon(0,perm,start);
 return best;
}
static int delta[126][126];
static void prep(){
 init();for(int i=0;i<126;i++)idx[M[i]]=idx[1023-M[i]]=i;
 for(int i=0;i<126;i++)for(int j=0;j<126;j++){
  int d=__builtin_popcount(M[i]^M[j]);delta[i][j]=d==2||d==8;
 }
}
#ifdef AUDIT
static int positive(int v){int t=v%257;return t<0?t+257:t;}
static int inverse(int v){
 int y=1;
 for(int k=255;k;k/=2){
  if(k&1)y=positive(y*v);
  v=positive(v*v);
 }
 return y;
}
/* Each t by t minor is a multiple of 2^(t-1). After division its
   absolute value is at most t^(t/2)/2^(t-1) < 77 for t <= 9.
   Ordinary elimination over F_257 thus suffices for rank and signs. */
static int basis(int *L,int t,int A[9][18]){
 for(int i=0;i<9;i++){
  for(int j=0;j<t;j++)A[i][j]=2*((L[j]>>i)&1)-1;
  for(int j=0;j<9;j++)A[i][t+j]=i==j;
 }
 int det=1;
 for(int i=0;i<t;i++){
  int p=8;while(p>=i&&!positive(A[p][i]))p--;
  if(p<i)return 0;
  if(p!=i)for(int k=0;k<9+t;k++){
   int tmp=A[i][k];A[i][k]=A[p][k];A[p][k]=tmp;
  }
  det=positive(det*A[i][i]); // row swap signs do not matter
  int div=inverse(A[i][i]);
  for(int k=0;k<9+t;k++)A[i][k]=positive(A[i][k]*div);
  for(int r=0;r<9;r++)if(r!=i){
   int v=A[r][i];for(int k=0;k<9+t;k++)A[r][k]=positive(A[r][k]-v*A[i][k]);
  }
 }
 int den=positive(det*inverse(1<<(t-1)));
 for(int i=0;i<9;i++)for(int j=t;j<t+9;j++)A[i][j]=positive(den*A[i][j]);
 return den>128?den-257:den;
}
#else
/* Fraction-free integer elimination. Each updated entry is a minor
   of a sign matrix augmented by identity columns, hence at most 19683
   in absolute value. The numerator also fits a signed 32-bit int. */
static int basis(int *L,int t,int A[9][18]){
 for(int i=0;i<9;i++){
  for(int j=0;j<t;j++)A[i][j]=2*((L[j]>>i)&1)-1;
  for(int j=0;j<9;j++)A[i][t+j]=i==j;
 }
 int den=1;
 for(int i=0;i<t;i++){
  int p=i;while(p<9&&!A[p][i])p++;if(p==9)return 0;
  if(p!=i)for(int j=0;j<9+t;j++){int tmp=A[i][j];A[i][j]=A[p][j];A[p][j]=tmp;}
  int pivot=A[i][i];
  for(int a=0;a<9;a++)if(a!=i){
   int d=A[a][i];
   for(int j=0;j<9+t;j++){
    long long num=(long long)pivot*A[a][j]-(long long)d*A[i][j];
    require(num%den==0);
    A[a][j]=(int)(num/den);
    require(A[a][j]>=-19683 && A[a][j]<=19683);
   }
  }
  den=pivot;
 }
 return den;
}
#endif
static int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a;}
static int absV(int a){return a<0?-a:a;}
static int coord(int *r,int m){
 int v=0;for(int j=0;j<9;j++)v+=m>>j&1?r[j]:-r[j];
#ifdef AUDIT
 v=positive(v);if(v>128)v-=257;
#endif
 return v;
}
static int freq[10],L[12],id[12],A[9][18];
static int oc[12],multi[12];
static u64 attempts,parents,ncirc,ngood,nneg,including;
static int maxlen=0;
static void report(int t){
 int V[12],R[24],nr=0,v=0;
 for(int i=0;i<t;i++){
  V[i]=oc[i]<0?1023-L[i]:L[i];v=gcd(v,absV(oc[i]));
 }
 for(int j=0;j<10;j++){
  int s=0; for(int i=0;i<t;i++)s+=((L[i]>>j)&1?1:-1)*oc[i];
  require(!s);
 }
 if(test5(V,t)){ngood++;return;}
 int n=0;
 for(int i=0;i<t;i++){
  multi[i]=absV(oc[i])/v;
  n+=multi[i];
  R[nr++]=V[i];if(multi[i]>=2)R[nr++]=V[i];
 }
 int mr=test5(R,nr);including+=mr;
 nneg++;if(n>maxlen)maxlen=n;
 {printf("C%d-%d-%d",t,n,mr);for(int i=0;i<t;i++)printf(" %d:%d",V[i],multi[i]);printf("\n");}
}
static int next_one(int t,int den,int j){
 attempts++;
 int s=0;
 for(int k=0;k<t;k++){
  if(id[k]==j)return 0;
  s+=delta[id[k]][j];
 }
 // Any independent or minimally dependent set has at least one
 // permissible last column. Every proper subset of a circuit is independent.
#ifdef AUDIT
 for(int k=0;k<t;k++)if(freq[k]+delta[id[k]][j]<s)return 0;
#else
 for(int k=0;k<t;k++)if(freq[k]+delta[id[k]][j]>s)return 0;
#endif
 parents++;
 L[t]=M[j];id[t]=j;
 for(int k=t;k<9;k++)if(coord(A[k]+t,M[j]))return 1;
 for(int k=0;k<t;k++){
  int c=coord(A[k]+t,M[j]);if(!c)return 0;
  oc[k]=-c;
 }
 oc[t]=den;ncirc++;report(t+1);
 return 0;
}
static u64 sizes[10]={0,16,16,64,1024,4096,32768,262144,2097152,16777216};
static u64 hash(u64 c){c^=c>>29;c*=0x9e3779b97f4a7c15ULL;c^=c>>32;return c;}
int main(void){
 prep();require(sizeof(u64)>=8 && sizeof(int)>=4);int max=10;
 u64 *cur=calloc(sizes[1],sizeof(u64)); require(cur!=NULL); cur[0]=1;
 for(int t=1;t<max;t++){
  u64 sz=t+1<max?sizes[t+1]:0,*next=sz?calloc(sizeof(u64),sz):NULL;
  if(sz&&!next)return 1;
  attempts=parents=ncirc=ngood=nneg=including=0;maxlen=0;
  int nb=0,nc=0;
  for(u64 h=0;h<sizes[t];h++)if(cur[h]){

   nb++; u64 c=cur[h];
   for(int j=t-1;j>=0;j--){id[j]=(c&127)-1;L[j]=M[id[j]];c>>=7;}
   int den=basis(L,t,A);if(!den){printf("invalid basis\n");return 2;}
   for(int j=0;j<t;j++){freq[j]=0;for(int k=0;k<t;k++)freq[j]+=delta[id[j]][id[k]];}
   for(int j=0;j<126;j++)if(next_one(t,den,j)&&next){
    u64 key=canonical(L,t+1),slot=hash(key)&(sz-1);
    while(next[slot]&&next[slot]!=key)slot=(slot+1)&(sz-1);
    if(!next[slot]){next[slot]=key;nc++;if(nc>sz*9/10){printf("full %d %d\n",t+1,nc);return 3;}}
   }
  }
  free(cur);cur=next;
  printf("t=%d bases=%d next=%d parents=%llu circ=%llu good=%llu except=%llu incl=%llu maxn=%d\n",t,nb,nc,parents,ncirc,ngood,nneg,including,maxlen);
  fflush(NULL);
 }
}
