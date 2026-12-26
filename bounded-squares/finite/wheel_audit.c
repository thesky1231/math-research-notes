/*
 * Independent wheel check from centered-root extrema and parities.
 * Compile as C99. The two arguments are M and the binary wheel file.
 * A row is read once, and each t in [0,M) is tested in increasing order.
 * No GPU, no stored array of all rows, no congruence solving for t.
 */
#ifdef __has_include
#if defined(_WIN64) && !__has_include(<stdio.h>)
#define DECLARE_WINDOWS_CRT 1
#endif
#endif
#ifdef DECLARE_WINDOWS_CRT
typedef struct _iobuf FILE;
extern int printf(const char *, ...);
extern int atoi(const char *);
extern FILE *fopen(const char *,const char *);
extern unsigned long long fread(void *,unsigned long long,unsigned long long,FILE *);
extern int fclose(FILE *);
extern int fseek(FILE *,long,int);
extern long ftell(FILE *);
enum {SEEK_SET=0, SEEK_END=2};
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef unsigned short cell;
typedef unsigned int index_t;
enum {MAX=15015,BOUND=33000};
static int extremum[BOUND],base[64],divisors[64],length;
static cell row[MAX];
static index_t offset[MAX+1];
static int init(int M){
    int cursor=0;
    for(int q=3;q<=M;q+=2)if(M%q==0){
        if(length>=64 || cursor+q>BOUND)return 0;
        divisors[length]=q;
        base[length++]=cursor;
        /* -1 means no root, MAX+1 means both parities, otherwise
           store the maximum absolute centered root. */
        for(int i=0;i<q;i++)extremum[cursor+i]=-1;
        for(int b=0;b<=q/2;b++){
            int pos=cursor+b*b%q;
            int v=extremum[pos];
            if(v<0 || (v<=MAX && (v&1)==(b&1)))extremum[pos]=b;
            else extremum[pos]=MAX+1;
        }
        cursor+=q;
    }
    return 1;
}

static int allowed(int s,int n){
    for(int k=0;k<length;k++){
        int q=divisors[k], v=extremum[base[k]+n%q];
        if(v<0)continue;
        int r=s%q;
        /* For both r +/- b modulo q to be even, neither can wrap.
           This is equivalent to b <= r, b < q-r and b = r (mod 2). */
        if(v>r || v>=q-r || ((v^r)&1))return 0;
    }
    return 1;
}

int main(int argc,char **argv){
    if(argc!=3 || sizeof(cell)!=2 || sizeof(index_t)!=4 || sizeof(int)!=4)return 1;
    int M=atoi(argv[1]);
    if(M<3 || M>MAX || !(M%2) || !init(M))return 2;
    FILE *f=fopen(argv[2],"rb");
    if(!f || fseek(f,-4L*(M+1),SEEK_END)!=0)return 3;
    long bytes=ftell(f);
    if(bytes<0 || bytes>2L*M*M || bytes%2 ||
       fread(offset,4,M+1,f)!=(index_t)(M+1) ||
       offset[0]!=0 || offset[M]!=(index_t)(bytes/2) || fseek(f,0,SEEK_SET)!=0)return 4;
    int smallest=M,largest=0;
    for(int s=0;s<M;s++){
        if(offset[s]>offset[s+1] || offset[s+1]-offset[s]>(index_t)M)return 5;
        int count=(int)(offset[s+1]-offset[s]);
        if(count<smallest)smallest=count;
        if(count>largest)largest=count;
        if(fread(row,2,count,f)!=(index_t) count)return 6;
        int idx=0;
        for(int t=0;t<M;t++){
            int present=idx<count && row[idx]==t;
            if(allowed(s,s*s+4*t+2)!=present){
                printf("Mismatch M=%d s=%d t=%d\n",M,s,t);return 7;
            }
            idx+=present;
        }
        if(idx!=count)return 8;
    }
    if(ftell(f)!=bytes || fclose(f)!=0)return 9;
    printf("M=%d, divisors=%d, checked=%d, retained=%u, shortest=%d, longest=%d\n",
           M,length,M*M,offset[M],smallest,largest);
    return 0;
}
