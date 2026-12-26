/*
  Independent verifier for the unconditional wheel. For each actual row (s,t)
  determine which divisors of M have a square root with s-b odd modulo q.
  Use root lists indexed by n mod q. Check every included and excluded entry.
*/
#ifdef _WIN32
extern void *fopen(const char *,const char *);
extern unsigned long long fread(void *,unsigned long long, unsigned long long,void *);
extern int fgetc(void *);
extern int fclose(void *);
extern int printf(const char *,...);
extern int atoi(const char *);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef unsigned int u32;
typedef unsigned short u16;
#define MAXM 65535
#define MAXCOMB 35000000
#define MAXSUM 650000
static u16 wheel[MAXCOMB];
static int offsets[MAXM+1];
static int q[1024],index0[1024],head[MAXSUM],next[MAXSUM];
static int count;
static int admissible(int s,int t,int n){
    for(int k=0;k<count;k++){
        int a=q[k], c=index0[k], m=n%a;
        for(int b=head[c+m];b>=0;b=next[c+b]){
            int j=(s-b)%a;
            if(j<0)j+=a;
            if(j%2==1)return 0;
        }
    }
    (void)t;
    return 1;
}

int main(int argc,char **argv){
    if(argc!=4||sizeof(int)!=4||sizeof(u16)!=2)return 1;
    int M=atoi(argv[1]),len=atoi(argv[3]);
    if(M<3||M>MAXM||len<0||len>MAXCOMB)return 2;
    void *f=fopen(argv[2],"rb");
    if(!f||fread(wheel,2,len,f)!=(u32)len||fread(offsets,4,M+1,f)!=(u32)(M+1))return 3;
    if(fgetc(f)!=-1||fclose(f)!=0||offsets[0]!=0||offsets[M]!=len)return 4;
    int h=0;
    for(int a=3;a<=M;a+=2)if(M%a==0){
        if(h+a>MAXSUM||count>=1024)return 5;
        q[count]=a; index0[count++]=h;
        for(int i=0;i<a;i++)head[h+i]=-1;
        for(int i=0;i<a;i++){
            u32 m=(u32)i*i%a;
            next[h+i]=head[h+m]; head[h+m]=i;
        }
        h+=a;
    }
    for(int s=0;s<M;s++){
        int i=offsets[s];
        if(i<0||i>offsets[s+1]||offsets[s+1]>len)return 6;
        for(int t=0;t<M;t++){
            int n=(int)(((long long)s*s+4*t+2)%M);
            int found=(i<offsets[s+1]&&wheel[i]==t);
            if(found!=admissible(s,t,n)){printf("different at %d %d\n",s,t);return 7;}
            i+=found;
        }
        if(i!=offsets[s+1])return 8;
    }
    printf("Checked all %llu pairs at M=%d, %d retained.\n",(unsigned long long)M*M,M,len);
    return 0;
}
