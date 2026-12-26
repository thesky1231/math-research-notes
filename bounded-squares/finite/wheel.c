/*
  Build a wheel of candidate t mod M at every s mod M, where n=s*s+4*t+2.
  A t is excluded exactly if some odd divisor q>1 of M divides
  4*t+2+2*s*j-j*j at an odd 1<=j<q. All integers are 32-bit or smaller.
  Write a little-endian directory and 16-bit residues on a little-endian host.
*/
#ifdef _WIN32
extern int printf(const char *,...);
extern void *fopen(const char *,const char *);
extern unsigned long long fwrite(const void *, unsigned long long, unsigned long long, void *);
extern int fclose(void *);
extern int atoi(const char *);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
typedef unsigned int u32;
typedef unsigned short u16;
#define MAXM 65535
static unsigned char banned[MAXM];
static u32 start[MAXM+1], divs[MAXM];
static u16 values[MAXM];
int main(int argc, char **argv) {
    if (argc!=4 || sizeof(u32)!=4 || sizeof(u16)!=2) return 1;
    int M=atoi(argv[1]), all=atoi(argv[3]);
    if (M<3 || M>MAXM || M%2==0) return 2;
    u32 nd=0;
    for (int q=3;q<=M;q+=2) if(M%q==0)divs[nd++]=q;
    void *out=fopen(argv[2],"wb");
    if(!out)return 3;
    int min=M,max=0;
    for(int s=0;s<M;s++){
        for(int i=0;i<M;i++)banned[i]=0;
        for(int k=0;k<(int)nd;k++){
            int q=(int)divs[k];
            int r=s%q;
            int x=4*q-1-2*r;
            while(x%4) x+=q;
            x=(x/4)%q;
            for(int j=1; j<q; j+=2){
                for(int v=x;v<M;v+=q)banned[v]=1;
                x+=j+1-r;
                if(x>=q)x-=q;
                if(x<0)x+=q;
            }
            /* Optionally exclude nonzero squares modulo selected prime divisors.
               This mode needs an external proof at the inspected height. */
            if(all>=q){
                int prime=1;
                for(int a=3;a*a<=q;a+=2)if(q%a==0){prime=0;break;}
                if(!prime)continue;
                for(int j=1;j<=q/2;j++){
                    int u=(int)(((long long)j*j-(long long)r*r-2)%q);
                    if(u<0)u+=q;
                    while(u%4)u+=q;
                    for(int v=u/4;v<M;v+=q)banned[v]=1;
                }
            }
        }
        int cnt=0;
        for(int v=0;v<M;v++)if(!banned[v])values[cnt++]=(u16)v;
        if(cnt<min)min=cnt;
        if(cnt>max)max=cnt;
        if(fwrite(values,2,cnt,out)!=(u32)cnt)return 4;
        start[s+1]=start[s]+cnt;
    }
    if(fwrite(start,4,M+1,out)!=(u32)(M+1))return 5;
    if(fclose(out))return 6;
    printf("M=%d, divisors=%d, survivors=%u, min=%d, max=%d\n",M,nd,start[M],min,max);
    return 0;
}
