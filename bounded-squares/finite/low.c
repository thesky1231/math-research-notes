/* Direct check of the first range, independent of the wheel.
   For each odd Q <= 511 store all roots of every n mod Q.
   For the residue class n-s^2 = 2 mod 4 check actual integer witnesses.
   Every leftover is checked directly by a monotone two-pointer search.
*/
#ifdef _WIN32
extern int printf(const char *,...);
#else
#include <stdio.h>
#endif
#define D 511
#define END 15015
static int first[D+1][D+1],link[D+1][D+1];
static int covered(int n,int s){
    /* For each 0 <= y <= s, find x,z with x^2 = n-y^2 + z^2. */
    for(int y=0;y<=s;y++){
        int x=0;
        for(int z=0;z<=s;z++){
            int a=n-y*y+z*z;
            while(x<=s && x*x<a)x++;
            if(x>s) break;
            if(x*x==a)return 1;
        }
    }
    return 0;
}
int main(void){
    if(sizeof(int)<4)return 1;
    int count=0,last=0;
    printf("Positive exceptions up to 6563:\n");
    for(int s=1;s<=81;s++){
        for(int n=s*s;n<=(s*s+2*s)&&n<=6563;n++)if(!covered(n,s)){
            count++;last=n;printf(" %d",n);
        }
    }
    printf("\nNumber of exceptions %d, last %d\n",count,last);
    if(count!=77||last!=6563)return 2;
    for(int q=3;q<=D;q+=2){
        for(int x=0;x<q;x++)first[q][x]=-1;
        for(int x=0;x<q;x++){
            int z=x*x%q;
            link[q][x]=first[q][z];
            first[q][z]=x;
        }
    }
    int residual=0, cells=0, maxq=0;
    for(int s=81;s<END;s++){
        for(int d=2;d<=2*s;d+=4){
            int n=s*s+d;
            if(n<=6563)continue;
            cells++;
            for(int q=3;q<=s && q<=D;q+=2){
                for(int b=first[q][n%q];b>=0;b=link[q][b]){
                    int j=(s-b)%q;
                    if(!(j%2))continue;
                    int y=s-j,c=(n-y*y)/q;
                    int x=(c+q)/2,z=(c-q)/2;
                    if(x>s||z< -s||z>s||x*x+y*y-z*z!=n)return 3;
                    if(q>maxq)maxq=q;
                    goto hit;
                }
            }
            residual++;
            if(!covered(n,s)){
                printf("Exception %d\n",n);
                return 4;
            }
            hit:;
        }
    }
    printf("6563<n<%d^2: %d cells, largest modulus %d, %d direct fallback tests, no exceptions.\n",
           END,cells,maxq,residual);
    return 0;
}
