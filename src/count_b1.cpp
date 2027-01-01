// For each cube, count the blocks B_i (i = 1,2,3) that contain 0 with link P_i and
// avoid the edges of B0 and the other pentagons. Exploration only, not part of a proof.
// usage: count_b1 < "index e1a e1b ..." lines (61 integers each)
#include <cstdio>
int main(){ int c; while(scanf("%d",&c)==1){ unsigned a[21]; for(int v=0;v<21;v++)a[v]=((1u<<21)-1)&~(1u<<v);
  auto del=[&](int x,int y){a[x]&=~(1u<<y);a[y]&=~(1u<<x);};
  for(int i=0;i<30;i++){int x,y; if(scanf("%d %d",&x,&y)!=2)return 1; del(x,y);}
  for(int i=1;i<4;i++)for(int j=0;j<5;j++)del(5*i+1+j,5*i+1+(j+1)%5);
  printf("cube %2d:",c);
  for(int i=1;i<4;i++){int p[5],q[5];unsigned P=1;for(int j=0;j<5;j++){p[j]=5*i+1+j;P|=1u<<p[j];} long n=0;
    auto rec=[&](auto&&self,int j,unsigned used)->void{
      if(j==5){ if(!(a[q[4]]>>q[0]&1))return; n+=__builtin_popcount(a[q[0]]&a[q[1]]&a[q[2]]&a[q[3]]&a[q[4]]&~used); return;}
      unsigned m=a[p[j]]&a[p[(j+1)%5]]&~used; if(j)m&=a[q[j-1]];
      for(;m;m&=m-1){q[j]=__builtin_ctz(m);self(self,j+1,used|1u<<q[j]);}};
    rec(rec,0,P); printf("  B%d %7ld",i,n);}
  puts("");}}
