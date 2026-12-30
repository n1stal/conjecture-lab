#include <cstdio>
#include <vector>
#include <algorithm>
#include <climits>
#include <cassert>
using I=long long;
int main(){
 const int M=4200*4200; const I a=314159,b=400000;
 // Jacobi's two-square theorem counts all ordered signed representations/4.
 std::vector<short> c(M+1,0);
 for(int d=1;d<=M;d+=2){int sign=(d%4==1)?1:-1;for(int z=d;z<=M;z+=d)c[z]+=sign;}
 for(int t=1;t*t<=M;++t) --c[t*t]; // remove four axial points
 I nQ=0,yQ=0,env=0,marginMin=LLONG_MAX,at=0,candidateCt=0,integerCt=0,below=0;
 int y=0;
 for(int x=1;x<=M;++x){
  assert(c[x]>=0);nQ+=c[x];
  while(y+1<=4*x/9){++y; env=std::max(env,a*y-b*yQ);yQ+=c[y];}
  const I mx=std::max(9*env,4*a*x-9*b*yQ);
  const I df=9*(a*x-b*nQ)-mx;
  if(x>=441){
    ++integerCt;candidateCt+=(x==441||c[x]>0); if(df<marginMin){marginMin=df;at=x;}
    assert(df>0);
  } else if(c[x]&&df<=0) ++below;
 }
 printf("every integer=%lld candidate=%lld min9scaled=%lld at=%lld low adverse jumps=%lld\n",integerCt,candidateCt,marginMin,at,below);
}
