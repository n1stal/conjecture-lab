#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <algorithm>
using u=uint32_t;
using I=int64_t;
using Wide=__int128_t;
std::string str(Wide x) {
  if(!x) return "0";
  bool neg=x<0;
  if(neg)x=-x;
  std::string s;
  while(x){s.push_back('0'+x%10);x/=10;}
  if(neg)s.push_back('-');
  std::reverse(s.begin(),s.end());
  return s;
}
int main(int argc,char**argv){
  const int n=argc>1?std::stoi(argv[1]):22;
  assert(5<=n && n<=22);
  const u full=(1u<<n)-1;
  auto rot=[&](u x,int d)->u{return ((x>>d)|(x<<(n-d)))&full;};
  std::array<u,22> adj{};
  for(int i=0;i<n;++i)for(int d:{1,2})adj[i]|=(1u<<((i+d)%n))|(1u<<((i+n-d)%n));
  std::vector<I> tree(full+1),cnt(full+1),ords(full+1);
  I visits=0;
  for(u s=1;s<=full;++s){
    u can=s;
    for(u bits=s;bits;bits&=bits-1)can=std::min(can,rot(s,std::countr_zero(bits)));
    if(can<s){tree[s]=tree[can]; continue;}
    u seen=s&-s, next=seen;
    while(next){
      u neighbours=0;
      for(u b=next;b;b&=b-1)neighbours|=adj[std::countr_zero(b)];
      next=neighbours&s&~seen; seen|=next;
    }
    if(seen!=s)continue;
    int a[22]{},k=0;
    for(u b=s&(s-1);b;b&=b-1)a[k++]=std::countr_zero(b);
    I Q[22][22]{};
    for(int i=0;i<k;++i)for(int j=0;j<k;++j)
      Q[i][j]=(i==j)?std::popcount(s&adj[a[i]]):-(I)((adj[a[i]]>>a[j])&1u);
    I prev=1;
    for(int h=0;h<k-1;++h){
      const I p=Q[h][h]; assert(p>0);
      for(int i=h+1;i<k;++i)for(int j=i;j<k;++j){
        const Wide v=(Wide)Q[i][j]*p-(Wide)Q[i][h]*Q[h][j];
        assert(v%prev==0);
        const Wide x=v/prev; assert(x>=-(Wide(1)<<60)&&x<=(Wide(1)<<60));
        Q[i][j]=Q[j][i]=(I)x;
      }
      prev=p;
    }
    tree[s]=k?Q[k-1][k-1]:1;
    assert(tree[s]>0);
    ++visits;
  }
  for(u s=1;s<=full;++s){cnt[s]=tree[s];ords[s]=tree[s]*std::popcount(s);}
  for(int j=0;j<n;++j)for(u lo=0;lo<=full;lo+=2u<<j)for(u b=0;b<(1u<<j);++b){
    u x=lo+b,y=x+(1u<<j);
    cnt[y]+=cnt[x];ords[y]+=ords[x];
  }
  const I N=cnt[full], S=ords[full];
  std::cout<<"n "<<n<<" connected rotation representatives "<<visits<<" N "<<N<<" S "<<S<<"\n";
  for(int d=1;d<=n/2;++d){
    const u b=1u<<d;
    Wide inc=0,incord=0;
    for(u x=1;x<=full;x+=2)if(!(x&b)&&tree[x]){
      const u y=full^x;
      const I cv=cnt[y]-cnt[y^b],sv=ords[y]-ords[y^b];
      inc+=(Wide)tree[x]*cv;
      incord+=(Wide)tree[x]*(sv+(I)std::popcount(x)*cv);
    }
    if(d<=2){inc=-inc;incord=-incord;}
    const Wide delta=(Wide)N*incord-(Wide)S*inc;
    std::cout<<d<<" "<<str((Wide)N+inc)<<" "<<str((Wide)S+incord)<<" "<<str(delta)<<"\n";
  }
}
