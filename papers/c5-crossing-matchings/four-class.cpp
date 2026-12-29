#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
struct P {long long x,y;};
long long det(P a,P b,P c){return (b.x-a.x)*(c.y-a.y)-(b.y-a.y)*(c.x-a.x);}
using O=array<int,10>;
using E=array<pair<int,int>,5>;
struct Pat {O colors;E e;};
vector<Pat> pats;
void make(O p,E e,int d,int used) {
 if(d==5){pats.push_back({p,e});return;}
 int l=0;while(used&(1<<l))l++;for(int q=l+1;q<10;q++)if(!(used>>q&1)&&p[l]!=p[q]){e[d]={l,q};make(p,e,d+1,used|1<<l|1<<q);}
}
int main(){
 O p;E e;
 for(int a=0;a<=5;a++)for(int b=0;b<=5;b++)for(int c=0;c<=5;c++){
  int d=10-a-b-c;if(d<0||d>5)continue;
  fill(p.begin(),p.begin()+a,0);fill(p.begin()+a,p.begin()+a+b,1);fill(p.begin()+a+b,p.begin()+a+b+c,2);fill(p.begin()+a+b+c,p.end(),3);make(p,e,0,0);
 }
 cerr<<"patterns "<<pats.size()<<'\n';
 for(auto X:{array<P,4>{{{0,0},{6,0},{6,6},{0,6}}},array<P,4>{{{0,0},{6,0},{0,6},{2,2}}}}){
  array<vector<array<int,4>>,4> S;
  array<array<int,4>,4> ij;
  for(int i=0;i<4;i++){
    set<array<int,4>> V;
    for(int u=-50;u<=50;u++)for(int v=-50;v<=50;v++){
       array<int,4> s{};bool ok=true;
       for(int j=0;j<4;j++)if(i!=j){auto w=det(X[i],{X[i].x+u,X[i].y+v},X[j]);if(!w)ok=false;s[j]=w>0?1:-1;}
       int t=i==0?1:0;
       if(ok&&s[t]==1)V.insert(s);
    }
    S[i].assign(V.begin(),V.end());assert(S[i].size()==3);
  }
  int pass=0,fail=0; long long checked=0;
  for(auto a:S[0])for(auto b:S[1])for(auto c:S[2])for(auto d:S[3]){
    ij={a,b,c,d};
    auto ori=[&](O const& C,int i,int j,int k)->int{
      int a=C[i],b=C[j],c=C[k];
      if(a!=b&&b!=c&&a!=c)return det(X[a],X[b],X[c])>0?1:-1;
      if(a==b)return i<j?ij[a][c]:-ij[a][c];
      if(a==c)return k<i?ij[a][b]:-ij[a][b];
      assert(b==c);
      return j<k?ij[b][a]:-ij[b][a];
    };
    bool hit=false;
    for(auto const& p:pats){
      checked++;
      array<int,5> g{};bool ok=true;
      for(int i=0;i<5&&ok;i++){
        auto [a,b]=p.e[i];
        for(int j=i+1;j<5;j++){
          auto [c,d]=p.e[j];bool cr=ori(p.colors,a,b,c)!=ori(p.colors,a,b,d)&&ori(p.colors,c,d,a)!=ori(p.colors,c,d,b);
          if(cr){if(++g[i]>2||++g[j]>2){ok=false;break;}}
        }
        if(g[i]!=2)ok=false;
      }
      if(ok){hit=true;break;}
    }
    if(hit)pass++;
    else {
      fail++;
      for(auto a:ij){for(auto b:a)cout<<b<<",";cout<<" ";}
      cout<<'\n';
    }
  }
  cerr<<"type "<<X[3].x<<","<<X[3].y<<" hit "<<pass<<" absent "<<fail<<" checked "<<checked<<'\n';
 }
}
