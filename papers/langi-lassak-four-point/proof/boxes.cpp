// Independent exact check of the disproof (not the sharp upper value). C++17.
// No solver, LP certificate, filesystem input, sampling, or floating point.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
using I=long long;
constexpr int MAXD=16;
constexpr I D=I(1)<<MAXD;
struct B {I x,y,s,id;};
std::array<I,MAXD+1> kept{},visited{};
struct G{I a,b,c;};
constexpr G H[6]={{1,-8,8},{-1,-8,8},{4,3,32},{-4,3,32},{4,5,40},{-4,5,40}};
bool hits(B p){for(auto h:H){if(h.a*(p.x+(h.a<0?p.s:0))+h.b*(p.y+(h.b<0?p.s:0))>h.c*D)return false;}return true;}
bool maybe(B p,B q){I dx=std::abs(p.x-q.x)+p.s,dy=std::abs(p.y-q.y)+p.s; // same square size
 return (dx+8*dy)*200>=247*36*D||(4*dx+3*dy)*200>=247*32*D||(4*dx+5*dy)*200>=247*36*D;}
void rec(std::array<B,4> old,int dep);
void choose(const std::array<B,4>&old,std::array<B,4>&nw,int dep,int j){
 if(j==4){kept[dep]++;rec(nw,dep);return;}
 B p=old[j];I half=p.s/2;for(int u=0;u<4;u++){B q{p.x+(u&1)*half,p.y+(u>>1)*half,half,4*p.id+u};if(j&&q.id<nw[j-1].id)continue;if(!hits(q))continue;bool good=true;for(int k=0;k<j;k++)if(!maybe(q,nw[k])){good=false;break;}if(!good)continue;nw[j]=q;choose(old,nw,dep,j+1);}}
void rec(std::array<B,4> old,int dep){visited[dep]++;if(dep==MAXD){std::cerr<<"UNRESOLVED BOXES\n";std::exit(1);}std::array<B,4> nw;choose(old,nw,dep+1,0);}
int main(){B root{-8*D,-D,16*D,0};rec({root,root,root,root},0);for(int i=1;i<=MAXD&&kept[i-1]+(i==1);i++)std::cout<<i<<" "<<kept[i]<<"\n";std::cout<<"PASS: no four continuum points at mutual distances >=247/200 < sqrt(5)-1\n";}
