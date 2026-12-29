#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using U=uint32_t;
inline U bit(int i){return U(1)<<i;}
inline U low(U m){return m&-m;}
inline int pos(U m){return __builtin_ctz(m);}
inline int pop(U m){return __builtin_popcount(m);}
struct G {
 int n; U all; std::vector<U> e;
 explicit G(int n_):n(n_),all(bit(n)-1),e(n){}
 void add(int i,int j){e[i]|=bit(j);e[j]|=bit(i);}
 bool clique(U s)const{for(U x=s;x;x-=low(x))if((e[pos(x)]&s)!=(s^low(x)))return false;return true;}
 bool chordal()const{for(U a=all;a;){U m=a;while(m&&!clique(e[pos(m)]&a))m-=low(m);if(!m)return false;a-=low(m);}return true;}
 bool strongly()const{for(U a=all;a;){U m=a;for(;m;m-=low(m)){
  int v=pos(m);bool yes=true;U nv=(e[v]|bit(v))&a;for(U l=nv;l&&yes;l-=low(l))for(U r=l-low(l);r;r-=low(r)){
    U x=(e[pos(l)]|low(l))&a,y=(e[pos(r)]|low(r))&a;if((x&~y)&&(y&~x)){yes=false;break;}}
  if(yes)break;
 }if(!m)return false;a-=low(m);}return true;}
 bool bull()const{for(int i=0;i<n;i++)for(U s=e[i]&~(bit(i+1)-1);s;s-=low(s)){
  int j=pos(s);for(U t=e[i]&e[j]&~(bit(j+1)-1);t;t-=low(t)){
   int k=pos(t);U tri=bit(i)|bit(j)|bit(k),p=e[i]&~(e[j]|e[k]|tri),q=e[j]&~(e[i]|e[k]|tri),r=e[k]&~(e[i]|e[j]|tri);
   for(;p;p-=low(p))if((q|r)&~e[pos(p)])return true;
   for(;q;q-=low(q))if(r&~e[pos(q)])return true;
  }}return false;}
};
G readg6(const std::string&s){G g(s[0]-63);unsigned z=0;for(int j=1;j<g.n;j++)for(int i=0;i<j;i++,z++)if(((s[1+z/6]-63)>>(5-z%6))&1)g.add(i,j);return g;}
struct D {
 const G&g;std::vector<U> any,first;std::vector<int> p;std::vector<bool> cyc;
 explicit D(const G&g_):g(g_),any(g.all+1),first(g.all+1),p(g.all+1),cyc(g.all+1){
  for(U a=1;a<=g.all;a++){
   U l=low(a);if(a==l){p[a]=1;any[a]=first[a]=l;continue;}
   for(U s=a;s;s-=low(s)){
    const U t=low(s);int i=pos(s);if(any[a^t]&g.e[i])any[a]|=t;
    if(t!=l&&(first[a^t]&g.e[i]))first[a]|=t;
   }
   if(pop(a)>=3)cyc[a]=(first[a]&g.e[pos(a)])!=0;
   if(any[a]){p[a]=1;continue;}p[a]=pop(a);
   for(U t=(a^l);;t=(t-1)&(a^l)){
     if(any[t|l]&&p[a^(t|l)]+1<p[a])p[a]=p[a^(t|l)]+1;
     if(!t||p[a]==2)break;
   }
  }
 }
 bool reachext(U s)const{for(U u=g.all^s;u;u-=low(u))if(cyc[s|low(u)])return true;return false;}
 bool matchext(U s)const{for(U u=g.all^s;u;u-=low(u))if(p[s|low(u)]<=p[s])return true;return false;}
};
G h3(){G g(15); // 0,1,2=x1,x2,x3. 3..9=u1,u2,u3,z,v3,v2,v1.
 for(int x=0;x<3;x++)for(int y=x+1;y<10;y++)g.add(x,y);
 for(int x=3;x<9;x++)g.add(x,x+1);
 int a[5]={0,1,2,0,1},b[5]={3,4,5,9,8};for(int c=0;c<5;c++){g.add(a[c],10+c);g.add(b[c],10+c);}return g;
}
G fork(){G g(12);int bag[12]={0,0,0,1,1,2,2,3,3,4,5,6};auto adjacent=[](int x,int y){return x==y||(x==0&&1<=y&&y<=3)||(1<=x&&x<=3&&y==x+3);};for(int i=0;i<12;i++)for(int j=i+1;j<12;j++)if(adjacent(bag[i],bag[j]))g.add(i,j);return g;}
void run(const char*fn){
 std::ifstream ft(fn);if(!ft){std::cerr<<"missing "<<fn<<"\n";std::exit(2);}std::string s;long seen=0,chord=0,accepted=0,ham=0,cyclechecks=0,coverchecks=0,local=0;int n=0;
 while(std::getline(ft,s)){
  if(s.empty()||s.rfind(">>",0)==0)continue; G g=readg6(s);n=g.n;seen++;
  if(!g.chordal())continue;chord++;if(g.bull())continue;accepted++;
  D d(g);if(d.cyc[g.all])ham++;
  for(U x=0;x<g.all;x++){
   coverchecks++;if(!d.matchext(x)){local++;if(d.p[g.all]<=d.p[x]){std::cerr<<"ACCESS FAIL "<<s<<" "<<x<<"\n";std::exit(1);}}
   if(!d.cyc[g.all]||!d.cyc[x])continue;cyclechecks++;
   if(!d.reachext(x)){std::cerr<<"CYCLE FAIL "<<s<<" "<<x<<"\n";std::exit(1);}
  }
 }
 std::cout<<fn<<" n="<<n<<" graphs="<<seen<<" chordal="<<chord<<" bullfree_chordal="<<accepted<<" Hamiltonian="<<ham<<" cycle_subsets="<<cyclechecks<<" cover_subsets="<<coverchecks<<" locked_cover_subsets="<<local<<"\n";
}
int main(int argc,char**argv){for(int i=1;i<argc;i++)run(argv[i]);
 {G g=h3();D d(g);U c=g.all^bit(6)^bit(7);assert(g.bull()&&g.chordal()&&g.strongly()&&d.cyc[g.all]&&d.cyc[c]&&!d.reachext(c));std::cout<<"LSS H3 negative: n=15 strong chordal and Hamiltonian, bull present, 13-vertex cycle cannot add z or v3.\n";}
 {G g=fork();D d(g);assert(g.chordal()&&!g.bull()&&d.cyc[g.all]);long cycle=0,cover=0;for(U x=0;x<g.all;x++){cover++;assert(d.matchext(x)||d.p[g.all]>d.p[x]);if(d.cyc[x]){cycle++;assert(d.reachext(x));}}std::cout<<"Thick fork: n=12, three leaves form asteroidal triple, Hamiltonian, cycle_subsets="<<cycle<<" cover_subsets="<<cover<<".\n";}
}
