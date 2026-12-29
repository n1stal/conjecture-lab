const P=[[-8,0],[0,-1],[8,0],[5,4],[0,8],[-5,4]], F=[0,1];
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a), cross=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
function hull(X) {let x=Array.from(new Map(X.map(p=>[p+'',p])).values()).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);function h(x){let r=[];for(const p of x){while(r.length>1&&cross(r.at(-2),r.at(-1),p)<=0)r.pop();r.push(p)}return r.slice(0,-1)}return h(x).concat(h(x.reverse()))}
let faces=p=>p.map((u,i)=>{let v=p[(i+1)%p.length],a=v[1]-u[1],b=u[0]-v[0],g=gcd(a,b);a/=g;b/=g;return [a,b,a*u[0]+b*u[1]]});
function test(P,F,t,den,maxDepth){const D=2**maxDepth, H=hull(P.flatMap(p=>P.map(q=>[p[0]-q[0],p[1]-q[1]]))), N=faces(H), n=N.length;let level=[],id=0;const mk=(p,id)=>{let lo=[],hi=[];for(let [x,y,b] of N){let s=p.map(([u,v])=>x*u+y*v);lo.push(Math.min(...s));hi.push(Math.max(...s))}return {p,lo,hi,id}};const mid=(p,q)=>p.map((x,i)=>(x+q[i])/2),sc=p=>p.map(x=>D*x),G=sc(F);function children(c){if(c.k)return c.k;let [a,b,z]=c.p,ab=mid(a,b),az=mid(a,z),bz=mid(b,z);return c.k=[[a,ab,az],[ab,b,bz],[az,bz,z],[az,ab,bz]].map((p,j)=>mk(p,c.id*4+j))}
function apart(a,b){for(let j=0;j<n;j++)if(2*den*(a.hi[j]-b.lo[j])>=t*D*N[j][2])return true;return false}
function expand(l,out){function walk(acc,j){if(j===4){out.push(acc);return}for(let e of l[j])if((!acc.length||acc.at(-1).id<=e.id)&&acc.every(v=>apart(v,e)))walk([...acc,e],j+1)}walk([],0)}
let tri=P.map((a,i)=>mk([sc(a),sc(P[(i+1)%P.length]),G],i));expand([tri,tri,tri,tri],level);let counts=[level.length];
for(let s=1;s<=maxDepth&&level.length;s++){let out=[];for(let tuple of level)expand(tuple.map(children),out);level=out;counts.push(out.length)}return {N,H,counts}}
for(const [a,b,d] of [[247,200,9],[1231,1000,11],[16,13,9]]) console.log(a+"/"+b,JSON.stringify(test(P,F,a,b,d).counts));
let sq=[[-1,-1],[1,-1],[1,1],[-1,1]]; console.log("square-2-positive", JSON.stringify(test(sq,[0,0],2,1,3).counts));
