// Run with Node.js. All mathematical arithmetic uses BigInt directed intervals.
const result=(function(){
// Exact directed fixed-point arithmetic; no floating point arithmetic in certificate.
const Q=10n**14n;
function floor(a,b){if(b<=0n)throw Error("den");return a>=0n?a/b:-((-a+b-1n)/b);}
function ceil(a,b){return -floor(-a,b);}
function rat(a,b=1n){a=BigInt(a);b=BigInt(b);return [floor(a*Q,b),ceil(a*Q,b)];}
const min=x=>x.reduce((a,b)=>a<b?a:b),max=x=>x.reduce((a,b)=>a>b?a:b);
function add(x,y){return[x[0]+y[0],x[1]+y[1]]}
function neg(x){return[-x[1],-x[0]]}
function sub(x,y){return add(x,neg(y))}
function mul(x,y){let z=x.flatMap(a=>y.map(b=>a*b));return[floor(min(z),Q),ceil(max(z),Q)]}
function div(x,y){if(y[0]<=0n)throw Error("nonpositive div");let lo=[],hi=[];for(let a of x)for(let b of y){lo.push(floor(a*Q,b));hi.push(ceil(a*Q,b));}return[min(lo),max(hi)]}
function sum(...xs){return xs.reduce(add,rat(0))}
function prod(...xs){return xs.reduce(mul,rat(1))}
function sq(x){return mul(x,x)}
function isqrt(n){if(n<0n)throw Error("sqrt");if(n<2n)return n;let x=1n<<BigInt((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
function sqrt(x){if(x[0]<0n)throw Error("negative sqrt");return[isqrt(x[0]*Q),isqrt(x[1]*Q)+1n]}
function log(y){let z=div(sub(y,rat(1)),add(y,rat(1)));if(z[0]<0n||z[1]>=Q)throw Error("log range");let z2=sq(z),t=z,s=rat(0),N=180;for(let j=0;j<N;j++){s=add(s,div(t,rat(2*j+1)));t=mul(t,z2)}let tail=div(t,prod(rat(2*N+1),sub(rat(1),z2)));return mul(rat(2),[s[0],s[1]+tail[1]])}
function atan(z){if(z[0]<0n||z[1]>=Q)throw Error("atan range");let z2=sq(z),t=z,s=rat(0),N=30;for(let j=0;j<N;j++){let term=div(t,rat(2*j+1));s=j%2?sub(s,term):add(s,term);t=mul(t,z2)}let rest=div(t,rat(2*N+1));return [s[0],s[1]+rest[1]]}
function edge(x){let t=sqrt(sub(sq(x),rat(1)));return mul(t,log(add(x,t)))}
function tri(x,y,z){let delta=sqrt(sub(add(rat(1),prod(rat(2),x,y,z)),sum(sq(x),sq(y),sq(z))));return prod(rat(2),delta,atan(div(delta,sum(rat(1),x,y,z))))}
const a=rat(-2559,440), b=rat(9,22), R=rat(5,4), S=rat(101,20), U=rat(3713,3200), T=rat(7723,800);
const Er=edge(R), Es=edge(S), Eu=edge(U), Et=edge(T);
const Tr=tri(R,R,U), Ts=tri(R,S,T), Tu=tri(U,U,U), Tt=tri(U,T,T);
const c1=rat(1059,220),
 c2=mul(rat(-3),sum(prod(a,sum(prod(rat(3),Er),prod(b,Es))),prod(rat(3),Eu),prod(rat(3),b,Et))),
 c3=mul(rat(-8),sum(prod(a,sum(prod(rat(3),Tr),prod(rat(3),b,Ts))),Tu,prod(rat(3),b,Tt)));
const disc=sum(prod(sq(c1),sq(c2)),prod(rat(-4),c2,c2,c2),prod(rat(-4),c1,c1,c1,c3),prod(rat(-27),c3,c3),prod(rat(18),c1,c2,c3));
function contains(x,l,u){return x[0]>=l[1]&&x[1]<=u[0]}
if(!contains(c2,rat(103,100),rat(105,100)))throw Error("c2 bound");
if(!contains(c3,rat(64,1000),rat(68,1000)))throw Error("c3 bound");
if(disc[1]>=-Q)throw Error("discriminant");
const all={Er,Es,Eu,Et,Tr,Ts,Tu,Tt,c1,c2,c3,disc};
return Object.fromEntries(Object.entries(all).map(([k,v])=>[k,v.map(String)]));
})();
console.log(JSON.stringify(result,null,2));
