/* Exact integer coefficient tally for Malkoun 2019 four-point angular formula. Node.js, no dependencies. */
const result = (function(){

const n=4, E=[]; for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)E.push([a,b]);
const p=(xs)=>xs.length===0?[[]]:xs.flatMap((x,i)=>p(xs.filter((_,j)=>i!==j)).map(y=>[x,...y]));
const P=p([0,1,2,3]); const PS=Array.from({length:n},(_,a)=>p([0,1,2,3].filter(b=>a!==b)));
const H=a=>Math.floor(a/n), T=a=>a%n, alpha=a=>T(a)*n+H(a);
const SE=a=>{let i=E.findIndex(([b,c])=>Math.min(H(a),T(a))===b&&Math.max(H(a),T(a))===c)+1;return H(a)<T(a)?i:-i;};
function merge(A,B,m=1){for(let [k,x] of B)A.set(k,(A.get(k)||0)+m*x);return A;}
function dot(a,b){let z=[Math.abs(a),Math.abs(b)].sort((x,y)=>x-y);return [z.join(''),Math.sign(a*b)]}
function tri(a,b,c){let z=[Math.abs(a),Math.abs(b),Math.abs(c)],sgn=Math.sign(a*b*c);let inv=0;for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(z[i]>z[j])inv++;z.sort((x,y)=>x-y);return [z.join(''),sgn*((-1)**inv)]}
function mul(A,B){let C=new Map;for(let[k,x]of A)for(let[l,y]of B){let key=[...k.split('.'),...l.split('.')].filter(z=>z).sort().join('.');C.set(key,(C.get(key)||0)+x*y);}return C;}
function fac(A,key,sgn){return mul(A,new Map([[key,sgn]]));}
// trace product of Pauli matrices /2, for odd list one implicit i.
function tr(L){if(!L.length)return new Map([['',1]]);if(L.length===1)return new Map;
let C=new Map,k=L.length;
if(k%2===0){for(let j=1;j<k;j++){let [key,sign]=dot(L[0],L[j]);merge(C,fac(tr(L.slice(1,j).concat(L.slice(j+1))),key,sign*((-1)**(j+1))));}}
else {let [key,sign]=dot(L[0],L[1]);merge(C,fac(tr(L.slice(2)),key,sign));for(let j=2;j<k;j++){let [key,sign]=tri(L[0],L[1],L[j]);merge(C,fac(tr(L.slice(2,j).concat(L.slice(j+1))),key,sign*((-1)**j)));}}
return C;}
function traceproj(L){let C=new Map;for(let mask=0;mask<(1<<L.length);mask++){let r=L.filter((_,i)=>mask>>i&1);merge(C,tr(r));}return C;}
// Denom common 2^6 * c_n = 64*144. trace Pauli odd in reflected Bloch reversed order sign cancels, so use tr(L) as written.
let ALL=new Map, cycTypes={}, byType=new Map;
for(let s0 of PS[0])for(let s1 of PS[1])for(let s2 of PS[2])for(let s3 of PS[3]){
let S=[s0,s1,s2,s3];let sigma=(a,b)=>a*n+S[a][b-(b>a?1:0)];
let beta={},sign={};for(let [a,b] of E){let x=sigma(a,b),y=sigma(b,a);beta[x]=y;beta[y]=x;sign[x]=1;sign[y]=-1;}
let seen=new Set,A=new Map([['',1]]),type=[];
for(let x of Object.keys(beta).map(Number).sort((a,b)=>a-b)){if(seen.has(x))continue;let L=[],sgn=1,j=x;do{let y=beta[j],jp=alpha(y);L.push(SE(j));seen.add(j);seen.add(y);sgn*=sign[j]*Math.sign(SE(jp));j=jp;}while(j!==x);
type.push(L.length);A=mul(A,traceproj(L));for(let[k,v]of A)A.set(k,2*sgn*v);}
let t=type.sort((a,b)=>a-b).join(',');cycTypes[t]=(cycTypes[t]||0)+1;merge(ALL,A);if(!byType.has(t))byType.set(t,new Map);merge(byType.get(t),A);
}
// group avg normalize
function transform(key,pp){let sign=1,fs=[];for(let f of key.split('.').filter(Boolean)){let z=f.split('').map(Number).map(a=>{let [x,y]=E[a-1];return SE(pp[x]*n+pp[y]);});let [k,s]=z.length===2?dot(...z):tri(...z);sign*=s;fs.push(k);}return [fs.sort().join('.'),sign]}
function orbit(key){let vals=P.map(pp=>transform(key,pp)), min=vals.map(x=>x[0]).sort()[0], signs=vals.filter(x=>x[0]===min).map(x=>x[1]);return [min,signs.every(a=>a===signs[0])?signs[0]:0];}

function need(condition,reason){if(!condition)throw new Error(reason);}
const cols=["","12","12.35","16.25","12.35.46","124","125","12.345","12.456","125.34","12.56"];
const expectedRows=[
["6",440,144,1728,4800,1488,-3008,-1152,-2016,-1504,-1312,-2048,-576],
["1,5",288,384,3072,4224,768,0,-1536,-2016,-352,-544,-704,-192],
["2,4",144,192,1152,1344,480,-576,-384,-864,-576,-384,-480,96],
["3,3",92,112,576,576,240,-960,-128,-192,-384,-384,-384,192],
["1,1,4",108,480,2304,1152,96,0,-768,-1152,0,0,0,0],
["1,2,3",132,672,2304,1152,288,0,-384,-480,-192,-384,-288,384],
["2,2,2",10,48,192,192,48,-64,0,0,0,0,0,0],
["1,1,1,3",36,448,1152,0,0,0,-256,-192,0,0,0,0],
["1,1,2,2",33,528,960,384,48,0,0,0,0,0,0,96],
["1,1,1,1,2",12,384,384,0,0,0,0,0,0,0,0,0],
["1,1,1,1,1,1",1,64,0,0,0,0,0,0,0,0,0,0]
];
const expectedTotal=[3456,13824,13824,3456,-4608,-4608,-6912,-3008,-3008,-3904,0];
const total=Array(cols.length).fill(0);
for(let [ty,ALL]of byType){
  // i implicit per triple; eliminate two triple factors i^2 by -Gram det.
for(let [key,x] of [...ALL]){let fs=key.split('.');if(fs.filter(k=>k.length===3).length===2){let [a,b]=fs.map(k=>k.split('').map(Number));ALL.delete(key);for(let pp of p(b)){let s=0;for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)if(b.indexOf(pp[i])>b.indexOf(pp[j]))s++;let ks=a.map((u,i)=>dot(u,pp[i])[0]).sort().join('.');ALL.set(ks,(ALL.get(ks)||0)-x*((-1)**s));}}}

  let ORB=new Map;for(let[k,x]of ALL){let[z,sgn]=orbit(k);ORB.set(z,(ORB.get(z)||0)+sgn*x);}
  let row=expectedRows.find(x=>x[0]===ty);
  need(row!==undefined&&row[1]===cycTypes[ty],"cycle count "+ty);
  for(let[k,v]of ORB)need(!v||cols.includes(k),"unexpected coefficient "+k);
  for(let i=0;i<cols.length;i++){let a=ORB.get(cols[i])||0;need(a===row[i+2],"coefficient "+ty+" "+cols[i]);total[i]+=a;}
}
need(Object.keys(cycTypes).length===11,"cycle partitions");
need(Object.values(cycTypes).reduce((a,b)=>a+b,0)===1296,"permutation total");
need(total.every((v,i)=>v===expectedTotal[i]),"total coefficient");
const eq=(src,perm,dst,sgn)=>{let[k,s]=transform(src,perm.map(x=>x-1));need(k===dst&&s===sgn,"orbit "+src);};
eq("13.24.56",[1,2,4,3],"12.35.46",-1);
eq("134.56",[4,2,3,1],"12.345",1);
eq("123.45",[1,2,4,3],"123.45",-1);
eq("15.234",[2,1,4,3],"12.345",1);
eq("134.25",[1,2,4,3],"125.34",1);

// Exact rational arithmetic for the Euler-brick averages.
const X=[[0,0,0],[44,0,0],[0,117,0],[0,0,240]];
const lengths=[44,117,240,125,244,267];
for(let e=0;e<6;e++){let[a,b]=E[e];need(X[b].reduce((z,t,i)=>z+(t-X[a][i])**2,0)===lengths[e]**2,"length");}
let gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
let f=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);let g=gcd(a,b);return [a/g,b/g];};
let add=([a,b],[c,d])=>f(a*d+b*c,b*d),rMul=([a,b],[c,d])=>f(a*c,b*d),neg=([a,b])=>[-a,b],sum=A=>A.reduce(add,f(0));
function vv(i,j){let z=X[j].map((a,k)=>a-X[i][k]);let e=E.findIndex(([a,b])=>a===Math.min(i,j)&&b===Math.max(i,j));return z.map(a=>f(a,lengths[e]));}
const rdot=(a,b)=>sum(a.map((t,i)=>rMul(t,b[i])));
const rtri=(a,b,c)=>sum([[0,1,2],[1,2,0],[2,0,1]].flatMap(([i,j,k])=>[rMul(a[i],rMul(b[j],c[k])),neg(rMul(a[i],rMul(b[k],c[j])))]));
function av(spec){return rMul(f(1,24),sum(P.map(pp=>spec.map(a=>{let m=a.map(e=>{let[i,j]=e.split('').map(Number);return vv(pp[i-1],pp[j-1]);});return m.length===2?rdot(...m):rtri(...m)}).reduce(rMul,f(1)))));}
const A=av([['12','13','24']]), B=av([['12','14','23'],['24','34']]);
const ratEq=([a,b],[c,d])=>a*d===b*c;
need(ratEq(A,f(-3,54290))&&ratEq(B,f(0)),"brick averages");
need(ratEq(rMul(f(-3,4),add(A,B)),f(9,217160)),"true imaginary part");
need(ratEq(rMul(f(-1,32),add(A,B)),f(3,1737280)),"printed imaginary part");
return {pass:true,permutations:1296,integerDenominator:9216,total,brickA:A.map(String),brickB:B.map(String)};

})();
console.log(JSON.stringify(result));
