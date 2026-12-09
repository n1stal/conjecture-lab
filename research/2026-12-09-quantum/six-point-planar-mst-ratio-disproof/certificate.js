// Exact standalone verifier. Run with Node or a JS engine supporting BigInt.
// No floating-point distance or tolerance is used.
const P=[[0n,0n],[-2n,0n],[-1n,-4n],[2n,2n],[5n,-3n],[-1n,3n]];
const insist=(v,msg)=>{if(!v)throw Error(msg)};
const E=[];
for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){
 const dx=P[i][0]-P[j][0],dy=P[i][1]-P[j][1],q=dx*dx+dy*dy;
 insist(q>0n,"distinct points");
 E.push({i,j,q});
}
E.sort((a,b)=>a.q<b.q?-1:a.q>b.q?1:a.i-b.i||a.j-b.j);
const expectedQ=[4n,8n,10n,10n,10n,17n,17n,20n,34n,34n,37n,45n,49n,58n,72n];
insist(E.every((e,i)=>e.q===expectedQ[i]),"distance list");
const bit=(m,i)=>(m>>i)&1;
function mst(m){
 const parent=[0,1,2,3,4,5],Q=[];
 function root(i){while(parent[i]!==i)i=parent[i];return i;}
 for(const {i,j,q} of E)if(bit(m,i)&&bit(m,j)){
   const a=root(i),b=root(j);
   if(a!==b){parent[a]=b;Q.push(q);}
 }
 const size=[0,1,2,3,4,5].reduce((s,i)=>s+bit(m,i),0);
 insist(Q.length===size-1,"connected induced complete graph");
 return Q;
}
const scale=10000n;
function isqrt(n){
 let a=0n,b=n+1n;
 while(b-a>1n){const m=(a+b)>>1n;if(m*m<=n)a=m;else b=m;}
 insist(a*a<=n&&(a+1n)*(a+1n)>n,"integer root");
 return a;
}
function L(q){return isqrt(scale*scale*q);}
function U(q){const l=L(q);return l*l===scale*scale*q?l:l+1n;}
const add=(Q,F)=>Q.reduce((s,q)=>s+F(q),0n);
const whole=mst(63);insist(whole.join(",")==="4,8,10,17,34","whole MST");
const lower=add(whole,L);insist(lower===179446n,"whole lower");
const expected=[162788,159450,170761,138218,162788,159450,151165,151165,161968,175887,179113,177016,177298,175887,174370,121140,162788,177298,177016,140736,162788,161968,151165,151165,159450,175887,176595,170761,159450,175887,147827].map(BigInt);
let max=0n,otherMax=0n,claimed=0n;
for(let m=1;m<32;m++){
 const a=mst(m),b=mst(63-m),u=add(a,U)+add(b,U);
 insist(a.length+b.length===4,"part cardinalities");
 insist(u===expected[m-1],"table "+m);
 insist(u<lower,"strict disproof "+m);
 if(u>max)max=u;
 if(m!==11&&u>otherMax)otherMax=u;
 if(m===11)claimed=add(a,L)+add(b,L);
}
insist(max===179113n&&lower-max===333n,"certificate margin");
insist(claimed>otherMax,"maximizing partition uniqueness");
console.log("PASS: 31 partitions, upper "+max+", lower "+lower+
 ", strict gap "+(lower-max)+", exact max partition mask11");