"use strict";
// Standalone: node acyclic-root-check.js
function run(){

const assert=(ok,msg)=> {if(!ok)throw Error(msg);};
const C2=n=>n*(n-1n)/2n;
const pmul=(A,B,ops)=>{const out=new Array(A.length+B.length-1).fill(ops.zero);for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++)out[i+j]=ops.add(out[i+j],ops.mul(A[i],B[j]));return out;};
const po=(A,m,O)=>{let B=[O.one];for(;m>0;m>>=1,A=pmul(A,A,O))if(m&1)B=pmul(A,B,O);return B;};
const I={zero:0n,one:1n,add:(x,y)=>x+y,mul:(x,y)=>x*y};
function expected(r,m,s) {
 const R=BigInt(r),S=BigInt(s), P=po([1n,S,C2(S)],m,I),Q=po([1n,S],m,I);
 while(P.length<3)P.push(0n);
 for(let i=0;i<Q.length;i++)P[i+1]=(P[i+1]||0n)+R*Q[i];
 P[2]+=C2(R);return P;
}
function counts(r,m,s,mutation=false) {
 const n=r+m*s,E=[],h=[];
 for(let i=0;i<n;i++) for(let j=i+1;j<n;j++) {
  if(i<r || Math.floor((i-r)/s)===Math.floor((j-r)/s)) {
   if(mutation&&i===0&&j===r)continue;
   E.push([i,j]);h.push((1<<i)|(1<<j));
  }
 }
 const a=new Array(n+1).fill(0n),b=a.slice();
 const adj=Array.from({length:n},()=>[]);
 for(const [i,j] of E){adj[i].push(j);adj[j].push(i);}
 const forest2=(S)=>{
  let rem=S;
  while(rem){
   const f=rem&(-rem);rem^=f;const i=31-Math.clz32(f);
   let edge=0,v=0;const q=[i];
   while(q.length){
    const j=q.pop();v++;
    for(const k of adj[j])if(S&(1<<k)){
      edge++;if(rem&(1<<k)){rem^=1<<k;q.push(k);}
    }
   }
   if(edge!==2*(v-1))return false;
  }
  return true;
 };
 for(let S=0;S<1<<n;S++) {
  const ds=Array.from({length:n},(_,i)=>i); 
  function root(u){while(ds[u]!==u)u=ds[u];return u;}
  let forest=true;
  for(let e=0;e<E.length;e++)if((S&h[e])===h[e]){
    const [i,j]=E[e], x=root(i),y=root(j);
    if(x===y){forest=false;break;}
    ds[x]=y;
  }
  let k=0,Z=S;while(Z){Z&=Z-1;k++;}
  if(forest)a[k]++;
  if(forest2(S))b[k]++;
 }
 return [a,b];
}
const same=(A,B)=>Array.from({length:Math.max(A.length,B.length)},(_,i)=>(A[i]||0n)===(B[i]||0n)).every(Boolean);
let ncase=0,subsetCount=0;
for(let r=1;r<=4;r++)for(let m=1;m<=5;m++)for(let s=1;s<=5;s++)if(r+m*s<=15){
 const [a,b]=counts(r,m,s),c=expected(r,m,s);
 assert(same(a,b)&&same(a,c),"induced-forest formula mismatch: "+[r,m,s]);
 ncase++;subsetCount+=1<<(r+m*s);
}
const [mut,mutb]=counts(3,2,3,true);
assert(same(mut,mutb)&&!same(mut,expected(3,2,3)),"failed mutation control");
function real(p,q,R,m,S) {
 return (q*q+S*p*q+C2(S)*p*p)**BigInt(m)
    +R*p*(q+S*p)**BigInt(m)*q**BigInt(m-1)
    +C2(R)*p*p*q**BigInt(2*m-2);
}
const sign=(x)=> x<0n?-1:(x>0n?1:0);
const realFixtures=[
  [67336n,24,5n,-500001n,-499999n,1000000n],
  [59604644775390624n,24,3n,-2000001n,-1999999n,1000000n],
  [82928n,24,5n,-502700n,-502600n,1000000n],
];
const certReal=realFixtures.map(([r,m,s,x,y,q])=>{
 const A=sign(real(x,q,r,m,s)),B=sign(real(y,q,r,m,s));
 assert(A*B===-1,"failed exact real bracket");
 return [r.toString(),m,Number(s),Number(x),Number(y),Number(q),A,B];
});
const qa=(A,B)=>[A[0]+B[0],A[1]+B[1]];
const qm=(A,B)=>[A[0]*B[0]-A[1]*B[1],A[0]*B[1]+A[1]*B[0]];
const qr=(A,r)=>[A[0]*r,A[1]*r],qzero=[0n,0n],qone=[1n,0n];
const QO={zero:qzero,one:qone,add:qa,mul:qm};
const ab=x=>x<0n?-x:x;
function bias(C,R,m,S,q) {
 const cr=qr(C,S*q),Cq=qa(qr(C,S),[q,0n]),Sq=C2(S);
 const D=po([qa(qa([q*q,0n],cr),qr(qm(C,C),Sq)),qa([S*q,0n],qr(C,2n*Sq)),[Sq,0n]],m,QO);
 const B=pmul(po([Cq,[S,0n]],m,QO),[C,qone],QO);
 const H=pmul([C,qone],[C,qone],QO);
 const c=R*q**BigInt(m-1),d=C2(R)*q**BigInt(2*m-2);
 return D.map((v,i)=>qa(qa(v,qr(B[i]||qzero,c)),qr(H[i]||qzero,d)));
}
const complexFixtures=[
  [402320444156n,24,3n,[553138n,394282n]],
  [14210854715n,24,3n,[492176n,116848n]],
  [2000000000000n,24,3n,[5703n,997988n]],
  [520330857944427n,24,3n,[-620934n,1319015n]],
];
const certComplex=complexFixtures.map(([r,m,s,C])=>{
 const q=1000000n,u=1000n,B=bias(C,r,m,s,q);
 let L=u*(ab(B[1][0])>ab(B[1][1])?ab(B[1][0]):ab(B[1][1]));
 const U=B.reduce((sum,v,i)=>i===1?sum:sum+(ab(v[0])+ab(v[1]))*u**BigInt(i),0n);
 assert(L>U,"failed Rouché check");
 const nonreal=ab(C[1])>u;
 assert(nonreal,"disk intersects the real axis");
 return [r.toString(),m,Number(s),C.map(Number),Number(q),Number(u),(100n*L/U).toString()];
});
return {ncase,subsetCount,mutationFirstMismatch:mut.findIndex((v,i)=>v!==(expected(3,2,3)[i]||0n)),certReal,certComplex};

}
console.log(JSON.stringify(run(),null,2));
