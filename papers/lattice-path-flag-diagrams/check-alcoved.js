"use strict";
// Node standalone illustrative exact small test; use argument 6 to include n=6.
// This compares distinct enumerators; it does not prove the theorem.

const pop=m=>{let s=0;while(m){m&=m-1;s++}return s;};
const low=m=>31-Math.clz32(m&-m); 
const list=m=>{let out=[];for(let t=m;t;t&=t-1)out.push(low(t));return out;};
function arrange(n){let out=[],idx=new Map(),Z=1<<n,rank=Array.from({length:n+1},()=>[]);for(let m=0;m<Z;m++)rank[pop(m)].push([m,list(m)]);for(let r=0;r<=n;r++)for(let [u,U] of rank[r])for(let [l,L] of rank[r])if(U.every((x,j)=>x<=L[j])){let M={u,l,U,L,r,i:out.length};out.push(M);idx.set(u*Z+l,M);}return {out,idx,Z};}
function good(X,u,l){if((X.u&u)!==u||(X.l&l)!==l)return false;if(pop(u)!==pop(l))return false;
 let i=0,j=0;while(true){while(i<X.r&&((1<<X.U[i])&u))i++;while(j<X.r&&((1<<X.L[j])&l))j++;
 if(i===X.r)return j===X.r;if(j===X.r)return false;
 if(i<j||X.U[i]-i>X.L[j]-j)return false;i++;j++;}
}
const assert=(x,msg)=>{if(!x)throw Error(msg)};
function rankFlat(A,n){/* independent from good-pair */let Z=1<<n,r=new Uint8Array(Z),F=new Uint8Array(Z);
 let base=[];for(let s=0;s<Z;s++)if(pop(s)===A.r){let x=list(s);if(A.U.every((u,j)=>u<=x[j]&&x[j]<=A.L[j]))base.push(s);}
 for(let s=0;s<Z;s++)r[s]=Math.max(...base.map(b=>pop(s&b)));
 for(let s=0;s<Z;s++){F[s]=1;for(let t=(Z-1)^s;t;t&=t-1)if(r[s]===r[s|(t&-t)])F[s]=0;}
 A.base=base;A.ranks=r;A.F=F;
}
function exactQuot(A,B){return A.F.every((v,s)=>!v||B.F[s]);}
const add=(a,j,d)=>a.map((x,k)=>x+(k===j?d:0)), key=x=>x.join(","), checkeq=(a,b)=>a.size===b.size&&[...a].every(x=>b.has(x));
function ownLiteral(ch,n){let diagram=new Set(),words=0;
 function rec(j,s,seq){if(j<ch.length){for(let b of ch[j].base)if((s&b)===s)rec(j+1,b,[...seq,b]);return;}
  words++;let x=Array(ch.length-1).fill(0);diagram.add(key(x));
  for(let i=0;i<n;i++){let b=1<<i,j=seq.findIndex(s=>s&b)-1;assert(j>=0,"word");x[j]++;diagram.add(key(x));}
 }rec(0,0,[]);return {diagram,words};
}
function fromBand(n,d,bands){
 let k=d.length,origin=key(Array(k).fill(0)),end=key(d),F=Array.from({length:n+1},()=>new Map()),R=Array.from({length:n+1},()=>new Set());
 const pass=(x,t)=>{let b=0;for(let j=0;j<k;j++){b+=x[j];if(b<bands[j][0][t]||b>bands[j][1][t])return false;}return true;};
 F[0].set(origin,1);
 for(let t=0;t<n;t++)for(let [s,num] of F[t]){let x=s.split(",").map(Number);for(let j=0;j<k;j++)if(x[j]<d[j]){let y=add(x,j,1);if(pass(y,t+1)){let z=key(y);F[t+1].set(z,(F[t+1].get(z)||0)+num);}}}
 R[n].add(end);for(let t=n-1;t>=0;t--)for(let s of R[t+1]){let x=s.split(",").map(Number);for(let j=0;j<k;j++)if(x[j]>0){let y=add(x,j,-1);if(pass(y,t))R[t].add(key(y));}}
 let core=new Set();for(let t=0;t<=n;t++)for(let s of F[t].keys())if(R[t].has(s))core.add(s);
 return {core,words:F[n].get(end)||0};
}
function infer(D,n,k){let B=Array.from({length:k},()=>[Array(n+1).fill(Infinity),Array(n+1).fill(-Infinity)]);
 for(let s of D){let x=s.split(",").map(Number),t=x.reduce((s,v)=>s+v,0),b=0;for(let j=0;j<k;j++){b+=x[j];B[j][0][t]=Math.min(B[j][0][t],b);B[j][1][t]=Math.max(B[j][1][t],b);}}
 return B;
}
function recognize(D,n,d){let B=infer(D,n,d.length),chain=[];
 for(let [l,u] of B){if(![...l,...u].every(Number.isFinite))return {good:false,stage:"slice"};
  const U=[],L=[];for(let t=1;t<=n;t++){if(![0,1].includes(u[t]-u[t-1])||![0,1].includes(l[t]-l[t-1]))return {good:false,stage:"steps"};if(u[t]!==u[t-1])U.push(t-1);if(l[t]!==l[t-1])L.push(t-1);}
  let S={U,L,u:U.reduce((m,t)=>m|1<<t,0),l:L.reduce((m,t)=>m|1<<t,0),r:U.length};chain.push(S);}
 for(let j=1;j<chain.length;j++)if(!good(chain[j],chain[j-1].u,chain[j-1].l))return {good:false,stage:"quotient"};
 let {core,words}=fromBand(n,d,B);
 return {good:checkeq(core,D),stage:"core",words};
}

function alcovedTest(D,n,d){
 const K=d.length+1, B=Array.from({length:n+1},()=>Array.from({length:K},()=>Array(K).fill(-Infinity)));
 const items=[...D].map(k=>k.split(",").map(Number));
 const cumulative=x=>x.reduce((s,v)=>[...s,s.at(-1)+v],[0]);
 for(let x of items){let Y=cumulative(x), M=B[Y.at(-1)];for(let a=0;a<K;a++)for(let b=0;b<K;b++)M[a][b]=Math.max(M[a][b],Y[b]-Y[a]);}
 let count=0,x=Array(d.length).fill(0);
 function rec(j){if(j<d.length){for(let i=0;i<=d[j];i++){x[j]=i;rec(j+1);}return;}
  count++;let Y=cumulative(x), M=B[Y.at(-1)], good=true;
  for(let a=0;a<K;a++)for(let b=0;b<K;b++)if(Y[b]-Y[a]>M[a][b])good=false;
  assert(good===D.has(x.join(",")),"cyclic interval hull failed");
 }rec(0);return count;
}
function enumerate44(n){let {out}=arrange(n),inf=0,all=0,words=0,full=0,pairs=0,alcoved=0;
 for(let A of out)rankFlat(A,n);
 for(let Q of out){Q.next=[];for(let P of out)if(P.r>=Q.r){const yes=exactQuot(Q,P);if(yes!==good(P,Q.u,Q.l))throw Error("quotient parity");pairs++;if(yes&&P.r>Q.r)Q.next.push(P);}}
 function rec(L){let A=L.at(-1);if(A.r<n){for(let T of A.next)rec([...L,T]);return;}
  let ref=ownLiteral(L,n),d=L.slice(1).map((q,i)=>q.r-L[i].r),E=recognize(ref.diagram,n,d);assert(E.good&&E.words===ref.words,"band exactness");
  let B=infer(ref.diagram,n,d.length),C=L.slice(1).map(M=>[M.L,M.U].map(a=>Array.from({length:n+1},(_,t)=>a.filter(x=>x<t).length)));assert(JSON.stringify(B)===JSON.stringify(C),"tight boundaries exactness");
  alcoved+=alcovedTest(ref.diagram,n,d);all++;full+=d.every(x=>x===1);words+=ref.words;inf+=ref.diagram.size;
 }rec([out[0]]);return {n,pairs,all,full,words,diagram_points:inf,alcoved_box_points:alcoved};
}
function mutates(){let n=3,{out}=arrange(n),D=new Set(["0,0,0","0,1,0","1,1,0","0,1,1","1,1,1"]),trueR=recognize(D,n,[1,1,1]);
 assert(trueR.good&&trueR.words===2,"C3 witness own");
 let plus=new Set(D);plus.add("1,0,1");let bad=recognize(plus,n,[1,1,1]);assert(!bad.good&&bad.stage==="core","spurious slice point");
 const W=["123","321"];
 let F=new Set();for(let w of W){let x=[0,0,0];F.add(key(x));for(let s of w){x[+s-1]++;F.add(key(x));}}
 const dis=recognize(F,3,[1,1,1]);assert(!dis.good,"two isolated opposite paths");
 n=4;let A=arrange(n).out,Dall=new Set();for(let s=0;s<1<<n;s++)Dall.add(key([0,1,2,3].map(i=>((s>>i)&1))));
 let m=new Set(Dall);m.delete("1,0,0,1");let drop=recognize(m,n,[1,1,1,1]);assert(!drop.good&&drop.stage==="core","core hole");
 // Both paths 213,312 fix the rank-one basis {2}; rank-two extrema are {1,2},{2,3}.
 n=3;let mis=new Set(["0,0,0","0,1,0","1,1,0","1,1,1","0,0,1","1,0,1"]);
 let q=recognize(mis,3,[1,1,1]);assert(!q.good&&q.stage==="quotient","quotient needed");
 return {positive:trueR,added_band_point:bad,diagonal_pair:dis,deleted_saturated_point:drop,quotient_necessary:q};
}

const stop=Number(process.argv[2]||5);
if(!Number.isInteger(stop)||stop<1||stop>6)throw Error("use an order 1 through 6");
console.log(JSON.stringify({controls:mutates(),runs:Array.from({length:stop},(_,i)=>enumerate44(i+1))},null,2));
