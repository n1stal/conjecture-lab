'use strict';
const assert=require('node:assert/strict');
function parts(n,cap){
 if(!n)return [[]];
 let all=[];
 for(let a=Math.min(n,cap);a>0;a--)for(const p of parts(n-a,a))all.push([a,...p]);
 return all;
}
function smallCover(part,budget,ignoreSameColorPairReuse=false){
 const group=part.flatMap((a,i)=>Array(a).fill(i)),n=group.length;
 const pairs=[],bit=Array.from({length:n},()=>Array(n).fill(0n));
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
   bit[i][j]=bit[j][i]=1n<<BigInt(pairs.length);pairs.push([i,j]);
 }
 const cross=pairs.reduce((s,[i,j],k)=>group[i]===group[j]?s:s|(1n<<BigInt(k)),0n);
 const pop=x=>{let c=0;while(x){x&=x-1n;c++;}return c;};
 const choices=pairs.map(()=>[]);
 function add(S) {
   let full=0n;for(let i=0;i<S.length;i++)for(let j=i+1;j<S.length;j++)full|=bit[S[i]][S[j]];
   const hit=full&cross;
   if(!hit)return;
   const item={S,hit,full:ignoreSameColorPairReuse?hit:full};
   for(let k=0;k<pairs.length;k++)if(hit>>BigInt(k)&1n)choices[k].push(item);
 }
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){add([i,j]);for(let k=j+1;k<n;k++)add([i,j,k]);}
 function dfs(covered,used,b){if(covered===cross)return [];if(!b||pop(cross^covered)>3*b)return null;
   let opts=null;
   for(let k=0;k<pairs.length;k++)if((cross^covered)>>BigInt(k)&1n){
     const o=choices[k].filter(x=>!(x.full&used));
     if(!opts||o.length<opts.length)opts=o;
   }
   for(const o of opts){const C=dfs(covered|o.hit,used|o.full,b-1);if(C)return [o.S,...C];}
   return null;
 }
 return dfs(0n,0n,budget);
}
const surviving=[];
let checked=0;
for(let m=3;m<=10;m++)for(const part of parts(m,Math.floor((m-1)/2))){
 const out=smallCover(part,m-2);
 checked++;
 if(out)surviving.push({part,out});
}
assert.deepEqual(surviving.map(x=>x.part),[[1,1,1],[2,2,2]]);
assert.equal(smallCover([2,2],2),null);
assert(smallCover([2,2],2,true)); // without same-side pair uniqueness, the wedge obstruction fails

function adjacentFrom(STS,v){
 const n=v+STS.length,A=Array.from({length:n},()=>[]);
 for(let i=0;i<STS.length;i++)for (const x of STS[i]){A[x].push(v+i);A[v+i].push(x);}
 return A;
}
function force(A,initial) {
 const blue=new Set(initial),n=A.length;
 while(blue.size<n){
   let changed=false;
   const seen=new Set();
   for(let s=0;s<n;s++)if(!blue.has(s)&&!seen.has(s)){
     const comp=[s],W=new Set([s]);seen.add(s);
     for(const u of comp)for(const w of A[u])if(!blue.has(w)&&!W.has(w)){W.add(w);seen.add(w);comp.push(w);}
     for(const b of blue){
       const adj=A[b].filter(x=>W.has(x));
       if(adj.length===1){blue.add(adj[0]);changed=true;break;}
     }
     if(changed)break;
   }
   if(!changed)return false;
 }
 return true;
}
function affine3(d){
  const v=3**d,one=[];
  for(let i=0;i<v;i++)for(let j=i+1;j<v;j++){
    let x=i,y=j,k=0,z=1;
    for(let r=0;r<d;r++){k+=(6-(x%3+y%3))%3*z;z*=3;x=Math.floor(x/3);y=Math.floor(y/3);}
    if(k>j)one.push([i,j,k]);
  }
  return [v,one];
}
function projective2(d){
 const v=2**d-1,one=[];
 for(let i=1;i<=v;i++)for(let j=i+1;j<=v;j++){const k=i^j;if(k>j)one.push([i-1,j-1,k-1]);}
 return [v,one];
}
const sim=[];
for(const [v,STS] of [affine3(1),projective2(3),affine3(2),projective2(4),affine3(3)]){
 const A=adjacentFrom(STS,v),P=Array.from({length:v},(_,i)=>i);let cnt=0;
 for(let x=0;x<v;x++)for(let y=x+1;y<v;y++){
   assert(force(A,P.filter(i=>i!==x&&i!==y)));cnt++;
 }
 sim.push({v,blocks:STS.length,pairs:cnt});
}
console.log(JSON.stringify({checkedBalancedPartitions:checked,soleSurvivingSmallPartitionTypes:surviving,dominantTwoTwoNegativeControl:'passes if repeated same-side pair allowed, fails for Steiner triples',individualForcingReplays:sim},null,2));

