"use strict";
// Tutte 12-cage exact finite graph certificates (standard JS, no libraries).
const N=126;
const L=[17,27,-13,-59,-35,35,-11,13,-53,53,-27,21,57,11,-21,-57,59,-17];
const A=Array.from({length:N},(_,i)=>[(i+N-1)%N,(i+1)%N,(i+N+L[i%18])%N]);
function check(x,msg){if(!x)throw Error(msg)}
for(let i=0;i<N;i++){
  check(new Set(A[i]).size===3 && !A[i].includes(i),"simple cubic");
  for(let j of A[i]) check(j%2!==i%2 && A[j].includes(i),"bipartite symmetric");
}
const D=A.map((_,i)=>{
 const d=Array(N).fill(-1), queue=[i];d[i]=0;
 for(let h=0;h<queue.length;h++)for(let j of A[queue[h]])
   if(d[j]===-1){d[j]=d[queue[h]]+1;queue.push(j)}
 return d;
});
for(let i=0;i<N;i++){
 check(D[i].every(d=>d>=0&&d<=6),"connected diameter <=6");
 const counts=Array(7).fill(0);
 for(let j=0;j<N;j++){
   let d=D[i][j]; counts[d]++;
   let prev=A[j].filter(t=>D[i][t]===d-1).length;
   check(prev===(d===0?0:d===6?3:1),"unique geodesics below six");
 }
 check(counts.join(",")==="1,3,6,12,24,48,32","distance layers");
}
const clique=[[],[]];
for(let a=0;a<N;a++){
 const near=Array.from({length:N},(_,b)=>b).filter(b=>D[a][b]===6);
 let c=0;
 for(let i=0;i<near.length;i++)for(let j=i+1;j<near.length;j++){
   if(D[near[i]][near[j]]!==6)continue;
   for(let k=j+1;k<near.length;k++)
     if(D[near[i]][near[k]]===6&&D[near[j]][near[k]]===6)c++;
 }
 check(c===(a%2===0?640:608),"rooted K4 count");
 clique[a%2].push(c);
}
// Add formal zero, numbered 63. Bit j encodes opposition of even vertices 2i,2j;
// the formal zero row and column are zero in this 0/1 matrix.
const rows=Array.from({length:64},(_,i)=>{
 let r=0n;if(i===63)return r;
 for(let j=0;j<63;j++)if(D[2*i][2*j]===6)r|=1n<<BigInt(j);
 return r;
});
const rowSet=new Set(rows);
check(rowSet.size===64,"distinct Fourier rows");
for(let x of rows)for(let y of rows)check(rowSet.has(x^y),"XOR row closure");
console.log(JSON.stringify({vertices:N,regularDegree:3,girth:12,diameter:6,
  rootedK4Even:clique[0][0],rootedK4Odd:clique[1][0],
  allRootsChecked:clique[0].length+clique[1].length,
  xorRows:rowSet.size,xorPairs:rows.length**2},null,2));
