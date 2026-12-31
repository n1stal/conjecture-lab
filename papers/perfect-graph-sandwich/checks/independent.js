/* Compare the apex odd-hole search with a full Berge test on small graphs. */
function mat(n){return Array.from({length:n},()=>new Uint8Array(n))}
function link(G,i,j){G[i][j]=G[j][i]=1}
function berge(G){let n=G.length;
 for(let mask=0;mask<2**n;mask++){let S=[];for(let i=0;i<n;i++)if(mask>>i&1)S.push(i);if(S.length<5||!(S.length%2))continue;for(let mode=0;mode<2;mode++){let A=(i,j)=>i!==j&&(G[i][j]!==mode);if(!S.every(i=>S.filter(j=>A(i,j)).length===2))continue;let Q=[S[0]],seen=new Set(Q);for(let i of Q)for(let j of S)if(A(i,j)&&!seen.has(j)){seen.add(j);Q.push(j)}if(Q.length===S.length)return false;}}
 return true;
}
function noHole(G){let a=G.length-1, P=[a], seen=new Set(P);
 function go(v){for(let w=0;w<a;w++)if(G[v][w]&&!seen.has(w)){if(P.slice(1,-1).some(i=>G[i][w]))continue;if(P.length>1&&G[a][w]){if(P.length>=4&&P.length%2===0)return false;continue}P.push(w);seen.add(w);if(!go(w))return false;seen.delete(w);P.pop()}return true}return go(a)}
const count={forms:0,assign:0,bergeChecks:0,bergeRejections:0};function test(F){let L=[],status=[],req=[],ban=[],occ=[];const add=(side,mark)=>{let i=L.length;L.push(side);status.push(mark);return i},path=(u,v)=>{let p=add(1-L[u],0);req.push([u,p]);if(L[u]===L[v])req.push([p,v]);else{let q=add(L[u],0);req.push([p,q],[q,v])}};
for(let C of F){let b=add(0,1),c=add(1,1),ts=[];ban.push([b,c]);for(let lit of C){let x=add(+(lit<0),-1);for(let [y,old] of occ)if(old===-lit){ban.push([x,y]);path(x,y)}occ.push([x,lit]);ts.push(x)}let chain=[b,...ts,c];for(let i=0;i+1<chain.length;i++)path(chain[i],chain[i+1])}
let n=L.length,B=mat(n),anyGood=false, anySAT=false;for(let [u,v] of ban)link(B,u,v);
for(let m=0;m<2**occ.length;m++){let N=status.map(v=>v===1);occ.forEach(([x],i)=>N[x]=!!(m>>i&1));let G=mat(n+1);for(let [u,v] of req){if(L[u]===L[v]||B[u][v])throw Error('bad spec');link(G,u,v)}for(let i=0;i<n;i++)if(N[i]){link(G,i,n);for(let j=i+1;j<n;j++)if(N[j]&&L[i]!==L[j]&&!B[i][j])link(G,i,j)}
let val={},valid=true,k=0;for(let C of F){let clause=false;for(let lit of C){let [x]=occ[k++];if(N[x]){clause=true;if(Math.abs(lit) in val&&val[Math.abs(lit)]!==(lit>0))valid=false;val[Math.abs(lit)]=lit>0}}valid=valid&&clause}
let actual=noHole(G);
if (G.length <= 12) {
  count.bergeChecks++;
  if (!actual) count.bergeRejections++;
  if (actual !== berge(G)) throw Error('Berge subset test disagrees');
}
if(actual&&!valid)throw Error('necessity mismatch');anyGood=anyGood||actual;count.assign++}
for(let m=0;m<4;m++)if(F.every(C=>C.some(lit=>!!(m>>(Math.abs(lit)-1)&1)===(lit>0))))anySAT=true;
if(anySAT!==anyGood)throw Error('existence mismatch');count.forms++}
let lits=[1,-1,2,-2],C=lits.map(x=>[x]);for(let a of lits)for(let b of lits)C.push([a,b]);
for(let x of C)test([x]);for(let x of C)for(let y of C)test([x,y]);for(let x of lits)for(let y of lits)for(let z of lits)test([[x,y,z]]);if (!count.bergeRejections || count.bergeRejections === count.bergeChecks) throw Error('missing Berge controls');
text(count);
