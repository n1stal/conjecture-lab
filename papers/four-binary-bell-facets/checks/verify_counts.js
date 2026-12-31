// Standalone exact-integer diagnostics for the proof's counting table,
// small dense-graph triangle bounds and six-profile triangle budget.
// This is not a Bell-facet enumeration or a proof of the analytic lemmas.
const assert = (x, msg) => { if (!x) throw new Error(msg); };
const C2 = n => n*(n-1)/2;
const C3 = n => n*(n-1)*(n-2)/6;
const minP = k => {
  const u=Math.floor(k/16), v=k%16;
  return (16-v)*u*(u+1)/2+v*(u+1)*(u+2)/2;
};
const expected = [2,6,12,17,21,24,30,33,37,41,46,49,53,57,62,65];
for(let q=2;q<=17;q++) {
  const p=Math.min(q*(q-1),C2(q)+4*Math.floor(q/2));
  let k=0; while(minP(k+1)<=p)k++;
  assert(k===expected[q-2],`K arithmetic q=${q}`);
  text('q',q,'Pmax',p,'Kmax',k,'quotientLower',5*(q-1)-k);
}
function triangleMin(n,m) {
  const E=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)E.push([i,j]);
  let min=Infinity,seen=0;
  const A=Array.from({length:n},()=>Array(n).fill(false));
  function go(i,k) {
    if(k===m) {
      let t=0;
      for(let x=0;x<n;x++)for(let y=x+1;y<n;y++)for(let z=y+1;z<n;z++)
        if(A[x][y]&&A[x][z]&&A[y][z])t++;
      seen++;min=Math.min(min,t);return;
    }
    if(i===E.length||k+E.length-i<m)return;
    const [x,y]=E[i];A[x][y]=true;go(i+1,k+1);A[x][y]=false;go(i+1,k);
  }
  go(0,0);return {min,seen};
}
for(const [n,m,want] of [[4,5,2],[4,6,4],[5,6,0],[5,7,2],[5,8,4],[6,11,6],[6,12,8]]) {
  const r=triangleMin(n,m);assert(r.min===want,`triangle min ${n},${m}`);text('graphs',n,m,r);
}
// All sorted nonnegative extra-count multisets, with 16 words and 21 extras.
// A word with e extras has triangular excess C2(e) and at most C3(e+1) witnessed triangles.
function budget(limit) {
  let best=-1,seen=0,example=null;
  function go(pos,left,cap,excess,tri,vec) {
    if(excess>limit||left<0||left>(16-pos)*cap)return;
    if(pos===16) {
      if(left!==0)return;seen++;
      if(tri>best){best=tri;example=vec.slice();}return;
    }
    for(let e=Math.min(left,cap);e>=0;e--)go(pos+1,left-e,e,excess+C2(e),tri+C3(e+1),vec.concat(e));
  }
  go(0,21,21,0,0,[]);return {best,seen,example};
}
const b5=budget(5),b6=budget(6);assert(b5.best===5&&b6.best===7,'triangle budget');text('budget5',b5);text('budget6',b6);
// Conditional rank count of nonadjacent pairs among any five cube vertices.
let maxEdges=-1,count=0;
for(let a=0;a<16;a++)for(let b=a+1;b<16;b++)for(let c=b+1;c<16;c++)for(let d=c+1;d<16;d++)for(let e=d+1;e<16;e++) {
  const v=[a,b,c,d,e];let edges=0;
  for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){
    const z=v[i]^v[j];if((z&(z-1))===0)edges++;
  }
  maxEdges=Math.max(maxEdges,edges);count++;
}
assert(maxEdges===5&&count===4368,'cube bound');text('cube5sets',count,'maxEdges',maxEdges);
text('PASS finite arithmetic controls only; no external inputs, no file writes, no numerical optimization.');
