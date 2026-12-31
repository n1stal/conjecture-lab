// Author-only exact finite controls; node or isolated JS.
function assert(c,msg){if(!c)throw Error(msg)}
function graph(n){return Array.from({length:n},()=>new Uint8Array(n))}
function link(A,u,v){A[u][v]=A[v][u]=1}
function comp(A){return A.map((r,i)=>Uint8Array.from(r,(e,j)=>+(i!==j&&!e)))}
function oddHole(A){
 let n=A.length, visits=0;
 for(let a=0;a<n;a++) {
  let path=[a], used=new Uint8Array(n); used[a]=1;
  function dfs(v){
   visits++;
   for(let w=a+1;w<n;w++)if(A[v][w]&&!used[w]){
    let chord=false;
    for(let i=1;i<path.length-1;i++)if(A[path[i]][w]){chord=true;break}
    if(chord)continue;
    if(path.length>1&&A[a][w]){
      if(path.length+1>=5&&(path.length+1)%2)return true;
      continue;
    }
    used[w]=1;path.push(w);
    if(dfs(w))return true;
    path.pop();used[w]=0;
   }
   return false;
  }
  if(dfs(a))return [true,visits];
 }
 return [false,visits];
}
function criterion(A,side,N){
 const n=A.length, seen=new Uint8Array(n);
 for(let i=1;i<n;i++)if(!N[i]&&!seen[i]){
  let queue=[i], bound=new Set;seen[i]=1;
  for(let p=0;p<queue.length;p++)for(let j=1;j<n;j++)if(A[queue[p]][j]){
   if(N[j])bound.add(j);else if(!seen[j]){seen[j]=1;queue.push(j)}
  }
  for(let x of bound)for(let y of bound)if(side[x]!==side[y]&&!A[x][y])return false;
 }
 return true;
}

function make(C){
 let shore=[-1],kind=['a'],req=[],bad=[],occ=[],terms=[];
 function add(s,k){shore.push(s);kind.push(k);return shore.length-1}
 function path(a,b){let u=add(1-shore[a],'U');req.push([a,u]);if(shore[a]!==shore[b]){let v=add(shore[a],'U');req.push([u,v]);u=v}req.push([u,b])}
 for(let c of C){let T=[];for(let lit of c){let v=add(lit>0?0:1,'O');occ.push({lit,v});T.push(v)}terms.push(T)}
 for(let i=0;i<occ.length;i++)for(let j=i+1;j<occ.length;j++)if(occ[i].lit===-occ[j].lit){bad.push([occ[i].v,occ[j].v]);path(occ[i].v,occ[j].v)}
 for(let T of terms){let b=add(0,'N'),c=add(1,'N'),S=[b,...T,c];bad.push([b,c]);for(let i=1;i<S.length;i++)path(S[i-1],S[i])}
 let R=graph(shore.length),B=graph(shore.length);
 for(let [a,b] of req){assert(shore[a]!==shore[b],'required same shore');link(R,a,b)}
 for(let [a,b] of bad){assert(shore[a]!==shore[b]&&!R[a][b],'forbidden conflict');link(B,a,b)}
 function check(N,literal){let A=R.map(r=>r.slice());for(let i=1;i<A.length;i++)if(N[i])link(A,0,i);for(let i=1;i<A.length;i++)for(let j=1;j<i;j++)if(N[i]&&N[j]&&shore[i]!==shore[j]&&!B[i][j])link(A,i,j);
 let p=criterion(A,shore,N),E=terms.every(T=>T.some(v=>N[v]))&&!occ.some(x=>N[x.v]&&occ.some(y=>y.lit===-x.lit&&N[y.v]));
 assert(!p||E,'necessity');if(literal){let [h,v]=oddHole(A),[ah,w]=oddHole(comp(A));visits+=v+w;direct++;assert(p===(!h&&!ah),'literal')};return p}
 return {shore,kind,occ,check};
}
let cls=[[[1]], [[-1]], [[1],[-1]], [[1],[1]], [[1,2]], [[1,-2,3]], [[1,-1,2]], [[1,2],[1,-2]], [[1,1,1],[-1,-1,-1]], [[1,2,3],[-1,-2,-3]]];
for(let a of [-2,-1,1,2])for(let b of [-2,-1,1,2])for(let c of [-2,-1,1,2])cls.push([[a,b],[c]]);
let arbitrary=0,consistent=0,visits=0,direct=0,yes=0,no=0;
for(let C of cls){let g=make(C),any=false;
 for(let m=0;m<2**g.occ.length;m++){let N=g.kind.map(k=>k==='N');g.occ.forEach((o,i)=>N[o.v]=!!(m>>i&1));let p=g.check(N,g.occ.length<=3);any||=p;arbitrary++}
 let sat=false;
 for(let m=0;m<2**Math.max(...C.flat().map(Math.abs));m++){let N=g.kind.map(k=>k==='N');g.occ.forEach(o=>N[o.v]=!!(m>>(Math.abs(o.lit)-1)&1)===(o.lit>0));let p=g.check(N,g.occ.length<=6),s=C.every(c=>c.some(l=>!!(m>>(Math.abs(l)-1)&1)===(l>0)));assert(p===s,'sufficiency');sat||=s;consistent++}
 assert(any===sat,'SAT equivalence');if(sat)yes++;else no++;
}
let C=[];for(let m=0;m<8;m++)C.push([1,2,3].map((v,i)=>m>>i&1?v:-v));let g=make(C);
for(let m=0;m<8;m++){let N=g.kind.map(k=>k==='N');g.occ.forEach(o=>N[o.v]=!!(m>>(Math.abs(o.lit)-1)&1)===(o.lit>0));assert(!g.check(N),'UNSAT distinct variables')}
console.log(JSON.stringify({instances:cls.length,yes,no,arbitrary,consistent,direct,visits,largeUnsatVertices:g.shore.length,distinctThreeCNFConsistent:8}));