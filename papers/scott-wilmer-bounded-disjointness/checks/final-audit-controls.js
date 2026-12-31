// Literal multiset AB checks, modular exterior-rank check, extremal constructions.
const P=1009;let seed=772391;const rng=n=>((seed=(Math.imul(seed,1664525)+1013904223)|0)>>>0)%n;
const pc=m=>{let k=0;for(;m;m&=m-1)k++;return k};
const sets=(n,r)=>{let a=[];for(let m=1;m<(1<<n);m++)if(pc(m)===r)a.push(m);return a};
const comb=(n,k)=>{let a=1;for(let i=1;i<=k;i++)a=a*(n-i+1)/i;return Math.round(a)};
const mod=x=>((x%P)+P)%P;const inv=x=>{let a=1,k=P-2;for(;k;k>>=1){if(k&1)a=mod(a*x);x=mod(x*x)}return a};
function rank(A){let M=A.map(a=>a.map(mod)),r=0,n=M[0]?.length??0;for(let j=0;j<n&&r<M.length;j++){let i=r;while(i<M.length&&!M[i][j])i++;if(i===M.length)continue;[M[i],M[r]]=[M[r],M[i]];let u=inv(M[r][j]);for(let k=j;k<n;k++)M[r][k]=mod(M[r][k]*u);for(let z=r+1;z<M.length;z++){let f=M[z][j];if(f)for(let k=j;k<n;k++)M[z][k]=mod(M[z][k]-f*M[r][k]);}r++;}return r}
function det(A){let M=A.map(a=>a.map(mod)),d=1,n=M.length;for(let j=0;j<n;j++){let i=j;while(i<n&&!M[i][j])i++;if(i===n)return 0;if(i!==j){[M[i],M[j]]=[M[j],M[i]];d=-d}let u=M[j][j];d=mod(d*u);u=inv(u);for(let k=j;k<n;k++)M[j][k]=mod(M[j][k]*u);for(let z=j+1;z<n;z++){let f=M[z][j];if(f)for(let k=j;k<n;k++)M[z][k]=mod(M[z][k]-f*M[j][k]);}}return mod(d)}
const counts={instances:0,isolated:0,mixed:0,steps:0,pairEntries:0,projectionRows:0,rankChecks:0,extremal:0,edgePairs:0,transversals:0};
function check(G,r,n){let adj=G.map(a=>G.map((b,j)=>(a&b)?-1:j).filter(j=>j>=0)),iso=adj.map((a,i)=>a.length?-1:i).filter(i=>i>=0);counts.instances++;
 if(!iso.length)return;counts.isolated++;let W=sets(n+1,r+1),t=Math.max(...adj.map(a=>a.length)),w=new Map();
 for(let i of iso){let best=-1,bestn=Infinity;for(let b of W){if(b&G[i])continue;let d=G.filter(a=>!(a&b)).length;if(d<bestn){bestn=d;best=b;}}if(best<0)return;t=Math.max(t,bestn);w.set(i,best)}
 let alive=new Set(G.map((_,i)=>i)),A=[],B=[],Ap=[],Bp=[];
 while(true){let c=[...alive].filter(i=>adj[i].length);if(!c.length)break;let i=c[rng(c.length)],j=adj[i][rng(adj[i].length)];A.push(G[i]);B.push(G[j]);for(let x of [...alive])if(!(G[x]&G[j]))alive.delete(x);}
 if(A.length)counts.mixed++;
 for(let i of [...alive])if(!iso.includes(i))throw Error("phase1");while(alive.size){let c=[...alive],i=c[rng(c.length)],b=w.get(i);Ap.push(G[i]);Bp.push(b);for(let x of [...alive])if(!(G[x]&b))alive.delete(x);}
 let p=A.length,q=Ap.length,d=comb(2*r,r);if(p+q>d-1||G.length>(d-1)*t)throw Error("bound");counts.steps+=p+q;
 for(let i=0;i<p;i++)for(let j=0;j<p;j++){if(i===j&&A[i]&B[j]||i>j&&!(A[i]&B[j]))throw Error("triangular");counts.pairEntries++}
 for(let i=0;i<q;i++)for(let j=0;j<q;j++){if(i===j&&Ap[i]&Bp[j]||i>j&&!(Ap[i]&Bp[j]))throw Error("triangular2");counts.pairEntries++}
 for(let a of Ap)for(let b of A.concat(B,Ap)){if(!(a&b))throw Error("isolation");counts.pairEntries++}
 if(r>3 || counts.isolated%5)return;
 let dim=2*r+1,coords=sets(dim,r).map(m=>Array.from({length:dim},(_,i)=>i).filter(i=>m>>i&1));const V=Array.from({length:n+1},(_,i)=>Array.from({length:dim},(_,j)=>{let a=1;for(let k=0;k<j;k++)a=mod(a*(i+1));return a}));
 let R=Ap.map(a=>{let rows=V.filter((_,i)=>a>>i&1);return coords.map(c=>det(rows.map(v=>c.map(j=>v[j]))));});if(rank(R)!==q)throw Error("rank q");counts.rankChecks++;
 let h=0;for(let del=0;del<dim;del++){h=Math.max(h,rank(R.map(a=>a.filter((_,j)=>!coords[j].includes(del)))));counts.rankChecks++}
 if(h<Math.ceil((r+1)*q/(2*r+1)))throw Error("projection ceiling");
 // Generic linear projection (random over prime field). Must preserve sufficient rank and all first diagonal wedges.
 let good=false;for(let attempt=0;attempt<30&&!good;attempt++){
 let X=Array.from({length:dim-1},()=>Array.from({length:dim},()=>rng(P))),Y=V.map(v=>X.map(row=>mod(row.reduce((s,x,j)=>s+x*v[j],0))));
 let co=sets(dim-1,r).map(m=>Array.from({length:dim-1},(_,i)=>i).filter(i=>m>>i&1));
 const wedge=a=>co.map(c=>det(Y.filter((_,i)=>a>>i&1).map(v=>c.map(j=>v[j]))));
 let h=rank(Ap.map(wedge));if(h<Math.ceil((r+1)*q/(2*r+1)))continue;
 let di=A.every((a,i)=>det(Y.filter((_,j)=>(a|B[i])>>j&1))!==0);if(!di)continue;
 if(p>d-2*h)throw Error("quotient bound");
 // Rank of pairing with complement monomial indices.
 const sign=(c,e)=>{let z=0;for(let x of c)for(let y of e)z+=x>y;return z%2?-1:1};
 let all=Ap.map(wedge),AA=A.map(wedge),BB=B.map(wedge),comp=co.map(c=>co.findIndex(e=>!e.some(x=>c.includes(x))));
 const pair=(a,b)=>mod(a.reduce((s,v,j)=>s+v*b[comp[j]]*sign(co[j],co[comp[j]]),0));
 for(let a of all)for(let b of all.concat(AA,BB))if(pair(a,b))throw Error("isotropic/orthogonal");
 let M=AA.map(a=>BB.map(b=>pair(a,b)));if(rank(M)!==p)throw Error("p rank");counts.rankChecks+=3;counts.projectionRows+=q+2*p;good=true;}
 if(!good)throw Error("generic failed");
}
for(let r=1;r<=4;r++){let n=2*r+2,A=sets(n,r);for(let t=0;t<500;t++){let G=Array.from({length:2+rng(18)},()=>A[rng(A.length)]);check(G,r,n);}}
for(let r=2;r<=4;r++){let Z=sets(2*r,r),all=(1<<(2*r))-1,s=r+1,n=2*r+s+4,inner=sets(2*r,r+1);for(let t=0;t<6;t++){let pets=new Map(),edges=[];for(let a of Z){if(!pets.has(a)){let ps=[];while(ps.length<s+1){let i=2*r+rng(s+4);if(!ps.includes(i))ps.push(i)}pets.set(a,ps);pets.set(all^a,ps);}for(let i of pets.get(a))edges.push(a|1<<i);}if(t%2)edges=edges.concat(inner);for(let a of edges){let d=edges.filter(b=>!(a&b)).length;if(d!==((a&~all)?s:0))throw Error("degree");counts.edgePairs+=edges.length}for(let a of sets(n,r)){if(!edges.some(b=>!(a&b)))throw Error("transversal");counts.transversals++;}counts.extremal++;}}
console.log(counts)
