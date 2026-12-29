'use strict';
function need(s, m) { if (!s) throw Error(m); }
function pop(x) { let c=0; for(;x;x&=x-1)c++; return c; }
function syndrome(x,d) {
  let s=0; for(let j=0;j<d;j++) if(x&(1<<j)) s^=j+1; return s;
}
function make(d, centers, r) {
  const N=1<<d, isCenter=new Set(centers);
  const groups=[], owner=[];
  for(let u=0;u<N;u++){
    groups[u]=[];
    for(let i=0;i<(isCenter.has(u)?r:1);i++){
      groups[u].push(owner.length); owner.push(u);
    }
  }
  const adj=owner.map(()=>new Set());
  function add(a,b) { need(a!==b&&!adj[a].has(b),'edge collision'); adj[a].add(b);adj[b].add(a); }
  for(let u=0;u<N;u++)for(let j=0;j<d;j++){
    const v=u^(1<<j); if(u<v)for(const a of groups[u])for(const b of groups[v])add(a,b);
  }
  const clusters=centers.map(u=>new Set([...groups[u],...Array.from({length:d},(_,j)=>groups[u^(1<<j)]).flat()]));
  return {d,r,N,groups,owner,adj,clusters,add};
}
function edges(G) { return G.adj.reduce((s,n)=>s+n.size,0)/2; }
function cut(G,S) {return [...S].reduce((s,u)=>s+[...G.adj[u]].filter(v=>!S.has(v)).length,0);}
function connected(G) {
  const seen=new Set([0]), work=[0];
  for(let i=0;i<work.length;i++)for(const a of G.adj[work[i]]) if(!seen.has(a)){seen.add(a);work.push(a);}
  return seen.size===G.adj.length;
}
function copies(G,choice,induced) {
  const roots=G.groups.map((ids,x)=>ids[choice(x,ids.length)%ids.length]);
  for(let u=0;u<G.N;u++)for(let v=u+1;v<G.N;v++){
    const expect=pop(u^v)===1, got=G.adj[roots[u]].has(roots[v]);
    need(!expect||got,'base edge missing');
    need(!induced||got===expect,'induced copy incorrect');
  }
}
function outside(G) {
  const used=new Set(G.clusters.flatMap(a=>[...a]));
  return G.owner.map((_,i)=>i).filter(i=>!used.has(i));
}
function regularize(G, centers) {
  for(const s of centers){
    const R=G.groups[s];
    for(let u=0;u<R.length;u++)for(let v=u+1;v<R.length;v++) G.add(R[u],R[v]);
  }
  const O=outside(G),half=O.length/2; need(Number.isInteger(half),'odd outside');
  const A=O.slice(0,half), B=O.slice(half);
  for(let step=0;step<G.r-1;step++){
    const mate=new Map();
    function dfs(a,seen){
      for(const b of B)if(!seen.has(b)&&!G.adj[a].has(b)){
        seen.add(b);
        if(!mate.has(b)||dfs(mate.get(b),seen)){mate.set(b,a);return true;}
      }
      return false;
    }
    for(const a of A)need(dfs(a,new Set()),'missing matching');
    need(mate.size===half,'nonperfect');
    for(const [b,a] of mate)G.add(a,b);
  }
  need(G.adj.every(v=>v.size===G.d+G.r-1),'regularization degree');
  return O.length;
}
const finite=(()=>{
  const d=9,r=121,centers=Array.from({length:1<<d},(_,u)=>u).filter(u=>syndrome(u,d)===0);
  need(centers.length===32,'bad code size');
  let pairs=0,minDistance=d;
  for(let i=0;i<centers.length;i++)for(let j=i+1;j<centers.length;j++){
    minDistance=Math.min(minDistance,pop(centers[i]^centers[j])); pairs++;
  }
  need(minDistance>=3,'packing failed');
  const G=make(d,centers,r);
  need(G.owner.length===4352&&connected(G),'host order or connectivity mismatch');
  const sizes=G.clusters.map(S=>S.size), cuts=G.clusters.map(S=>cut(G,S));
  need(new Set(G.clusters.flatMap(S=>[...S])).size===32*130,'clusters intersect');
  need(sizes.every(x=>x===130)&&cuts.every(x=>x===72),'cluster calculation error');
  let fiberEdges=0;
  for(let u=0;u<G.N;u++)for(let j=0;j<d;j++){
    const v=u^(1<<j);
    if(u<v)for(const a of G.groups[u])for(const b of G.groups[v]) {
      need(G.adj[a].has(b),'missing fiber edge'); fiberEdges++;
    }
  }
  need(fiberEdges===edges(G),'unexpected edge');
  copies(G,()=>0,true); copies(G,(u,n)=>(u*17+2)%n,true);
  need(36n*9n<5n*65n,'bad exponent comparison');
  const powerLeft=11n**9n,powerRight=4n**9n*6n**5n;
  const traceLeft=374n*37n**9n,traceRight=72n**9n;
  need(powerLeft>powerRight&&traceLeft<traceRight,'rational comparison failed');
  return {d,r,centers:centers.length,minDistance,pairs,vertices:G.owner.length,edges:edges(G),clusterSize:sizes[0],cutSize:cuts[0],inducedCopies:2,powerLeft:String(powerLeft),powerRight:String(powerRight),traceLeft:String(traceLeft),traceRight:String(traceRight)};
})();
const regular=(()=>{
  const d=7,r=5,centers=Array.from({length:1<<d},(_,u)=>u).filter(u=>syndrome(u,d)===0).slice(0,4);
  const G=make(d,centers,r),before=G.clusters.map(S=>cut(G,S)),removed=edges(G);
  const M=regularize(G,centers);
  need(connected(G)&&G.clusters.every((S,i)=>cut(G,S)===before[i]),'regular control changed cut');
  copies(G,()=>0,false);
  return {d,r,centers:centers.length,outside:M,degree:d+r-1,vertices:G.owner.length,edgesBefore:removed,edgesAfter:edges(G),unchangedCuts:before};
})();
const negative=(()=>{
  const G=make(5,[0,3],4);
  const overlap=[...G.clusters[0]].filter(a=>G.clusters[1].has(a)).length;
  need(overlap===2,'distance-2 mutation not rejected');
  return {mutation:'put centers at Hamming distance 2',overlap,status:'orthogonality gate failed as intended'};
})();
console.log(JSON.stringify({finite,regular,negative},null,2));

