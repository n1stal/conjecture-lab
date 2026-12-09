#!/usr/bin/env node
'use strict';

/*
Exact construction/verifier for OQP A35: unweighted graphs with polynomial
size and adjacency perfect state transfer over any distance d at pi/2.

All vector and polynomial computations use BigInt. No numerical matrix
exponentiation, external packages, or optimization oracle.

Run: node a35-verify.js              # d=1,2,3,4,6,8,12,16,20
     node a35-verify.js 2 10 30       # choose distances
The general theorem is proved mathematically; these exact samples are
sanity checks, not a finite enumeration offered as a proof.
*/

function requireTrue(condition, message) {
  if (!condition) throw new Error(message);
}
function sum(xs) {
  return xs.reduce((a,b)=>a+b,0n);
}
function squareNorm(exps) {
  return sum(exps.map(e=>1n << BigInt(2*e)));
}
function weights(exps) {
  return exps.map(e=>1n << BigInt(e));
}
function setBits(M) {
  const out=[];
  let q=M, k=0;
  while(q>0) {
    if(q%2===1) out.push(k);
    q=Math.floor(q/2); k++;
  }
  return out;
}
function pow2(k) {
  return 2**k;
}

/* Build a zero-one matrix by storing each column's support.
   Distinct identical support arrays mean distinct column vertices. */
function compress(exps,M) {
  requireTrue(Number.isSafeInteger(M)&&M>0&&M%2===0,"M must be positive even");
  const groups=new Map();
  for(let row=0; row<exps.length; row++) {
    const e=exps[row];
    if(!groups.has(e)) groups.set(e,[]);
    groups.get(e).push(row);
  }
  const supports=[], nextExps=[];
  function add(block,e,copies) {
    for(let k=0;k<copies;k++) {
      supports.push(block.slice());
      nextExps.push(e);
    }
  }
  for(const [e,rows] of groups.entries()) {
    const before=supports.length;
    for(const ell of setBits(M)) {
      requireTrue(ell>=1,"even-M parity invariant");
      const size=pow2(ell);
      let cursor=0;
      while(cursor+size<=rows.length) {
        add(rows.slice(cursor,cursor+size),e+ell,1);
        cursor+=size;
      }
      /* Binary partition of leftover rows into disjoint blocks 2^j. */
      let remaining=rows.length-cursor;
      for(const j of setBits(remaining)) {
        requireTrue(j<ell,"leftover block exponent");
        const s=pow2(j);
        add(rows.slice(cursor,cursor+s),e+j,pow2(ell-j));
        cursor+=s;
      }
      requireTrue(cursor===rows.length,"each bit partitions all rows");
    }
    requireTrue(supports.length-before<=rows.length+2*M,
      "group column bound");
  }
  requireTrue(supports.length<=exps.length+2*M*groups.size,
    "binary compression column bound");

  /* Independently compute q=B^T p and Bq from zero-one supports. */
  const p=weights(exps), q=[], Bq=Array(p.length).fill(0n);
  for(let j=0;j<supports.length;j++) {
    const rows=supports[j];
    requireTrue(rows.length>0 && new Set(rows).size===rows.length,
      "nonempty zero-one column");
    requireTrue(rows.every(r=>Number.isInteger(r)&&r>=0&&r<p.length),
      "row index bounds");
    const value=sum(rows.map(r=>p[r])); q.push(value);
    requireTrue(value===(1n<<BigInt(nextExps[j])),"q remains dyadic");
    requireTrue(rows.length<=M,"column degree bound");
    for(const r of rows) Bq[r]+=value;
  }
  for(let r=0;r<p.length;r++) requireTrue(Bq[r]===BigInt(M)*p[r],
    "exact B B^T p = M p");
  requireTrue(sum(q.map(x=>x*x))===BigInt(M)*sum(p.map(x=>x*x)),
    "norm-square identity");
  return {supports,exps:nextExps};
}

function attachEdge(adj,u,v) {
  requireTrue(u!==v&&u>=0&&v>=0&&u<adj.length&&v<adj.length,"simple edge");
  adj[u].push(v); adj[v].push(u);
}
function bfs(adj,source) {
  const dist=new Int32Array(adj.length); dist.fill(-1);
  const queue=new Int32Array(adj.length); let head=0,tail=0;
  dist[source]=0; queue[tail++]=source;
  while(head<tail) {
    const u=queue[head++];
    for(const v of adj[u]) if(dist[v]===-1) {
      dist[v]=dist[u]+1;
      queue[tail++]=v;
    }
  }
  requireTrue(tail===adj.length,"connected from source");
  return dist;
}
function checkGraph(adj,a,b,d,expectedLayer=null) {
  const fromA=bfs(adj,a), fromB=bfs(adj,b);
  requireTrue(fromA[b]===d,"exact transfer distance");
  let twiceEdges=0, maxDegree=0;
  for(let u=0;u<adj.length;u++) {
    const ns=adj[u];
    requireTrue(new Set(ns).size===ns.length && !ns.includes(u),
      "no parallel edges or self-loops");
    twiceEdges+=ns.length; maxDegree=Math.max(maxDegree,ns.length);
    requireTrue(fromA[u]+fromB[u]===d,"monotone paths from both endpoints");
    if(expectedLayer!==null) requireTrue(fromA[u]===expectedLayer[u],
      "distance equals layer index");
  }
  /* For any vertices x,y, the shorter route via a or b has length
     min(dist(a,x)+dist(a,y), dist(b,x)+dist(b,y)) <= d. Since the
     two endpoint distances are d, the diameter is exactly d. */
  requireTrue(twiceEdges%2===0,"even degree sum");
  return {vertices:adj.length, edges:twiceEdges/2,maxDegree};
}

/* Compute the exponential endpoint action exactly on the invariant
   unnormalized layer basis p_i. Let Q be its integer matrix.
   Check a squarefree annihilator with roots d,d-2,...,-d and use
   integer-scaled Newton interpolation of f(d-2j)=(-1)^j.
   Because Q is similar to the real symmetric normalized chain and
   A T=TQ, this certifies e^{i pi A/2} e_a = i^d e_b algebraically.
   No floating point of any kind is used for the spectral certificate. */
function verifySymbolic(d,forward,back,norms) {
  for(let h=1;h<=d;h++) {
    const M=BigInt(h*(d+1-h));
    requireTrue(forward[h-1]*back[h-1]===M,"tridiagonal products");
    requireTrue(forward[h-1]**2n*norms[h]===M*norms[h-1],
      "normalized forward coupling squared");
    requireTrue(back[h-1]**2n*norms[h-1]===M*norms[h],
      "normalized backward coupling squared");
  }
  function mul(v,shift=0n) {
    const w=v.map(x=>shift*x);
    for(let h=1;h<=d;h++) {
      w[h]+=forward[h-1]*v[h-1];
      w[h-1]+=back[h-1]*v[h];
    }
    return w;
  }
  const e0=Array(d+1).fill(0n); e0[0]=1n;

  /* e0 is cyclic: Q^k e0 is zero above coordinate k and
     coordinate k is the nonzero product of first k forward entries. */
  let power=e0.slice();
  for(let k=0;k<=d;k++) {
    requireTrue(power[k]!==0n&&power.slice(k+1).every(x=>x===0n),
      "cyclicity");
    power=mul(power);
  }
  let p=e0.slice();
  for(let j=0;j<=d;j++) p=mul(p,BigInt(2*j-d));
  requireTrue(p.every(x=>x===0n),
    "Q annihilated by distinct-root hypercube polynomial");

  const fact=[1n];
  for(let k=1;k<=d;k++) fact.push(fact[k-1]*BigInt(k));
  let v=e0.slice(), fscaled=Array(d+1).fill(0n);
  for(let k=0;k<=d;k++) {
    for(let i=0;i<=d;i++) fscaled[i]+=fact[d]/fact[k]*v[i];
    v=mul(v,BigInt(2*k-d));
  }
  requireTrue(fscaled.every((x,i)=>x===(i===d?fact[d]:0n)),
    "exact interpolation operator f(Q)e0=e_d");
}

function makeEven(d) {
  requireTrue(Number.isSafeInteger(d)&&d>=2&&d%2===0,"even d>=2");
  requireTrue(Number.isSafeInteger(d*d),"d^2 must fit exact JS indexing");
  const m=d/2;
  const p=[[0]], firstBlocks=[];
  for(let h=1;h<=m;h++) {
    const M=h*(d+1-h);
    const out=compress(p[h-1],M);
    firstBlocks.push(out.supports); p.push(out.exps);
  }
  for(let i=m+1;i<=d;i++) p.push(p[d-i].slice());
  requireTrue(p[0].length===1&&p[d].length===1,"singleton endpoints");
  const offs=[0];
  for(const es of p) offs.push(offs[offs.length-1]+es.length);
  const n=offs[d+1];
  const adj=Array.from({length:n},()=>[]);
  const layerOf=new Int32Array(n);
  for(let i=0;i<=d;i++) layerOf.fill(i,offs[i],offs[i+1]);

  const forward=[],back=[],norms=p.map(squareNorm);
  for(let h=1;h<=d;h++) {
    const M=BigInt(h*(d+1-h));
    if(h<=m) {
      const B=firstBlocks[h-1];
      for(let j=0;j<B.length;j++) for(const i of B[j])
        attachEdge(adj,offs[h-1]+i,offs[h]+j);
      forward.push(1n); back.push(M);
    } else {
      const k=d+1-h;
      const old=firstBlocks[k-1];
      for(let j=0;j<old.length;j++) for(const i of old[j])
        attachEdge(adj,offs[h-1]+j,offs[h]+i);
      forward.push(M);back.push(1n);
    }
  }

  /* Check A p_i lies in adjacent weighted-layer basis with claimed
     scalars, directly against actual entire adjacency lists. */
  const flatWeights=p.flatMap(weights);
  for(let u=0;u<n;u++) {
    const i=layerOf[u]; let left=0n,right=0n;
    for(const v of adj[u]) {
      if(layerOf[v]===i-1) left+=flatWeights[v];
      else if(layerOf[v]===i+1) right+=flatWeights[v];
      else throw new Error("edge skips layer");
    }
    requireTrue(left===(i>0?forward[i-1]*flatWeights[u]:0n),
      "actual adjacency has exact lower-layer intertwiner");
    requireTrue(right===(i<d?back[i]*flatWeights[u]:0n),
      "actual adjacency has exact upper-layer intertwiner");
  }
  verifySymbolic(d,forward,back,norms);

  const a=0,b=offs[d];
  const stats=checkGraph(adj,a,b,d,layerOf);
  const L=2*Math.ceil(Math.log2(d));
  const actualBound=BigInt(d+1)*(1n+2n*BigInt(d)**3n+
    BigInt(L)*BigInt(d)**4n);
  requireTrue(BigInt(n)<=actualBound&&BigInt(n)<=10n*BigInt(d)**6n,
    "polynomial vertex bound");
  requireTrue(stats.maxDegree<=2*d*d,"degree bound");
  return {adj,a,b,stats:{d,...stats,
    maxLayer:Math.max(...p.map(x=>x.length)),
    maxExponent:Math.max(...p.flatMap(x=>x)),
    certificate:"exact BigInt interpolation PASS"}};
}

function construct(d) {
  requireTrue(Number.isSafeInteger(d)&&d>0,"positive integer distance");
  if(d===1) {
    const adj=[[1],[0]];
    return {adj,a:0,b:1,stats:{d,...checkGraph(adj,0,1,d),
      certificate:"K2 flips at pi/2"}};
  }
  if(d%2===0) return makeEven(d);
  const base=makeEven(d-1), n=base.adj.length;
  const adj=Array.from({length:2*n},()=>[]);
  for(let u=0;u<n;u++) {
    attachEdge(adj,2*u,2*u+1);
    for(const v of base.adj[u]) if(u<v) {
      attachEdge(adj,2*u,2*v);
      attachEdge(adj,2*u+1,2*v+1);
    }
  }
  const a=2*base.a,b=2*base.b+1;
  const stats=checkGraph(adj,a,b,d);
  requireTrue(stats.vertices===2*n,"Cartesian size");
  requireTrue(BigInt(stats.vertices)<=20n*BigInt(d)**6n,"odd poly bound");
  return {adj,a,b,stats:{d,...stats,
    certificate:"exact even factor x K2, commuting exponentials PASS"}};
}

function main(args) {
  const ds=args.length?args.map(Number):[1,2,3,4,6,8,12,16,20];
  for(const d of ds) console.log(JSON.stringify(construct(d).stats));
}

if(typeof process!=="undefined" && process.argv) main(process.argv.slice(2));
