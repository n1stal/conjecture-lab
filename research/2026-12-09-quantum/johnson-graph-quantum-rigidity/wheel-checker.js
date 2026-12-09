// Exact symbolic verification of the five-vertex planar wheel coefficient.
// Ordinary Node.js, no libraries, no floating-point arithmetic in polynomial stage.
// dcount = number of D4 vertices, neg = number of -1/n strand terms,
// free = number of index groups with no external legs, loops = metric loops.
"use strict";
const matching = [
  [[0,1],[2,3]], [[0,2],[1,3]], [[0,3],[1,2]]
];
function uf(n) {
  const p = Array.from({length:n}, (_,i)=>i);
  return {
    find(i) { while (p[i] !== i) i=p[i]; return i; },
    join(i,j) { i=this.find(i); j=this.find(j); if(i!==j) p[j]=i; }
  };
}
const out=Array.from({length:4},()=>new Map());
let configs=0, expanded=0, zero=0;
for(let mask=0;mask<4**5;mask++) {
  let m=mask, ch=[];
  for(let i=0;i<5;i++){ch.push(m%4);m>>=2;}
  const ds=ch.map((v,i)=>v===3?i:-1).filter(i=>i>=0);
  // Four outer vertices 0..3 have legs LEFT, OUT, RIGHT, CENTRE;
  // central vertex 4 has its four spokes; nodes 20..23 are external legs.
  const u=uf(24);
  for(let i=0;i<4;i++){
    u.join(4*i+2,4*((i+1)%4)); // outer cycle
    u.join(4*i+3,16+i);       // central spoke
    u.join(4*i+1,20+i);       // external half-edge
  }
  for(let i=0;i<5;i++)
    if(ch[i]<3)
      for(const [a,b] of matching[ch[i]]) u.join(4*i+a,4*i+b);
  const paths=new Map();
  for(let i=0;i<24;i++){
    const r=u.find(i);
    if(!paths.has(r)) paths.set(r,[]);
    paths.get(r).push(i);
  }
  let loops=0, dd=[], ed=[], ee=[];
  for(const p of paths.values()){
    const ends=p.filter(i=>i>=20).map(i=>[0,i-20])
      .concat(p.filter(i=>i<20&&ch[Math.floor(i/4)]===3)
        .map(i=>[1,Math.floor(i/4)]));
    if(!ends.length){loops++;continue;}
    if(ends.length!==2) throw Error("path endpoints");
    const [a,b]=ends;
    if(a[0]===0&&b[0]===0) ee.push([a[1],b[1]]);
    else if(a[0]===1&&b[0]===1) dd.push([a[1],b[1]]);
    else {
      const e=ends.find(x=>x[0]===0), d=ends.find(x=>x[0]===1);
      ed.push([e[1],d[1]]);
    }
  }
  configs++;
  // Expand every inner product of two p_i's = delta_ij - 1/n.
  for(let sel=0;sel<(1<<dd.length);sel++){
    const v=uf(5);
    let neg=0;
    for(let i=0;i<dd.length;i++)
      if((sel>>i)&1) v.join(...dd[i]); else neg++;
    const groups=new Map();
    for(const d of ds){const r=v.find(d);if(!groups.has(r))groups.set(r,[]);}
    for(const [e,d] of ed)groups.get(v.find(d)).push(e);
    let free=0, bad=false,pairs=ee.map(x=>x.slice()),typ=-1;
    for(const a of groups.values()){
      if(a.length===0) free++;
      else if(a.length===1||a.length===3){bad=true;break;}
      else if(a.length===2) pairs.push(a);
      else if(a.length===4) typ=3;
      else throw Error("group size");
    }
    expanded++;
    if(bad){zero++;continue;}
    if(typ!==3){
      if(pairs.length!==2)throw Error("pair count");
      const p=pairs.find(a=>a.includes(0));
      if(!p)throw Error("missing external 0");
      const b=p.find(a=>a!==0);
      typ=b===1?0:b===3?1:2; // 01|23,03|12,02|13
    } else if(pairs.length!==0) throw Error("four-index group plus pair");
    const key=[ds.length,neg,free,loops].join(",");
    out[typ].set(key,(out[typ].get(key)||0)+1);
  }
}
function assert(x,msg){if(!x)throw Error(msg);}
assert(configs===1024&&expanded===4838&&zero===904,"enumeration totals");
assert(out.map(m=>m.size).join(",")==="29,29,10,23","table lengths");
assert(out.map(m=>[...m.values()].reduce((a,b)=>a+b,0)).join(",")==="686,686,280,2282","term totals");

function mul(a,b){
  const c=Array(a.length+b.length-1).fill(0n);
  for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];
  return c;
}
function linearPower(a,k){let p=[1n];for(let i=0;i<k;i++)p=mul(p,[BigInt(a),1n]);return p;}
// A_j: coefficients of the three metric pairings and D4.
// Substitution -c=-2n/(n-2), factor -1/n, n for free,
// n-1 per closed metric loop. A_j polynomials with common denominator
// (n-2)^h (h is 5 for D4, 4 for crossing). All powers of n nonnegative here.
function polynomial(idx,h){
  const p=Array(30).fill(0n);
  for(const [key,cnt] of out[idx]) {
    const [d,z,f,l]=key.split(",").map(Number);
    const e=d-z+f;
    assert(e>=0&&h>=d,"denominator convention");
    const coef=BigInt(cnt)*((-1n)**BigInt(d+z))*(2n**BigInt(d));
    const q=mul(linearPower(-1,l),linearPower(-2,h-d));
    for(let i=0;i<q.length;i++)p[i+e]+=coef*q[i];
  }
  while(p.at(-1)===0n)p.pop();
  return p;
}
const A1=polynomial(0,5), A2=polynomial(1,5), A3=polynomial(2,4), A4=polynomial(3,5);
const same=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]);
assert(same(A1,A2),"cyclic symmetry");
assert(same(A3,[448n,-48n,-528n,432n,-127n,13n]),"cross polynomial");
assert(same(A4,[0n,-896n,288n,944n,-848n,254n,-26n]),"D4 polynomial");
assert(A4[0]===0n&&A4.slice(1).every(v=>v%2n===0n),"divide D4 by 2n");
// W=A1 I1+A2 I2+A3 Icross+A4 D4; T=I1+I2+Icross-c D4.
// Crossing coefficient after eliminating D4 is A3+A4/c.
const b=A3.map((v,i)=>v+A4[i+1]/2n);
while(b.at(-1)===0n)b.pop();
assert(same(b,[0n,96n,-56n,8n]),"final crossing polynomial");
assert(same(b,mul([0n,8n],mul([-3n,1n],[-4n,1n]))),"factorization");
const str=p=>p.map(String);
console.log(JSON.stringify({
  configs,expanded,zero, contributionCounts:out.map(m=>[...m.values()].reduce((a,b)=>a+b,0)),
  A1_numerator:str(A1),A2_numerator:str(A2),A3_numerator:str(A3),A4_numerator:str(A4),
  crossing_numerator:str(b),denominator:"(n-2)^4",
  crossing:"8*n*(n-3)*(n-4)/(n-2)^4"
},null,2));
