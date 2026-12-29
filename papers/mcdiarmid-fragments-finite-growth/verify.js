'use strict';
const check=(x,m)=>{if(!x)throw Error(m)};
const pop=x=>{let s=0;for(;x;x&=x-1)s++;return s};
const bits=x=>{const out=[];for(;x;x&=x-1)out.push(31-Math.clz32(x&-x));return out};
const add=(A,u,v)=>{A[u]|=1<<v;A[v]|=1<<u};
const rem=(A,u,v)=>{A[u]&=~(1<<v);A[v]&=~(1<<u)};
function make(p,g,mask){
  const A=new Int32Array(p*(g+1)), l=(i,a)=>p+i*g+a;
  for(let i=0;i<p;i++){
    for(let j=i+1;j<p;j++)add(A,i,j);
    for(let a=0;a<g;a++)add(A,i,l(i,a));
  }
  for(let a=0;a<g;a++){
    add(A,l(0,a),l(0,(a+1)%g));
    for(let j=1;j<p;j++)add(A,l(0,a),l(j,a));
  }
  let bit=0;
  for(let i=1;i<p;i++)for(let j=i+1;j<p;j++)for(let d=0;d<g;d++,bit++){
    if((mask>>bit)&1)for(let a=0;a<g;a++)add(A,l(i,a),l(j,(a+d)%g));
  }
  return A;
}
function conn(A){
  let s=0,t=1;
  while(t){const q=t&-t;t^=q;s|=q;t|=A[31-Math.clz32(q)]&~s}
  return pop(s)===A.length;
}
function bridges(A){
  const b=[];
  for(let u=0;u<A.length;u++)for(const v of bits(A[u]))if(v>u){
    rem(A,u,v);if(!conn(A))b.push([u,v]);add(A,u,v);
  }
  return b;
}
function refine(A){
  let c=Array.from(A,pop).map(String);
  for(let k=0;k<4;k++){
    let typ=c.map((x,i)=>[x,...bits(A[i]).map(j=>c[j]).sort()].join(','));
    let keys=Array.from(new Set(typ)).sort();
    c=typ.map(x=>String(keys.indexOf(x)));
  }
  return c.map(Number);
}
function invariant(A){
  let c=refine(A);
  return c.map((d,i)=>[d,pop(A[i]),bits(A[i]).map(j=>c[j]).sort().join(',')].join(':')).sort().join('|');
}
function iso(A,B,a=-1,b=-1){
  if(A.length!==B.length)return false;
  const n=A.length,C=refine(A),D=refine(B),pa=new Int32Array(n).fill(-1);
  const allow=C.map((u,i)=>D.reduce((m,v,j)=>m|((u===v&&pop(A[i])===pop(B[j]))?(1<<j):0),0));
  if(a>=0&&!(allow[a]&(1<<b)))return false;
  let ua=(1<<n)-1, ub=ua;
  if(a>=0){ua^=1<<a;ub^=1<<b;pa[a]=b}
  function dfs(U,V){
    if(!U)return true;
    let i=-1,M=0,nn=n+1;
    for(const x of bits(U)){
      let m=allow[x]&V;
      for(let y=0;y<n&&m;y++)if(pa[y]>=0)m&=(A[x]&(1<<y))?B[pa[y]]:~B[pa[y]];
      let d=pop(m);if(!d)return false;if(d<nn){i=x;M=m;nn=d;if(d===1)break;}
    }
    for(const y of bits(M)){
      pa[i]=y;if(dfs(U^(1<<i),V^(1<<y)))return true;pa[i]=-1;
    }
    return false;
  }
  return dfs(ua,ub);
}
function reps(A){
  const out=[];
  for(let i=0;i<A.length;i++)if(!out.some(j=>iso(A,A,i,j)))out.push(i);
  return out;
}
function join(A,B,a,b){
  const U=new Int32Array(A.length+B.length);
  for(let i=0;i<A.length;i++)U[i]=A[i];
  for(let j=0;j<B.length;j++)U[A.length+j]=B[j]<<A.length;
  add(U,a,A.length+b);return U;
}
function run(){
 let results=[];
 for(const [p,g] of [[3,3],[3,4],[4,3]]){
  const n=p*(g+1),count=1<<(g*(p-1)*(p-2)/2),classes=new Map(),types=[];
  let largestOrbitCount=0,maxFiber=1;
  for(let m=0;m<count;m++){
    const A=make(p,g,m);
    check(conn(A)&&bridges(A).length===0,'baseline bridge or disconnected');
    const key=invariant(A);
    if(!classes.has(key))classes.set(key,[]);
    const grp=classes.get(key),old=grp.find(x=>iso(A,x.A));
    if(old){old.n++;maxFiber=Math.max(maxFiber,old.n);}
    else{
      const R=reps(A);
      check(R.length<=2*p,'Orbit overshoot');
      const map=Array.from(A,(_,i)=>R.find(r=>iso(A,A,i,r)));
      check(map.every(v=>v!==undefined),'Orbit partition missing vertex');
      largestOrbitCount=Math.max(largestOrbitCount,R.length);
      const x={A,n:1,R,map};grp.push(x);types.push(x);
    }
  }
  let joins=0,pairs=0,frozen=0;
  if(p===3&&g===3)for(let i=0;i<types.length;i++)for(let j=i;j<types.length;j++){
    const {A,R,map}=types[i],{A:B,R:S,map:mb}=types[j];
    pairs++;
    for(const a of R)for(const b of S){
      const U=join(A,B,a,b),V=bridges(U);
      check(conn(U)&&V.length===1&&V[0][0]===a&&V[0][1]===n+b,'Wrong bridge in join');
      rem(U,a,n+b);check(!conn(U),'Delete did not restore disconnected components');
      check(U.slice(0,n).every((x,k)=>x===A[k]),'Changed first atom');
      check(U.slice(n).every((x,k)=>x===(B[k]<<n)),'Changed second atom');
      joins++;
    }
    for(let a=0;a<n;a++)for(let b=0;b<n;b++){
      check(iso(join(A,B,a,b),join(A,B,map[a],mb[b])),'Orbit choices not isomorphic');
      frozen++;
    }
  }
  const bad=make(p,g,0); rem(bad,1,p+g);
  check(conn(bad)&&bridges(bad).some(([a,b])=>a===p&&b===p+g),'Mutation failed to create bridge');
  results.push({p,g,n,labelled:count,types:types.length,maxFiber,largestOrbitCount,pairs,joins,frozen,mutation:'PASS'});
 }
 return results;
}
console.log(JSON.stringify(run(),null,2));

