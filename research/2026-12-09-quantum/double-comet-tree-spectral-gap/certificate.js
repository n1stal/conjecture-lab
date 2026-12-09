/* Double-comet conjecture, exact directed-interval residual certificate. No dependencies.
Run in Node.js: node certificate.js. Numeric search only proposes brackets; all pruning uses
outward-rounded endpoints and verified LDL inertia. All integer shape IDs/counts < 2^53. */

const buff=new ArrayBuffer(8),f=new Float64Array(buff),b=new BigUint64Array(buff);
function up(x){if(Number.isNaN(x))throw Error("NaN upper");if(x===Infinity)return x;if(x===0)return Number.MIN_VALUE;f[0]=x;b[0]+=x>0?1n:-1n;return f[0]}
function dn(x){if(Number.isNaN(x))throw Error("NaN lower");if(x===-Infinity)return x;if(x===0)return -Number.MIN_VALUE;f[0]=x;b[0]+=x>0?-1n:1n;return f[0]}
const addU=(x,y)=>up(x+y),addL=(x,y)=>dn(x+y),subU=(x,y)=>up(x-y),subL=(x,y)=>dn(x-y),mulU=(x,y)=>up(x*y),mulL=(x,y)=>dn(x*y),divU=(x,y)=>up(x/y),divL=(x,y)=>dn(x/y);
function sqrtBounds(x){if(x===0)return [0,0];let a=Math.sqrt(x),lo=dn(a),hi=up(a);while(mulU(lo,lo)>x)lo=dn(lo);while(mulL(hi,hi)<x)hi=up(hi);return [lo,hi]}
function powL(a,k){let x=1;while(k--)x=mulL(x,a);return x}
function compBound(n){let u=Infinity,kb;
 for(let k=3;2*k+2<=n;k++){let h=n-2*k-2,d=powL(k-1,h>>1);if(h%2)d=mulL(d,sqrtBounds(k-1)[0]);let coeff=h===0?1:subU(1,divL(2,k*(k+1)));let g=divU(coeff,d);if(g<u){u=g;kb=k}}
 return [u,kb]}
const phi=Array.from({length:300},(_,t)=>addU(2,sqrtBounds(t*t+4)[1]));
function checkNode(n,qlo,qhi,u){
 // β>2+1/162−u. q interval dyadic exactly.
 let blo=addL(qhi,divL(1,qhi)),bhi=addU(qlo,divU(1,qlo));
 let lowBeta=subL(addL(2,divL(1,162)),u);
 if(bhi<lowBeta)return [];
 blo=Math.max(blo,lowBeta,2);
 let xlo=mulL(blo,blo),xhi=mulU(bhi,bhi),Rhi=addU(bhi,u),R2hi=mulU(Rhi,Rhi);
 if(2*xlo>n-1)return [];
 let Nlo=Math.max(4,Math.floor(xlo)),Nhi=Math.min(n-2,Math.floor(R2hi));
 // coarse N range: limit subdivision
 if(Nhi-Nlo>1)return null;
 let c=divL(mulL(blo,subL(blo,1)),subU(subU(n,mulL(2,blo)),2));
 const P=[1,Rhi],Rat=[0,Rhi];let rat=Rhi;
 for(let i=2;i<=n;i++){rat=subU(Rhi,divL(1,rat));P[i]=mulU(P[i-1],rat);Rat[i]=rat}
 let out=[];
 for(let N1=Nlo;N1<=Nhi;N1++)for(let N2=N1;N2<=Nhi;N2++){
   if(N1+N2+2>n)continue;
   for(let E=0;E<=n-N1-N2;E++){
     let S=n-N1-N2-E,den=mulU(P[S>>1],P[(S+1)>>1]),cut=mulU(u,den);
     if(c>cut)break;
     for(let e1=0;e1<=E;e1++){
       let e2=E-e1;
       if(N1===N2&&e1>e2)continue;
       // Exact necessary beta² <= N−j+q²+q(e+j) => q^{-2}+2<=N−j+q(e+j)
       const opts=(N,e)=>{
         let ans=[];
         for(let j=0;j<=N-3;j++){
           let rhs=addU(N-j,mulU(qhi,e+j)),lhs=addL(divL(1,mulU(qhi,qhi)),2);
           if(lhs>rhs)continue;
           let t=e+j,M=phi[t],mass=0;
           let q2hi=mulU(qhi,qhi);
           if(t<subL(divL(1,q2hi),q2hi)){
              let z=mulU(t,divU(q2hi,addL(1,q2hi))); 
              let pe=divU(mulU(t,q2hi),subL(1,z));
              let se=divU(t,subL(xlo,t));
              let radiusUpper=addU(addU(N-j,q2hi),Math.max(pe,se));
              if(xlo>radiusUpper)continue;
           }
           if(xlo>M){let diff=subL(xlo,M);mass=divL(1,addU(2,divU(2*(t+1),mulL(diff,diff))))}
           ans.push([j,mass]);
         }return ans
       }
       for(let [j1,m1] of opts(N1,e1))for(let [j2,m2] of opts(N2,e2)){
         if(N1===N2&&(e1===e2&&j1>j2))continue;
         if(E===0&&j1===0&&j2===0&&N1===N2)continue; // desired
         if(mulL(m1,m2)>mulU(cut,cut))continue;
         let t=E+j1+j2,M=phi[t],ss=(S>=3?t+2:2*t+2),d=N1+N2-j1-j2+2;
         if(S>=1&&xlo>M){let diff=subL(xlo,M);
            // monotonic formula in x lower and M upper; numerator 3xlo−M use conservative up
            let term=divU(mulU(ss,subU(mulU(3,xlo),M)),mulL(xlo,mulL(diff,diff)));
            let der=addU(addU(2,divU(d,xlo)),term);
            if(4>mulU(mulU(u,P[S]),der))continue;
         }
         
// Individual hub-to-root attenuation bound: α_i² ≤ Rg in BOTH center types.
let anyD=false,Dlist=[];
for(let chi=0;chi<=Math.min(1,S);chi++){
 let S0=S-chi;
 for(let D1=0;D1<=S0;D1++){let D2=S0-D1;
  if(D1+e1<1||D2+e2<1)continue;
  // E_i=0, j_i=0 implies actual broom, hence exact radius lower from handle length.
  if(e1===0&&j1===0&&D1>=2&&addL(N1,divL(1,mulU(Rat[D1],Rat[D1-1])))>R2hi)continue;
  if(e2===0&&j2===0&&D2>=2&&addL(N2,divL(1,mulU(Rat[D2],Rat[D2-1])))>R2hi)continue;
  let mass=(N,e,D,m)=>Math.max(m,divL(mulL(blo,subL(blo,1)),mulU(2,subU(subU(N+e+D,blo),1))));
  let a1=Math.max(0,divL(mass(N1,e1,D1,m1),mulU(P[D1],P[D1]))),a2=Math.max(0,divL(mass(N2,e2,D2,m2),mulU(P[D2],P[D2])));
  let ug=mulU(Rhi,u);
  if(a1>ug||a2>ug)continue;
  if(chi===1&&addL(a1,a2)>ug)continue;
  if(chi===0&&mulL(a1,a2)>mulU(u,u))continue;
  anyD=true;Dlist.push([chi,D1,D2]);
 }
}
for(let [chi,D1,D2] of Dlist)out.push([N1,N2,E,e1,j1,j2,chi,D1,D2]);
       }
     }
   }
 }
 return out;
}
function run(n,start=8,stop=15){
 let [u,k]=(n<34?exactComp(n):compBound(n)),stats={visited:0,ok:0,res:new Map,umax:0},qmax=1;
 function rec(a,b,depth){stats.visited++;let r=checkNode(n,a,b,u);
  if(r!==null&&r.length===0){stats.ok++;return}
  if(depth>=stop){
   if(r===null)throw Error("N range");
   for(let row of r){let key=row.join(",");let q=stats.res.get(key); if(!q)stats.res.set(key,[a,b,1]); else{q[0]=Math.min(q[0],a);q[1]=Math.max(q[1],b);q[2]++}}
   return
  }
  let m=(a+b)/2;rec(a,m,depth+1);rec(m,b,depth+1)
 }
 rec(1/16,1,0);
 return {n,u,k,visited:stats.visited,cases:stats.res.size,patterns:[...stats.res.entries()]}
}

function subU_(a,b){return subU(a,b)}
function countUpperChain(n,k,x){
 let l=n-2*k,N=l+(k?2:0),lo=x,hi=x,neg;
 if(lo>0)neg=0; else if(hi<0)neg=1;else return null
 for(let i=1;i<N;i++){
  let w=k&&(i===1||i===N-1)?k:1;
  // exact denominator interval all positive or all negative; w/div decreases in d
  let quotLo=divL(w,hi),quotHi=divU(w,lo);
  lo=subL(x,quotHi);hi=subU(x,quotLo);
  if(hi<0)neg++;else if(lo<=0)return null
 }
 return neg
}
function eigenChainBounds(n,k,j){
 let lo=0,hi=n;
 for(let i=0;i<90;i++){
   let m=(lo+hi)/2;if(m===lo||m===hi)break;
   let c=countUpperChain(n,k,m);
   if(c===null){ // use nearby points verified separately
     let a=m,b=m;
     for(let j2=0;j2<64;j2++){a=dn(a);b=up(b)}
     let ca=countUpperChain(n,k,a),cb=countUpperChain(n,k,b);
     if(ca!==null&&ca>=j)lo=a;
     if(cb!==null&&cb<j)hi=b;
     break
   }
   if(c>=j)lo=m;else hi=m;
 }
 return [lo,hi]
}
function exactComp(n){
 let [u,kb]=compBound(n);
 for(let k=0;2*k+2<=n;k++){let a=eigenChainBounds(n,k,1),b=eigenChainBounds(n,k,2),g=subU(a[1],b[0]);if(g<u){u=g;kb=k}}
 return [u,kb]
}

const maxsize=7;
const types=[null],forests=Array.from({length:maxsize+1},()=>[]);forests[0]=[[]];
let rt=[];
for(let s=1;s<=maxsize;s++){
 // all rooted trees of size s from forests of size s−1
 for(let F of forests[s-1]){let t={id:types.length,size:s,children:F};types.push(t);rt.push(t)}
 // all forests of size s using types known up to s
 let Fs=[];
 function rec(remainder,min,sel){if(remainder===0){Fs.push(sel.slice());return}for(let id=min;id<types.length;id++){let t=types[id];if(t.size>remainder)break;sel.push(id);rec(remainder-t.size,id,sel);sel.pop()}}
 rec(s,1,[]);forests[s]=Fs
}
function hubForests(c,t){
 let out=[];
 function rec(rem,min,sel){if(rem===0){if(sel.length<=c)out.push([...Array(c-sel.length).fill(1),...sel]);return}
 if(sel.length>=c)return;for(let id=min;id<types.length;id++){let z=types[id].size-1;if(z>rem)break;sel.push(id);rec(rem-z,id,sel);sel.pop()}}
 rec(t,2,[]);return out
}
function pathForests(D,t,cb){
 let L=[];
 function rec(i,rem){if(i===D){if(rem===0)cb(L);return}
 for(let s=0;s<=rem;s++)for(let F of forests[s]){L.push(F);rec(i+1,rem-s);L.pop()}}
 rec(0,t)
}
function allShapes(N,e,j,D,cb){
 let d=N-j,t=e+j-(D===0?1:0),c=d-(D?1:0);if(!D&&t<0)return;
 for(let th=0;th<=t;th++)for(let hf of hubForests(c,th)){
  pathForests(D,t-th,pf=>{
   let pa=[-1];for(let i=1;i<=D;i++)pa.push(i-1);
   function attach(id,p){let v=pa.length;pa.push(p);for(let f of types[id].children)attach(f,v)}
   for(let f of hf)attach(f,0);
   for(let i=0;i<D;i++)for(let f of pf[i])attach(f,i+1)
   if(pa.length!==N+e+D)throw Error("shape size")
   cb(pa,D)
  })
 }
}

function countTree(pa,x,detail=false){
 let lo=new Float64Array(pa.length),hi=new Float64Array(pa.length);lo.fill(x);hi.fill(x);let neg=0;
 for(let i=pa.length-1;i>=0;i--){
   if(hi[i]<0)neg++;else if(lo[i]<=0)return null;
   if(i>0){let p=pa[i],qlo=divL(1,hi[i]),qhi=divU(1,lo[i]);lo[p]=subL(lo[p],qhi);hi[p]=subU(hi[p],qlo)}
 }
 return detail?{neg,lo,hi}:neg
}
function pdNum(pa,x){
 let d=new Float64Array(pa.length);d.fill(x);
 for(let i=pa.length-1;i>=0;i--){if(!(d[i]>0))return false;if(i>0)d[pa[i]]-=1/d[i]}
 return true
}
function rootRadius(pa){
 let a=0,c=pa.length;
 for(let iter=0;iter<45;iter++){let m=(a+c)/2;if(pdNum(pa,m))c=m;else a=m}
 let est=(a+c)/2,eps=2**-35;
 for(let k=0;k<20;k++,eps*=2){
  let lo=dn(est-eps),hi=up(est+eps),cl=countTree(pa,lo),ch=countTree(pa,hi);
  if(cl!==null&&cl>0&&ch===0)return [lo,hi]
 }
 throw Error("radius uncertified")
}
// Certified lower upper Perron coordinates relative to hub: cavity pivots on all proper rooted subtrees.
function markWeight(pa,D,rlo,rhi){
 function calc(x,upper){
   const a=new Float64Array(pa.length);a.fill(x);
   for(let i=pa.length-1;i>=1;i--){
      if(!(a[i]>0))return null;
      let q=upper?divL(1,a[i]):divU(1,a[i]);a[pa[i]]=upper?subU(a[pa[i]],q):subL(a[pa[i]],q);
   }
   // if upper on pivots (at rhi), lower coordinate; vice versa
   const coords=new Float64Array(pa.length);coords[0]=1;
   let norm2=1,max=1;
   for(let i=1;i<pa.length;i++){let p=pa[i];coords[i]=upper?mulL(coords[p],divL(1,a[i])):mulU(coords[p],divU(1,a[i]));max=Math.max(max,coords[i]);norm2=upper?addL(norm2,mulL(coords[i],coords[i])):addU(norm2,mulU(coords[i],coords[i]));}
   return {norm2,max,root:coords[D]}
 }
 let l=calc(rhi,true),u=calc(rlo,false);if(!l||!u)return {bad:false,alpha:0,max:0,upper:Infinity};
 if(l.max>1)return {bad:true};
 return {bad:false,alpha:divL(mulL(l.root,l.root),u.norm2),upper:divU(mulU(u.root,u.root),l.norm2),max:l.max};
}
function branches(params,maxU){
 const map=new Map;let stats={shapes:0,pre:0,post:0,max:0};
 for(let p of params){let [N,e,j,D]=p.a,[qlo,qhi]=p.q;let minR=addL(qhi,divL(1,qhi)),maxR=addU(addU(qlo,divU(1,qlo)),maxU);
    // allow actual inflated range, broad safe
    let arr=[];
    allShapes(N,e,j,D,(pa)=>{
      stats.shapes++;
      let c0=countTree(pa,minR),c1=countTree(pa,maxR);
      if(c0===0||(c1!==null&&c1>0))return;
      stats.pre++;
      let [rlo,rhi]=rootRadius(pa);
      if(rhi<minR||rlo>maxR||mulU(rhi,rhi)<N||mulL(rlo,rlo)>=N+1)return;
      const a=markWeight(pa,D,rlo,rhi);
      if(a.bad)return;
      arr.push({pa,D,rlo,rhi,alpha:a.alpha,aup:a.upper});stats.post++;
    });
    stats.max=Math.max(stats.max,arr.length);
    arr.sort((a,b)=>a.rlo-b.rlo);
    map.set(p.key,arr);
 }
 return {map,stats}
}

function rawPairs(branchData,checkOut){
 let map=new Map(branchData),out=[],stats={potential:0,rad:0,alpha:0,rooted:0};
 for(let ob of checkOut){let {n,u,k,patterns}=ob;for(let [key,[qlo,qhi]]of patterns){
  let [N1,N2,E,e1,j1,j2,chi,D1,D2]=key.split(",").map(Number),e2=E-e1;
  let betaLo=addL(qhi,divL(1,qhi)),betaHi=addU(qlo,divU(1,qlo)),rHi=addU(betaHi,u);
  for(let a=0;a<=e1;a++)for(let b=0;b<=e2;b++){
   if(!chi&&(a!==e1||b!==e2))continue;
   let z=E-a-b;
   let A=map.get([N1,a,j1,D1].join(","))||[],B=map.get([N2,b,j2,D2].join(","))||[];
   for(let x of A)for(let y of B){
     stats.potential++;
     if(x.rhi<betaLo||x.rlo>rHi||y.rhi<betaLo||y.rlo>rHi)continue;
     if(chi){if(x.rhi<y.rlo||y.rhi<x.rlo)continue}
     else if(subL(x.rlo,y.rhi)>u||subL(y.rlo,x.rhi)>u)continue;
     stats.rad++;
     let R=Math.min(rHi,addU(Math.min(x.rhi,y.rhi),u)),budget=mulU(R,u);
     if(x.alpha>budget||y.alpha>budget)continue;
     if(chi&&addL(x.alpha,y.alpha)>budget)continue;
     if(!chi&&mulL(x.alpha,y.alpha)>mulU(u,u))continue;
     stats.alpha++;
     // true branch radii > beta for edge decomposition, both actual approx; no extra condition
     out.push({n,u,k,x,y,chi,z,meta:{N1,N2,E,a,b,j1,j2,D1,D2}});
   }
  }
 }}
 return {out,stats}
}

function join(pa1,D1,pa2,D2,chi,extras=[]){
 let n=pa1.length+pa2.length+chi,edges=[],off=pa1.length;
 for(let i=1;i<pa1.length;i++)edges.push([i,pa1[i]]);
 for(let i=1;i<pa2.length;i++)edges.push([off+i,off+pa2[i]]);
 if(chi){let c=n-1;edges.push([D1,c],[off+D2,c]);
  function attach(t,p){let v=n++;edges.push([v,p]);for(let f of types[t].children)attach(f,v)}
  for(let f of extras)attach(f,c);
 }else edges.push([D1,off+D2]);
 let adj=Array.from({length:n},()=>[]);for(let[u,v]of edges){adj[u].push(v);adj[v].push(u)}
 let L=[0],par=[-1],idx=new Int32Array(n);idx.fill(-1);idx[0]=0;
 for(let i=0;i<L.length;i++){for(let v of adj[L[i]])if(idx[v]===-1){idx[v]=L.length;L.push(v);par.push(i)}}
 if(par.length!==n)throw Error("disconnected")
 return par
}
function inertiaNumeric(pa,x){
 let d=new Float64Array(pa.length);d.fill(x);let neg=0;
 for(let i=pa.length-1;i>=0;i--){if(d[i]===0)d[i]=1e-100;if(d[i]<0)neg++;if(i>0)d[pa[i]]-=1/d[i]}return neg
}
function topBounds(pa,j){
 let a=-pa.length,b=pa.length;
 for(let iter=0;iter<48;iter++){let m=(a+b)/2;if(inertiaNumeric(pa,m)>=j)a=m;else b=m}
 let r=(a+b)/2,eps=2**-35;
 for(let k=0;k<20;k++,eps*=2){let lo=dn(r-eps),hi=up(r+eps),c0=countTree(pa,lo),c1=countTree(pa,hi);if(c0!==null&&c1!==null&&c0>=j&&c1<j)return [lo,hi]}
 throw Error("eig uncertified")
}
function finalCheck(pairs){
 let res=[];
 for(let c of pairs){let F=c.chi?forests[c.z]:[[]];for(let f of F){
   let pa=join(c.x.pa,c.x.D,c.y.pa,c.y.D,c.chi,f);
   if(pa.length!==c.n)throw Error("n mismatch")
   let r=topBounds(pa,1),b=topBounds(pa,2),glo=subL(r[0],b[1]);
   res.push({n:c.n,glo,u:c.u,ratio:glo/c.u,pass:glo>c.u,pa});
 }}
 return res
}

function main(){
 const results=[];
 for(let n=21;n<=199;n++)results.push(run(n,0,12));
 const residual=results.filter(r=>r.cases);
 const params=new Map;
 for(let o of residual)for(let[key,q] of o.patterns){
  let [N1,N2,E,e1,j1,j2,chi,D1,D2]=key.split(",").map(Number),e2=E-e1;
  function add(N,e,j,D){
   if(e+j>maxsize-1)throw Error("shape size budget");
   let key=[N,e,j,D].join(","),old=params.get(key);
   if(!old)params.set(key,q.slice(0,2));else{old[0]=Math.min(old[0],q[0]);old[1]=Math.max(old[1],q[1])}
  }
  for(let a=0;a<=e1;a++)if(chi||a===e1)add(N1,a,j1,D1);
  for(let a=0;a<=e2;a++)if(chi||a===e2)add(N2,a,j2,D2);
  if(chi&&E>maxsize)throw Error("center-extra budget")
 }
 const P=[...params].map(([key,q])=>({key,a:key.split(",").map(Number),q}));
 const maxU=Math.max(0,...residual.map(o=>o.u));
 const {map,stats:branchStats}=branches(P,maxU);
 const {out:pairs,stats:pairStats}=rawPairs([...map],residual);
 const final=finalCheck(pairs);
 if(final.some(x=>!x.pass))throw Error("UNEXCLUDED NONCOMET: "+JSON.stringify(final.filter(x=>!x.pass)));
 return {
  intervals:results.reduce((s,x)=>s+x.visited,0),
  residual:residual.map(({n,visited,cases})=>({n,visited,cases})),
  params:params.size,branchStats,pairStats,final
 };
}

console.log(JSON.stringify(main(),null,2));
