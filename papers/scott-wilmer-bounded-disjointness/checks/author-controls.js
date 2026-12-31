// Standalone diagnostic for mixed AB rank proof; Node.js or V8.
const prime=1009, mod=x=>((x%prime)+prime)%prime;
let seed=746123;
function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n;}
function assert(x,s){if(!x)throw Error(s);}
function pow(a,n){let b=1;while(n){if(n%2)b=mod(a*b);a=mod(a*a);n>>=1;}return b;}
function inv(x){return pow(x,prime-2);}
function combos(n,r){let out=[];function go(i,a){if(a.length===r){out.push(a);return;}for(let j=i;j<=n-r+a.length;j++)go(j+1,a.concat(j));}go(0,[]);return out;}
function rank(A){if(!A.length)return 0;A=A.map(x=>x.slice());let i=0;for(let j=0;j<A[0].length&&i<A.length;j++){let k=i;while(k<A.length&&!A[k][j])k++;if(k===A.length)continue;[A[k],A[i]]=[A[i],A[k]];let u=inv(A[i][j]);for(k=i+1;k<A.length;k++){let f=mod(A[k][j]*u);if(f)for(let l=j;l<A[0].length;l++)A[k][l]=mod(A[k][l]-f*A[i][l]);}i++;}return i;}
function det(A){A=A.map(x=>x.slice());let d=1;for(let i=0;i<A.length;i++){let k=i;while(k<A.length&&!A[k][i])k++;if(k===A.length)return 0;if(k!==i){[A[k],A[i]]=[A[i],A[k]];d=-d;}d=mod(d*A[i][i]);let u=inv(A[i][i]);for(k=i+1;k<A.length;k++){let f=mod(A[k][i]*u);if(f)for(let l=i;l<A.length;l++)A[k][l]=mod(A[k][l]-f*A[i][l]);}}return mod(d);}
function wedge(A,V,mon){return mon.map(I=>det(A.map(x=>I.map(j=>V[x][j]))));}
function dis(A,B){return A.every(x=>!B.includes(x));}
let counts=[0,0,0,0,0,0];
for(let r=1;r<=4;r++)for(let trial=0;trial<250;trial++){
 let N=2*r+(trial%3?0:1), full=combos(N,r), G=full.filter(A=>rand(100)<30+rand(45));
 if(!G.length)G=[full[0]];
 for(let i=0,m=G.length;i<m;i++)if(rand(5)===0)G.push(G[i]);
 let alive=G.map((_,i)=>i), ab=[], iso=[], lonely=G.map(A=>!G.some(B=>dis(A,B)));
 while(true){let i=alive.find(i=>!lonely[i]);if(i===undefined)break;let B=G.find(B=>dis(G[i],B));ab.push([G[i],B]);alive=alive.filter(j=>!dis(G[j],B));}
 assert(alive.length===lonely.filter(Boolean).length,"global isolation");
 while(alive.length){let A=G[alive[0]], B=Array.from({length:N},(_,i)=>i).filter(i=>!A.includes(i));while(B.length<r+1)B.push(N+B.length);iso.push([A,B]);alive=alive.filter(j=>!dis(G[j],B));}
 let p=ab.length,q=iso.length,d=combos(2*r,r).length, D=2*r+1;
 let V=Array.from({length:N+r+2},(_,i)=>Array.from({length:D},(_,j)=>pow(i+1,j)));
 let W=iso.map(([A])=>wedge(A,V,combos(D,r)));
 assert(rank(W)===q,"independent isolated");
 let found=false;for(let attempt=0;attempt<30;attempt++){
   let c=Array.from({length:2*r},()=>rand(prime)), U=V.map(v=>v.slice(0,2*r).map((a,i)=>mod(a+c[i]*v[2*r])));
   let u=rank(iso.map(([A])=>wedge(A,U,combos(2*r,r))));
   if(u*D<(r+1)*q||ab.some(([A,B])=>!det(A.concat(B).map(x=>U[x]))))continue;
   found=true;counts[3]+=u;
   for(let i=0;i<p;i++)for(let j=0;j<p;j++){let z=det(ab[i][0].concat(ab[j][1]).map(x=>U[x]));assert(i===j?z!==0:i>j?z===0:true,"triangle");counts[4]++;}
   for(let i=0;i<q;i++){for(let j=0;j<q;j++)assert(!det(iso[i][0].concat(iso[j][0]).map(x=>U[x])),"isotropic");for(let j=0;j<p;j++)for(let l=0;l<2;l++)assert(!det(iso[i][0].concat(ab[j][l]).map(x=>U[x])),"orthogonality");}
   assert(p<=d-2*u,"quotient rank");assert(p+q<=d-(q?1:0),"mixed strict");
   break;
 }
 assert(found,"projection diagnostic failed");counts[0]++;counts[1]+=p;counts[2]+=q;if(p&&q)counts[5]++;
}
console.log(JSON.stringify({families:counts[0],phase1Pairs:counts[1],phase2Pairs:counts[2],sumProjectedRanks:counts[3],pairingChecks:counts[4],mixedFamilies:counts[5]}));
// Saturated isolated star: genuinely rank-deficient after projection.
let deficits=[];
for(let r=2;r<=5;r++){
 let N=2*r+1, full=combos(N,r), A=full.filter(a=>a.includes(0));
 let V=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>pow(i+1,j)));
 let W=A.map(a=>wedge(a,V,combos(N,r)));
 let q=rank(W); assert(q===A.length,"star rank");
 let U=V.map(v=>v.slice(0,N-1)); let u=rank(A.map(a=>wedge(a,U,combos(N-1,r))));
 assert(u===combos(2*r-1,r-1).length&&u<q&&2*u>q,"deficient star rank");
 deficits.push([r,q,u]);
}
console.log(JSON.stringify({deficits}));