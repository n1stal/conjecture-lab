// Independent final-text sanity controls for Alon–Defant.
let C={compressionFamilies:0,compressionTests:0,agreeingCompression:0,downsets:0,extensions:0,graphCases:0,subsets:0,irredundant:0};
function assert(x,m){if(!x)throw Error(m)}
function tuples(b){let a=[[]];for(let z of b)a=a.flatMap(v=>Array.from({length:z},(_,j)=>v.concat(j)));return a}
function agree(a,b){return a.some((x,i)=>x===b[i])}
function familyAgree(F){return F.every((a,i)=>F.slice(i+1).every(b=>agree(a,b)))}
function vec(a){let v=[1n];for(let x of a)v=v.flatMap(z=>[z,z*BigInt(x)]);return v}
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a}
function rank(F){let A=F.map(vec);if(!A.length)return 0;let r=0;for(let j=0;j<A[0].length&&r<A.length;j++){let i=r;while(i<A.length&&!A[i][j])i++;if(i===A.length)continue;[A[i],A[r]]=[A[r],A[i]];for(let k=r+1;k<A.length;k++)if(A[k][j]){let p=A[r][j],q=A[k][j],g=gcd(p,q);A[k]=A[k].map((x,z)=>x*(p/g)-A[r][z]*(q/g));let d=A[k].reduce(gcd,0n);if(d)A[k]=A[k].map(x=>x/d)}r++}return r}
function comp(F,i){let M=new Map();for(let x of F){let y=x.slice();y[i]=0;let k=y.join(',');if(!M.has(k))M.set(k,[y,0]);M.get(k)[1]++}return Array.from(M.values()).flatMap(([y,n])=>Array.from({length:n},(_,j)=>{let x=y.slice();x[i]=j;return x}))}
for(let b of [[3,3],[2,3,2],[4,2]]){let A=tuples(b);for(let z=0;z<2**A.length;z++){let F=A.filter((_,i)=>z&(1<<i)),R=rank(F),a=familyAgree(F);C.compressionFamilies++;for(let i=0;i<b.length;i++){let G=comp(F,i);C.compressionTests++;assert(rank(G)<=R,'rank compression');if(a){C.agreeingCompression++;assert(familyAgree(G),'agree compression')}}}}
function pop(s){let k=0;while(s){s&=s-1;k++}return k}
for(let t=1;t<=4;t++){let n=1<<t,U=n-1;for(let f=0;f<2**n;f++){let D=Array.from({length:n},(_,i)=>i).filter(i=>f&(1<<i));if(!D.every(i=>D.every(j=>(i|j)!==U)&&Array.from({length:t},(_,j)=>i&~(1<<j)).every(j=>f&(1<<j))))continue;C.downsets++;for(let j=0;j<t;j++){let d=new Set(D);while(d.size<n/2){let H=Array.from({length:n},(_,i)=>i).filter(i=>!(i&(1<<j))&&!d.has(i)&&!d.has(U^i));H.sort((a,b)=>pop(a)-pop(b));let z=H[0];assert(z!==undefined,'hole');for(let s=z;;s=(s-1)&z){if(s!==z)assert(d.has(s),'proper subset');if(!s)break}d.add(z);C.extensions++;assert([...d].every(i=>!d.has(U^i)),'complement-free')}}}}
let partitions=[[1,1],[2,1],[3,1],[2,2],[1,1,1],[2,1,1],[1,1,1,1],[3]];
let inputs=partitions.map(a=>[a]);for(let a of partitions)for(let b of partitions)if(a.reduce((s,x)=>s+x,0)*b.reduce((s,x)=>s+x,0)<=16)inputs.push([a,b]);
inputs.push([[2,1],[1,1],[1,1]],[[2,1],[2,1],[1,1]],[[1,1],[1,1],[1,1],[1,1]]);
for(let p of inputs){let A=[[]];for(let f of p)A=A.flatMap(a=>f.flatMap((m,j)=>Array.from({length:m},()=>a.concat(j))));let n=A.length,adj=A.map((a,i)=>A.reduce((s,b,j)=>s|(!agree(a,b)&&i!==j?1<<j:0),0)),N=adj.map((a,i)=>a|(1<<i)),alpha=0,IR=0;for(let S=0;S<2**n;S++){C.subsets++;let size=pop(S),I=Array.from({length:n},(_,i)=>i).filter(i=>S&(1<<i));if(I.every(i=>!(adj[i]&S)))alpha=Math.max(alpha,size);if(I.every(i=>!!(N[i]&~I.filter(j=>j!==i).reduce((a,j)=>a|N[j],0)))){C.irredundant++;IR=Math.max(IR,size);let L=I.filter(i=>!(adj[i]&S)),T=I.length-L.length,r=rank(L.map(i=>A[i]));assert(T<=2**p.length-2*r,'social rank')}}assert(IR===alpha,'literal IR alpha');C.graphCases++}
text(C);