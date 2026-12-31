// Exhaustive maximum-length AB choices, independent of author sampled choices.
const pc=x=>{let s=0;while(x){x&=x-1;s++;}return s;};
const comb=(n,k)=>{let a=[];for(let x=0;x<1<<n;x++)if(pc(x)===k)a.push(x);return a;};
const bin=(n,k)=>comb(n,k).length;
let S={cases:0,mixed:0,isolatedOnly:0,noIsolate:0,firstStates:0,secondStates:0,firstTransitions:0,secondTransitions:0,projectionCases:0,maxPQoverD:0,weightedTests:0,extremalSystems:0,disjointChecks:0};let seed=938712;const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);
function test(r,n,A){let m=A.length;if(!m)return;let N=A.map(x=>A.reduce((s,y,j)=>s|(!(x&y)?1<<j:0),0)),iso=0;N.forEach((v,i)=>{if(!v)iso|=1<<i;});let all=(1<<m)-1;S.cases++;if(!iso)S.noIsolate++;else if(iso===all)S.isolatedOnly++;else S.mixed++;
// Every possible actual-edge deletion on isolated types realized by B of size r+1
// using fresh elements outside the union if necessary.
let B=[];for(let x=0;x<1<<n;x++)if(pc(x)<=r+1){let mask=A.reduce((s,y,j)=>s|((iso>>j&1)&&!(x&y)?1<<j:0),0);if(mask)B.push(mask);}
let U=[...new Set(N.filter(Boolean))],V=[...new Set(B)];
function best(T,D,key){let memo=new Map([[0,0]]);function go(t){if(memo.has(t))return memo.get(t);S[key+'States']++;let v=0;for(let d of D){if(!(d&t))continue;S[key+'Transitions']++;v=Math.max(v,1+go(t&~d));}memo.set(t,v);return v;}return go(T);}
let p=best(all&~iso,U,'first'),q=best(iso,V,'second'),d=bin(2*r,r);
if(p+q>d-(iso?1:0))throw Error(JSON.stringify({r,n,A,p,q,d}));if(iso)S.maxPQoverD=Math.max(S.maxPQoverD,(p+q)/d);
// Simulate random positive occurrence multiplicities; witnesses chosen from V
// to cover isolates, actual t is max weighted deletion of first/second masks.
if(iso){let w=A.map(()=>1+rand(10)),W=t=>w.reduce((s,x,i)=>s+((t>>i&1)?x:0),0),selected=[];
let left=iso;while(left){let P=V.filter(x=>x&left),x=P[rand(P.length)];selected.push(x);left&=~x;}
let t=Math.max(...U.map(W),...selected.map(W));if(W(all)>(d-1)*t)throw Error('weighted');S.weightedTests++;}
}
let E=comb(5,2);for(let z=1;z<1<<E.length;z++)test(2,5,E.filter((_,i)=>z>>i&1));
for(let r=1;r<=4;r++)for(let v=0;v<300;v++){let n=Math.max(2*r,3)+rand(2),X=comb(n,r),A=[];for(let i=0;i<Math.min(11,X.length);i++){let j=rand(X.length);A.push(X[j]);X.splice(j,1);}if(v%3===0){A=A.filter(x=>x&1);}else if(v%3===1&&A.length){let f=A[0];A=A.filter(x=>(x&f)||rand(4)===0);}test(r,n,A);}
for(let r=2;r<=4;r++)for(let s=1;s<=5;s++){let C=comb(2*r,r),U=(1<<(2*r))-1,petals=new Map(),F=[];for(let x of C){if(!petals.has(x)){let V=[];for(let i=0;i<=s;i++)V.push(2*r+((x+3*i)%9));V=[...new Set(V)];while(V.length<s+1)V.push(2*r+V.length+12);petals.set(x,V);petals.set(U^x,V);}for(let a of petals.get(x))F.push([x,a]);}
let ints=comb(2*r,r+1).map(x=>[x,-1]);for(let z of [0,1]){let G=z?F.concat(ints):F;for(let i=0;i<G.length;i++){let c=0;for(let j=0;j<G.length;j++){S.disjointChecks++;if(!(G[i][0]&G[j][0])&&(G[i][1]===-1||G[j][1]===-1||G[i][1]!==G[j][1]))c++;}if(c!==(G[i][1]===-1?0:s))throw Error('extremal');}S.extremalSystems++;}}
text(S);