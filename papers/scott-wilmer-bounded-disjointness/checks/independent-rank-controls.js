// Exact rank deletion averaging, independent over F_101.
const MOD=101,mod=x=>((x%MOD)+MOD)%MOD;
let pow=(a,b)=>{let r=1;while(b){if(b&1)r=r*a%MOD;a=a*a%MOD;b>>=1;}return r;};
let pc=x=>{let s=0;while(x){x&=x-1;s++;}return s;};
function rank(A){let B=A.map(a=>a.slice()),m=B.length,n=B[0]?.length||0,c=0;for(let j=0;j<n&&c<m;j++){let i=c;while(i<m&&!B[i][j])i++;if(i===m)continue;[B[c],B[i]]=[B[i],B[c]];let u=pow(B[c][j],MOD-2);for(let t=j;t<n;t++)B[c][t]=B[c][t]*u%MOD;for(let i=c+1;i<m;i++)if(B[i][j]){let u=B[i][j];for(let t=j;t<n;t++)B[i][t]=mod(B[i][t]-u*B[c][t]);}c++;}return c;}
let seed=771983;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n);let count={matrices:0,projections:0,maxColumns:0,rankLossCases:0};
for(let r=1;r<=4;r++){let n=2*r+1,M=[];for(let x=0;x<1<<n;x++)if(pc(x)===r)M.push(x);count.maxColumns=Math.max(count.maxColumns,M.length);
for(let z=0;z<80;z++){let q=1+rnd(Math.min(28,M.length)),A=Array.from({length:q},()=>M.map(()=>rnd(5)?0:rnd(MOD))),d=rank(A),sum=0,best=0;for(let j=0;j<n;j++){let B=A.map(a=>a.filter((_,i)=>!(M[i]>>j&1))),e=rank(B);sum+=e;best=Math.max(best,e);count.projections++;}if(sum<(r+1)*d||best<Math.ceil((r+1)*d/n))throw Error('rank lower');if(best<d)count.rankLossCases++;count.matrices++;}}
text(count);