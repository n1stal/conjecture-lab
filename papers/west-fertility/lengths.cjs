const shortest=N=>{const B=Array(N+1),U=[[1]],best=new Int32Array(N+1).fill(2147483647);best[1]=1;
function insert(a,n){if(!a.length)return;let s=a[0];if(best[s]>n)best[s]=n;let b=B[s]??=new Map();let k=a.slice(1).join();if(!b.has(k)||b.get(k)[1]>n)b.set(k,[a,n]);}
function mul(a,b){let z=[];for(let k=0;k<Math.min(a.length,b.length);k++){let v=0;for(let j=0;j<=k;j++){v+=a[j]*b[k-j];if(v>N)break}if(v>N)break;z.push(v)}return z}
for(let t=1;2*t<=N;t++){let a=[1];for(let i=0;;i++){let x=a[i]*(2*t+2*i)*(2*t+2*i+1)/((i+1)*(2*t+i+1));if(x>N)break;a.push(x)}U[t]=a;insert(a.slice(1),2*t);}
for(let i=2;i<=N;i++){if(!B[i]) continue;for(let [a,n] of B[i].values()){if(a.length<2)continue;insert(a.slice(1),n+1);for(let t=1;a[1]+2*t*i<=N;t++)insert(mul(a,U[t]).slice(1),n+2*t+1);}for(let j=2;j<=Math.min(i,N/i);j++){if(!B[j])continue;for(let [a,n] of B[i].values())for(let [b,l] of B[j].values())insert(mul(a,b),n+l+1);}}
return Array.from(best);};
module.exports=shortest;
