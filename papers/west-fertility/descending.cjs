const classify=(N)=>{
const C=N+1;
function convolution(p,q){let w=[];for(let i=0;i<p.length;i++){let s=0;for(let j=0;j<=i;j++){s+=p[j]*q[i-j];if(s>N) return null;}w.push(s);}return w;}
function pads(t,m){let a=[1],k=2n*BigInt(t);for(let j=0;j<m;j++){let i=BigInt(j),v=BigInt(a[j])*(k+2n*i)*(k+2n*i+1n)/((i+1n)*(k+i+1n));if(v>BigInt(N))return null;a.push(Number(v));}return a;}
let deep=[],nums=new Uint8Array(N+1),counts=[];
for(let r=Math.floor(Math.log2(N));r>=0;r--){
if(!r){
for(let t=1;t*2<=N;t++)nums[2*t]=1;
for(let [a,b] of deep)for(let j=b;j<=N;j+=2*a)nums[j]=1;
for(let a=2;2*a<=N;a++)if(nums[a])for(let j=2;j<=Math.min(a,Math.floor(N/a));j++)if(nums[j])nums[a*j]=1;
nums[1]=1;break;}
let reg=new Map(),root=new Map();
function addroot(p){if(p)root.set(p.toString(),p);}
for(let t=1;;t++){let z=pads(t,r+1);if(!z)break;addroot(z.slice(1));}
for(let p of deep){
addroot(p.slice(1));
for(let t=1;;t++){let z=pads(t,r+1);if(!z)break;let q=convolution(z,p);if(!q)break;addroot(q.slice(1));}
}
let list=[...root.values()].sort((a,b)=>a[r]-b[r]),queue=[...list];for(let v of list)reg.set(v.toString(),v);
for(let i=0;i<queue.length;i++){let p=queue[i];for(let q of list){if(q[r]*p[0]>N)break;let v=convolution(p,q);if(!v)continue;let k=v.toString();if(reg.has(k))continue;reg.set(k,v);queue.push(v);}}
deep=[...reg.values()];counts.push([r,list.length,deep.length]);}
let gap=[];for(let a=1;a<=N;a++)if(!nums[a])gap.push(a);return {gap,counts};};
module.exports=classify;
