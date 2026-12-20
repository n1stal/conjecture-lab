'use strict';
// A complete solver-free census under the SHARP proposed extremal bound.
// It establishes minima but cannot by itself rule out unbounded classes.
// Usage: node finite.js minimal.json
const fs=require('node:fs'), W=JSON.parse(fs.readFileSync(process.argv[2],'utf8'));
const B=47,U=2*B;const min={},ways={},ex={},vis=Array(11).fill(0);
const coins=[1],gr=Array.from({length:11},()=>new Uint16Array(U+1)),
 opt=Array.from({length:11},()=>new Uint16Array(U+1));
for(let x=0;x<=U;x++)gr[1][x]=opt[1][x]=x;
function explore(sign,firstBad){
 const n=sign.length; vis[n]++;
 if(n===10){
  const max=coins[9];
  if(min[sign]===undefined || max<min[sign]){
   min[sign]=max;ways[sign]=1;ex[sign]=coins.slice();
  } else if(max===min[sign])ways[sign]++;
  return;
 }
 const hi=Math.min(B-(9-n),firstBad);
 for(let v=coins[n-1]+1;v<=hi;v++){
  const op=opt[n+1],gp=gr[n+1],prevO=opt[n],prevG=gr[n];
  op.set(prevO.subarray(0,v));gp.set(prevG.subarray(0,v));
  let f=Infinity;
  for(let x=v;x<=U;x++){
   const k=1+gp[x-v];gp[x]=k;op[x]=Math.min(prevO[x],1+op[x-v]);
   if(k!==op[x]&&f===Infinity)f=x;
  }
  if(n===9 && f!==Infinity)continue;
  const s=sign+(f===Infinity?'+':'-');
  coins.push(v);explore(s,f);coins.pop();
 }
}
explore('+',Infinity);
const cmp=a=>JSON.stringify(Object.keys(a).sort());
if(cmp(W)!==cmp(min))throw Error('finite classes disagree');
for(const [p,c] of Object.entries(W))if(min[p]!==c[9])throw Error('minimum disagrees '+p);
const totalMin=Object.values(ways).reduce((a,b)=>a+b,0),p='++++--+-++';
if(vis[10]!==15825 || totalMin!==62 || ways[p]!==1 ||
 ex[p].join()!=='1,2,4,6,9,11,18,23,35,47')throw Error('wrong extremal census');
console.log(JSON.stringify({searched:vis,proper:Object.keys(min).length,numberOfMinimizers:
totalMin,extremal:ex[p],minima:min,multiplicities:ways}));
