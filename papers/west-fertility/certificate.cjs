'use strict';
// Each vertex is [positive a as decimal string, array of children]. Top envelope: array of roots.
const assert=require('node:assert/strict');
function verify(F,forest){try{F=BigInt(F);if(F<2n||!Array.isArray(forest)||!forest.length)return false;const L=F.toString(2).length,B=F+1n;let nodes=0,A=1n;
function check(v){if(!Array.isArray(v)||v.length!==2||typeof v[0]!=='string'||!/[1-9]/.test(v[0])||!/^([1-9][0-9]*)$/.test(v[0])||v[0].length>L||!Array.isArray(v[1])||++nodes>L)throw Error(); A*=BigInt(v[0]);if(A>F)throw Error();v[1].forEach(check);}
forest.forEach(check);if((1n<<BigInt(nodes))*A>F)return false;
function conv(a,b){return a.map((_,i)=>{let x=0n;for(let k=0;k<=i;k++){x+=a[k]*b[i-k];if(x>=B)return B;}return x;});}
function pad(t,d){let z=[1n],x=1n,p=2n*t;if(t===0n)return [1n,...Array(d).fill(0n)];for(let j=0;j<d;j++){let i=BigInt(j);x=x*(p+2n*i)*(p+2n*i+1n)/((i+1n)*(p+i+1n));z.push(x>B?B:x);}return z;}
function node(v,d){let t=BigInt(v[0])-(v[1].length?1n:0n),p=pad(t,d+1);for(const c of v[1])p=conv(p,node(c,d+1));return p.slice(1);}
let p=[1n];for(const c of forest)p=conv(p,node(c,0));return p[0]===F;}catch{return false;}}
module.exports=verify;
if(require.main===module){let x=[['3',[['2',[]]]]];assert(verify(30,x));assert(!verify(29,x));assert(!verify(30,[['2',[['2',[]]]]]));assert(verify(4,[['1',[]],['1',[]]]));assert(!verify(8,[['0',[]]]));console.log('certificate equality, wrong target, changed pad, forest product, malformed leaf: PASS');}
