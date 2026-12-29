'use strict';
const assert=require('node:assert/strict'), k=Number(process.argv[2]??9); assert(k===9||k===10);
const witness=new Map(),expected=[2,4,6,8,10,12,16], lengths=[2,4,6,7,6,9,9];let total=0;
for(let n=1;n<=k;n++){let a=Array.from({length:n},(_,i)=>i+1),freq=new Map();
function yieldOne(){let st=[],v=0;for(const x of a){while(st.length&&st[st.length-1]<x)v=v*11+st.pop();st.push(x);}while(st.length)v=v*11+st.pop();freq.set(v,1+(freq.get(v)??0));total++;}
function rec(m){if(m===1){yieldOne();return;}for(let i=0;i<m;i++){rec(m-1);let j=m%2?0:i;[a[j],a[m-1]]=[a[m-1],a[j]];}}
rec(n); for(const x of freq.values())if(!witness.has(x))witness.set(x,n);}
assert.deepEqual(expected.map(x=>witness.get(x)),lengths);assert.equal(total,k===10?4037913:409113);console.log(JSON.stringify({maxOrder:k,directPermutations:total,exceptions:expected,minima:lengths,result:'PASS'}));
