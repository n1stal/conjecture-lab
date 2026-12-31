// Independent hosted JavaScript replay; finite diagnostics only, no proof by testing.
console.log((()=>{
let seed=202612311;function rnd(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n}
function bits(x){let a=[];while(x){let b=x&-x;a.push(b);x^=b}return a}
function pop(x){let k=0;while(x){x&=x-1;k++}return k}
function subs(x,k){let a=[];for(let y=x;;y=(y-1)&x){if(pop(y)===k)a.push(y);if(!y)break}return a}
let stats={families:0,members:0,missingTraceChecks:0,unlabeledWitnesses:0,unlabeledPairCovers:0,privateFaceChecks:0,mixedPairs:0,mixedForbiddenChecks:0,centers:0,defects:0,cat1:0,cat2:0,cat3:0,cat1Charges:0,cat23Holes:0,cat3Occupied:0,cat3Charges:0};
for(let s of [2,3])for(let n of [4*s,4*s+2,4*s+4])for(let t=0;t<45;t++){
 let U=(1<<n)-1,es=subs(U,2*s),F=[],Ws=[],has=new Set();let mode=t%3;
 // Literal direct chosen-trace admission invariant, not author algorithm.
 for(let p=0;p<Math.min(es.length*2,1200);p++){
 let f=es[rnd(es.length)];if(has.has(f))continue;if(mode===0&&!(f&1)&&rnd(5)!==0)continue;
 let can=true;for(let i=0;i<F.length;i++){stats.missingTraceChecks++;if((F[i]&f)===Ws[i]){can=false;break}}if(!can)continue;
 let tr=new Set(F.map(g=>f&g)),cw=subs(f,s).filter(b=>!tr.has(b));if(!cw.length)continue;
 let b=cw[rnd(cw.length)];if(mode===0&&(f&1)&&cw.some(b=>!(b&1)))b=cw.find(b=>!(b&1));
 F.push(f);Ws.push(b);has.add(f)
 }
 stats.families++;stats.members+=F.length;
 let groups=new Map();for(let i=0;i<F.length;i++){let b=Ws[i];if(!groups.has(b))groups.set(b,[]);groups.get(b).push(F[i])}
 let L=new Map(),un=new Map();for(let [b,grp] of groups){let link=F.filter(f=>(f&b)===b).map(f=>f^b);let inter=link.reduce((x,y)=>x&y,U);if(inter){L.set(b,inter&-inter)}else {un.set(b,grp);stats.unlabeledWitnesses++;let ref=grp[0]^b;let cover=[];for(let v of bits(ref)){let g=link.find(g=>!(g&v));if(g===undefined)throw Error('empty link');for(let w of bits(g))cover.push(v|w)}for(let f of grp){stats.unlabeledPairCovers++;if(!cover.some(q=>(q&f)===q))throw Error('pair cover')}}}
 let images=new Map();for(let i=0;i<F.length;i++)if(L.has(Ws[i])){let e=F[i]^L.get(Ws[i]);stats.privateFaceChecks++;if(images.has(e)||F.filter(f=>(f&e)===e).length!==1)throw Error('private');images.set(e,i)}
 let d=2*s-1;
 for(let [b,x] of L)for(let [c,z] of L)if(x!==z&&(b&c)&&!(b&z)&&!(c&x)){stats.mixedPairs++;let bc=b|c,free=U&~(bc|x|z);for(let y of subs(free,d-pop(bc))){let e=bc|y;stats.mixedForbiddenChecks++;if(F.some(f=>(f&e)===e))throw Error('mixed')}}
 for(let x of new Set(L.values())){
 stats.centers++;let Lx=[...L].filter(([b,y])=>y===x).map(([b])=>b);
 let deg=bits(U^x).map(v=>[v,Lx.filter(b=>b&v).length]);let mx=Math.max(...deg.map(a=>a[1]));let R=deg.filter(a=>a[1]>=Math.max(1,Math.floor(mx/2))).reduce((m,a)=>m|a[0],0);
 let T=(U^x)&~R,J=new Map([...images].filter(([e,i])=>!(F[i]&x)));let isK=e=>!has.has(e|x)&&!J.has(e);
 for(let [b,grp] of un){let f=grp.find(f=>!(f&x));if(f===undefined)continue;stats.defects++;
 if(b&R){stats.cat1++;let v=(b&R)&-(b&R);for(let c of Lx)if((c&v)&&!(c&(f^v))){stats.cat1Charges++;if(!isK(b|c)||pop(b|c)!==d)throw Error('cat1')}}
 else {let a=subs(R&~f,s-1).map(y=>b|y),occ=a.filter(e=>J.has(e));for(let e of a){stats.cat23Holes++;if(has.has(e|x)||((f&e)!==b)||(e&T)!==b)throw Error('cat23')}
 if(occ.length<=a.length/2){stats.cat2++}
 else {stats.cat3++;for(let e of occ){stats.cat3Occupied++;let i=J.get(e),bp=Ws[i],z=L.get(bp);if(bp===b||!(bp&R)||z===x||((bp&e)!==bp)||(e&z))throw Error('cat3 witness');let w=(bp&R)&-(bp&R);for(let c of Lx)if((c&w)&&!(c&((bp^w)|z))){stats.cat3Charges++;if(!isK(bp|c)||F.some(g=>(g&(bp|c))===(bp|c)))throw Error('cat3 charge')}}}
 }
 }
 }
}
return stats
})());
