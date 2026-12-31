// Literal diagnostic; not proof. Exhaustively enumerate small families' chosen witnesses and slots.
let seed=12345678; function rnd(){seed=(Math.imul(seed,1664525)+1013904223)|0;return (seed>>>0)/4294967296}
function pc(x){let z=0;while(x){x&=x-1;z++}return z}
function subs(x,k){let a=[];for(let s=x;;s=(s-1)&x){if(pc(s)===k)a.push(s);if(!s)break}return a}
function assert(x,msg){if(!x)throw Error(msg)}
let count={families:0,defects:0,regular:0,irregular:0,occupied:0,secondary:0},pairs=new Set();
for(let r=3;r<=6;r++)for(let it=0;it<160;it++){
 let n=2*r,U=(1<<n)-1,d=r-1,h=r>>1,all=subs(U,r),p=.03+rnd()*.16;
 let F=all.filter(a=>rnd()<p*(a&1?3:1)),chosen=new Map();
 // Iteratively prune edges without a permitted missing trace. Recompute final assigned witnesses.
 for(;;){let G=[];for(let a of F){let tr=new Set(F.map(b=>a&b)),W=[];for(let b=0;b<=h;b++)W.push(...subs(a,b).filter(c=>!tr.has(c)));if(W.length){G.push(a);chosen.set(a,W[Math.floor(rnd()*W.length)])}}
 if(G.length===F.length)break;F=G}
 let labels=new Map(),J=new Map(),Fs=new Set(F);
 for(let a of F){let b=chosen.get(a);if(!labels.has(b)){let z=U;for(let g of F)if((g&b)===b)z&=g;z&=~b;labels.set(b,z&-z)}
 let z=labels.get(b);if(z){let e=a^z;assert(!J.has(e),'private collision');J.set(e,a);assert(F.filter(g=>(g&e)===e).length===1,'privacy')}}
 count.families++;
 for(let i=0;i<n;i++){let x=1<<i;for(let t=1;t<=h;t++){
 let C=[...labels].filter(([b,z])=>z===x&&pc(b)===t).map(([b])=>b);if(!C.length)continue;
 let R=C.reduce((p,b)=>p|b,0),D=[...new Set(F.filter(a=>!(a&x)&&!labels.get(chosen.get(a))).map(a=>chosen.get(a)))];
 let checkK=e=>{assert(!Fs.has(e|x),'not hole');assert(!J.has(e),'occupied hole')};
 for(let B of D){count.defects++;pairs.add(r+','+pc(B)+','+t);let a=F.find(g=>!(g&x)&&chosen.get(g)===B);
 if(B&R){let v=(B&R)&-(B&R);for(let c of C)if((c&v)&&!(c&(a^v))){for(let q of subs(U&~(a|c|x),d-pc(B|c))){let e=B|c|q;checkK(e);count.regular++}}}
 else {for(let q of subs(R&~a,d-pc(B))){let e=B|q;assert((e&~R)===B,'irregular identity');assert(!Fs.has(e|x),'not missing');count.irregular++;
 if(J.has(e)){count.occupied++;let f=J.get(e),b=chosen.get(f),z=labels.get(b);assert(z!==x&&z&&!(z&e),'label outside');assert((b&B)!==b,'subset obstruction');let w=(b&R)&-(b&R);assert(w,'regular contact');for(let c of C)if((c&w)&&!(c&((b^w)|z)))for(let q2 of subs(U&~(b|c|x|z),d-pc(b|c))){let e2=b|c|q2;checkK(e2);assert(!F.some(g=>(g&e2)===e2),'mixed labels not forbidden');count.secondary++}}}}
 }
 }}
}
console.log(JSON.stringify({count,pairs:[...pairs].sort()}));