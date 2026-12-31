// Standalone Node JS: exact finite controls for K4 block/elongation disproof.
const assert=require("node:assert/strict");
const E=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]], P=[[0,5],[1,4],[2,3]];
function pc(x){let a=0;for(;x;x&=x-1)a++;return a}
function rg(x){let par=[0,1,2,3], r=0;function root(a){while(par[a]!=a)a=par[a];return a}for(let i=0;i<6;i++)if(x>>i&1){let [a,b]=E[i];a=root(a);b=root(b);if(a!==b){par[a]=b;r++}}return r}
function rp(x){return P.filter(([a,b])=>(x>>a&1)||(x>>b&1)).length}
const pat=[], ranks=[new Set(),new Set()];let local=0;
for(let x=0;x<64;x++){let y=63^x,s=pc(x),t=pc(y),d=[s-rg(x),t-rg(y),s-rp(x),t-rp(y)];pat.push(d);assert(d.some(v=>v>0));assert(2*(d[0]+d[1])+d[2]+d[3]>=2);assert(s<=2*rg(x)&&s<=2*rp(x));ranks[0].add(s+","+rg(x));ranks[1].add(s+","+rp(x)); local++}
function possible(h,e){let states=new Set(["0,0,0,0"]);for(let i=0;i<h;i++){let ns=new Set();for(let key of states){let a=key.split(",").map(Number);for(let d of pat){let b=d.map((v,j)=>v+a[j]);if(b.every(v=>v<=e))ns.add(b.join(","))}}states=ns}return states.size>0}
function density(h,e,rk){let states=new Set(["0,0"]);for(let i=0;i<h;i++){let ns=new Set();for(let a of states){let [s,r]=a.split(",").map(Number);for(let b of rk){let [t,u]=b.split(",").map(Number);ns.add([s+t,r+u].join(","))}}states=ns}let a=0,b=1;for(let key of states){let [s,r]=key.split(",").map(Number);if(s){r=Math.min(s,r+e);if(s*b>a*r){a=s;b=r}}}assert(a*(3*h+e)===b*6*h);return [a,b,states.size]}
let cases=0,rankcases=0;
for(let e=1;e<=4;e++)for(let h=2*e;h<=4*e+3;h++){assert.equal(possible(h,e),h<=3*e);for(let rk of ranks){density(h,e,rk);rankcases++;}cases++}
console.log({localBlockSplits:local,exactMultiBlockColorCases:cases,exactRankDensityCases:rankcases,firstWitness:{h:4,e:1,possible:possible(4,1),densityG:density(4,1,ranks[0]),densityP:density(4,1,ranks[1])}});
