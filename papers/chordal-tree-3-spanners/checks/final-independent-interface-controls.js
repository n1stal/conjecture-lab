// Independent local-interface audit, not a reconstruction of any historical graph oracle.
let n=6,full=(1<<n)-1,V=m=>Array.from({length:n},(_,i)=>i).filter(i=>m>>i&1),edge=(i,j)=>1<<(Math.min(i,j)*n-Math.min(i,j)*(Math.min(i,j)+1)/2+Math.max(i,j)-Math.min(i,j)-1);
let E=(m)=>{let v=V(m),r=0;for(let i=0;i<v.length;i++)for(let j=i+1;j<v.length;j++)r|=edge(v[i],v[j]);return r},Em=Array.from({length:full+1},(_,i)=>E(i));
let pop=m=>{let c=0;for(;m;m&=m-1)c++;return c},checks=0,labelsChecked=0,corner=0,same=0,closed=0,zero=0;
function states(K){let ls=[];for(let c of V(K)){let f=0;for(let w of V(K&~(1<<c)))f|=edge(c,w);ls.push({P:1<<c,B:K,leaf:[],f,cands:[],trees:[f]})}
for(let c=0;c<n;c++)for(let d=c+1;d<n;d++){let P=(1<<c)|(1<<d);if(!(K&P))continue;let B=K|P,leaf=V(K&~P),f=edge(c,d),cands=leaf.map(w=>[edge(c,w),edge(d,w)]),trees=[];for(let x=0;x<1<<leaf.length;x++){let t=f;cands.forEach((v,i)=>t|=v[x>>i&1]);trees.push(t)}ls.push({P,B,leaf,f,cands,trees})}return ls}
let Ls=Array.from({length:full+1},(_,K)=>states(K));
function project(x,leaf,U){let y=0,b=0;for(let j=0;j<leaf.length;j++)if(U>>leaf[j]&1)y|=(x>>j&1)<<b++;return y}
let assert=(b,m)=>{if(!b)throw Error(m)};
for(let K=1;K<=full;K++)for(let L=1;L<=full;L++)if((K&L)&&(K&~L)&&(L&~K)){
for(let a of Ls[K])for(let b of Ls[L]){
if(((a.B&~K)&b.B&~b.P)||((b.B&~L)&a.B&~a.P))continue;
if(((a.B&~K)&L&~b.B)||((b.B&~L)&K&~a.B))continue;
labelsChecked++;let I=a.B&b.B, U=a.leaf.reduce((r,x)=>r|(1<<x),0)&L;assert(a.leaf.reduce((r,x)=>r|(1<<x),0)&I? (a.leaf.reduce((r,x)=>r|(1<<x),0)&I)==U:U==0,"domain");let M=Em[I],isSame=a.P===b.P,restrict=new Map();
for(let x=0;x<a.trees.length;x++){let t=a.trees[x]&M,p=project(x,a.leaf,U);if(restrict.has(p))assert(restrict.get(p)==t,"outside domain");else restrict.set(p,t);
let conn=pop(t)==pop(I)-1;let fixedOK=(b.f&M&~t)==0;let possible=b.f;for(let cand of b.cands)possible|=cand[0]|cand[1];fixedOK&&=(t&~possible)==0;
for(let y=0;y<b.trees.length;y++){let truth=conn&&(b.trees[y]&M)==t, pred=conn&&fixedOK;for(let j=0;j<b.cands.length;j++){let cs=b.cands[j];pred&&=(cs[y>>j&1]&M)==(t&(cs[0]|cs[1]))}
assert(truth==pred,"unary test");checks++;
if(truth){if(!isSame){assert(p==0||p==(1<<pop(U))-1,"corner");corner++}else{assert(p==project(y,b.leaf,U),"same bits");same++}}
if(!U)zero++}
}
}
}
text({labelsChecked,checks,corner,same,zero});