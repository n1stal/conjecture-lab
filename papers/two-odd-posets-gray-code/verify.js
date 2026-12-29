
'use strict';
const z={"a":[[0,1,2,3,4],[0,1,3,2,4],[0,1,3,4,2],[1,0,2,3,4],[1,0,3,2,4],[1,0,3,4,2],[1,3,0,2,4],[1,3,0,4,2],[1,3,4,0,2]],"prismPath":[0,6,8,2,3,5,4,10,11,15,17,16,14,12,13,9,7,1],"shuffle":[[0,1],[1,2],[2,3],[3,6],[4,10],[4,5],[5,7],[6,8],[7,13],[8,9],[9,15],[10,20],[11,21],[11,12],[12,22],[13,16],[14,17],[14,15],[16,17],[18,28],[18,19],[19,29],[20,35],[21,36],[22,37],[23,38],[23,26],[24,39],[24,25],[25,40],[26,30],[27,42],[27,31],[28,32],[29,44],[30,45],[31,46],[32,47],[33,48],[33,34],[34,49],[35,36],[37,39],[38,41],[40,43],[41,42],[43,44],[45,50],[46,47],[48,53],[49,54],[50,51],[51,52],[52,53],[54,55]],"shuffleWords":["aaaaabbb","aaaababb","aaaabbab","aaaabbba","aaabaabb","aaababab","aaababba","aaabbaab","aaabbaba","aaabbbaa","aabaaabb","aabaabab","aabaabba","aababaab","aabababa","aababbaa","aabbaaab","aabbaaba","aabbabaa","aabbbaaa","abaaaabb","abaaabab","abaaabba","abaabaab","abaababa","abaabbaa","ababaaab","ababaaba","abababaa","ababbaaa","abbaaaab","abbaaaba","abbaabaa","abbabaaa","abbbaaaa","baaaaabb","baaaabab","baaaabba","baaabaab","baaababa","baaabbaa","baabaaab","baabaaba","baababaa","baabbaaa","babaaaab","babaaaba","babaabaa","bababaaa","babbaaaa","bbaaaaab","bbaaaaba","bbaaabaa","bbaabaaa","bbabaaaa","bbbaaaaa"]};
const assert=(x,m)=>{if(!x)throw Error(m)};
const key=x=>x.join(','), edgekey=(a,b)=>a<b?a+':'+b:b+':'+a;
const edgesAB=[[0,2],[1,2],[1,3],[3,4],[5,6],[6,7]];
const shuffleGraph=Array.from({length:56},()=>[]);
for(const [a,b] of z.shuffle){shuffleGraph[a].push(b);shuffleGraph[b].push(a);}
const path=[];for(let i=0,v=0,prev=-1;i<56;i++){
  path.push(v);const w=shuffleGraph[v].find(w=>w!==prev);prev=v;v=w;
}
assert(path.includes(55)&&new Set(path).size===56,'invalid shuffle path');
for(let i=1;i<path.length;i++){
  const a=z.shuffleWords[path[i-1]],b=z.shuffleWords[path[i]],d=[...a].map((x,i)=>x===b[i]?-1:i).filter(j=>j>=0);
  assert(d.length===2&&d[1]===d[0]+1&&a[d[0]]===b[d[1]]&&a[d[1]]===b[d[0]],'invalid shuffle flip');
}
let E=new Set, spliceCount=0;
function add(a,b){const k=edgekey(a,b);assert(!E.has(k),'duplicate edge');E.add(k);}
function del(a,b){assert(E.delete(edgekey(a,b)),'missing splice edge');}
for(let t=0;t<28;t++){
  const upper=z.prismPath.findIndex((x,i,A)=>(x&1)&&(A[(i+1)%A.length]&1));
  assert(upper>=0,'prism lacks upper edge');
  const a=z.prismPath[upper]>>1,b=z.prismPath[(upper+1)%18]>>1;
  const reflect=t%2;
  for(let i=0;i<18;i++)add(18*t+(z.prismPath[i]^reflect),18*t+(z.prismPath[(i+1)%18]^reflect));
  if(t>0){ 
    const prevReflect=(t-1)%2;
    const sourceBit=1, targetBit=0;
    const i=z.prismPath.findIndex((x,k,A)=>(x&1)===(sourceBit^prevReflect)&&(A[(k+1)%A.length]&1)===(sourceBit^prevReflect));
    const x=z.prismPath[i]>>1, y=z.prismPath[(i+1)%18]>>1;
    const pa=(t-1)*18+2*x+1,pb=(t-1)*18+2*y+1,qa=t*18+2*x,qb=t*18+2*y;
    del(pa,pb);del(qa,qb);add(pa,qa);add(pb,qb);spliceCount++;
  }
}
const G=Array.from({length:504},()=>[]);
for(const k of E){const[a,b]=k.split(':').map(Number);G[a].push(b);G[b].push(a);}
assert(G.every(r=>r.length===2),'not 2 regular');
const cycles=[];for(let i=0,v=0,p=-1;i<504;i++){cycles.push(v);const w=G[v].find(a=>a!==p);p=v;v=w;}
assert(new Set(cycles).size===504,'not one cycle');
function materialize(code){
  const pair=Math.floor(code/18),inside=code%18,S=z.shuffleWords[path[pair*2+(inside&1)]],A=z.a[inside>>1];
  let ia=0,ib=5;return [...S].map(x=>x==='a'?A[ia++]:ib++);
}
const W=cycles.map(materialize),expected=new Set;
function literalPermute(a,i){
  if(i===8){
    const rank=[];a.forEach((v,j)=>rank[v]=j);
    if(edgesAB.every(([u,v])=>rank[u]<rank[v]))expected.add(key(a));
    return;
  }
  for(let j=i;j<8;j++){[a[i],a[j]]=[a[j],a[i]];literalPermute(a,i+1);[a[i],a[j]]=[a[j],a[i]];}
}
literalPermute([0,1,2,3,4,5,6,7],0);
function validate(words){
 const found=new Set;let nonAdjacent=0;
 for(let i=0;i<words.length;i++){
  const a=words[i],b=words[(i+1)%words.length], k=key(a);
  assert(expected.has(k)&&!found.has(k),'invalid or duplicated extension');found.add(k);
  const d=a.map((x,j)=>x===b[j]?-1:j).filter(j=>j>=0);
  assert(d.length===2&&a[d[0]]===b[d[1]]&&a[d[1]]===b[d[0]],'not a transposition');
  if(d[1]>d[0]+1)nonAdjacent++;
 }
 assert(found.size===expected.size,'missing linear extension');return nonAdjacent;
}
const nonAdjacent=validate(W);
let bad=W.slice();[bad[0],bad[51]]=[bad[51],bad[0]];
let rejected=false;try{validate(bad);}catch{rejected=true;}
assert(rejected,'mutation accepted');
const result={count:expected.size,allSteps:W.length,nonAdjacent,spliceCount,rejected};

console.log(JSON.stringify(result));

