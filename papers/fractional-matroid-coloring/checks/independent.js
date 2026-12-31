const ed=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]],pa=[[0,5],[1,4],[2,3]],pop=x=>x.toString(2).replace(/0/g,'').length;
function ranks(x){let p=[0,1,2,3],f=i=>p[i]==i?i:f(p[i]),g=0;ed.forEach(([i,j],k)=>{if(x>>k&1){i=f(i);j=f(j);if(i!=j){p[i]=j;g++}}});return [g,pa.filter(([i,j])=>((x>>i|x>>j)&1)).length]}
let hist={},patterns=new Set;
for(let x=0;x<64;x++){let [g,p]=ranks(x),[gg,pp]=ranks(63-x),dG=6-g-gg,dP=6-p-pp;if(2*g<pop(x)||2*p<pop(x)||2*dG+dP<2)throw Error('inequality');hist[dG+','+dP]=(hist[dG+','+dP]||0)+1;patterns.add([pop(x)-g,6-pop(x)-gg,pop(x)-p,6-pop(x)-pp].join(','))}
for(let e=1;e<=10;e++){let h=3*e+1,A=new Set(['0,0,0,0']);for(let j=0;j<h;j++){let B=new Set;for(let a of A)for(let b of patterns){let c=a.split(',').map((v,i)=>+v+ +b.split(',')[i]);if(c.every(v=>v<=e)) B.add(c.join(','))}A=B}if(A.size)throw Error('coloring '+e)}
console.log({hist,patterns:patterns.size,cases:64,elongations:10,result:'PASS'});