// Exact finite support and permutation audit of Banica-McCarthy G0 block matrices.
// Matrix part labels of projection supports; scalar part bit masks f1,...,f4.
const S=(m,b=0)=>[m,b],P=1,Pb=2,Q=3,Qb=4,E=5,F=6,I=7;
const U=[[S(3),S(12),S(0,P),S(0,Pb)],[S(12),S(3),S(0,Pb),S(0,P)],[S(0,Q),S(0,Qb),S(5),S(10)],[S(0,Qb),S(0,Q),S(10),S(5)]];
const W=[[S(9),S(6),S(0,E),S(0,F)],[S(6),S(9),S(0,F),S(0,E)],[S(0,E),S(0,F),S(9),S(6)],[S(0,F),S(0,E),S(6),S(9)]];
const X=[[S(15),S(0,I)],[S(0,I),S(15)]],Y=[[S(9,E),S(6,F)],[S(6,F),S(9,E)]],Z=[[S(9,F),S(6,E)],[S(6,E),S(9,F)]],T=[[S(15,I)]];
const types={U,W,X,Y,Z,T}, names=Object.keys(types);
const prod=(a,b)=>Boolean((a[0]&b[0])||a[1]&&b[1]&&!(a[1]<=6&&b[1]===(a[1]%2===1?a[1]+1:a[1]-1)));
function perm(n,b1,b2,b3){
 if(n==='U')return [0,1,2,3].map(x=>{let z=b1?3-x:x;return z<2?(z^b2):((z-2)^b3)+2});
 if(n==='W')return [0,1,2,3].map(x=>x^(b1?2:0));
 if(n==='X'||n==='Z')return [b1,1^b1];
 if(n==='Y')return [0,1];return [0];
}
let table={},checks=0,prodchecks=0;
for(let x of names) {table[x]={}; for(let y of names){
 let a=types[x],b=types[y],n=a.length,m=b.length,par=Array.from({length:n*m},(_,i)=>i);
 const find=i=>par[i]===i?i:par[i]=find(par[i]);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)for(let k=0;k<m;k++)for(let l=0;l<m;l++) {prodchecks++; if(prod(a[i][j],b[k][l]))par[find(i*m+k)]=find(j*m+l);}
 table[x][y]=new Set(par.map((_,i)=>find(i))).size;
 for(let e=0;e<8;e++){let p=perm(x,e>>2,e>>1&1,e&1),q=perm(y,e>>2,e>>1&1,e&1);
  for(let i=0;i<n;i++)for(let j=0;j<m;j++){checks++;if(find(i*m+j)!==find(p[i]*m+q[j]))throw Error("FAIL "+x+y+" "+e+" "+i+j);}
 }
}}
if(checks!==1800||prodchecks!==2025)throw Error('missing checks');
console.log(JSON.stringify({table,checks,prodchecks}));
