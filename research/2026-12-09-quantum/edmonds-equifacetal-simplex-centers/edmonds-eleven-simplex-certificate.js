// Exact finite graph/resolvent certificate for the Edmonds eleven-simplex.
// Run: node edmonds-eleven-simplex-certificate.js
const N=[
[6,7,8,11],[2,6,9,10],[1,5,8,10],[4,7,9,10],
[3,5,8,9],[2,4,8,11],[0,1,10,11],[0,3,9,11],
[0,2,4,5],[1,3,4,7],[1,2,3,6],[0,5,6,7]];
const n=N.length, vals=Array.from({length:n},(_,i)=>i);
const B=vals.map(i=>vals.map(j=>BigInt(N[i].includes(j))));
const I=vals.map(i=>vals.map(j=>BigInt(i===j)));
function check(p,msg){if(!p)throw Error(msg);}
function mul(A,C){return A.map(row=>vals.map(j=>row.reduce((s,x,k)=>s+x*C[k][j],0n)));}
function eq(A,C){return A.every((row,i)=>row.every((x,j)=>x===C[i][j]));}
for(let i of vals){
 check(B[i][i]===0n && B[i].reduce((s,x)=>s+x,0n)===4n,"simple 4-regular");
 for(let j of vals)check(B[i][j]===B[j][i],"symmetric");
}
const B2=mul(B,B),B3=mul(B2,B),B4=mul(B3,B);
check(eq(B4,vals.map(i=>vals.map(j=>4n*B3[i][j]+4n*B2[i][j]-16n*B[i][j]))),"polynomial identity");
for(let i of vals)check(B2[i][i]===4n&&B3[i][i]===4n,"constant power diagonals");
const Rnum=vals.map(i=>vals.map(j=>240n*I[i][j]+28n*B[i][j]+4n*B2[i][j]+B3[i][j]));
const Rden=240n;
const Rleft=vals.map(i=>vals.map(j=>8n*I[i][j]-B[i][j]));
check(eq(mul(Rleft,Rnum),I.map(row=>row.map(x=>8n*Rden*x))),"rational inverse identity");
for(let i of vals)check(Rnum[i][i]===260n,"inverse diag 13/12");
// H = 2*(R - J/6), use denominator 240.
const Hnum=Rnum.map(row=>row.map(x=>2n*(x-40n)));
for(let i of vals)check(Hnum[i][i]===440n,"H diagonal 11/6");
// G=P(I-B/8)P/2=(I-B/8-J/24)/2, denominator 48.
const Gnum=vals.map(i=>vals.map(j=>24n*I[i][j]-3n*B[i][j]-1n));
check(eq(mul(Gnum,Hnum),vals.map(i=>vals.map(j=>960n*(12n*I[i][j]-1n)))),"GH=P");
for(let i of vals)for(let j of vals)if(i!==j)check(Gnum[i][i]+Gnum[j][j]-2n*Gnum[i][j]===48n+6n*B[i][j],"squared distances");
const sig=i=>N[i].map(j=>N[i].reduce((s,k)=>s+Number(B[j][k]),0)).sort((a,b)=>a-b).join(",");
check(sig(0)==="0,1,1,2"&&sig(2)==="1,1,1,1","nonisomorphic deleted-neighbor graphs");
console.log("PASS: 12-vertex graph, polynomial, exact Gram/resolvent, distances, unequal facet graph types.");
