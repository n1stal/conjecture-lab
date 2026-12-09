const m={"XX":[0,"I"],"YY":[0,"I"],"ZZ":[0,"I"],"XY":[1,"Z"],"YZ":[1,"X"],"ZX":[1,"Y"],"YX":[3,"Z"],"ZY":[3,"X"],"XZ":[3,"Y"]};
function mul(a,b){let n=(a[0]+b[0])%4,s="";for(let k=0;k<3;k++){let x=a[1][k],y=b[1][k];if(x==="I")s+=y;else if(y==="I")s+=x;else{let [c,z]=m[x+y];n=(n+c)%4;s+=z}}return[n,s]}
const eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
const C=[0,"YZY"], I=[0,"III"], L=[[0,"IZY"],[0,"XXY"],[2,"ZXY"]],R=[[0,"YXX"],[0,"IIY"],[0,"IYX"]],Q=[[[0,"IXX"],[0,"IZI"],[2,"IXZ"]],[[0,"ZIZ"],[0,"XXI"],[0,"ZIX"]],[[0,"XIZ"],[2,"ZXI"],[0,"XIX"]]];
const eqC=(a,b)=>eq(a,b)||eq(mul(a,C),b);
const assert=(p,msg)=>{if(!p)throw Error(msg)};
for(let i=0;i<3;i++){
 assert(eq(mul(L[i],L[i]),I),"L²");assert(eq(mul(R[i],R[i]),I),"R²");
 assert(eq(mul(L[i],C),mul(C,L[i])),"L central");assert(eq(mul(R[i],C),mul(C,R[i])),"R central");
 assert(eqC(mul(L[i],L[(i+1)%3]),mul([1,"III"],L[(i+2)%3])),"L chirality");
 assert(eqC(mul(R[i],R[(i+1)%3]),mul([3,"III"],R[(i+2)%3])),"R chirality");
 for(let j=0;j<3;j++){
  assert(eq(mul(L[i],R[j]),mul(R[j],L[i])),"LR commute");
  assert(eqC(mul(L[i],R[j]),Q[i][j]),"Q identity");
  assert(eq(mul(Q[i][j],C),mul(C,Q[i][j])),"Q central");
 }
}
const P=[[[0,"XZX"],[2,"ZIZ"]],[[0,"XZZ"],[0,"ZIX"]],[[0,"ZZX"],[0,"XIZ"]],[[0,"ZZZ"],[2,"XIX"]]];
for(const [a,b] of P)assert(eq(a,mul(b,C)),"reduction pair");
console.log("PASS exact Pauli algebra");
