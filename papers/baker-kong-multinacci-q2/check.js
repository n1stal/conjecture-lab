function test(m,r,n) {
 const byval=new Map(), labels=[];
 function visit(x,v){if(x.length===n){let s=v.join(',');if(!byval.has(s))byval.set(s,[]);byval.get(s).push(x);labels.push([x,s]);return;}
  for(let a=0;a<=m;a++){let w=Array(r);for(let j=0;j<r;j++)w[j]=(j>0?v[j-1]:a)+m*v[r-1]; visit(x+a,w);}
 }
 visit('',Array(r).fill(0));
 let legal=0,amb=0,checks=0,other=0,locks=0,fail=0,neg=0,negPair=null;
 for(const [x,s] of labels){if(x.includes(String(m).repeat(r)))continue;legal++;let alts=byval.get(s);if(alts.length>1)amb++;
  for(let i=0;i<n-3;i++)if(x.slice(i,i+2)==='11'){
   for(let j=i+2;j<=n-2;j++)if(x.slice(j,j+2)==='11'){let w=x.slice(i,j),safe=!w.includes('0'.repeat(r));if(safe)locks++;
    for(let y of alts){if(safe){checks++; if(x!==y) other++;if(w!==y.slice(i,j))fail++;}else if(w!==y.slice(i,j)){neg++;negPair||=[x,y,i,j];}}
   }
  }
 }
 return{m,r,n,total:labels.length,legal,amb,locks,checks,other,fail,neg,negPair};
}
console.log([[1,3,14],[1,4,14],[2,2,10],[2,3,10],[3,2,8]].map(args=>test(...args)));
