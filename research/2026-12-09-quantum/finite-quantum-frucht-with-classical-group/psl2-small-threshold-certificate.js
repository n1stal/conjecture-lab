function need(ok,msg) {if(!ok)throw Error(msg)}
function mod(a,b){let x=a%b;return x<0?x+b:x}
function ipow(p,e){let q=1;while(e--)q*=p;return q}
function prime(p){if(p<2)return false;for(let x=2;x*x<=p;x++)if(p%x===0)return false;return true}
function field(p,e){
 need(prime(p)&&e>=1,'field parameters');
 const q=ipow(p,e), M=(q-1)/2, E=new Int32Array(q-1), L=new Int32Array(q);
 function sub(a,b){let s=0,place=1;for(let i=0;i<e;i++){s+=mod(a%p-b%p,p)*place;a=Math.floor(a/p);b=Math.floor(b/p);place*=p}return s}
 function add(a,b){let s=0,place=1;for(let i=0;i<e;i++){s+=((a%p+b%p)%p)*place;a=Math.floor(a/p);b=Math.floor(b/p);place*=p}return s}
 let param=0;
 for(let g=1;g<q;g++){
   if(e>1&&g%p===0)continue;
   // e=1: actual primitive g. e>1: monic x^e+g, use x as primitive generator.
   const hi=ipow(p,e-1), gd=[];let tmp=g;
   for(let j=0;j<e;j++){gd.push(tmp%p);tmp=Math.floor(tmp/p)}
   function step(a){if(e===1)return (a*g)%p;
     let top=Math.floor(a/hi); let z=(a%hi)*p;if(!top)return z;
     let result=0,place=1;for(let j=0;j<e;j++){result+=mod(z%p-top*gd[j],p)*place;z=Math.floor(z/p);place*=p}return result}
   L.fill(-1);let a=1,j=0;
   while(j<q-1&&a!==0&&L[a]<0){E[j]=a;L[a]=j++;a=step(a)}
   if(j===q-1&&a===1){param=g;break}
 }
 need(param>0,'no primitive element');
 for(let a=1;a<q;a++)need(L[a]>=0&&E[L[a]]===a,'nonzero powers incomplete');
 function elt(i){return E[mod(i,q-1)]}
 function mul(a,b){return a===0||b===0?0:elt(L[a]+L[b])}
 function square(a){return a!==0&&L[a]%2===0}
 function sqrt(a){need(square(a),'sqrt nonsquare');return elt(L[a]/2)}
 const D=Array.from({length:M},(_,i)=>E[2*i])
 const LA=[]; for(let j=0;j<M;j++){let r=D[j],z=sub(sub(0,1),r);if(square(z))LA.push([j,L[z]/2])}
 need(LA.length===(q%4===1?(q-5)/4:(q+1)/4),'conic count')
 const tz=new Uint8Array(q-1)
 for(let i=0;i<q-1;i++){let t=0,j=i;for(let z=0;z<e;z++){t=add(t,E[j]);j=(j*p)%(q-1)}need(t<p,'trace not prime field');tz[i]=t===0?1:0}
 need(tz.reduce((a,b)=>a+b,0)===q/p-1,'trace nondegenerate')
 return {p,e,q,M,E,L,sub,add,mul,elt,square,sqrt,D,LA,tz,param}
}
function actualSmall(F){
 const {q,M,D,L,sub,add,mul,square,sqrt,elt}=F, eps=q%4===1, n=q*(M+(eps?1:0)), B=Array(n).fill(0n);let count=0,rank=0;
 const inv=a=>elt(-L[a]), neg=a=>sub(0,a), id=(x,t)=>x*q+t;
 function row(i,j,k){count++;need(i!==j&&j!==k&&i!==k,'distinct actual involutions');let b=(1n<<BigInt(i))^(1n<<BigInt(j))^(1n<<BigInt(k));
 for(let h=0;b&&h<n;h++)if((b>>BigInt(h))&1n){if(!B[h]){B[h]=b;rank++;break}b^=B[h]}}
 for(let i=0;i<M;i++)for(let j=0;j<M;j++){
   let z=neg(add(D[i],D[j]));if(!square(z))continue;
   const h=L[z]/2,c=sqrt(D[i]),d=sqrt(D[j]),e=sqrt(z),
     delta=mul(e,inv(mul(c,d))),s3=neg(mul(d,inv(mul(c,e))));
   for(let t=0;t<q;t++){row(id(i,t),id(j,add(t,delta)),id(h,add(t,s3)));row(id(i,t),id(j,sub(t,delta)),id(h,sub(t,s3)))}
 }
 if(eps)for(let i=0;i<M;i++)for(let t=0;t<q;t++)row(id(M,t),id(i,t),id(L[neg(D[i])]/2,t))
 return {q,n,rank,nullity:n-rank,rows:count}
}
function smallMain(){
 const out=[[3,1],[5,1],[7,1],[3,2],[11,1],[13,1],[17,1],[19,1]].map(pe=>actualSmall(field(...pe)));
 need(out.map(x=>x.nullity).join(',')==='2,10,8,16,10,14,16,0','small exact nullities');
 return out;
}

console.log(JSON.stringify(smallMain()));
