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
function trivial(F){
 const {q,M,D,L,sub,square}=F, basis=Array(M).fill(0n);let rank=0,rows=0;
 for(let i=0;i<M;i++)for(let j=0;j<M;j++){
   let z=sub(sub(0,D[i]),D[j]);if(!square(z))continue;
   rows++;let b=(1n<<BigInt(i))^(1n<<BigInt(j))^(1n<<BigInt(L[z]/2));
   for(let h=0;h<M&&b;h++)if((b>>BigInt(h))&1n){
     if(!basis[h]){basis[h]=b;rank++;break}
     b^=basis[h]
   }
 }
 need(rank===M,'trivial mode survives q='+q+' rank='+rank+'/'+M);return {q,rank,rows};
}
function traceMode(F){
 const {q,M,LA,tz}=F, parent=Array.from({length:M},(_,i)=>i), size=new Int32Array(M).fill(1), killed=new Uint8Array(M);
 function root(i){while(parent[i]!==i){parent[i]=parent[parent[i]];i=parent[i]}return i}
 function join(i,j){i=root(i);j=root(j);if(i===j)return;if(size[i]<size[j])[i,j]=[j,i];parent[j]=i;size[i]+=size[j];killed[i]|=killed[j]}
 function kill(i){killed[root(i)]=1}
 let lanes=0,last=0;
 for(const [j,b] of LA){
   lanes++;
   for(let i=0;i<M;i++){
     const y=(i+j)%M, u0=tz[mod(-i-j-b,q-1)], v0=tz[mod(j-i-b,q-1)];
     if(u0&&!v0)kill(i);else if(v0&&!u0)kill(y);else if(!u0&&!v0)join(i,y)
   }
   last=0;for(let i=0;i<M;i++)if(!killed[root(i)])last++;
   if(!last)break;
 }
 need(lanes>0&&last===0,'nontrivial mode survives q='+q+' live='+last);return {q,M,lanes,param:F.param};
}
function primeCycle(F){
 const {q,M,LA,elt,mul,add,sub}=F;
 // Independently verify unit multiplier graph connectivity (gcd of exponents).
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 let g=M;for(const [j] of LA)g=gcd(g,j);need(g===1,'disconnected prime graph q='+q)
 function prod(vals){let s=new Set([0]);for(let v of vals){let t=new Set();for(let a of s)for(const h of [add(a,v),sub(a,v)]){if(t.has(h))t.delete(h);else t.add(h)}s=t}return s}
 let tested=0;
 for(const [i,b0] of LA)for(const[j,e0]of LA){
   tested++;
   const a=elt(i),b=elt(b0),d=elt(j),e=elt(e0),a2=mul(a,a),d2=mul(d,d);
   let l=prod([mul(mul(a2,d),e),mul(d2,b),mul(a,b),e]),
       r=prod([mul(mul(a,d2),b),mul(a2,e),mul(d,e),b])
   if(l.size!==r.size||[...l].some(x=>!r.has(x)))return{q,a,b,d,e,tested}
 }
 throw Error('cycle not found q='+q)
}
function main(){
 let trivialQ=[],cycles=[],traceQ=[];
 const ext=[];
 for(let p of [3,5,7,11,13])for(let e=2;e<=({3:7,5:5,7:4,11:4,13:3})[p];e++)if(ipow(p,e)>=19)ext.push([p,e]);
 for(let p=19;p<=253;p++)if(prime(p)){let F=field(p,1);cycles.push(primeCycle(F));if(p<191)trivialQ.push(trivial(F))}
 for(let [p,e] of ext){let F=field(p,e);traceQ.push(traceMode(F));if(F.q<191)trivialQ.push(trivial(F))}
 return {trivialQ,cycles,traceQ}
}

console.log(JSON.stringify(main()));
