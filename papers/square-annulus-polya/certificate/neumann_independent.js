function sieve(T=4200){
 const M=T*T,B=400000,A=314160,h=new Uint16Array(M+1);
 for(let i=0;i*i<=M;i++)for(let j=i;i*i+j*j<=M;++j)h[i*i+j*j]+=i===j?1:2;
 let q=0,u=0,k=0,p=-Infinity,best=Infinity,worst=[],checks=0,minX=-1,minU=-1,bad=0;
 for(let x=0;x<=M;x++){
 if(x>=900&&(h[x]||x===M)){let maxY=Math.floor((4*x-1)/9);for(;u<=maxY;u++){k+=h[u];if(B*k-A*u>p){p=B*k-A*u;worst[0]=u;}}
 let g=B*q-A*x-p;if(g<best){best=g;minX=x;minU=worst[0]}if(g<=0)bad++;checks++;}
 q+=h[x];
 }return {checks,best,minX,minU,bad,outerTotal:q}
}
function panels(thin){
 const D=thin?65536:131072, DD=BigInt(D)**2n,cache=new Map();
 function count(a,b,p,q){
   if(a<=0||b<=0)return 0;
   let key=[a,b,p,q].join('/');if(cache.has(key))return cache.get(key);
   const A=BigInt(a)**2n,B=BigInt(b)**2n;let total=0;
   for(let i=p;i*D<a;i+=2){let lo=0,hi=Math.ceil(b/(2*D))+1;
     const lim=(A-DD*BigInt(i)**2n)*B;
     while(lo<hi){const m=(lo+hi)>>1;if(DD*A*BigInt(q+2*m)**2n<lim)lo=m+1;else hi=m;}total+=lo;}
   cache.set(key,total);return total;
 }
 let todo=[thin?[D/4,3*D,0,60*D,0]:[0,30*D,0,20*D,0]],seen=0,pass=0,fail=0,depth=0,smallest=null;
 while(todo.length){let [a,b,c,d,h]=todo.pop();if(thin?(3*b<=D||d<4*a||c>20*b):(3*c>2*b))continue;
 seen++;depth=Math.max(depth,h);let s=thin?c+2*a:a,S=thin?d+2*b:b,dt=thin?2*a:Math.max(0,a-d),v=0; 
 for(let p of [0,1])for(let q of [0,1]){let right=count(c,dt,q+1,0),left=count(c,dt,p+1,0);
 let vals=[count(s,s,p,q)-count(d,d,p,q),right+count(s,dt,p,1),left+count(s,dt,q,1),right+left+count(dt,dt,1,1)];
 if(!thin&&p+q===0&&50*c>=19*S&&((100*d<=43*s&&s*s>=23*D*D)||(25*d<=11*s&&2*s*s>=49*D*D)))vals.push(6);
 v+=Math.max(...vals);}
 let z=0;while(BigInt(z+1)**2n*DD<2n*BigInt(c)*BigInt(s))z++;
 v=Math.max(v,2*z+1);
 let w=thin?4n*BigInt(b)*BigInt(b+d):BigInt(b)**2n-BigInt(c)**2n;
 let g=400000n*DD*BigInt(v)-314160n*w;
 if(g>0n){pass++;if(smallest===null||g<smallest)smallest=g;continue}
 if(h>= (thin?14:17)){fail++;continue}
 let x=(a+b)/2,y=(c+d)/2;for(let [aa,bb] of [[a,x],[x,b]])for(let [cc,dd] of [[c,y],[y,d]])todo.push([aa,bb,cc,dd,h+1]);
 }
 return {seen,pass,fail,depth,lower:Number(smallest)/(400000*D**2)};
}
function fem(L){let nodes=[],idx=new Map();for(let i=10;i>=0;i--)for(let j=10;j>=0;j--)if(i>=4||j>=4){idx.set(i*11+j,nodes.length);nodes.push([i,j]);}
 let n=nodes.length,P=Array.from({length:n},()=>Array(n).fill(0n));for(let i=0;i<10;i++)for(let j=0;j<10;j++)if(i>=4||j>=4){
 let ids=[0,1,2,3].map(d=>idx.get(11*(i+(d>>1))+j+(d&1)));for(let a=0;a<4;a++)for(let b=0;b<4;b++){
 let sx=(a>>1)===(b>>1)?1:-1,sy=(a&1)===(b&1)?1:-1,mx=sx>0?2:1,my=sy>0?2:1;
 P[ids[a]][ids[b]]+=BigInt(L*mx*my-600*(sx*my+sy*mx));}}
 let prev=1n,pos=0,neg=0;for(let k=0;k<n;k++){let v=P[k][k];if(!v)throw Error('singular');if((v>0n)===(prev>0n))pos++;else neg++;
 for(let i=k+1;i<n;i++)for(let j=i;j<n;j++){let g=v*P[i][j]-P[k][i]*P[k][j];if(g%prev)throw Error('nonexact');P[i][j]=g/prev;}prev=v;}return {L,n,pos,neg};}
function strips(){let U=4096,seen=0,ok=0,bad=0,depth=0,min=Infinity;
 function sr(n){let low=0,high=1;while(high*high<=n)high*=2;while(low+1<high){let c=Math.floor((low+high)/2);if(c*c<=n)low=c;else high=c;}return low;}
 let work=[[Math.floor(U/9),9*U,20,0],[9*U,65536*U,4,0]];while(work.length){let [a,b,e,h]=work.pop();seen++;depth=Math.max(depth,h);
 let m=sr(Math.floor(b/U)),sums=0,nn=0;
 for(let z=0;U*z*z<=a;z++)sums+=sr(U*(a-U*z*z));
 let x4=Math.floor((4*a-1)/U);
 for(let i=1;i*i+1<=x4;i+=2)nn+=Math.floor((sr(x4-i*i)+1)/2);
 let net=400000*e*sums-314160*(e+1)*b-400000*U*(m+1-nn);
 if(!Number.isSafeInteger(net))throw Error('large');
 if(net>0){ok++;min=Math.min(min,net);continue;}if(a+1>=b){bad++;continue;}let k=(a+b)>>1;work.push([a,k,e,h+1],[k,b,e,h+1]);}
 return {seen,ok,bad,depth,minG:min/(400000*U)};}

console.log(JSON.stringify([sieve(),panels(false),panels(true),fem(44),fem(43),strips()],null,2));
