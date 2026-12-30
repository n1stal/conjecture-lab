function outerSieve(T=4200){
 const a=314159,b=400000,M=T*T,c=new Uint16Array(M+1);
 for(let i=1;i*i+1<=M;i++)for(let j=1,j2=1;j2+i*i<=M;j++,j2=j*j){let ix=i*i+j2;if(c[ix]===65535)throw 'overflow';c[ix]++;}
 let count=0,y=0,cy=0,env=0,nbad=0,largest=0,tests=0,minMargin=Infinity,at=-1,bad=[];
 for(let n=1;n<=M;n++){count+=c[n];if(c[n]===0&&n!==441)continue;
 while(9*(y+1)<=4*n){y++;env=Math.max(env,a*y-b*cy);cy+=c[y];}
 let outer=9*(a*n-b*count),inner=Math.max(9*env,4*a*n-9*b*cy),margin=outer-inner;
 if(n>=441){if(margin<=0)throw 'outer sieve failure at '+n;if(margin<minMargin){minMargin=margin;at=n;}tests++;}
 else if(margin<=0){nbad++;largest=n;bad.push(n);}}
 return{tests,minMargin,at,nbad,largest,bad};}

function isqrt(z){if(!Number.isSafeInteger(z)||z<0)throw 'noninteger radicand';let x=Math.floor(Math.sqrt(z));while((x+1)*(x+1)<=z)x++;while(x*x>z)x--;return x;}
function thinCert(){
 const D=1024,a=314159;let cells=0,passed=0,depth=0;
 function rec(L,U,h){
 cells++;depth=Math.max(h,depth);
 let q=Math.floor(U/D),m=isqrt(q),S=0,C=0,v=Math.floor(4*U/D);
 for(let i=1;i<=m;i++){let z=(U-D*i*i)*D,g=isqrt(z);S+=g+(g*g<z?1:0);}
 for(let i=1;i*i+1<=v;i+=2){let g=isqrt(v-i*i);C+=Math.floor((g+1)/2);}
 let lower=5*a*L-1600000*S-400000*D*(m+C);
 if(lower>0){passed++;return;}
 if(U-L<=1)throw 'thin enclosure failure '+[L,U,lower];
 let mid=Math.floor((U+L)/2);rec(L,mid,h+1);rec(mid,U,h+1);}
 rec(D/2,65536*D,0);return {cells,passed,depth};}

function panel(useMass=true){
 const D=256,D2=BigInt(D*D),memo=new Map;let seen=0,passed=0,depth=0,negative=0,fail=null;
 function rect(A,B,p,q){
   if(A<=0||B<=0)return 0;let key=A+','+B+','+p+','+q;if(memo.has(key))return memo.get(key);
   let aa=BigInt(A)**2n,bb=BigInt(B)**2n,ab=aa*bb,n=0;
   for(let i=p;i*D<=A;i+=2)for(let j=q;j*D<=B;j+=2){
    if(D2*(BigInt(i*i)*bb+BigInt(j*j)*aa)<=ab)n++;else break;}
   memo.set(key,n);return n;}
 function bound(S,u){let t=S-u,n=0;
   for(let i=0;i<2;i++)for(let j=0;j<2;j++){let v=Math.min(
    rect(S,S,1+i,1+j)-rect(u,u,1+i,1+j),
    rect(S,t,1+i,1)+rect(u,t,j,2),
    rect(S,t,1+j,1)+rect(u,t,i,2),
    rect(u,t,i,2)+rect(u,t,j,2)+rect(t,t,1,1));
    let s2=BigInt(S)*BigInt(S);
    if(useMass&&i&&j&&6*u>S && 6n*s2*(s2-20n*D2)<D2*BigInt(6*u-S)*BigInt(12*u-S))v=Math.min(v,2);
    n+=v;}return n;}
 function rec(s,S,u,U,h){if(3*u>2*S)return;seen++;depth=Math.max(h,depth);
 let n=bound(S,u);if(n===0||400000*D*D*n<314159*(s*s-U*U)){passed++;return;}
 if(h===8){negative++;if(!fail)fail=[s,S,u,U,n];return;}
 let x=(s+S)/2,y=(u+U)/2;rec(s,x,u,y,h+1);rec(s,x,y,U,h+1);rec(x,S,u,y,h+1);rec(x,S,y,U,h+1);}
 rec(D,21*D,0,14*D,0);return {seen,passed,depth,negative,fail};}
