function nsieve(T=4200){
 const a=314160,b=400000,M=T*T,c=new Uint16Array(M+1);for(let i=0;i*i<=M;i++)for(let j=0,t=i*i;j*j+t<=M;j++)c[t+j*j]++;
 let count=0,y=-1,cy=0,env=-Infinity,nbad=0,largest=0,tests=0,minMargin=Infinity,at=-1,bad=[];
 for(let n=0;n<=M;n++){if((c[n]||n===M)&&n>0){
 while(9*(y+1)<4*n){y++;cy+=c[y];env=Math.max(env,b*cy-a*y);}
 let margin=b*count-a*n-env;
 if(n>=900){if(margin<=0){nbad++;largest=n; if(bad.length<40)bad.push(n);}if(margin<minMargin){minMargin=margin;at=n;}tests++;}}
 count+=c[n];}
return{tests,nbad,largest,bad,minMargin,at};}

function fem(N,H,L=44){let nn=0,grid=Array.from({length:N+1},()=>Array(N+1));
for(let i=0;i<=N;i++)for(let j=0;j<=N;j++)if(i>=H||j>=H)grid[i][j]=nn++;
let B=Array.from({length:nn},()=>Array(nn).fill(0n));
for(let i=0;i<N;i++)for(let j=0;j<N;j++)if(i>=H||j>=H)
for(let x=0;x<=1;x++)for(let y=0;y<=1;y++)for(let z=0;z<=1;z++)for(let w=0;w<=1;w++){let tx=x===z?2:1,ty=y===w?2:1,kx=x===z?1:-1,ky=y===w?1:-1;
 B[grid[i+x][j+y]][grid[i+z][j+w]]+=BigInt(L*tx*ty-6*N*N*(kx*ty+tx*ky));}
let prev=1n,pos=0,neg=0;
for(let i=0;i<nn;i++){let p=B[i][i];if(p===0n)throw 'zero principal pivot';if((p>0n)===(prev>0n))pos++;else neg++;
for(let j=i+1;j<nn;j++)for(let k=j;k<nn;k++){let v=B[j][k]*p-B[i][j]*B[i][k];if(v%prev)throw 'nonintegral Bareiss step';B[j][k]=v/prev;}prev=p;}
return {N,H,L,nn,pos,neg};}

function npanel(useFem=true,D=131072){
 const D2=BigInt(D*D),memo=new Map;let seen=0,passed=0,depth=0,negative=0,fail=[];
 function rect(A,B,p,q){if(A<=0||B<=0)return 0;let key=A+','+B+','+p+','+q;if(memo.has(key))return memo.get(key);
   let aa=BigInt(A)**2n,bb=BigInt(B)**2n,ab=aa*bb,n=0;
   for(let i=p;i*D<A;i+=2)for(let j=q;j*D<B;j+=2){
    if(D2*(BigInt(i*i)*bb+BigInt(j*j)*aa)<ab)n++;else break;}memo.set(key,n);return n;}
 function lower(s,S,u,U){let t=Math.max(0,s-U),sm=0;
   for(let i=0;i<2;i++)for(let j=0;j<2;j++){let v=Math.max(
    rect(s,s,i,j)-rect(U,U,i,j),
    rect(s,t,i,1)+rect(u,t,1+j,0),
    rect(s,t,j,1)+rect(u,t,1+i,0),
    rect(u,t,1+i,0)+rect(u,t,1+j,0)+rect(t,t,1,1));
    if(useFem&&!i&&!j&&50*u>=19*S&&((100*U<=43*s&&s*s>=23*D*D)||(25*U<=11*s&&2*s*s>=49*D*D)))v=Math.max(v,6);sm+=v;}
    let m=0;while((m+1)*(m+1)*D*D<2*s*u)m++;return Math.max(sm,1+2*m);}
 function rec(s,S,u,U,h){if(3*u>2*S)return;seen++;depth=Math.max(h,depth);
 let n=lower(s,S,u,U);if(400000n*D2*BigInt(n)>314160n*BigInt(S*S-u*u)){passed++;return;}
 if(h>=17){negative++;if(fail.length<8)fail.push([s/D,S/D,u/D,U/D,n]);return;}
 let x=(s+S)/2,y=(u+U)/2;rec(s,x,u,y,h+1);rec(s,x,y,U,h+1);rec(x,S,u,y,h+1);rec(x,S,y,U,h+1);}
 rec(0,30*D,0,20*D,0);return {seen,passed,depth,negative,fail};}

function thinNpanel(D=65536){
 const D2=BigInt(D*D),memo=new Map;let seen=0,passed=0,depth=0,negative=0,fail=[];
 function rect(A,B,p,q){if(A<=0||B<=0)return 0;let key=A+','+B+','+p+','+q;if(memo.has(key))return memo.get(key);
   let aa=BigInt(A)**2n,bb=BigInt(B)**2n,ab=aa*bb,n=0;
   for(let i=p;i*D<A;i+=2)for(let j=q;j*D<B;j+=2){
    if(D2*(BigInt(i*i)*bb+BigInt(j*j)*aa)<ab)n++;else break;}memo.set(key,n);return n;}
 function lower(R,RR,u,U){let s=u+2*R,S=U+2*RR,t=2*R,sm=0;
   for(let i=0;i<2;i++)for(let j=0;j<2;j++){let v=Math.max(
    rect(s,s,i,j)-rect(U,U,i,j),
    rect(s,t,i,1)+rect(u,t,1+j,0),
    rect(s,t,j,1)+rect(u,t,1+i,0),
    rect(u,t,1+i,0)+rect(u,t,1+j,0)+rect(t,t,1,1));
    sm+=v;}
    let m=0;while((m+1)*(m+1)*D*D<2*s*u)m++;return Math.max(sm,1+2*m);}
 function rec(R,RR,u,U,h){if(3*RR<=D||U<4*R||u>20*RR)return;seen++;depth=Math.max(h,depth);
 let n=lower(R,RR,u,U);if(100000n*D2*BigInt(n)>314160n*BigInt(RR*RR+U*RR)){passed++;return;}
 if(h>=14){negative++;if(fail.length<8)fail.push([R/D,RR/D,u/D,U/D,n]);return;}
 let x=(R+RR)/2,y=(u+U)/2;rec(R,x,u,y,h+1);rec(R,x,y,U,h+1);rec(x,RR,u,y,h+1);rec(x,RR,y,U,h+1);}
 rec(D/4,3*D,0,60*D,0);return {seen,passed,depth,negative,fail};}

function isqrt(z){if(!Number.isSafeInteger(z)||z<0)throw 'noninteger radicand';let x=Math.floor(Math.sqrt(z));while((x+1)*(x+1)<=z)x++;while(x*x>z)x--;return x;}
function nthin(){
 const D=4096,a=314160;let seen=0,passed=0,depth=0,fail=[];
 function rec(L,U,h,e){
 seen++;depth=Math.max(h,depth);
 let m=isqrt(Math.floor(U/D)),m0=isqrt(Math.floor(L/D)),S=isqrt(L*D),C=0,v=Math.ceil(4*L/D)-1;
 for(let i=1;i<=m0;i++)S+=isqrt((L-D*i*i)*D);
 for(let i=1;i*i+1<=v;i+=2){let g=isqrt(v-i*i);C+=Math.floor((g+1)/2);}
 let lower=400000*e*S-(e+1)*a*U-400000*D*(m+1-C);
 if(lower>0){passed++;return;}
 if(U-L<=1){fail.push([L/D,U/D,lower,e]);return;}
 let mid=Math.floor((U+L)/2);rec(L,mid,h+1,e);rec(mid,U,h+1,e);}
 rec(Math.floor(D/9),9*D,0,20);rec(9*D,65536*D,0,4);return {seen,passed,depth,negative:fail.length,fail:fail.slice(0,5)};}
