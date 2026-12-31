
function assert(b,m){if(!b)throw Error(m)}
function maj(k,u){let a=[1],v=(1+u)/2;for(let i=0;i<k;i++){let b=Array(i+2).fill(0);for(let j=0;j<a.length;j++){b[j]+=a[j]*(1-v);b[j+1]+=a[j]*v}a=b}return u*a.reduce((z,x,j)=>z+x*Math.sign(2*j-k),0)}
function literal(n,u){let k=n%2?n:n-1,F=maj(k,u),S=0;for(let r=1;r<=n;r+=2)S+=maj(r,u)*(Math.sqrt(Math.min(n,r+2)/n)-Math.sqrt(r/n));let a=1,w=0,q=(1-u*u)/2;for(let t=1;t<=n;t++){let b=a*(2*t-1)/(2*t);w+=(a-b)*(1-(1-q)**t);a=b}w+=a;return {F,S,w,B:(1-w)*F+w*S}}
function formula(n,u){let a=1,F=0,S=0,w=1,q=(1-u*u)/2;for(let t=1;t<=n;t++){let b=a*(2*t-1)/(2*t);w-=(a-b)*(1-q)**t;a=b}a=1;for(let j=0;2*j+1<=n;j++){let v=u*u*a*(1-u*u)**j;F+=v;S+=v*(1-Math.sqrt((2*j+1)/n));a*= (2*j+1)/(2*j+2)}return {F,S,w,B:(1-w)*F+w*S}}
let cnt=0,ratios=[Infinity,0,0],eps=2e-12;for(let n=4;n<=48;n++){let prev=-1;for(let i=0;i<=100;i++){let u=i/100,p=(1-u)/2,A=literal(n,u),B=formula(n,u),C=formula(4*n,u);for(let k of ['F','S','w','B'])assert(Math.abs(A[k]-B[k])<eps,'literal '+k);assert(B.B>=prev-eps&&C.B>=B.B-eps,'monotonicity');prev=B.B;if(u>0)ratios[0]=Math.min(ratios[0],(C.B-B.B)/((Math.sqrt(p)+1/Math.sqrt(n))*Math.min(Math.sqrt(n)*u*u,1/Math.sqrt(n))));ratios[1]=Math.max(ratios[1],(u-B.B)/(Math.sqrt(p/n)+1/n));cnt++}}
console.log({cnt,minGapRatio:ratios[0],maxDeficitRatio:ratios[1]});
