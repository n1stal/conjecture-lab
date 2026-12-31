// Standalone exact BigInt rational controls. No external dependencies.
const abs=x=>x<0n?-x:x;function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d}let g=gcd(n,d);return [n/g,d/g]}const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),div=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),pow=(a,n)=>Q(a[0]**BigInt(n),a[1]**BigInt(n)),sgn=a=>a[0]>0n?1:a[0]<0n?-1:0;const eq=(a,b)=>!sgn(sub(a,b));const zero=Q(0),one=Q(1);
function P(x,r){let S=zero,z=one;for(let i=0;i<r;i++){S=add(S,z);z=mul(z,x)}return S}
function check(a){let r=a.length,A=a.reduce(mul,one),s=a.map(x=>sub(P(x,r),one)),e=Array(r+1).fill(zero);e[0]=one;for(let x of s)for(let k=r;k>=1;k--)e[k]=add(e[k],mul(e[k-1],x));let f=e.map((_,i)=>e.slice(0,i+1).reduce(add,zero)),F=zero;for(let h=0;h<=r-2;h++)F=add(F,mul(pow(A,h),f[r-2-h]));let G=a.map(x=>P(x,r-1)).reduce(mul,one),D=sub(a.map(x=>mul(x,P(x,r))).reduce(mul,one),s.map(x=>add(x,A)).reduce(mul,one));if(!eq(D,mul(mul(A,sub(one,A)),sub(F,G))))throw Error('factor');let constant=a.every(x=>eq(x,a[0]));if(sgn(sub(F,G))!==(constant?0:1))throw Error('sign');if(eq(A,one)){let h=sub(a.map(x=>div(one,P(x,r))).reduce(add,zero),one);if(sgn(h)!==(constant?0:1))throw Error('unit product derivative');}}
function block(r,m,b,x){let L=r-1,lambda=div(one,pow(b,r)),p=sub(P(x,r),one),q=sub(P(mul(pow(b,m+1),x),r),one),theta=div(add(p,lambda),add(p,one)),U=div(q,p),K=y=>div(mul(pow(b,r),P(mul(pow(b,r),y),m)),P(y,m));let x0=div(one,b),sign=sgn(sub(x,x0));if(sgn(sub(U,K(theta)))!==sign)throw Error('block comparison');if(sgn(sub(U,K(x)))!==(m===L?0:sign))throw Error('middle polynomial');if(!eq(sub(theta,x),div(sub(lambda,pow(x,r)),add(one,p))))throw Error('theta identity');}
let seed=79;function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}let tests=0,zeros=0,unit=0,diag=0,blocks=0;for(let r=3;r<=22;r++){for(let z=0;z<80;z++){let a=Array.from({length:r},()=>Q(rand(10),1+rand(10)));if(z%8===0){a=Array.from({length:r},()=>Q(1+rand(12),1+rand(12)));a[r-1]=div(one,a.slice(0,r-1).reduce(mul,one));unit++;}if(z%10===1){a=Array(r).fill(Q(rand(8),1+rand(8)));diag++;}if(a.some(x=>!sgn(x)))zeros++;check(a);tests++;}for(let m=1;m<r;m++)for(let z=0;z<20;z++){let b=Q(2+rand(8),1),x=z===0?div(one,b):Q(1+rand(15),1+rand(15));block(r,m,b,x);blocks++;}}
// Independently cover a fixed grid without relying on correlated pseudorandom draws.
// The polynomials are symmetric, so visit each multiset of inputs once.
let grid = 0;
const values = [Q(0), Q(1,3), Q(1,2), Q(1), Q(2), Q(3)];
function enumerate(tuple, first, left) {
  if (left === 0) {
    check(tuple);
    grid++;
    return;
  }
  for (let j = first; j < values.length; j++) {
    enumerate([...tuple, values[j]], j, left - 1);
  }
}
for (let r = 3; r <= 7; r++) enumerate([], 0, r);
if (grid !== 1688) throw Error('incomplete rational grid');
text({tests,zeros,unit,diag,blocks,grid,status:'PASS'});
