let seed=29018731;function rng(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
function tuples(b){let a=[[]];for(let q of b)a=a.flatMap(x=>Array.from({length:q},(_,i)=>[...x,i]));return a}
function pop(b){let n=0n;while(b){b&=b-1n;n++}return Number(n)}
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){let t=a%b;a=b;b=t}return a}
function tensor(t){let a=[1n];for(let v of t)a=a.flatMap(x=>[x,x*BigInt(v)]);return a}
function rank(a){let piv=[];for(let t of a){let v=tensor(t);for(let p of piv){let x=v[p.j];if(x){let y=p.v[p.j];for(let k=0;k<v.length;k++)v[k]=y*v[k]-x*p.v[k];let g=0n;for(let k=0;k<v.length;k++)g=gcd(g,v[k]);if(g>1n)for(let k=0;k<v.length;k++)v[k]/=g}}let j=v.findIndex(x=>x);if(j>=0){piv.push({j,v});piv.sort((a,b)=>a.j-b.j)}}return piv.length}
function compress(F,i){let m=new Map;for(let t of F){let s=t.slice();s[i]=-1;let k=s.join();let a=m.get(k)||{s,n:0};a.n++;m.set(k,a)}let out=[];for(let {s,n} of m.values())for(let j=0;j<n;j++){let t=s.slice();t[i]=j;out.push(t)}return out}
function weight(t,w){return t.reduce((a,j,i)=>a*BigInt(w[i][j]),1n)}
function wt(F,w){return F.reduce((s,t)=>s+weight(t,w),0n)}
function agree(a,b){return a.some((x,i)=>x===b[i])}
let checks=0,fiber=0,ideals=0,extensions=0,empty=0;function cert(F,b,w){let r=rank(F),C=F;for(let i=0;i<b.length;i++){let R=compress(F,i);if(rank(R)>r||wt(R,w)<wt(F,w))throw Error("fiber");fiber++}if(!F.every((a,i)=>F.slice(i+1).every(c=>agree(a,c))))return;
let old=wt(F,w);let key=a=>a.map(x=>x.join()).sort().join(';');for(;;){let ch=false;for(let i=0;i<b.length;i++){let R=compress(C,i);if(key(R)!==key(C)){if(rank(R)>rank(C)||wt(R,w)<wt(C,w))throw Error("iteration");C=R;ch=true}}if(!ch)break}
let d=b.length,N=1<<d,D=new Set(C.filter(x=>x.every(j=>j<=1)).map(x=>x.reduce((s,j,i)=>s|(j<<i),0)));if(D.size!==rank(C)||D.size>r)throw Error("rank downset");for(let x of D)for(let y of D)if((x|y)===N-1)throw Error("union");ideals++;
let sat=x=>w.reduce((s,a,i)=>s*BigInt(x>>i&1?a.slice(1).reduce((a,b)=>a+b,0):a[0]),1n),start=[...D].reduce((s,x)=>s+sat(x),0n);if(start<old)throw Error("saturation");let heavy=w.findIndex(a=>a[0]>=2);if(heavy<0&&(b.some(x=>x<3)||!D.size)){empty++;return}
let k=D.size;while(D.size<N/2){let H=Array.from({length:N},(_,i)=>i).filter(x=>!D.has(x)&&!D.has((N-1)^x));let allowed=H.filter(x=>heavy<0||!(x>>heavy&1));let z=allowed.find(x=>!H.some(y=>y!==x&&(x&y)===y));if(z===undefined||sat(z)<2n)throw Error("extension");D.add(z);for(let x of D){if(D.has((N-1)^x))throw Error("complement");for(let y=0;y<N;y++)if((x&y)===y&&!D.has(y))throw Error("downset")}extensions++}
let end=[...D].reduce((s,x)=>s+sat(x),0n);if(end<old+2n*BigInt(N/2-k))throw Error("count");checks++}
for(let b of [[3,3],[2,2,2],[3,4]]){let a=tuples(b);for(let m=0;m<1<<a.length;m++){let F=a.filter((_,i)=>m>>i&1),w=b.map(x=>Array.from({length:x},()=>(m%3===0?1:1+rng(70))).sort((a,b)=>b-a));cert(F,b,w)}}
for(let z=0;z<850;z++){let d=2+rng(4),b=Array.from({length:d},()=>2+rng(4)),a=tuples(b);let F=[];if(z%2){let L=a.filter(x=>x[0]===rng(b[0]));for(let x of L)if(rng(3))F.push(x);F=F.filter(x=>x[0]===F[0]?.[0])}else{for(let x of a)if(F.length<45&&rng(5)===0)F.push(x)}let w=b.map(q=>Array.from({length:q},()=>(z%3===0?1:1+rng(1000))).sort((a,b)=>b-a));cert(F,b,w)}
text({checks,fiber,ideals,extensions,empty,seed})