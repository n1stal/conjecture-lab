const solve=N=>{
 const has=new Uint8Array(N+1),buckets=Array(N+1),pad=Array(Math.floor(N/2)+1);
 function add(A){if(A.length===0)return; has[A[0]]=1;if(A.length>1){const r=buckets[A[0]]??(buckets[A[0]]=new Map());r.set(A.slice(1).join(),A);}}
 function mul(A,B){const r=[];for(let k=0;k<Math.min(A.length,B.length);k++){let s=0;for(let j=0;j<=k;j++){s+=A[j]*B[k-j];if(s>N)break}if(s>N)break;r.push(s);}return r;}
 // Only keep nontrivial cells of unit padding; far past sqrt(N) the lift is a singleton jet.
 for(let m=1;m<=N/2;m++){let A=[1];for(let r=0;;r++){const a=BigInt(2*r+2*m),b=BigInt(r+1)*BigInt(r+2*m+1);let v=BigInt(A[r])*a*(a+1n)/b;if(v>N)break;A.push(Number(v))}pad[m]=A.length>2?A:null;add(A.slice(1));}
 let classes=0,pc=0;for(let s=2;s<=N;s++){if(!has[s])continue;let b=buckets[s];if(b){for(const A of b.values()){classes++;add(A.slice(1));let t=1, top=Math.floor((N-A[1])/(2*s));for(;t<=top;t++){if(!pad[t]||A.length<3|| A[2]+A[1]*2*t+s*pad[t][2]>N)break; add(mul(A,pad[t]).slice(1));}for(let k=A[1]+2*s*t;k<=N;k+=2*s)has[k]=1;}}
 for(let h=2;h<=Math.min(s,N/s);h++){if(!has[h])continue;has[h*s]=1;const d=buckets[h];if(!b||!d||2*h*s>N)continue;for(const A of b.values())for(const B of d.values()){if(A[1]*h+B[1]*s<=N)add(mul(A,B));}}}
 let missing=[];for(let m=3;m<=N;m+=4)if(!has[m]) missing.push(m);return {N,classes,missing};};
module.exports=solve;
