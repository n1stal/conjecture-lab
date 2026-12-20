var et=[.16,.41,.69,1],Dt=e=>1-(1-.771*e)**7.35;function kt(e,t,r=-1,f=.66){let l=e===3?et[t-1]??0:e===1?r:0;return{progress:e/3,study:[e,t,l,f],scale:.94}}function Ct(e,t=0){return"/images/artwork-"+e+(t?"-"+t:"")+".webp"}var{sin:F,cos:K,sqrt:oo,PI:We,hypot:Ut,atan2:Ft,abs:no,min:pt,max:tt}=Math,G=We*2,ze=42,vt=e=>Math.min(1,Math.max(0,e));function mt(e){return e=vt(e),e*e*(3-2*e)}var ro=(e,t,r)=>e+(t-e)*r,R=(e,t)=>[e[0]*t,e[1]*t,e[2]*t],O=(e,t)=>[e[0]+t[0],e[1]+t[1],e[2]+t[2]],Le=(e,t)=>[e[0]-t[0],e[1]-t[1],e[2]-t[2]],ot=(e,t,r)=>O(R(e,1-r),R(t,r));var be=(e,t)=>[e[1]*t[2]-e[2]*t[1],e[2]*t[0]-e[0]*t[2],e[0]*t[1]-e[1]*t[0]],fe=e=>R(e,1/(Ut(...e)||1)),yt=[0,0,1],so=[0,1,0],Pe=(e,t,r=0)=>[t*K(e),t*F(e),r];function Ye(e){let t=fe(be(no(e[2])<.93?yt:so,e));return[t,be(e,t)]}function ao(e,t,r){let f=K(e),l=F(e),u=K(t),c=F(t),d=K(r),i=F(r);return[u*d,u*i,-c,l*c*d-f*i,l*c*i+f*d,l*u,f*c*d+l*i,f*c*i-l*d,f*u]}function io(e){let t=new Float32Array((e+1)*ze*12);function r(l,u,c,d,i,n=0,a=1,o=0){let s=(3*l*(e+1)+u)*4,h=(e+1)*4;t[s]=c[0],t[s+1]=c[1],t[s+2]=c[2],t[s+3]=a,t[s+h]=d[0],t[s+h+1]=d[1],t[s+h+2]=d[2],t[s+h+3]=n,t[s+2*h]=i[0],t[s+2*h+1]=i[1],t[s+2*h+2]=i[2],t[s+2*h+3]=o}function f(l,u,c,d,i=0){let n;for(let a=0;a<=e;a++){let o=a/e,s=u(o),h=fe(Le(u(o+1e-4),u(o-1e-4)));n=n?fe(be(be(h,n),h)):Ye(h)[0];let p=typeof c=="function"?c(o):c;r(l,a,s,R(n,p),R(be(h,n),p),d,1,i)}}return{data:t,steps:e,write:r,sweep:f}}function co({steps:e,write:t}){let r=u=>[F(u)+2*F(2*u),K(u)-2*K(2*u),-1.1*F(3*u)],f=Array.from({length:72},(u,c)=>r(G*c/72)),l=1/3.7;for(let u=0;u<=e;u++){let c=G*u/e,d=r(c),i=fe(Le(r(c+1e-4),r(c-1e-4))),n=fe(be(yt,i)),a=be(i,n),o=c+.58*F(3*c+.47)+.4,s=O(R(n,K(o)),R(a,F(o))),h=be(i,s),p=.792,y=.385;for(let m=0;m<ze;m++){let w=m*G/ze,T=O(d,O(R(s,p*K(w)),R(h,y*F(w)))),b=O(R(s,-p*F(w)),R(h,y*K(w))),M=fe(be(b,i)),U=0,D=0;for(let k of f){let P=k[0]-T[0],N=k[1]-T[1],X=k[2]-T[2],B=P*M[0]+N*M[1]+X*M[2],$=P*P+N*N+X*X;B>0&&(U+=B/($*$));let V=-.74*P+.26*N+.62*X;if(V>.6&&B>0){let j=.27*V+.15;D=tt(D,vt((.59+j-oo(tt(0,$-V*V)))/(2*j)))}}let L=(1-.62*D)/(1+U*1.12),q=m%21===2?1:m%21===3||m%21===1?-.79:.065;t(m,u,R(T,l),R(M,.063*l),R(b,.948*We/ze*l),q,L)}}}var lo=[".+.--...-.","-.+......-","...+..-..-","-.....----","...-.-.-.-","..-..+..--","----.....-","..-.-.-..-","-...-..+.-","--..-.-.-+"];function fo({sweep:e},t){let r=(l,u,c=.747)=>[c*K(u),l*.455,c*F(u)];for(let l of[-1,1]){for(let[u,c,d]of[[.747,.028,-.47],[.815,.007,.94],[.678,.006,.56]])t.arc(i=>r(l,i*G,u),c,d,128);for(let u=0;u<100;u++){let c=G*u/100,d=u%5===0?.767:.792;t.rod(r(l,c,d),r(l,c,.816),u%5===0?.0048:.0025,u%5===0?1:.18)}for(let u=0;u<10;u++){let c=G*u/10,d=r(l,c);t.bearing(d,[0,l,0],.065,!1)}}let f=0;lo.forEach((l,u)=>[...l].forEach((c,d)=>{if(c===".")return;let i=r(1,G*u/10),n=r(-1,G*d/10),a=c==="+",o=R(O(i,n),.046);e(f++,s=>O(ot(i,n,s),R(o,F(We*s))),a?.0108:.0056,a?1:-.32,a?.66:0)}))}function uo(e,t){let r=new Map,f=new Map(t.map(l=>[l,new Set]));for(let l=0;f.size;l++){let u=new Map;for(let c of e){let[d,i]=c;if(d!==i)for(let n of[0,1]){let a=c[n],o=c[1-n];if(!f.has(a)||f.get(a).has(o))continue;if(l>=3)throw Error("Unexpected fourth round of transmissions");u.has(o)||u.set(o,new Set),u.get(o).add(a);let s=1<<l*2+n;r.set(c,(r.get(c)??0)|s)}}f=u}return r}function ho({sweep:e},t){let r=n=>We/2-.32-n*(G-.64)/19,f=Array.from({length:20},(n,a)=>Pe(r(a),.819,.118*F(4*r(a)))),l=[];for(let n=1;n<20;n++)l.push([n-1,n]);for(let n=0;n<4;n++){let a=5*n+2;f.push(Pe(r(a),.43,.22));for(let o=a-1;o<=a+1;o++)l.push([o,20+n])}let u=n=>n<20&&n%5===2;f.forEach((n,a)=>{let o=fe([n[0]*.15,n[1]*.15,1]);t.bearing(n,o,u(a)?.084:.056,u(a))});let c=uo(l,[2,7,12,17]),d=l.concat(Array.from({length:ze-l.length},(n,a)=>{let o=Math.floor((a+.5)*20/(ze-l.length));return[o,o]})),i=([n,a])=>(G+Ft(f[n][1]+f[a][1],f[n][0]+f[a][0]))%G;d.sort((n,a)=>i(n)-i(a)),d.forEach((n,a)=>{let[o,s]=n;if(o===s){e(a,T=>O(f[o],[1e-4*T,0,0]),1e-4,0);return}let h=u(o)||u(s),p=3+c.get(n),y=f[o],m=f[s];e(a,T=>ot(y,m,T),h?.012:.0095,h?1:.09,p);let w=fe(Le(m,y));for(let T of[o,s]){let b=f[T],M=R(w,T===o?1:-1),U=u(T)?.071:.044;t.rod(O(b,R(M,U*.84)),O(b,R(M,U+.018)),.016,.12),t.rod(O(b,R(M,U+.017)),O(b,R(M,U+.022)),.0165,.96)}})}function po({sweep:e},t){let f=(i,n)=>{let a=Dt(n),o=G*i,s=o+a*F(o),h=1+a*K(s),p=a*F(s);return Pe(Ft(p,h)/10,.813*Ut(h,p)**.1,.106-.312*n)},c=Array.from({length:16},(i,n)=>n/15);for(let i of et)c[Math.round(i*15)]=i;let d=[];for(let i=0;i<=15;i++)for(let n=0;n<=86;n++){let a=c[i],o=n/86,s=Le(f(o+1e-4,tt(a,.001)),f(o-1e-4,tt(a,.001))),h=Le(f(o,a+1e-4),f(o,a-1e-4)),p=fe(be(h,s));d.push([f(o,a),p,.64+.24*a,i%2===0?-.41:-.58])}for(let i=0;i<10;i++){let n=G*i/10,a=K(n),o=F(n),s=([y,m,w])=>[y*a-m*o,y*o+m*a,w],h=s(f(0,0));t.sphere(h,.029,1,.76);let p=0;t.grid(15,86,y=>{let[m,w,T,b]=d[p++],M=c[Math.round(y*15)];t.values.push(...s(m),T,...s(w),b,...h,-1-M)});for(let y=0;y<4;y++){let m=w=>s(f(w,et[y]));e(i*4+y,m,y===3?.0085:.0049,y===3?1:.08)}}e(40,i=>Pe(G*i,.812,-.206),.004,1),e(41,i=>Pe(G*i,.94,-.206),.006,.05);for(let i=0;i<100;i++){let n=G*i/100;t.rod(Pe(n,i%5===0?.91:.927,-.206),Pe(n,.94,-.206),i%5===0?.0038:.0021,i%10===0?1:.04)}}function mo(){let e=[],t=[];function r(d,i,n){let a=e.length/12;for(let o=0;o<=d;o++)for(let s=0;s<=i;s++)if(n(o/d,s/i),o<d&&s<i){let h=a+o*(i+1)+s,p=h+i+1;t.push(h,p,h+1,p,p+1,h+1)}}function f(d,i,n,a=0,o=yt,s=i,h=d){let[p,y]=Ye(o);r(16,8,(m,w)=>{let T=m*G,b=(w-.5)*We,M=O(R(p,K(T)),R(y,F(T))),U=fe(O(R(M,s*K(b)),R(o,i*F(b)))),D=O(d,O(R(M,i*K(b)),R(o,s*F(b))));e.push(...D,.94,...U,n,...h,a)})}function l(d,i,n,a){let[o,s]=Ye(fe(Le(i,d))),h=ot(d,i,.5);r(1,6,(p,y)=>{let m=O(R(o,K(G*y)),R(s,F(G*y))),w=O(ot(d,i,p),R(m,n));e.push(...w,.92,...m,a,...h,0)})}function u(d,i,n,a){let[o,s]=Ye(i),h=p=>O(d,R(i,n*p));f(d,n,a?.94:-.48,0,i,n*.775);for(let p of[-1,1]){let y=h(p*.605);c(m=>O(y,O(R(o,n*.637*K(m*G)),R(s,n*.637*F(m*G)))),n*.081,a?1:.14,20,0,d),f(h(p*.755),n*.486,a?1:-.81,a?2:0,i,.138*n,d)}}function c(d,i,n,a=112,o=0,s){r(a,6,(h,p)=>{let y=p*G,m=d(h),w=fe(Le(d(h+1e-4),d(h-1e-4))),[T,b]=Ye(w),M=O(R(T,K(y)),R(b,F(y)));e.push(...O(m,R(M,i)),1,...M,n,...s||m,o)})}return{values:e,indices:t,sphere:f,arc:c,rod:l,bearing:u,grid:r}}var Nt=`
precision highp float;
uniform mat3 turn;
uniform vec2 size, center;
uniform float time;
uniform vec4 study; // shape, selected option, cut or exceptional test, pulse
out vec3 local, nrm;
out vec4 alloy;
void project(vec3 position, vec3 norm, vec4 spec){
  local = turn * position;
  nrm = turn * norm;
  alloy = spec;
  float w = study.x==0. && study.y==1. ? 1. : 1. - local.z*.175;
  gl_Position = vec4(center*w+local.xy*size, -.46*local.z, w);
}
`,vo=`#version 300 es
${Nt}
uniform highp sampler2D shape;
uniform float unfold, fluting, bridge, scroll;
uniform int sides;
uniform float intervals;
const float tau = 6.28318530718;

// The 42 strips are never swapped or dissolved. They first gather into
// a ruled surface, then open out into the next mathematical construction.
vec3 rail(float t,float j,float stage) {
  float a=tau*j/42.;
  if (stage<.5) {
    float q = a+tau*(t-.5)*(.65-.42*scroll)+scroll*1.1;
    float r = .737-.39*sin(t*tau*.5);
    return vec3(r*cos(q),.58-1.16*t,r*sin(q));
  } else if (stage<1.5) {
    float q = .5*tau*(t-.5);
    float x = a+sin(q)*(.57+.5*scroll);
    float r = .17+.65*cos(q);
    return vec3(r*cos(x),r*sin(x),.75*sin(q)+.09*sin(a*3.+scroll));
  } else {
    float q=tau*t;
    float k=a+.20*sin(q)+.37*cos(q+.6*scroll);
    float r=.61+.27*cos(q);
    return vec3(r*cos(k),r*sin(k),.30*sin(q)+.08*cos(4.*a+scroll*2.));
  }
}
void main() {
  int band=gl_InstanceID;
  int i=gl_VertexID/sides;
  float theta = tau*float(gl_VertexID%sides)/float(sides);
  // Favor the outer face of each machined rib. The hidden inner bevel
  // needs fewer segments.
  theta=mix(theta,theta+(theta<tau*.5?-1.:1.)*min(abs(theta-tau*.5),min(theta,tau-theta))*.333333,fluting);
  float t=float(i)/intervals;
  ivec2 coord=ivec2(i,3*band);
  vec4 p=texelFetch(shape,coord,0);
  vec4 a=texelFetch(shape,coord+ivec2(0,1),0);
  vec4 b=texelFetch(shape,coord+ivec2(0,2),0);
  if(study.y>0.) {
    if(study.x==3. && band<40) {
      // Draw only the selected contour, along the new edge of the surface.
      if(band%4+1!=int(study.y)) { gl_Position=vec4(2.,2.,2.,1.); return; }
      float thick=study.y==4.?1.38:2.4;
      a.xyz*=thick; b.xyz*=thick;
      a.w=1.;
    } else if(study.x==2. && b.w>2.5) {
      int message=(int(b.w+.5)-3) >> (2*(int(study.y)-1));
      bool activeLink=(message & 3)!=0;
      float weight=activeLink?1.8:.65;
      a.xyz*=weight; b.xyz*=weight;
      a.w=activeLink?1.:0.;
    } else if(study.x==1.) {
      // A single, thicker stroke carries the local strategy's exception.
      bool fails=study.y==1. && band==int(study.z);
      float thick=fails?2.45:(a.w>.5?.54:1.);
      a.xyz*=thick; b.xyz*=thick;
      a.w=.02; b.w=fails?1.5:0.;
    } else if(study.x==0.) {
      // Follow the exact center of the laminate with a circular section.
      if(band!=0) { gl_Position=vec4(2.,2.,2.,1.); return; }
      float s=tau*t;
      p.xyz=vec3(sin(s)+2.*sin(2.*s),cos(s)-2.*cos(2.*s),-1.10*sin(3.*s))/3.70;
      vec3 tangent=normalize(vec3(cos(s)+4.*cos(2.*s),-sin(s)+4.*sin(2.*s),-3.30*cos(3.*s)));
      vec3 axis=normalize(cross(vec3(0.,0.,1.),tangent));
      a.xyz=.04*axis;
      b.xyz=.04*cross(tangent,axis);
      a.w=.08; p.w=.92;
    }
  }
  if(unfold>.0001) {
    float j=float(band);
    vec3 guide=rail(t,j,bridge);
    vec3 axis=normalize(rail(t+.001,j,bridge)-guide);
    float r = bridge<1.5?.0125:.0085;
    vec3 across = normalize(cross(axis,bridge<.5?vec3(0.,1.,0.):vec3(0.,0.,1.)));
    vec3 around = cross(axis,across);
    float tint=band%7==0?1.:.05;
    p=mix(p,vec4(guide,1.),unfold);
    float rounding=1.-abs(2.*unfold-1.);
    a.xyz=mix(a.xyz,across*r,unfold);
    b.xyz=mix(b.xyz,around*r,unfold);
    a.xyz+=rounding*r*around;
    b.xyz-=rounding*r*across;
    a.w=mix(a.w,tint,unfold);
    b.w=0.;
  }
  vec2 section=vec2(cos(theta),sin(theta));
  vec2 face = section;
  if (fluting>.001 && study.y==0.) {
    vec2 s=sign(section);
    section=mix(section,s*pow(abs(section),vec2(.45)),fluting);
    face=mix(face,s*pow(abs(face),vec2(2.4)),fluting);
  }
  vec3 norm=a.xyz*face.x/max(1e-10,dot(a.xyz,a.xyz))+
            b.xyz*face.y/max(1e-10,dot(b.xyz,b.xyz));
  norm=normalize(norm+vec3(0.,0.,1e-8));
  float groove = mix(1.,.26+.74*smoothstep(-.04,.92,face.x),study.y==0.?fluting:0.);

  project(p.xyz+a.xyz*section.x+b.xyz*section.y,norm,vec4(a.w,p.w*groove,b.w,t));
}
`,yo=`#version 300 es
${Nt}
layout(location=0) in vec4 position;
layout(location=1) in vec4 normal;
layout(location=2) in vec4 origin;
uniform float assembly;
void main(){
  project(mix(origin.xyz,position.xyz,assembly),normal.xyz,vec4(normal.w,position.w,origin.w,0.));
}
`,xo=`#version 300 es
precision highp float;
in vec3 local, nrm;
in vec4 alloy;
out vec4 color;
uniform float time;
uniform vec4 study;
float noise(vec2 p) {
  vec3 q=fract(p.xyx*vec3(.1031,.1030,.0973));
  q+=dot(q,q.yzx+33.33);
  return fract((q.x+q.y)*q.z);
}
void main(){
  vec3 n=normalize(nrm);
  vec3 v=normalize(vec3(0.,0.,5.7143)-local);
  if(dot(n,v)<0.)n=-n;
  float facing=dot(v,n);
  vec3 light=normalize(vec3(-.69,.86,.37));
  float ao=clamp(alloy.y,.0,1.);
  float key=clamp(.24+.78*dot(n,light),0.,1.);
  float lift=.14+.74*key+.12*abs(n.y);
  float tooth=noise(gl_FragCoord.xy)-.5;
  float value=clamp((lift+.09*local.z)*(.2+.8*ao)+tooth*.12,0.,1.);
  vec3 indigo=mix(vec3(.032,.077,.195),vec3(.18,.37,.679),value);
  vec3 ochre=mix(vec3(.435,.153,.045),vec3(.917,.557,.144),value);
  float sun=pow(max(0.,dot(n,normalize(v+light))),13.);
  vec3 surface=mix(indigo,ochre,smoothstep(.22,.88,alloy.x));
  surface*=1.+.38*min(0.,alloy.x);
  surface+=pow(value,2.2)*.28+sun*.114;
  surface*=.65+.35*smoothstep(-.95,.94,-.66*local.x+.54*local.y+.58*local.z);
  if(alloy.z<-.5) {
    if(study.x==3. && study.y>0. && -alloy.z-1.>study.z+.00001) discard;
    // Radial hatching on the lofted sections above each root.
    float bands = (-alloy.z-1.)*47.;
    float wave = .5+.5*cos(bands*6.2831853);
    float groove=smoothstep(.37,.95,wave)*(1.-smoothstep(.2,.8,fwidth(bands)));
    vec3 cyanotype=mix(vec3(.17,.335,.586),vec3(.87,.899,.91),.22+.79*value);
    surface=mix(cyanotype,indigo*.8,.18+.47*groove);
  } else if(alloy.z>2.5) {
    bool reading=study.x==2. && study.y>0.;
    float phase=reading?study.y-1.+study.w:mod(time*.82+.32,4.35);
    int flags = (int(alloy.z+.5)-3) >> (int(phase)*2);
    float stepTime=fract(phase);
    float delta=1.;
    if((flags & 1)!=0) delta=abs(alloy.w-stepTime);
    if((flags & 2)!=0) delta=min(delta,abs(1.-alloy.w-stepTime));
    if(reading && (flags & 3)==0) surface=mix(surface,vec3(.86,.85,.82),.65);
    surface=mix(surface,vec3(1.,.75,.15),exp(-delta*delta*118.));
  } else if(study.x==1. && abs(alloy.z-1.5)<.05) {
    surface=mix(vec3(.58,.078,.032),vec3(.97,.37,.14),value);
  } else if(alloy.z>.01) {
    float energy=sin(5.*local.y-time*1.35);
    surface+=vec3(.21,.125,.043)*alloy.z*(.32+.34*energy*energy);
  }
  surface*=.83+.17*smoothstep(.05,.4,facing);
  color=vec4(clamp(surface+tooth*.074,0.,1.),1.);
}
`;function Xt(e){let t=e.getContext("webgl2",{alpha:!0,antialias:!0,depth:!0,premultipliedAlpha:!0,powerPreference:"low-power"});if(!t)return null;let r=[],f=!1,l=null;function u(){return l?t.clientWaitSync(l,0,0)===t.TIMEOUT_EXPIRED?!1:(t.deleteSync(l),l=null,!0):!0}function c(){if(!f){f=!0,l&&t.deleteSync(l);for(let o of r.reverse())o()}}function d(o){let s=t["create"+o]();if(!s)throw Error("Unable to allocate "+o);return r.push(()=>t["delete"+o](s)),s}function i(o){let s=d("Program");for(let[p,y]of[[t.VERTEX_SHADER,o],[t.FRAGMENT_SHADER,xo]]){let m=t.createShader(p);if(t.shaderSource(m,y),t.compileShader(m),t.attachShader(s,m),t.deleteShader(m),!t.getShaderParameter(m,t.COMPILE_STATUS))throw Error(t.getShaderInfoLog(m))}if(t.linkProgram(s),!t.getProgramParameter(s,t.LINK_STATUS))throw Error(t.getProgramInfoLog(s));let h={id:s};for(let p=0;p<t.getProgramParameter(s,t.ACTIVE_UNIFORMS);p++){let{name:y}=t.getActiveUniform(s,p);h[y]=t.getUniformLocation(s,y)}return h}function n(o,s){t.bindBuffer(o,d("Buffer")),t.bufferData(o,s,t.STATIC_DRAW)}function a(){let o=d("VertexArray");return t.bindVertexArray(o),o}try{let M=function(L){if(b[L])return b[L];let q=T[L],k=io(h),P=mo();q(k,P);let N=d("Texture");t.bindTexture(t.TEXTURE_2D,N),t.texImage2D(t.TEXTURE_2D,0,t.RGBA32F,h+1,ze*3,0,t.RGBA,t.FLOAT,k.data),t.texParameteri(t.TEXTURE_2D,t.TEXTURE_MIN_FILTER,t.NEAREST),t.texParameteri(t.TEXTURE_2D,t.TEXTURE_MAG_FILTER,t.NEAREST);let X=a();n(t.ARRAY_BUFFER,new Float32Array(P.values));for(let B=0;B<3;B++)t.enableVertexAttribArray(B),t.vertexAttribPointer(B,4,t.FLOAT,!1,48,16*B);return n(t.ELEMENT_ARRAY_BUFFER,new Uint32Array(P.indices)),b[L]={map:N,joints:X,count:P.indices.length}},D=function({progress:L=0,time:q=0,pointerX:k=0,pointerY:P=0,spinX:N=0,spinY:X=0,centerX:B=.5,centerY:$=.5,scale:V=.82,study:j}={}){if(f||t.isContextLost())return;let Y=t.drawingBufferWidth,oe=t.drawingBufferHeight;if(!(Y&&oe))return;let re=vt(L)*3,J=pt(2,Math.floor(re)),H=re-J,se=H<.5?J:J+1,Te=M(se),W=2*pt(H,1-H),ne=mt((W-.23)/.714),Ee=mt((H-.045)/.91),he=4*Ee*(1-Ee),[_e,je,Oe]=j&&se===0&&j[1]===1?[0,0,0]:j&&se===1&&j[1]?[-.42,-.57,-.18]:U[J].map((_,g)=>ro(_,U[J+1][g],Ee)),Re=ao(_e+N+P*.16+.083*F(q*.27)+he*.19,je+X+k*.24+.149*F(q*.185)+he*.47,Oe+.058*F(q*.134)-he*.33),z=pt(Y,oe)*V*(1+.095*he+.15*ne*(1-ne)*4),v=_=>{t.useProgram(_.id),t.uniformMatrix3fv(_.turn,!1,Re),t.uniform2f(_.center,B*2-1,1-$*2),t.uniform2f(_.size,z/Y,z/oe),t.uniform1f(_.time,q),j?t.uniform4fv(_.study,j):t.uniform4f(_.study,-1,0,0,0)};t.viewport(0,0,Y,oe),t.clear(t.COLOR_BUFFER_BIT|t.DEPTH_BUFFER_BIT),v(o),t.bindVertexArray(y),t.activeTexture(t.TEXTURE0),t.bindTexture(t.TEXTURE_2D,Te.map),t.uniform1f(o.unfold,ne),t.uniform1f(o.bridge,J),t.uniform1f(o.scroll,H),t.uniform1f(o.fluting,se===0?1-ne:0);let x=ne?se===0&&ne<.78?0:se===3&&ne<.65?3:4:se,[E,S]=m[x];(ne<.005||ne>.995)&&t.enable(t.CULL_FACE),t.drawElementsInstanced(t.TRIANGLES,E,t.UNSIGNED_SHORT,S,ze),t.disable(t.CULL_FACE);let A=1-mt((W-.142)/.21);A>.005&&Te.count&&(v(s),t.uniform1f(s.assembly,A),t.bindVertexArray(Te.joints),t.drawElements(t.TRIANGLES,Te.count,t.UNSIGNED_INT,0)),t.bindVertexArray(null),l&&t.deleteSync(l),l=t.fenceSync(t.SYNC_GPU_COMMANDS_COMPLETE,0)},o=i(vo),s=i(yo),h=168,p=8,y=a(),m=[],w=[];for(let L of[1,12,h,2,4]){let q=w.length*2;for(let k=0;k<h;k+=L)for(let P=0;P<p;P++){let N=k*p+P,X=k*p+(P+1)%p;w.push(N,X,N+p*L,X,X+p*L,N+p*L)}m.push([w.length-q/2,q])}n(t.ELEMENT_ARRAY_BUFFER,new Uint16Array(w));let T=[co,fo,ho,po],b=[];t.useProgram(o.id),t.uniform1i(o.shape,0),t.uniform1i(o.sides,p),t.uniform1f(o.intervals,h),t.enable(t.DEPTH_TEST),t.depthFunc(t.LEQUAL),t.clearColor(0,0,0,0);let U=[[-.15,.095,-.47],[-.52,.38,-.37],[-.4,.26,-.27],[-.42,-.22,.28]];return{render:D,free:u,dispose:c}}catch(o){throw c(),o}}var go=`#version 300 es
precision highp float;
uniform vec2 viewport;
uniform vec4 plate;
uniform vec4 state;
uniform vec2 printMode;
uniform vec2 grid;
uniform float time;
uniform vec2 hand;
uniform float journey;
out vec2 locus;
flat out vec2 tint;
void main(){
  float halfSide=float(gl_VertexID%2);
  float k=float(gl_InstanceID/2);
  float side=float(gl_InstanceID%2)-1.;
  float x=.076+1.092*float(gl_VertexID/2)/28.;
  float bound=(printMode.x<7.?.416:.213)*x+.038;
  vec2 p=vec2(x,bound*(halfSide+side));
  float depth=state.z;
  float seed=k*7.61+state.x*5.87;
  float density=state.y*(.94+.08*cos(seed*2.39));
  float variant=floor(mod(seed*13.211,6.));
  float stamp=printMode.y<.03?10.+mod(variant,2.):printMode.x>7.?variant:6.+mod(variant,4.);
  vec2 cell=vec2(mod(stamp,grid.x),floor(stamp/grid.x));
  float breadth=printMode.x>7.?.22:.365;
  vec2 st=vec2((p.x-.076)/1.092,.5+.5*p.y/breadth);
  locus=(cell+vec2(st.x,clamp(st.y,.006,.994)))/grid;
  tint=vec2(.5+.5*cos(seed+state.x*4.),density);

  float angle=plate.w+k*6.2831853/printMode.x+(.013+.015*depth)*sin(time*.115+state.x)
     +(.11+.19*depth)*journey*state.w;
  float s=sin(angle),c=cos(angle);
  // Two independently creased halves of a thin page. Fold the outer margin
  // away from the support and raise the far end of each printed impression.
  float tilt=.19*sin(seed+time*.062)+.14*sin(seed*2.7+journey);
  float roll=tilt+(side+.5)*.49*sin(seed*.61+.18*time-1.6*x);
  float h=.13*sin(x*3.141593)*cos(seed*.83)+.115*x*x*sin(seed*.65+time*.085);
  vec3 page=vec3(p.x,p.y*cos(roll),p.y*sin(roll)+h);
  vec2 e=mat2(c,s,-s,c)*page.xy;
  vec2 u=(plate.xy+plate.z*e*(1.+printMode.y*.085*sin(2.4*seed)));
  if(viewport.y>viewport.x)u=vec2(-u.y,u.x);
  float z=.62*depth+page.z*plate.z;
  float lens=4.6-.62*depth;
  float eye=4.6-(.75+1.05*depth)*journey-z;
  u+=vec2(.045,-.039)*hand*(z-.33);
  u+=.011*vec2(cos(.13*time+depth),sin(.09*time-depth))*depth;
  gl_Position=vec4(u*min(viewport.x,viewport.y)/viewport*lens,0.,eye);
}`,bo=`#version 300 es
precision highp float;
in vec2 locus;
flat in vec2 tint;
uniform sampler2D impressions;
out vec4 outPixel;
void main(){
  vec3 plate=texture(impressions,locus).rgb;
  vec3 wet=vec3(.033,.035,.15);
  vec3 dye=mix(vec3(.159,.211,.625),vec3(.060,.293,.693),tint.x);
  vec3 ivory=mix(vec3(.51,.61,.914),vec3(.379,.68,.776),tint.x);
  vec3 dyeColor=mix(wet,dye,plate.r*1.11);
  outPixel=vec4(mix(dyeColor,ivory,plate.g),plate.b*tint.y);
}`,wo=`#version 300 es
precision highp float;
void main(){
  vec2 a=vec2(gl_VertexID%2,gl_VertexID/2);
  gl_Position=vec4(a*2.-1.,0.,1.);
}`,To=`#version 300 es
precision highp float;
uniform vec2 viewport;
uniform highp int pass;
uniform sampler2D fibres;
uniform vec2 grid;
out vec4 outPixel;

vec2 square(vec2 z){return vec2(z.x*z.x-z.y*z.y,2.*z.x*z.y);}
vec2 product(vec2 a, vec2 b){return vec2(a.x*b.x-a.y*b.y, dot(a,b.yx));}
float line(float u,float px){
  float w=max(.00001,fwidth(u));
  return (1.-smoothstep(max(.01,px-.52)*w,(px+.52)*w,abs(u)));
}
float hatch(float u,float width) {
  float d=abs(fract(u+.5)-.5);
  float w=max(.00001,fwidth(u));
  return (1.-smoothstep(max(.01,width-.48)*w,(width+.48)*w,d))*(1.-smoothstep(.42,1.18,w));
}
vec4 tooth(vec2 p){return textureLod(fibres,p/256.,0.)-.5;}
void main(){
  vec2 uv=gl_FragCoord.xy/viewport;
  vec2 screen=2.*uv-1.;
  vec2 px=gl_FragCoord.xy;
  vec4 grain=tooth(px);
  vec4 moss=tooth(px*.143);
  vec4 wash=tooth(px*.023);
  float thread=sin(px.x*1.93+.47*moss.r)*sin(px.y*1.63+.34*moss.g);
  float rag=.52*grain.x+.34*grain.y+.11*moss.z+.10*wash.w+.24*thread;
  if(pass==0){
    float stria=sin(215.*uv.x+18.*uv.y+wash.x);
    vec3 base=vec3(.039,.052,.164)+vec3(.008,.015,.037)*(wash.g+wash.a+rag+.19*stria);
    outPixel=vec4(base,1.);return;
  }
  if(pass==2){
    float folded=length(screen*vec2(1.,1.16));
    float low=1.-smoothstep(.27,.96,folded);
    float hem=smoothstep(.70,1.32,folded);
    float head=smoothstep(.70,1.,screen.y);
    float vignette=.094+.61*low+.11*hem+.28*head;
    vec3 ink=vec3(.020,.025,.11)+vec3(.068,.074,.097)*(rag+.23*moss.x+.17*wash.z);
    outPixel=vec4(ink,vignette);return;
  }
  // Make a single sheet of twelve different pigment impressions. The red,
  // green and blue channels contain the strength of the blue ink, the
  // amount of paper showing through, and the opacity of the impression.
  vec2 sheet=uv*grid;
  float index=floor(sheet.y)*grid.x+floor(sheet.x);
  float rnd=index*7.61+3.46;
  float botanical=step(5.5,index)*(1.-step(9.5,index));
  float n=mix(10.,5.,botanical);
  float carving=step(9.5,index);
  float dress=(1.-carving)*(1.+.31*sin(rnd));
  vec2 local=fract(sheet);
  vec2 samplePt=vec2(.076+1.092*local.x,(local.y*2.-1.)*mix(.22,.365,botanical));
  vec2 z=samplePt;
  float original=atan(samplePt.y,samplePt.x)*.63661977*n;
  if(abs(original)>1.38){outPixel=vec4(0.,0.,0.,1.);return;}
  vec4 dry=tooth(z*340.+rnd);
  vec4 fibre=tooth(z*56.+rnd);
  vec4 bristle=tooth(vec2(samplePt.x*4.,original*61.+rnd));
  vec4 brush=tooth(vec2(samplePt.x*3.,original*9.+rnd));
  float stem=original+.065*sin(samplePt.x*5.+rnd);
  float fold=exp(-18.*stem*stem);
  float sway=sin(5.*samplePt.x+rnd)*.012+.006*sin(12.*samplePt.x+rnd*.153);
  float petals=sin(18.*stem+.16*rnd)*.019+sin(28.*stem+.37*rnd)*.011;
  float cut=fold*.106+petals+.155*pow(min(1.2,abs(stem)),3.7)+bristle.x*.016;
  z.x+=dress*smoothstep(.35,1.06,samplePt.x)*cut;
  z.y+=dress*(sway-samplePt.y*.16*sin(6.7*samplePt.x+rnd+.67))*.81;
  z+=.0014*(dry.rg+.59*grain.yz)+.004*fibre.ba+.00072*wash.rg;
  vec2 a=square(z), b=square(a), zn=product(b,z);
  if(n>7.)zn=square(zn);
  float q=2.*zn.x-dot(zn,zn);
  float len=length(z);
  float across=atan(z.y,z.x)*.63661977*n;
  float phase=cos(across*1.57079633);
  float rn=sqrt(dot(zn,zn));
  float boundary=2.*phase-rn;
  float ground=smoothstep(.14,.41,len)*(1.-smoothstep(.961,1.03,abs(across)));
  ground*=1.-smoothstep(1.27,1.37,abs(original));
  if(boundary<-.15||ground<.0005){outPixel=vec4(0.,0.,0.,1.);return;}
  float mask=smoothstep(-.018,.016,boundary)*ground;
  float edge=line(boundary,.77)*ground;
  float t=sqrt(max(0.,1.-q));
  float distanceToRoot=length(z-vec2(1.,0.));

  // At the cusp a linear sequence in t gives almost no marks at all.
  // Space the cuts logarithmically in 1-t\xB2 to expose the inner structure.
  float family=log2(max(.0000001,q))*1.56-6.*t;
  float needle=hatch(family,.52);
  float outline=hatch((family+.2)*.25,.68);
  float rib=abs(across);
  float margin=smoothstep(.86,1.,rib);
  float radiate=across+.098*sin(3.12*len+rnd*.6)+.016*sin(18.*across+rnd);
  float vein=radiate*(39.+11.*sin(len*2.7+rnd))+.82*sin(len*6.+1.2*across+rnd);
  float ridges=hatch(vein,.42);
  float vane=hatch(19.*len+1.6*log(max(.02,1.-rib))-.21*rnd,.45);
  float seam=line(radiate,.72);
  float spots=smoothstep(.66,.93,grain.y+.33*dry.r+.18*moss.w+.25);

  float pressure=.28+.38*smoothstep(.39,.92,len)+.24*across;
  pressure+=.20*brush.x+.080*bristle.y+.078*fibre.y;
  pressure+=.09*rag+.07*moss.r+.073*wash.z;
  pressure+=.054*sin(8.*len+rnd*.35)+.14*sin(7.*across+fibre.z);
  float facets=(.5+.5*sin(radiate*26.+rnd+len*5.))*.115;
  float split=smoothstep(.065,.19,distanceToRoot);
  pressure+=.02*(1.-split)+facets;
  float stamp=smoothstep(.42,.45,pressure)*.13+.16*smoothstep(.67,.70,pressure);
  float edgeWash=.27*smoothstep(.27,1.,abs(across));
  float ink=clamp(pressure*.82+stamp,.0,1.10)/1.11;
  float patches=.43*brush.b+.25*bristle.w+.55*wash.y+.31*rag;
  float dotting=smoothstep(.54,.56,samplePt.x-.21*rib+.14*patches);
  float tail=smoothstep(.874,.905,samplePt.x-.13*rib+.10*patches+.04*sin(rnd));
  float bare=(.074*dotting+tail*.41)*(1.-.4*rib)+.08*patches;
  ink*=1.-edgeWash;
  float cuts=mix(.07*needle+.11*outline+.13*ridges+.025*vane+.14*seam,
                 .32*needle+.23*outline+.26*ridges+.18*vane+.34*seam,carving);
  cuts*=.73+.43*fibre.g+.49*grain.z+.41*dry.r;
  bare=mix(bare,1.,cuts);
  bare+=.073*spots+.048*rag;
  bare+=.049*margin;
  bare+=.084*smoothstep(.86,.95,pressure);
  ink*=1.-.09*smoothstep(-.05,.05,across);
  bare=mix(bare,1.,(.29+.29*carving)*edge);
  float rim=line(distanceToRoot-.027,.72)+line(distanceToRoot-.033,.46);
  bare=mix(bare,1.,carving*(.34*rim+.45*line(distanceToRoot,.95)));
  float alpha=max(edge*.48,mask*(.99-.23*carving+.10*fibre.w+.07*grain.x));
  alpha*=1.-smoothstep(.454,.486,abs(local.y-.5));
  outPixel=vec4(ink,bare,alpha,1.);
}`;function Eo(){let e=new Uint8Array(262144),t=61913;for(let r=0;r<e.length;r++)t=Math.imul(t,1664525)+1013904223>>>0,e[r]=t>>>24;return e}function Bt(e){let t=[],r=e.createVertexArray(),f=e.createTexture(),l=e.createTexture(),u=!1,c=0,d=0;function i(){if(!u){u=!0;for(let a of t)e.deleteProgram(a);e.deleteVertexArray(r),e.deleteTexture(f),e.deleteTexture(l)}}function n(a,o){let s=e.createProgram();t.push(s);for(let[p,y]of[[e.VERTEX_SHADER,a],[e.FRAGMENT_SHADER,o]]){let m=e.createShader(p);if(e.shaderSource(m,y),e.compileShader(m),e.attachShader(s,m),e.deleteShader(m),!e.getShaderParameter(m,e.COMPILE_STATUS))throw Error(e.getShaderInfoLog(m))}if(e.linkProgram(s),!e.getProgramParameter(s,e.LINK_STATUS))throw Error(e.getProgramInfoLog(s));let h={};for(let p of["pass","viewport","plate","state","time","journey","fibres","hand","printMode","grid","impressions"])h[p]=e.getUniformLocation(s,p);return{program:s,u:h}}try{let s=function({time:h=0,journey:p=0,pointerX:y=0,pointerY:m=0}={}){if(u||e.isContextLost())return;let w=e.drawingBufferWidth,T=e.drawingBufferHeight;if(!w||!T)return;e.viewport(0,0,w,T);let b=Math.max(w,T)/Math.min(w,T);e.disable(e.CULL_FACE),e.disable(e.DEPTH_TEST),e.disable(e.BLEND);let M=w<1.22*T?2:w<2.38*T?3:4;e.useProgram(a.program),e.bindVertexArray(r),e.activeTexture(e.TEXTURE0),e.bindTexture(e.TEXTURE_2D,f);let U=a.u;e.uniform1i(U.fibres,0),e.uniform2f(U.viewport,w,T),e.uniform2f(U.grid,M,12/M),e.activeTexture(e.TEXTURE1),e.bindTexture(e.TEXTURE_2D,l),(c!==w||d!==T)&&(e.uniform1i(U.pass,3),e.drawArrays(e.TRIANGLE_STRIP,0,4),e.copyTexImage2D(e.TEXTURE_2D,0,e.RGB,0,0,w,T,0),e.texParameteri(e.TEXTURE_2D,e.TEXTURE_MIN_FILTER,e.LINEAR),e.texParameteri(e.TEXTURE_2D,e.TEXTURE_MAG_FILTER,e.LINEAR),e.texParameteri(e.TEXTURE_2D,e.TEXTURE_WRAP_S,e.CLAMP_TO_EDGE),e.texParameteri(e.TEXTURE_2D,e.TEXTURE_WRAP_T,e.CLAMP_TO_EDGE),c=w,d=T),e.uniform1i(U.pass,0),e.drawArrays(e.TRIANGLE_STRIP,0,4),e.enable(e.BLEND),e.blendFuncSeparate(e.SRC_ALPHA,e.ONE_MINUS_SRC_ALPHA,e.ONE,e.ONE_MINUS_SRC_ALPHA),e.useProgram(o.program);let D=o.u;e.uniform2f(D.grid,M,12/M),e.uniform2f(D.viewport,w,T),e.uniform1f(D.time,h),e.uniform1f(D.journey,p),e.uniform2f(D.hand,y,m),e.uniform1i(D.impressions,1);let L=0;function q(P,N,X,B,$,V,j=1,Y=10,oe=1){e.uniform2f(D.printMode,Y,oe),e.uniform4f(D.plate,P,N,X,B),e.uniform4f(D.state,L++,$,V,j),e.drawArraysInstanced(e.TRIANGLE_STRIP,0,58,2*Y)}let k=.94+.3*b;q(0,0,k*1.55,.29,.57,.05,-1,10,.5),q(.04,-.03,k*1.18,.076,.78,.14,1,10,.95),q(0,0,k*.92,.29,.86,.32,-1,10,1.35);for(let P of[-1,1])q(P*b*.94,-P*.05,.75,.48+P*.27,.88,.5,1,5,1.35),q(P*b*.64,P*1.021,.76,.14,.82,.59,-1,5,1.1),q(P*b*.53,-P*.965,.6,0,.76,.73,1,5,.9);q(-.03,.024,k,.16,.84,.79,1,10,1.17),q(.02,.012,k*.65,.465,.53,1,-1,10,0),e.useProgram(a.program),e.uniform1i(U.pass,2),e.drawArrays(e.TRIANGLE_STRIP,0,4),e.disable(e.BLEND),e.bindTexture(e.TEXTURE_2D,null),e.activeTexture(e.TEXTURE0),e.bindTexture(e.TEXTURE_2D,null),e.bindVertexArray(null)},a=n(wo,To),o=n(go,bo);return e.activeTexture(e.TEXTURE0),e.bindTexture(e.TEXTURE_2D,f),e.texImage2D(e.TEXTURE_2D,0,e.RGBA,256,256,0,e.RGBA,e.UNSIGNED_BYTE,Eo()),e.texParameteri(e.TEXTURE_2D,e.TEXTURE_MIN_FILTER,e.LINEAR),e.texParameteri(e.TEXTURE_2D,e.TEXTURE_MAG_FILTER,e.LINEAR),{draw:s,dispose:i}}catch(a){throw i(),a}}var Ke=Math.PI*2,nt=e=>440*2**((e-69)/12),pe=(e,t=0,r=1)=>Math.min(r,Math.max(t,Number(e)||0)),rt=e=>e*e*(3-2*e);function xt(e){return()=>(e=Math.imul(e,1664525)+1013904223>>>0,e/2147483648-1)}var Mo=[[43,50,59,64],[42,50,57,62],[35,47,54,62],[40,47,55,62],[33,45,52,59],[38,45,54,62],[43,50,57,62],[38,50,57,66]],Ao=[[0,1,2,4,0,3,6,5],[2,0,5,4,2,1,3,6],[3,0,2,4,6,1,2,5],[5,0,4,2,3,6,4,7]],jt=[[[.36,62,1],[1.71,64,.78],[3.23,69,.96],[5.47,71,.65]],[[.64,69,.72],[2.78,64,.5],[3.97,66,.64],[6.9,57,.43]],[[1.82,59,.64],[2.56,62,.44],[5.03,64,.54]],[[2.3,69,.59],[4.73,64,.39]],[[.27,57,.52],[.47,62,.69],[2.39,64,.59],[4.29,69,.69],[5.34,71,.5]],[[1.04,74,.56],[3.71,71,.47],[5.08,69,.4]],[[3.17,64,.51],[4.85,62,.41]],[[.73,54,.5],[.91,57,.38],[1.07,62,.6],[4.66,69,.42]],[[2.14,71,.55],[2.81,69,.37],[5.38,64,.56]],[[.82,57,.58],[3.63,62,.48]],[[1.67,62,.6],[3.01,64,.48],[5.84,59,.42]]],ue=16e3;function De(e,t,r,f,l){let u=Ke*t/ue,c=Math.exp(-1/(f*ue)),d=2*c*Math.cos(u),i=c*c,n=r*Math.sin(l-u)/c,a=r*Math.sin(l),o=Math.min(e.length,Math.ceil(8*f*ue));for(let s=0;s<o;s++){e[s]+=a;let h=d*a-i*n;n=a,a=h}}function zo(e,t,r){let f=xt(t*29),l=nt(t),u=e.createBuffer(1,ue*(r?6:5),ue),c=u.getChannelData(0);if(r){for(let[n,a,o]of[[1,.49,1.25],[1.0021,.31,1.14],[2.008,.31,.52],[2.756,.134,.28],[3.98,.122,.21],[5.406,.068,.14],[8.933,.032,.078]])De(c,l*n,a,o,f()*.5);for(let n of[2.01,4.02,2.996,5.981,7.96]){let a=Math.floor(ue*(.036+.035*f()));De(c.subarray(a),l*n,.125/Math.sqrt(n),.065,0)}}else{let n=.12+.009*f(),a=14e-5+28e-8*(t-47)**2;for(let o=1;o<=16;o++){let s=o*l*Math.sqrt((1+a*o*o)/(1+a));if(s>5400)break;let p=Math.sin(Math.PI*o*n)/Math.sin(Math.PI*n)*(1+.1*f())/(o**1.57*Math.sqrt(1+(s/1670)**4)),y=1.56*(220/l)**.4/o**.46,m=f()*1.3;De(c,s,.43*p,y*.24,m),De(c,s*.99952,.33*p,y,m+.11),De(c,s*1.00066,.24*p,y*.86,m-.14)}for(let o of[117,207,375,640])De(c,o,.048,.042,f())}let d=ue*(r?.0065:.0078),i=0;for(let n=0;n<c.length;n++){n<ue*.07&&(i+=.45*(f()-i),c[n]+=i*(r?.028:.055)*(1-n/(ue*.07))**3);let a=Math.min(n/d,(c.length-1-n)/(.21*ue),1);c[n]*=rt(a)}return u}function So(e){let t=e.sampleRate,r=.015*Math.sqrt(48e3/t),f=e.createBuffer(2,Math.ceil(.54*t),t);for(let l=0;l<2;l++){let u=f.getChannelData(l),c=xt(1423+411*l),d=Math.exp(-1/(.33*t)),i=Math.exp(-1/(.61*t)),n=1-Math.exp(-Ke*3850/t),a=1-Math.exp(-Ke*850/t),o=1,s=1,h=0,p=0;for(let y=Math.floor(.034*t);y<u.length;y++){h+=n*(c()-h),p+=a*(h-p);let m=Math.min(1,(y/t-.034)/.062,(u.length-y-1)/(.12*t));u[y]=m*((h-p)*o+p*s)*r,o*=d,s*=i}for(let[y,m]of[[.016,.18],[.029,-.134],[.049,.11],[.071,.092],[.113,-.066]])u[Math.floor(t*(y+.0045*c()))]+=m}return f}function _o(e){let t=xt(2765),r=(v,x)=>{let E=e.createGain();return E.gain.value=v,E.connect(x),E},f=(v,x,E,S)=>{let A=e.createBiquadFilter();return A.type=v,A.frequency.value=x,A.Q.value=E,A.connect(S),A},l=(v,x)=>{let E=e.createStereoPanner();return E.pan.value=pe(v,-1,1),E.connect(x),E},u=r(0,e.destination),c=e.createWaveShaper();c.curve=Float32Array.from({length:2049},(v,x)=>{let E=(x-1024)/1024;return Math.abs(E)<.44?E:Math.sign(E)*(.44+.32*Math.tanh((Math.abs(E)-.44)/.32))}),c.connect(u);let d=f("highpass",34,-.8,r(1.14,c)),i=e.createConvolver();i.normalize=!1,i.buffer=So(e);let n=l(0,d);i.connect(r(.73,n));let a=i;for(let[v,x]of[[.0413,.53],[.0691,.57],[.1373,.62],[.2141,.64]]){let E=e.createDelay(.25);E.delayTime.value=v;let S=e.createGain();a.connect(E),E.connect(r(x,E)),a.connect(r(-x,S)),E.connect(r(1-x*x,S)),a=S}a.connect(f("lowpass",2950,-2,r(.76,n)));let o=f("highpass",130,-1.5,i),s=v=>{let x=r(1,d);return x.connect(r(v,o)),x},h=s(.49),p=s(.95),y=s(.69),m=f("lowpass",1180,-2.5,y),w=r(.9,m),T=r(.15,p),b=new Map;function M(v,x,E,S,A=!1){let _=A?69:x<53?48:x<61?57:x<69?65:73;b.has(_)||b.set(_,zo(e,_,A));let g=e.createBufferSource();g.buffer=b.get(_),g.playbackRate.value=2**((x-_+.006*t())/12);let I=E*(A?.074:.086)*2**((62-x)/42);g.connect(r(I,l(S,A?p:h))),g.start(v)}let U=[0,1,2].map(v=>{let x=new Float32Array(19),E=new Float32Array(19);for(let S=1;S<x.length;S++){let A=2.2*t(),_=.41+.035*v,g=(.84+.16*Math.abs(Math.sin(_*S)))*(1+.15*t())/S**(1.17+.085*v);x[S]=g*Math.cos(A),E[S]=g*Math.sin(A)}return e.createPeriodicWave(x,E,{disableNormalization:!0})});function D(v,x,E,S,A,_,g,I=w){let C=e.createOscillator();C.setPeriodicWave(U[A]),C.frequency.value=nt(E);let ae=r(0,l(_,I));C.connect(ae);let Ge=4.1+.39*A+.23*t(),Ve=Ke*t(),Me=new Float32Array(Math.ceil(x*48)),qt=new Float32Array(Me.length);for(let He=0;He<Me.length;He++){let Ae=x*(He/(Me.length-1)),It=rt(pe(Ae/2.27))*rt(pe((x-Ae)/3.28)),to=Math.sin(Ke*Ge*Ae+Ve+.64*Math.sin(1.43*Ae));Me[He]=g+2.4*Math.sin(Ae*.81+Ve)+(3.4+1.5*A)*It*to-8*Math.exp(-5*Ae),qt[He]=S*It*(.88+.09*Math.sin(Ae*1.34+Ve)+.03*Math.sin(5.2*Ae))}C.detune.setValueCurveAtTime(Me,v,x),ae.gain.setValueCurveAtTime(qt,v,x),C.start(v),C.stop(v+x)}let L=e.createBufferSource();L.buffer=e.createBuffer(1,4*ue,ue);let q=L.buffer.getChannelData(0);for(let v=0;v<q.length;v++)q[v]=t();L.loop=!0;let k=l(0,y),P=r(0,k),N=f("bandpass",310,.71,P),X=r(0,k),B=f("bandpass",1500,1.25,X);L.connect(N),L.connect(B),L.start();let $=r(0,y),V=e.createOscillator();V.frequency.value=nt(31),V.setPeriodicWave(U[0]),V.connect($),V.start();let j=0,Y=0,oe=0,re,J=0,H=-1,se=!1,Te=new Map,W=[];function ne(){let v=Math.max(oe,e.currentTime+.028),x=[8.6,9.2,8.3,10.1][j%4],E=Ao[Y][j%8],S=Mo[E],A=jt[j%jt.length];for(let g=0;g<3;g++){let I=[.034,.024,.019][g],C=v+g*.29+.025*t();D(C,x+2.6,S[g],I,g,-.15-g*.14,-2.7+t()),D(C+.19,x+2.52,S[g],I*.83,(g+1)%3,.11+g*.14,3.2+t())}let _=[62,64,59,64,62,64,69,64][E];D(v+.6,x*.69+1.65,S[3],.019,2,-.47,-1.6),D(v+x*.52,x*.48+2.1,_,.018,2,.46,1.7),D(v,x+2.7,S[2]+12,.016,2,.49,-1.6,T),D(v+.47,x+2.38,S[1]+24,.013,2,-.53,2.1,T),W.push([v+.039,S[0]+(S[0]<40?12:0),j?.39:.66,-.15]),j||W.push([v+.108,50,.41,-.07]);for(let[g,I,C]of A){let ae=v+g+.032*t();W.push([ae,I,C,.063+(I-62)*.017]),Y===2&&C>.56&&W.push([ae+.53,I-12,C*.29,-.23])}Y===1||Y===3?W.push([v+x*.61,S[3]+12,.27,-.34,!0]):j%3!==2&&W.push([v+x*.86,_+12,.25,-.53,!0]),W.sort((g,I)=>g[0]-I[0]),j++,oe=v+x}function Ee(){if(!se)return;let v=e.currentTime;for(v+.22>=oe&&ne();W.length&&W[0][0]<=v+.22;){let x=W.shift();x[0]>=v-.08&&M(...x)}J=(W[0]?.[0]??oe)-.22,clearTimeout(re),re=setTimeout(Ee,Math.max(60,(J-v)*1e3))}function he({time:v=0,journey:x,energy:E,burst:S,pan:A,scene:_}){let g=e.currentTime;if(Y=Math.round(pe(_,0,3)),(g>=J||!re)&&Ee(),g-H<.033)return;H=g;let I=pe(x),C=pe(E),ae=pe(S),Ge=Math.exp(-(((I-.31)/.123)**2)),Ve=rt(pe((I-.19)/.24)),Me=.36*pe(A,-1,1)+.06*Math.sin(pe(v,0,1e9)*.23);k.pan.setTargetAtTime(Me,g,.19),n.pan.setTargetAtTime(-.36*Me,g,.33),N.frequency.setTargetAtTime(157+266*C+125*Ge,g,.18),P.gain.setTargetAtTime(.002+.019*C+.007*Ge,g,.16),B.frequency.setTargetAtTime(720+1380*ae,g,.12),X.gain.setTargetAtTime(.006*ae+.002*C,g,.11),V.frequency.setTargetAtTime(nt(31+2*Ve),g,.12),$.gain.setTargetAtTime(.036*Ge*Math.sqrt(C),g,.135),w.gain.setTargetAtTime(.86+.12*I+.12*C+.08*ae,g,.45),m.frequency.setTargetAtTime(1160+320*I+620*C+720*ae,g,.28),T.gain.setTargetAtTime(.14+.21*I+.29*C+.43*ae,g,.32)}function _e(v,x,E,S,A){let _=e.createBufferSource();_.buffer=L.buffer;let g=r(0,l(x,y)),I=f("bandpass",E,1.7,g);_.connect(I),I.frequency.exponentialRampToValueAtTime(E*1.45,v+S);let C=[0,.9,1,.75,.41,.24,.14,.08,.04,.019,0];g.gain.setValueCurveAtTime(Float32Array.from(C,ae=>A*ae),v,S),_.start(v,1+.68*t(),S)}let je=0;function Oe(v,x){let E=e.currentTime,S={material:.43,discover:1.55,scatter:.84,select:.49}[v];if(!S||E-(Te.get(v)??-10)<S)return;Te.set(v,E);let A=E+.009,_=pe(x,-1,1)*.48;if(v==="material"){let g=[62,69,64,71,59,64,57,69][je++%8];_e(A,_,1070,.17,.013),M(A,g,.63,_,!0),M(A+.092,g+12,.27,-.37*_,!0)}else if(v==="discover"){let[g,I,C]=[[50,62,69],[47,59,64],[52,64,69],[50,66,74]][Y];M(A,g,.65,-.19),M(A+.13,I,.63,_),M(A+.49,C,.52,.25,!0),D(A,5.2,C,.01,2,-.38,1.4,p)}else if(v==="scatter"){let g=[71,76,69,81,74,66];_e(A,_,1580,.29,.025),M(A,45,.34,_*.26);for(let I=0;I<g.length;I++){let C=I*(.038+I*.016)+.007*t();M(A+C,g[I],.45-I*.051,.34*_+.69*Math.sin(I*2.45),!0)}}else v==="select"&&(_e(A,_,375,.44,.022),M(A,50,.49,_),M(A+.083,57,.41,_*.54),M(A+.34,64,.37,-_,!0))}function Re(v){se||(se=!0,H=-1,he(v),u.gain.setTargetAtTime(1,e.currentTime,.042))}function z(){se=!1,clearTimeout(re),re=0,u.gain.setTargetAtTime(0,e.currentTime,.012)}return{play:Re,quiet:z,update:he,ping:Oe}}function Ot(){let e,t,r={},f,l,u=0,c=!1,d=!1,i=!1;function n(){u++,c=!1,clearTimeout(f),t?.quiet(),e?.close().catch(()=>{}),e=t=l=null}function a(){clearTimeout(f),t?.quiet(),e&&(f=setTimeout(()=>{(!c||d)&&e?.suspend().catch(()=>{})},86))}async function o(b){try{return await e.resume(),u!==b?!1:(c=!0,d?a():(t??=_o(e),t.play(r)),!0)}catch{return u===b&&n(),!1}}function s(){if(l)return l;clearTimeout(f);let b=o(++u);return l=b,b.then(()=>{l===b&&(l=null)}),b}async function h(){if(i)return!1;if(e?.state==="closed"&&n(),!e){let b=globalThis.AudioContext??globalThis.webkitAudioContext;if(!b)return!1;try{e=new b}catch{return!1}}return s()}function p(){u++,l=null,c=!1,a()}function y(b){d!==!!b&&(d=!!b,c&&(d?a():s()))}function m(b){r=b,c&&!d&&!l&&t?.update(r)}function w(b,M=0){c&&!d&&!l&&t?.ping(b,M)}function T(){i=!0,n()}return{enable:h,disable:p,update:m,ping:w,suspend:y,dispose:T}}var ke=(e,t=0,r=1)=>Math.min(r,Math.max(t,e)),st=(e,t,r)=>e+(t-e)*r;function Gt(){let e=document.querySelector(".cover"),t=e.querySelector(".cover-print"),r=e.querySelector(".frontispiece"),f=t.querySelector("canvas"),l=document.querySelector(".listen"),u=Ot(),c,d,i,n=!1,a=!1,o=!1,s=!0,h=!1,p=!0,y=0,m=0,w=0,T=0,b=0,M=0,U=0,D=0,L=!1,q,k,P=0,N=0,X=0,B=!0,$=!0,V=125e4,j=0,Y=0,oe=0,re=0,J=0,H=()=>{!y&&!n&&!h&&!document.hidden&&(y=requestAnimationFrame(_e))};function se(){k=e.clientWidth,q=e.clientHeight;let z=Math.min(1.65,devicePixelRatio,Math.sqrt(V/Math.max(1,k*q)));re=Math.max(1,Math.round(k*z)),J=Math.max(1,Math.round(q*z)),o&&(f.width!==re||f.height!==J)&&(!p||s)&&(o=!1,t.classList.remove("printing")),B=!1,$=!0}function Te(){try{if(c=f.getContext("webgl2",{alpha:!1,antialias:!1,depth:!1,powerPreference:"low-power"}),!c)return;d=Bt(c),m=0,B=!0,H()}catch{W()}}function W(){t.classList.remove("printing"),i&&c.deleteSync(i),i=null,d?.dispose(),d=null,o=!1}function ne(){if(n||s||a||!p)return;a=!0;let z=()=>{!n&&!s&&p?Te():a=!1};"requestIdleCallback"in window?requestIdleCallback(z,{timeout:850}):setTimeout(z,70)}function Ee(z){if(!i)return!0;if(c.clientWaitSync(i,0,0)===c.TIMEOUT_EXPIRED)return!1;if(c.deleteSync(i),i=null,z-Y<600&&!document.hidden&&(j+=z-Y,++oe===6)){let v=j/oe,x=V;v>36&&(x=Math.max(38e4,Math.floor(V*.68))),v<19&&(x=Math.min(125e4,Math.ceil(V*1.14))),x!==V&&(B=!0),V=x,j=oe=0}return!0}function he(){u.update({time:w,journey:N,energy:X,pan:T,burst:0,scene:D})}function _e(z){if(y=0,h||n||document.hidden){m=0;return}if(B&&se(),$&&($=!1,P=ke(-e.getBoundingClientRect().top/Math.max(1,q)),p)){let S=s?0:P;t.style.translate="0 "+(S*q*.48).toFixed(2)+"px",r.style.setProperty("--lift",(S*q*.11).toFixed(2)+"px"),r.style.setProperty("--opacity",String(1-ke((S-.14)/.46)))}let v=m?ke((z-m)*.001,.001,.12):1/60,x=1-Math.exp(-v*12.5);m=z,w+=v,T=st(T,M,1-Math.exp(-v*4.3)),b=st(b,U,1-Math.exp(-v*4.3));let E=P-N;if(N=st(N,P,x),X=st(X,ke(Math.abs(E)*4.5),x),L&&he(),!p||s||!d){L&&(Math.abs(E)>.002||X>.002)?H():m=0;return}if(Ee(z)&&(z-Y>=38||!o||X>.06||f.width!==re||f.height!==J)){f.width!==re&&(f.width=re),f.height!==J&&(f.height=J);try{d.draw({time:w,journey:N,pointerX:T,pointerY:b})}catch{W();return}i=c.fenceSync(c.SYNC_GPU_COMMANDS_COMPLETE,0),Y=z,o||(o=!0,t.classList.add("printing"))}H()}function je(z){s=z,document.body.classList.toggle("motion-stopped",z),s?B=!0:ne(),$=!0,H()}function Oe(z){z!==D&&(D=z,he(),D&&u.ping("discover",0))}f.addEventListener("webglcontextlost",z=>{z.preventDefault(),W()}),f.addEventListener("webglcontextrestored",()=>{a=!1,ne()}),l.hidden=!(window.AudioContext||window.webkitAudioContext),l.addEventListener("click",async()=>{if(l.disabled)return;if(L)u.disable(),L=!1;else if(l.disabled=!0,he(),L=await u.enable(),l.disabled=!1,!L){let v=document.querySelector(".feedback");v.textContent="Audio is unavailable in this browser.",setTimeout(()=>{v.textContent.startsWith("Audio is")&&(v.textContent="")},3700)}let z=L?"Sound on":"Sound off";l.setAttribute("aria-pressed",String(L)),l.setAttribute("aria-label",z),l.querySelector(".sound-caption").textContent=z,H()});function Re(){h=!!document.querySelector("dialog[open]"),u.suspend(h||document.hidden),m=0,H()}for(let z of document.querySelectorAll("dialog"))new MutationObserver(Re).observe(z,{attributes:!0,attributeFilter:["open"]});return new IntersectionObserver(([z])=>{p=z.isIntersecting,$=!0,p&&ne(),H()}).observe(e),new ResizeObserver(()=>{B=!0,H()}).observe(e),e.addEventListener("pointermove",z=>{z.pointerType==="touch"||s||(M=ke(z.clientX/k*2-1,-1,1),U=ke(z.clientY/q*2-1,-1,1),H())},{passive:!0}),e.addEventListener("pointerleave",()=>{M=U=0}),addEventListener("scroll",()=>{p&&($=!0,H())},{passive:!0}),document.addEventListener("visibilitychange",Re),addEventListener("pageshow",Re),addEventListener("pagehide",z=>{u.suspend(!0),z.persisted||(n=!0,u.dispose(),W())}),{freeze:je,select:Oe}}var te=e=>document.querySelector(e),Je=te(".exhibition"),it=te(".stage"),Vt=te(".studio-light"),ve=te(".sculpture"),Ze=Array.from(document.querySelectorAll(".chapter")),Ht=Array.from(document.querySelectorAll(".chapter-nav a")),Tt=te(".motion-control"),Yt=te(".scroll-hint"),Et=matchMedia("(prefers-reduced-motion: reduce)"),Ce=te(".film"),ee=te(".inspector"),ce=te(".inspect-target"),Ie=Array.from(ee.querySelectorAll(".model-text")),$t=Gt(),ge=(e,t=0,r=1)=>Math.min(r,Math.max(t,e)),Se=(e,t,r)=>e+(t-e)*r;function Wt(e){return e=ge(e),e*e*(3-2*e)}var Q,ct=!1,At=!1,le=Et.matches||!!navigator.connection?.saveData,$e=0,gt=0,Kt=0,zt=!0,St=!0,ie=[],at,de,qe=-1,Qe=!1,lt=!0,bt=0,wt=0,_t=0,Rt=0,Qt={},ye=0,Fe=0,Ne=0,Xe=1,Ue=0,ft=0,ut=null,Ro=Number(te(".inspector-meta").dataset.miss),we=new Map,me,xe;function Z(e=!1){e&&(St=!0),zt=!0,!$e&&!document.hidden&&($e=requestAnimationFrame(Mt))}function Po(){St=!1,at=it.clientWidth,de=it.clientHeight;let e=ve.clientWidth,t=ve.clientHeight;if(e&&t&&Q){let r=Math.min(devicePixelRatio,2,Math.sqrt(17e5/(e*t))),f=Math.round(e*r),l=Math.round(t*r);ve.width!==f&&(ve.width=f),ve.height!==l&&(ve.height=l)}Qe=getComputedStyle(Ze[0].firstElementChild).display==="flex",ie=Ze.map((r,f)=>{let{top:l,height:u}=r.getBoundingClientRect(),c=r.querySelector(".chapter-art").getBoundingClientRect(),d=Qe?Math.min(c.width*1.245,c.height*1.08):Math.min(c.width*1.08,de*.93);return{top:l+scrollY,height:u,shape:Number(r.dataset.shape),x:(c.left+c.width*(Qe||f%2===0?.5:.45))/at,y:(c.top-l+c.height*.5)/de,scale:.82*d/Math.min(at,de)}}),lt=ie.every(r=>r.height<=de+2),lt||(ct=!1,Je.classList.remove("live-art"))}function Lo(){zt=!1;let e=window.scrollY,t=ie.length-1,r=ge(ie.findLastIndex(h=>h.top<=e),0,t-1),f=ie[r],l=ie[r+1],u=ge((e-f.top)/(l.top-f.top)),c=r+ +(u>=.5);qe!==c&&(qe=c,Ht.forEach((h,p)=>p===qe?h.setAttribute("aria-current","step"):h.removeAttribute("aria-current")),Yt.href=Ht[qe+1]?.hash??"#fields",Yt.lastElementChild.textContent=qe===t?"Research index":"Next result"),te(".masthead").classList.toggle("solid",e>ie[0].top-.14*de),Je.classList.toggle("in-frame",e>ie[0].top-de*.26),$t.select(e>ie[0].top-de*.5?ie[qe].shape:0);let d=Wt((u-.19)/.62),i=Math.sin(d*Math.PI),n=Se(f.x,l.x,d),a=Se(f.y,l.y,d),o=Se(f.scale,l.scale,d);Qe?(a=Se(a,.5,i),o=Se(o,.84,i)):(o*=1+.08*i,a-=.02*i),Vt.style.left=(n*100).toFixed(2)+"%",Vt.style.top=(a*100).toFixed(2)+"%",Qt={centerX:n,centerY:a,scale:o,progress:Se(f.shape,l.shape,u)/3};let s=!le&&Q&&lt;for(let[h,p]of ie.entries()){let y=(p.top-Math.min(e,ie[t].top))/de,m=Ze[h].querySelector(".chapter-copy"),w=s?Wt((Math.abs(y)-.09)/.29):0;m.style.setProperty("--fade",String(1-w)),m.classList.toggle("away",w>.97),m.style.setProperty("--rise",String(s?-de*ge(y,-.4,.4)*(Qe?.83:.68):0)+"px")}}function Mt(e){$e=0,St&&Po(),zt&&Lo();let t=ee.open,r=!document.hidden&&!Ce?.open&&!te(".search-panel").open&&(At&&scrollY>ie[0].top-de*.93||t),f=gt?ge((e-gt)/1e3,0,.065):0;if(gt=r&&!le?e:0,Q&&r&&(t||!le&&lt)){if(!t&&!Q.free()){$e=requestAnimationFrame(Mt);return}t||(Kt+=f);let l=1-Math.exp(-5.4*f);bt=Se(bt,_t,l),wt=Se(wt,Rt,l);let u=ut===null||le?1:ge((e-ut)/680),c=t?{...kt(ft,Ue,Ro,.11+.55*u),spinX:Fe,spinY:Ne,scale:.94*Xe}:{...Qt,time:Kt,pointerX:bt,pointerY:wt};Q.render(c),!ct&&!t&&(Je.classList.add("live-art"),ct=!0),(!t||u<1)&&($e=requestAnimationFrame(Mt))}}function ht(){(le||!Q)&&(Je.classList.remove("live-art"),ct=!1),$t.freeze(le),Tt.classList.toggle("paused",le),Tt.setAttribute("aria-label",le?"Play motion":"Pause motion"),Z(!0)}function Zt(){try{Q=Xt(ve)}catch{Q=null}ht()}ve.addEventListener("webglcontextlost",e=>{e.preventDefault(),Q=null,ht(),ee.open&&Be(ye)});ve.addEventListener("webglcontextrestored",()=>{Zt(),ee.open&&Be(ye)});Tt.addEventListener("click",()=>{le=!le,ht()});Et.addEventListener("change",()=>{le=Et.matches,ht()});function Pt(){Xe=1,Fe=Ne=0,xe&&(xe.style.transform=""),Z(!0)}function Be(e){ye=(e+Ie.length)%Ie.length,ft=Number(Ie[ye].dataset.shape),ee.querySelector("[data-number]").textContent=String(ye+1).padStart(2,"0"),Ie.forEach((t,r)=>{t.hidden=r!==ye}),ee.querySelector("[data-title]").textContent=Ie[ye].querySelector("h2").textContent,te(".inspector-tools").hidden=!Q,ce.tabIndex=Q?0:-1,Q?ce.setAttribute("aria-describedby","inspect-instructions"):ce.removeAttribute("aria-describedby"),xe?.remove(),xe=null,Q?ce.append(ve):(xe=new Image,xe.alt="",ce.append(xe)),Jt(),Pt()}function Jt(e=!1){let t=Ie[ye];Ue=Number(t.querySelector("input:checked").value);for(let r of t.querySelectorAll("[data-reading]"))r.hidden=Number(r.dataset.reading)!==Ue;ut=e&&ft===2&&Ue>0&&Ue<=3&&!le?performance.now():null,xe&&(xe.src=Ct(ft,Ue)),Z(!0)}ee.addEventListener("change",e=>{e.target.matches(".model-choices input")&&Jt(!0)});function eo(e){for(let t of Ie)t.querySelector("input").checked=!0;ee.showModal(),Be(e)}te(".inspect-model").addEventListener("click",()=>eo(Math.max(0,qe)));Ze.forEach((e,t)=>e.querySelector(".study-open").addEventListener("click",()=>eo(t)));ee.addEventListener("close",()=>{it.append(ve),xe?.remove(),me=xe=null,we.clear(),ut=null,Z(!0)});function dt(e){Xe=ge(Xe*e,.48,2.4),Z()}ee.querySelectorAll("[data-zoom]").forEach(e=>e.addEventListener("click",()=>dt(1.16**Number(e.dataset.zoom))));ee.querySelectorAll("[data-model]").forEach(e=>e.addEventListener("click",()=>Be(ye+Number(e.dataset.model))));ee.querySelector("[data-reset]").addEventListener("click",Pt);function Lt(){if(!we.size){me=null;return}let[e,t]=we.values();me={x:e.x,y:e.y,spinX:Fe,spinY:Ne,zoom:Xe,span:t?Math.hypot(e.x-t.x,e.y-t.y):0}}ce.addEventListener("pointerdown",e=>{!Q||e.button!==0||we.size===2||(ce.setPointerCapture(e.pointerId),we.set(e.pointerId,{x:e.clientX,y:e.clientY}),Lt())});ce.addEventListener("pointermove",e=>{if(!me||!we.has(e.pointerId))return;if(we.set(e.pointerId,{x:e.clientX,y:e.clientY}),we.size===2){let[r,f]=we.values();if(me.span<5){Lt();return}Xe=ge(me.zoom*Math.hypot(r.x-f.x,r.y-f.y)/me.span,.48,2.4),Z();return}let t=Math.PI/Math.max(100,Math.min(ce.clientWidth,ce.clientHeight));Ne=me.spinY+(e.clientX-me.x)*t,Fe=me.spinX+(e.clientY-me.y)*t,Z()});ce.addEventListener("lostpointercapture",e=>{we.delete(e.pointerId)&&Lt()});ce.addEventListener("wheel",e=>{!Q||e.ctrlKey||e.metaKey||ee.scrollHeight>ee.clientHeight||(e.preventDefault(),dt(Math.exp(-ge(e.deltaY,-150,150)*.0018)))},{passive:!1});ee.addEventListener("keydown",e=>{if(!(e.altKey||e.ctrlKey||e.metaKey||e.target.matches('input[type="radio"]'))){if(e.key==="ArrowLeft")Q?Ne-=.15:Be(ye-1);else if(e.key==="ArrowRight")Q?Ne+=.15:Be(ye+1);else if(e.key==="ArrowDown")Fe+=.15;else if(e.key==="ArrowUp")Fe-=.15;else if(e.key==="Home")Pt();else if(e.key==="+"||e.key==="=")dt(1.16);else if(e.key==="-")dt(1/1.16);else return;e.preventDefault(),Z()}});if(Ce){let e=Ce.querySelector("video");te(".play-film").addEventListener("click",t=>{if(!(t.ctrlKey||t.metaKey||t.shiftKey||!Ce.showModal)){if(t.preventDefault(),Ce.showModal(),!e.querySelector("source[src]")){e.poster=e.dataset.poster;for(let r of e.querySelectorAll("[data-src]"))r.src=r.dataset.src;e.load()}e.ended&&(e.currentTime=0),e.play().catch(()=>e.focus()),Z()}}),Ce.addEventListener("close",()=>{e.pause(),Z()})}te(".search-panel").addEventListener("close",()=>Z());var qo=new ResizeObserver(()=>Z(!0));for(let e of[it,ce,...Ze,...document.querySelectorAll(".chapter-art")])qo.observe(e);new IntersectionObserver(([e])=>{At=e.isIntersecting,Z()}).observe(Je);addEventListener("scroll",()=>Z(),{passive:!0});addEventListener("resize",()=>Z(!0));addEventListener("pageshow",()=>Z(!0));document.addEventListener("visibilitychange",()=>Z(!0));document.addEventListener("pointermove",e=>{le||e.pointerType==="touch"||ee.open||!At||(_t=ge(2*e.clientX/at-1,-1,1),Rt=ge(2*e.clientY/de-1,-1,1))},{passive:!0});document.addEventListener("pointerleave",()=>{_t=Rt=0});Zt();
