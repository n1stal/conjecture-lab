var{sin:y,cos:T,sqrt:vt,PI:pe,hypot:Ze,atan2:Qe,abs:gt,min:Fe,max:be}=Math,w=pe*2,W=42,Pe=t=>Math.min(1,Math.max(0,t));function Ie(t){return t=Pe(t),t*t*(3-2*t)}var yt=(t,e,l)=>t+(e-t)*l,p=(t,e)=>[t[0]*e,t[1]*e,t[2]*e],x=(t,e)=>[t[0]+e[0],t[1]+e[1],t[2]+e[2]],ee=(t,e)=>[t[0]-e[0],t[1]-e[1],t[2]-e[2]],Ee=(t,e,l)=>x(p(t,1-l),p(e,l));var N=(t,e)=>[t[1]*e[2]-t[2]*e[1],t[2]*e[0]-t[0]*e[2],t[0]*e[1]-t[1]*e[0]],U=t=>p(t,1/(Ze(...t)||1)),Ue=[0,0,1],xt=[0,1,0],J=(t,e,l=0)=>[e*T(t),e*y(t),l];function he(t){let e=U(N(gt(t[2])<.93?Ue:xt,t));return[e,N(t,e)]}function wt(t,e,l){let d=T(t),u=y(t),a=T(e),f=y(e),r=T(l),i=y(l);return[a*r,a*i,-f,u*f*r-d*i,u*f*i+d*r,u*a,d*f*r+u*i,d*f*i-u*r,d*a]}function bt(t){let e=new Float32Array((t+1)*W*12);function l(u,a,f,r,i,o=0,n=1,s=0){let c=(3*u*(t+1)+a)*4,m=(t+1)*4;e[c]=f[0],e[c+1]=f[1],e[c+2]=f[2],e[c+3]=n,e[c+m]=r[0],e[c+m+1]=r[1],e[c+m+2]=r[2],e[c+m+3]=o,e[c+2*m]=i[0],e[c+2*m+1]=i[1],e[c+2*m+2]=i[2],e[c+2*m+3]=s}function d(u,a,f,r,i=0){let o;for(let n=0;n<=t;n++){let s=n/t,c=a(s),m=U(ee(a(s+1e-4),a(s-1e-4)));o=o?U(N(N(m,o),m)):he(m)[0];let h=typeof f=="function"?f(s):f;l(u,n,c,p(o,h),p(N(m,o),h),r,1,i)}}return{data:e,steps:t,write:l,sweep:d}}function Et({steps:t,write:e}){let l=a=>[y(a)+2*y(2*a),T(a)-2*T(2*a),-1.1*y(3*a)],d=Array.from({length:72},(a,f)=>l(w*f/72)),u=1/3.7;for(let a=0;a<=t;a++){let f=w*a/t,r=l(f),i=U(ee(l(f+1e-4),l(f-1e-4))),o=U(N(Ue,i)),n=N(i,o),s=f+.58*y(3*f+.47)+.4,c=x(p(o,T(s)),p(n,y(s))),m=N(i,c),h=.792,g=.385;for(let v=0;v<W;v++){let b=v*w/W,E=x(r,x(p(c,h*T(b)),p(m,g*y(b)))),z=x(p(c,-h*y(b)),p(m,g*T(b))),L=U(N(z,i)),A=0,M=0;for(let F of d){let I=F[0]-E[0],P=F[1]-E[1],oe=F[2]-E[2],fe=I*L[0]+P*L[1]+oe*L[2],G=I*I+P*P+oe*oe;fe>0&&(A+=fe/(G*G));let H=-.74*I+.26*P+.62*oe;if(H>.6&&fe>0){let de=.27*H+.15;M=be(M,Pe((.59+de-vt(be(0,G-H*H)))/(2*de)))}}let D=(1-.62*M)/(1+A*1.12),k=v%21===2?1:v%21===3||v%21===1?-.79:.065;e(v,a,p(E,u),p(L,.063*u),p(z,.948*pe/W*u),k,D)}}}var At=[".+.--...-.","-.+......-","...+..-..-","-.....----","...-.-.-.-","..-..+..--","----.....-","..-.-.-..-","-...-..+.-","--..-.-.-+"];function Tt({sweep:t},e){let l=(u,a,f=.747)=>[f*T(a),u*.455,f*y(a)];for(let u of[-1,1]){for(let[a,f,r]of[[.747,.028,-.47],[.815,.007,.94],[.678,.006,.56]])e.arc(i=>l(u,i*w,a),f,r,128);for(let a=0;a<100;a++){let f=w*a/100,r=a%5===0?.767:.792;e.rod(l(u,f,r),l(u,f,.816),a%5===0?.0048:.0025,a%5===0?1:.18)}for(let a=0;a<10;a++){let f=w*a/10,r=l(u,f);e.bearing(r,[0,u,0],.065,!1)}}let d=0;At.forEach((u,a)=>[...u].forEach((f,r)=>{if(f===".")return;let i=l(1,w*a/10),o=l(-1,w*r/10),n=f==="+",s=p(x(i,o),.046);t(d++,c=>x(Ee(i,o,c),p(s,y(pe*c))),n?.0108:.0056,n?1:-.32,n?.66:0)}))}function zt(t,e){let l=new Map,d=new Map(e.map(u=>[u,new Set]));for(let u=0;d.size;u++){let a=new Map;for(let f of t){let[r,i]=f;if(r!==i)for(let o of[0,1]){let n=f[o],s=f[1-o];if(!d.has(n)||d.get(n).has(s))continue;if(u>=3)throw Error("Unexpected fourth round of transmissions");a.has(s)||a.set(s,new Set),a.get(s).add(n);let c=1<<u*2+o;l.set(f,(l.get(f)??0)|c)}}d=a}return l}function Lt({sweep:t},e){let l=o=>pe/2-.32-o*(w-.64)/19,d=Array.from({length:20},(o,n)=>J(l(n),.819,.118*y(4*l(n)))),u=[];for(let o=1;o<20;o++)u.push([o-1,o]);for(let o=0;o<4;o++){let n=5*o+2;d.push(J(l(n),.43,.22));for(let s=n-1;s<=n+1;s++)u.push([s,20+o])}let a=o=>o<20&&o%5===2;d.forEach((o,n)=>{let s=U([o[0]*.15,o[1]*.15,1]);e.bearing(o,s,a(n)?.084:.056,a(n))});let f=zt(u,[2,7,12,17]),r=u.concat(Array.from({length:W-u.length},(o,n)=>{let s=Math.floor((n+.5)*20/(W-u.length));return[s,s]})),i=([o,n])=>(w+Qe(d[o][1]+d[n][1],d[o][0]+d[n][0]))%w;r.sort((o,n)=>i(o)-i(n)),r.forEach((o,n)=>{let[s,c]=o;if(s===c){t(n,E=>x(d[s],[1e-4*E,0,0]),1e-4,0);return}let m=a(s)||a(c),h=3+f.get(o),g=d[s],v=d[c];t(n,E=>Ee(g,v,E),m?.012:.0095,m?1:.09,h);let b=U(ee(v,g));for(let E of[s,c]){let z=d[E],L=p(b,E===s?1:-1),A=a(E)?.071:.044;e.rod(x(z,p(L,A*.84)),x(z,p(L,A+.018)),.016,.12),e.rod(x(z,p(L,A+.017)),x(z,p(L,A+.022)),.0165,.96)}})}function St({sweep:t},e){let d=(r,i)=>{let o=1-(1-.771*i)**7.35,n=w*r,s=n+o*y(n),c=1+o*T(s),m=o*y(s);return J(Qe(m,c)/10,.813*Ze(c,m)**.1,.106-.312*i)},f=[];for(let r=0;r<=15;r++)for(let i=0;i<=86;i++){let o=r/15,n=i/86,s=ee(d(n+1e-4,be(o,.001)),d(n-1e-4,be(o,.001))),c=ee(d(n,o+1e-4),d(n,o-1e-4)),m=U(N(c,s));f.push([d(n,o),m,.64+.24*o,r%2===0?-.41:-.58])}for(let r=0;r<10;r++){let i=w*r/10,o=T(i),n=y(i),s=([h,g,v])=>[h*o-g*n,h*n+g*o,v],c=s(d(0,0));e.sphere(c,.029,1,.76);let m=0;e.grid(15,86,h=>{let[g,v,b,E]=f[m++];e.values.push(...s(g),b,...s(v),E,...c,-1-h)});for(let h=0;h<4;h++){let g=v=>s(d(v,[.16,.41,.69,1][h]));t(r*4+h,g,h===3?.0085:.0049,h===3?1:.08)}}t(40,r=>J(w*r,.812,-.206),.004,1),t(41,r=>J(w*r,.94,-.206),.006,.05);for(let r=0;r<100;r++){let i=w*r/100;e.rod(J(i,r%5===0?.91:.927,-.206),J(i,.94,-.206),r%5===0?.0038:.0021,r%10===0?1:.04)}}function Mt(){let t=[],e=[];function l(r,i,o){let n=t.length/12;for(let s=0;s<=r;s++)for(let c=0;c<=i;c++)if(o(s/r,c/i),s<r&&c<i){let m=n+s*(i+1)+c,h=m+i+1;e.push(m,h,m+1,h,h+1,m+1)}}function d(r,i,o,n=0,s=Ue,c=i,m=r){let[h,g]=he(s);l(16,8,(v,b)=>{let E=v*w,z=(b-.5)*pe,L=x(p(h,T(E)),p(g,y(E))),A=U(x(p(L,c*T(z)),p(s,i*y(z)))),M=x(r,x(p(L,i*T(z)),p(s,c*y(z))));t.push(...M,.94,...A,o,...m,n)})}function u(r,i,o,n){let[s,c]=he(U(ee(i,r))),m=Ee(r,i,.5);l(1,6,(h,g)=>{let v=x(p(s,T(w*g)),p(c,y(w*g))),b=x(Ee(r,i,h),p(v,o));t.push(...b,.92,...v,n,...m,0)})}function a(r,i,o,n){let[s,c]=he(i),m=h=>x(r,p(i,o*h));d(r,o,n?.94:-.48,0,i,o*.775);for(let h of[-1,1]){let g=m(h*.605);f(v=>x(g,x(p(s,o*.637*T(v*w)),p(c,o*.637*y(v*w)))),o*.081,n?1:.14,20,0,r),d(m(h*.755),o*.486,n?1:-.81,n?2:0,i,.138*o,r)}}function f(r,i,o,n=112,s=0,c){l(n,6,(m,h)=>{let g=h*w,v=r(m),b=U(ee(r(m+1e-4),r(m-1e-4))),[E,z]=he(b),L=x(p(E,T(g)),p(z,y(g)));t.push(...x(v,p(L,i)),1,...L,o,...c||v,s)})}return{values:t,indices:e,sphere:d,arc:f,rod:u,bearing:a,grid:l}}var Je=`
precision highp float;
uniform mat3 turn;
uniform vec2 size, center;
uniform float time;
out vec3 local, nrm;
out vec4 alloy;
void project(vec3 position, vec3 norm, vec4 spec){
  local = turn * position;
  nrm = turn * norm;
  alloy = spec;
  float w = 1. - local.z*.175;
  gl_Position = vec4(center*w+local.xy*size, -.46*local.z, w);
}
`,Rt=`#version 300 es
${Je}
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
  if (fluting>.001) {
    vec2 s=sign(section);
    section=mix(section,s*pow(abs(section),vec2(.45)),fluting);
    face=mix(face,s*pow(abs(face),vec2(2.4)),fluting);
  }
  vec3 norm=a.xyz*face.x/max(1e-10,dot(a.xyz,a.xyz))+
            b.xyz*face.y/max(1e-10,dot(b.xyz,b.xyz));
  norm=normalize(norm+vec3(0.,0.,1e-8));
  float groove = mix(1.,.26+.74*smoothstep(-.04,.92,face.x),fluting);

  project(p.xyz+a.xyz*section.x+b.xyz*section.y,norm,vec4(a.w,p.w*groove,b.w,t));
}
`,qt=`#version 300 es
${Je}
layout(location=0) in vec4 position;
layout(location=1) in vec4 normal;
layout(location=2) in vec4 origin;
uniform float assembly;
void main(){
  project(mix(origin.xyz,position.xyz,assembly),normal.xyz,vec4(normal.w,position.w,origin.w,0.));
}
`,_t=`#version 300 es
precision highp float;
in vec3 local, nrm;
in vec4 alloy;
out vec4 color;
uniform float time;
float line(float d,float w){
  float blur = min(.7,abs(dFdx(d))+abs(dFdy(d)));
  float width2 = w*w+.12*blur*blur;
  return w*inversesqrt(width2)*exp(-d*d/width2);
}
float noise(vec2 p) {
  vec3 q=fract(p.xyx*vec3(.1031,.1030,.0973));
  q+=dot(q,q.yzx+33.33);
  return fract((q.x+q.y)*q.z);
}
vec3 environment(vec3 r) {
  vec3 c = vec3(.004,.005,.006) + vec3(.019,.024,.033)*smoothstep(-.98,.97,r.y);
  float key=r.x*.71+r.y*.52-r.z*.475;
  float win=r.y*.92-r.x*.38;
  float side=r.y*.23+r.x*.97;
  c+=vec3(.94,.96,1.)*(line(key+.36,.37)*.63+line(key+.1,.061)*1.65)*smoothstep(-.4,.51,win);
  c+=vec3(1.,.956,.892)*(line(win-.79,.125)*1.24+line(win-.625,.035)*1.65);
  c+=vec3(.72,.86,1.)*(line(side+.85,.065)*.98+line(side+.723,.025)*.58);
  c+=vec3(1.,.59,.23)*(line(side-.86,.122)*2.2+line(side-.71,.035))*smoothstep(-.1,.5,-r.z);
  c+=vec3(1.,.89,.71)*(.028+line(win+.74,.045)*.55)*smoothstep(.3,.96,-r.y);
  c+=vec3(1.,.96,.89)*line(win-.02,.038)*smoothstep(.5,.8,r.z)*.24;
  return c;
}
void main(){
  vec3 normal=normalize(nrm);
  vec3 view=normalize(vec3(0.,0.,5.7143)-local);
  vec3 reflected=reflect(-view,normal);
  float facing=abs(dot(view,normal));
  float fresnel=pow(max(0.,1.-facing),3.);
  vec3 metal=mix(vec3(.80,.83,.88),vec3(1.0,.455,.12),max(0.,alloy.x));
  metal*=1.+min(0.,alloy.x);
  float ao=clamp(alloy.y,.0,1.);
  vec3 surface=environment(reflected)*mix(metal,vec3(1.),fresnel*.87);
  float key=clamp(dot(normal,normalize(vec3(-.6,.9,.28))),0.,1.);
  surface+=metal*(.012+key*.106);
  surface+=vec3(1.,.922,.83)*fresnel*.38;
  surface*=ao*ao*.7+.30*ao;
  surface*=.60+.49*smoothstep(-1.,1.,-.53*local.x+.62*local.y+.58*local.z);
  if(alloy.z<-.5) {
    float bands = (-alloy.z-1.)*39.;
    float groove = smoothstep(.5,.96,cos(bands*6.2831853));
    surface*=1.-.83*groove*(1.-smoothstep(.2,.8,fwidth(bands)));
    surface+=vec3(.035,.032,.029)*pow(.5+.5*cos(bands*6.2831853-1.63),5.);
  } else if(alloy.z>2.5) {
    float phase=mod(time*.82+.32,4.35);
    int flags = (int(alloy.z+.5)-3) >> (int(phase)*2);
    float stepTime=fract(phase);
    float delta=1.;
    if((flags & 1)!=0) delta=abs(alloy.w-stepTime);
    if((flags & 2)!=0) delta=min(delta,abs(1.-alloy.w-stepTime));
    surface+=vec3(3.2,1.32,.42)*exp(-delta*delta*118.);
  } else if(alloy.z>.01) {
    float energy=sin(5.*local.y-time*1.35);
    surface+=vec3(1.,.28,.045)*alloy.z*(.16+.31*energy*energy);
  }
  float grain=noise(gl_FragCoord.xy)-.5;
  surface*=1.+grain*.11;
  vec3 mapped=clamp((surface*(2.51*surface+.03))/(surface*(2.43*surface+.59)+.14),0.,1.);
  color=vec4(pow(mapped,vec3(.4545))+grain*.018,1.);
}
`;function et(t){let e=t.getContext("webgl2",{alpha:!0,antialias:!0,depth:!0,premultipliedAlpha:!0,powerPreference:"low-power"});if(!e)return null;let l=[],d=!1;function u(){if(!d){d=!0;for(let o of l.reverse())o()}}function a(o){let n=e["create"+o]();if(!n)throw Error("Unable to allocate "+o);return l.push(()=>e["delete"+o](n)),n}function f(o){let n=a("Program");for(let[c,m]of[[e.VERTEX_SHADER,o],[e.FRAGMENT_SHADER,_t]]){let h=e.createShader(c);if(e.shaderSource(h,m),e.compileShader(h),e.attachShader(n,h),e.deleteShader(h),!e.getShaderParameter(h,e.COMPILE_STATUS))throw Error(e.getShaderInfoLog(h))}if(e.linkProgram(n),!e.getProgramParameter(n,e.LINK_STATUS))throw Error(e.getProgramInfoLog(n));let s={id:n};for(let c=0;c<e.getProgramParameter(n,e.ACTIVE_UNIFORMS);c++){let{name:m}=e.getActiveUniform(n,c);s[m]=e.getUniformLocation(n,m)}return s}function r(o,n){e.bindBuffer(o,a("Buffer")),e.bufferData(o,n,e.STATIC_DRAW)}function i(){let o=a("VertexArray");return e.bindVertexArray(o),o}try{let E=function(A){if(b[A])return b[A];let M=v[A],D=bt(s),k=Mt();M(D,k);let F=a("Texture");e.bindTexture(e.TEXTURE_2D,F),e.texImage2D(e.TEXTURE_2D,0,e.RGBA32F,s+1,W*3,0,e.RGBA,e.FLOAT,D.data),e.texParameteri(e.TEXTURE_2D,e.TEXTURE_MIN_FILTER,e.NEAREST),e.texParameteri(e.TEXTURE_2D,e.TEXTURE_MAG_FILTER,e.NEAREST);let I=i();r(e.ARRAY_BUFFER,new Float32Array(k.values));for(let P=0;P<3;P++)e.enableVertexAttribArray(P),e.vertexAttribPointer(P,4,e.FLOAT,!1,48,16*P);return r(e.ELEMENT_ARRAY_BUFFER,new Uint32Array(k.indices)),b[A]={map:F,joints:I,count:k.indices.length}},L=function({progress:A=0,time:M=0,pointerX:D=0,pointerY:k=0,spinX:F=0,spinY:I=0,centerX:P=.5,centerY:oe=.5,scale:fe=.82}={}){if(d||e.isContextLost())return;let G=e.drawingBufferWidth,H=e.drawingBufferHeight;if(!(G&&H))return;let de=Pe(A)*3,ne=Fe(2,Math.floor(de)),ue=de-ne,me=ue<.5?ne:ne+1,xe=E(me),Oe=2*Fe(ue,1-ue),Y=Ie((Oe-.23)/.714),ke=Ie((ue-.045)/.91),we=4*ke*(1-ke),[at,lt,ft]=z[ne].map((Q,pt)=>yt(Q,z[ne+1][pt],ke)),dt=wt(at+F+k*.16+.083*y(M*.27)+we*.19,lt+I+D*.24+.149*y(M*.185)+we*.47,ft+.058*y(M*.134)-we*.33),Ge=Fe(G,H)*fe*(1+.095*we+.15*Y*(1-Y)*4),We=Q=>{e.useProgram(Q.id),e.uniformMatrix3fv(Q.turn,!1,dt),e.uniform2f(Q.center,P*2-1,1-oe*2),e.uniform2f(Q.size,Ge/G,Ge/H),e.uniform1f(Q.time,M)};e.viewport(0,0,G,H),e.clear(e.COLOR_BUFFER_BIT|e.DEPTH_BUFFER_BIT),We(o),e.bindVertexArray(m),e.activeTexture(e.TEXTURE0),e.bindTexture(e.TEXTURE_2D,xe.map),e.uniform1f(o.unfold,Y),e.uniform1f(o.bridge,ne),e.uniform1f(o.scroll,ue),e.uniform1f(o.fluting,me===0?1-Y:0);let ut=Y?me===0&&Y<.78?0:me===3&&Y<.65?3:4:me,[mt,ht]=h[ut];(Y<.005||Y>.995)&&e.enable(e.CULL_FACE),e.drawElementsInstanced(e.TRIANGLES,mt,e.UNSIGNED_SHORT,ht,W),e.disable(e.CULL_FACE);let $e=1-Ie((Oe-.142)/.21);$e>.005&&xe.count&&(We(n),e.uniform1f(n.assembly,$e),e.bindVertexArray(xe.joints),e.drawElements(e.TRIANGLES,xe.count,e.UNSIGNED_INT,0)),e.bindVertexArray(null)},o=f(Rt),n=f(qt),s=168,c=8,m=i(),h=[],g=[];for(let A of[1,12,s,2,4]){let M=g.length*2;for(let D=0;D<s;D+=A)for(let k=0;k<c;k++){let F=D*c+k,I=D*c+(k+1)%c;g.push(F,I,F+c*A,I,I+c*A,F+c*A)}h.push([g.length-M/2,M])}r(e.ELEMENT_ARRAY_BUFFER,new Uint16Array(g));let v=[Et,Tt,Lt,St],b=[];e.useProgram(o.id),e.uniform1i(o.shape,0),e.uniform1i(o.sides,c),e.uniform1f(o.intervals,s),e.enable(e.DEPTH_TEST),e.depthFunc(e.LEQUAL),e.clearColor(0,0,0,0);let z=[[-.15,.095,-.47],[-.52,.38,-.37],[-.4,.26,-.27],[-.42,-.22,.28]];return{render:L,dispose:u}}catch(o){throw u(),o}}var q=t=>document.querySelector(t),qe=q(".exhibition"),Te=q(".stage"),tt=q(".studio-light"),C=q(".sculpture"),ce=Array.from(document.querySelectorAll(".chapter")),ze=Array.from(document.querySelectorAll(".chapter-nav a")),ve=q(".motion-control"),ot=q(".scroll-hint"),je=matchMedia("(prefers-reduced-motion: reduce)"),re=q(".film"),_=q(".inspector"),X=q(".inspect-target"),O=(t,e=0,l=1)=>Math.min(l,Math.max(e,t)),te=(t,e,l)=>t+(e-t)*l;function nt(t){return t=O(t),t*t*(3-2*t)}var S,Le=!1,Xe=!0,B=je.matches,Se=0,De=0,rt=0,Be=!0,He=!0,$=[],Ae,V,se=-1,ge=!1,ye=!0,Ce=0,Ne=0,Ye=0,Ve=0,st={},j=0,ie=0,ae=0,Me=1,Z,K;function R(t=!1){t&&(He=!0),Be=!0,!Se&&!document.hidden&&(Se=requestAnimationFrame(ct))}function kt(){He=!1,Ae=Te.clientWidth,V=Te.clientHeight;let t=C.clientWidth,e=C.clientHeight;if(t&&e&&S){let l=Math.min(devicePixelRatio,2,Math.sqrt(17e5/(t*e))),d=Math.round(t*l),u=Math.round(e*l);C.width!==d&&(C.width=d),C.height!==u&&(C.height=u)}ge=getComputedStyle(ce[0].firstElementChild).display==="flex",$=ce.map((l,d)=>{let{top:u,height:a}=l.getBoundingClientRect(),f=l.querySelector(".chapter-art").getBoundingClientRect(),r=ge?Math.min(f.width*1.245,f.height*1.08):Math.min(f.width*(d===0?1.22:1.08),V*.93);return{top:u+scrollY,height:a,x:(f.left+f.width*(ge||d%2===0?.5:.45))/Ae,y:(f.top-u+f.height*.5)/V,scale:.82*r/Math.min(Ae,V)}}),ye=$.every(l=>l.height<=V+2),ye||(Le=!1,qe.classList.remove("live-art")),ve.hidden=!S||!ye}function Ft(){Be=!1;let t=window.scrollY,e=$.length-1,l=O($.findLastIndex(m=>m.top<=t),0,e-1),d=$[l],u=$[l+1],a=O((t-d.top)/(u.top-d.top)),f=l+ +(a>=.5);se!==f&&(se=f,ze.forEach((m,h)=>h===se?m.setAttribute("aria-current","step"):m.removeAttribute("aria-current")),ot.href=ze[se+1]?.hash??"#fields",ot.lastElementChild.textContent=["Scroll to explore","Next discovery","Next discovery","Research index"][se]),q(".masthead").classList.toggle("solid",t>V*.12);let r=nt((a-.19)/.62),i=Math.sin(r*Math.PI),o=te(d.x,u.x,r),n=te(d.y,u.y,r),s=te(d.scale,u.scale,r);ge?(n=te(n,.5,i),s=te(s,.84,i)):(s*=1+.08*i,n-=.02*i),tt.style.left=(o*100).toFixed(2)+"%",tt.style.top=(n*100).toFixed(2)+"%",st={centerX:o,centerY:n,scale:s,progress:(l+a)/e};let c=!B&&S&&ye;for(let[m,h]of $.entries()){let g=(h.top-Math.min(t,$[e].top))/V,v=ce[m].querySelector(".chapter-copy"),b=c?nt((Math.abs(g)-.09)/.29):0;v.style.setProperty("--fade",String(1-b)),v.classList.toggle("away",b>.97),v.style.setProperty("--rise",String(c?-V*O(g,-.4,.4)*(ge?.83:.68):0)+"px")}}function ct(t){Se=0,He&&kt(),Be&&Ft();let e=_.open,l=!document.hidden&&!re?.open&&!q(".search-panel").open&&(Xe||e),d=De?O((t-De)/1e3,0,.065):0;if(De=l&&!B?t:0,S&&l&&(e||!B&&ye)){e||(rt+=d);let u=1-Math.exp(-5.4*d);Ce=te(Ce,Ye,u),Ne=te(Ne,Ve,u);let a=e?{progress:j/(ce.length-1),time:0,spinX:ie,spinY:ae,scale:.88*Me}:{...st,time:rt,pointerX:Ce,pointerY:Ne};S.render(a),!Le&&!e&&(qe.classList.add("live-art"),Le=!0),e||(Se=requestAnimationFrame(ct))}}function _e(){(B||!S)&&(qe.classList.remove("live-art"),Le=!1),ve.hidden=!S,ve.classList.toggle("paused",B),ve.setAttribute("aria-label",B?"Play motion":"Pause motion"),R(!0)}function it(){try{S=et(C)}catch{S=null}_e()}C.addEventListener("webglcontextlost",t=>{t.preventDefault(),S=null,_e(),_.open&&le(j)});C.addEventListener("webglcontextrestored",()=>{it(),_.open&&le(j)});ve.addEventListener("click",()=>{B=!B,_e()});je.addEventListener("change",()=>{B=je.matches,_e()});function Ke(){Me=1,ie=ae=0,K&&(K.style.transform=""),R(!0)}function le(t){j=(t+ze.length)%ze.length,_.querySelector("[data-number]").textContent=String(j+1).padStart(2,"0"),_.querySelectorAll(".model-text").forEach((e,l)=>{e.hidden=l!==j}),q(".inspector-tools").hidden=!S,K?.remove(),K=null,S?X.append(C):(K=ce[j].querySelector("img").cloneNode(),K.loading="eager",X.append(K)),Ke()}q(".inspect-model").addEventListener("click",()=>{_.showModal(),le(Math.max(0,se))});_.addEventListener("close",()=>{Te.append(C),K?.remove(),Z=K=null,R(!0)});function Re(t){Me=O(Me*t,.48,2.4),R()}_.querySelectorAll("[data-zoom]").forEach(t=>t.addEventListener("click",()=>Re(1.16**Number(t.dataset.zoom))));_.querySelectorAll("[data-model]").forEach(t=>t.addEventListener("click",()=>le(j+Number(t.dataset.model))));_.querySelector("[data-reset]").addEventListener("click",Ke);X.addEventListener("pointerdown",t=>{!S||!t.isPrimary||t.button!==0||(X.setPointerCapture(t.pointerId),Z=[t.clientX,t.clientY,ie,ae])});X.addEventListener("pointermove",t=>{if(!Z||!t.isPrimary)return;let e=Math.PI/Math.max(100,Math.min(X.clientWidth,X.clientHeight));ae=Z[3]+(t.clientX-Z[0])*e,ie=Z[2]+(t.clientY-Z[1])*e,R()});X.addEventListener("lostpointercapture",()=>{Z=null});X.addEventListener("wheel",t=>{!S||t.ctrlKey||t.metaKey||_.scrollHeight>_.clientHeight||(t.preventDefault(),Re(Math.exp(-O(t.deltaY,-150,150)*.0018)))},{passive:!1});_.addEventListener("keydown",t=>{if(!(t.altKey||t.ctrlKey||t.metaKey)){if(t.key==="ArrowLeft")S?ae-=.15:le(j-1);else if(t.key==="ArrowRight")S?ae+=.15:le(j+1);else if(t.key==="ArrowDown")ie+=.15;else if(t.key==="ArrowUp")ie-=.15;else if(t.key==="Home")Ke();else if(t.key==="+"||t.key==="=")Re(1.16);else if(t.key==="-")Re(1/1.16);else return;t.preventDefault(),R()}});if(re){let t=re.querySelector("video");q(".play-film").addEventListener("click",e=>{e.ctrlKey||e.metaKey||e.shiftKey||!re.showModal||(e.preventDefault(),re.showModal(),t.ended&&(t.currentTime=0),t.play().catch(()=>t.focus()),R())}),re.addEventListener("close",()=>{t.pause(),R()})}q(".search-panel").addEventListener("close",()=>R());var It=new ResizeObserver(()=>R(!0));for(let t of[Te,X,...ce,...document.querySelectorAll(".chapter-art")])It.observe(t);new IntersectionObserver(([t])=>{Xe=t.isIntersecting,R()}).observe(qe);addEventListener("scroll",()=>R(),{passive:!0});addEventListener("resize",()=>R(!0));addEventListener("pageshow",()=>R(!0));document.addEventListener("visibilitychange",()=>R(!0));document.addEventListener("pointermove",t=>{B||t.pointerType==="touch"||_.open||!Xe||(Ye=O(2*t.clientX/Ae-1,-1,1),Ve=O(2*t.clientY/V-1,-1,1))},{passive:!0});document.addEventListener("pointerleave",()=>{Ye=Ve=0});it();
