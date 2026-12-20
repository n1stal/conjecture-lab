var{sin:N,cos:$,sqrt:Vt,PI:Ge,hypot:Rt,atan2:Pt,abs:Ht,min:lt,max:$e}=Math,G=Ge*2,Me=42,ut=e=>Math.min(1,Math.max(0,e));function ft(e){return e=ut(e),e*e*(3-2*e)}var Wt=(e,t,r)=>e+(t-e)*r,R=(e,t)=>[e[0]*t,e[1]*t,e[2]*t],O=(e,t)=>[e[0]+t[0],e[1]+t[1],e[2]+t[2]],ze=(e,t)=>[e[0]-t[0],e[1]-t[1],e[2]-t[2]],Qe=(e,t,r)=>O(R(e,1-r),R(t,r));var he=(e,t)=>[e[1]*t[2]-e[2]*t[1],e[2]*t[0]-e[0]*t[2],e[0]*t[1]-e[1]*t[0]],ae=e=>R(e,1/(Rt(...e)||1)),dt=[0,0,1],Yt=[0,1,0],Pe=(e,t,r=0)=>[t*$(e),t*N(e),r];function Oe(e){let t=ae(he(Ht(e[2])<.93?dt:Yt,e));return[t,he(e,t)]}function Kt(e,t,r){let f=$(e),l=N(e),u=$(t),c=N(t),i=$(r),d=N(r);return[u*i,u*d,-c,l*c*i-f*d,l*c*d+f*i,l*u,f*c*i+l*d,f*c*d-l*i,f*u]}function $t(e){let t=new Float32Array((e+1)*Me*12);function r(l,u,c,i,d,o=0,a=1,n=0){let s=(3*l*(e+1)+u)*4,m=(e+1)*4;t[s]=c[0],t[s+1]=c[1],t[s+2]=c[2],t[s+3]=a,t[s+m]=i[0],t[s+m+1]=i[1],t[s+m+2]=i[2],t[s+m+3]=o,t[s+2*m]=d[0],t[s+2*m+1]=d[1],t[s+2*m+2]=d[2],t[s+2*m+3]=n}function f(l,u,c,i,d=0){let o;for(let a=0;a<=e;a++){let n=a/e,s=u(n),m=ae(ze(u(n+1e-4),u(n-1e-4)));o=o?ae(he(he(m,o),m)):Oe(m)[0];let h=typeof c=="function"?c(n):c;r(l,a,s,R(o,h),R(he(m,o),h),i,1,d)}}return{data:t,steps:e,write:r,sweep:f}}function Qt({steps:e,write:t}){let r=u=>[N(u)+2*N(2*u),$(u)-2*$(2*u),-1.1*N(3*u)],f=Array.from({length:72},(u,c)=>r(G*c/72)),l=1/3.7;for(let u=0;u<=e;u++){let c=G*u/e,i=r(c),d=ae(ze(r(c+1e-4),r(c-1e-4))),o=ae(he(dt,d)),a=he(d,o),n=c+.58*N(3*c+.47)+.4,s=O(R(o,$(n)),R(a,N(n))),m=he(d,s),h=.792,g=.385;for(let p=0;p<Me;p++){let M=p*G/Me,w=O(i,O(R(s,h*$(M)),R(m,g*N(M)))),b=O(R(s,-h*N(M)),R(m,g*$(M))),S=ae(he(b,d)),F=0,D=0;for(let C of f){let P=C[0]-w[0],X=C[1]-w[1],B=C[2]-w[2],j=P*S[0]+X*S[1]+B*S[2],Q=P*P+X*X+B*B;j>0&&(F+=j/(Q*Q));let V=-.74*P+.26*X+.62*B;if(V>.6&&j>0){let H=.27*V+.15;D=$e(D,ut((.59+H-Vt($e(0,Q-V*V)))/(2*H)))}}let z=(1-.62*D)/(1+F*1.12),q=p%21===2?1:p%21===3||p%21===1?-.79:.065;t(p,u,R(w,l),R(S,.063*l),R(b,.948*Ge/Me*l),q,z)}}}var Zt=[".+.--...-.","-.+......-","...+..-..-","-.....----","...-.-.-.-","..-..+..--","----.....-","..-.-.-..-","-...-..+.-","--..-.-.-+"];function Jt({sweep:e},t){let r=(l,u,c=.747)=>[c*$(u),l*.455,c*N(u)];for(let l of[-1,1]){for(let[u,c,i]of[[.747,.028,-.47],[.815,.007,.94],[.678,.006,.56]])t.arc(d=>r(l,d*G,u),c,i,128);for(let u=0;u<100;u++){let c=G*u/100,i=u%5===0?.767:.792;t.rod(r(l,c,i),r(l,c,.816),u%5===0?.0048:.0025,u%5===0?1:.18)}for(let u=0;u<10;u++){let c=G*u/10,i=r(l,c);t.bearing(i,[0,l,0],.065,!1)}}let f=0;Zt.forEach((l,u)=>[...l].forEach((c,i)=>{if(c===".")return;let d=r(1,G*u/10),o=r(-1,G*i/10),a=c==="+",n=R(O(d,o),.046);e(f++,s=>O(Qe(d,o,s),R(n,N(Ge*s))),a?.0108:.0056,a?1:-.32,a?.66:0)}))}function eo(e,t){let r=new Map,f=new Map(t.map(l=>[l,new Set]));for(let l=0;f.size;l++){let u=new Map;for(let c of e){let[i,d]=c;if(i!==d)for(let o of[0,1]){let a=c[o],n=c[1-o];if(!f.has(a)||f.get(a).has(n))continue;if(l>=3)throw Error("Unexpected fourth round of transmissions");u.has(n)||u.set(n,new Set),u.get(n).add(a);let s=1<<l*2+o;r.set(c,(r.get(c)??0)|s)}}f=u}return r}function to({sweep:e},t){let r=o=>Ge/2-.32-o*(G-.64)/19,f=Array.from({length:20},(o,a)=>Pe(r(a),.819,.118*N(4*r(a)))),l=[];for(let o=1;o<20;o++)l.push([o-1,o]);for(let o=0;o<4;o++){let a=5*o+2;f.push(Pe(r(a),.43,.22));for(let n=a-1;n<=a+1;n++)l.push([n,20+o])}let u=o=>o<20&&o%5===2;f.forEach((o,a)=>{let n=ae([o[0]*.15,o[1]*.15,1]);t.bearing(o,n,u(a)?.084:.056,u(a))});let c=eo(l,[2,7,12,17]),i=l.concat(Array.from({length:Me-l.length},(o,a)=>{let n=Math.floor((a+.5)*20/(Me-l.length));return[n,n]})),d=([o,a])=>(G+Pt(f[o][1]+f[a][1],f[o][0]+f[a][0]))%G;i.sort((o,a)=>d(o)-d(a)),i.forEach((o,a)=>{let[n,s]=o;if(n===s){e(a,w=>O(f[n],[1e-4*w,0,0]),1e-4,0);return}let m=u(n)||u(s),h=3+c.get(o),g=f[n],p=f[s];e(a,w=>Qe(g,p,w),m?.012:.0095,m?1:.09,h);let M=ae(ze(p,g));for(let w of[n,s]){let b=f[w],S=R(M,w===n?1:-1),F=u(w)?.071:.044;t.rod(O(b,R(S,F*.84)),O(b,R(S,F+.018)),.016,.12),t.rod(O(b,R(S,F+.017)),O(b,R(S,F+.022)),.0165,.96)}})}function oo({sweep:e},t){let f=(i,d)=>{let o=1-(1-.771*d)**7.35,a=G*i,n=a+o*N(a),s=1+o*$(n),m=o*N(n);return Pe(Pt(m,s)/10,.813*Rt(s,m)**.1,.106-.312*d)},c=[];for(let i=0;i<=15;i++)for(let d=0;d<=86;d++){let o=i/15,a=d/86,n=ze(f(a+1e-4,$e(o,.001)),f(a-1e-4,$e(o,.001))),s=ze(f(a,o+1e-4),f(a,o-1e-4)),m=ae(he(s,n));c.push([f(a,o),m,.64+.24*o,i%2===0?-.41:-.58])}for(let i=0;i<10;i++){let d=G*i/10,o=$(d),a=N(d),n=([h,g,p])=>[h*o-g*a,h*a+g*o,p],s=n(f(0,0));t.sphere(s,.029,1,.76);let m=0;t.grid(15,86,h=>{let[g,p,M,w]=c[m++];t.values.push(...n(g),M,...n(p),w,...s,-1-h)});for(let h=0;h<4;h++){let g=p=>n(f(p,[.16,.41,.69,1][h]));e(i*4+h,g,h===3?.0085:.0049,h===3?1:.08)}}e(40,i=>Pe(G*i,.812,-.206),.004,1),e(41,i=>Pe(G*i,.94,-.206),.006,.05);for(let i=0;i<100;i++){let d=G*i/100;t.rod(Pe(d,i%5===0?.91:.927,-.206),Pe(d,.94,-.206),i%5===0?.0038:.0021,i%10===0?1:.04)}}function no(){let e=[],t=[];function r(i,d,o){let a=e.length/12;for(let n=0;n<=i;n++)for(let s=0;s<=d;s++)if(o(n/i,s/d),n<i&&s<d){let m=a+n*(d+1)+s,h=m+d+1;t.push(m,h,m+1,h,h+1,m+1)}}function f(i,d,o,a=0,n=dt,s=d,m=i){let[h,g]=Oe(n);r(16,8,(p,M)=>{let w=p*G,b=(M-.5)*Ge,S=O(R(h,$(w)),R(g,N(w))),F=ae(O(R(S,s*$(b)),R(n,d*N(b)))),D=O(i,O(R(S,d*$(b)),R(n,s*N(b))));e.push(...D,.94,...F,o,...m,a)})}function l(i,d,o,a){let[n,s]=Oe(ae(ze(d,i))),m=Qe(i,d,.5);r(1,6,(h,g)=>{let p=O(R(n,$(G*g)),R(s,N(G*g))),M=O(Qe(i,d,h),R(p,o));e.push(...M,.92,...p,a,...m,0)})}function u(i,d,o,a){let[n,s]=Oe(d),m=h=>O(i,R(d,o*h));f(i,o,a?.94:-.48,0,d,o*.775);for(let h of[-1,1]){let g=m(h*.605);c(p=>O(g,O(R(n,o*.637*$(p*G)),R(s,o*.637*N(p*G)))),o*.081,a?1:.14,20,0,i),f(m(h*.755),o*.486,a?1:-.81,a?2:0,d,.138*o,i)}}function c(i,d,o,a=112,n=0,s){r(a,6,(m,h)=>{let g=h*G,p=i(m),M=ae(ze(i(m+1e-4),i(m-1e-4))),[w,b]=Oe(M),S=O(R(w,$(g)),R(b,N(g)));e.push(...O(p,R(S,d)),1,...S,o,...s||p,n)})}return{values:e,indices:t,sphere:f,arc:c,rod:l,bearing:u,grid:r}}var zt=`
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
`,ro=`#version 300 es
${zt}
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
`,so=`#version 300 es
${zt}
layout(location=0) in vec4 position;
layout(location=1) in vec4 normal;
layout(location=2) in vec4 origin;
uniform float assembly;
void main(){
  project(mix(origin.xyz,position.xyz,assembly),normal.xyz,vec4(normal.w,position.w,origin.w,0.));
}
`,ao=`#version 300 es
precision highp float;
in vec3 local, nrm;
in vec4 alloy;
out vec4 color;
uniform float time;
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
    // Radial hatching on the lofted sections above each root.
    float bands = (-alloy.z-1.)*47.;
    float wave = .5+.5*cos(bands*6.2831853);
    float groove=smoothstep(.37,.95,wave)*(1.-smoothstep(.2,.8,fwidth(bands)));
    vec3 cyanotype=mix(vec3(.17,.335,.586),vec3(.87,.899,.91),.22+.79*value);
    surface=mix(cyanotype,indigo*.8,.18+.47*groove);
  } else if(alloy.z>2.5) {
    float phase=mod(time*.82+.32,4.35);
    int flags = (int(alloy.z+.5)-3) >> (int(phase)*2);
    float stepTime=fract(phase);
    float delta=1.;
    if((flags & 1)!=0) delta=abs(alloy.w-stepTime);
    if((flags & 2)!=0) delta=min(delta,abs(1.-alloy.w-stepTime));
    surface=mix(surface,vec3(1.,.75,.15),exp(-delta*delta*118.));
  } else if(alloy.z>.01) {
    float energy=sin(5.*local.y-time*1.35);
    surface+=vec3(.21,.125,.043)*alloy.z*(.32+.34*energy*energy);
  }
  surface*=.83+.17*smoothstep(.05,.4,facing);
  color=vec4(clamp(surface+tooth*.074,0.,1.),1.);
}
`;function Lt(e){let t=e.getContext("webgl2",{alpha:!0,antialias:!0,depth:!0,premultipliedAlpha:!0,powerPreference:"low-power"});if(!t)return null;let r=[],f=!1,l=null;function u(){return l?t.clientWaitSync(l,0,0)===t.TIMEOUT_EXPIRED?!1:(t.deleteSync(l),l=null,!0):!0}function c(){if(!f){f=!0,l&&t.deleteSync(l);for(let n of r.reverse())n()}}function i(n){let s=t["create"+n]();if(!s)throw Error("Unable to allocate "+n);return r.push(()=>t["delete"+n](s)),s}function d(n){let s=i("Program");for(let[h,g]of[[t.VERTEX_SHADER,n],[t.FRAGMENT_SHADER,ao]]){let p=t.createShader(h);if(t.shaderSource(p,g),t.compileShader(p),t.attachShader(s,p),t.deleteShader(p),!t.getShaderParameter(p,t.COMPILE_STATUS))throw Error(t.getShaderInfoLog(p))}if(t.linkProgram(s),!t.getProgramParameter(s,t.LINK_STATUS))throw Error(t.getProgramInfoLog(s));let m={id:s};for(let h=0;h<t.getProgramParameter(s,t.ACTIVE_UNIFORMS);h++){let{name:g}=t.getActiveUniform(s,h);m[g]=t.getUniformLocation(s,g)}return m}function o(n,s){t.bindBuffer(n,i("Buffer")),t.bufferData(n,s,t.STATIC_DRAW)}function a(){let n=i("VertexArray");return t.bindVertexArray(n),n}try{let S=function(z){if(b[z])return b[z];let q=w[z],C=$t(m),P=no();q(C,P);let X=i("Texture");t.bindTexture(t.TEXTURE_2D,X),t.texImage2D(t.TEXTURE_2D,0,t.RGBA32F,m+1,Me*3,0,t.RGBA,t.FLOAT,C.data),t.texParameteri(t.TEXTURE_2D,t.TEXTURE_MIN_FILTER,t.NEAREST),t.texParameteri(t.TEXTURE_2D,t.TEXTURE_MAG_FILTER,t.NEAREST);let B=a();o(t.ARRAY_BUFFER,new Float32Array(P.values));for(let j=0;j<3;j++)t.enableVertexAttribArray(j),t.vertexAttribPointer(j,4,t.FLOAT,!1,48,16*j);return o(t.ELEMENT_ARRAY_BUFFER,new Uint32Array(P.indices)),b[z]={map:X,joints:B,count:P.indices.length}},D=function({progress:z=0,time:q=0,pointerX:C=0,pointerY:P=0,spinX:X=0,spinY:B=0,centerX:j=.5,centerY:Q=.5,scale:V=.82}={}){if(f||t.isContextLost())return;let H=t.drawingBufferWidth,Y=t.drawingBufferHeight;if(!(H&&Y))return;let ne=ut(z)*3,K=lt(2,Math.floor(ne)),Z=ne-K,W=Z<.5?K:K+1,le=S(W),_e=2*lt(Z,1-Z),k=ft((_e-.23)/.714),ye=ft((Z-.045)/.91),ge=4*ye*(1-ye),[be,Re,ke]=F[K].map((T,L)=>Wt(T,F[K+1][L],ye)),Ne=Kt(be+X+P*.16+.083*N(q*.27)+ge*.19,Re+B+C*.24+.149*N(q*.185)+ge*.47,ke+.058*N(q*.134)-ge*.33),Te=lt(H,Y)*V*(1+.095*ge+.15*k*(1-k)*4),_=T=>{t.useProgram(T.id),t.uniformMatrix3fv(T.turn,!1,Ne),t.uniform2f(T.center,j*2-1,1-Q*2),t.uniform2f(T.size,Te/H,Te/Y),t.uniform1f(T.time,q)};t.viewport(0,0,H,Y),t.clear(t.COLOR_BUFFER_BIT|t.DEPTH_BUFFER_BIT),_(n),t.bindVertexArray(g),t.activeTexture(t.TEXTURE0),t.bindTexture(t.TEXTURE_2D,le.map),t.uniform1f(n.unfold,k),t.uniform1f(n.bridge,K),t.uniform1f(n.scroll,Z),t.uniform1f(n.fluting,W===0?1-k:0);let v=k?W===0&&k<.78?0:W===3&&k<.65?3:4:W,[y,E]=p[v];(k<.005||k>.995)&&t.enable(t.CULL_FACE),t.drawElementsInstanced(t.TRIANGLES,y,t.UNSIGNED_SHORT,E,Me),t.disable(t.CULL_FACE);let A=1-ft((_e-.142)/.21);A>.005&&le.count&&(_(s),t.uniform1f(s.assembly,A),t.bindVertexArray(le.joints),t.drawElements(t.TRIANGLES,le.count,t.UNSIGNED_INT,0)),t.bindVertexArray(null),l&&t.deleteSync(l),l=t.fenceSync(t.SYNC_GPU_COMMANDS_COMPLETE,0)},n=d(ro),s=d(so),m=168,h=8,g=a(),p=[],M=[];for(let z of[1,12,m,2,4]){let q=M.length*2;for(let C=0;C<m;C+=z)for(let P=0;P<h;P++){let X=C*h+P,B=C*h+(P+1)%h;M.push(X,B,X+h*z,B,B+h*z,X+h*z)}p.push([M.length-q/2,q])}o(t.ELEMENT_ARRAY_BUFFER,new Uint16Array(M));let w=[Qt,Jt,to,oo],b=[];t.useProgram(n.id),t.uniform1i(n.shape,0),t.uniform1i(n.sides,h),t.uniform1f(n.intervals,m),t.enable(t.DEPTH_TEST),t.depthFunc(t.LEQUAL),t.clearColor(0,0,0,0);let F=[[-.15,.095,-.47],[-.52,.38,-.37],[-.4,.26,-.27],[-.42,-.22,.28]];return{render:D,free:u,dispose:c}}catch(n){throw c(),n}}var io=`#version 300 es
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
}`,co=`#version 300 es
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
}`,lo=`#version 300 es
precision highp float;
void main(){
  vec2 a=vec2(gl_VertexID%2,gl_VertexID/2);
  gl_Position=vec4(a*2.-1.,0.,1.);
}`,fo=`#version 300 es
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
}`;function uo(){let e=new Uint8Array(262144),t=61913;for(let r=0;r<e.length;r++)t=Math.imul(t,1664525)+1013904223>>>0,e[r]=t>>>24;return e}function qt(e){let t=[],r=e.createVertexArray(),f=e.createTexture(),l=e.createTexture(),u=!1,c=0,i=0;function d(){if(!u){u=!0;for(let a of t)e.deleteProgram(a);e.deleteVertexArray(r),e.deleteTexture(f),e.deleteTexture(l)}}function o(a,n){let s=e.createProgram();t.push(s);for(let[h,g]of[[e.VERTEX_SHADER,a],[e.FRAGMENT_SHADER,n]]){let p=e.createShader(h);if(e.shaderSource(p,g),e.compileShader(p),e.attachShader(s,p),e.deleteShader(p),!e.getShaderParameter(p,e.COMPILE_STATUS))throw Error(e.getShaderInfoLog(p))}if(e.linkProgram(s),!e.getProgramParameter(s,e.LINK_STATUS))throw Error(e.getProgramInfoLog(s));let m={};for(let h of["pass","viewport","plate","state","time","journey","fibres","hand","printMode","grid","impressions"])m[h]=e.getUniformLocation(s,h);return{program:s,u:m}}try{let s=function({time:m=0,journey:h=0,pointerX:g=0,pointerY:p=0}={}){if(u||e.isContextLost())return;let M=e.drawingBufferWidth,w=e.drawingBufferHeight;if(!M||!w)return;e.viewport(0,0,M,w);let b=Math.max(M,w)/Math.min(M,w);e.disable(e.CULL_FACE),e.disable(e.DEPTH_TEST),e.disable(e.BLEND);let S=M<1.22*w?2:M<2.38*w?3:4;e.useProgram(a.program),e.bindVertexArray(r),e.activeTexture(e.TEXTURE0),e.bindTexture(e.TEXTURE_2D,f);let F=a.u;e.uniform1i(F.fibres,0),e.uniform2f(F.viewport,M,w),e.uniform2f(F.grid,S,12/S),e.activeTexture(e.TEXTURE1),e.bindTexture(e.TEXTURE_2D,l),(c!==M||i!==w)&&(e.uniform1i(F.pass,3),e.drawArrays(e.TRIANGLE_STRIP,0,4),e.copyTexImage2D(e.TEXTURE_2D,0,e.RGB,0,0,M,w,0),e.texParameteri(e.TEXTURE_2D,e.TEXTURE_MIN_FILTER,e.LINEAR),e.texParameteri(e.TEXTURE_2D,e.TEXTURE_MAG_FILTER,e.LINEAR),e.texParameteri(e.TEXTURE_2D,e.TEXTURE_WRAP_S,e.CLAMP_TO_EDGE),e.texParameteri(e.TEXTURE_2D,e.TEXTURE_WRAP_T,e.CLAMP_TO_EDGE),c=M,i=w),e.uniform1i(F.pass,0),e.drawArrays(e.TRIANGLE_STRIP,0,4),e.enable(e.BLEND),e.blendFuncSeparate(e.SRC_ALPHA,e.ONE_MINUS_SRC_ALPHA,e.ONE,e.ONE_MINUS_SRC_ALPHA),e.useProgram(n.program);let D=n.u;e.uniform2f(D.grid,S,12/S),e.uniform2f(D.viewport,M,w),e.uniform1f(D.time,m),e.uniform1f(D.journey,h),e.uniform2f(D.hand,g,p),e.uniform1i(D.impressions,1);let z=0;function q(P,X,B,j,Q,V,H=1,Y=10,ne=1){e.uniform2f(D.printMode,Y,ne),e.uniform4f(D.plate,P,X,B,j),e.uniform4f(D.state,z++,Q,V,H),e.drawArraysInstanced(e.TRIANGLE_STRIP,0,58,2*Y)}let C=.94+.3*b;q(0,0,C*1.55,.29,.57,.05,-1,10,.5),q(.04,-.03,C*1.18,.076,.78,.14,1,10,.95),q(0,0,C*.92,.29,.86,.32,-1,10,1.35);for(let P of[-1,1])q(P*b*.94,-P*.05,.75,.48+P*.27,.88,.5,1,5,1.35),q(P*b*.64,P*1.021,.76,.14,.82,.59,-1,5,1.1),q(P*b*.53,-P*.965,.6,0,.76,.73,1,5,.9);q(-.03,.024,C,.16,.84,.79,1,10,1.17),q(.02,.012,C*.65,.465,.53,1,-1,10,0),e.useProgram(a.program),e.uniform1i(F.pass,2),e.drawArrays(e.TRIANGLE_STRIP,0,4),e.disable(e.BLEND),e.bindTexture(e.TEXTURE_2D,null),e.activeTexture(e.TEXTURE0),e.bindTexture(e.TEXTURE_2D,null),e.bindVertexArray(null)},a=o(lo,fo),n=o(io,co);return e.activeTexture(e.TEXTURE0),e.bindTexture(e.TEXTURE_2D,f),e.texImage2D(e.TEXTURE_2D,0,e.RGBA,256,256,0,e.RGBA,e.UNSIGNED_BYTE,uo()),e.texParameteri(e.TEXTURE_2D,e.TEXTURE_MIN_FILTER,e.LINEAR),e.texParameteri(e.TEXTURE_2D,e.TEXTURE_MAG_FILTER,e.LINEAR),{draw:s,dispose:d}}catch(a){throw d(),a}}var Ve=Math.PI*2,Ze=e=>440*2**((e-69)/12),fe=(e,t=0,r=1)=>Math.min(r,Math.max(t,Number(e)||0)),Je=e=>e*e*(3-2*e);function ht(e){return()=>(e=Math.imul(e,1664525)+1013904223>>>0,e/2147483648-1)}var ho=[[43,50,59,64],[42,50,57,62],[35,47,54,62],[40,47,55,62],[33,45,52,59],[38,45,54,62],[43,50,57,62],[38,50,57,66]],mo=[[0,1,2,4,0,3,6,5],[2,0,5,4,2,1,3,6],[3,0,2,4,6,1,2,5],[5,0,4,2,3,6,4,7]],It=[[[.36,62,1],[1.71,64,.78],[3.23,69,.96],[5.47,71,.65]],[[.64,69,.72],[2.78,64,.5],[3.97,66,.64],[6.9,57,.43]],[[1.82,59,.64],[2.56,62,.44],[5.03,64,.54]],[[2.3,69,.59],[4.73,64,.39]],[[.27,57,.52],[.47,62,.69],[2.39,64,.59],[4.29,69,.69],[5.34,71,.5]],[[1.04,74,.56],[3.71,71,.47],[5.08,69,.4]],[[3.17,64,.51],[4.85,62,.41]],[[.73,54,.5],[.91,57,.38],[1.07,62,.6],[4.66,69,.42]],[[2.14,71,.55],[2.81,69,.37],[5.38,64,.56]],[[.82,57,.58],[3.63,62,.48]],[[1.67,62,.6],[3.01,64,.48],[5.84,59,.42]]],ie=16e3;function qe(e,t,r,f,l){let u=Ve*t/ie,c=Math.exp(-1/(f*ie)),i=2*c*Math.cos(u),d=c*c,o=r*Math.sin(l-u)/c,a=r*Math.sin(l),n=Math.min(e.length,Math.ceil(8*f*ie));for(let s=0;s<n;s++){e[s]+=a;let m=i*a-d*o;o=a,a=m}}function po(e,t,r){let f=ht(t*29),l=Ze(t),u=e.createBuffer(1,ie*(r?6:5),ie),c=u.getChannelData(0);if(r){for(let[o,a,n]of[[1,.49,1.25],[1.0021,.31,1.14],[2.008,.31,.52],[2.756,.134,.28],[3.98,.122,.21],[5.406,.068,.14],[8.933,.032,.078]])qe(c,l*o,a,n,f()*.5);for(let o of[2.01,4.02,2.996,5.981,7.96]){let a=Math.floor(ie*(.036+.035*f()));qe(c.subarray(a),l*o,.125/Math.sqrt(o),.065,0)}}else{let o=.12+.009*f(),a=14e-5+28e-8*(t-47)**2;for(let n=1;n<=16;n++){let s=n*l*Math.sqrt((1+a*n*n)/(1+a));if(s>5400)break;let h=Math.sin(Math.PI*n*o)/Math.sin(Math.PI*o)*(1+.1*f())/(n**1.57*Math.sqrt(1+(s/1670)**4)),g=1.56*(220/l)**.4/n**.46,p=f()*1.3;qe(c,s,.43*h,g*.24,p),qe(c,s*.99952,.33*h,g,p+.11),qe(c,s*1.00066,.24*h,g*.86,p-.14)}for(let n of[117,207,375,640])qe(c,n,.048,.042,f())}let i=ie*(r?.0065:.0078),d=0;for(let o=0;o<c.length;o++){o<ie*.07&&(d+=.45*(f()-d),c[o]+=d*(r?.028:.055)*(1-o/(ie*.07))**3);let a=Math.min(o/i,(c.length-1-o)/(.21*ie),1);c[o]*=Je(a)}return u}function vo(e){let t=e.sampleRate,r=.015*Math.sqrt(48e3/t),f=e.createBuffer(2,Math.ceil(.54*t),t);for(let l=0;l<2;l++){let u=f.getChannelData(l),c=ht(1423+411*l),i=Math.exp(-1/(.33*t)),d=Math.exp(-1/(.61*t)),o=1-Math.exp(-Ve*3850/t),a=1-Math.exp(-Ve*850/t),n=1,s=1,m=0,h=0;for(let g=Math.floor(.034*t);g<u.length;g++){m+=o*(c()-m),h+=a*(m-h);let p=Math.min(1,(g/t-.034)/.062,(u.length-g-1)/(.12*t));u[g]=p*((m-h)*n+h*s)*r,n*=i,s*=d}for(let[g,p]of[[.016,.18],[.029,-.134],[.049,.11],[.071,.092],[.113,-.066]])u[Math.floor(t*(g+.0045*c()))]+=p}return f}function yo(e){let t=ht(2765),r=(v,y)=>{let E=e.createGain();return E.gain.value=v,E.connect(y),E},f=(v,y,E,A)=>{let T=e.createBiquadFilter();return T.type=v,T.frequency.value=y,T.Q.value=E,T.connect(A),T},l=(v,y)=>{let E=e.createStereoPanner();return E.pan.value=fe(v,-1,1),E.connect(y),E},u=r(0,e.destination),c=e.createWaveShaper();c.curve=Float32Array.from({length:2049},(v,y)=>{let E=(y-1024)/1024;return Math.abs(E)<.44?E:Math.sign(E)*(.44+.32*Math.tanh((Math.abs(E)-.44)/.32))}),c.connect(u);let i=f("highpass",34,-.8,r(1.14,c)),d=e.createConvolver();d.normalize=!1,d.buffer=vo(e);let o=l(0,i);d.connect(r(.73,o));let a=d;for(let[v,y]of[[.0413,.53],[.0691,.57],[.1373,.62],[.2141,.64]]){let E=e.createDelay(.25);E.delayTime.value=v;let A=e.createGain();a.connect(E),E.connect(r(y,E)),a.connect(r(-y,A)),E.connect(r(1-y*y,A)),a=A}a.connect(f("lowpass",2950,-2,r(.76,o)));let n=f("highpass",130,-1.5,d),s=v=>{let y=r(1,i);return y.connect(r(v,n)),y},m=s(.49),h=s(.95),g=s(.69),p=f("lowpass",1180,-2.5,g),M=r(.9,p),w=r(.15,h),b=new Map;function S(v,y,E,A,T=!1){let L=T?69:y<53?48:y<61?57:y<69?65:73;b.has(L)||b.set(L,po(e,L,T));let x=e.createBufferSource();x.buffer=b.get(L),x.playbackRate.value=2**((y-L+.006*t())/12);let I=E*(T?.074:.086)*2**((62-y)/42);x.connect(r(I,l(A,T?h:m))),x.start(v)}let F=[0,1,2].map(v=>{let y=new Float32Array(19),E=new Float32Array(19);for(let A=1;A<y.length;A++){let T=2.2*t(),L=.41+.035*v,x=(.84+.16*Math.abs(Math.sin(L*A)))*(1+.15*t())/A**(1.17+.085*v);y[A]=x*Math.cos(T),E[A]=x*Math.sin(T)}return e.createPeriodicWave(y,E,{disableNormalization:!0})});function D(v,y,E,A,T,L,x,I=M){let U=e.createOscillator();U.setPeriodicWave(F[T]),U.frequency.value=Ze(E);let re=r(0,l(L,I));U.connect(re);let Xe=4.1+.39*T+.23*t(),Be=Ve*t(),we=new Float32Array(Math.ceil(y*48)),St=new Float32Array(we.length);for(let je=0;je<we.length;je++){let Ee=y*(je/(we.length-1)),_t=Je(fe(Ee/2.27))*Je(fe((y-Ee)/3.28)),Gt=Math.sin(Ve*Xe*Ee+Be+.64*Math.sin(1.43*Ee));we[je]=x+2.4*Math.sin(Ee*.81+Be)+(3.4+1.5*T)*_t*Gt-8*Math.exp(-5*Ee),St[je]=A*_t*(.88+.09*Math.sin(Ee*1.34+Be)+.03*Math.sin(5.2*Ee))}U.detune.setValueCurveAtTime(we,v,y),re.gain.setValueCurveAtTime(St,v,y),U.start(v),U.stop(v+y)}let z=e.createBufferSource();z.buffer=e.createBuffer(1,4*ie,ie);let q=z.buffer.getChannelData(0);for(let v=0;v<q.length;v++)q[v]=t();z.loop=!0;let C=l(0,g),P=r(0,C),X=f("bandpass",310,.71,P),B=r(0,C),j=f("bandpass",1500,1.25,B);z.connect(X),z.connect(j),z.start();let Q=r(0,g),V=e.createOscillator();V.frequency.value=Ze(31),V.setPeriodicWave(F[0]),V.connect(Q),V.start();let H=0,Y=0,ne=0,K,Z=0,W=-1,le=!1,_e=new Map,k=[];function ye(){let v=Math.max(ne,e.currentTime+.028),y=[8.6,9.2,8.3,10.1][H%4],E=mo[Y][H%8],A=ho[E],T=It[H%It.length];for(let x=0;x<3;x++){let I=[.034,.024,.019][x],U=v+x*.29+.025*t();D(U,y+2.6,A[x],I,x,-.15-x*.14,-2.7+t()),D(U+.19,y+2.52,A[x],I*.83,(x+1)%3,.11+x*.14,3.2+t())}let L=[62,64,59,64,62,64,69,64][E];D(v+.6,y*.69+1.65,A[3],.019,2,-.47,-1.6),D(v+y*.52,y*.48+2.1,L,.018,2,.46,1.7),D(v,y+2.7,A[2]+12,.016,2,.49,-1.6,w),D(v+.47,y+2.38,A[1]+24,.013,2,-.53,2.1,w),k.push([v+.039,A[0]+(A[0]<40?12:0),H?.39:.66,-.15]),H||k.push([v+.108,50,.41,-.07]);for(let[x,I,U]of T){let re=v+x+.032*t();k.push([re,I,U,.063+(I-62)*.017]),Y===2&&U>.56&&k.push([re+.53,I-12,U*.29,-.23])}Y===1||Y===3?k.push([v+y*.61,A[3]+12,.27,-.34,!0]):H%3!==2&&k.push([v+y*.86,L+12,.25,-.53,!0]),k.sort((x,I)=>x[0]-I[0]),H++,ne=v+y}function ge(){if(!le)return;let v=e.currentTime;for(v+.22>=ne&&ye();k.length&&k[0][0]<=v+.22;){let y=k.shift();y[0]>=v-.08&&S(...y)}Z=(k[0]?.[0]??ne)-.22,clearTimeout(K),K=setTimeout(ge,Math.max(60,(Z-v)*1e3))}function be({time:v=0,journey:y,energy:E,burst:A,pan:T,scene:L}){let x=e.currentTime;if(Y=Math.round(fe(L,0,3)),(x>=Z||!K)&&ge(),x-W<.033)return;W=x;let I=fe(y),U=fe(E),re=fe(A),Xe=Math.exp(-(((I-.31)/.123)**2)),Be=Je(fe((I-.19)/.24)),we=.36*fe(T,-1,1)+.06*Math.sin(fe(v,0,1e9)*.23);C.pan.setTargetAtTime(we,x,.19),o.pan.setTargetAtTime(-.36*we,x,.33),X.frequency.setTargetAtTime(157+266*U+125*Xe,x,.18),P.gain.setTargetAtTime(.002+.019*U+.007*Xe,x,.16),j.frequency.setTargetAtTime(720+1380*re,x,.12),B.gain.setTargetAtTime(.006*re+.002*U,x,.11),V.frequency.setTargetAtTime(Ze(31+2*Be),x,.12),Q.gain.setTargetAtTime(.036*Xe*Math.sqrt(U),x,.135),M.gain.setTargetAtTime(.86+.12*I+.12*U+.08*re,x,.45),p.frequency.setTargetAtTime(1160+320*I+620*U+720*re,x,.28),w.gain.setTargetAtTime(.14+.21*I+.29*U+.43*re,x,.32)}function Re(v,y,E,A,T){let L=e.createBufferSource();L.buffer=z.buffer;let x=r(0,l(y,g)),I=f("bandpass",E,1.7,x);L.connect(I),I.frequency.exponentialRampToValueAtTime(E*1.45,v+A);let U=[0,.9,1,.75,.41,.24,.14,.08,.04,.019,0];x.gain.setValueCurveAtTime(Float32Array.from(U,re=>T*re),v,A),L.start(v,1+.68*t(),A)}let ke=0;function Ne(v,y){let E=e.currentTime,A={material:.43,discover:1.55,scatter:.84,select:.49}[v];if(!A||E-(_e.get(v)??-10)<A)return;_e.set(v,E);let T=E+.009,L=fe(y,-1,1)*.48;if(v==="material"){let x=[62,69,64,71,59,64,57,69][ke++%8];Re(T,L,1070,.17,.013),S(T,x,.63,L,!0),S(T+.092,x+12,.27,-.37*L,!0)}else if(v==="discover"){let[x,I,U]=[[50,62,69],[47,59,64],[52,64,69],[50,66,74]][Y];S(T,x,.65,-.19),S(T+.13,I,.63,L),S(T+.49,U,.52,.25,!0),D(T,5.2,U,.01,2,-.38,1.4,h)}else if(v==="scatter"){let x=[71,76,69,81,74,66];Re(T,L,1580,.29,.025),S(T,45,.34,L*.26);for(let I=0;I<x.length;I++){let U=I*(.038+I*.016)+.007*t();S(T+U,x[I],.45-I*.051,.34*L+.69*Math.sin(I*2.45),!0)}}else v==="select"&&(Re(T,L,375,.44,.022),S(T,50,.49,L),S(T+.083,57,.41,L*.54),S(T+.34,64,.37,-L,!0))}function Te(v){le||(le=!0,W=-1,be(v),u.gain.setTargetAtTime(1,e.currentTime,.042))}function _(){le=!1,clearTimeout(K),K=0,u.gain.setTargetAtTime(0,e.currentTime,.012)}return{play:Te,quiet:_,update:be,ping:Ne}}function Dt(){let e,t,r={},f,l,u=0,c=!1,i=!1,d=!1;function o(){u++,c=!1,clearTimeout(f),t?.quiet(),e?.close().catch(()=>{}),e=t=l=null}function a(){clearTimeout(f),t?.quiet(),e&&(f=setTimeout(()=>{(!c||i)&&e?.suspend().catch(()=>{})},86))}async function n(b){try{return await e.resume(),u!==b?!1:(c=!0,i?a():(t??=yo(e),t.play(r)),!0)}catch{return u===b&&o(),!1}}function s(){if(l)return l;clearTimeout(f);let b=n(++u);return l=b,b.then(()=>{l===b&&(l=null)}),b}async function m(){if(d)return!1;if(e?.state==="closed"&&o(),!e){let b=globalThis.AudioContext??globalThis.webkitAudioContext;if(!b)return!1;try{e=new b}catch{return!1}}return s()}function h(){u++,l=null,c=!1,a()}function g(b){i!==!!b&&(i=!!b,c&&(i?a():s()))}function p(b){r=b,c&&!i&&!l&&t?.update(r)}function M(b,S=0){c&&!i&&!l&&t?.ping(b,S)}function w(){d=!0,o()}return{enable:m,disable:h,update:p,ping:M,suspend:g,dispose:w}}var Ie=(e,t=0,r=1)=>Math.min(r,Math.max(t,e)),et=(e,t,r)=>e+(t-e)*r;function Ct(){let e=document.querySelector(".cover"),t=e.querySelector(".cover-print"),r=e.querySelector(".frontispiece"),f=t.querySelector("canvas"),l=document.querySelector(".listen"),u=Dt(),c,i,d,o=!1,a=!1,n=!1,s=!0,m=!1,h=!0,g=0,p=0,M=0,w=0,b=0,S=0,F=0,D=0,z=!1,q,C,P=0,X=0,B=0,j=!0,Q=!0,V=125e4,H=0,Y=0,ne=0,K=0,Z=0,W=()=>{!g&&!o&&!m&&!document.hidden&&(g=requestAnimationFrame(Re))};function le(){C=e.clientWidth,q=e.clientHeight;let _=Math.min(1.65,devicePixelRatio,Math.sqrt(V/Math.max(1,C*q)));K=Math.max(1,Math.round(C*_)),Z=Math.max(1,Math.round(q*_)),n&&(f.width!==K||f.height!==Z)&&(!h||s)&&(n=!1,t.classList.remove("printing")),j=!1,Q=!0}function _e(){try{if(c=f.getContext("webgl2",{alpha:!1,antialias:!1,depth:!1,powerPreference:"low-power"}),!c)return;i=qt(c),p=0,j=!0,W()}catch{k()}}function k(){t.classList.remove("printing"),d&&c.deleteSync(d),d=null,i?.dispose(),i=null,n=!1}function ye(){if(o||s||a||!h)return;a=!0;let _=()=>{!o&&!s&&h?_e():a=!1};"requestIdleCallback"in window?requestIdleCallback(_,{timeout:850}):setTimeout(_,70)}function ge(_){if(!d)return!0;if(c.clientWaitSync(d,0,0)===c.TIMEOUT_EXPIRED)return!1;if(c.deleteSync(d),d=null,_-Y<600&&!document.hidden&&(H+=_-Y,++ne===6)){let v=H/ne,y=V;v>36&&(y=Math.max(38e4,Math.floor(V*.68))),v<19&&(y=Math.min(125e4,Math.ceil(V*1.14))),y!==V&&(j=!0),V=y,H=ne=0}return!0}function be(){u.update({time:M,journey:X,energy:B,pan:w,burst:0,scene:D})}function Re(_){if(g=0,m||o||document.hidden){p=0;return}if(j&&le(),Q&&(Q=!1,P=Ie(-e.getBoundingClientRect().top/Math.max(1,q)),h)){let A=s?0:P;t.style.translate="0 "+(A*q*.48).toFixed(2)+"px",r.style.setProperty("--lift",(A*q*.11).toFixed(2)+"px"),r.style.setProperty("--opacity",String(1-Ie((A-.14)/.46)))}let v=p?Ie((_-p)*.001,.001,.12):1/60,y=1-Math.exp(-v*12.5);p=_,M+=v,w=et(w,S,1-Math.exp(-v*4.3)),b=et(b,F,1-Math.exp(-v*4.3));let E=P-X;if(X=et(X,P,y),B=et(B,Ie(Math.abs(E)*4.5),y),z&&be(),!h||s||!i){z&&(Math.abs(E)>.002||B>.002)?W():p=0;return}if(ge(_)&&(_-Y>=38||!n||B>.06||f.width!==K||f.height!==Z)){f.width!==K&&(f.width=K),f.height!==Z&&(f.height=Z);try{i.draw({time:M,journey:X,pointerX:w,pointerY:b})}catch{k();return}d=c.fenceSync(c.SYNC_GPU_COMMANDS_COMPLETE,0),Y=_,n||(n=!0,t.classList.add("printing"))}W()}function ke(_){s=_,document.body.classList.toggle("motion-stopped",_),s?j=!0:ye(),Q=!0,W()}function Ne(_){_!==D&&(D=_,be(),D&&u.ping("discover",0))}f.addEventListener("webglcontextlost",_=>{_.preventDefault(),k()}),f.addEventListener("webglcontextrestored",()=>{a=!1,ye()}),l.hidden=!(window.AudioContext||window.webkitAudioContext),l.addEventListener("click",async()=>{if(l.disabled)return;if(z)u.disable(),z=!1;else if(l.disabled=!0,be(),z=await u.enable(),l.disabled=!1,!z){let v=document.querySelector(".feedback");v.textContent="Audio is unavailable in this browser.",setTimeout(()=>{v.textContent.startsWith("Audio is")&&(v.textContent="")},3700)}let _=z?"Sound on":"Sound off";l.setAttribute("aria-pressed",String(z)),l.setAttribute("aria-label",_),l.querySelector(".sound-caption").textContent=_,W()});function Te(){m=!!document.querySelector("dialog[open]"),u.suspend(m||document.hidden),p=0,W()}for(let _ of document.querySelectorAll("dialog"))new MutationObserver(Te).observe(_,{attributes:!0,attributeFilter:["open"]});return new IntersectionObserver(([_])=>{h=_.isIntersecting,Q=!0,h&&ye(),W()}).observe(e),new ResizeObserver(()=>{j=!0,W()}).observe(e),e.addEventListener("pointermove",_=>{_.pointerType==="touch"||s||(S=Ie(_.clientX/C*2-1,-1,1),F=Ie(_.clientY/q*2-1,-1,1),W())},{passive:!0}),e.addEventListener("pointerleave",()=>{S=F=0}),addEventListener("scroll",()=>{h&&(Q=!0,W())},{passive:!0}),document.addEventListener("visibilitychange",Te),addEventListener("pageshow",Te),addEventListener("pagehide",_=>{u.suspend(!0),_.persisted||(o=!0,u.dispose(),k())}),{freeze:ke,select:Ne}}var te=e=>document.querySelector(e),Ke=te(".exhibition"),ot=te(".stage"),Ut=te(".studio-light"),ue=te(".sculpture"),nt=Array.from(document.querySelectorAll(".chapter")),Ft=Array.from(document.querySelectorAll(".chapter-nav a")),yt=te(".motion-control"),kt=te(".scroll-hint"),gt=matchMedia("(prefers-reduced-motion: reduce)"),De=te(".film"),oe=te(".inspector"),ve=te(".inspect-target"),He=Array.from(oe.querySelectorAll(".model-text")),Bt=Ct(),xe=(e,t=0,r=1)=>Math.min(r,Math.max(t,e)),Ae=(e,t,r)=>e+(t-e)*r;function Nt(e){return e=xe(e),e*e*(3-2*e)}var J,rt=!1,bt=!1,de=gt.matches||!!navigator.connection?.saveData,We=0,mt=0,Xt=0,Tt=!0,wt=!0,se=[],tt,ce,Le=-1,Ye=!1,st=!0,pt=0,vt=0,Et=0,Mt=0,jt={},pe=0,Ce=0,Ue=0,at=1,Se,me;function ee(e=!1){e&&(wt=!0),Tt=!0,!We&&!document.hidden&&(We=requestAnimationFrame(xt))}function go(){wt=!1,tt=ot.clientWidth,ce=ot.clientHeight;let e=ue.clientWidth,t=ue.clientHeight;if(e&&t&&J){let r=Math.min(devicePixelRatio,2,Math.sqrt(17e5/(e*t))),f=Math.round(e*r),l=Math.round(t*r);ue.width!==f&&(ue.width=f),ue.height!==l&&(ue.height=l)}Ye=getComputedStyle(nt[0].firstElementChild).display==="flex",se=nt.map((r,f)=>{let{top:l,height:u}=r.getBoundingClientRect(),c=r.querySelector(".chapter-art").getBoundingClientRect(),i=Ye?Math.min(c.width*1.245,c.height*1.08):Math.min(c.width*1.08,ce*.93);return{top:l+scrollY,height:u,shape:Number(r.dataset.shape),x:(c.left+c.width*(Ye||f%2===0?.5:.45))/tt,y:(c.top-l+c.height*.5)/ce,scale:.82*i/Math.min(tt,ce)}}),st=se.every(r=>r.height<=ce+2),st||(rt=!1,Ke.classList.remove("live-art"))}function xo(){Tt=!1;let e=window.scrollY,t=se.length-1,r=xe(se.findLastIndex(m=>m.top<=e),0,t-1),f=se[r],l=se[r+1],u=xe((e-f.top)/(l.top-f.top)),c=r+ +(u>=.5);Le!==c&&(Le=c,Ft.forEach((m,h)=>h===Le?m.setAttribute("aria-current","step"):m.removeAttribute("aria-current")),kt.href=Ft[Le+1]?.hash??"#fields",kt.lastElementChild.textContent=Le===t?"Research index":"Next result"),te(".masthead").classList.toggle("solid",e>se[0].top-.14*ce),Ke.classList.toggle("in-frame",e>se[0].top-ce*.26),Bt.select(e>se[0].top-ce*.5?se[Le].shape:0);let i=Nt((u-.19)/.62),d=Math.sin(i*Math.PI),o=Ae(f.x,l.x,i),a=Ae(f.y,l.y,i),n=Ae(f.scale,l.scale,i);Ye?(a=Ae(a,.5,d),n=Ae(n,.84,d)):(n*=1+.08*d,a-=.02*d),Ut.style.left=(o*100).toFixed(2)+"%",Ut.style.top=(a*100).toFixed(2)+"%",jt={centerX:o,centerY:a,scale:n,progress:Ae(f.shape,l.shape,u)/3};let s=!de&&J&&st;for(let[m,h]of se.entries()){let g=(h.top-Math.min(e,se[t].top))/ce,p=nt[m].querySelector(".chapter-copy"),M=s?Nt((Math.abs(g)-.09)/.29):0;p.style.setProperty("--fade",String(1-M)),p.classList.toggle("away",M>.97),p.style.setProperty("--rise",String(s?-ce*xe(g,-.4,.4)*(Ye?.83:.68):0)+"px")}}function xt(e){We=0,wt&&go(),Tt&&xo();let t=oe.open,r=!document.hidden&&!De?.open&&!te(".search-panel").open&&(bt&&scrollY>se[0].top-ce*.93||t),f=mt?xe((e-mt)/1e3,0,.065):0;if(mt=r&&!de?e:0,J&&r&&(t||!de&&st)){if(!t&&!J.free()){We=requestAnimationFrame(xt);return}t||(Xt+=f);let l=1-Math.exp(-5.4*f);pt=Ae(pt,Et,l),vt=Ae(vt,Mt,l);let u=t?{progress:Number(He[pe].dataset.shape)/3,time:0,spinX:Ce,spinY:Ue,scale:.88*at}:{...jt,time:Xt,pointerX:pt,pointerY:vt};J.render(u),!rt&&!t&&(Ke.classList.add("live-art"),rt=!0),t||(We=requestAnimationFrame(xt))}}function ct(){(de||!J)&&(Ke.classList.remove("live-art"),rt=!1),Bt.freeze(de),yt.classList.toggle("paused",de),yt.setAttribute("aria-label",de?"Play motion":"Pause motion"),ee(!0)}function Ot(){try{J=Lt(ue)}catch{J=null}ct()}ue.addEventListener("webglcontextlost",e=>{e.preventDefault(),J=null,ct(),oe.open&&Fe(pe)});ue.addEventListener("webglcontextrestored",()=>{Ot(),oe.open&&Fe(pe)});yt.addEventListener("click",()=>{de=!de,ct()});gt.addEventListener("change",()=>{de=gt.matches,ct()});function At(){at=1,Ce=Ue=0,me&&(me.style.transform=""),ee(!0)}function Fe(e){pe=(e+He.length)%He.length,oe.querySelector("[data-number]").textContent=String(pe+1).padStart(2,"0"),He.forEach((t,r)=>{t.hidden=r!==pe}),te(".inspector-tools").hidden=!J,me?.remove(),me=null,J?ve.append(ue):(me=new Image,me.alt="",me.src="/images/artwork-"+He[pe].dataset.shape+".webp",ve.append(me)),At()}te(".inspect-model").addEventListener("click",()=>{oe.showModal(),Fe(Math.max(0,Le))});oe.addEventListener("close",()=>{ot.append(ue),me?.remove(),Se=me=null,ee(!0)});function it(e){at=xe(at*e,.48,2.4),ee()}oe.querySelectorAll("[data-zoom]").forEach(e=>e.addEventListener("click",()=>it(1.16**Number(e.dataset.zoom))));oe.querySelectorAll("[data-model]").forEach(e=>e.addEventListener("click",()=>Fe(pe+Number(e.dataset.model))));oe.querySelector("[data-reset]").addEventListener("click",At);ve.addEventListener("pointerdown",e=>{!J||!e.isPrimary||e.button!==0||(ve.setPointerCapture(e.pointerId),Se=[e.clientX,e.clientY,Ce,Ue])});ve.addEventListener("pointermove",e=>{if(!Se||!e.isPrimary)return;let t=Math.PI/Math.max(100,Math.min(ve.clientWidth,ve.clientHeight));Ue=Se[3]+(e.clientX-Se[0])*t,Ce=Se[2]+(e.clientY-Se[1])*t,ee()});ve.addEventListener("lostpointercapture",()=>{Se=null});ve.addEventListener("wheel",e=>{!J||e.ctrlKey||e.metaKey||oe.scrollHeight>oe.clientHeight||(e.preventDefault(),it(Math.exp(-xe(e.deltaY,-150,150)*.0018)))},{passive:!1});oe.addEventListener("keydown",e=>{if(!(e.altKey||e.ctrlKey||e.metaKey)){if(e.key==="ArrowLeft")J?Ue-=.15:Fe(pe-1);else if(e.key==="ArrowRight")J?Ue+=.15:Fe(pe+1);else if(e.key==="ArrowDown")Ce+=.15;else if(e.key==="ArrowUp")Ce-=.15;else if(e.key==="Home")At();else if(e.key==="+"||e.key==="=")it(1.16);else if(e.key==="-")it(1/1.16);else return;e.preventDefault(),ee()}});if(De){let e=De.querySelector("video");te(".play-film").addEventListener("click",t=>{if(!(t.ctrlKey||t.metaKey||t.shiftKey||!De.showModal)){if(t.preventDefault(),De.showModal(),!e.querySelector("source[src]")){e.poster=e.dataset.poster;for(let r of e.querySelectorAll("[data-src]"))r.src=r.dataset.src;e.load()}e.ended&&(e.currentTime=0),e.play().catch(()=>e.focus()),ee()}}),De.addEventListener("close",()=>{e.pause(),ee()})}te(".search-panel").addEventListener("close",()=>ee());var bo=new ResizeObserver(()=>ee(!0));for(let e of[ot,ve,...nt,...document.querySelectorAll(".chapter-art")])bo.observe(e);new IntersectionObserver(([e])=>{bt=e.isIntersecting,ee()}).observe(Ke);addEventListener("scroll",()=>ee(),{passive:!0});addEventListener("resize",()=>ee(!0));addEventListener("pageshow",()=>ee(!0));document.addEventListener("visibilitychange",()=>ee(!0));document.addEventListener("pointermove",e=>{de||e.pointerType==="touch"||oe.open||!bt||(Et=xe(2*e.clientX/tt-1,-1,1),Mt=xe(2*e.clientY/ce-1,-1,1))},{passive:!0});document.addEventListener("pointerleave",()=>{Et=Mt=0});Ot();
