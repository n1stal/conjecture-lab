// Forty-two individually swept bands move between the sculpture and three
// research models. Coordinates are right handed. The viewer is on +z.
import { depths, levelAt } from './sections.mjs'

const { sin, cos, sqrt, PI, hypot, atan2, abs, min, max } = Math
const tau = PI * 2
const bands = 42
const clamp = x => Math.min(1, Math.max(0, x))
function smooth(x) { x = clamp(x); return x * x * (3 - 2 * x) }
const mix = (x, y, t) => x + (y - x) * t
const mul = (a, s) => [a[0] * s, a[1] * s, a[2] * s]
const add = (a, b) => [a[0] + b[0], a[1] + b[1], a[2] + b[2]]
const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]]
const blend = (a, b, t) => add(mul(a, 1 - t), mul(b, t))
const dot = (a, b) => a[0]*b[0]+a[1]*b[1]+a[2]*b[2]
const cross = (a,b) => [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
const unit = a => mul(a, 1 / (hypot(...a) || 1))
const Z = [0,0,1], Y = [0,1,0]
const polar = (a, r, h = 0) => [r * cos(a), r * sin(a), h]
function frame(d) {
  const x = unit(cross(abs(d[2]) < .93 ? Z : Y,d))
  return [x, cross(d,x)]
}
function rotation(x,y,z) {
  const a=cos(x), b=sin(x), c=cos(y), d=sin(y), e=cos(z), f=sin(z)
  return [c*e,c*f,-d,b*d*e-a*f,b*d*f+a*e,b*c,a*d*e+b*f,a*d*f-b*e,a*c]
}

// The center, two section axes, metal and occlusion occupy three texels per
// sample. Sharing these frames between sides keeps the GPU upload small.
function surface(steps) {
  const data = new Float32Array((steps + 1) * bands * 12)
  function write(i, j, p, a, b, metal = 0, light = 1, signal = 0) {
    const k = (3*i*(steps+1)+j)*4, s = (steps+1)*4
    data[k]=p[0]; data[k+1]=p[1]; data[k+2]=p[2]; data[k+3]=light
    data[k+s]=a[0]; data[k+s+1]=a[1]; data[k+s+2]=a[2]; data[k+s+3]=metal
    data[k+2*s]=b[0]; data[k+2*s+1]=b[1]; data[k+2*s+2]=b[2]; data[k+2*s+3]=signal
  }
  function sweep(i, path, width, metal, signal = 0) {
    let n
    for (let j = 0; j <= steps; j++) {
      const t = j/steps, p = path(t)
      const dir = unit(sub(path(t+.0001),path(t-.0001)))
      n = n ? unit(cross(cross(dir,n),dir)) : frame(dir)[0]
      const r = typeof width === 'function' ? width(t) : width
      write(i,j,p,mul(n,r),mul(cross(dir,n),r),metal,1,signal)
    }
  }
  return { data, steps, write, sweep }
}

// A laminated trefoil. Its profile rotates around the tangent, with a darker
// cut between adjacent leaves and a small set of continuous brass inlays.
function sculpture({steps,write}) {
  const knot = t => [sin(t)+2*sin(2*t),cos(t)-2*cos(2*t),-1.10*sin(3*t)]
  const centers = Array.from({length:72},(_,k)=>knot(tau*k/72))
  const size = 1 / 3.70
  for (let j = 0; j <= steps; j++) {
    const t = tau*j/steps, p = knot(t)
    const f = unit(sub(knot(t+.0001),knot(t-.0001)))
    const n = unit(cross(Z,f)), b = cross(f,n)
    const twist = t + .58*sin(3*t+.47) + .4
    const u = add(mul(n,cos(twist)),mul(b,sin(twist)))
    const v = cross(f,u)
    const w = .792, h = .385
    for (let i=0; i<bands; i++) {
      const a = i*tau/bands
      const center = add(p,add(mul(u,w*cos(a)),mul(v,h*sin(a))))
      const across = add(mul(u,-w*sin(a)),mul(v,h*cos(a)))
      const normal = unit(cross(across,f))
      let occ = 0, shadow = 0
      for (const q of centers) {
        const x=q[0]-center[0], y=q[1]-center[1], z=q[2]-center[2]
        const shade=x*normal[0]+y*normal[1]+z*normal[2]
        const d2=x*x+y*y+z*z
        if (shade>0) occ+=shade/(d2*d2)
        // A broad light above the sculpture. Only other spans cast a shadow.
        const along = -.74*x+.26*y+.62*z
        if (along>.6 && shade>0) {
          const s = .27*along+.15
          shadow = max(shadow,clamp((.59+s-sqrt(max(0,d2-along*along)))/(2*s)))
        }
      }
      const visibility = (1-.62*shadow)/(1+occ*1.12)
      const metal = i%21===2 ? 1 : (i%21===3 || i%21===1) ? -.79 : .065
      write(i,j,mul(center,size),mul(normal,.063*size),mul(across,.948*PI/bands*size),metal,visibility)
    }
  }
}

// Same ordering and signs as equation (1) of the Bell paper. The ten
// settings for each party sit on a separate rim. Gold means equality.
const matrix = [
  '.+.--...-.','-.+......-','...+..-..-','-.....----','...-.-.-.-',
  '..-..+..--','----.....-','..-.-.-..-','-...-..+.-','--..-.-.-+',
]
export function bell({sweep},parts) {
  const rim = (side, a, r=.747) => [r*cos(a),side*.455,r*sin(a)]
  for (const side of [-1,1]) {
    for (const [radius,thickness,color] of [[.747,.028,-.47],[.815,.007,.94],[.678,.006,.56]]) {
      parts.arc(t=>rim(side,t*tau,radius),thickness,color,128)
    }
    // A fluted bezel around the two circles of settings.
    for(let i=0;i<100;i++) {
      const a=tau*i/100
      const start=i%5===0?.767:.792
      parts.rod(rim(side,a,start),rim(side,a,.816),i%5===0?.0048:.0025,i%5===0?1:.18)
    }
    for (let i=0;i<10;i++) {
      const a=tau*i/10
      const p=rim(side,a)
      parts.bearing(p,[0,side,0],.065,false)
    }
  }
  let k=0
  matrix.forEach((row,i)=>[...row].forEach((value,j)=>{
    if (value==='.') return
    const a=rim(1,tau*i/10), b=rim(-1,tau*j/10)
    const gold = value==='+'
    const bend = mul(add(a,b),.046)
    sweep(k++,t=>add(blend(a,b,t),mul(bend,sin(PI*t))),gold?.0108:.0056,gold?1:-.32,gold?.66:0)
  }))
}

// Two bits per round, one per direction along an undirected edge. A vertex
// sends to every neighbor except those it heard from in the preceding round.
function transmissions(edges, sources) {
  const schedule = new Map()
  let heard = new Map(sources.map(node=>[node,new Set()]))
  for (let round=0; heard.size; round++) {
    const next = new Map()
    for (const edge of edges) {
      const [a,b]=edge
      if(a===b) continue
      for(const direction of [0,1]) {
        const from=edge[direction], to=edge[1-direction]
        if(!heard.has(from) || heard.get(from).has(to)) continue
        if (round>=3) throw Error('Unexpected fourth round of transmissions')
        if(!next.has(to)) next.set(to,new Set())
        next.get(to).add(from)
        const mask=1<<(round*2+direction)
        schedule.set(edge,(schedule.get(edge)??0)|mask)
      }
    }
    heard=next
  }
  return schedule
}

// Twenty vertices make the open path. Four further vertices each connect
// to the middle three positions of their block, giving 31 undirected edges.
export function network({sweep},parts) {
  const angle=i=>PI/2-.32-i*(tau-.64)/19
  const path = Array.from({length:20},(_,i)=>polar(angle(i),.819,.118*sin(4*angle(i))))
  const edges=[]
  for(let i=1;i<20;i++) edges.push([i-1,i])
  for(let k=0;k<4;k++){
    const i=5*k+2
    path.push(polar(angle(i),.43,.22))
    for (let m=i-1;m<=i+1;m++) edges.push([m,20+k])
  }
  const source = i => i<20 && i%5===2
  path.forEach((p,i)=>{
    const axis=unit([p[0]*.15,p[1]*.15,1])
    parts.bearing(p,axis,source(i)?.084:.056,source(i))
  })
  const schedule=transmissions(edges,[2,7,12,17])
  // Slot order follows the winding of the transition. The eleven unused
  // strips retract inside the nodes around the perimeter of the graph.
  const order=edges.concat(Array.from({length:bands-edges.length},(_,i)=>{
    const anchor=Math.floor((i+.5)*20/(bands-edges.length))
    return [anchor,anchor]
  }))
  const azimuth=([a,b])=>(tau+atan2(path[a][1]+path[b][1],path[a][0]+path[b][0]))%tau
  order.sort((a,b)=>azimuth(a)-azimuth(b))
  order.forEach((edge,i)=>{
    const [a,b]=edge
    if(a===b) {
      sweep(i,t=>add(path[a],[.0001*t,0,0]),.0001,0)
      return
    }
    const gold = source(a) || source(b)
    const signal = 3+schedule.get(edge)
    const a0=path[a], b0=path[b]
    sweep(i,t=>blend(a0,b0,t),gold?.012:.0095,gold?1:.09,signal)
    const axis=unit(sub(b0,a0))
    for (const end of [a,b]) {
      const p=path[end], dir=mul(axis,end===a?1:-1)
      const r=source(end)?.071:.044
      parts.rod(add(p,mul(dir,r*.84)),add(p,mul(dir,r+.018)),.016,.12)
      parts.rod(add(p,mul(dir,r+.017)),add(p,mul(dir,r+.022)),.0165,.96)
    }
  })
}

// Each horizontal cross-section is a branch of the tenth root of 1+t exp(iu).
export function rosette({sweep},parts) {
  const radius=.813
  const leaf = (s,v) => {
    const t=levelAt(v)
    const a=tau*s, theta=a+t*sin(a)
    const x=1+t*cos(theta), y=t*sin(theta)
    return polar(atan2(y,x)/10,radius*hypot(x,y)**.1,.106-.312*v)
  }
  // Loft the level curves. Use the same seed petal ten times by symmetry.
  const around=86, layers=15
  // Place rows exactly on the inspection cuts. The very last part, near
  // t = 1, has the largest change in projected radius per unit of t.
  const heights=Array.from({ length:layers+1 }, (_,i)=>i/layers)
  for(const depth of depths) heights[Math.round(depth*layers)]=depth
  const rows=[]
  for(let i=0;i<=layers;i++)for(let j=0;j<=around;j++) {
    const v=heights[i], s=j/around
    const tangent=sub(leaf(s+.0001,max(v,.001)),leaf(s-.0001,max(v,.001)))
    const meridian=sub(leaf(s,v+.0001),leaf(s,v-.0001))
    const n=unit(cross(meridian,tangent))
    rows.push([leaf(s,v),n,.64+.24*v,i%2===0?-.41:-.58])
  }
  for (let i=0;i<10;i++){
    const phase=tau*i/10, c=cos(phase), d=sin(phase)
    const rotate=([x,y,z])=>[x*c-y*d,x*d+y*c,z]
    const root=rotate(leaf(0,0))
    parts.sphere(root,.029,1,.76)
    let k=0
    parts.grid(layers,around,(u)=>{
      const [p,n,light,tone]=rows[k++]
      const v=heights[Math.round(u*layers)]
      parts.values.push(...rotate(p),light,...rotate(n),tone,...root,-1-v)
    })
    for (let j=0;j<4;j++) {
      const petal = s => rotate(leaf(s,depths[j]))
      sweep(i*4+j,petal,j===3?.0085:.0049,j===3?1:.08)
    }
  }
  sweep(40,t=>polar(tau*t,.812,-.206),.004,1)
  sweep(41,t=>polar(tau*t,.94,-.206),.006,.05)
  for(let i=0;i<100;i++){
    const a=tau*i/100
    parts.rod(polar(a,i%5===0?.91:.927,-.206),polar(a,.94,-.206),i%5===0?.0038:.0021,i%10===0?1:.04)
  }
}

// Secondary solids sit at the joints. Their vertex positions contract toward
// their individual anchors when the corresponding structure comes apart.
function fittings() {
  const values=[], indices=[]
  function grid(n,m,build){
    const base=values.length/12
    for(let i=0;i<=n;i++) for(let j=0;j<=m;j++) {
      build(i/n,j/m)
      if(i<n && j<m) {
        const a=base+i*(m+1)+j, b=a+m+1
        indices.push(a,b,a+1,b,b+1,a+1)
      }
    }
  }
  function sphere(p,r,metal,signal=0,axis=Z,h=r,anchor=p) {
    const [x,y]=frame(axis)
    grid(16,8,(u,v)=>{
      const a=u*tau,b=(v-.5)*PI
      const radial=add(mul(x,cos(a)),mul(y,sin(a)))
      const n=unit(add(mul(radial,h*cos(b)),mul(axis,r*sin(b))))
      const pos=add(p,add(mul(radial,r*cos(b)),mul(axis,h*sin(b))))
      values.push(...pos,.94,...n,metal,...anchor,signal)
    })
  }
  function rod(a,b,r,metal) {
    const [x,y]=frame(unit(sub(b,a)))
    const anchor=blend(a,b,.5)
    grid(1,6,(u,v)=>{
      const normal=add(mul(x,cos(tau*v)),mul(y,sin(tau*v)))
      const pos=add(blend(a,b,u),mul(normal,r))
      values.push(...pos,.92,...normal,metal,...anchor,0)
    })
  }
  function bearing(p,axis,r,lit) {
    const [x,y]=frame(axis)
    const along=k=>add(p,mul(axis,r*k))
    sphere(p,r,lit?.94:-.48,0,axis,r*.775)
    for (const side of [-1,1]) {
      const rim=along(side*.605)
      arc(t=>add(rim,add(mul(x,r*.637*cos(t*tau)),mul(y,r*.637*sin(t*tau)))),r*.081,lit?1:.14,20,0,p)
      sphere(along(side*.755),r*.486,lit?1:-.81,lit?2:0,axis,.138*r,p)
    }
  }
  function arc(path,r,metal,samples=112,signal=0,anchor) {
    grid(samples,6,(u,v)=>{
      const a=v*tau
      const p=path(u)
      const dir=unit(sub(path(u+.0001),path(u-.0001)))
      const [x,y]=frame(dir)
      const n=add(mul(x,cos(a)),mul(y,sin(a)))
      values.push(...add(p,mul(n,r)),1,...n,metal,...(anchor||p),signal)
    })
  }
  return { values, indices, sphere, arc, rod, bearing, grid }
}

const camera = `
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
`
const sweepShader = `#version 300 es
${camera}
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
`

const fittingShader = `#version 300 es
${camera}
layout(location=0) in vec4 position;
layout(location=1) in vec4 normal;
layout(location=2) in vec4 origin;
uniform float assembly;
void main(){
  project(mix(origin.xyz,position.xyz,assembly),normal.xyz,vec4(normal.w,position.w,origin.w,0.));
}
`

// Pigmented plaster under a large diffuse source. Stipple, contour lines and
// two inks echo the opening print. The ochre inlays retain their meaning in
// the game and the graph even when the light or viewpoint changes.
const material = `#version 300 es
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
`

export function createArtwork(canvas) {
  const gl=canvas.getContext('webgl2',{alpha:true,antialias:true,depth:true,premultipliedAlpha:true,powerPreference:'low-power'})
  if (!gl) return null
  const release=[]
  let stopped=false
  let sync=null
  function free() {
    if(!sync) return true
    if (gl.clientWaitSync(sync,0,0)===gl.TIMEOUT_EXPIRED) return false
    gl.deleteSync(sync)
    sync=null
    return true
  }
  function dispose() {
    if (stopped) return
    stopped=true
    if(sync) gl.deleteSync(sync)
    for(const fn of release.reverse()) fn()
  }
  function allocate(name) {
    const obj=gl['create'+name]()
    if(!obj) throw Error('Unable to allocate '+name)
    release.push(()=>gl['delete'+name](obj))
    return obj
  }
  function program(vertex) {
    const id=allocate('Program')
    for(const [type,src] of [[gl.VERTEX_SHADER,vertex],[gl.FRAGMENT_SHADER,material]]){
      const sh=gl.createShader(type)
      gl.shaderSource(sh,src)
      gl.compileShader(sh)
      gl.attachShader(id,sh)
      gl.deleteShader(sh)
      if(!gl.getShaderParameter(sh,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(sh))
    }
    gl.linkProgram(id)
    if(!gl.getProgramParameter(id,gl.LINK_STATUS))throw Error(gl.getProgramInfoLog(id))
    const uniforms={id}
    for(let i=0;i<gl.getProgramParameter(id,gl.ACTIVE_UNIFORMS);i++){
      const {name}=gl.getActiveUniform(id,i)
      uniforms[name]=gl.getUniformLocation(id,name)
    }
    return uniforms
  }
  function buffer(target,values){
    gl.bindBuffer(target,allocate('Buffer'))
    gl.bufferData(target,values,gl.STATIC_DRAW)
  }
  function vao(){
    const obj=allocate('VertexArray')
    gl.bindVertexArray(obj)
    return obj
  }
  try {
    const body=program(sweepShader)
    const solid=program(fittingShader)
    const steps=168, sides=8
    const base=vao()
    const counts = []
    const strips = []
    for(const skip of [1,12,steps,2,4]) {
      const offset=strips.length*2
      for(let i=0;i<steps;i+=skip)for(let j=0;j<sides;j++){
        const p=i*sides+j,q=i*sides+(j+1)%sides
        strips.push(p,q,p+sides*skip,q,q+sides*skip,p+sides*skip)
      }
      counts.push([strips.length-offset/2,offset])
    }
    buffer(gl.ELEMENT_ARRAY_BUFFER,new Uint16Array(strips))
    const builders=[sculpture,bell,network,rosette]
    const models=[]
    function modelAt(k) {
      if(models[k]) return models[k]
      const make=builders[k]
      const mesh=surface(steps), pieces=fittings()
      make(mesh,pieces)
      const map=allocate('Texture')
      gl.bindTexture(gl.TEXTURE_2D,map)
      gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA32F,steps+1,bands*3,0,gl.RGBA,gl.FLOAT,mesh.data)
      gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.NEAREST)
      gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.NEAREST)
      const joints=vao()
      buffer(gl.ARRAY_BUFFER,new Float32Array(pieces.values))
      for(let i=0;i<3;i++) {
        gl.enableVertexAttribArray(i)
        gl.vertexAttribPointer(i,4,gl.FLOAT,false,48,16*i)
      }
      buffer(gl.ELEMENT_ARRAY_BUFFER,new Uint32Array(pieces.indices))
      return models[k]={map, joints, count:pieces.indices.length}
    }
    gl.useProgram(body.id)
    gl.uniform1i(body.shape,0)
    gl.uniform1i(body.sides,sides)
    gl.uniform1f(body.intervals,steps)
    gl.enable(gl.DEPTH_TEST)
    gl.depthFunc(gl.LEQUAL)
    gl.clearColor(0,0,0,0)
    const poses=[[-.15,.095,-.47],[-.52,.38,-.37],[-.40,.26,-.27],[-.42,-.22,.28]]
    function render({progress=0,time=0,pointerX=0,pointerY=0,spinX=0,spinY=0,centerX=.5,centerY=.5,scale=.82,study}={}) {
      if(stopped || gl.isContextLost())return
      const w=gl.drawingBufferWidth, h=gl.drawingBufferHeight
      if(!(w&&h)) return
      const phase=clamp(progress)*3, from=min(2,Math.floor(phase)), local=phase-from
      const active = local < .5 ? from : from+1
      const model=modelAt(active)
      const distance=2*min(local,1-local)
      const unfold=smooth((distance-.23)/.714)
      const transition=smooth((local-.045)/.91)
      const spread=4*transition*(1-transition)
      const [x,y,z]=study && active===0 && study[1]===1 ? [0,0,0] :
        study && active===1 && study[1] ? [-.42,-.57,-.18] :
        poses[from].map((v,i)=>mix(v,poses[from+1][i],transition))
      const turn=rotation(x+spinX+pointerY*.16+.083*sin(time*.27)+spread*.19,
        y+spinY+pointerX*.24+.149*sin(time*.185)+spread*.47,
        z+.058*sin(time*.134)-spread*.33)
      const projected=min(w,h)*scale*(1+.095*spread+.15*unfold*(1-unfold)*4)
      const prepare=site=>{
        gl.useProgram(site.id)
        gl.uniformMatrix3fv(site.turn,false,turn)
        gl.uniform2f(site.center,centerX*2-1,1-centerY*2)
        gl.uniform2f(site.size,projected/w,projected/h)
        gl.uniform1f(site.time,time)
        if(study) gl.uniform4fv(site.study,study)
        else gl.uniform4f(site.study,-1,0,0,0)
      }
      gl.viewport(0,0,w,h)
      gl.clear(gl.COLOR_BUFFER_BIT|gl.DEPTH_BUFFER_BIT)
      prepare(body)
      gl.bindVertexArray(base)
      gl.activeTexture(gl.TEXTURE0)
      gl.bindTexture(gl.TEXTURE_2D,model.map)
      gl.uniform1f(body.unfold,unfold)
      gl.uniform1f(body.bridge,from)
      gl.uniform1f(body.scroll,local)
      gl.uniform1f(body.fluting,active===0?1-unfold:0)
      const detail = !unfold ? active : active===0 && unfold<.78 ? 0 : active===3 && unfold<.65 ? 3 : 4
      const [count,offset]=counts[detail]
      if(unfold<.005 || unfold>.995) gl.enable(gl.CULL_FACE)
      gl.drawElementsInstanced(gl.TRIANGLES,count,gl.UNSIGNED_SHORT,offset,bands)
      gl.disable(gl.CULL_FACE)
      const assembly=1-smooth((distance-.142)/.21)
      if(assembly>.005 && model.count) {
        prepare(solid)
        gl.uniform1f(solid.assembly,assembly)
        gl.bindVertexArray(model.joints)
        gl.drawElements(gl.TRIANGLES,model.count,gl.UNSIGNED_INT,0)
      }
      gl.bindVertexArray(null)
      if(sync) gl.deleteSync(sync)
      sync=gl.fenceSync(gl.SYNC_GPU_COMMANDS_COMPLETE,0)
    }
    return {render,free,dispose}
  } catch(error) {
    dispose()
    throw error
  }
}
