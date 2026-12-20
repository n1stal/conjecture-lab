// Each plate starts from |z^n - 1| < 1, for n=5 or n=10. The etched rings
// are contours of the same polynomial. The indigo plates take a second,
// scalloped impression in the coordinates of the pigment. A fine foreground
// plate uses the tenth-degree curves with no scalloping.
const vertex=`#version 300 es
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
}`

const colorant=`#version 300 es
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
}`

const page=`#version 300 es
precision highp float;
void main(){
  vec2 a=vec2(gl_VertexID%2,gl_VertexID/2);
  gl_Position=vec4(a*2.-1.,0.,1.);
}`

const fragment=`#version 300 es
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
  // Space the cuts logarithmically in 1-t² to expose the inner structure.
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
}`

function fibreTile() {
  const values = new Uint8Array(256*256*4)
  let state=61913
  for(let i=0;i<values.length;i++) {
    state=(Math.imul(state,1664525)+1013904223)>>>0
    values[i]=state>>>24
  }
  return values
}

export function createPrint(gl) {
  const programs=[],vao=gl.createVertexArray(),texture=gl.createTexture()
  const atlas=gl.createTexture()
  let disposed=false, sheetWidth=0, sheetHeight=0
  function dispose() {
    if(disposed)return
    disposed=true
    for(const program of programs)gl.deleteProgram(program)
    gl.deleteVertexArray(vao);gl.deleteTexture(texture);gl.deleteTexture(atlas)
  }
  function compile(vertex,fragment){
    const program=gl.createProgram()
    programs.push(program)
    for(const [type,src] of [[gl.VERTEX_SHADER,vertex],[gl.FRAGMENT_SHADER,fragment]]){
      const shader=gl.createShader(type)
      gl.shaderSource(shader,src);gl.compileShader(shader);gl.attachShader(program,shader)
      gl.deleteShader(shader)
      if(!gl.getShaderParameter(shader,gl.COMPILE_STATUS))throw Error(gl.getShaderInfoLog(shader))
    }
    gl.linkProgram(program)
    if(!gl.getProgramParameter(program,gl.LINK_STATUS))throw Error(gl.getProgramInfoLog(program))
    const u={}
    for(const k of ['pass','viewport','plate','state','time','journey','fibres','hand','printMode','grid','impressions'])u[k]=gl.getUniformLocation(program,k)
    return {program,u}
  }
  try{
    const paper=compile(page,fragment)
    const petals=compile(vertex,colorant)
    gl.activeTexture(gl.TEXTURE0)
    gl.bindTexture(gl.TEXTURE_2D,texture)
    gl.texImage2D(gl.TEXTURE_2D,0,gl.RGBA,256,256,0,gl.RGBA,gl.UNSIGNED_BYTE,fibreTile())
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR)
    gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.LINEAR)
    function draw({time=0,journey=0,pointerX=0,pointerY=0}={}) {
      if(disposed||gl.isContextLost())return
      const w=gl.drawingBufferWidth,h=gl.drawingBufferHeight
      if(!w||!h)return
      gl.viewport(0,0,w,h)
      const span=Math.max(w,h)/Math.min(w,h)
      gl.disable(gl.CULL_FACE);gl.disable(gl.DEPTH_TEST);gl.disable(gl.BLEND)
      const columns=w<1.22*h?2:w<2.38*h?3:4
      gl.useProgram(paper.program);gl.bindVertexArray(vao)
      gl.activeTexture(gl.TEXTURE0);gl.bindTexture(gl.TEXTURE_2D,texture)
      const u=paper.u
      gl.uniform1i(u.fibres,0)
      gl.uniform2f(u.viewport,w,h)
      gl.uniform2f(u.grid,columns,12/columns)
      gl.activeTexture(gl.TEXTURE1)
      gl.bindTexture(gl.TEXTURE_2D,atlas)
      if(sheetWidth!==w||sheetHeight!==h){
        // The print covers the full target. On the first draw at each size
        // bake the twelve pigment impressions before laying the ground.
        gl.uniform1i(u.pass,3)
        gl.drawArrays(gl.TRIANGLE_STRIP,0,4)
        gl.copyTexImage2D(gl.TEXTURE_2D,0,gl.RGB,0,0,w,h,0)
        gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MIN_FILTER,gl.LINEAR)
        gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_MAG_FILTER,gl.LINEAR)
        gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_S,gl.CLAMP_TO_EDGE)
        gl.texParameteri(gl.TEXTURE_2D,gl.TEXTURE_WRAP_T,gl.CLAMP_TO_EDGE)
        sheetWidth=w;sheetHeight=h
      }
      gl.uniform1i(u.pass,0)
      gl.drawArrays(gl.TRIANGLE_STRIP,0,4)
      gl.enable(gl.BLEND)
      gl.blendFuncSeparate(gl.SRC_ALPHA,gl.ONE_MINUS_SRC_ALPHA,gl.ONE,gl.ONE_MINUS_SRC_ALPHA)
      gl.useProgram(petals.program)
      const v=petals.u
      gl.uniform2f(v.grid,columns,12/columns)
      gl.uniform2f(v.viewport,w,h)
      gl.uniform1f(v.time,time)
      gl.uniform1f(v.journey,journey)
      gl.uniform2f(v.hand,pointerX,pointerY)
      gl.uniform1i(v.impressions,1)
      let n=0
      function plate(x,y,r,angle,alpha,depth,dir=1,arms=10,dress=1){
        gl.uniform2f(v.printMode,arms,dress)
        gl.uniform4f(v.plate,x,y,r,angle)
        gl.uniform4f(v.state,n++,alpha,depth,dir)
        gl.drawArraysInstanced(gl.TRIANGLE_STRIP,0,58,2*arms)
      }
      const radius=.94+.30*span
      plate(0,0,radius*1.55,.29,.57,.05,-1,10,.5)
      plate(.04,-.03,radius*1.18,.076,.78,.14,1,10,.95)
      plate(0,0,radius*.92,.29,.86,.32,-1,10,1.35)
      for(const s of [-1,1]){
        plate(s*span*.94,-s*.05,.75,.48+s*.27,.88,.50,1,5,1.35)
        plate(s*span*.64,s*1.021,.76,.14,.82,.59,-1,5,1.1)
        plate(s*span*.53,-s*.965,.60,.0,.76,.73,1,5,.9)
      }
      plate(-.03,.024,radius,.16,.84,.79,1,10,1.17)
      plate(.02,.012,radius*.65,.465,.53,1.,-1,10,0.)
      gl.useProgram(paper.program)
      gl.uniform1i(u.pass,2)
      gl.drawArrays(gl.TRIANGLE_STRIP,0,4)
      gl.disable(gl.BLEND)
      gl.bindTexture(gl.TEXTURE_2D,null);gl.activeTexture(gl.TEXTURE0)
      gl.bindTexture(gl.TEXTURE_2D,null);gl.bindVertexArray(null)
    }
    return {draw,dispose}
  }catch(e){dispose();throw e}
}
