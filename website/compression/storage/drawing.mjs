// Two interlocked tori. Each transverse section is one tensor in loader
// order. Each curve counts one record regardless of its size.
const tau = 2*Math.PI
const { sin, cos, pow, abs } = Math
export const view = [-.755,-.16,-.56]
export const inks = ['#193e72','#9d4e24']
const size = 597
const sides = 48

// A subtly squared paper section twists once on its way around the binding.
export function makeRings(count=size) {
  const rings=[]
  const signpow=t=>Math.sign(t)*pow(abs(t),.67)
  const section=Array.from({length:sides},(_,j)=>{
    const a=tau*j/sides
    return [signpow(cos(a)),signpow(sin(a))]
  })
  for (let ring=0;ring<2;ring++) for (let i=0;i<count;i++) {
    const angle=tau*i/count
    const [C,S]=[cos(angle),sin(angle)]
    const phase=angle*1.5+.15
    const A=cos(phase), B=sin(phase)
    const coords=new Float32Array(3*sides)
    for (let j=0;j<sides;j++) {
      const [x,y]=section[j]
      const r=1+.285*x*A-.164*y*B, f=.285*x*B+.164*y*A
      coords[j*3]=ring===0 ? r*C-.5 : .5-r*C
      coords[j*3+1]=ring===0 ? r*S : f
      coords[j*3+2]=ring===0 ? f : r*S
    }
    rings.push({ring,index:i,coords,points:new Float32Array(2*sides)})
  }
  return rings
}

export function project(rings,[pitch,yaw,roll]=view) {
  const ca=cos(pitch),sa=sin(pitch)
  const cb=cos(yaw),sb=sin(yaw)
  const cc=cos(roll),sc=sin(roll)
  const xx=cc*cb-sc*sa*sb,xy=-sc*ca,xz=cc*sb+sc*sa*cb
  const yx=sc*cb+cc*sa*sb,yy=cc*ca,yz=sc*sb-cc*sa*cb
  const zx=-ca*sb,zy=sa,zz=ca*cb
  for (const item of rings) {
    const {coords,points}=item
    let d=0
    for(let i=0,j=0;i<coords.length;i+=3,j+=2) {
      const x=coords[i],y=coords[i+1],z=coords[i+2]
      const w=zx*x+zy*y+zz*z
      const k=.261/(1-.085*w)
      points[j]=.5+k*(xx*x+xy*y+xz*z)
      points[j+1]=.5+k*(yx*x+yy*y+yz*z)
      d+=w
    }
    item.depth=d/sides
  }
  return rings.sort((a,b)=>a.depth-b.depth)
}

export function paint(ctx,rings,width,focus=-1) {
  ctx.save()
  ctx.lineJoin='round'
  ctx.lineCap='round'
  const trace=p=>{
    ctx.beginPath()
    ctx.moveTo(p[0]*width,p[1]*width)
    for(let i=2;i<p.length;i+=2)ctx.lineTo(p[i]*width,p[i+1]*width)
    ctx.closePath()
  }
  for(const {points,depth,ring,index} of rings) {
    const heavy=index%17===0
    trace(points)
    ctx.globalAlpha=.11
    ctx.fillStyle='#faf9f4'
    ctx.fill()
    ctx.strokeStyle=inks[ring]
    ctx.lineWidth=width*(heavy ? .0018 : .00104)
    ctx.globalAlpha=Math.min(1,(heavy ? .94 : .81)+.13*depth)
    ctx.stroke()
  }
  if(focus>=0)for(const {index,points,ring} of rings) {
    if(index!==focus)continue
    trace(points)
    ctx.globalAlpha=1
    ctx.strokeStyle='#faf9f4'
    ctx.lineWidth=width*.009
    ctx.stroke()
    ctx.strokeStyle=inks[ring]
    ctx.lineWidth=width*.004
    ctx.stroke()
  }
  ctx.restore()
}
