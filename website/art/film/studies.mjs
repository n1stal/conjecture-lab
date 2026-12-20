import { flood, bellTests, bellScore, petalPoint } from '../../figures/models.mjs'
import { cx,cy,ink,paper,white,blue,red,tau,cos,sin,abs,PI,clamp,hypot,sqrt,mix,curve,ease,range,min,max,exp } from './drawing.mjs'

const graph=flood(4)
const marks=[...bellTests].sort((a,b)=>(a.i-b.i)||(a.j-b.j))
const scores=['local','quantum'].map(k=>bellScore(k).wins)
const gold='#f4ae6a'

// A tip in the array does not repeat the rule. Its neighbours fall away
// in depth, letting the single red mark pull focus without a camera cut.
export function exception(d,t) {
  const {pen,sheet,dot,text}=d
  sheet(paper)
  const open=range(t,0,.68),breakaway=range(t,1.05,2.52)
  const records=[]
  for(let j=-13;j<=13;j++)for(let i=-21;i<=21;i++) {
    const radius=hypot(i,j)
    const phase=radius*.64-3.1*t
    const base=sin(phase)*open
    const height=base*112+(radius?0:293*breakaway)
    const lens=1550/(1550-height-205*breakaway)
    const x=i*68*lens,y=j*68*lens
    const r=5.1*lens
    records.push({i,j,r,x,y,base,height})
  }
  pen.save()
  pen.translate(cx,cy)
  pen.rotate(.26-.142*t)
  for(const p of records.sort((a,b)=>a.height-b.height)) {
    const focus=p.i===0&&p.j===0
    const reduction=1-range(t,2.54,3.55)
    if(focus)continue
    const a=clamp((abs(p.y)-79)/140+range(t,1,1.48))
    const b=1-range(t,1.6+hypot(p.i,p.j)*.03,2.3+hypot(p.i,p.j)*.03)
    dot(p.x,p.y,p.r*(.81+.22*p.base),blue,(.47+.31*p.base)*a*b*reduction)
  }
  pen.restore()
  if(t<1.38){
    text('In a pattern?',cx,cy-5,{size:112,opacity:1-range(t,1.11,1.38)})
  } else {
    const fade=range(t,1.34,1.62)
    const scale=range(t,3.23,3.49)
    const x=cx-245*scale,y=cy+23*scale
    const r=13+10*breakaway+20*scale
    dot(x,y,r,red,fade)
    const shift=2*(1-fade)
    const opt={size:91,opacity:fade*(1-range(t,2.96,3.28))}
    text('Or in a single',cx-60-66*shift,cy,{...opt,align:'right'})
    text('exception?',cx+60+66*shift,cy,{...opt,align:'left'})
  }
}

// The graph and the time and direction of each pulse come from the same
// recurrence as the three-round broadcast in the interactive paper.
export function broadcast(d,t) {
  const {sheet,dot,line,text,caption,arc}=d
  sheet(paper)
  const nodes=Array.from({length:24},(_,i)=>{
    const apex=i%6===5
    const j=5*Math.floor(i/6)+(apex?2:i%6)
    const phase=tau*(j+.98)/20.96-PI/2-.025+.03*sin(t)
    const radius=(apex?262:360)*(1-.057*exp(-2*t))
    return [1337+radius*cos(phase),536+radius*sin(phase)]
  })
  const appear=range(t,-.14,.36)
  const start=.56,interval=.76
  const cm=(t-start)/interval
  for (const [i,j] of graph.edges) {
    const [x,y]=nodes[i], [u,v]=nodes[j]
    line([x,y],[mix(x,u,appear),mix(y,v,appear)],ink,2.65,.71)
  }
  for(const [i,[x,y]] of nodes.entries()) {
    const source=graph.sources.includes(i)
    const wait=.015*i
    const r=ease((t+.1-wait)/.28)
    const active=graph.rounds.slice(0,max(0,Math.floor(cm+.065))).some(p=>p.some(q=>q[1]===i))
    if (source) arc(x,y,24+.9*cos(t*4),0,tau,red,2,r)
    dot(x,y,(source?16:12.4)*r,source?red:active?blue:ink)
  }
  const pos=Math.floor(cm)
  if (pos>=0&&pos<3) {
    const u=cm-pos
    for (const [i,j] of graph.rounds[pos]) {
      const [x,y]=nodes[i], [a,b]=nodes[j]
      const length=hypot(a-x,b-y)
      const off=graph.rounds[pos].some(([m,n])=>m===j&&n===i)?5:0
      const pt=z=>[mix(x,a,z)-(b-y)*off/length,mix(y,b,z)+(a-x)*off/length]
      line(pt(max(0,u-.28)),pt(u),red,4)
      dot(...pt(u),7.5,red)
      if(u>.70)arc(a,b,13+95*(u-.7),0,tau,red,2.3,1-(u-.70)/.3)
    }
  }
  const x=165
  const opts={align:'left',size:101}
  caption('A BROADCAST ON 24 VERTICES',x,274,{align:'left',color:blue})
  text('Four sources.',x,436,opts)
  if(t>.75)text('Three rounds.',x,548,{...opts,opacity:range(t,.75,.93)})
  if(t>2.23)text('One counterexample.',x,696,{align:'left',size:81,font:'italic',color:red,opacity:range(t,2.23,2.47)})
  const p=clamp((t-.05)/.49)
  line([x,336],[x+127*p,336],ink,1.6,.6)
  if(t>=2.72)caption('4 × 3 = 12  <  10 + 4 − 1',x,826,{align:'left',tracking:0,size:28,opacity:range(t,2.72,2.86)})
}

export function prism(d,t) {
  const {pen,photo,line,glow}=d
  photo('prism',.16)
  const u=clamp(t/.68)
  const entrance=[316,521]
  const exit=[1034,557]
  const pt=(a,b,t)=>[mix(a[0],b[0],t),mix(a[1],b[1],t)]
  pen.save()
  pen.globalCompositeOperation='screen'
  const f=range(u,0,.22)
  line([0,567],pt([0,567],entrance,f),'#fffce7',3.3,.82)
  const s=range(u,.21,.65)
  line(entrance,pt(entrance,exit,s),'#ffe9c8',3.5,.9)
  glow(...pt(entrance,exit,s),73,'#ffd191',.53)
  for(let i=0;i<56;i++){
    const a=clamp((u-.56-.0014*i)*3.1)
    const q=pt(exit,[1950,329+4.4*i],a)
    line(exit,q,`hsl(${i*4.83},88%,65%)`,1,.43)
  }
  pen.restore()
}

// Every occupied square is an actual question pair. The initial local
// assignment misses (1,2). The entangled strategy passes that test too.
export function game(d,t) {
  const {dot,arc,text,sheet,caption,line}=d
  const quantum=t>=1.48
  sheet('#0d1525')
  const q=range(t,1.41,1.78)
  const gap=72
  const xy=(i,j)=>[1311+(j-4.5)*gap,cy+(i-4.5)*gap]
  for(let i=0;i<10;i++) for(let j=0;j<10;j++){
    const [x,y]=xy(i,j)
    dot(x,y,2.8,'#74889f')
  }
  for(const [i,a] of marks.entries()) {
    const [x,y]=xy(a.i,a.j)
    const phase=clamp((t-.009*i+.11)/.34)
    const win=a.equal?a.local:1-a.local
    const bright=a.equal?gold:'#ede6d7'
    const size=19.2*ease(phase)
    if(!win) {
      arc(x,y,19+q*48,0,tau,gold,2.4,1-q)
      line([x-9,y-9],[x+9,y+9],gold,3.5,1-q)
      line([x-9,y+9],[x+9,y-9],gold,3.5,1-q)
      dot(x,y,size*q,bright)
      if(quantum) arc(x,y,20+140*(t-1.48),0,tau,gold,1.3,1-range(t,1.51,2.4))
    } else dot(x,y,size,bright)
  }
  const left=165
  caption('THE BELL GAME',left,291,{align:'left',color:'#b8c5e0'})
  const f=range(t,-.1,.64)
  line([left,348],[left+123*f,348],'#ffffef',1.8,.72)
  text(String(scores[Number(quantum)])+' of 42',left,536,{align:'left',color:white,size:159})
  text(quantum?'with entanglement':'with classical play',left,701,{align:'left',color:quantum?gold:white,size:69,font:'italic'})
}

// The explicit boundaries are the n branches of the complex nth root of
// 1+t exp(iu). Only the plotted level changes continuously, never the degree.
export function petals(d,t,degree,offset=0,strong=1) {
  const {pen,dot}=d
  pen.save()
  pen.translate(cx,cy)
  pen.rotate(tau*(.011*t+offset))
  const scale=405+14*sin(t*1.52)
  const cut=clamp((t+1)*1.6)
  for (let k=0;k<degree;k++) {
    pen.save()
    pen.rotate(tau*k/degree)
    for(let i=0;i<6;i++) {
      const level=1-(.56+.032*sin(t*2.7))**(1.44+1.53*i)
      pen.beginPath()
      for(let j=0;j<=126*cut;j++) {
        const [x,y]=petalPoint(degree,level,tau*j/126)
        if (!j) pen.moveTo(x*scale,y*scale)
        else pen.lineTo(x*scale,y*scale)
      }
      pen.strokeStyle=white
      pen.globalAlpha=clamp((.36+.098*i)*strong)
      pen.lineWidth=i===5?2.45:1.55
      pen.stroke()
    }
    dot(scale,0,4.4,white,strong)
    pen.restore()
  }
  pen.restore()
}
