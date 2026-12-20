import { W,H,cx,cy,ink,paper,white,blue,red,tau,cos,sin,abs,PI,clamp,hypot,sqrt,mix,curve,ease,range,min,max,exp } from './drawing.mjs'
import { broadcast, exception, game, petals, prism } from './studies.mjs'
import { instrument } from './plates.mjs'

const center={color:white,size:96,tracking:-.034}

function opening(d,n,t) {
  const {pen,sheet,rosette,photo,dust,text,caption,arc,glow,line,dot}=d
  if(n<17) {
    sheet(paper)
    const p=n/16
    rosette(cx,cy,58,p,.15*(1-curve(p)))
    return
  }
  if(n<54){
    photo('chalk',.24)
    dust(t,[607,342],.8)
    const p=range(n,16,51)
    arc(805,470,390,.51,.51+tau*p,'#ffecbc',2.2,.88)
    const angle=.51+tau*p
    const tip=[805+390*cos(angle),470+390*sin(angle)]
    const arm=[805+110*cos(angle),470+110*sin(angle)]
    line(arm,tip,white,1.3,1-p)
    dot(...tip,4.6,white,1-p)
    text('Where does',cx,cy,{...center,opacity:range(n,16,20)})
  }else if(n<85){
    photo('seminar',.23)
    dust(t,[737,525],.87)
    text('a proof',cx,cy,center)
  }else if (n<118) {
    photo('skywatch',.18)
    const t0=(n-85)/33
    const stars=[[932,78],[742,212],[546,111],[474,290],[200,333],[985,227],[1340,113],[1625,334]]
    for(const [i,[x,y]] of stars.entries()) {
      const appear=ease(t0*2.7-i*.185)
      if(i) {
        const [u,v]=stars[i-1]
        line([u,v],[mix(u,x,appear),mix(v,y,appear)],'#c0d7fa',1.22,.67*appear)
      }
      dot(x,y,3.8*appear,white)
      glow(x,y,21,'#c4daec',appear*.36)
    }
    text('begin?',cx,cy,center)
  } else if(n<139) {
    photo('limb')
    const p=(n-118)/21
    const theta=-PI/2-.16+.26*p
    arc(1528,8632,8177,-PI/2-.238,theta,'#dfe9ff',1.6,.59)
    const pos=[1528+8177*cos(theta),8632+8177*sin(theta)]
    dot(...pos,4,white)
    glow(...pos,34,'#cde9ff',.91)
    glow(1456,505,127+71*p,'#ffa658',p*.45)
  } else if(n<154) {
    photo('sphere',.08)
    const p=(n-139)/15
    for(let i=0;i<5;i++){
      const radius=1286-i*62
      arc(953,1630,radius,-PI*.81,-PI*(.82-.63*ease(p-.07*i)),white,1.4,.78)
    }
  } else {
    photo('observatory',.1)
    const u=(n-154)/18
    for(let i=0;i<7;i++) {
      const a=i/7*tau+.4*u
      const x=cx+319*cos(a), y=542+319*sin(a)
      arc(cx,542,315+i*18,a,a+.43,white,2.4,.64)
      dot(x,y,4.8,white)
    }
    dust(u,[462,323],.6)
  }
}

function threshold(d,n) {
  const {photo,text,pen,line,dot,caption}=d
  const p=(n-316)/31
  if(n<346){
    photo('thread',.04)
    const pin=[716,561]
    const branches=[[1785,617],[528,1080],[1467,398],[192,367]]
    for(const [i,[x,y]] of branches.entries()){
      const q=ease(p*1.77-.22*i)
      line(pin,[mix(716,x,q),mix(561,y,q)],'#ffde87',2.8,.66)
    }
    d.arc(...pin,18+72*p,0,tau,'#fff6d8',1.65,1-p)
  } else {
    photo('delta',.19)
    const p=(n-346)/14
    for(let i=0;i<90;i++) {
      const a=i*.595
      const x=78+1755*((i*.618)%1)
      const y=cy+473*sin(a)
      dot(x,y,p*4.5,white,clamp(2*p-i*.009))
    }
  }
}

function flowers(d,n) {
  const {photo,text,dust,glow,sheet}=d
  const p=(n-600)/120
  const t=(n-600)/30
  if(n<641) {
    photo('bloom',.09+.34*range(n,607,641))
    petals(d,t-1.11,10,.03,range(n,603,632))
  } else if (n<702) {
    photo('print-wide',.21)
    const k=n<654?10:n<669?14:n<682?20:n<693?26:34
    petals(d,t,k,.03,.87)
    text('How little',cx,cy-71,{...center,size:64})
    text('area can they',cx,cy,{...center,size:64})
    text('enclose?',cx,cy+71,{...center,size:64})
  } else {
    sheet('#0c214f')
    const k=[32,26,18,14,12,10][Math.floor((n-702)/3)]
    petals(d,t,k,.03,1)
  }
}

function coda(d,n,t) {
  const {photo,dust,text,caption,rosette,pen,sheet,arc,dot}=d
  if(n<763) {
    photo(n<753?'observatory':'bloom')
    if(n>=753) petals(d,t,10,.03,.71)
    else dust(t)
  } else if(n<790) {
    photo('thread')
  } else if(n<801) {
    photo('delta',.05)
  } else if(n<815) {
    photo('mountain')
    dust(t,[443,500],.88)
  } else if(n<840) {
    photo('skywatch',.1)
    const p=clamp((n-815)/24)
    for(const [x,y,z,rate] of d.motes){
      if(y>.71) continue
      dot(x*W,y*H,.75+1.35*z,white,range(p,rate-.17,rate+.05)*(.55+.35*sin(t*4+10*x)))
    }
  } else if(n<879) {
    photo('seminar',.20)
    dust(t,[498,344])
    text('A question',cx,cy-35,{...center,size:83,opacity:range(n,840,844)})
    text('can start anywhere.',cx,cy+55,{...center,size:83,opacity:range(n,849,854)})
  } else if(n<913) {
    photo('chalk',.32)
    dust(t,[340,605])
    text('A proof',cx,cy,{...center,size:91})
  } else if(n<960) {
    sheet(paper)
    const p=range(n,914,926)
    const disappear=1-range(n,953,960)
    text('A proof',cx,cy-62*p,{size:91,opacity:disappear})
    text('should be open to everyone.',cx,cy+55,{size:88,opacity:p*disappear})
  } else {
    sheet(paper)
    const progress=ease((n-960)/27)
    const fade=1-range(n,1060,1078)
    pen.save()
    pen.globalAlpha=fade
    rosette(cx,384,54,clamp((n-959)/27),.15*(1-progress),blue)
    text('CONJECTURE LAB',cx,567+15*(1-progress),{size:99,tracking:.081,opacity:progress})
    text('Jaime Nistal with OpenAI Codex',cx,680,{font:'sans',size:36,tracking:-.016,opacity:range(n,975,998)})
    pen.restore()
  }
}

export async function expose(d,n) {
  const t=n/30
  d.pen.reset()
  if(instrument(n)) await d.insert(n)
  else if(n<172) opening(d,n,t)
  else if(n<316) exception(d,(n-212)/30)
  else if(n<360) threshold(d,n)
  else if(n<480) broadcast(d,(n-360)/30)
  else if(n<501) prism(d,(n-480)/30)
  else if(n<600) game(d,(n-501)/30)
  else if(n<720) flowers(d,n)
  else coda(d,n,t)
  d.grainAt(n,.046)
  return d.canvas
}
