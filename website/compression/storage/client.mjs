import { group, stages } from './measure.mjs'
import { makeRings, paint, project, view } from './drawing.mjs'
import records from '../../../research/brainfreeze-weight-repacking/receipts/records.json' with { type: 'json' }

function mountRings(root) {
  const stage=root.querySelector('.paired-stage')
  const canvas=stage.querySelector('canvas')
  const reset=stage.querySelector('button')
  const fallback=stage.querySelector('img')
  const ctx=canvas.getContext('2d')
  const rings=ctx ? makeRings(records.length) : []
  const details=root.querySelector('.paired-records')
  const slider=details.querySelector('input')
  const steps=details.querySelectorAll('[data-record-step]')
  const position=details.querySelector('.paired-name span')
  const name=details.querySelector('.paired-name strong')
  const props=details.querySelector('.paired-properties')
  const checksum=details.querySelector('code')
  let angle=view.slice(), frame, drag
  function redraw() {
    frame=null
    if (!ctx || !stage.clientWidth) return
    const width=Math.min(1250,Math.ceil(stage.clientWidth*Math.max(1.5,devicePixelRatio)))
    if (canvas.width!==width) canvas.width=canvas.height=width
    else ctx.clearRect(0,0,width,width)
    const active=details.open ? slider.valueAsNumber-1 : -1
    paint(ctx,project(rings,angle),width,active)
    canvas.hidden=false
    fallback.hidden=true
    root.querySelector('.paired-instruction').hidden=false
    reset.hidden=angle.every((n,i)=>n===view[i])
  }
  function schedule() {
    if (!frame) frame=requestAnimationFrame(redraw)
  }
  function show() {
    const n=slider.valueAsNumber
    const [,key,kind,dims,bytes,digest]=records[n-1]
    position.textContent=n+' / '+records.length
    name.textContent=key
    props.textContent=dims.join(' × ')+' · '+kind+' · '+group(bytes)+' bytes'
    checksum.textContent=digest
    slider.setAttribute('aria-valuetext','Record '+n+' of '+records.length+', '+key)
    for (const step of steps) step.disabled=n===1 && step.dataset.recordStep==='-1' ||
      n===records.length && step.dataset.recordStep==='1'
    schedule()
  }
  for(const step of steps) step.addEventListener('click',()=>{
    slider.value=slider.valueAsNumber+Number(step.dataset.recordStep)
    show()
  })
  slider.addEventListener('input',show)
  details.addEventListener('toggle',show)
  show()
  if(!ctx)return
  const restore=()=>{
    angle=view.slice()
    canvas.focus({preventScroll:true})
    schedule()
  }
  reset.addEventListener('click',restore)
  canvas.addEventListener('keydown',e=>{
    if(e.altKey||e.ctrlKey||e.metaKey)return
    if(e.key==='Home') {
      e.preventDefault()
      restore()
      return
    }
    const turn=new Map([['ArrowLeft',[0,-1]],['ArrowRight',[0,1]],['ArrowUp',[1,0]],['ArrowDown',[-1,0]]]).get(e.key)
    if(!turn)return
    e.preventDefault()
    angle[0]+=.16*turn[0]
    angle[1]+=.16*turn[1]
    schedule()
  })
  canvas.addEventListener('pointerdown',e=>{
    if(e.button!==0 || !e.isPrimary || drag)return
    drag={x:e.clientX,y:e.clientY,id:e.pointerId,from:angle.slice()}
    canvas.setPointerCapture(e.pointerId)
  })
  canvas.addEventListener('pointermove',e=>{
    if (e.pointerId!==drag?.id)return
    angle[0]=drag.from[0]-4*(e.clientY-drag.y)/stage.clientWidth
    angle[1]=drag.from[1]+4*(e.clientX-drag.x)/stage.clientWidth
    schedule()
  })
  canvas.addEventListener('lostpointercapture',()=>{drag=null})
  new ResizeObserver(schedule).observe(stage)
}

function balance(root) {
  const readout=root.querySelector('.paired-readout')
  const label=readout.querySelector('[data-stage=label]')
  const total=readout.querySelector('[data-stage=total]')
  const description=readout.querySelector('[data-stage=description]')
  const position=readout.querySelector('[data-stage=position]')
  const rows=root.querySelectorAll('.paired-bars li')
  const controls=readout.querySelectorAll('button')
  const bar=root.querySelector('.paired-sum i')
  const sum=root.querySelector('.paired-net span:last-child')
  const peak=Math.max(...stages.map(d=>d.delta))
  let i=stages.length-1
  function update() {
    const s=stages[i]
    label.textContent=s.label
    total.textContent=group(s.total)+' B'
    description.textContent=s.description
    position.textContent=(i+1)+' / '+stages.length
    rows.forEach((row,n)=>row.classList.toggle('pending',n>=i))
    bar.style.width=100*s.delta/peak+'%'
    sum.textContent=group(s.delta)
    controls[0].disabled=i===0
    controls[1].disabled=i===stages.length-1
  }
  for (const control of controls) control.addEventListener('click',()=>{
    i=Math.max(0,Math.min(stages.length-1,i+Number(control.dataset.stageStep)))
    update()
  })
  update()
}

const article=document.querySelector('.paired')
balance(article)
mountRings(article)

const links=[...article.querySelectorAll('.hp-contents a')].map(a=>[a,document.querySelector(a.hash)])
function heading() {
  const active=links.filter(([,el])=>el.getBoundingClientRect().top<=innerHeight*.45).at(-1)?.[0]
  for(const [a] of links) {
    if(a===active)a.setAttribute('aria-current','location')
    else a.removeAttribute('aria-current')
  }
}
window.addEventListener('scroll',heading,{passive:true})
window.addEventListener('resize',heading)
heading()
