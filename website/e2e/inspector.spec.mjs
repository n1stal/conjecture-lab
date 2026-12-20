import { test, expect } from '@playwright/test'
import AxeBuilder from '@axe-core/playwright'
import sharp from 'sharp'

test.use({ reducedMotion:'reduce' })
async function open(page) {
  await page.goto('/#roots')
  await page.evaluate(() => document.fonts.ready)
  await page.locator('#roots .study-open').click()
  const modal=page.getByRole('dialog',{name:'Mathematical models'})
  await expect(modal).toBeVisible()
  return modal
}

test('the models change with each experiment and keep their own selection',async({page})=>{
  test.slow()
  const errors=[]
  page.on('pageerror',e=>errors.push(e.message))
  const viewer=await open(page)
  const panel=viewer.locator('.model-text:visible')
  const next=viewer.getByRole('button',{name:'Next model'})
  const radio=name=>viewer.getByRole('radio',{name,exact:true})
  const readout=panel.locator('[data-reading]:visible')
  await radio('Level 2').check()
  await expect(readout).toContainText('0.93874')
  await page.keyboard.press('ArrowRight')
  await expect(radio('Level 3')).toBeChecked()
  await expect(readout).toContainText('0.99623')
  const violations=await new AxeBuilder({page}).include('.inspector').analyze()
  expect(violations.violations).toEqual([])
  await next.click()
  for(const [i,n] of [12,24,26,0].entries()){
    await radio('Round '+(i+1)).check()
    await expect(readout.locator('strong')).toHaveText(n+' messages')
  }
  await next.click()
  await radio('Local').check()
  await expect(readout).toContainText('41 of 42')
  await expect(readout).toContainText('Inputs (0, 1)')
  // Check real pixels as well as layout and accessibility. An empty canvas
  // with the right dimensions or a missed update should fail this check.
  async function pigments() {
    const target=viewer.locator('.inspect-target')
    await target.locator('img').evaluateAll(imgs=>Promise.all(imgs.map(img=>img.decode())))
    const png=await target.screenshot({animations:'disabled'})
    const { data }=await sharp(png).removeAlpha().resize(360,360,{fit:'contain',background:'#f9f8f3'}).raw().toBuffer({resolveWithObject:true})
    let red=0,ink=0
    for(let i=0;i<data.length;i+=3){
      const [r,g,b]=[data[i],data[i+1],data[i+2]]
      if(r>125 && g<105 && g<.48*r && b<.36*r)red++
      if(b>r*1.35 && r<120)ink++
    }
    return {red,ink}
  }
  const local=await pigments()
  expect(local.ink).toBeGreaterThan(300)
  await radio('Quantum').check()
  await expect(readout).toContainText('42 of 42')
  const entangled=await pigments()
  expect(entangled.ink).toBeGreaterThan(300)
  expect(local.red).toBeGreaterThan(entangled.red+25)
  await next.click()
  await radio('Centerline').check()
  await expect(readout).toContainText('Three crossings')
  await next.click()
  await expect(radio('Level 3')).toBeChecked()
  await page.keyboard.press('Escape')
  await expect(viewer).toBeHidden()
  await expect(page.locator('#roots .study-open')).toBeFocused()
  expect(errors).toEqual([])
})

test('without WebGL the engraved plates still respond at small phone sizes',async({page})=>{
  await page.setViewportSize({width:320,height:568})
  await page.addInitScript(()=>{
    const context=HTMLCanvasElement.prototype.getContext
    HTMLCanvasElement.prototype.getContext=function(k,...a){return k.startsWith('webgl') ? null : context.call(this,k,...a)}
  })
  const viewer=await open(page)
  await expect(viewer.locator('.inspector-tools')).toBeHidden()
  for(const [shape,setting] of [[3,'Level 4'],[2,'Round 4'],[1,'Quantum'],[0,'Centerline']]){
    const radio=viewer.getByRole('radio',{name:setting})
    await radio.check()
    const img=viewer.locator('.inspect-target img')
    await expect(img).toHaveAttribute('src','/images/artwork-'+shape+'-'+await radio.inputValue()+'.webp')
    await img.evaluate(el=>el.decode())
    expect(await viewer.evaluate(el=>el.scrollWidth-el.clientWidth)).toBeLessThan(2)
    await viewer.getByRole('button',{name:'Next model'}).click()
  }
})
