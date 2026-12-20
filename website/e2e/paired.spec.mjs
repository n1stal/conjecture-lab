import { test, expect } from '@playwright/test'
import AxeBuilder from '@axe-core/playwright'
import records from '../../research/brainfreeze-weight-repacking/receipts/records.json' with {type:'json'}

const url='/notebooks/two-copies/'
const total=page=>page.locator('[data-stage=total]')
const button=(page,name)=>page.getByRole('button',{name,exact:true})
const pixels=page=>page.locator('.paired-stage canvas').evaluate(canvas=>{
  const ctx=canvas.getContext('2d')
  const rgba=ctx.getImageData(0,0,canvas.width,canvas.height).data
  let dark=0,sig=0
  for(let i=0;i<rgba.length;i+=44) {
    if(rgba[i+3]>100)dark++
    sig=(Math.imul(sig,31)+rgba[i]+rgba[i+2]+rgba[i+3])>>>0
  }
  return dark>140 ? sig : 0
})
test.use({ reducedMotion:'reduce' })
test('the 597 matching tensor records, keyboard rotation and digest are readable',async({page})=>{
  const errors=[]
  page.on('pageerror',err=>errors.push(err.message))
  await page.goto(url)
  const canvas=page.locator('.paired-stage canvas')
  await expect(canvas).toBeVisible()
  await page.evaluate(()=>document.fonts.ready)
  const home=await pixels(page)
  expect(home).not.toEqual(0)
  await canvas.press('ArrowLeft')
  await expect.poll(()=>pixels(page)).not.toEqual(home)
  await button(page,'Reset viewing angle').click()
  await expect.poll(()=>pixels(page)).toEqual(home)
  await page.getByText('Compare the records',{exact:true}).click()
  const slider=page.getByRole('slider',{name:'Tensor number'})
  const values=page.locator('.paired-name strong')
  await expect(slider).toHaveValue('1')
  await expect(button(page,'Previous tensor')).toBeDisabled()
  await expect(values).toHaveText(records[0][1])
  await button(page,'Next tensor').click()
  await expect(values).toHaveText(records[1][1])
  await slider.press('End')
  await expect(button(page,'Next tensor')).toBeDisabled()
  await expect(slider).toHaveValue('597')
  await page.getByText('SHA-256 of both arrays',{exact:true}).click()
  for(const n of [597,594,310,1]) {
    const [,key,kind,dims,size,digest]=records[n-1]
    await slider.fill(String(n))
    await expect(values).toHaveText(key)
    await expect(page.locator('.paired-properties')).toHaveText(
      dims.join(' × ')+' · '+kind+' · '+size.toLocaleString('en-US')+' bytes')
    await expect(page.locator('.paired-detail code')).toHaveText(digest)
  }
  await expect.poll(()=>pixels(page)).not.toEqual(home)
  const findings=await new AxeBuilder({page}).include('.paired').analyze()
  expect(findings.violations).toEqual([])
  expect(errors).toEqual([])
})

test('the two storage changes and loader costs add up at each step', async({page})=>{
  await page.goto(url+'#balance')
  const prev=button(page,'Previous calculation'),next=button(page,'Next calculation')
  await expect(next).toBeDisabled()
  await expect(total(page)).toHaveText('92,272,943 B')
  for(const [amount,delta,pending] of [['92,267,199','110,690',1],['92,261,485','116,404',2],
      ['92,319,687','58,202',3],['92,377,889','0',4]]) {
    await prev.click()
    await expect(total(page)).toHaveText(amount+' B')
    await expect(page.locator('.paired-net span:last-child')).toHaveText(delta)
    await expect(page.locator('.paired-bars .pending')).toHaveCount(pending)
  }
  await expect(prev).toBeDisabled()
  for(let i=0;i<4;i++)await next.click()
  await expect(total(page)).toHaveText('92,272,943 B')
  await page.getByText('Compare the files',{exact:true}).click()
  await expect(page.locator('.hp-table table')).toBeVisible()
  await expect(page.locator('#limits')).toContainText('818,833 bytes short')
  for(const width of [320,375,430,800,1024,1440]) {
    await page.setViewportSize({width,height:760})
    const deltas=await page.evaluate(()=>[document.documentElement,...document.querySelectorAll(
      '.paired-ledger,.paired-net,.paired-readout,.paired-step,.hp-table,.hp-title h1,.paired-bars li'
    )].map(e=>e.scrollWidth-e.clientWidth))
    expect(Math.max(...deltas),'width '+width).toBeLessThan(2)
  }
})

test('direct evidence and both studies are available without scripting',async({browser,baseURL})=>{
  const page=await browser.newPage({baseURL,javaScriptEnabled:false,viewport:{width:320,height:680}})
  try {
    await page.goto('/notebooks/')
    const link=page.getByRole('link',{name:/Two copies of one model/})
    await expect(link).toHaveAttribute('href',url)
    await link.click()
    await expect(page.locator('.paired-stage img')).toBeVisible()
    await expect(page.locator('.paired-stage canvas')).toBeHidden()
    expect(await page.locator('.paired-stage img').evaluate(img=>img.naturalWidth)).toBe(1200)
    await expect(total(page)).toHaveText('92,272,943 B')
    await expect(page.getByRole('link',{name:'Reproduce the experiment'})).toHaveAttribute('href',
      /^https:\/\/github.com\/n1stal\/conjecture-lab\/blob\/[0-9a-f]{40}\/research\/brainfreeze-weight-repacking\/README.md$/)
    await page.getByText('Compare the records',{exact:true}).click()
    await expect(page.getByRole('link',{name:'Full inventory'})).toBeVisible()
    await page.getByRole('link',{name:'earlier experiment'}).click()
    await expect(page.getByRole('link',{name:'follow-up experiment'})).toHaveAttribute('href',url)
  } finally { await page.context().close() }
})
