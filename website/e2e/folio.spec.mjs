import { test, expect } from '@playwright/test'
import AxeBuilder from '@axe-core/playwright'
import { paperPdfUrl } from '../lib/corpus.mjs'

const article='/results/outcome-equality-bell-facet/'
const pdf=paperPdfUrl('outcome-equality-bell-facet')
const room = page=>page.getByRole('dialog',{name:'Paper reader'})
const control = (view,label)=>view.getByRole('button',{name:label,exact:true})
const active = page=>page.locator('.folio-sheet')

test.use({ reducedMotion:'reduce' })
async function printed(page,n) {
  await expect(active(page)).toHaveAttribute('data-page',String(n),{timeout:14000})
  await expect(active(page)).not.toHaveAttribute('aria-busy','true')
  await expect(active(page).locator('.textLayer')).not.toBeEmpty()
  await expect(room(page).locator('.folio-head a')).toHaveAttribute('href',pdf+'#page='+n)
  const ink=await active(page).locator('canvas').evaluate(canvas=>{
    const temp=document.createElement('canvas')
    temp.width=temp.height=90
    const ctx=temp.getContext('2d')
    ctx.drawImage(canvas,0,0,90,90)
    const data=ctx.getImageData(0,0,90,90).data
    let dark=0
    for (let i=0;i<data.length;i+=4) if (data[i]<245 && data[i+3]>235) dark++
    return dark
  })
  expect(ink).toBeGreaterThan(45)
}
async function menu(view) {
  const button=control(view,'Guide')
  if (await button.getAttribute('aria-expanded')==='false') await button.click()
  return view.getByRole('navigation',{name:'Paper guide'})
}

test('open a marked passage, read the printed lemma and follow the original line references',async({page})=>{
  const errors=[]
  const downloads=[]
  page.on('pageerror',e=>errors.push(e.message))
  page.on('request',r=>{if (/\/(?:assets\/pdf[^/]+\.js|papers\/[^/]+\/paper\.pdf)$/.test(new URL(r.url()).pathname)) downloads.push(r.url())})
  await page.goto(article+'#passages')
  await page.evaluate(()=>document.fonts.ready)
  await expect(page.getByRole('heading',{name:'Reading guide',exact:true})).toBeInViewport()
  expect(downloads).toEqual([])
  const link=page.getByRole('link',{name:/How perpendicular directions give/})
  await expect(link).toHaveAttribute('href',pdf+'#page=3')
  await link.click()
  const view=room(page)
  await expect(view).toBeVisible()
  await expect(page).toHaveURL(/#passage-3$/)
  await printed(page,3)
  await expect(active(page).locator('.textLayer')).toContainText('Born probabilities and exact optima')
  await expect(active(page).locator('.folio-rule').first()).toBeInViewport()
  expect(downloads.filter(v=>v.endsWith(pdf))).toHaveLength(1)
  expect(downloads.some(v=>v.includes('/assets/pdf.worker-'))).toBe(true)
  const nav=await menu(view)
  const item=nav.locator('[aria-current=location]')
  await expect(item).toContainText('perpendicular')
  await control(nav,'View passage on page 2').click()
  await printed(page,2)
  await expect(page).toHaveURL(/#passage-3-page-2$/)
  await expect(active(page).locator('.folio-rule').first()).toBeInViewport()
  await menu(view)
  await expect(control(nav,'View passage on page 2')).toHaveAttribute('aria-current','page')
  await control(nav,'View passage on page 3').click()
  await printed(page,3)
  await expect(page).toHaveURL(/#passage-3$/)
  await menu(view)
  const sources=item.locator('..').locator('details')
  await sources.locator('summary').click()
  await expect(sources.getByRole('link').first()).toHaveAttribute('href',
    /^https:\/\/github.com\/n1stal\/conjecture-lab\/blob\/[a-f0-9]{40}\/papers\/outcome-equality-bell-facet\/paper.tex#L100-L121$/)
  await control(nav,'Contents').click()
  await nav.getByRole('link',{name:/coloring obstruction/}).click()
  await printed(page,2)
  await expect(page).toHaveURL(/#paper-page-2$/)
  await page.keyboard.press('Escape')
  await expect(view).toBeHidden()
  await expect(page).toHaveURL(/#passages$/)
  await expect(link).toBeFocused()
  await page.goForward()
  await printed(page,2)
  await page.goBack()
  await expect(view).toBeHidden()
  expect(errors).toEqual([])
})

test('direct paper link, page navigation, zoom, accessible controls and layout changes',async({page})=>{
  await page.goto(article+'#paper-page-1')
  const view=room(page)
  await printed(page,1)
  await expect(control(view,'Previous page')).toBeDisabled()
  await control(view,'Next page').click()
  await printed(page,2)
  // Zoom replaces the canvas. Resolve it and measure it in the same frame
  // so WebKit never returns the bounding box of a detached element.
  const widthOfPrint=()=>active(page).evaluate(sheet=>
    sheet.querySelector('canvas')?.getBoundingClientRect().width ?? 0)
  const start=await widthOfPrint()
  expect(start).toBeGreaterThan(0)
  await control(view,'Zoom in').click()
  await expect.poll(widthOfPrint).toBeGreaterThan(start*1.1)
  await printed(page,2)
  await control(view,'Fit page width').click()
  await expect.poll(widthOfPrint).toBeCloseTo(start,0)
  await printed(page,2)
  const field=view.getByRole('textbox',{name:'Page number'})
  await field.fill('4000')
  await field.press('Enter')
  await expect(field).toHaveValue('2')
  await field.fill('4')
  await field.press('Enter')
  await printed(page,4)
  await expect(control(view,'Next page')).toBeDisabled()
  await page.keyboard.press('ArrowLeft')
  await printed(page,3)
  const report=await new AxeBuilder({page}).include('.folio').analyze()
  expect(report.violations).toEqual([])
  for (const [width,height] of [[320,568],[460,366],[844,390],[1152,840]]) {
    await page.setViewportSize({width,height})
    await page.waitForTimeout(330)
    await printed(page,3)
    const delta=await view.evaluate(d=>[d,d.querySelector('.folio-tools'),d.querySelector('.folio-head'),d.querySelector('.folio-focus')]
      .map(e=>[e.scrollWidth-e.clientWidth,e.scrollHeight-e.clientHeight]))
    expect(delta.flat().every(v=>v<2),JSON.stringify(delta)).toBe(true)
    await expect(control(view,'Zoom in')).toBeInViewport()
  }
  await control(view,'Close paper reader').click()
  await expect(page).toHaveURL(/#top$/)
  await expect(page.locator('.reader-open a').first()).toBeFocused()
})

test('a PDF citation goes to the bibliography and returns to the same part of the proof',async({page})=>{
  await page.goto(article+'#passage-3-page-2')
  const view=room(page)
  await printed(page,2)
  const vp=view.locator('.folio-viewport')
  const from=active(page).getByRole('link',{name:'Citation on page 4'}).first()
  await expect(from).toHaveAttribute('href',pdf+'#page=4')
  await from.scrollIntoViewIfNeeded()
  const top=await vp.evaluate(node=>node.scrollTop)
  await from.click()
  await printed(page,4)
  await expect(page).toHaveURL(/#paper-page-4$/)
  const outside=active(page).locator('a[href^="https://doi.org/"]').first()
  await expect(outside).toHaveAttribute('target','_blank')
  const back=control(view,'Return to page 2')
  await expect(back).toBeInViewport()
  await back.click()
  await printed(page,2)
  await expect(page).toHaveURL(/#passage-3-page-2$/)
  await expect(back).toBeHidden()
  expect(Math.abs(top-await vp.evaluate(node=>node.scrollTop))).toBeLessThan(3)
})

test('failed or changed PDF has a direct recovery link and cannot display an unrelated highlight',async({page})=>{
  await page.route('**'+pdf,r=>r.fulfill({contentType:'application/pdf',body:'bad data'}))
  await page.goto(article+'#passage-3')
  const view=room(page)
  const failure=view.getByRole('alert')
  await expect(failure).toBeVisible()
  await expect(failure).toBeInViewport()
  await expect(failure.getByRole('link')).toHaveAttribute('href',pdf+'#page=3')
  await expect(view.locator('canvas')).toHaveCount(0)
  await control(view,'Close paper reader').click()
  await expect(page).toHaveURL(/#passages$/)
  await expect(page.locator('#passage-3 .guide-line')).toBeFocused()
})

test('with JavaScript off the guide links to the released document and exact source lines', async({browser,baseURL})=>{
  const page=await browser.newPage({baseURL,javaScriptEnabled:false,viewport:{width:320,height:568}})
  try {
    await page.goto(article+'#passage-3')
    const entry=page.locator('#passage-3')
    await expect(entry).toBeInViewport()
    await expect(entry.locator('a').first()).toHaveAttribute('href',pdf+'#page=3')
    await entry.locator('summary').click()
    await expect(entry.locator('details a').first()).toHaveAttribute('href',/paper.tex#L100-L121$/)
    expect(await page.evaluate(()=>document.documentElement.scrollWidth)).toBeLessThanOrEqual(321)
  } finally { await page.context().close() }
})
