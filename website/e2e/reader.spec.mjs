import { test, expect } from '@playwright/test'
import AxeBuilder from '@axe-core/playwright'
import { readFileSync } from 'node:fs'
import { paperContents } from '../lib/paper-contents.mjs'
import { paperPdfUrl } from '../lib/corpus.mjs'

const id='outcome-equality-bell-facet'
const pdf=paperPdfUrl(id)
const url='/results/'+id+'/'
const index=paperContents(id,readFileSync(new URL('../..'+pdf,import.meta.url)))

test.use({ reducedMotion:'reduce' })
test('a proof without a PDF links from the essay to pinned source lines', async({page})=>{
  const requests=[]
  page.on('request',req=>{
    if (/\/assets\/(?:pdf|folio)|\.pdf$/.test(new URL(req.url()).pathname)) requests.push(req.url())
  })
  await page.setViewportSize({width:320,height:627})
  await page.goto('/results/douai-global-minimizer/#passages')
  const guide=page.locator('#passages')
  await expect(guide).toBeInViewport()
  await expect(page.locator('.folio')).toHaveCount(0)
  await expect(page.locator('#question')).toContainText('h-star')
  await expect(page.locator('#statement')).toContainText('Sylvester simplex')
  const item=guide.locator('.guide-item').first()
  const href=await item.locator('a').first().getAttribute('href')
  expect(href).toMatch(/^https:\/\/github.com\/n1stal\/conjecture-lab\/blob\/[a-f0-9]{40}\/PalomarPackages\/DouaiMinimizer\/.*#L\d+-L\d+$/)
  await item.locator('summary').click()
  await expect(item.locator('details a').first()).toHaveAttribute('href',href)
  await expect(item.locator('details a').first()).toBeVisible()
  expect(await page.evaluate(()=>document.documentElement.scrollWidth)).toBeLessThanOrEqual(321)
  const findings=await new AxeBuilder({page}).include('#passages').analyze()
  expect(findings.violations).toEqual([])
  expect(requests).toEqual([])
})

test('the paper outline names real PDF pages and remains legible at large type',async({page})=>{
  await page.goto(url+'#paper')
  await page.evaluate(()=>document.fonts.ready)
  const paper=page.locator('#paper')
  await expect(paper).toBeInViewport()
  await expect(paper.getByRole('heading')).toHaveText('Paper contents')
  const entries=paper.locator('ol a')
  await expect(entries).toHaveCount(index.sections.length)
  expect(await entries.evaluateAll(nodes => nodes.map(n=>[n.firstElementChild.textContent,n.getAttribute('href')]))).toEqual(
    index.sections.map(s=>[s.title,pdf+'#page='+s.page]))
  const bigger=page.getByRole('button',{name:/Increase text size/})
  for (let i=0;i<3;i++) await bigger.click()
  await expect(bigger).toBeDisabled()
  await expect(page.getByRole('button',{name:/Reset text size/})).toHaveText('130%')
  // On a phone the size buttons live at the start of the article.
  const menu=page.locator('.reader-toc-mobile')
  if (await menu.isVisible()) {
    await menu.locator('summary').click()
    await menu.locator('[data-chapter="paper"]').click()
  }
  await expect.poll(()=>paper.evaluate(el=>Math.abs(el.getBoundingClientRect().top-parseFloat(getComputedStyle(el).scrollMarginTop)))).toBeLessThan(2)
  await page.setViewportSize({width:320,height:568})
  await expect.poll(()=>paper.evaluate(el=>Math.abs(el.getBoundingClientRect().top-parseFloat(getComputedStyle(el).scrollMarginTop)))).toBeLessThan(2)
  await page.reload()
  await page.evaluate(()=>document.fonts.ready)
  await expect(bigger).toBeDisabled()
  await expect(paper).toBeInViewport()
  expect(await entries.evaluateAll(nodes=>nodes.every(el=>el.scrollWidth<=el.clientWidth+1))).toBe(true)
  expect(await page.evaluate(()=>document.documentElement.scrollWidth)).toBeLessThanOrEqual(321)
  const findings=await new AxeBuilder({page}).include('#paper').analyze()
  expect(findings.violations).toEqual([])
})

test('a chapter opened just before reflow stays anchored until the reader scrolls away', async ({page}) => {
  const now = Date.now()
  await page.clock.install({time: now})
  await page.setViewportSize({width: 390, height: 700})
  await page.goto(url)
  await page.evaluate(() => document.fonts.ready)
  // Hold the first animation frame after navigation until the width has changed.
  await page.clock.pauseAt(now + 60_000)
  await page.locator('.reader-toc-mobile').evaluate(menu => {
    menu.open = true
    menu.querySelector('[data-chapter="paper"]').click()
  })
  const distance = () => page.locator('#paper').evaluate(section =>
    Math.abs(section.getBoundingClientRect().top - parseFloat(getComputedStyle(section).scrollMarginTop)))
  await expect.poll(distance).toBeLessThan(2)
  await page.setViewportSize({width: 320, height: 568})
  await expect.poll(async () => {
    await page.clock.runFor(32)
    return distance()
  }).toBeLessThan(2)

  await page.clock.resume()
  await page.evaluate(() => {
    scrollBy({top: 200, behavior: 'instant'})
    return new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve)))
  })
  await page.setViewportSize({width: 390, height: 700})
  await page.evaluate(() => new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve))))
  expect(await distance()).toBeGreaterThan(50)
})

test('links and verification records are usable without scripts',async({browser,baseURL})=>{
  const page=await browser.newPage({baseURL,javaScriptEnabled:false,viewport:{width:360,height:720}})
  try {
    await page.goto(url+'#paper')
    const paper=page.locator('#paper')
    await expect(paper).toBeInViewport()
    await expect(paper.getByRole('link',{name:'Open the PDF'})).toHaveAttribute('href',pdf)
    await expect(paper.locator('ol a')).toHaveCount(index.sections.length)
    await expect(page.locator('#verification .reader-links a').first()).toHaveAttribute('href',pdf)
    const result=await page.request.get(pdf,{headers:{Range:'bytes=0-4'}})
    expect(result.status()).toBe(206)
    expect((await result.body()).toString()).toBe('%PDF-')
  } finally {await page.close()}
})
