import { test, expect } from '@playwright/test'
import AxeBuilder from '@axe-core/playwright'
import { readFileSync } from 'node:fs'
import { paperContents } from '../lib/paper-contents.mjs'

const id='outcome-equality-bell-facet'
const pdf='/papers/'+id+'/paper.pdf'
const url='/results/'+id+'/'
const index=paperContents(id,readFileSync(new URL('../..'+pdf,import.meta.url)))

test.use({ reducedMotion:'reduce' })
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
