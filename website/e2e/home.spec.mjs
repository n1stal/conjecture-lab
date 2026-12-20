import { expect, test } from '@playwright/test'
import AxeBuilder from '@axe-core/playwright'

test('the opening sequence follows the native scroll and supports a model inspection', async ({page}) => {
  test.slow()
  const exceptions = []
  page.on('pageerror', e => exceptions.push(e.message))
  await page.goto('/')
  const chapters = page.locator('.chapter-nav a')
  const go = async i => {
    await page.locator('.chapter').nth(i).evaluate(el=>el.scrollIntoView({behavior:'instant'}))
    await expect(chapters.nth(i)).toHaveAttribute('aria-current','step')
    await expect(page.locator('.chapter-copy').nth(i)).toHaveCSS('opacity','1')
  }
  await expect(page.getByRole('heading', {name:'Conjecture Lab',level:1})).toBeVisible()
  await expect(page.getByRole('link',{name:'Explore the catalogue'})).toHaveAttribute('href','/catalogue/')
  await expect(page.locator('.stage-foot')).toBeHidden()
  await go(0)
  await go(1)
  await page.getByRole('button',{name:'Inspect model'}).click()
  const modal = page.getByRole('dialog',{name:'Mathematical models'})
  await expect(modal).toBeVisible()
  await expect(modal.locator('.model-text:visible')).toContainText('The broadcast network')
  if (await modal.locator('canvas').count()) {
    await modal.getByRole('button',{name:'Zoom in'}).click()
    await page.keyboard.press('ArrowRight')
    await modal.getByRole('button',{name:'Reset'}).click()
  }
  await modal.getByRole('button',{name:'Next model'}).click()
  await expect(modal.locator('.model-text:visible')).toContainText('The Bell game')
  await modal.getByRole('button',{name:'Next model'}).click()
  await expect(modal.locator('.model-text:visible')).toContainText('The trefoil')
  await modal.getByRole('button',{name:'Next model'}).click()
  await expect(modal.locator('.model-text:visible')).toContainText('Ten roots of unity')
  await page.keyboard.press('Escape')
  await expect(modal).toBeHidden()
  await go(2)
  await go(0)
  await expect.poll(()=>page.locator('#roots').evaluate(e=>Math.abs(e.getBoundingClientRect().top))).toBeLessThan(2)
  const pause = page.getByRole('button', {name:'Pause motion'})
  if (await pause.isVisible()) {
    await pause.click()
    await expect(page.locator('#roots img')).toBeVisible()
    await page.getByRole('button',{name:'Play motion'}).click()
    if (await page.evaluate(()=>!!document.querySelector('.stage canvas').getContext('webgl2'))) {
      await expect(page.locator('.stage canvas')).toHaveCSS('opacity','1')
    }
  }
  expect(exceptions).toEqual([])
})

test('pausing the cover preserves a print across an orientation change', async ({page})=>{
  await page.setViewportSize({width:980,height:680})
  await page.goto('/')
  const live=page.locator('.press')
  const image=page.locator('.cover-print img')
  const supported=await page.evaluate(()=>!!document.createElement('canvas').getContext('webgl2'))
  await expect(page.locator('.listen')).toHaveAttribute('aria-pressed','false')
  if (supported) await expect(live).toBeVisible({timeout:15000})
  await page.getByRole('button',{name:'Pause motion'}).click()
  await page.setViewportSize({width:400,height:810})
  await expect(image).toBeVisible()
  await expect(live).toBeHidden()
  await expect.poll(()=>image.evaluate(el=>el.naturalWidth)).toBeGreaterThan(0)
  await page.getByRole('button',{name:'Play motion'}).click()
  if (supported) await expect(live).toBeVisible({timeout:15000})
  else await expect(image).toBeVisible()
})

test('no WebGL still has a printed viewer and catalogue links', async ({page})=>{
  await page.addInitScript(()=>{
    const getContext=HTMLCanvasElement.prototype.getContext
    HTMLCanvasElement.prototype.getContext=function(kind,...args){
      return kind.startsWith('webgl') ? null : getContext.call(this,kind,...args)
    }
  })
  await page.goto('/#roots')
  await expect(page.locator('.cover-print img')).toBeVisible()
  await expect(page.locator('#roots img')).toBeVisible()
  await page.getByRole('button',{name:'Inspect model'}).click()
  const viewer=page.locator('dialog.inspector')
  await expect(viewer.locator('img')).toHaveAttribute('src','/images/artwork-3.webp')
  await viewer.getByRole('button',{name:'Previous model'}).click()
  await expect(viewer.locator('img')).toHaveAttribute('src','/images/artwork-0.webp')
  await page.keyboard.press('Escape')
  await expect(page.locator('.cover a[href="/catalogue/"]')).toBeVisible()
})

test('reduced motion has a still cover and a still for each of the three results', async ({page}) => {
  await page.emulateMedia({reducedMotion:'reduce'})
  await page.goto('/')
  await page.evaluate(()=>document.fonts.ready)
  await expect(page.locator('.exhibition')).not.toHaveClass(/live-art/)
  for (const [width,height] of [[320,568],[390,844],[568,320],[768,1024],[1024,900],[1440,900]]) {
    await page.setViewportSize({width,height})
    // WebKit can deliver the viewport event a frame before recalculating svh.
    await expect.poll(()=>page.evaluate(()=>document.documentElement.scrollWidth - document.documentElement.clientWidth),{message:String(width)}).toBeLessThanOrEqual(1)
    await expect.poll(()=>page.locator('.chapter').evaluateAll(nodes=>Math.max(...nodes.map(el=>el.clientHeight))),{message:`${width}×${height}`}).toBeLessThanOrEqual(height+1)
    await expect(page.locator('.chapter-art img:visible')).toHaveCount(3)
    await expect(page.locator('.cover-print img')).toBeVisible()
    await expect(page.locator('.press')).toBeHidden()
  }
  const {violations} = await new AxeBuilder({page}).withTags(['wcag2a','wcag2aa','wcag21a','wcag21aa']).analyze()
  expect(violations).toEqual([])
})

test('result bookmarks survive migration and the search dialog supports keyboard navigation', async ({page}) => {
  await page.goto('/?from=nistal#frankl-bound-385')
  await page.waitForURL(/\/results\/frankl-bound-385\/\?from=nistal$/, {waitUntil:'domcontentloaded'})
  await expect(page.locator('.search-panel input')).toHaveAttribute('role','combobox')
  await page.keyboard.press('/')
  const dialog = page.getByRole('dialog',{name:'Search Conjecture Lab'})
  const input = dialog.getByRole('combobox')
  await expect(input).toBeFocused()
  await input.fill('bell')
  await expect(dialog.getByRole('option').first()).toHaveAttribute('aria-selected','true')
  await input.press('Escape')
  await expect(dialog).toBeHidden()
  await page.keyboard.press('Control+k')
  await input.fill('hutter')
  await expect(dialog.getByRole('option').first()).toContainText('A smaller model')
  await input.press('Enter')
  await expect(page).toHaveURL(/\/notebooks\/hutter-prize\/$/)
})

test('the gallery opens an instrument, changes model, restores focus and supports a shared link', async ({page}) => {
  await page.goto('/figures/')
  const first = page.locator('[data-plate="amnesiac-flooding"]')
  await first.focus()
  await first.press('Enter')
  const modal = page.locator('.figure-window')
  await expect(modal).toBeVisible()
  await expect(modal.getByRole('slider',{name:'Sources'})).toBeEnabled()
  await modal.getByRole('button',{name:'Next figure'}).click()
  await expect(page).toHaveURL(/#outcome-equality-bell-facet$/)
  await modal.getByRole('button',{name:'Quantum'}).click()
  await expect(modal.locator('.figure-reading')).toContainText('42/42')
  await page.keyboard.press('Escape')
  await expect(modal).toBeHidden()
  await expect(page).toHaveURL(/\/figures\/$/)
  await expect(first).toBeFocused()
  await page.goto('/figures/#frankl-bound-385')
  await expect(modal.locator('.figure-lab')).toHaveAttribute('data-figure','frankl-bound-385')
  await modal.getByRole('link',{name:'Read the result'}).click()
  await expect(page).toHaveURL(/\/results\/frankl-bound-385\/$/)
})

test.describe('no scripting',()=>{
  test.use({javaScriptEnabled:false})
  test('the exhibition still links to the catalogue, all three essays and all three figures',async({page})=>{
    await page.goto('/')
    await expect(page.locator('.chapter-art img:visible')).toHaveCount(3)
    await expect(page.locator('#opening a[href="/catalogue/"]')).toBeVisible()
    await expect(page.locator('.study a[href^="/results/"]:visible')).toHaveCount(6)
    await expect(page.locator('.stage-ui')).toBeHidden()
  })
})
