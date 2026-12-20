import { expect, test } from '@playwright/test'
import { wigner } from '../figures/wigner.mjs'

const article = `/results/${wigner.id}/#figure`

for (const javaScriptEnabled of [true, false]) {
  test.describe(`Wigner figure ${javaScriptEnabled ? 'with' : 'without'} scripts`, () => {
    test.use({ javaScriptEnabled, reducedMotion: 'reduce', viewport: { width: 320, height: 680 } })

    test('the sign changes only the third trace, while both squares agree', async ({ page }) => {
      if (javaScriptEnabled) await page.goto(article)
      else {
        await page.goto('/figures/')
        await page.locator(`[data-plate="${wigner.id}"]`).click()
        await expect(page).toHaveURL(article)
      }
      const f = page.locator('.figure-lab')
      const radio = name => f.getByRole('radio', { name })
      const state = async (reversed, square) => {
        await expect(radio(reversed ? 'Reversed' : 'Original')).toBeChecked()
        await expect(radio(square ? 'Square F²' : 'Function F')).toBeChecked()
        const reading = f.locator('.wigner-verdict:visible')
        await expect(reading.locator('strong')).toHaveText(reversed ? '−1/3' : '+1/9')
        await expect(reading.locator('.wigner-ratio > span').first()).toHaveText(
          reversed ? '3 − 2 − 2 − 2' : '3 − 2 − 2 + 2')
        const graph = f.getByRole('img')
        const description = square ? /squared curves are unchanged/ : reversed ? /20 has a trough/ : /curves peak/
        await expect(graph).toHaveAccessibleName(javaScriptEnabled ? description : /two, six and four oscillations/)
        const rows = await graph.locator('[data-midpoint]:visible').evaluateAll(nodes => nodes.map(g => ({
          x: +g.dataset.midpoint, direction: Math.sign(g.getCTM().d),
          d: g.querySelector('path').getAttribute('d'),
          color: getComputedStyle(g.querySelector('circle')).color,
        })))
        expect(rows.map(r => [r.x, r.direction])).toEqual([[5, 1], [15, 1], [20, reversed && !square ? -1 : 1]])
        expect(await graph.evaluate(svg => svg.getAnimations({ subtree: true }).length)).toBe(0)
        return rows
      }
      const original = await state(false, false)
      await radio('Original').press('ArrowRight')
      await expect(radio('Reversed')).toBeFocused()
      const flipped = await state(true, false)
      expect(flipped.slice(0, 2)).toEqual(original.slice(0, 2))
      expect(flipped[2].color).not.toEqual(original[2].color)
      await radio('Function F').press('ArrowRight')
      const squared = await state(true, true)
      expect(squared[2].d).not.toEqual(original[2].d)
      await radio('Original').check()
      expect(await state(false, true)).toEqual(squared)
      await radio('Square F²').press('ArrowLeft')
      expect(await state(false, false)).toEqual(original)
      await f.locator('summary').press('Enter')
      await expect(f.locator('details p').first()).toBeVisible()
    })
  })
}

test('the Wigner plate opens at the correct paper and reflows at double text size', async ({ page }) => {
  await page.setViewportSize({ width: 320, height: 680 })
  await page.goto('/figures/#' + wigner.id)
  const dialog = page.getByRole('dialog', { name: wigner.title })
  await expect(dialog.getByRole('link', { name: 'Read the result' })).toHaveAttribute('href', article.split('#')[0])
  await page.addStyleTag({ content: 'html { font-size: 200% }' })
  await dialog.getByRole('radio', { name: 'Reversed' }).check()
  await dialog.getByRole('radio', { name: 'Square F²' }).check()
  await dialog.locator('summary').click()
  const issues = await dialog.evaluate(el => [el, ...el.querySelectorAll('fieldset,label,.figure-reading,.figure-plot,details')]
    .filter(n => n.scrollWidth > n.clientWidth + 1).map(n => n.tagName))
  expect(issues).toEqual([])
})
