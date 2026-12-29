import { test, expect } from '@playwright/test'
import AxeBuilder from '@axe-core/playwright'

test('find author credits, open a result and follow its citation back to the index', async ({ page }) => {
  await page.goto('/catalogue/')
  await page.locator('.catalogue-actions').getByRole('link', { name: 'Citations' }).click()
  const search = page.getByRole('searchbox', { name: 'Search citations' })
  await search.fill('Sungwoo Kang')
  await expect(page.locator('.citation-record:visible')).toHaveCount(1)
  await page.reload()
  await expect(search).toHaveValue('Sungwoo Kang')
  await page.locator('#P02 .citation-targets a').click()
  await expect(page).toHaveURL('/results/symplectic-hexhouse-octagon/#citations')
  await page.locator('#citations').getByRole('link', { name: 'View in citation index' }).click()
  await expect(page.locator('#P02')).toBeInViewport()
  await expect(page.locator('#P02 h3 a')).toHaveAttribute('href', /penthouse_paper\.pdf#page=21$/)
})

test('filter source types and search across linked notes with a narrow viewport', async ({ page }) => {
  await page.setViewportSize({ width: 320, height: 680 })
  await page.goto('/catalogue/citations/')
  await page.getByLabel('Source type', {exact:true}).selectOption('mathworld')
  await expect(page.locator('.citation-record:visible')).toHaveCount(9)
  await page.getByRole('searchbox', {name:'Search citations'}).fill('change making')
  await expect(page.locator('#E06 .citation-targets a')).toHaveCount(2)
  await page.getByRole('button', {name:'Clear filters'}).click()
  await page.locator('.citation-record details').evaluateAll(nodes => nodes.forEach(el => { el.open = true }))
  expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(320)
  await page.goto('/catalogue/citations/?work=notebook-frankl-union-closed#P04')
  await expect(page.locator('#P04')).toBeInViewport()
  await expect(page.locator('#P04 .citation-targets a')).toHaveCount(2)
  const result = await new AxeBuilder({page}).include('.citation-index').analyze()
  expect(result.violations).toEqual([])
})

test('the most cited order uses citations, excluding discussions and reviews', async ({ page }) => {
  await page.goto('/catalogue/?sort=cited#entries')
  const rows = page.locator('.catalogue-item')
  const counts = await rows.evaluateAll(items => items.map(el => Number(el.dataset.citations)))
  expect(counts[0]).toBeGreaterThan(1)
  expect(counts).toEqual([...counts].sort((a,b) => b - a))
  await page.locator('#find').fill('Schubr')
  await expect(page.locator('[data-id="amnesiac-flooding"]')).toBeVisible()
})
