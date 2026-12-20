import { expect, test } from '@playwright/test'
import AxeBuilder from '@axe-core/playwright'
import { figureIds } from '../figures/index.mjs'

const url = id => `/results/${id}/#figure`

async function openFigure(page, id) {
  const response = await page.goto(url(id))
  expect(response.ok()).toBe(true)
  const figure = page.locator(`.figure-lab[data-figure="${id}"]`)
  await expect(figure).toBeVisible()
  await expect(figure.locator('.figure-controls :is(input, button)').first()).toBeEnabled()
  return figure
}

test('replay the final messages, pause the next run and change the source count', async ({ page }) => {
  await page.emulateMedia({ reducedMotion: 'reduce' })
  const f = await openFigure(page, 'amnesiac-flooding')
  const play = f.locator('[data-play]')
  await expect(f.locator('.figure-equation')).toHaveText('4 × 3 = 12 < 13')
  await f.getByRole('button', { name: '3', exact: true }).click()
  await expect(f.locator('.figure-drawing')).toContainText('26 messages')
  await play.click()
  await expect(f.locator('.figure-pulse').first()).toBeHidden()
  await expect(play).toHaveText('Replay')
  await expect(f.locator('.figure-drawing')).toContainText('0 messages')
  await play.click()
  await expect(play).toHaveText('Pause')
  await play.click()
  await expect(play).toHaveText('Play rounds')
  await f.getByRole('slider', { name: 'Sources' }).press('Home')
  await expect(f.locator('.figure-equation')).toHaveText('3 × 3 = 9 = 9')
})

test('compare Bell strategies, inspect a cell and navigate by keyboard', async ({ page }) => {
  const f = await openFigure(page, 'outcome-equality-bell-facet')
  const score = f.locator('.figure-metrics strong')
  await expect(score).toHaveText(['41/42', '5'])
  await expect(f.locator('.figure-reading')).toContainText('Miss.')
  await f.getByRole('button', { name: 'Quantum' }).click()
  await expect(score).toHaveText(['42/42', '6'])
  await expect(f.locator('.figure-reading')).toContainText('matching is 100%')
  await f.locator('[data-test="42"]').click()
  await expect(f.locator('.figure-reading')).toContainText('Inputs (9, 9)')
  await f.getByRole('slider', { name: 'Input pair' }).press('Home')
  await expect(f.locator('.figure-reading')).toContainText('Inputs (0, 1)')
})

test('increase the degree, inspect a magnified component and change the level', async ({ page }) => {
  const f = await openFigure(page, 'klr-subunit-area-exact-leading')
  const values = f.locator('.figure-metrics strong')
  const initial = await values.allTextContents()
  await f.getByRole('slider', { name: 'Degree n' }).press('End')
  await expect(f.locator('.figure-drawing')).toContainText('Zoom')
  const next = await values.allTextContents()
  expect(Number(next[0])).toBeGreaterThan(Number(initial[0]))
  expect(next[1]).toBe(initial[1])
  await f.getByRole('slider', { name: 'Level t' }).press('Home')
  await expect(values.last()).toHaveText((-Math.PI * Math.log(0.99)).toPrecision(5))
  expect(Number(await values.first().textContent())).toBeLessThan(Number(await values.last().textContent()))
})

test('move the roots through the sharp Chebyshev configuration', async ({ page }) => {
  const f = await openFigure(page, 'erdos-nonseparable-centroid-radius-1976')
  const values = f.locator('.figure-metrics strong')
  const [radius, tip] = (await values.allTextContents()).map(Number)
  expect(radius).toBe(tip)
  await f.getByRole('button', { name: 'Apart' }).click()
  expect(Number(await values.last().textContent())).toBeGreaterThan(radius)
  await f.getByRole('button', { name: 'Closer' }).click()
  expect(Number(await values.last().textContent())).toBeLessThan(radius)
  await f.getByRole('button', { name: 'Touching' }).click()
  await f.getByRole('slider', { name: 'Degree n' }).press('Home')
  await expect(values).toHaveText(['1.4142', '1.4142'])
})

test('select a triple with three and four factors of 3', async ({ page }) => {
  const f = await openFigure(page, 'erdos-graham-1979-infinite-triplefree-density')
  await f.getByRole('slider', { name: 'Starting integer x' }).press('End')
  await expect(f.locator('tbody th')).toHaveText(['x = 27', '2x = 54', '3x = 81'])
  await expect(f.locator('tbody td:last-child')).toHaveText(['Out', 'Out', 'Kept'])
})

test('construct a full power set and remove every generator', async ({ page }) => {
  const f = await openFigure(page, 'frankl-bound-385')
  const choose = name => f.getByRole('button', { name, exact: true })
  await choose('{b}').press('Space')
  await f.locator('[data-set="4"]').click()
  await expect(f.locator('.figure-bar span:last-child')).toHaveText(['4/8', '4/8', '4/8'])
  for (const name of ['∅', '{a}', '{b}', '{c}', '{a,b}', '{b,c}']) await choose(name).click()
  await expect(f.locator('.figure-reading')).toContainText('Choose a nonempty set')
})

test('all six figures fit a small phone and have accessible controls', async ({ page }) => {
  await page.setViewportSize({ width: 320, height: 680 })
  for (const id of figureIds) {
    const f = await openFigure(page, id)
    await page.evaluate(() => document.fonts.ready)
    const overflow = await f.evaluate(el => [el, ...el.querySelectorAll('button, .figure-pane, .figure-plot')]
      .filter(node => node.scrollWidth > node.clientWidth + 1)
      .map(node => node.className || node.textContent))
    expect(overflow, id).toEqual([])
    const { violations } = await new AxeBuilder({ page }).include('.figure-lab').analyze()
    expect(violations, id).toEqual([])
  }
})

test.describe('static figures', () => {
  test.use({ javaScriptEnabled: false })
  test('the original plot, values and explanation survive without scripts', async ({ page }) => {
    await page.goto(url('amnesiac-flooding'))
    const f = page.locator('.figure-lab')
    await expect(f.locator('.figure-drawing')).toBeVisible()
    await expect(f.locator('.figure-equation')).toHaveText('4 × 3 = 12 < 13')
    await expect(f.getByRole('slider', { name: 'Sources' })).toBeDisabled()
  })
})
