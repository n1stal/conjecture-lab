import { expect, test } from '@playwright/test'
import AxeBuilder from '@axe-core/playwright'
import { figureIds, figureTitles } from '../figures/index.mjs'
import { coinId } from '../figures/models.mjs'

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
  await expect(f.locator('.figure-reading .figure-transcript')).toHaveText('Round 3, 26 messages.')
  await play.click()
  await expect(f.locator('.figure-pulse').first()).toBeHidden()
  await expect(play).toHaveText('Replay')
  await expect(f.locator('.figure-drawing')).toContainText('0 messages')
  await expect(f.locator('.figure-reading .figure-transcript')).toHaveText('Round 4, 0 messages.')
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
  await f.getByRole('button', { name: 'Merged' }).click()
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

test('repair the greedy payment for 8 and follow all five failures to the ninth coin', async ({ page }) => {
  await page.emulateMedia({ reducedMotion: 'reduce' })
  const f = await openFigure(page, coinId)
  await expect(page.locator('.reader-status')).toHaveText('AI-reviewed preprint')
  await expect(page.locator('#verification')).toContainText('no Lean formalization or human peer review')
  const drawing = f.getByRole('img')
  const advance = f.locator('.figure-advance')
  const amount = f.getByRole('slider', { name: 'Amount to pay' })
  const reading = f.locator('.figure-reading')
  const prefix = f.locator('[data-choice="prefix"][aria-pressed="true"] span')
  await expect(f.locator('.figure-prefix b')).toHaveText(['+', '+', '+', '−', '−', '−', '−', '−', '+'])
  await expect(drawing).toHaveAccessibleName('Make 8. Greedy uses 3 coins, 5 + 2 + 1. One optimal payment uses 2 coins, 4 + 4.')
  for (const [failure, repair] of [[8, 7], [10, 8], [11, 10], [13, 13], [16, 16]]) {
    if (failure !== 8) await advance.press('Enter')
    await expect(amount).toHaveValue(String(failure))
    await expect(reading).toContainText('Greedy uses 1 extra coin.')
    await expect(advance).toHaveText('Add the coin worth ' + repair)
    await advance.press('Space')
    await expect(prefix).toHaveText(String(repair))
    await expect(amount).toHaveValue(String(failure))
    await expect(f.locator('.figure-coin').first()).toHaveCSS('animation-name', 'none')
    if (failure === 8) {
      await expect(drawing).toHaveAccessibleName('Make 8. Greedy uses 2 coins, 7 + 1. One optimal payment uses 2 coins, 4 + 4.')
      await expect(reading).toContainText('This prefix first fails at 10.')
    }
  }
  await expect(reading).toContainText('Greedy works for every amount.')
  await advance.click()
  await expect(prefix).toHaveText('5')
  await expect(amount).toHaveValue('8')
})

test('use the ten-value witness, inspect a stack, and compare the repair at 36', async ({ page }) => {
  await page.setViewportSize({ width: 288, height: 640 })
  const f = await openFigure(page, coinId)
  await f.getByRole('button', { name: '10 values' }).click()
  const targets = await f.locator('.figure-prefix button').evaluateAll(nodes =>
    nodes.map(n => n.getBoundingClientRect().width))
  expect(Math.min(...targets)).toBeGreaterThanOrEqual(24)
  await expect(f.locator('.figure-prefix b')).toHaveText(['+', '+', '+', '+', '−', '−', '+', '−', '+', '+'])
  const amount = f.getByRole('slider', { name: 'Amount to pay' })
  const drawing = f.getByRole('img')
  const advance = f.locator('.figure-advance')
  await expect(amount).toHaveValue('12')
  await f.getByRole('button', { name: '1, greedy is always optimal' }).press('Space')
  await amount.press('End')
  await expect(drawing).toContainText('×100')
  await expect(drawing).toHaveAccessibleName(/100 coins, 100 × 1/)
  const up = f.getByRole('button', { name: 'Increase amount by one' })
  const down = f.getByRole('button', { name: 'Decrease amount by one' })
  await expect(up).toBeDisabled()
  await down.click()
  await expect(amount).toHaveValue('99')
  await expect(f.locator('.figure-transcript')).toContainText('99 coins, 99 × 1')
  await amount.press('Home')
  await expect(down).toBeDisabled()
  await up.click()
  await expect(amount).toHaveValue('2')
  await f.getByRole('button', { name: '23, greedy can fail' }).click()
  await expect(advance).toHaveText('Try making 36')
  await advance.click()
  await expect(drawing).toHaveAccessibleName(/23 \+ 11 \+ 2.*18 \+ 18/)
  await advance.click()
  await expect(drawing).toHaveAccessibleName(/35 \+ 1.*18 \+ 18/)
  await advance.click()
  await expect(f.locator('.figure-reading')).toContainText('smallest possible last value is 47')
  await f.getByRole('button', { name: '9 values' }).click()
  await expect(amount).toHaveValue('8')
  await expect(f.locator('.figure-prefix button')).toHaveCount(9)
})

test('open every figure by keyboard in the gallery and wrap back to the coin example', async ({ page }) => {
  await page.goto('/figures/')
  await expect(page.locator('[data-plate]')).toHaveCount(figureIds.length)
  const plate = page.locator(`[data-plate="${coinId}"]`)
  await plate.focus()
  await plate.press('Enter')
  const dialog = page.locator('.figure-window')
  await expect(dialog).toHaveAccessibleName(figureTitles[coinId])
  const start = figureIds.indexOf(coinId)
  for (let step = 1; step <= figureIds.length; step++) {
    const id = figureIds[(start + step) % figureIds.length]
    await dialog.getByRole('button', { name: 'Next figure' }).press('Enter')
    await expect(dialog).toHaveAccessibleName(figureTitles[id])
    await expect(dialog.locator('.figure-controls :is(input, button)').first()).toBeEnabled()
    await expect(dialog.getByRole('link', { name: 'Read the result' })).toHaveAttribute('href', `/results/${id}/`)
  }
  await dialog.getByRole('button', { name: 'Add the coin worth 7' }).press('Enter')
  await expect(dialog.locator('.figure-reading')).toContainText('Greedy is optimal for 8.')
  await page.keyboard.press('Escape')
  await expect(dialog).toBeHidden()
  await expect(plate).toBeFocused()
})

for (const id of figureIds) {
  test(`${id} fits a small phone and has accessible controls`, async ({ page }) => {
    await page.setViewportSize({ width: 320, height: 680 })
    const f = await openFigure(page, id)
    await page.evaluate(() => document.fonts.ready)
    const overflow = await f.evaluate(el => [el, ...el.querySelectorAll('button, .figure-pane, .figure-plot')]
      .filter(node => node.scrollWidth > node.clientWidth + 1)
      .map(node => node.className || node.textContent))
    expect(overflow, id).toEqual([])
    const { violations } = await new AxeBuilder({ page }).include('.figure-lab').analyze()
    expect(violations, id).toEqual([])
  })
}

test('gallery controls and readings reflow at double text size and plots stay legible in landscape', async ({ page }) => {
  await page.setViewportSize({ width: 320, height: 680 })
  await page.goto('/figures/')
  await page.addStyleTag({ content: 'html { font-size: 200% }' })
  await page.evaluate(() => document.fonts.ready)
  const gallery = page.locator('.library-gallery')
  expect(await gallery.evaluate(el => el.scrollWidth - el.clientWidth)).toBeLessThanOrEqual(1)
  await gallery.locator('[data-plate]').first().press('Enter')
  const dialog = page.locator('.figure-window')
  for (const id of figureIds) {
    await expect(dialog).toHaveAccessibleName(figureTitles[id])
    await page.evaluate(() => document.fonts.ready)
    const clipped = await dialog.evaluate(el => {
      const failures = []
      for (const node of [el, ...el.querySelectorAll('button, .figure-pane, .figure-plot')]) {
        if (node.scrollWidth > node.clientWidth + 1) failures.push(node.className || node.textContent)
      }
      // A score or a decimal split over two lines can change its meaning.
      for (const node of el.querySelectorAll('.figure-metrics strong, .figure-table tbody td')) {
        const box = document.createRange()
        box.selectNodeContents(node)
        if (box.getBoundingClientRect().height > 1.5 * parseFloat(getComputedStyle(node).lineHeight)) {
          failures.push(node.textContent)
        }
      }
      return failures
    })
    expect(clipped, id).toEqual([])
    await dialog.getByRole('button', { name: 'Next figure' }).press('Enter')
  }
  await page.setViewportSize({ width: 568, height: 320 })
  await expect.poll(() => dialog.locator('.figure-drawing').evaluate(svg =>
    svg.getBoundingClientRect().width)).toBeGreaterThanOrEqual(280)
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
  test('the gallery links to the coin comparison and its review status without scripting', async ({ page }) => {
    await page.goto('/figures/')
    await page.locator(`[data-plate="${coinId}"]`).click()
    const f = page.locator('.figure-lab')
    await expect(f.getByRole('img')).toHaveAccessibleName(/5 \+ 2 \+ 1.*4 \+ 4/)
    await expect(f.getByRole('slider')).toBeDisabled()
    await expect(f.locator('.figure-advance')).toBeHidden()
    await expect(f.locator('.figure-foot')).toContainText('no proof-assistant verification or human peer review')
  })
})
