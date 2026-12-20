import { expect, test } from '@playwright/test'
import { duffus } from '../figures/duffus.mjs'

const url = `/results/${duffus.id}/#figure`
const plate = `[data-plate="${duffus.id}"]`
const names = ['Empty selection', 'A', 'B', 'C', 'AB', 'AC', 'BC', 'ABC', 'ABCD']

test('the cube exposes just the nine valid selections and the legal next moves', async ({ page }) => {
  await page.goto(url)
  const f = page.locator('.figure-lab')
  const choices = f.getByRole('radio')
  await expect(choices).toHaveCount(names.length)
  await expect(choices.first()).toBeEnabled()
  await choices.first().press('Space')
  for (const [i, label] of names.entries()) {
    if (i) await page.keyboard.press('ArrowRight')
    const choice = f.getByRole('radio', { name: label, exact: true })
    await expect(choice).toBeFocused()
    await expect(choice).toBeChecked()
    await expect(f.locator('.duffus-note')).toContainText(`${i + 1} of 9`)
    await expect(f.locator('[data-arrows] path')).toHaveCount([3, 2, 2, 2, 1, 1, 1, 1, 0][i])
    await expect(f.locator('[data-included]')).toHaveCount(i ? label.length : 0)
  }
  await page.keyboard.press('ArrowRight')
  await expect(choices.first()).toBeChecked()
  await page.keyboard.press('End')
  await expect(choices.last()).toBeChecked()
  await page.keyboard.press('Home')
  await expect(choices.first()).toBeChecked()
  for (const [i, count] of [5, 5, 5, 1].entries()) {
    const button = f.getByRole('button', { name: `${'ABCD'[i]} ${count}`, exact: true })
    await button.press('Enter')
    await expect(button).toHaveAttribute('aria-pressed', 'true')
    await expect(f.locator('[data-pin] circle:first-child[opacity="1"]')).toHaveCount(count)
  }
  await expect(f.locator('.duffus-note')).toContainText('Only ABCD contains D')
})

test('compare adjacent bases on either side of the exact stop and scrub the curve', async ({ page }) => {
  await page.emulateMedia({ reducedMotion: 'reduce' })
  await page.goto(url)
  const f = page.locator('.figure-lab')
  const slider = f.getByRole('slider', { name: 'Base c' })
  const reading = f.locator('.figure-reading')
  await expect(slider).toHaveAttribute('aria-valuetext', /Threshold, approximately 1\.615918/)
  await expect(f.locator('.figure-metrics strong')).toHaveText(['8.667', '8.667'])
  await slider.press('ArrowLeft')
  await expect(slider).toHaveAttribute('aria-valuetext', '1.61')
  await expect(reading).toContainText('0.11% below target')
  await slider.press('ArrowRight')
  await expect(reading).toContainText('Equal at the threshold')
  await slider.press('ArrowRight')
  await expect(slider).toHaveAttribute('aria-valuetext', '1.62')
  await expect(reading).toContainText('0.08% above target')
  await slider.press('Home')
  await expect(slider).toHaveAttribute('aria-valuetext', '1.01')
  await slider.press('End')
  await expect(reading).toContainText('8.28% above target')
  const graph = f.locator('.duffus-curve')
  const size = await graph.boundingBox()
  await graph.click({ position: { x: size.width * 126.5 / 360, y: size.height / 2 } })
  await expect(reading).toContainText('4.70% below target')
  await f.getByRole('button', { name: 'Threshold', exact: true }).click()
  await expect(reading).toContainText('Equal at the threshold')
  await expect(f.locator('.duffus-curve')).toHaveAccessibleName(/1\.615918/)
  await f.locator('[data-task="2"]').click()
  expect(await f.evaluate(el => el.getAnimations({ subtree: true })
    .filter(a => a.effect.getTiming().duration > 1).length)).toBe(0)
})

test('all nine vertices can be picked on a narrow phone in the gallery', async ({ page }) => {
  await page.setViewportSize({ width: 288, height: 640 })
  await page.goto('/figures/')
  await page.locator(plate).click()
  const modal = page.locator('.figure-window')
  await expect(modal).toHaveAccessibleName(duffus.title)
  for (const name of names) {
    const radio = modal.getByRole('radio', { name, exact: true })
    await radio.click()
    await expect(radio).toBeChecked()
  }
  await expect(modal.getByRole('link', { name: 'Read the result' })).toHaveAttribute('href', url.split('#')[0])
  await page.addStyleTag({ content: 'html { font-size: 200% }' })
  await page.evaluate(() => document.fonts.ready)
  const overflow = await modal.locator('.duffus').evaluate(el =>
    [el, ...el.querySelectorAll('button, .figure-pane, .figure-plot')].some(n => n.scrollWidth > n.clientWidth + 1))
  expect(overflow).toBe(false)
})

test.describe('without scripting', () => {
  test.use({ javaScriptEnabled: false })
  test('the gallery links to the complete cube, counts and equality case', async ({ page }) => {
    await page.goto('/figures/')
    await page.locator(plate).click()
    await expect(page).toHaveURL(new RegExp(url + '$'))
    const f = page.locator('.figure-lab')
    await expect(f.getByRole('radio')).toHaveCount(9)
    await expect(f.getByRole('radio').first()).toBeDisabled()
    await expect(f.locator('.figure-drawing text')).toHaveText(['∅', ...names.slice(1)])
    await expect(f.locator('[data-task] span')).toHaveText(['5', '5', '5', '1'])
    await expect(f.getByRole('slider')).toBeDisabled()
    await expect(f.locator('.duffus-curve')).toBeVisible()
    await expect(f.locator('.figure-reading')).toContainText('Equal at the threshold')
    await expect(f.locator('.figure-foot')).toContainText('1.615918')
  })
})
