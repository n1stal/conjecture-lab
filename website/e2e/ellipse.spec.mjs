import { expect, test } from '@playwright/test'
import { ellipse } from '../figures/ellipse.mjs'

const url = `/results/${ellipse.id}/#figure`

test('slide between two best fits at either extreme and see the unique fit in between', async ({ page }) => {
  await page.setViewportSize({ width: 390, height: 844 })
  await page.goto('/figures/')
  await page.locator(`[data-plate="${ellipse.id}"]`).press('Enter')
  const f = page.getByRole('dialog', { name: ellipse.title })
  const metrics = f.locator('.figure-metrics strong')
  const turn = f.getByRole('slider', { name: 'Angle' })
  const shape = f.getByRole('slider', { name: 'Axis ratio' })
  const shift = f.getByRole('slider', { name: 'Shift' })
  const choice = area => f.getByRole('button', { name: area, exact: true })
  const reset = f.locator('.ellipse-fit')
  await expect(metrics).toHaveText(['3.431', '1.138'])
  await reset.press('Enter')
  await expect(metrics).toHaveText(['3.638', '0.724'])
  await expect(turn).toBeDisabled()
  await expect(reset).toBeFocused()
  await expect(reset).toHaveText('Try a tilted ellipse')
  for (const [area, best] of [
    ['2', '2.000'],
    ['8', '4.000'],
  ]) {
    await choice(area).press('Enter')
    await expect(reset).toHaveText('Slide to another best fit')
    await reset.press('Enter')
    await expect(shift).toHaveValue('16')
    await expect(metrics.first()).toHaveText(best)
    await shift.press('End')
    await expect(metrics.first()).not.toHaveText(best)
    await expect(reset).toHaveText('Show best fit')
  }
  for (const [area, best] of [
    ['π', '3.142'],
    ['4', '3.638'],
    ['2π', '4.000'],
  ]) {
    await choice(area).press('Space')
    await expect(reset).toHaveText('Try a tilted ellipse')
    await expect(metrics.first()).toHaveText(best)
    await shape.press('End')
    await turn.press('Home')
    await expect(turn).toHaveAttribute('aria-valuetext', '-45°')
    await expect(metrics.first()).not.toHaveText(best)
    await expect(f.locator('.figure-reading p')).toContainText('centered disk')
  }
})

test('dragging the printed ellipse moves its center at the plotted scale', async ({ page }) => {
  await page.goto(url)
  const f = page.locator('.figure-lab')
  const marker = f.locator('.ellipse-plot circle')
  const shift = f.getByRole('slider', { name: 'Shift' })
  await expect(shift).toBeEnabled()
  await marker.scrollIntoViewIfNeeded()
  const b = await marker.boundingBox()
  const start = [b.x + b.width / 2, b.y + b.height / 2]
  await page.mouse.move(...start)
  await page.mouse.down()
  await page.mouse.move(start[0] - 27, start[1], { steps: 7 })
  await page.mouse.up()
  const after = await marker.boundingBox()
  expect(Math.abs(after.x - b.x + 27)).toBeLessThan(1.5)
  await expect(shift).not.toHaveValue('16')
  await shift.press('End')
  await expect(shift).toHaveAttribute('aria-valuetext', '0.28')
  await page.mouse.move(...start)
  await expect(shift).toHaveValue('28')
})

test.describe('ellipse without scripts', () => {
  test.use({ javaScriptEnabled: false, viewport: { width: 320, height: 680 } })
  test('printed values, construction and original scope remain visible', async ({ page }) => {
    await page.goto(url)
    const f = page.locator('.figure-lab')
    await expect(f.getByRole('img')).toHaveAccessibleName(/Ellipse of area 4.*3.431/)
    await expect(f.locator('.figure-controls')).toBeHidden()
    await expect(f.locator('.figure-reading')).toContainText('3.638')
    await expect(f.locator('.figure-foot')).toContainText('Bochi')
  })
})

test('a vertical swipe scrolls past the drawing and a horizontal one shifts the ellipse', async ({
  page,
  hasTouch,
  browserName,
}) => {
  if (!hasTouch || browserName !== 'chromium') return
  await page.goto(url)
  const plot = page.locator('.ellipse-drawing')
  const shift = page.getByRole('slider', { name: 'Shift' })
  await expect(shift).toBeEnabled()
  await plot.evaluate(el => el.scrollIntoView({ block: 'center', behavior: 'instant' }))
  const session = await page.context().newCDPSession(page)
  async function swipe(dx, dy) {
    const { x, y, width, height } = await plot.boundingBox()
    const touch = (type, fraction) =>
      session.send('Input.dispatchTouchEvent', {
        type,
        touchPoints:
          fraction == null
            ? []
            : [
                {
                  x: x + width / 2 + dx * fraction,
                  y: y + height / 2 + dy * fraction,
                },
              ],
      })
    await touch('touchStart', 0)
    await touch('touchMove', 0.3)
    await touch('touchMove', 0.65)
    await touch('touchMove', 1)
    await touch('touchEnd')
  }
  await swipe(-48, 2)
  await expect(shift).toHaveValue('-28')
  const before = await page.evaluate(() => window.scrollY)
  await swipe(6, -70)
  await expect.poll(() => page.evaluate(() => window.scrollY)).toBeGreaterThan(before + 1)
  await expect(shift).toHaveValue('-28')
  await session.detach()
})
