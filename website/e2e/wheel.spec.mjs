import { expect, test } from '@playwright/test'
import { wheel, wheelSets } from '../figures/wheel.mjs'

const article = `/results/${wheel.id}/#figure`
const galleryLink = `[data-plate="${wheel.id}"]`
test.use({ viewport: { width: 320, height: 680 }, reducedMotion: 'reduce' })

test('wheel switches between a rim edge and a spoke without changing the first set', async ({ page }) => {
  await page.goto('/figures/')
  await page.locator(galleryLink).press('Enter')
  const f = page.getByRole('dialog', { name: wheel.title })
  const first = f.getByRole('combobox', { name: 'First set' })
  const second = f.getByRole('combobox', { name: 'Second set' })
  const swap = f.getByRole('button', { name: /Compare two hub sets|Bring in set 17/ })
  await expect(first).toHaveValue('HACD')
  await expect(second).toHaveValue('ABCDE')
  await expect(first.locator('option:disabled')).toHaveAttribute('value', 'ABCDE')
  await expect(second.locator('option:disabled')).toHaveAttribute('value', 'HACD')
  await expect(f.getByRole('img')).toHaveAccessibleName(/Shared vertices A, C, D.*Rim edge C–D/)
  await swap.press('Enter')
  await expect(swap).toBeFocused()
  await expect(second).toHaveValue('HABE')
  await expect(f.getByRole('img')).toHaveAccessibleName(/Shared vertices H, A.*Spoke H–A/)
  await swap.press('Space')
  await expect(second).toHaveValue('ABCDE')
  await expect(first).toHaveValue('HACD')
  // Take the remembered set on the opposite side. A swap must still
  // produce two distinct hub sets.
  await first.selectOption('HABE')
  await swap.click()
  await expect(first).toHaveValue('HABE')
  await expect(second).not.toHaveValue(/^(HABE|ABCDE)$/)
  expect(await f.locator('.figure-plot').evaluate(node => node.getAnimations({ subtree: true }).length)).toBe(0)
})

test('wheel cycles through every common rim edge and back to the first', async ({ page }) => {
  await page.goto(article)
  const f = page.locator('.figure-lab')
  const first = f.getByRole('combobox', { name: 'First set' })
  const next = f.getByRole('button', { name: /Next shared edge/ })
  await expect(first).toBeEnabled()
  await first.selectOption('HABCDE')
  for (const e of ['AB', 'BC', 'CD', 'DE', 'EA']) {
    await expect(f.locator('[data-wheel-mark]')).toHaveAttribute('data-wheel-mark', e)
    await next.press('Enter')
    await expect(next).toBeFocused()
  }
  await expect(f.locator('[data-wheel-mark]')).toHaveAttribute('data-wheel-mark', 'AB')
  await f.locator('[data-wheel-hit="EA"]').click()
  await expect(f.locator('.figure-equation')).toHaveText('Rim edge E–A')
  await first.selectOption('HACD')
  await expect(next).toBeHidden()
  await expect(f.locator('.figure-equation')).toHaveText('Rim edge C–D')
})

test.describe('wheel without scripts', () => {
  test.use({ javaScriptEnabled: false })
  test('the rim witness and complete family stay readable', async ({ page }) => {
    await page.goto('/figures/')
    await page.locator(galleryLink).click()
    await expect(page).toHaveURL(article)
    const f = page.locator('.figure-lab')
    await expect(f.getByRole('img')).toHaveAccessibleName(/Rim edge C–D/)
    await expect(f.getByRole('combobox').first()).toBeDisabled()
    await expect(f.locator('.wheel-switch')).toBeHidden()
    await f.locator('summary').press('Enter')
    await expect(f.locator('.wheel-register li')).toHaveText(wheelSets)
    await expect(f.locator('.wheel-register')).toContainText('136 pairs')
    await expect(f.locator('.figure-foot')).toContainText('17 of 64')
    expect(await f.evaluate(node => node.scrollWidth - node.clientWidth)).toBeLessThanOrEqual(1)
  })
})
