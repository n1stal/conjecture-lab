import { expect, test } from '@playwright/test'
import { ecclesId } from '../figures/eccles.mjs'

const article = `/results/${ecclesId}/#figure`
const cases = [
  { element: 1, members: ['1', '12', '13', '123', '124'], roots: ['1', '12', '13', '123'], missing: ['14'] },
  { element: 2, members: ['2', '12', '24', '123', '124'], roots: ['2', '12', '24', '124'], missing: ['23'] },
  { element: 3, members: ['13', '123'], roots: [], missing: ['3', '23'] },
  { element: 4, members: ['24', '124'], roots: [], missing: ['4', '14'] },
]

test('all eight counts show the right subsets and use the maximum over every element', async ({ page }) => {
  await page.emulateMedia({ reducedMotion: 'reduce' })
  await page.setViewportSize({ width: 320, height: 680 })
  await page.goto(article)
  const figure = page.locator('.figure-lab')
  const diagram = figure.getByRole('img')
  const shown = state => diagram.locator(`[data-status="${state}"]`).evaluateAll(
    nodes => nodes.map(n => n.dataset.member).sort())
  for (const { element, members, roots, missing } of cases) {
    for (const testing of [false, true]) {
      const label = testing ? `${element} roots ${roots.length} sets` : `${element} belongs to ${members.length} sets`
      const button = figure.getByRole('button', { name: label })
      await button.press('Enter')
      await expect(button).toBeFocused()
      await expect(button).toHaveAttribute('aria-pressed', 'true')
      await expect(figure.locator('[aria-pressed="true"]')).toHaveCount(1)
      expect(await shown('counted')).toEqual([...(testing ? roots : members)].sort())
      expect(await shown('member')).toEqual(testing ? members.filter(s => !roots.includes(s)).sort() : [])
      expect(await shown('missing')).toEqual(testing ? [...missing].sort() : [])
      await expect(figure.locator('.figure-equation')).toHaveText(testing ? '14 > 9 + 4 = 13' : '14 = 9 + 5')
      if (testing) {
        for (const s of missing) await expect(figure.locator('.figure-reading')).toContainText('{' + [...s].join(',') + '}')
      }
      expect(await diagram.evaluate(el => el.getAnimations({ subtree: true }).length)).toBe(0)
    }
  }
})

test('the gallery links the live counterexample to its reader', async ({ page }) => {
  await page.goto('/figures/#' + ecclesId)
  const dialog = page.getByRole('dialog')
  await expect(dialog.locator('.figure-lab')).toHaveAttribute('data-figure', ecclesId)
  await dialog.getByRole('button', { name: '2 roots 4 sets' }).click()
  await expect(dialog.locator('.figure-reading')).toContainText('{2,3} is missing')
  await expect(dialog.getByRole('link', { name: 'Read the result' })).toHaveAttribute('href', article.split('#')[0])
})

test.describe('the printed example works without scripting', () => {
  test.use({ javaScriptEnabled: false })
  test('the seven sets, missing pair, binary ones and doubling are available', async ({ page }) => {
    await page.goto('/figures/')
    await page.locator(`[data-plate="${ecclesId}"]`).click()
    await expect(page).toHaveURL(article)
    const f = page.locator('.figure-lab')
    await expect(f.locator('[data-status="missing"]')).toHaveText('{1,4}')
    await expect(f.locator('.figure-equation')).toHaveText('14 > 9 + 4 = 13')
    await expect(f.locator('.eccles-binary b')).toHaveCount(9)
    await expect(f.locator('.eccles-counts button').first()).toBeDisabled()
    await f.locator('summary').press('Enter')
    await expect(f.locator('dd')).toHaveText(['2 × 14 + 7 = 35', '2 × 9 + 7 = 25', '2 × 4 = 8'])
    await expect(f.locator('details')).toContainText('25 + 8 = 33')
  })
})
