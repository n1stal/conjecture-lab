import { test, expect } from '@playwright/test'
import AxeBuilder from '@axe-core/playwright'

const article = '/figures/bell-game/'
const result = '/results/outcome-equality-bell-facet/'
const read = (page, id) => page.locator('#' + id + ' .walk-readout')

async function open(page, id = '') {
  await page.emulateMedia({ reducedMotion: 'reduce' })
  await page.goto(article + (id ? '#' + id : ''))
  await expect(page.locator('html')).toHaveClass(/argument-ready/)
  await page.evaluate(() => document.fonts.ready)
}

async function turn(page, id) {
  const step = page.locator('.walk-jumps a[href="#' + id + '"]')
  await step.click()
  await expect(step).toHaveAttribute('aria-current', 'step')
  await expect(page.locator('#heading-' + id)).toBeInViewport()
  const side = page.locator('.walk-desk')
  if (await side.isVisible()) {
    await expect(side).toHaveAttribute('data-mode', id)
    return side
  }
  return page.locator('#' + id)
}

test('open the illustrated argument, rotate the cube and follow a passage back to the paper', async ({
  page,
}) => {
  const errors = []
  page.on('pageerror', e => errors.push(e.message))
  await page.goto('/figures/')
  await page.getByRole('link', { name: /One answer short/ }).click()
  await expect(page).toHaveURL(article)
  const cube = page.locator('.model-cube canvas')
  await expect(cube).toBeVisible()
  await page.evaluate(() => document.fonts.ready)
  await cube.scrollIntoViewIfNeeded()
  const print = () =>
    cube.evaluate(el => {
      const sample = document.createElement('canvas')
      sample.width = sample.height = 40
      sample.getContext('2d').drawImage(el, 0, 0, 40, 40)
      return sample.toDataURL()
    })
  const before = await print()
  await cube.press('ArrowRight')
  await expect.poll(print).not.toBe(before)
  await cube.press('Home')
  await expect.poll(print).toBe(before)
  const { x, y, width, height } = await cube.boundingBox()
  await page.mouse.move(x + width / 2, y + height / 2)
  await page.mouse.down()
  await page.mouse.move(x + width * 0.73, y + height * 0.56, { steps: 5 })
  await page.mouse.up()
  await expect.poll(print).not.toBe(before)
  await page.getByRole('button', { name: 'Reset view' }).click()
  await expect.poll(print).toBe(before)
  await page.getByRole('link', { name: 'Follow the argument' }).click()
  await expect(page).toHaveURL(article + '#rules')
  await turn(page, 'quantum')
  await page.getByRole('link', { name: 'Check the measurement formula' }).click()
  await expect(page).toHaveURL(result + '#passage-3')
  await expect(page.locator('.folio-sheet .textLayer')).toContainText('Born probabilities', {
    timeout: 14000,
  })
  await page.goBack()
  await expect(page).toHaveURL(article + '#quantum')
  await expect(page.locator('.walk-jumps [aria-current]')).toHaveAttribute('href', '#quantum')
  expect(errors).toEqual([])
})

test('move the single miss with a keyboard or a tap and test each coloring obstruction', async ({ page }) => {
  await open(page, 'rules')
  await expect(read(page, 'rules')).toContainText('(0, 1) · Match')
  await page.locator('#rules input').press('ArrowRight')
  await expect(read(page, 'rules')).toContainText('(0, 3) · Differ')
  const view = await turn(page, 'plan')
  const plan = read(page, 'plan')
  await expect(plan).toContainText('41 out of 42')
  await expect(plan).toContainText('only miss is (0, 1)')
  await page.locator('#plan [value="1"][type="radio"]').press('ArrowLeft')
  await expect(plan).toContainText('only miss is (9, 1)')
  await view.locator('[data-input="11"]').click()
  await expect(plan).toContainText('only miss is (0, 1)')
  await page.locator('#plan select').selectOption('0')
  await page.locator('#plan input[value="1"]').check()
  await expect(plan).not.toContainText('only miss is (0, 1)')
  await page.getByRole('button', { name: /Restore the printed plan/ }).click()
  await expect(plan).toContainText('only miss is (0, 1)')
  await expect(page.locator('#plan select')).toHaveValue('11')
  await turn(page, 'join')
  await turn(page, 'graph')
  await page.getByRole('radio', { name: 'Triangle' }).check()
  await expect(read(page, 'graph')).toContainText('Vertices 0, 2 and 8')
  await turn(page, 'branches')
  const branch = read(page, 'branches')
  for (const [a, b, v] of [
    ['a', 'b', 9],
    ['a', 'c', 7],
    ['b', 'c', 9],
    ['b', 'b', 7],
  ]) {
    await page.locator('[data-bind="one"][value="' + a + '"]').check()
    await page.locator('[data-bind="eleven"][value="' + b + '"]').check()
    await expect(branch).toContainText('Two demands on vertex ' + v)
    await expect(branch).toContainText(v + ' to take a')
    await expect(branch).toContainText(v + ' to take c')
  }
})

test('compare exact probabilities and inspect different plans on the same face', async ({ page }) => {
  await open(page, 'quantum')
  await turn(page, 'quantum')
  // The sticky figure duplicates the inline one. Only the inline diagram is exposed to assistive technology.
  const table = page.locator('#quantum')
  await expect(table.locator('.argument-plate')).toHaveAccessibleName(/1\/24, 1\/24, 1\/6/)
  const testInput = page.locator('#quantum input')
  await testInput.press('Home')
  await expect(table.locator('.argument-plate')).toHaveAccessibleName(/Match probability 1\./)
  await expect(table.locator('.argument-plate')).toHaveAccessibleName(/1\/4, 0, 0, 0/)
  await testInput.press('ArrowRight')
  await expect(read(page, 'quantum')).toContainText('perpendicular')
  const face = await turn(page, 'face')
  const plan = read(page, 'face')
  await expect(plan).toContainText('Plan 13 misses only (0, 1)')
  await page.getByRole('button', { name: 'Next plan with this miss' }).click()
  await expect(plan).toContainText('Plan 21 misses only (0, 1)')
  await face.locator('[data-select-miss="2"]').click()
  await expect(plan).toContainText('misses only (0, 4)')
  await expect(page.locator('[data-member]')).toBeHidden()
  const slider = page.locator('[data-bind="miss"]')
  await expect(slider).toHaveValue('2')
  await slider.press('End')
  await expect(plan).toContainText('misses only (9, 9)')
  await expect(slider).toHaveAttribute('aria-valuetext', '42 of 42')
  await turn(page, 'extra')
  await page.getByRole('radio', { name: 'Color 2' }).check()
  await expect(read(page, 'extra')).toContainText('They differ.')
  await expect(read(page, 'extra')).toContainText('only failed test is still (0, 1)')
  await turn(page, 'face')
  await expect(slider).toHaveValue('41')
})

test('steps remain readable in both layouts and the controls expose their meaning', async ({ page }) => {
  await open(page, 'plan')
  for (const size of [
    { width: 1280, height: 760 },
    { width: 320, height: 640 },
    { width: 1120, height: 640 },
  ]) {
    await page.setViewportSize(size)
    const plate = await turn(page, 'plan')
    await expect(plate.locator('.walk-plate')).toBeInViewport()
    await expect(plate.locator('.argument-plate')).toHaveAttribute('aria-label', /passes 41/)
    await expect(page.locator('#plan .argument-plate')).toHaveAccessibleName(/passes 41/)
    expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBeLessThanOrEqual(size.width)
    await expect(page.locator('.walk-desk .walk-plate')).toHaveCount(size.width > 1000 ? 1 : 0)
  }
  await page.locator('#branches summary').click()
  await page.locator('#quantum summary').click()
  const audit = await new AxeBuilder({ page }).include('article').analyze()
  expect(audit.violations.map(r => [r.id, r.nodes[0].target])).toEqual([])
})

test.describe('print and text-only access', () => {
  test.use({ javaScriptEnabled: false })
  test('the complete argument, obstruction table and citations work without scripts', async ({ page }) => {
    await page.goto(result)
    await page.getByRole('link', { name: 'Follow the illustrated argument' }).click()
    await expect(page.locator('.model-cube img')).toBeVisible()
    await expect(page.locator('.walk-step figure:visible')).toHaveCount(9)
    await expect(page.locator('.walk-controls:visible')).toHaveCount(0)
    await page.locator('#branches summary').click()
    await expect(page.locator('#branches tbody tr:visible')).toHaveCount(4)
    await expect(page.locator('.walk-end')).toContainText('The gap closes')
    await expect(page.getByRole('link', { name: 'The 100 classical plans' })).toHaveAttribute(
      'href',
      /\/blob\/[0-9a-f]{40}\/PalomarPackages\/OutcomeEquality\/data.json$/
    )
    await page.emulateMedia({ media: 'print' })
    await expect(page.locator('.walk-step figure:visible')).toHaveCount(9)
    await expect(page.locator('.argument-index')).toBeHidden()
  })
})
