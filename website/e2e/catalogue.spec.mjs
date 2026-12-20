import { expect, test } from '@playwright/test'
import AxeBuilder from '@axe-core/playwright'
import { loadCorpus } from '../lib/corpus.mjs'
import { areaPath, resultPath, slug } from '../lib/html.mjs'

const { areas, entries } = loadCorpus()
const visible = page => page.locator('.catalogue-item:visible')
const ids = page => visible(page).evaluateAll(items => items.map(item => item.dataset.id))
const clippedLabels = page => page.locator('.catalogue-head h1, .field-name, .catalogue-choice, .catalogue-select .eyebrow').evaluateAll(nodes =>
  nodes.filter(el => el.scrollWidth > el.clientWidth + 1 ||
    (!el.textContent.includes(' ') && el.offsetHeight > 1.5 * parseFloat(getComputedStyle(el).lineHeight)))
    .map(el => el.textContent))

test('search folds accents, combines filters and preserves state across history', async ({ page }) => {
  await page.goto('/catalogue/?q=Erdos#find')
  const query = page.locator('#find')
  await expect(query).toBeFocused()
  const matches = await ids(page)
  expect(matches).toContain('erdos-graham-1979-infinite-triplefree-density')
  await query.fill('Erdős')
  expect(await ids(page)).toEqual(matches)
  await page.getByLabel('Field', { exact: true }).selectOption('number-theory')
  await page.getByLabel('Proof type').selectOption('catalogue')
  const filtered = entries.filter(e => matches.includes(e.id) && e.area === 'Number theory' && e.track === 'catalogue')
  expect(await ids(page)).toEqual(filtered.map(e => e.id))
  const url = page.url()
  await expect(page.getByRole('button', { name: 'Copy link' })).toBeVisible()
  await expect(page.locator('#catalogue-url')).toHaveText(url)
  await page.reload()
  expect(await ids(page)).toEqual(filtered.map(e => e.id))
  await query.fill('no-such-topic-anywhere')
  await expect(page.getByRole('heading', { name: 'No matching entries' })).toBeVisible()
  await page.goBack()
  await expect(page).toHaveURL(url)
  await expect(query).toHaveValue('Erdős')
  expect(await ids(page)).toEqual(filtered.map(e => e.id))
  await page.locator('.catalogue-clear').click()
  expect(await ids(page)).toEqual(entries.map(e => e.id))
})

test('sorts by publication date or displayed title and restores editorial order', async ({ page }) => {
  await page.goto('/catalogue/?sort=newest')
  const newest = [...entries].sort((a, b) => b.date.localeCompare(a.date))
  expect(await ids(page)).toEqual(newest.map(e => e.id))
  const sort = page.getByLabel('Sort by')
  await sort.selectOption('title')
  const alphabetical = await visible(page).locator('h2').allTextContents()
  const order = new Intl.Collator('en', { sensitivity: 'base', numeric: true })
  expect(alphabetical).toEqual([...alphabetical].sort(order.compare))
  await sort.selectOption('impact')
  expect(await ids(page)).toEqual(entries.map(e => e.id))
  await expect(page).toHaveURL(/\/catalogue\/$/)
})

test('saved view updates across tabs, including removal of the final bookmark', async ({ page, context }) => {
  await page.goto('/catalogue/?view=saved')
  await expect(page.getByText('No saved entries yet')).toBeInViewport()
  const other = await context.newPage()
  await other.goto('/catalogue/')
  const bookmark = other.locator('.catalogue-item .save-result').first()
  await bookmark.click()
  await expect(visible(page)).toHaveCount(1)
  await expect(visible(page).locator('h2 a')).toHaveAttribute('href', resultPath(entries[0].id))
  await expect(page.locator('.catalogue-share')).toBeHidden()
  await page.reload()
  await expect(visible(page)).toHaveCount(1)
  await visible(page).locator('.save-result').click()
  await expect(bookmark).toHaveAttribute('aria-pressed', 'false')
  await page.getByRole('button', { name: 'Show all entries' }).click()
  await expect(visible(page)).toHaveCount(entries.length)
})

test('field navigation retains the query and fits a narrow screen', async ({ page }) => {
  await page.setViewportSize({ width: 320, height: 680 })
  await page.goto(areaPath('Quantum information') + '?q=Bell')
  const field = page.getByLabel('Field', { exact: true })
  await expect(field).toHaveValue('quantum-information')
  await field.selectOption('graph-theory')
  await expect(page).toHaveURL(/\/fields\/graph-theory\/\?q=Bell$/)
  await expect(page.locator('#find')).toHaveValue('Bell')
  await page.locator('.catalogue-clear').click()
  expect(await ids(page)).toEqual(entries.filter(e => e.area === 'Graph theory').map(e => e.id))
  await page.evaluate(() => document.fonts.ready)
  expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(320)
})

test('every field has its full reading list and unbroken controls on a narrow phone', async ({ page }) => {
  await page.setViewportSize({ width: 320, height: 680 })
  for (const area of areas) {
    await page.goto(areaPath(area))
    await page.evaluate(() => document.fonts.ready)
    await expect(page.locator('.catalogue-head h1')).toHaveText(area)
    await expect(page.locator('.catalogue-head [data-figure]')).toHaveAttribute('data-figure', slug(area))
    expect(await ids(page), area).toEqual(entries.filter(entry => entry.area === area).map(entry => entry.id))
    expect(await clippedLabels(page), area).toEqual([])
    expect(await page.evaluate(() => document.documentElement.scrollWidth), area).toBe(320)
  }
})

test('the cover links to the list and the selected field announces the available count', async ({ page }) => {
  await page.goto('/catalogue/')
  await page.getByRole('link', { name: 'Browse entries' }).click()
  await expect(page).toHaveURL(/#entries$/)
  await expect(visible(page).first().locator('h2')).toBeInViewport()
  await page.getByLabel('Field', { exact: true }).selectOption('quantum-information')
  await page.getByLabel('Proof type').selectOption('registered')
  const n = entries.filter(entry => entry.area === 'Quantum information' && entry.registered).length
  const selected = page.locator('.catalogue-field[aria-current]')
  await expect(selected).toHaveAccessibleName(`Quantum information, ${n} ${n === 1 ? 'entry' : 'entries'}, clear filter`)
  await expect(page.locator('.catalogue-plate .is-shown')).toHaveAttribute('href', '#engraving-quantum-information')
  const { violations } = await new AxeBuilder({ page }).include('.catalogue-index').analyze()
  expect(violations).toEqual([])
})

test('illustrated field filters retain other criteria and show available counts', async ({ page }) => {
  await page.goto('/catalogue/?proof=catalogue')
  const formal = entries.filter(e => e.track === 'catalogue')
  const fields = page.locator('.catalogue-field')
  await expect(fields).toHaveCount(areas.length)
  const numberTheory = fields.filter({ hasText: 'Number theory' })
  await numberTheory.click()
  await expect(numberTheory).toHaveAttribute('aria-current', 'true')
  await expect(page.getByLabel('Field', { exact: true })).toHaveValue('number-theory')
  await expect(page).toHaveURL(/field=number-theory/)
  expect(await ids(page)).toEqual(formal.filter(e => e.area === 'Number theory').map(e => e.id))
  const counts = await fields.evaluateAll(nodes => Object.fromEntries(nodes.map(el =>
    [el.dataset.filter, Number(el.querySelector('.field-count').textContent)])))
  expect(counts).toEqual(Object.fromEntries(areas.map(area =>
    [slug(area), formal.filter(e => e.area === area).length])))
  await numberTheory.click()
  await expect(numberTheory).not.toHaveAttribute('aria-current')
  await expect(page).toHaveURL(/\/catalogue\/\?proof=catalogue$/)
  expect(await ids(page)).toEqual(formal.map(e => e.id))
})

test('compact view keeps scope warnings and direct links to the original evidence', async ({ page }) => {
  await page.goto('/catalogue/')
  await page.getByRole('button', { name: 'Compact' }).click()
  await expect(page).toHaveURL(/layout=compact/)
  await page.reload()
  await expect(page.locator('.catalogue-density')).toHaveAttribute('aria-pressed', 'true')
  await expect(page.locator('.catalogue-abstract:visible')).toHaveCount(0)
  await expect(page.locator('.catalogue-scope').first()).toBeVisible()
  const materials = await visible(page).evaluateAll(rows => rows.map(row => [
    row.querySelector('.catalogue-status').getAttribute('href'),
    ...Array.from(row.querySelectorAll('.catalogue-materials a'), a => a.getAttribute('href')),
  ]))
  expect(materials).toEqual(entries.map(({ id, links }) => [
    resultPath(id) + '#verification', links.pdf || links.proof, links.lean || links.tex,
  ].filter(Boolean)))
  await page.evaluate(() => window.scrollTo(0, 4200))
  const firstOnScreen = await visible(page).evaluateAll(items => {
    const top = document.querySelector('.catalogue-dock').getBoundingClientRect().bottom
    return items.find(item => item.getBoundingClientRect().bottom > top).dataset.id
  })
  await page.locator('.catalogue-density').click()
  await expect(page.locator(`[data-id="${firstOnScreen}"] .catalogue-abstract`)).toBeInViewport()
})

test('search finds Lean declarations and moves focus to the first result by keyboard', async ({ page }) => {
  const entry = entries.find(e => e.theorems.length)
  await page.setViewportSize({ width: 320, height: 680 })
  await page.goto('/catalogue/')
  const search = page.getByRole('searchbox', { name: 'Search the catalogue' })
  await page.evaluate(() => window.scrollTo(0, 10000))
  await search.fill(entry.theorems[0])
  expect(await ids(page)).toContain(entry.id)
  await search.press('ArrowDown')
  const first = visible(page).first().locator('h2 a')
  await expect(first).toBeFocused()
  await expect(first).toBeInViewport()
  expect(await first.evaluate(e => e.getBoundingClientRect().top >=
    document.querySelector('.catalogue-dock').getBoundingClientRect().bottom)).toBe(true)
  await search.focus()
  await search.press('Escape')
  await expect(search).toHaveValue('')
  await expect(visible(page)).toHaveCount(entries.length)
  await page.evaluate(() => window.scrollTo(0, 0))
  const summary = page.locator('.catalogue-impact summary')
  await summary.click()
  await expect(page.locator('.catalogue-impact p')).toBeInViewport({ ratio: 0.99 })
  await page.keyboard.press('Escape')
  await expect(summary).toBeFocused()
  await expect(page.locator('.catalogue-impact p')).toBeHidden()
})

test('field illustrations honor reduced motion and focus without splitting words at 320px', async ({ page }) => {
  await page.emulateMedia({ reducedMotion: 'reduce' })
  await page.setViewportSize({ width: 320, height: 680 })
  await page.goto('/catalogue/?field=quantum-information&proof=registered&sort=title')
  await page.evaluate(() => document.fonts.ready)
  const algebra = page.locator('.catalogue-field[data-filter="algebra"]')
  const drawing = algebra.locator('.catalogue-engraving')
  const initial = await drawing.innerHTML()
  await algebra.focus()
  await page.evaluate(() => new Promise(resolve => requestAnimationFrame(() => requestAnimationFrame(resolve))))
  expect(await drawing.innerHTML()).toBe(initial)
  await expect(drawing).toHaveCSS('transform', 'none')
  await expect(page.locator('.catalogue-plate .is-shown')).toHaveAttribute('href', '#engraving-quantum-information')
  expect(await clippedLabels(page)).toEqual([])
  expect(await page.evaluate(() => document.documentElement.scrollWidth)).toBe(320)
  await page.emulateMedia({ reducedMotion: 'no-preference' })
  await algebra.blur()
  await algebra.focus()
  await expect.poll(async () => (await drawing.innerHTML()) !== initial).toBe(true)
  await expect(page.locator('.catalogue-plate .is-shown')).toHaveAttribute('href', '#engraving-algebra')
  await algebra.blur()
  await expect(page.locator('.catalogue-plate .is-shown')).toHaveAttribute('href', '#engraving-quantum-information')
})

test.describe('without JavaScript', () => {
  test.use({ javaScriptEnabled: false })
  test('every entry and field is reachable as an ordinary link', async ({ page }) => {
    await page.goto('/catalogue/')
    await expect(page.locator('#find')).toBeHidden()
    const paths = await page.locator('.catalogue-item h2 a').evaluateAll(links => links.map(a => a.pathname))
    expect(paths).toEqual(entries.map(e => resultPath(e.id)))
    await page.locator('.catalogue-fields').getByText('Algebra').click()
    await expect(page).toHaveURL(/\/fields\/algebra\/$/)
    expect(await ids(page)).toEqual(entries.filter(e => e.area === 'Algebra').map(e => e.id))
  })
})
