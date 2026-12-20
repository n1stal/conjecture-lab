import { expect,test } from '@playwright/test'

test('the score is opt-in and suspends in a modal',async({page})=>{
  await page.emulateMedia({reducedMotion:'reduce'})
  await page.addInitScript(()=>{
    const Original=window.AudioContext||window.webkitAudioContext
    if(!Original) return
    window.AudioContext=class extends Original{
      constructor(opts) {super(opts); window.scoreContext=this}
    }
  })
  await page.goto('/')
  const sound=page.locator('.listen')
  if(!(await sound.isVisible())) return
  expect(await page.evaluate(()=>!!window.scoreContext)).toBe(false)
  await sound.click()
  await expect(sound).toHaveAttribute('aria-pressed','true')
  const state=()=>page.evaluate(()=>window.scoreContext.state)
  await expect.poll(state).toBe('running')
  await page.keyboard.press('/')
  await expect.poll(state).toBe('suspended')
  await page.keyboard.press('Escape')
  await expect.poll(state).toBe('running')
  await sound.click()
  await expect(sound).toHaveAttribute('aria-pressed','false')
  await expect.poll(state).toBe('suspended')
})

test('the cover leads to the catalogue and contains no player or transcript',async({page,request})=>{
  for (const url of ['/','/about/']) {
    await page.goto(url)
    await expect(page.locator('video, .play-film, #film, [href*="/film."]')).toHaveCount(0)
    if(url==='/') await expect(page.getByRole('link',{name:'Explore the catalogue'})).toBeVisible()
  }
  for(const name of ['film.mp4','film.webm','film.vtt']) {
    expect((await request.get('/'+name)).status()).toBe(404)
  }
})
