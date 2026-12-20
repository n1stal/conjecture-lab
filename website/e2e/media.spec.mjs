import { expect,test } from '@playwright/test'

test('the 36-second film starts only on request, can seek, and returns keyboard focus', async ({page})=>{
  const movie=[]
  page.on('request',req=>{
    if (/\/film\.(mp4|webm)$/.test(req.url())) movie.push(req.url())
  })
  await page.emulateMedia({reducedMotion:'reduce'})
  await page.goto('/')
  const player=page.locator('dialog.film video')
  const launch=page.getByRole('link',{name:/Watch film/})
  const listen=page.locator('.listen')
  await expect(launch).toBeVisible()
  await expect(listen).toHaveAttribute('aria-pressed','false')
  expect(await player.evaluate(v=>v.paused)).toBe(true)
  expect(movie).toEqual([])
  await launch.focus()
  await launch.press('Enter')
  await expect(player).toBeVisible()
  await expect.poll(()=>player.evaluate(v=>v.readyState),{timeout:14000}).toBeGreaterThanOrEqual(2)
  await expect.poll(()=>player.evaluate(v=>v.currentTime)).toBeGreaterThan(0)
  expect(Math.abs(await player.evaluate(v=>v.duration) - 36)).toBeLessThan(.04)
  expect(movie.length).toBeGreaterThan(0)
  await player.evaluate(v=>{
    v.pause()
    v.currentTime=21.93
    v.textTracks[0].mode='showing'
  })
  await expect.poll(()=>player.evaluate(v=>v.textTracks[0].activeCues?.[0]?.text)).toContain('area')
  await page.keyboard.press('Escape')
  await expect(player).not.toBeVisible()
  await expect(launch).toBeFocused()
  expect(await player.evaluate(v=>v.paused)).toBe(true)
  await launch.click()
  await page.getByRole('link',{name:'Read the transcript'}).click()
  await expect(page).toHaveURL(/\/about\/#film$/)
  await expect(page.locator('.film-scenes li')).toHaveCount(7)
  await expect(page.locator('.film-scenes a')).toHaveCount(3)
})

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

test('the server sends seekable media bytes and an English captions file',async({request})=>{
  for (const ext of ['mp4','webm']) {
    const response=await request.get('/film.'+ext,{headers:{Range:'bytes=0-63'}})
    expect(response.status()).toBe(206)
    expect(response.headers()['content-range']).toMatch(/^bytes 0-63\/\d+$/)
    expect((await response.body()).length).toBe(64)
  }
  const captions=await request.get('/film.vtt')
  expect(captions.headers()['content-type']).toContain('text/vtt')
  expect(await captions.text()).toContain('00:00:36.000')
})
