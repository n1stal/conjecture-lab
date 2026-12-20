import { mountFigure, renderFigure, figureTitles } from '../figures/index.mjs'

mountFigure(document)

// In the gallery, preserve the original article links without JavaScript.
// A fragment opens any instrument directly and Back returns to the gallery.
const gallery = document.querySelector('.figure-window')
if (gallery?.showModal) {
  const links = [...document.querySelectorAll('a[data-plate]')]
  const live = gallery.querySelector('.gallery-live')
  const heading = gallery.querySelector('[data-caption]')
  const paper = gallery.querySelector('.gallery-paper a')
  function display() {
    const index = links.findIndex(a => a.dataset.plate === location.hash.slice(1))
    if (index < 0) {
      gallery.close()
      return
    }
    const a = links[index], id = a.dataset.plate
    heading.textContent = 'Figure ' + String(index+1).padStart(2,'0') + ' / ' + String(links.length).padStart(2,'0')
    paper.href = a.getAttribute('href').split('#')[0]
    gallery.setAttribute('aria-label',figureTitles[id])
    live.innerHTML = renderFigure(id)
    mountFigure(live)
    if (!gallery.open) gallery.showModal()
    gallery.scrollTop = 0
  }
  for (const a of links) {
    a.setAttribute('aria-haspopup','dialog')
    a.addEventListener('click', event => {
      if (event.metaKey || event.ctrlKey || event.altKey || event.shiftKey) return
      event.preventDefault()
      history.pushState({figure:true},'', '#'+a.dataset.plate)
      display()
    })
  }
  for (const btn of gallery.querySelectorAll('[data-step]')) {
    btn.addEventListener('click', () => {
      const current = links.findIndex(a => a.dataset.plate === location.hash.slice(1))
      const next = (current + links.length + Number(btn.dataset.step)) % links.length
      history.replaceState(history.state,'','#'+links[next].dataset.plate)
      display()
    })
  }
  gallery.addEventListener('close',()=>{
    if (gallery.open) return
    live.replaceChildren()
    if (links.some(a => a.dataset.plate === location.hash.slice(1))) {
      if (history.state?.figure) history.back()
      else history.replaceState(null,'',location.pathname+location.search)
    }
  })
  window.addEventListener('hashchange',display)
  display()
}
