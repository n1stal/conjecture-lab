const input = document.getElementById('ref-search')
const count = document.getElementById('ref-count')
const empty = document.querySelector('.ref-empty')
const normalize = text => text.normalize('NFKD').replace(/\p{M}/gu,'').toLowerCase()
const groups = Array.from(document.querySelectorAll('.ref-group'), section => {
  const title = section.querySelector('h2').textContent
  return {
    section, nav:document.querySelector(`.citation-layout nav a[href="#${section.id}"]`),
    items:Array.from(section.querySelectorAll('.reference'), row => ({
      row, text:normalize(title + ' ' + row.textContent),
    })),
  }
})

function filter() {
  const words = normalize(input.value).trim().split(/\s+/).filter(Boolean)
  let total = 0
  for (const {items, section, nav} of groups) {
    let visible = 0
    for (const {row, text} of items) {
      row.hidden = !words.every(word => text.includes(word))
      if (!row.hidden) visible++
    }
    section.hidden = nav.hidden = !visible
    nav.querySelector('span').textContent = visible
    total += visible
  }
  count.textContent = words.length ? `${total} matching ${total === 1 ? 'reference' : 'references'}` : ''
  empty.hidden = total !== 0
}

input.addEventListener('input', filter)
empty.querySelector('button').addEventListener('click', () => {
  input.value = ''
  filter()
  input.focus()
})
// The three examples are shortcuts, even after filtering the list.
document.querySelector('.citation-examples').addEventListener('click', e => {
  if (e.target.closest('a')) {
    input.value = ''
    filter()
  }
})
filter()
