import { cumulative, intervals, trials, barWidth, budgetFormula, budgetSummary, number } from './index.mjs'

function mountStudy(root) {
  const find = selector => root.querySelector(selector)
  const set = (key, text) => { find(`[data-hp="${key}"]`).textContent = text }
  const slider = find('input[type="range"]')
  const plot = find('.hp-plot')
  const total = find('.hp-total')
  const bars = find('.hp-interval')
  const prev = find('[data-hp-step="-1"]')
  const next = find('[data-hp-step="1"]')
  const individual = () => find('input[name="hp-mode"]:checked').value === 'interval'

  function showReading() {
    const single = individual()
    const step = slider.valueAsNumber
    const row = (single ? intervals : cumulative)[step - 1]
    total.hidden = single
    bars.hidden = !single
    for (const layer of [total, bars]) {
      layer.querySelectorAll('i').forEach((mark, i) => mark.classList.toggle('hp-current', i === step - 1))
    }
    const dot = total.querySelector('.hp-current')
    const guide = total.querySelector('.hp-guide')
    guide.style.left = dot.style.left
    guide.style.height = dot.style.bottom
    slider.style.setProperty('--progress', `${100 * (step - 1) / (intervals.length - 1)}%`)
    prev.disabled = step === 1
    next.disabled = step === intervals.length
    set('position', `${step} / ${intervals.length}`)
    set('extra', `+${number(row.extra)}`)
    for (const key of ['size', 'control', 'arm1']) set(key, `${number(row[key])} B`)
    const reading = `${single ? 'Interval' : 'Through interval'} ${step} of ${intervals.length}. ${number(row.size)} text bytes. Original model ${number(row.control)} bytes, smaller model ${number(row.arm1)} bytes. ${number(row.extra)} extra bytes.`
    slider.setAttribute('aria-valuetext', reading)
    if (root.classList.contains('hp-ready') && document.activeElement !== slider) set('reading', reading)
  }

  slider.addEventListener('input', showReading)
  find('.hp-views').addEventListener('change', showReading)
  for (const button of [prev, next]) {
    button.addEventListener('click', () => {
      slider.valueAsNumber += Number(button.dataset.hpStep)
      showReading()
    })
  }
  // The range and arrow buttons offer the same selection as a tap on the plot.
  plot.addEventListener('click', event => {
    const { left, width } = plot.getBoundingClientRect()
    const selected = (event.clientX - left) / width * cumulative.at(-1).size
    const single = individual()
    const index = cumulative.findIndex((d, i) =>
      selected <= (single ? d.size : (d.size + (cumulative[i + 1]?.size ?? d.size)) / 2))
    slider.valueAsNumber = index < 0 ? intervals.length : index + 1
    showReading()
  })

  function showBudget() {
    const id = find('input[name="hp-trial"]:checked').value
    const trial = trials.find(row => row.id === id)
    const bar = find('.hp-scale div')
    bar.classList.toggle('hp-loss', trial.saved < 0)
    bar.style.width = barWidth(trial.saved)
    set('formula', budgetFormula(trial))
    set('margin', budgetSummary(trial))
  }

  find('.hp-budget fieldset').addEventListener('change', showBudget)
  showReading()
  showBudget()
  root.classList.add('hp-ready')
}

document.querySelectorAll('.hp-study').forEach(mountStudy)
