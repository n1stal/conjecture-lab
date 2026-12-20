import {
  areaId, bellId, centroidId, floodingId, franklId, triplesId,
  bellScore, bellTests, chebyshev, factorsOf3, flood, scaledArea, setNames, setOrder, unionClosure,
} from './models.mjs'
import { plot } from './graphics.mjs'

const examples = {
  [floodingId]: {
    title: 'A broadcast in three rounds',
    intro: 'The orange sources send a message to every neighbor. In each later round, recipients send to every neighbor except those who just sent them the message.',
    start: { k: 4, round: 1 },
    thumbnail: { k: 5, round: 2 },
    controls: state =>
      slider('k', 'Sources', state, 3, 8) +
      choices('round', 'Round', state, [1, 2, 3, 4].map(r => [r, r])) +
      '<button class="figure-play" type="button" data-play>Play rounds</button>',
    read({ k, round }) {
      const { radius, rounds } = flood(k)
      const steps = [
        `The ${k} sources each send three messages.`,
        'Some neighbors send to each other at the same time. The messages stay within their blocks.',
        'Messages cross between blocks. Each recipient hears from all its neighbors at once.',
        'No messages remain to send. The last active round was the third.',
      ]
      const duration = rounds.length - 1
      const required = radius + k - 1
      return `<p>${steps[round - 1]}</p>
        <div class="figure-metrics">${metric('Vertices', 6 * k)}${metric('Radius', radius)}</div>
        <div class="figure-equation">${k} × ${duration} = ${k * duration} ${k * duration < required ? '&lt;' : '='} ${required}</div>`
    },
    foot: 'Turau proposed that the number of sources times the flooding time must be at least the radius plus the number of sources minus one. Here the two sides tie at three sources. From four onward, three rounds beat that bound.',
  },
  [bellId]: {
    title: 'Forty-two tests of entanglement',
    intro: 'Alice and Bob each see one input and pick one of four labels without communicating. They must match on = and differ on ≠. Blue marks a pass, orange a miss.',
    start: { strategy: 'local', test: 1 },
    controls: state =>
      choices('strategy', 'Strategy', state, [['local', 'Local'], ['quantum', 'Quantum']]) +
      slider('test', 'Input pair', state, 1, bellTests.length),
    read({ strategy, test }) {
      const pair = bellTests[test - 1]
      const score = bellScore(strategy)
      const passed = pair[strategy] === Number(pair.equal)
      const response = strategy === 'local'
        ? `Alice replies ${pair.alice} and Bob replies ${pair.bob}.`
        : `The probability of matching is ${pair.quantum === 1 ? '100%' : '0%'}.`
      return `<div class="figure-metrics">${metric('Tests won', `${score.wins}/42`)}${metric('Bell score', score.value)}</div>
        <p><strong class="figure-${passed ? 'pass' : 'miss'}">${passed ? 'Pass' : 'Miss'}.</strong>
        Inputs (${pair.i}, ${pair.j}) require ${pair.equal ? 'identical' : 'different'} labels. ${response}</p>`
    },
    foot: 'The best fixed local answers pass 41 tests. Sharing randomness cannot improve that average. With an entangled pair of four-level systems, the players pass all 42. The Bell score counts matches on = minus matches on ≠.',
  },
  [areaId]: {
    title: 'Measuring a shrinking lemniscate',
    intro: 'The dots on the unit circle are the roots of zⁿ − 1. The shaded region is where |zⁿ − 1| &lt; t. Hold t fixed and increase the degree n.',
    start: { n: 8, t: 0.85 },
    thumbnail: { n: 10, t: 0.96 },
    controls: state =>
      slider('n', 'Degree n', state, 2, 48) +
      slider('t', 'Level t', state, 0.1, 0.95, 0.01),
    read({ n, t }) {
      const area = scaledArea(n, t)
      const limit = -Math.PI * Math.log1p(-t * t)
      return `<div class="figure-metrics">${metric('Area × n', area.toPrecision(5))}${metric('Limit', limit.toPrecision(5))}</div>
        <p>The ${n} regions together have area about ${(area / n).toPrecision(4)}. Multiplying by the degree reveals a limit of −π log(1 − t²).</p>`
    },
    foot: 'This example approaches the same scaled limit as the infimum over all monic polynomials with roots in the closed unit disk. The theorem concerns fixed levels strictly between zero and one.',
  },
  [centroidId]: {
    title: 'The tightest enclosing circle',
    intro: 'The teal dots are roots. Inside the shaded curve, the product of distances to all roots is at most one. Change the spacing to see why the gaps matter.',
    start: { n: 5, level: 1 },
    thumbnail: { n: 4, level: 1 },
    controls: state =>
      slider('n', 'Degree n', state, 2, 8) +
      choices('level', 'Root spacing', state, [[2, 'Closer'], [1, 'Touching'], [0.5, 'Apart']]),
    read({ n, level }) {
      const { bound, right } = chebyshev(n, level)
      const explanation = level === 1
        ? 'The lobes just touch. The outer tips reach the circle, so no smaller radius works in general.'
        : level > 1
          ? 'The lobes merge into one connected region. The tips sit inside the circle.'
          : 'The dotted line passes through a gap. The theorem no longer applies and the tips cross the circle.'
      return `<div class="figure-metrics">${metric('Radius R', bound.toFixed(4))}${metric('Right tip', right.toFixed(4))}</div>
        <p>${explanation}</p>`
    },
    foot: 'If no line separates the region, it fits in a circle of radius R = 2<sup>1−1/n</sup> about the mean of the roots. The touching configuration uses the roots of a scaled Chebyshev polynomial.',
  },
  [triplesId]: {
    title: 'A sieve that breaks every triple',
    intro: 'Divide each number by 3 as many times as possible. Keep it if that count is even. Pick x to see which of x, 2x and 3x survive in the first 81 integers.',
    start: { x: 14 },
    controls: state => slider('x', 'Starting integer x', state, 1, 27),
    read({ x }) {
      const rows = [x, 2 * x, 3 * x].map((v, i) => {
        const f = factorsOf3(v)
        return `<tr><th scope="row">${['x', '2x', '3x'][i]} = ${v}</th><td>${f}</td>
          <td class="figure-${f % 2 ? 'miss' : 'kept'}">${f % 2 ? 'Out' : 'Kept'}</td></tr>`
      })
      return `<table class="figure-table"><thead><tr><th>Number</th><th>Factors of 3</th><th>Set</th></tr></thead>
        <tbody>${rows.join('')}</tbody></table>
        <p>Doubling leaves the count unchanged. Tripling adds one, so x and 3x can never both stay.</p>`
    },
    foot: 'Over all positive integers, the kept fraction tends to 2/3 + 2/27 + 2/243 + ⋯ = 3/4. This is the largest possible natural density for an infinite set avoiding every such triple.',
  },
  [franklId]: {
    title: 'Building a union-closed family',
    intro: 'Pick any starting sets. Blue marks your choices and orange marks the unions they force. A line connects sets that differ by one element.',
    start: { selected: [0, 1, 3, 6] },
    thumbnail: { selected: [0, 1, 2, 4] },
    controls: state => choices('selected', 'Starting sets', state, setOrder.map(i => [i, setNames[i]])),
    read({ selected }) {
      const { family, counts } = unionClosure(selected)
      const bars = counts.map((count, i) => {
        const ratio = count / (family.size || 1)
        return `<div class="figure-bar"><span>${'abc'[i]}</span>
          <svg viewBox="0 0 100 8" preserveAspectRatio="none" aria-hidden="true">
            <rect width="100" height="8" fill="var(--figure-idle)"/>
            <rect width="${ratio * 100}" height="8" fill="var(--figure-blue)"/>
            <path d="M50 0V8" stroke="var(--figure-ink)" stroke-width="1" vector-effect="non-scaling-stroke"/>
          </svg>
          <span>${family.size ? `${count}/${family.size}` : '—'}</span></div>`
      })
      const most = Math.max(...counts)
      const leaders = [...'abc'].filter((_, i) => counts[i] === most)
      const who = leaders.length === 1 ? `Element ${leaders[0]} occurs` :
        `Elements ${leaders.length === 3 ? 'a, b and c' : leaders.join(' and ')} each occur`
      const explain = most ? `${who} in ${most} of ${family.size} ${family.size === 1 ? 'set' : 'sets'}. The line marks one half.` :
        'Choose a nonempty set to apply the theorem.'
      return `<div class="figure-bars">${bars.join('')}</div><p>${explain}</p>`
    },
    foot: 'For any finite union-closed family of finite sets containing a nonempty member, the paper guarantees some element occurs in more than 38.5000001% of the sets. Frankl’s open conjecture asks for at least 50%.',
  },
}

export const figureIds = Object.freeze(Object.keys(examples))
export const figureTitles = Object.freeze(Object.fromEntries(figureIds.map(id => [id, examples[id].title])))

function metric(name, value) {
  return `<div><span class="figure-label"><span>${labelWithVariable(name)}</span></span><strong>${value}</strong></div>`
}

function labelWithVariable(text) {
  return text.replace(/ ([ntx])$/, ' <var>$1</var>')
}

function display(key, state) {
  if (key === 't') return state.t.toFixed(2)
  if (key === 'test') return `${state.test} / ${bellTests.length}`
  return state[key]
}

function slider(key, title, state, min, max, step = 1) {
  return `<label class="figure-field">
    <span class="figure-label"><span>${labelWithVariable(title)}</span> <span data-display="${key}">${display(key, state)}</span></span>
    <input type="range" min="${min}" max="${max}" step="${step}" value="${state[key]}" data-range="${key}" aria-label="${title}">
  </label>`
}

function pressed(state, key, value) {
  return key === 'selected' ? state.selected.includes(Number(value)) : String(state[key]) === String(value)
}

function choices(key, title, state, options) {
  return `<div class="figure-field" role="group" aria-label="${title}">
    <span class="figure-label">${title}</span>
    <div class="figure-choices figure-${key}">${options.map(([value, name]) =>
      `<button type="button" data-choice="${key}" data-value="${value}" aria-pressed="${pressed(state, key, value)}">${name}</button>`
    ).join('')}</div></div>`
}

export function renderThumbnail(id) {
  if (!Object.hasOwn(examples, id)) return ''
  return plot(id, examples[id].thumbnail ?? examples[id].start, true)
}

export function renderFigure(id) {
  if (!Object.hasOwn(examples, id)) return ''
  const { title, intro, start, controls, read, foot } = examples[id]
  return `<figure class="figure-lab" data-figure="${id}">
    <figcaption class="figure-caption"><h3>${title}</h3><p>${intro}</p></figcaption>
    <div class="figure-workspace">
      <div class="figure-plot">${plot(id, start)}</div>
      <div class="figure-pane">
        <fieldset class="figure-controls" aria-label="${title}" disabled>${controls(start)}</fieldset>
        <div class="figure-reading" aria-live="polite" aria-atomic="true">${read(start)}</div>
      </div>
    </div>
    <p class="figure-foot">${foot}</p>
  </figure>`
}

const mounted = new WeakSet()

function activate(figure) {
  const { figure: id } = figure.dataset
  if (mounted.has(figure) || !Object.hasOwn(examples, id)) return
  mounted.add(figure)
  const { start, read } = examples[id]
  const state = { ...start }
  const play = figure.querySelector('[data-play]')
  const diagram = figure.querySelector('.figure-plot')
  const reading = figure.querySelector('.figure-reading')
  const controls = figure.querySelector('.figure-controls')
  const ranges = controls.querySelectorAll('[data-range]')
  const labels = controls.querySelectorAll('[data-display]')
  const buttons = controls.querySelectorAll('[data-choice]')
  let timer

  function redraw() {
    diagram.innerHTML = plot(id, state)
    reading.innerHTML = read(state)
    for (const input of ranges) input.value = state[input.dataset.range]
    for (const label of labels) label.textContent = display(label.dataset.display, state)
    for (const button of buttons) {
      const { choice, value } = button.dataset
      button.setAttribute('aria-pressed', pressed(state, choice, value))
    }
    if (play) {
      play.textContent = timer ? 'Pause' : state.round === 4 ? 'Replay' : 'Play rounds'
      play.toggleAttribute('data-playing', Boolean(timer))
      figure.toggleAttribute('data-motion', Boolean(timer))
    }
  }

  function pause() {
    clearInterval(timer)
    timer = undefined
  }

  function choose(key, value) {
    pause()
    if (key === 'selected') {
      const s = Number(value)
      state.selected = state.selected.includes(s)
        ? state.selected.filter(i => i !== s)
        : [...state.selected, s]
    } else {
      state[key] = key === 'strategy' ? value : Number(value)
    }
    redraw()
  }

  controls.addEventListener('input', ({ target }) => {
    if (target.dataset.range) choose(target.dataset.range, target.value)
  })
  controls.addEventListener('click', ({ target }) => {
    const { choice, value } = target.dataset
    if (choice) choose(choice, value)
  })
  // Direct taps are optional shortcuts for the labelled keyboard controls.
  diagram.addEventListener('click', ({ target }) => {
    const cell = target.closest('[data-test], [data-set]')
    if (!cell) return
    if (cell.dataset.test) choose('test', cell.dataset.test)
    else choose('selected', cell.dataset.set)
  })
  play?.addEventListener('click', () => {
    if (timer) {
      pause()
    } else {
      if (state.round === 4) state.round = 1
      timer = setInterval(() => {
        if (!figure.isConnected) return pause()
        state.round++
        if (state.round === 4) pause()
        redraw()
      }, 2000)
    }
    redraw()
  })
  controls.disabled = false
}

export function mountFigure(root = document) {
  if (root.matches?.('.figure-lab[data-figure]')) activate(root)
  else root.querySelectorAll('.figure-lab[data-figure]').forEach(activate)
}
