// Section 2 of papers/wigner-inner-interference/paper.tex. Choose one even,
// smooth packet supported on [−0.9,0.9]. The normalization cancels in the ratio.
export const centers = [0, 10, 30]
const radius = .9
export const packet = t => Math.abs(t) < radius ? Math.exp(-t * t / (radius ** 2 - t * t)) : 0
const test = [-1, 1, 1]
const pairs = [[0, 1], [0, 2], [1, 2]].map(([i, j]) => ({
  i, j, position: (centers[i] + centers[j]) / 2, distance: centers[j] - centers[i],
}))

// For v = (−1,1,1), <v/√3 | S/3 | v/√3> = vᵀSv/9.
// Each off-diagonal term occurs in both orientations.
export function terms(sign) {
  return [test.length, ...pairs.map(({ i, j, position }) =>
    2 * test[i] * test[j] * (position === 20 ? sign : 1))]
}

const steps = 240
const peak = 2 / (3 * Math.PI)
export function slices() {
  // At the midpoint x, set y = q_i − q_j + 2t in the Wigner integral.
  // Summing the two orientations yields peak × cos(dp) × E[cos(2pt)].
  // E uses density proportional to b². Integrate the even function on t ≥ 0.
  const nodes = Array.from({ length: 128 }, (_, k) => (k + .5) * radius / 128)
  const weights = nodes.map(t => packet(t) ** 2)
  const mass = weights.reduce((s, w) => s + w, 0)
  const samples = Array.from({ length: steps + 1 }, (_, k) => {
    const p = (2 * k / steps - 1) * Math.PI / 5
    const envelope = weights.reduce((s, w, j) => s + w * Math.cos(2 * p * nodes[j]), 0) / mass
    return { p, envelope }
  })
  return pairs.map(pair => ({ ...pair, points: samples.map(({ p, envelope }) => ({
    p, value: peak * envelope * Math.cos(pair.distance * p),
  })) }))
}

const round = x => Math.round(10 * x) / 10
const label = (x, y, text, size = 22, ink = 'var(--figure-ink)') =>
  `<text x="${round(x)}" y="${y}" text-anchor="middle" dominant-baseline="central" font-size="${size}" fill="${ink}">${text}</text>`

function positions() {
  const x = t => round(32 + 11.2 * t)
  const bump = Array.from({ length: 49 }, (_, k) => {
    const t = radius * (k / 24 - 1)
    return `${round(t * 11.2)},${round(-32 * packet(t))}`
  }).join(' ')
  return `<path d="M12 58H388" stroke="var(--figure-guide)"/>` +
    centers.map(q => `<path data-packet="${q}" d="M${bump}" transform="translate(${x(q)} 58)" fill="var(--figure-blue)"/>` +
      label(x(q), 12, q)).join('') +
    pairs.map(({ i, j, position, distance }) => {
      const height = 12 + distance ** 2 * .045
      return `<path d="M${x(centers[i])} 58Q${x(position)} ${58 + height * 2} ${x(centers[j])} 58" stroke="var(--figure-wire)" stroke-width="1.25" fill="none"/>
        <g paint-order="stroke" stroke="var(--figure-paper)" stroke-width="8">${label(x(position), 58 + height, position, 22, 'var(--figure-blue)')}</g>`
    }).join('')
}

// The grid contains every cosine zero. Break the signed trace there so
// positive and negative lobes can use different inks without shifting a zero.
function bands(row, squared, small) {
  const { distance, position, points } = row
  const dx = k => round(k * 336 / steps)
  const dy = value => round(-27 * (value / peak) ** (squared ? 2 : 1))
  // A half-period π/d spans this many steps across the 2π/5 window.
  const interval = steps * 5 / (2 * distance)
  const cuts = [0]
  if (!squared) for (let k = interval / 2; k < steps; k += interval) cuts.push(k)
  cuts.push(steps)
  const paths = ['', '']
  for (let i = 0; i < cuts.length - 1; i++) {
    const a = cuts[i], b = cuts[i + 1]
    let path = `M${dx(a)} 0L`
    for (let k = a; k <= b; k++) path += `${dx(k)},${dy(points[k].value)} `
    paths[i % 2] += path + 'V0Z'
  }
  const lines = paths.map((d, i) => {
    if (!d) return ''
    const id = `wigner-${small ? 'plate' : 'plot'}-${position}-${squared ? 'square' : i}`
    return `<g class="wigner-${i ? 'trough' : 'crest'}" stroke="currentColor" fill="currentColor">
      <path d="${d}" id="${id}" fill-opacity=".09" stroke-width="1.35"/>
      ${[.2, .4, .6, .8].map(n => `<use href="#${id}" transform="scale(1 ${n})"/>`).join('')}
    </g>`
  }).join('')
  return `<g class="wigner-${squared ? 'square' : 'signed'}" data-midpoint="${position}">${lines}
    <circle class="wigner-crest" cx="168" cy="-27" r="3.5" fill="currentColor"/></g>`
}

const description = 'Packets at 0, 10 and 30 give interference at 5, 15 and 20. As momentum runs from −π/5 to π/5, the signed patterns make two, six and four oscillations respectively.'
function drawing(small = false) {
  const body = slices().map((row, i) => `<g transform="translate(44 ${161 + 73 * i})">
    ${label(-28, 0, row.position, 23, 'var(--figure-blue)')}
    <path d="M0 0H336" stroke="var(--figure-guide)"/>${bands(row, false, small)}${small ? '' : bands(row, true, false)}
  </g>`).join('')
  const ink = 'var(--figure-muted)'
  const axis = label(44, 358, '−π/5', 19, ink) + label(212, 358, '0', 19, ink) + label(380, 358, 'π/5', 19, ink) +
    label(212, 386, 'Momentum', 18, ink)
  const attr = small ? 'class="figure-thumbnail" aria-hidden="true" viewBox="0 0 600 400"' :
    `class="figure-drawing" role="img" aria-label="${description}" viewBox="0 0 400 400"`
  return `<svg xmlns="http://www.w3.org/2000/svg" ${attr} focusable="false">
    <g font-family="var(--serif,serif)" transform="${small ? 'translate(70 0) scale(1.15)' : 'translate(0 0)'}">
      ${positions()}<path d="M212 131V340" stroke="var(--figure-wire)" stroke-dasharray="3 5"/>
      ${body}${small ? '' : axis}
    </g>
  </svg>`
}

function choice(name, title, labels) {
  return `<fieldset class="figure-controls wigner-switch">
    <legend class="figure-label">${title}</legend><div class="figure-choices">
      ${labels.map(([value, label], i) => `<label><input type="radio" name="wigner-${name}" value="${value}" ${i ? '' : 'checked'}><span>${label}</span></label>`).join('')}
    </div>
  </fieldset>`
}

function verdict(sign) {
  const values = terms(sign)
  const sum = values.reduce((n, k) => n + k, 0)
  const formula = values.map((n, i) => {
    const term = i ? (n < 0 ? ' − ' : ' + ') + Math.abs(n) : n
    return i === values.length - 1 ? `<span>${term}</span>` : term
  }).join('')
  const answer = (sum < 0 ? '−' : '+') + '1/' + (9 / Math.abs(sum))
  return `<div class="wigner-verdict" data-sign="${sign}">
    <div class="figure-equation" aria-hidden="true">
      <span class="wigner-ratio"><span>${formula}</span><span>9</span></span> = <strong>${answer}</strong>
    </div>
    <p><span class="figure-transcript">${sum < 0 ? 'Negative one third.' : 'Positive one ninth.'} </span>
      ${sign === 1 ? 'The original state gives a valid probability.' : 'A negative probability rules out a physical state.'}
      <span class="wigner-signed">${sign === 1 ? 'Negative values of F are allowed.' : 'At 20 the center peak becomes a trough.'}</span>
      <span class="wigner-square">Both signs give exactly the same square.</span>
    </p>
  </div>`
}

function workspace() {
  return `<div class="figure-workspace wigner-workspace">
    <div class="figure-plot">${drawing()}</div>
    <div class="figure-pane">
      ${choice('sign', 'Sign at midpoint 20', [['original', 'Original'], ['reverse', 'Reversed']])}
      ${choice('view', 'Plot', [['signed', 'Function F'], ['square', 'Square F²']])}
      <div class="figure-reading" aria-live="polite" aria-atomic="true">
        <span class="figure-label">Predicted probability</span>
        ${verdict(1)}${verdict(-1)}
      </div>
    </div>
  </div>`
}

// The radio buttons, traces and verdicts work without JavaScript. Also
// describe the current graph directly on the image when scripts are available.
function mount(figure) {
  const update = () => {
    const square = figure.querySelector('[value="square"]').checked
    const reverse = figure.querySelector('[value="reverse"]').checked
    const state = square ? 'The squared curves are unchanged by reversal.' :
      reverse ? 'At zero momentum, 5 and 15 have peaks while 20 has a trough.' : 'All three curves peak at zero momentum.'
    figure.querySelector('.figure-drawing').setAttribute('aria-label', description + ' ' + state)
  }
  figure.addEventListener('change', update)
  update()
}

export const wigner = {
  id: 'wigner-inner-interference',
  title: 'A sign the square cannot see',
  intro: 'Three identical packets at 0, 10 and 30 interfere in pairs. The curves trace their midpoint patterns as momentum changes.',
  plate: () => drawing(true), workspace, mount,
  foot: 'The test state combines the packets with weights <span class="figure-term">(−1, 1, 1)/√3</span> in position order. The three packet terms give 3/9. At 5 and 15 the two test signs disagree, so each pair subtracts 2/9. At 20 the signs agree. That pair contributes +2/9 originally and −2/9 after reversal.',
  supplement: `<details class="wigner-proof">
    <summary>Why does the identity survive?</summary>
    <p>The identity says that convolving F with itself at position <var>x</var> and momentum <var>p</var> gives π/2 times F(<var>x</var>/2, <var>p</var>/2)². Both choices of sign pass this test.</p>
    <p>Each of the six strips extends less than one unit to either side of its center. They never overlap, so reversing one strip leaves F² unchanged everywhere. In the convolution, the cross-interference formula pairs each surviving sign either with itself or, for a diagonal term, with another diagonal sign. Every such product is +1.</p>
    <p>For these samples we normalize the smooth packet exp(−t²/(0.9² − t²)) on |t| &lt; 0.9 and set it to zero elsewhere. For packets a distance <var>d</var> apart, the original midpoint curve is 2 cos(<var>dp</var>)/(3π) times the average of cos(2<var>pt</var>) under the squared packet density. Each plot uses its own peak height as the unit. The probability follows exactly from the packet coefficients.</p>
  </details>`,
}
