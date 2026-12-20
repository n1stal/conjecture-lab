// Section 2 of papers/eccles-rooted-families/paper.tex. As in the paper,
// a string of increasing digits denotes a set. No member contains 0.
export const ecclesId = 'eccles-rooted-families'
export const family = ['1', '2', '12', '13', '24', '123', '124']
const name = set => '{' + [...set].join(',') + '}'
const names = sets => sets.map(name).join(', ')
const subset = (a, b) => [...a].every(i => b.includes(i))

// List the whole interval [{i}, A], including the singleton and A itself.
function required(set, i) {
  let interval = ['']
  for (const j of set) {
    const withJ = interval.map(s => s + j)
    interval = i === j ? withJ : [...interval, ...withJ]
  }
  return interval
}

export const incidence = [...'1234'].map(i => {
  const members = family.filter(s => s.includes(i))
  const missing = [...new Set(members.flatMap(s => required(s, i)))].filter(s => !family.includes(s))
  const roots = members.filter(s => !missing.some(t => subset(t, s)))
  return { i, members, roots, missing }
})
const rows = ['members', 'roots']
const tests = rows.flatMap(rule => incidence.map(entry => ({ ...entry, rule })))
const sizes = family.map(s => s.length)
const weight = sizes.reduce((n, size) => n + size, 0)
const words = family.map((_, i) => i.toString(2).padStart(3, '0'))
const ones = words.join('').replaceAll('0', '').length

function controls({ trial }) {
  const cells = rule => tests.map(({ i, ...sets }, index) => {
    if (sets.rule !== rule) return ''
    const count = sets[rule].length
    const action = rule === 'roots' ? 'roots' : 'belongs to'
    return `<td><button type="button" data-choice="trial" data-value="${index}" aria-pressed="${index === trial}"
      aria-label="${i} ${action} ${count} sets">${count}</button></td>`
  }).join('')
  return `<table class="eccles-counts">
    <caption class="figure-label script-only">Choose a count</caption>
    <thead><tr><th scope="col">Element</th>${incidence.map(({ i }) => `<th scope="col">${i}</th>`).join('')}</tr></thead>
    <tbody><tr><th scope="row">Belongs to</th>${cells('members')}</tr>
      <tr><th scope="row">Roots</th>${cells('roots')}</tr></tbody>
  </table>`
}

function read({ trial }) {
  const { i, rule, roots, members, missing } = tests[trial]
  const max = Math.max(...incidence.map(entry => entry[rule].length))
  const triple = members.find(s => s.length === 3 && !roots.includes(s))
  const testing = rule === 'roots'
  const other = incidence.find(e => e.roots.includes(triple)).i
  const why = !testing
    ? `Element ${i} appears in ${members.length === 5 ? 'five' : 'two'} sets, including ${name(triple)}. The only root of that triple is ${other}. Counting appearances gives equality.`
    : roots.length
      ? `Remove ${other} from ${name(triple)}. The remaining pair still contains ${i}, but <strong class="figure-miss">${name(missing[0])} is missing</strong>. The only root of the triple is ${other}.`
      : `Element ${i} cannot root either set because <strong class="figure-miss">${name(i)} is missing</strong>. For ${name(triple)}, the pair ${name(missing.find(s => s.length === 2))} is missing too.`
  const verdict = weight === ones + max ? `${weight} equals ${ones} plus ${max}.` :
    `${weight} exceeds ${ones} plus ${max}, which is ${ones + max}.`
  return `<p>${why}</p>
    <div><span class="figure-label">Using the largest ${testing ? 'root' : 'membership'} count</span>
      <span class="figure-equation" aria-hidden="true">${weight} ${weight > ones + max ? '&gt;' : '='} ${ones} + ${max}${weight === ones + max ? '' : ' = ' + (ones + max)}</span>
      <span class="figure-transcript">${verdict}</span>
    </div>`
}

const binary = words.map(word => `<span>${word.replaceAll('1', '<b>1</b>')}</span>`).join('')
export const ecclesFigure = {
  title: 'When is an element a root?',
  intro: 'An element of a set is a root if every subset containing it belongs to the family. Each step down removes one element.',
  start: { trial: tests.findIndex(test => test.rule === 'roots' && test.i === '1') },
  controls, read,
  foot: `Elements 1 and 2 each root four sets. Only {1,2} has both roots, so all seven sets have a root.
    Their sizes add to ${sizes.slice(0, -1).join(' + ')} + <span class="figure-term">${sizes.at(-1)} = ${weight}</span>. For seven sets, Eccles’s proposed upper bound is the largest root count plus the nine ones in the binary forms of 0 through 6.
    <span class="eccles-binary" aria-hidden="true">${binary}</span>
    <span class="figure-transcript">The counts of ones are ${words.map(s => s.replaceAll('0', '').length).join(', ')}.</span>`,
  supplement: `<details class="eccles-double">
    <summary>What happens if we double the family?</summary>
    <p>Keep the original seven sets and give each a copy containing one extra element, 5. A subset occurs with 5 exactly when it occurs without 5, so each old root count doubles. The singleton {5} is missing, so 5 is never a root.</p>
    <p>The seven copies add seven extra occurrences of 5. Append a 0 and a 1 in turn to each binary number above to get 0 through 13. That gives seven extra ones too.</p>
    <dl>
      <dt>Weight</dt><dd>2 × 14 + 7 = 35</dd>
      <dt>Binary ones</dt><dd>2 × 9 + 7 = 25</dd>
      <dt>Root maximum</dt><dd>2 × 4 = 8</dd>
    </dl>
    <p>The bound is now 25 + 8 = 33. The gap doubles from one to two.</p>
  </details>`,
}

// The two diamonds share the set {1,2}. Show a missing subset only when
// the current root test requires it. Each line adds one element.
const positions = {
  123: [112, 62], 124: [288, 62],
  13: [40, 190], 23: [120, 190], 12: [200, 190], 14: [280, 190], 24: [360, 190],
  3: [37, 318], 1: [112, 318], 2: [288, 318], 4: [363, 318],
}

const blue = 'var(--figure-blue)', red = 'var(--figure-orange)', paper = 'var(--figure-paper)'
function link(from, to, ink, broken) {
  const [x, y] = positions[from], [u, v] = positions[to]
  const trace = (k, attrs) => `<path d="M${x} ${y}Q${(x + u) / 2 + k * (v - y)} ${(y + v) / 2 - k * (u - x)} ${u} ${v}" fill="none" stroke="${ink}" ${attrs}/>`
  if (broken) return trace(0, 'stroke-width="2" stroke-dasharray="5 5"')
  if (ink !== blue) return trace(0, 'stroke-width="1.5"')
  return [-2, -1, 0, 1, 2].map(n => trace(n * .045, `class="eccles-ink" pathLength="100" stroke-width="${n ? .9 : 2}"`)).join('')
}

function disc(set, status, i) {
  const [x, y] = positions[set], r = [0, 29, 35, 51][set.length]
  const main = status === 'counted', missing = status === 'missing', quiet = status === 'other'
  const color = main ? blue : quiet ? 'var(--figure-guide)' : red
  const digits = name(set).replace(i, `<tspan font-weight="680">${i}</tspan>`)
  const body = main ? blue : status === 'member' ? 'var(--figure-implied)' : paper
  return `<g transform="translate(${x} ${y})" data-member="${set}" data-status="${status}">
    <circle r="${r}" fill="${body}" stroke="${color}" stroke-width="${quiet ? 1.4 : 2}" ${missing ? 'stroke-dasharray="5 4"' : ''}/>
    ${main ? `<circle r="${r - 3.5}" stroke="${paper}" fill="none" stroke-opacity=".7"/>` : ''}
    <text text-anchor="middle" dominant-baseline="central" font-family="var(--serif,serif)"
      font-size="${set.length === 3 ? 27 : 24}" fill="${main ? paper : quiet ? 'var(--figure-muted)' : red}">${digits}</text>
  </g>`
}

function key(x, color, fill, text, dashed = false) {
  return `<g transform="translate(${x} 382)">
    <circle r="8" fill="${fill}" stroke="${color}" stroke-width="2" ${dashed ? 'stroke-dasharray="3 2"' : ''}/>
    <text x="16" dominant-baseline="central" font-family="var(--sans,sans-serif)" font-size="17" fill="var(--figure-ink)">${text}</text>
  </g>`
}

export function ecclesPlot({ trial }, small) {
  const { i, rule, roots, members, missing } = tests[trial]
  const testing = rule === 'roots'
  const counted = testing ? roots : members
  const sets = testing ? [...family, ...missing] : family
  const status = s => counted.includes(s) ? 'counted' : members.includes(s) ? 'member' :
    missing.includes(s) ? 'missing' : 'other'
  const paths = [], background = []
  for (const a of sets) {
    for (const b of sets) {
      if (b.length !== a.length + 1 || !subset(a, b)) continue
      const ghost = missing.includes(a) || missing.includes(b)
      if (a.includes(i)) {
        paths.push(link(a, b, counted.includes(b) ? blue : red, ghost))
      } else if (!ghost) background.push(link(a, b, 'var(--figure-guide)'))
    }
  }
  const graph = background.join('') + paths.join('') + sets.map(s => disc(s, status(s), i)).join('')
  if (small) return [`<g transform="translate(-18 2) scale(1.09)">${graph}</g>`, '']
  const legend = testing ? key(16, blue, blue, 'Root') + key(112, red, 'var(--figure-implied)', 'Member only') +
    key(272, red, paper, 'Missing set', true) :
    key(72, blue, blue, `Contains ${i}`) + key(238, 'var(--figure-wire)', paper, 'Other set')
  const description = `The seven sets are ${names(family)}. ${i} belongs to ${names(members)}.` +
    (testing ? ` ${i} roots ${roots.length ? names(roots) : 'no sets'}. ${names(missing)} ${missing.length === 1 ? 'is' : 'are'} missing from the family.` : '')
  return [graph + legend, description]
}
