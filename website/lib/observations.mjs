import { flood, bellScore, bellTests } from '../figures/models.mjs'
import { depths, levelAt } from '../art/sections.mjs'
import { escape as esc, renderList } from './html.mjs'

const directions = [
  'Each of the four sources sends to all three neighbors.',
  'Each recipient forwards the message to every neighbor except the one it heard from.',
  'Some links carry a message in each direction. Every recipient hears from all its neighbors at once.',
  'Nobody has a new neighbor to tell. The broadcast ended after the third round.',
]

const { rounds } = flood(4)
const miss = bellTests.findIndex(t => t.local !== Number(t.equal))
const pair = bellTests[miss]
const summary = s => `${bellScore(s).wins} of ${bellTests.length} tests`

// On the ray from the origin through any root, the inner edge of the
// petal is a distance (1 − t)^(1/10) from the origin. No area estimate
// is needed near the singular limiting level t=1.
export const observations = [
  {
    label: 'Knot',
    choices: [
      ['Ribbon', '42 strands', 'The bands wind together around the same closed curve.'],
      ['Centerline', 'Three crossings', 'In a front view, the centerline crosses itself three times on the page. Rotate the model to see which arc passes over the other.'],
    ],
  },
  {
    label: 'Tests',
    miss,
    choices: [
      ['Rules', '42 tests', 'The top ring holds Alice’s questions, the bottom one Bob’s. Gold links require equal answers and blue links require different ones.'],
      ['Local', summary('local'), `The thick red link marks the one miss. Inputs (${pair.i}, ${pair.j}) require equal answers. Alice gives ${pair.alice} and Bob gives ${pair.bob}.`],
      ['Quantum', summary('quantum'), 'With an entangled pair, the players agree with certainty on each equality test and disagree with certainty on every other test.'],
    ],
  },
  {
    label: 'Round',
    choices: [
      ['All', 'Four sources', 'The gold points start a broadcast on a network of 24 vertices. Select a round to see which links carry messages.'],
      ...rounds.map((messages, i) => [String(i+1), `${messages.length} messages`, directions[i]]),
    ],
  },
  {
    label: 'Level',
    choices: [
      ['All', 'Four levels', 'Each dot is a root of z¹⁰ − 1. Select a level to cut the petals along a curve where |z¹⁰ − 1| is constant.'],
      ...depths.map((v, i) => {
        const t = levelAt(v)
        const r = (1-t)**.1
        return [String(i+1), `|z¹⁰ − 1| ≈ ${t.toFixed(5)}`,
          `The inner tip of each petal lies ${r.toFixed(3)} units from the center. ${i === depths.length-1 ? 'As the level approaches one, the tips approach the center.' : 'The roots lie one unit from the center.'}`]
      }),
    ],
  },
]

export function experiment(shape) {
  const { label, choices } = observations[shape]
  return `<div class="model-choices" role="radiogroup" aria-labelledby="dimension-${shape}">
    <div class="dimension" id="dimension-${shape}">${label}</div>
    <div>${renderList(choices, ([key], i) => `<label>
      <input type="radio" name="study-${shape}" value="${i}"${i ? '' : ' checked'} aria-label="${esc(/^\d+$/.test(key) ? label + ' ' + key : key)}">
      <span>${esc(key)}</span></label>`)}</div>
  </div>
  <div class="observation" aria-live="polite" aria-atomic="true">
    ${renderList(choices, ([,number,explanation], i) => `<div data-reading="${i}"${i ? ' hidden' : ''}>
      <strong>${esc(number)}</strong>
      <p>${esc(explanation)}</p></div>`)}
  </div>`
}
