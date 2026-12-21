import { directions, rules, grade, obstruction, variants, group } from './bell.mjs'
import { escape as esc, numeral } from '../lib/html.mjs'

const pair = ({ i, j }) => '(' + i + ', ' + j + ')'
const vector = v => '(' + directions[v].join(', ').replaceAll('-', '−') + ')'
const requirement = rule => (rule.equal ? 'match' : 'differ')
const pigment = letter => `<i class="hue-${letter}">${letter}</i>`
const data = key => `data-value="${key}"`
const step = (key, n, count, label) => `<label class="argument-range">
  <span>${label} <output ${data(key)}>${numeral(n + 1)}</output> of ${count}</span>
  <input type="range" min="0" max="${count - 1}" value="${n}" data-bind="${key}" aria-label="${label}" aria-valuetext="${n + 1} of ${count}">
</label>`
const choices = (
  key,
  label,
  options,
  selected
) => `<fieldset class="argument-choice" data-options="${key}"><legend>${label}</legend>
  <div>${options
    .map(
      ([value, word]) => `<label>
    <input type="radio" name="p-${key}" value="${value}" data-bind="${key}"${selected === value ? ' checked' : ''}>
    <span>${word}</span></label>`
    )
    .join('')}</div>
  </fieldset>`
const inputNames = Array.from(
  { length: 20 },
  (_, i) => (i < 10 ? 'Alice' : 'Bob') + ' · Question ' + (i % 10)
)
const focus = state => `<label class="edit-answer">
  <span>Change an answer</span>
  <select name="question" data-bind="focus">${inputNames.map((name, i) => `<option value="${i}"${state.focus === i ? ' selected' : ''}>${esc(name)}</option>`).join('')}</select>
  </label>`
const numberColors = [0, 1, 2, 3].map(x => [x, `<b class="spot ink-${x}" aria-hidden="true"></b>${x}`])

export function controls(mode, state) {
  switch (mode) {
    case 'rules':
      return step('test', state.test, 42, 'Test')
    case 'plan':
      return (
        focus(state) +
        choices('color', 'Answer', numberColors, state.plan[state.focus]) +
        '<button type="button" class="rewind-answers" data-restore>Restore the printed plan</button>'
      )
    case 'graph':
      return choices(
        'graph',
        'Highlight',
        [
          [0, 'Vertex 13'],
          [1, 'Triangle'],
          [2, 'Pairs'],
        ],
        state.graph
      )
    case 'branches': {
      const [one, eleven] = variants[state.branch]
      return `<div class="p-branches">
      ${choices(
        'one',
        'Vertex 1',
        [
          ['a', pigment('a')],
          ['b', pigment('b')],
        ],
        one
      )}
      ${choices(
        'eleven',
        'Vertex 11',
        [
          ['b', pigment('b')],
          ['c', pigment('c')],
        ],
        eleven
      )}
    </div>`
    }
    case 'quantum':
      return step('chance', state.chance, 42, 'Test')
    case 'face':
      return (
        step('miss', state.miss, 42, 'Missed test') +
        `<button type="button" class="another-plan" data-member>Next plan with this miss</button>`
      )
    case 'extra':
      return choices(
        'flip',
        'Alice’s answer to question 0',
        [
          [0, 'Color 0'],
          [1, 'Color 2'],
        ],
        Number(state.flip)
      )
    default:
      return ''
  }
}

export function reading(mode, state) {
  switch (mode) {
    case 'rules': {
      const r = rules[state.test]
      return `<strong>${pair(r)} · ${r.equal ? 'Match' : 'Differ'}</strong>
      Alice sees ${r.i}. Bob sees ${r.j}. To win they must give ${r.equal ? 'the same answer' : 'different answers'}.`
    }
    case 'plan': {
      const { correct, misses } = grade(state.plan)
      const r = misses[0]
      const first = misses.length > 1 ? 'The first miss is' : 'The only miss is'
      const a = state.plan[r.i],
        b = state.plan[10 + r.j]
      return `<strong>${correct} out of 42</strong>
      ${first} ${pair(r)}. Alice answers ${a} and Bob answers ${b}. Their answers must ${requirement(r)}.`
    }
    case 'graph':
      return [
        `<strong>A color of its own</strong>Vertex 13 has an edge to every other vertex. Call its color ${pigment('d')}.`,
        `<strong>Three colors left</strong>Vertices 0, 2 and 8 all touch. Name their colors ${pigment('a')}, ${pigment('b')} and ${pigment('c')} in that order.`,
        `<strong>The remaining choices</strong>1 and 3 split ${pigment('a')} and ${pigment('b')}. 5 and 11 split ${pigment('b')} and ${pigment('c')}. Both 7 and 9 touch 2, so each takes ${pigment('a')} or ${pigment('c')}.`,
      ][state.graph]
    case 'branches': {
      const { assigned, conflict, witness } = obstruction(state.branch)
      const item = ({ body, known, forced }) =>
        `Vertex ${body} touches ${known[0]} (${pigment(assigned[known[0]])}) and ${known[1]} (${pigment(assigned[known[1]])}), forcing ${conflict} to take ${pigment(forced)}.`
      return `<strong>Two demands on vertex ${conflict}</strong>${witness.map(item).join(' ')}`
    }
    case 'quantum': {
      const r = rules[state.chance]
      const explanation = r.equal
        ? 'The two directions coincide. The answers always match.'
        : 'The directions are perpendicular. The answers always differ.'
      return `<strong>${pair(r)} · ${r.equal ? 'Match' : 'Differ'}</strong>
      ${explanation} <span class="show-vectors">Alice ${vector(r.left)}<br>Bob ${vector(r.right)}</span>`
    }
    case 'face': {
      const missed = rules[state.miss]
      const plans = group(missed.index)
      const { row, plan } = plans[state.member]
      return `<strong>Plan ${row} misses only ${pair(missed)}</strong>
      <span class="show-vectors plan-vectors"><span>Alice</span><span>${plan.slice(0, 10).join(' ')}</span><span>Bob</span><span>${plan.slice(10).join(' ')}</span></span>
      ${plans.length === 1 ? 'One listed plan has this miss.' : `${plans.length} listed plans have this miss.`}`
    }
    case 'extra':
      return `<strong>Only (0, 9) changes</strong>At that unscored pair Alice gives ${state.flip ? 2 : 0} and Bob gives 0. They ${state.flip ? 'differ' : 'match'}. The only failed test is still (0, 1).`
    default:
      return ''
  }
}
