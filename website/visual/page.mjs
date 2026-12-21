import { bellId } from '../figures/models.mjs'
import { escape as esc, icon, link, origin, renderList, resultPath } from '../lib/html.mjs'
import { source, variants, obstruction, rules, quantumWins } from './bell.mjs'
import { initialState, plate } from './draw.mjs'
import { controls, reading } from './readings.mjs'

export const path = '/figures/bell-game/'
export const title = 'One answer short'
export const summary =
  'Two players have to answer separately. Their best classical plan passes 41 of 42 tests. How can sharing an entangled pair get them all 42?'
const result = resultPath(bellId)
const paper = (n, label) => link(result + '#passage-' + n, label, 'external', 'p-paper')
const part = (id, n, head, lead, extra, caption) => ({ id, n, head, lead, extra, caption })
const stageList = [
  part(
    'rules',
    '01',
    'Two questions, asked apart',
    `<p>A referee picks one of 42 pairs of numbers at random, all equally likely. Alice sees the first number and Bob sees the second. Neither can send the other a message.</p>
    <p>Each answers with one of four colors. Six pairs require the same color. The other 36 require different colors.</p>`,
    `<p>Look at Alice’s question 0. If Bob gets 1, they need to match. If he gets 3, they need to differ. To Alice the two situations look exactly alike.</p>`,
    'Each line is one possible test. Copper means match. Blue means differ.'
  ),
  part(
    'plan',
    '02',
    'A plan that almost works',
    `<p>They can agree on a plan before they separate. Alice writes down ten answers, one for each question. Bob does the same.</p>
    <p>Their plan from the paper misses just one test. <span class="script-only">Change Bob’s answer to question 1 from color 1 to color 0. Watch where the miss goes.</span></p>`,
    `<p>They could also share a coin and use it to pick a plan. The chance of winning would be an average of the plans’ chances. It can’t beat the best of them.</p>
    <details class="p-more"><summary>Why does the paper say five?</summary>
       <p>Count one point for each matching pair that should match, and subtract one for each pair that matches but should differ. That score leaves out the 36 points the players would get by always answering differently. Add 36 to the paper’s score to get the number of wins. Five points means 41 wins, six means 42.</p>
     </details>
     ${paper(1, 'Read the scoring rule')}`,
    'Small numbers label the questions. Numbers in the disks name the colors. A red line marks a miss.'
  ),
  part(
    'join',
    '03',
    'What perfection would require',
    `<p>Set those answers aside. Suppose there were a plan that passed every test.</p>
    <p>On each copper line, the two answers would have to be identical. We could join those endpoints into a single point and give it one color.</p>`,
    `<p>That leaves 20 − 6 = 14 points. Number these new points from 0 to 13. The 36 remaining tests draw edges between points that need different colors.</p>`,
    'Each disk now shows a vertex number. Each copper line joins two copies of the same vertex.'
  ),
  part(
    'graph',
    '04',
    'One color is already taken',
    `<p>Vertex 13 touches all the others. Whichever of the four colors it gets, no other vertex can use that color. Call it <i class="hue-d">d</i>.</p>
    <p>The vertices 0, 2 and 8 form a triangle. They need three different colors. Call them <i class="hue-a">a</i>, <i class="hue-b">b</i> and <i class="hue-c">c</i>.</p>`,
    `<p>Now 1 and 3 both touch 8 and each other. They split <i>a</i> and <i>b</i>. In the same way, 5 and 11 split <i>b</i> and <i>c</i>. That leaves four ways to color these two pairs.</p>
    <p>Both 7 and 9 touch 2, so each must use <i>a</i> or <i>c</i>. There’s no edge between them.</p>`,
    'The six joins turn the two lists into this graph. Only dots are vertices. Crossing lines do not meet.'
  ),
  part(
    'branches',
    '05',
    'Four ways to get stuck',
    `<p>Each of the vertices 4, 6, 10 and 12 touches vertex 13 and three other vertices. Those three must leave at least one of <i>a</i>, <i>b</i> and <i>c</i> unused. Otherwise there’s no color left for the middle dot.</p>
    <p>The bottom vertex is 7 or 9. Each can only use <i>a</i> or <i>c</i>. Where the two top neighbors use <i>a</i> and <i>b</i>, the bottom vertex must take <i>a</i>. Where they use <i>b</i> and <i>c</i>, it must take <i>c</i>.</p>`,
    `<p>One vertex can’t take two colors. The perfect plan we assumed cannot exist. A plan with 41 wins is therefore the best possible classical strategy.</p>
      ${caseTable()}${paper(2, 'Read the coloring argument')}`,
    'For each open dot, the three filled neighbors must leave a color free. The same bottom vertex would need two different colors.'
  ),
  part(
    'quantum',
    '06',
    'Where the colors come from',
    `<p>Alice and Bob now share a maximally entangled pair of four-level quantum systems. Each question tells one player which measurement to make on their own system. Each measurement has four possible outcomes, one per color.</p>
    <p>Each player sees a random color, with a one-in-four chance for each. What changes from one test to another is how the two colors are related.</p>`,
    `<p>The first thirteen vertices are the directions through the cube’s center. Three go through opposite faces, six through opposite edges and four through opposite corners. Vertex 13 points along a fourth axis, perpendicular to the entire cube.</p>
      <p>In this strategy a question corresponds to a direction in four dimensions. The chance of matching is the squared cosine of the angle between the two directions.</p>
      ${bornNote()}${paper(3, 'Check the measurement formula')}`,
    'Disk area shows the probability of each answer pair. Each row and column sums to ¼. The diagonal marks matching answers.'
  ),
  part(
    'complete',
    '07',
    'All forty-two',
    `<p>The six shared pairs use identical directions. The angle is zero, so the two colors always match.</p>
    <p>For each of the 36 other pairs, the directions are perpendicular. The cosine is zero, so the answers always differ.</p>`,
    `<p>Alice can’t use this to learn Bob’s question or to send him a signal. For every choice of Bob’s question, each of Alice’s four outcomes has probability ¼. The same holds with the players reversed.</p>
      <p>Entanglement gives the pair perfect correlations on the required tests without giving either player control of the outcome.</p>`,
    'The signs show the required relationships. All 42 hold with certainty. The referee never draws a blank pair.'
  ),
  part(
    'face',
    '08',
    'Why the missing point matters',
    `<p>A perfect quantum score alone wouldn’t answer the original question. We need to know how much freedom two players still have when their classical score is as high as possible.</p>
    <p>For each of the 100 possible question pairs, record the chance of a match. Classical plans and their mixtures fill a 100-dimensional shape with flat faces. All plans that win 41 tests lie on one of those faces. Does it have 99 dimensions? If so, it’s a <i>facet</i>.</p>
    <details class="p-more"><summary>Why 100 dimensions?</summary>
      <p>Have Alice always give color 0 and Bob always give color 1. They never match. To get a match in just one cell, have both players give color 2 at that cell’s two questions and keep every other answer unchanged. That gives 100 independent ways to move away from the all-zero table.</p>
    </details>`,
    `<p>Among the paper’s 100 plans with 41 wins, every test occurs as the sole miss. On the 42 tested cells that gives 41 independent directions along the boundary.</p>
    <details class="p-more"><summary>Why 41 directions?</summary>
      <p>Write one for a win and zero for a miss. Each plan has a zero in one place and ones everywhere else. Fix one of the plans and subtract its row from each of the 41 other patterns. Each difference has a minus one in its own distinct position and a plus one at the original miss. These differences are independent.</p>
    </details>`,
    'Each colored cell shows its required sign. The double ring marks the one miss. Pale cells record what this plan does on unscored pairs.'
  ),
  part(
    'extra',
    '09',
    'The other 58 cells',
    `<p>Return to the first plan. Bob never answers 2, and he answers 0 only for question 9. If Alice changes her first answer from 0 to 2, just one cell changes. The referee never uses it.</p>`,
    `<p>Group the 100 plans by the test they miss. Keep one plan per group and compare the other 58 with their group’s representative. All these differences vanish on the scored cells. On the unscored cells they give another 58 independent directions.</p>
      <p>That makes 41 + 58 = 99. The classical boundary really is a facet. The paper checks independence by exact row reduction and proves a separate facet statement for the full outcome probabilities.</p>
      ${paper(4, 'Read the dimension certificates')}`,
    'Green marks the single changing cell. The win count stays at 41. The two plans give different points of the same face.'
  ),
]

function caseTable() {
  return `<details class="p-more"><summary>All four cases</summary>
    <table><thead><tr><th scope="col">Color of 1</th><th scope="col">Color of 11</th><th scope="col">Conflict</th></tr></thead>
    <tbody>${renderList(variants, ([x, y], i) => {
      const {
        conflict,
        witness: [p, q],
      } = obstruction(i)
      return `<tr><td>${x}</td><td>${y}</td><td>${p.body} forces ${conflict} to take ${p.forced}. ${q.body} forces it to take ${q.forced}.</td></tr>`
    })}</tbody></table>
  </details>`
}

function bornNote() {
  return `<details class="p-more"><summary>How to calculate an entry</summary>
    <p>Take a direction <i>v</i> = (a, b, c, d). Use the four rows below, each divided by its length, as the four measurement vectors.</p>
    <div class="p-vectors">(a, b, c, d)<br>(−b, a, d, −c)<br>(−c, −d, a, b)<br>(−d, c, −b, a)</div>
    <p>For one pair of colors take the corresponding normalized vectors, one for each player. Square their dot product and divide by four. This is the probability of that pair for the entangled state in the paper.</p>
    <p>For equal colors the two rows use the same signed permutation. The four equal-color probabilities are therefore identical. Summing them gives the squared cosine between the original directions.</p>
  </details>`
}

function intro() {
  return `<header class="walk-cover wrap">
    <div class="walk-title">
      ${link('/figures/', 'Interactive figures', 'left', 'walk-return')}
      <h1>One answer <i>short</i></h1>
      <p>${esc(summary)}</p>
      <div class="walk-actions">${link('#rules', 'Follow the argument', 'down', 'button primary')}
      ${link(result, 'Read the result', 'arrow', 'text-link')}</div>
    </div>
    <figure class="walk-model">
      <div class="model-cube">
        <img src="/images/questions.webp" width="1440" height="1440" alt="Thirteen directions through a cube’s center, connecting opposite corners, edge midpoints and face centers.">
        <canvas role="img" aria-label="A rotating diagram of thirteen directions. Drag or use arrow keys to turn, Home to reset." tabindex="0" hidden></canvas>
      </div>
      <figcaption>
        <span>Thirteen directions through a cube<span class="script-only"> · Drag to turn</span></span>
        <button type="button" class="script-only" data-reset-cube>Reset view</button>
      </figcaption>
    </figure>
    <p class="walk-byline">An illustrated argument from the paper by Jaime Nistal with OpenAI Codex</p>
  </header>`
}

function step({ id, n, head, lead, extra, caption }) {
  const state = initialState()
  const tools = controls(id, state),
    response = reading(id, state)
  return `<section class="walk-step" id="${id}" aria-labelledby="heading-${id}" data-step="${id}">
    <div class="walk-intro">
      <a class="eyebrow walk-number" href="#${id}" aria-label="Link to step ${n}">${n}</a>
      <h2 id="heading-${id}">${head}</h2>${lead}
    </div>
    <figure class="walk-plate" data-print="${id}">
      <div class="plate-stage">${plate(id, state)}</div>
      <figcaption>${caption}</figcaption>
    </figure>
    ${tools ? `<div class="walk-controls script-only">${tools}</div>` : ''}
    ${response ? `<div class="walk-readout" aria-live="polite" aria-atomic="true">${response}</div>` : ''}
    <div class="walk-close">${extra}</div>
  </section>`
}

function conclusion() {
  return `<div class="walk-end"><section class="wrap">
    <div>
      <div class="eyebrow">The result</div>
      <h2>The gap closes</h2>
      <p><a href="https://arxiv.org/abs/2603.17030v2">Faleiro, Hirsch, Zambrini Cruzeiro and Gisin</a> conjectured that every nontrivial two-player facet based only on equal outcomes leaves room for a stronger correlation than quantum mechanics allows. They required only that neither player could signal to the other.</p>
      <p>Here the quantum strategy wins all 42 tests. Even if the players could communicate, there would be no way to do better. That is the counterexample.</p>
      ${link(result, 'Read the result', 'arrow', 'button primary')}
    </div>
    <aside class="walk-sources">
      <h3>Sources and scope</h3>
      <p>The graph adapts work by <a href="https://arxiv.org/abs/1801.03542">Mančinska and Roberson</a> using the <a href="https://arxiv.org/abs/1109.4396">Yu–Oh directions</a>. The quaternion measurement construction is due to <a href="https://arxiv.org/abs/quant-ph/0608016">Cameron and colleagues</a>.</p>
      <p><a href="https://arxiv.org/abs/quant-ph/0610175">Gisin, Méthot and Scarani</a> had already proved a facet result for the Magic Square game. That game checks only part of each answer. In this one, every test compares the two answers in full.</p>
      <p>This explanation follows the equality projection. The full behavior has dimension 960 and its tight face has dimension 959. Both facet statements and the exact bounds are checked in Lean.</p>
      ${paper(5, 'What the counterexample settles')}
      ${link(result + '#verification', 'Proof and verification', 'arrow', 'text-link')}
      ${link(result + '#paper', 'Original paper', 'arrow', 'text-link')}
      ${link(source, 'The 100 classical plans', 'external', 'text-link')}
    </aside>
  </section></div>`
}

export function visualProof(corpus) {
  const entry = corpus.byId.get(bellId)
  if (!entry?.featured || !entry?.links.pdf || rules.length !== 42 || quantumWins !== 42)
    throw Error('Missing Bell paper or witnesses')
  return {
    path,
    title,
    description: summary,
    reviewLabel: 'Illustrated argument',
    className: 'argument',
    scripts: ['argument'],
    styles: ['argument'],
    structured: {
      '@type': 'Article',
      headline: title,
      url: origin + path,
      description: summary,
      articleSection: entry.area,
      inLanguage: 'en',
      isBasedOn: origin + result,
      author: { '@type': 'Person', name: 'Jaime Nistal', url: 'https://nist.al/' },
      creditText: 'Jaime Nistal with Codex from OpenAI',
      image: origin + '/images/questions.webp',
    },
    body: `<article>
      ${intro()}
      <nav class="argument-index" aria-label="Steps in the argument"><div class="wrap">
        <a class="walk-home" href="#top">One answer short ${icon('up', 15)}</a>
        <div class="walk-jumps">${renderList(stageList, ({ id, n, head }) => `<a href="#${id}" aria-label="${n} ${esc(head)}"><span>${n}</span></a>`)}</div>
        ${link(result + '#paper', 'Paper', 'external', 'walk-paper')}
      </div></nav>
      <div class="walk-grid wrap"><div class="walk-text">${renderList(stageList, step)}</div>
        <div class="walk-desk"></div>
      </div>
      ${conclusion()}
    </article>`,
  }
}
