import { icon, resultPath } from './html.mjs'

const scenes = [
  ['0:00','Where does a proof begin?',
    'As a piano and strings begin, a hand draws a circle in chalk. Two people study a blackboard. A stargazer stands beside a telescope. The curve of the Earth cuts to a soap bubble, an observatory dome and a trefoil knot.'],
  ['0:07','In a pattern? Or in a single exception?',
    'One red dot emerges from a field of blue dots. Threads stretch between a set of pins. A river branches into channels.'],
  ['0:12','Four sources. Three rounds. One counterexample.',
    'Four vertices send messages across a 24-vertex network. After the third round, the network falls silent. Its radius is ten. Turau’s conjecture requires sources × rounds ≥ radius + sources − 1. Here 4 × 3 = 12 falls short of 10 + 4 − 1 = 13.',
    'amnesiac-flooding','Replay the broadcast'],
  ['0:16','The Bell game. 41 of 42 with classical play. 42 of 42 with entanglement.',
    'A prism splits a beam of light. In a grid of 42 tests, one open circle marks the only test missed by the classical strategy. It fills in as the display switches to the quantum strategy.',
    'outcome-equality-bell-facet','Compare both strategies'],
  ['0:20','How little area can they enclose?',
    'Curves around the roots of a polynomial appear over a dahlia. The number of roots increases and the petals shrink. As the music rises, the models, the river and the night sky return.',
    'klr-subunit-area-exact-leading','Measure the petals'],
  ['0:28','A question can start anywhere. A proof should be open to everyone.',
    'The scene returns to the blackboard. The words appear on paper.'],
  ['0:32','Conjecture Lab. Jaime Nistal with OpenAI Codex.',
    'Eight ellipses form the lab’s emblem. The last chord fades.'],
]
export function filmTranscript() {
  return `<section id="film" aria-labelledby="film-title">
    <h2 id="film-title">Film transcript</h2>
    <p><a href="/film.mp4">Where does a proof begin? ${icon('play',16)}</a> is a 36-second film with on-screen text and no spoken dialogue. Its original instrumental score is called <i>First Light</i>.</p>
    <ol class="film-scenes">${scenes.map(([time,words,description,id,call])=>`<li>
      <span class="timecode">${time}</span>
      <div><p>${words}</p><p>${description}</p>${id ? `<a class="text-link" href="${resultPath(id)}#figure">${call} ${icon('arrow',15)}</a>` : ''}</div>
    </li>`).join('')}</ol>
    <p>The classroom scenes are AI-generated illustrations. The diagrams and three-dimensional models use the same constructions as the interactive figures. The moving cover is a print inspired by the curves of z⁵ − 1 and z¹⁰ − 1.</p>
  </section>`
}
