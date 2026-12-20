import evidence from './evidence.json' with { type: 'json' }

const revision = '777d8d5181e3e06701e17c97fccd930e4a53c015'
const repo = 'https://github.com/n1stal/brainfreeze-compression-study'
const source = path => `${repo}/blob/${revision}/${path}`
const upstream = 'https://github.com/RileyLeff/cmix-neif-brainfreeze'
const upstreamFile = path => `${upstream}/blob/d793f0b97684193c74e43c39b58636a5fb874191/${path}`
const formatter = new Intl.NumberFormat('en-US')
export const number = value => formatter.format(value).replace('-', '−')

// Offsets are exclusive in the author's transformed stream. Subtract the
// counters at text start separately for each run, removing earlier metadata.
const textStart = 15_282_095
const trace = evidence.emitted.filter(row => row[0] >= textStart)
function measurement([start, , original, , smaller], [end, , nextOriginal, , nextSmaller]) {
  const control = nextOriginal - original
  const arm1 = nextSmaller - smaller
  return { start, end, size: end - start, control, arm1, extra: arm1 - control }
}
export const cumulative = trace.slice(1).map(row => measurement(trace[0], row))
export const intervals = trace.slice(1).map((row, i) => measurement(trace[i], row))
const last = cumulative.at(-1)
const percentage = value => `${Number(value.toFixed(5))}%`
const x = offset => 100 * (offset - textStart) / last.size
const sumScale = 12_000
const intervalScale = 1_600

// Count the two actual embedded copies. The target is rounded down to whole
// bytes, so an odd number of required savings rounds up per copy.
const { release } = evidence
const originalSize = release.compressor.weights.bytes
const target = Math.floor(release.score * 99 / 100)
const required = release.score - target
const trialLabels = { arm1: 'Aggressive penalty', arm3: 'Gentler penalty', arm4: 'More teacher input' }
export const trials = evidence.models.map(([id, , size]) => {
  const saved = 2 * (originalSize - size)
  return { id, label: trialLabels[id], size, saved, margin: saved - required }
})

export function budgetSummary({ margin }) {
  return margin >= 0
    ? `${number(margin)} bytes left for extra code and compressed data.`
    : `${number(-margin)} bytes short of the target before changes to code or data.`
}

export function budgetFormula({ size, saved }) {
  return `2 × (${number(originalSize)} − ${number(size)}) = ${number(saved)} B`
}

// Keep the scale fixed at one decimal megabyte across all three trials.
export const barWidth = bytes => percentage(100 * Math.abs(bytes) / 1_000_000)

// Each measurement becomes one band, with one point for each additional
// byte. The fold is decorative. Only counts encode the measured quantities.
const tau = 2 * Math.PI
const strands = 4
export const pose = [.62, .29, .41]
export function point(band, n, size) {
  const thread = n % strands
  const length = Math.ceil((size - thread) / strands)
  const angle = tau * (Math.floor(n / strands) + .5 * (thread % 2) + .173 * band) / length
  const v = 2 * (band + .2 + .6 * thread / (strands - 1)) / intervals.length - 1
  const phase = angle * 2 + v * 2.3
  const r = .59 + .21 * Math.sin(phase)
  return [r * Math.cos(angle), r * Math.sin(angle), .37 * Math.cos(phase) + .21 * v]
}

// Rotation about the x, y and z axes, followed by a perspective projection.
// Shared by the static print illustration and the interactive point cloud.
export function camera(pitch, yaw, roll) {
  const a = Math.cos(pitch), b = Math.sin(pitch), c = Math.cos(yaw)
  const d = Math.sin(yaw), e = Math.cos(roll), f = Math.sin(roll)
  return (x, y, z, result) => {
    const yy = y * a + z * b, zz = z * a - y * b
    const xx = x * c + zz * d, depth = zz * c - x * d
    const scale = .509 / (1 - depth * .2)
    result[0] = .5 + (xx * e + yy * f) * scale
    result[1] = .5 + (yy * e - xx * f) * scale
    result[2] = depth
  }
}

function staticRibbon() {
  const project = camera(...pose)
  const out = []
  const paths = []
  // Setting pathLength in bytes gives the no-script illustration the same
  // dot counts without sending thousands of individual SVG nodes.
  for (const [i, { extra }] of intervals.entries()) {
    for (let j = 0; j < strands; j++) {
      const length = Math.ceil((extra - j) / strands)
      const coords = []
      for (let n = 0; n < length; n += 4) {
        project(...point(i, n * strands + j, extra), out)
        coords.push(`${Math.round(out[0] * 1200)} ${Math.round(out[1] * 1200)}`)
      }
      paths.push(`<path pathLength="${length}" d="M${coords.join(' ')}Z"/>`)
    }
  }
  return `<svg class="hp-etch" aria-hidden="true" viewBox="0 0 1200 1200">
    <defs>
      <linearGradient id="hp-wire" x1="0" x2="1" y1="0" y2=".6">
        <stop stop-color="#264981"/>
        <stop offset=".43" stop-color="#111a3a"/>
        <stop offset="1" stop-color="#678cb2"/>
      </linearGradient>
    </defs>
    <g fill="none" stroke="url(#hp-wire)" stroke-width="4" stroke-dasharray=".001 .999" stroke-linecap="round">
      ${paths.join('')}
    </g>
  </svg>`
}

function frontispiece() {
  const controls = intervals.map((row, i) => `<label>
    <input type="radio" name="hp-band" value="${i}" aria-label="Interval ${String(i + 1).padStart(2, '0')}, ${number(row.extra)} extra bytes" ${i ? '' : 'checked'}>
    <span>${String(i + 1).padStart(2, '0')}</span>
  </label>`).join('')
  return `<figure class="hp-art" aria-label="Extra bytes, grouped by interval">
    <div class="hp-stage">
      ${staticRibbon()}
      <canvas aria-hidden="true"></canvas>
      <div class="hp-unfold" id="hp-unfold" hidden>
        <span class="hp-band-detail" aria-hidden="true"></span>
        <fieldset class="hp-bands">
          <legend class="hp-sr">Inspect a measured interval</legend>
          ${controls}
        </fieldset>
      </div>
    </div>
    <figcaption class="hp-legend">
      <span class="hp-caption"><strong>${number(last.extra)} points</strong><span>One per extra byte</span></span>
      <a class="hp-compare" href="#output" hidden><span>Compare interval 1</span> <span aria-hidden="true">↓</span></a>
      <button type="button" class="hp-fold" aria-expanded="false" aria-controls="hp-unfold" hidden>
        <svg width="20" height="20" viewBox="0 0 20 20" fill="none" stroke="currentColor" stroke-width="1.5" aria-hidden="true">
          <path d="M3 16V4m5 12V7m5 9V3m4 13V9"/>
        </svg>
        <span>Show intervals</span>
      </button>
    </figcaption>
  </figure>`
}

function chartGrid(scale) {
  return [0, 1, 2, 3, 4].map(level =>
    `<span class="hp-grid" style="bottom:${level * 25}%"><span>${number(level * scale / 4)}</span></span>`
  ).join('')
}

function chart() {
  const points = cumulative.map(d => `${(x(d.end) * 10).toFixed(3)},${(300 * (1 - d.extra / sumScale)).toFixed(3)}`).join(' ')
  const dots = cumulative.map(d => `<i style="left:${percentage(x(d.end))};bottom:${percentage(100 * d.extra / sumScale)}"></i>`).join('')
  const bars = intervals.map(d => `<i style="left:${percentage(x(d.start))};width:${percentage(x(d.end) - x(d.start))};height:${percentage(100 * d.extra / intervalScale)}"></i>`).join('')
  const rows = cumulative.map((d, i) => `<tr><th scope="row">${number(d.end)}</th>
    <td>${number(d.control)}</td><td>${number(d.arm1)}</td><td>+${number(d.extra)}</td><td>+${number(intervals[i].extra)}</td></tr>`).join('')
  return `<figure class="hp-chart" aria-labelledby="hp-chart-title">
    <div class="hp-heading">
      <div><span class="hp-kicker">Figure 01</span>
        <h2 id="hp-chart-title">Extra bytes written</h2></div>
      <fieldset class="hp-views hp-enhance">
        <legend class="hp-sr">Show extra output</legend>
        <label><input type="radio" name="hp-mode" value="total" checked><span>Cumulative</span></label>
        <label><input type="radio" name="hp-mode" value="interval"><span>By interval</span></label>
      </fieldset>
    </div>
    <p class="hp-guide-copy">The smaller model produced more bytes in every measured interval. <span class="hp-enhance">Drag across the plot or use the slider to compare the two runs.</span></p>
    <div class="hp-layout">
      <div class="hp-graph">
        <div class="hp-plot" role="img" aria-label="The smaller model produced more bytes in all ${intervals.length} measured intervals. The cumulative difference rose to ${number(last.extra)} bytes.">
          <div class="hp-total" aria-hidden="true">
            ${chartGrid(sumScale)}
            <svg viewBox="0 0 1000 300" preserveAspectRatio="none">
              <defs>
                <pattern id="hp-hatch" width="9" height="9" patternUnits="userSpaceOnUse">
                  <path d="M0 9 9 0" fill="none" stroke="currentColor" stroke-width="1" opacity=".5"/>
                </pattern>
              </defs>
              <polygon points="0,300 ${points} 1000,300" fill="url(#hp-hatch)"/>
              <polyline points="0,300 ${points}" stroke="currentColor" fill="none" stroke-width="2" vector-effect="non-scaling-stroke"/>
            </svg>
            <span class="hp-guide"></span>
            ${dots}
          </div>
          <div class="hp-interval" aria-hidden="true" hidden>
            ${chartGrid(intervalScale)}
            ${bars}
          </div>
          <div class="hp-x" aria-hidden="true">
            <span>Start</span>
            <span style="left:${percentage(x(16_000_000))}">16M</span>
            <span style="left:${percentage(x(17_000_000))}">17M</span>
            <span>18M</span>
          </div>
        </div>
        <div class="hp-axis">Transformed input offsets in bytes <span data-hp="offsets">${number(textStart)}–${number(last.end)}</span></div>
      </div>
      <dl class="hp-readout">
        <div><dt>Extra bytes</dt><dd data-hp="extra">+${number(last.extra)}</dd></div>
        <div><dt>Input read</dt><dd data-hp="size">${number(last.size)} B</dd></div>
        <div><dt>Original model</dt><dd data-hp="control">${number(last.control)} B</dd></div>
        <div><dt>Smaller model</dt><dd data-hp="arm1">${number(last.arm1)} B</dd></div>
      </dl>
    </div>
    <div class="hp-slider hp-enhance">
      <button type="button" aria-label="Previous interval" data-hp-step="-1">←</button>
      <input type="range" min="1" max="${intervals.length}" value="${intervals.length}" step="1" aria-label="Measured redirect interval">
      <button type="button" aria-label="Next interval" data-hp-step="1">→</button>
      <span data-hp="position">${intervals.length} / ${intervals.length}</span>
    </div>
    <span class="hp-sr" role="status" data-hp="reading"></span>
    <figcaption>
      <p>We ran the same experimental compressor with two sets of weights. We counted output from offset ${number(textStart)} to ${number(last.end)} in the redirect block. The comparison excludes earlier metadata, stored models, program code and the final coder flush.</p>
      <details class="hp-table">
        <summary>Inspect all ${intervals.length} intervals</summary>
        <table>
          <caption>Bytes emitted since the start of the redirect block, by exclusive end offset. The final column shows the change in each interval alone.</caption>
          <thead><tr><th scope="col">End offset</th><th scope="col">Original</th><th scope="col">Smaller</th><th scope="col">Total extra</th><th scope="col">Interval extra</th></tr></thead>
          <tbody>${rows}</tbody>
        </table>
        <a href="${source('evidence/traces/emitted.csv')}">Original CSV</a>
        <a href="${source('evidence/traces/matched-18m.txt')}">Compressor log</a>
      </details>
    </figcaption>
  </figure>`
}

function budget() {
  const rows = trials.map((d, i) => `<label>
    <input type="radio" name="hp-trial" value="${d.id}" class="hp-enhance" ${i === 0 ? 'checked' : ''}>
    <span>${d.label}</span>
    <span><span class="hp-sr">Bytes per copy </span>${number(d.size)}</span>
    <span><span class="hp-sr">Both copies saved </span>${number(d.saved)}</span>
  </label>`).join('')
  const first = trials[0]
  return `<figure class="hp-budget" aria-label="Two-copy storage savings against a 1% reduction in total size">
    <div class="hp-heading">
      <div><span class="hp-kicker">Figure 02</span>
        <h2>What two copies save</h2></div>
    </div>
    <p class="hp-guide-copy">The solid half represents the compressor’s copy of the model. The striped half represents the archive’s copy. <span class="hp-enhance">Select a trial to see how far it got.</span></p>
    <fieldset>
      <legend class="hp-sr">Choose a measured model</legend>
      <div class="hp-columns" aria-hidden="true"><span>Training change</span><span>Bytes per copy</span><span>Bytes saved in total</span></div>
      ${rows}
    </fieldset>
    <div class="hp-scale" aria-hidden="true" style="--target:${barWidth(required)}">
      <span>0</span>
      <span>1% target · ${number(required)} B</span>
      <div style="transform:scaleX(${first.saved / 1_000_000})"></div>
    </div>
    <div class="hp-math">
      <span data-hp="formula">${budgetFormula(first)}</span>
      <p data-hp="margin" aria-live="polite" aria-atomic="true">${budgetSummary(first)}</p>
    </div>
    <figcaption>This calculation holds all other bytes fixed.
      <a href="${source('evidence/models/arms.csv')}">Model measurements</a> ·
      <a href="${source('evidence/release.json')}">Release sizes</a></figcaption>
  </figure>`
}

export function renderStudy(siteRevision = 'main') {
  return `<article class="hp-study">
    <header class="hp-head">
      <div class="hp-meta">
        <a href="/notebooks/"><span aria-hidden="true">←</span> Research notebooks</a>
        <time datetime="2026-12">December 2026</time>
      </div>
      <div class="hp-cover">
        <div class="hp-title">
          <p class="hp-kicker">Hutter Prize experiment</p>
          <h1>A smaller model, <em>a longer message</em></h1>
        </div>
        ${frontispiece()}
        <div class="hp-intro">
          <p class="hp-lead">The smaller neural model would save ${number(trials[0].saved)} bytes across the two copies stored by Riley Leff’s Brainfreeze. The compressor then wrote ${number(last.extra)} extra bytes for the first 2.7 MB of its Wikipedia redirect block.</p>
          <p class="hp-credit">Jaime Nistal with OpenAI Codex <span aria-hidden="true">/</span> <strong>Closed without a full run</strong></p>
        </div>
      </div>
    </header>

    <nav class="hp-contents" aria-label="In this notebook">
      <div>
        <a href="#output"><span>01</span> Output</a>
        <a href="#weight"><span>02</span> Model size</a>
        <a href="#trials"><span>03</span> Trials</a>
        <a href="#evidence"><span>04</span> Evidence</a>
      </div>
    </nav>

    <section class="hp-section" id="output" aria-labelledby="hp-chart-title">
      ${chart()}
      <aside class="hp-copy hp-note">
        <span class="hp-kicker">Rechecked on 20 December 2026</span>
        <h2>Which pages did we measure?</h2>
        <p>The original study called this interval article text. We checked the transformed file again. Brainfreeze groups redirects at the front of the text stream, and our entire measurement fell inside that block.</p>
        <p>We counted 53,706 complete <a href="${upstreamFile('src/author_block.h#L40-L46')}">page-end markers</a> by offset ${number(last.end)}. Brainfreeze’s <a href="${upstreamFile('src/redirect_table.h#L9-L13')}">redirect block</a> spans 71,148 pages. The <a href="${upstreamFile('src/runner.cpp#L574-L577')}">ordinary article path</a> begins at offset 18,932,807, after our last measurement. The byte counts stand. They tell us how the model handled redirects.</p>
        <a class="hp-check" href="https://github.com/n1stal/conjecture-lab/blob/${siteRevision}/website/compression/verify-block.py">Verify the redirect boundary <span aria-hidden="true">↗</span></a>
      </aside>
    </section>

    <section id="weight" class="hp-section">
      <div class="hp-copy">
        <h2>Why a byte was worth two</h2>
        <p>The Hutter Prize asks how small you can make <em>enwik9</em>, a billion bytes of Wikipedia, and still recover every byte exactly. The score counts both the compressor and the archive that unpacks itself.</p>
        <p>In <a href="${upstream}/releases/tag/v1.0">Brainfreeze v1.0</a>, the compressor weighs in at ${number(release.comp9.bytes)} bytes and the archive at ${number(release.archive9.bytes)}. Each contains the same ${number(originalSize)}-byte neural model. Take one byte out of those weights and you save it twice.</p>
        <p>We aimed to cut the <strong>${number(release.score)}-byte total</strong> by 1%, which meant saving at least ${number(required)} bytes. With everything else held fixed, each model copy had to shrink to ${number(Math.floor((target - release.payload - release.other) / 2))} bytes or less.</p>
        <p>Two training runs penalized weights that took more space to store. A third gave the model more guidance from a larger network, its teacher.</p>
      </div>
      ${budget()}
      <div class="hp-copy">
        <h2>Why the redirects cost more</h2>
        <p>In the most aggressive trial, we narrowed the range of whole numbers some of the model’s weights could take. The trained model was cheaper to store and worse at predicting the next symbol. When a compressor assigns a lower probability to the symbol that arrives, it generally needs more bits to record it.</p>
        <p>Brainfreeze combines the neural prediction with several others. Could they make up the difference? On a <a href="${source('evidence/models/transfer-1.json')}">shorter stretch of the redirect block</a>, the neural model’s extra prediction cost was equivalent to 12,212 bytes. After mixing, the compressor still wrote 9,974 extra bytes. About <strong>81.7%</strong> of the penalty survived.</p>
        <p>The training pipeline grouped that stretch into 96 documents, all in the pilot training split. We couldn’t assume the same rate for ordinary articles. Still, the smaller model cost extra bytes in all ${intervals.length} intervals we measured. The two runs differed by ${number(last.extra)} bytes over just ${number(last.size)} bytes of redirect data. Our entire allowance for extra code and data was ${number(trials[0].margin)} bytes. We stopped there.</p>
      </div>
    </section>

    <section class="hp-section hp-copy" id="trials">
      <h2>What else we tried</h2>
      <p>One useful result came from a different part of the project. We could <a href="${repo}/tree/${revision}/evidence/priors">read compressed training data directly</a>, avoiding a second unpacked copy. All five input arrays matched the reference across 202 sequential and 207 shuffled batches in the pilot.</p>
      <p>Four other tests helped us decide which ideas to set aside.</p>
      <div class="hp-notes">
        <details><summary>Learn from a larger model</summary>
          <p>On 4,710,821 targets, a larger teacher needed 0.908 bits per prediction, against the original student’s 1.296. We trained the student to imitate how the teacher’s internal state changed across the text. Its loss rose slightly against an otherwise identical training run. <a href="${source('evidence/models/paired.json')}">Paired results</a></p>
        </details>
        <details><summary>Change only selected weights</summary>
          <p>We used gradients to choose 65,536 integer weights to move one step toward zero. The change cost 0.041645 extra bits per target. Picking weights at random within the same layers and signed values cost only 0.005779. A local estimate proved unreliable when we made so many edits at once. <a href="${source('evidence/models/grid.csv')}">All 11 trials</a></p>
        </details>
        <details><summary>Change when the compressor skips a step</summary>
          <p>We gave the switch that skips later mixing steps three more predictions to work with. Including the initial metadata, it saved four bytes through offset 18 million. Looking at the redirect block alone reversed the result. The compressor wrote 11 extra bytes. <a href="${source('evidence/traces/matched-18m.txt')}">Three-way comparison</a></p>
        </details>
        <details><summary>Correct the final prediction</summary>
          <p>Replaying recorded predictions with a correction saved 134 bytes over a later million bytes in the redirect block. The prototype also needed two calibration files of 2,584 bytes each. The replay relied on recorded inputs, so it left open whether the archive could decode on its own. <a href="${source('evidence/traces/residual.txt')}">Replay measurements</a></p>
        </details>
      </div>
    </section>

    <section class="hp-section hp-copy" id="evidence">
      <h2>What we can claim</h2>
      <p>A <a href="/notebooks/two-copies/">follow-up experiment</a> changed only how the two copies of the neural network are stored. It kept the weights and compressed text fixed so we could measure the cost of the new loaders.</p>
      <p>We measured a saving in the stored models and a cost on redirects. A prize score would require compressing the whole file, recovering the original billion bytes from the archive and checking time, memory and disk use. We never completed that run or submitted an entry.</p>
      <p>Riley Leff’s original Brainfreeze <a href="${upstreamFile('README.md')}">passed technical judging</a> on 18 December 2026. The <a href="https://mattmahoney.net/dc/text.html">benchmark record</a> gives the reference score used here.</p>
    </section>

    <footer class="hp-sources">
      <h2>Check the numbers</h2>
      <p>The <a href="${repo}/tree/${revision}">study archive at <code>${revision.slice(0, 8)}</code></a> includes the measurements, scoring tools and checksums. The offline checks reconcile the published tables. Repeating the original trials requires additional models, traces and experimental builds.</p>
      <ul>
        <li><a href="${source('docs/methods.md')}">Methods</a></li>
        <li><a href="${source('docs/results.md')}">Full results</a></li>
        <li><a href="${source('docs/reproduce.md')}">Reproduction guide</a></li>
        <li><a href="${source('SHA256SUMS')}">SHA-256 manifest</a></li>
      </ul>
    </footer>
  </article>`
}
