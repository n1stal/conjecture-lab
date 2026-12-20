import { icon } from '../../lib/html.mjs'
import { files, group, limit, onePercent, original, remaining, rows, saving, stages } from './measure.mjs'

const kit='research/brainfreeze-weight-repacking'
export const route='/notebooks/two-copies/'
export const title='Two copies of one model'
export const summary='We changed how Brainfreeze stores its neural network and checked all 597 records. The new storage format saved 104,946 bytes with the compressed text held fixed.'
const sign = x => (x>=0 ? '+' : '−')+group(Math.abs(x))

function frontispiece(file) {
  return `<figure class="hp-art paired-art" aria-label="Comparing two model loaders">
    <div class="paired-stage">
      <img width="1200" height="1200" src="/images/model-in-duplicate.webp"
        alt="Two interlocked rings. Each consists of 597 lines, one for each tensor in the model.">
      <canvas hidden role="img" width="800" height="800" aria-label="Rotate the two rings with the arrow keys. Press Home to reset." tabindex="0"></canvas>
      <button class="paired-reset" type="button" aria-label="Reset viewing angle" title="Reset viewing angle" hidden><svg aria-hidden="true" width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.5"><path d="M4 3v6h6M4 9a9 9 0 1 1 1 8"/></svg></button>
    </div>
    <figcaption class="paired-key">
      <span><i></i>Original loader</span>
      <span><i></i>New loader</span>
      <span>597 records each</span>
      <span class="paired-instruction" hidden>Drag to rotate</span>
    </figcaption>
    <details class="paired-records">
      <summary>Compare the records ${icon('chevron',14)}</summary>
      <p>Each line around a ring represents one tensor, an array of numbers. We compared the two outputs byte for byte. All 597 matched.</p>
      <div class="paired-detail script-only">
        <div class="paired-step">
          <button type="button" aria-label="Previous tensor" data-record-step="-1">${icon('left')}</button>
          <input type="range" min="1" max="597" value="1" step="1" aria-label="Tensor number">
          <button type="button" aria-label="Next tensor" data-record-step="1">${icon('arrow')}</button>
        </div>
        <div aria-live="polite" aria-atomic="true">
          <div class="paired-name"><strong></strong><span></span></div>
          <div class="paired-properties"></div>
        </div>
        <details><summary>SHA-256 of both arrays ${icon('chevron',13)}</summary>
          <code></code>
        </details>
      </div>
      <a href="${file('receipts/records.json')}">Full inventory ${icon('external',12)}</a>
    </details>
  </figure>`
}

function chart() {
  const peak=Math.max(...stages.map(s=>s.delta))
  const last=stages.at(-1)
  const pct=n=>(100*n/peak).toFixed(5)+'%'
  return `<figure id="balance" class="paired-chart" aria-labelledby="paired-title">
    <span class="hp-kicker">Program and archive</span>
    <h2 id="paired-title">Where the saving went</h2>
    <div class="paired-ledger">
      <div>
        <div class="paired-columns"><span>Change</span><span>Bytes saved</span></div>
        <ol class="paired-bars" role="list">
          ${rows.map(({label,bytes,before,after},i)=>`<li data-cost="${bytes<0}">
            <span>${label}</span>
            <div class="paired-rail">
              <i style="left:${pct(Math.min(before,after))};width:${pct(Math.abs(bytes))}"></i>
              ${i!==rows.length-1 ? `<b style="left:${pct(after)}"></b>` : ''}
            </div>
            <span>${sign(bytes)}</span>
          </li>`).join('')}
        </ol>
        <div class="paired-net"><span>Net saving</span><span class="paired-sum"><i style="width:${pct(last.delta)}"></i></span>
          <span>${group(last.delta)}</span></div>
      </div>
      <div class="paired-readout">
        <div aria-live="polite" aria-atomic="true">
          <span data-stage="label">${last.label}</span>
          <strong data-stage="total">${group(last.total)} B</strong>
          <p data-stage="description">${last.description}</p>
        </div>
        <div class="paired-step script-only">
          <button type="button" data-stage-step="-1" aria-label="Previous calculation">${icon('left')}</button>
          <span data-stage="position">5 / 5</span>
          <button type="button" data-stage-step="1" aria-label="Next calculation">${icon('arrow')}</button>
        </div>
      </div>
    </div>
    <figcaption>Blue shows bytes saved. The hatched marks show bytes spent on the loaders. The steps in between are arithmetic. Only the starting and final file pairs were measured.</figcaption>
    <details class="hp-table">
      <summary>Compare the files</summary>
      <table>
        <caption>File sizes in bytes, with the original compressed text in both archives.</caption>
        <thead><tr><th scope="col">File</th><th scope="col">Original</th><th scope="col">Repacked</th></tr></thead>
        <tbody>${files.map(([label,a,b])=>`<tr><th scope="row">${label}</th><td>${group(a)}</td><td>${group(b)}</td></tr>`).join('')}</tbody>
      </table>
    </details>
  </figure>`
}

export function pairedStudy(revision) {
  const file=path=>`https://github.com/n1stal/conjecture-lab/blob/${revision}/${kit}/${path}`
  const release='https://github.com/RileyLeff/cmix-neif-brainfreeze/releases/tag/v1.0'
  const source='https://github.com/RileyLeff/cmix-neif-brainfreeze/tree/d793f0b97684193c74e43c39b58636a5fb874191'
  return {path:route,title,description:summary,className:'compression',scripts:['paired'],styles:['study','paired'],
    reviewLabel:'Fixed-payload experiment',
    body:`<article class="hp-study paired">
    <header class="hp-head">
      <div class="hp-meta">
        <a href="/notebooks/"><span aria-hidden="true">←</span> Research notebooks</a>
        <time datetime="2026-12">December 2026</time>
      </div>
      <div class="hp-cover">
        <div class="hp-title">
          <p class="hp-kicker">Hutter Prize experiment</p>
          <h1>Two copies <em>of one model</em></h1>
        </div>
        ${frontispiece(file)}
        <div class="hp-intro">
          <p class="hp-lead">Brainfreeze stores its neural network twice. We found a smaller way to write the same numbers. With the original compressed text held fixed, the two files together took ${group(saving)} fewer bytes.</p>
          <p class="hp-credit">Jaime Nistal with OpenAI Codex <span aria-hidden="true">/</span> <strong>Storage test only</strong></p>
        </div>
      </div>
    </header>
    <nav class="hp-contents" aria-label="In this notebook">
      <div>
        <a href="#model"><span>01</span> Model</a>
        <a href="#balance"><span>02</span> Sizes</a>
        <a href="#check"><span>03</span> Checks</a>
        <a href="#limits"><span>04</span> Limits</a>
      </div>
    </nav>
    <section class="hp-section hp-copy" id="model">
      <h2>One byte can count twice</h2>
      <p>The <a href="https://www.hutter1.net/prize/hrules.htm">Hutter Prize</a> asks how little space it takes to store a billion bytes of Wikipedia and recover every byte. The judges count the program that compresses the text, the archive it produces and any extra arguments.</p>
      <p>Riley Leff’s <a href="${release}">Brainfreeze</a> predicts what comes next in the text. The archive carries a decoder that must make the same predictions. Both programs need the same neural network, so every byte removed from its storage saves two in total.</p>
      <p>Our <a href="/notebooks/hutter-prize/">earlier experiment</a> changed the network itself. The smaller model made worse predictions on a sample of redirects. This time we kept every weight.</p>
      <h2>A different order</h2>
      <p>A weight matrix is a grid. Its entries can be easier to predict in one order than in another. Imagine reading a row of numbers after a similar row. You can use what you have already read to make a better guess about the next value.</p>
      <p>We tried four reversible orders for each of 266 blocks. The reader learns the chosen order from two bits and puts each row back where it belongs. The file pays for those choices and a 776-byte table that adjusts the probabilities.</p>
      <p>That took the stored model from 3,223,848 to 3,165,646 bytes. A smaller file also needs a program to read it. How much does that cost?</p>
    </section>
    <section class="hp-section" aria-label="Measured file sizes">${chart()}</section>
    <section class="hp-section hp-copy" id="check">
      <h2>Did the numbers change?</h2>
      <p>We first recovered the original 3,223,848-byte model file exactly. Then we asked the original loader and the replacement to write out their arrays. Every one of the <a href="${file('receipts/records.json')}">597 records</a> matched, including its type and dimensions. The comparison includes two large tables generated when the model loads.</p>
      <p>We built the <a href="${source}">original program from source</a> and matched the released program byte for byte. Reassembling the original archive also gave an exact match. For the new pair we changed the two weight blocks and their loaders. We copied the 85,467,995-byte packet of compressed text, including its header, from the original release.</p>
      <p>That last step is the key limitation. It holds the text constant so we can measure the cost of storing the model. A full compression run would have to produce a fresh packet.</p>
    </section>
    <section class="hp-section hp-copy" id="limits">
      <h2>How far does that get us?</h2>
      <p>Against the ${group(original)} bytes of this particular release, a one-percent step would require saving at least ${group(onePercent)} bytes. The two files would have to fit in ${group(limit)} bytes. We are <strong>${group(remaining)} bytes short</strong> even with the original text packet supplied.</p>
      <p>In a separate run we compressed the beginning of the file afresh. We compared the <a href="${file('receipts/prefix.json')}">first 2,097,152 bytes</a> of the output packet with the release. They matched. This prefix ends too early to tell us how the model handles the articles.</p>
      <p>A decoder test stopped before completion under a 4,700 MiB memory cap. We have yet to demonstrate full compression, recovery of the billion source bytes, or compliance with the time and memory limits. We submitted no entry.</p>
    </section>
    <footer class="hp-sources">
      <h2>Check the numbers</h2>
      <p>The experiment builds on Riley Leff’s Brainfreeze and its <a href="${file('UPSTREAM-NOTICE.md')}">contributors</a>. A second AI implementation checked the byte counts and part of the model format. The experiment has no external peer review.</p>
      <ul>
        <li><a href="${file('README.md')}">Reproduce the experiment</a></li>
        <li><a href="${file('receipts/paired.json')}">Byte counts and hashes</a></li>
        <li><a href="${file('independent/AUDIT.md')}">Second check</a></li>
        <li><a href="${file('SOURCES.sha256')}">Source manifest</a></li>
      </ul>
    </footer>
  </article>`}
}
