import { escape as esc, link, repo } from './html.mjs'

export function aboutPage({ counts, impactNote }) {
  return {
    path:'/about/', title:'About the lab', className:'about', styles:['about'],
    description:'How Jaime Nistal and Codex work on open problems, check formal proofs, acknowledge prior work and publish limitations.',
    body:`<article class="wrap about-body">
      <header>
        <h1 class="page-title">About the lab</h1>
        <p class="page-intro">Conjecture Lab is an open research project led by <a href="https://nist.al/">Jaime Nistal</a>, with OpenAI Codex as AI co-author.</p>
      </header>
      <img class="about-photo" src="/images/chalk.webp" width="1672" height="941" alt="An illustration of a hand drawing a triangle inside a circle in chalk.">
      <div class="about-text">
        <h2>Start with a question</h2>
        <p>How long does a message take to travel through a network? Can two players who cannot communicate win every round of a game? A single example can overturn a conjecture. Proving that every example behaves the same way takes a different kind of argument.</p>
        <p>Jaime sets the research direction. Codex helps explore ideas, construct proofs, write and check manuscripts, and formalize results in Lean 4. Each record links back to the original question and gives credit for prior mathematics and formal statements.</p>
        <h2>What the catalogue counts</h2>
        <p>The ${link('/catalogue/','catalogue','')} groups ${counts.catalogue} formal proof records under ${counts.groups} original problems. An entry can cover a partial result, a correction, a new bound or a formalization of earlier work. Several proofs can address the same problem.</p>
        <p>${esc(impactNote)}</p>
        <h2>Where the work appears</h2>
        <p>The <a href="/citations/">citation index</a> pairs each reference with the work it cites. Read how later authors extended a proof, arrived at a result independently or credited an earlier construction.</p>
        <h2>Reading verification labels</h2>
        <p>A Lean check confirms that a formal statement follows from its assumptions. The reader can inspect the precise declarations and source revision. A hosted check records a separate run. Palomar registration means that the proof has a public registry record. These checks do not establish priority or human peer review.</p>
        <p>AI-reviewed preprints have written proofs and a separate AI audit. Their review and any computational evidence are described in the release notes. The ${link('/notebooks/','notebooks','')} keep experiments and unfinished lines of inquiry separate, including approaches that failed.</p>
        ${link(`${repo}/blob/main/docs/research-release-standard.md`,'Read the research standard')}
        <h2>Citing the work</h2>
        <p>Use the BibTeX entry on the result page to cite the exact source version. Please cite the original problem and prior results separately. The repository includes ${link('/CITATIONS.bib','BibTeX for formal records','')} and ${link('/results.json','structured data','')}.</p>
        <p>If you have a correction, an earlier reference, or a citation to add, ${link(`${repo}/issues/new`,'open an issue')}. Include the result link, source and specific passage so the record can be checked.</p>
        <h2>Using the site</h2>
        <p>Press <kbd>/</kbd> to search. Bookmarks stay in this browser on this device. The interactive figures illustrate examples, and the papers and proof files contain the arguments. The photographic illustrations are AI-generated. The mathematics drawn over them is rendered separately.</p>
      </div>
    </article>`,
  }
}
export const missingPage = {
  path:'/404.html', title:'Page not found', styles:['about'],
  description:'Search the Conjecture Lab catalogue.',
  body:`<div class="wrap about-body"><header><div class="eyebrow">404</div>
    <h1 class="page-title">Page not found</h1>
    <p class="page-intro">The page may have moved. Search the catalogue by title, problem or author.</p>
    ${link('/catalogue/','Go to the catalogue','arrow','button primary')}
  </header></div>`,
}
