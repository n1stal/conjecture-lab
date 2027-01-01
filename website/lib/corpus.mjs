import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { existsSync, readdirSync, readFileSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { catalogue } from '../data/catalogue.mjs'
import { archive, bibliography, companions, releases } from '../data/manuscripts.mjs'
import { linkCitations } from './reference-index.mjs'

const root = new URL('../../', import.meta.url)
const read = path => readFileSync(new URL(path, root), 'utf8')
const json = path => JSON.parse(read(path))
const overridesPath = 'website/data/preprints.json'
const slug = /^[a-z0-9]+(?:-[a-z0-9]+)*$/
const sentence = new Intl.Segmenter('en', { granularity: 'sentence' })
const repository = 'https://github.com/n1stal/conjecture-lab'
const blob = (commit, path) => `${repository}/blob/${commit}/${path}`
const tree = (commit, path) => `${repository}/tree/${commit}/${path}`

function revisionOfCheckout() {
  try {
    // A caller can check out a different revision than the workflow trigger.
    return execFileSync('git', ['rev-parse', 'HEAD'], {
      cwd: fileURLToPath(root), encoding: 'utf8', stdio: ['ignore', 'pipe', 'ignore'],
    }).trim()
  } catch {
    return process.env.GITHUB_SHA ?? process.env.VERCEL_GIT_COMMIT_SHA ??
      process.env.CF_PAGES_COMMIT_SHA ?? process.env.COMMIT_REF
  }
}

// Only highlight already released selections. Order is an editorial judgement,
// independent of registry status. No metric counts these as new conjecture solves.
const highlights = {
  'outcome-equality-bell-facet': 'A quantum strategy reaches the no-signalling ceiling for an inequality that defines a facet of both the projected and full local polytopes.',
  'quantum-mass-production': 'A polynomial bound holds for every known pure state. Extra workspace makes no difference to the optimal asymptotic cost per copy.',
  'song-chen-witness-rigidity': 'The proof answers two related conjectures by tying equality in a spectral bound to the geometry of the antisymmetric subspace.',
  'hare-sidorov-pisot': 'The result covers all three ranges in the original conjecture and supplies a matching example for each one.',
  'witt-euler-centralizer': 'The argument rules out both left and right Noetherianity over every field of characteristic zero.',
  'amnesiac-flooding': 'One small counterexample extends to every source count from four onward. The record credits independent work and links subsequent results.',
  'erdos-graham-1979-infinite-triplefree-density': 'A sharp density law answers two infinite-set questions and separates ordinary density from upper density.',
  'klr-subunit-area-exact-leading': 'The proof gives the exact leading coefficient for every fixed subunit level, sharpening the proposed order of growth.',
}

const statusLabels = {
  registered: ['registered', 'Palomar registered'],
  hosted_mechanical_pass: ['hosted', 'Hosted check'],
  production_mechanical_pass: ['pending', 'Editorial pending'],
  production_mechanical_pass_review_failed: ['unavailable', 'Editorial unavailable'],
  local_lean_checked: ['local', 'Lean checked'],
  filed: ['filed', 'Submitted'],
}

// A correction can reach the catalogue while an edge cache still serves
// the previous PDF. Change the download URL only when the bytes change.
export function paperPdfUrl(id) {
  const path = `papers/${id}/paper.pdf`
  const digest = createHash('sha256').update(readFileSync(new URL(path, root))).digest('hex')
  return `/${path}?v=${digest.slice(0, 16)}`
}

function manuscriptLinks(id, commit) {
  const path = `papers/${id}/paper`
  for (const ext of ['pdf', 'tex']) {
    if (!existsSync(new URL(`${path}.${ext}`, root))) throw Error(`Missing release file: ${path}.${ext}`)
  }
  return { pdf: paperPdfUrl(id), tex: blob(commit, `${path}.tex`) }
}

function previousVersion(v) {
  const file = path => blob(v.commit, v.project ? `${v.project}/${path}` : path)
  return {
    title: v.title, commit: v.commit, theorems: v.theorems, paper: v.paper ?? null,
    proof: file(v.proof),
    lean: file(v.lean),
    check: v.preflight ? `${repository}/actions/runs/${v.preflight}` : null,
    source: v.project ? tree(v.commit, v.project) : `${repository}/tree/${v.commit}`,
  }
}

// Preserve the PDFs as released. A later corrected file should not inherit
// a note tied to the typesetting of an earlier edition.
function editionNote(id) {
  const path = `papers/${id}/paper`
  const preamble = read(path + '.tex').split('\\begin{document}')[0]
  if (id === 'five-holed-clique-deletion' &&
      createHash('sha256').update(readFileSync(new URL(path + '.pdf', root))).digest('hex') ===
        'b44ab3a117c80a5955d303f7bdf751d2c5694726c055540874498c0a39056f2b') {
    return 'This edition predates formal verification. Lean now checks the full theorem for every positive k, including both deletion bounds and tree-independence number two. The earlier standalone proof checks the 21-vertex counterexample to Problem 8.'
  }
  if (/\\(?:date|thanks)\{[^\n]*\bPrivate\b/i.test(preamble)) {
    return 'The first page still describes this manuscript as a private draft. This PDF is the version included in the public catalogue.'
  }
  if (id === 'erdos-sos-weak-intersections-1986' &&
      createHash('sha256').update(readFileSync(new URL(path + '.pdf', root))).digest('hex') ===
        'a91b9612c7bd9681cbcb724d0273256208088c602e0005e3ba1c4342ee46c852') {
    return 'The final verification paragraph predates the extended Lean checks. The linked records also cover the wheel’s criticality, the minimum size of a nonstandard critical graph and the comparison in Problem 6. The limiting construction for 5/16 remains a written proof.'
  }
  if (id === 'erdos-1968-interpolation-sharp-tail' &&
      createHash('sha256').update(readFileSync(new URL(path + '.pdf', root))).digest('hex') ===
        '18b2ad48dee1e1d811f2b5038788ff542a93037e7727f3419478366f349b08af') {
    return 'On pages 7 and 11 of the PDF, “qquad” is a typesetting error. Replace it with a space and read the following expression as a separate condition, beginning with L on page 7 and with (A ≥ A₀) on page 11.'
  }
}

function catalogueEntry(r, group, bibtex, revision, original) {
  const { id, title, commit, statement, kind, theorems, palomar } = r
  const [area, shortTitle, summary] = catalogue[id] ?? ['Other', title, kind]
  const [status, statusLabel] = statusLabels[r.verification_status] ?? []
  if (!status || !group?.members.includes(id) || !bibtex) throw Error(`Invalid catalogue record: ${id}`)
  if (Boolean(palomar) !== (status === 'registered')) throw Error(`Inconsistent registration: ${id}`)
  const paper = r.paper_pdf_url ? manuscriptLinks(id, revision) : { pdf: null, tex: null }
  const notes = `papers/${id}/README.md`
  const aixiv = paper.pdf && existsSync(new URL(notes, root))
    ? publicationLink(id, read(notes).matchAll(markdownLink)) : null
  return {
    id, title, shortTitle, summary, statement, kind, area, commit, theorems, bibtex,
    editionNote: paper.pdf ? editionNote(id) : undefined,
    date: r.publication_date, track: 'catalogue', status, statusLabel, registered: Boolean(palomar),
    verification: r.verification_label, registration: palomar, citationKey: r.citation_key,
    verificationStatus: r.verification_status, preflight: r.preflight_url,
    groupId: group.id, problem: original?.problem ?? group.title, groupScope: group.scope,
    sources: r.original_sources, credits: r.statement_credits, citations: r.received_citations,
    versions: r.prior_versions.map(previousVersion),
    relatedIds: group.members.filter(other => other !== id),
    links: {
      ...paper, source: r.source_url, proof: r.proof_url, lean: r.lean_url, aixiv,
      check: palomar?.verification_url ?? r.preflight_url, registry: palomar?.url ?? null,
      catalogue: blob(revision, `catalogue/${id}.md`),
    },
    companions: (companions[id] ?? []).map(([title, file]) => ({
      title, pdf: blob(revision, `papers/${id}/${file}.pdf`), tex: blob(revision, `papers/${id}/${file}.tex`),
    })),
  }
}

// Read the release notes as plain text, never inject markdown or HTML into pages.
// The few inline TeX expressions in these notes have simple Unicode equivalents.
const markdownLink = /\[([^\]\n]+)\]\(([^)\s]+)\)/g
// A paper can cite earlier results on aiXiv. Only an explicit release label
// identifies this manuscript, regardless of the order of its references.
function publicationLink(id, references) {
  let release = null
  for (const [, label, url] of references) {
    const tag = label.match(/^(?:Preprint at )?aiXiv:(\d{4}\.\d{5})$/i)
    if (!tag && label !== 'aiXiv preprint') continue
    const record = url.match(/^https:\/\/aixiv\.online\/abs\/(\d{4}\.\d{5})(?:v[1-9]\d*)?$/)
    if (!record || (tag && tag[1] !== record[1]) || (release && release !== url)) {
      throw Error('Conflicting aiXiv record: ' + id)
    }
    release = url
  }
  return release
}

function prose(text) {
  return text.replace(markdownLink, '$1').replace(/^\*\*(?:Results?|Scope|Statement)[.:]\*\* /i, '')
    .replaceAll('**', '').replace(/(^|\s)\*([^*\n]+)\*(?=\s|[,.!?)]|$)/g, '$1$2')
    .replaceAll('$', '').replace(/\\geq?(?![a-z])/g, ' ≥ ')
    .replaceAll('\\tfrac12', '½').replaceAll('\\sqrt{k-4}', '√(k−4)')
    .replaceAll('\\log', 'log').replaceAll('\\pi', 'π')
    .replaceAll('n^{3/2}', 'n^(3/2)').replaceAll('2^{n/7}', '2^(n/7)')
    .replaceAll('n^2', 'n²').replace(/\s+/g, ' ').trim()
}

// Match each digest to its actual file. A digest elsewhere in a release note
// (e.g. for an old version or a certificate ZIP) cannot satisfy this check.
function matchesReceipt(notes, manifest, pdf, tex) {
  const hashes = { pdf: new Set(), tex: new Set() }
  for (const line of [notes, manifest].join('\n').split(/\r?\n/)) {
    const label = line.match(/(?:^|[\s|`*])(?:\.\/)?paper\.(pdf|tex)(?=$|[\s:|`])/i)
      ?? line.match(/^\s*-?\s*(?:La)?(TeX|PDF)\s+SHA-?256\s*:/i)
    if (!label) continue
    for (const digest of line.match(/\b[a-f0-9]{64}\b/gi) ?? []) {
      hashes[label[1].toLowerCase()].add(digest.toLowerCase())
    }
  }
  return Object.entries({ pdf, tex }).every(([ext, file]) =>
    hashes[ext].size === 1 && hashes[ext].has(createHash('sha256').update(file).digest('hex')))
}

function reviewed(notes, tex, indexed) {
  const text = notes.replace(/\s+/g, ' ')
  const withheld = [
    /\b(?:draft|unreviewed|withdrawn|embargoed|on hold|under (?:review|audit)|work in progress)\b/i,
    /\b(?:awaiting|pending) (?:independent )?(?:AI )?(?:review|audit)\b/i,
    /\b(?:no|without|not yet) (?:independent )?AI (?:reviews?|audits?|checks?)\b/i,
    /\bnot (?:yet )?(?:reviewed|approved|audited|passed|completed?)\b/i,
    /\b(?:reviews?|audit|release)\b[^.]{0,60}\b(?:pending|incomplete|failed|rejected|scheduled|planned|ongoing|requested)\b/i,
  ]
  if (withheld.some(marker => marker.test(text))) return false
  // The release must distinguish an internal review from both peer review
  // and formal verification. The title alone never establishes review status.
  if (!/\b(?:not|no|nor|neither|without)\b[^.]{0,90}\bhuman[- ]peer[- ]review/i.test(text) ||
      !/\b(?:not|no|nor|neither|without)\b[^.]{0,90}\b(?:Lean[- ](?:formal|verifi)|formal(?:ly)? (?:proof[- ]assistant )?verifi)/i.test(text)) return false
  const receipt = notes.split(/\n\s*\n/).some(section => {
    const block = section.replace(/\s+/g, ' ')
    return /\b(?:independent(?:ly)?|fresh|separate)\b.{0,50}\b(?:AI|Astra|GPT|Codex)\b.{0,60}\b(?:review|audit|check)/i.test(block) &&
      /\b(?:passed|audited|examined|approved|attacked|included|reproduced|checked|completed|confirmed)\b/i.test(block)
  })
  // Some older releases record the independent review in the central paper
  // index and the AI disclosure in the TeX source instead of the local README.
  return receipt || (indexed && /independent AI checks\s+are not human peer review or formal verification/i.test(tex))
}

function validDate(value) {
  return /^\d{4}-\d{2}-\d{2}$/.test(value) && Number.isFinite(Date.parse(value)) &&
    new Date(value).toISOString().slice(0, 10) === value
}

function paperDate(tex) {
  const date = tex.match(/\\date\{([^}]+)\}/)?.[1]?.trim()
  if (validDate(date)) return date
  // Don't interpret an incomplete month/year as the first day of that month.
  if (!/^(?:\d{1,2} [a-z]+|[a-z]+ \d{1,2},?) \d{4}$/i.test(date)) return null
  const time = Date.parse(date + ' UTC')
  return Number.isFinite(time) ? new Date(time).toISOString().slice(0, 10) : null
}

function subject(title) {
  if (/\b(?:billiards?|dynamical systems?|ergodicity)\b/i.test(title)) return 'Dynamical systems'
  if (/\b(?:quantum|entanglement|qubits?|Bell facets?)\b/i.test(title)) return 'Quantum information'
  if (/\b(?:graphs?|cliques?|graphical|chromatic)\b/i.test(title)) return 'Graph theory'
  if (/\b(?:convex bod(?:y|ies)|ellipsoids?|polytopes?|isotropic|geometry)\b/i.test(title)) return 'Geometry'
  if (/\b(?:primes?|digits?|number theory|polygonal orders?|Fibonacci)\b/i.test(title)) return 'Number theory'
  if (/\b(?:Fourier|interpolation|lemniscates?|convolution)\b/i.test(title)) return 'Analysis'
  if (/\b(?:algebras?|rings?|Galois)\b/i.test(title)) return 'Algebra'
  if (/\b(?:combinatorics|sunflowers?|Hamming|union-closed|posets?|coin systems?)\b/i.test(title)) return 'Combinatorics'
  return 'Other'
}

/** Return null unless the files meet the independent preprint release criteria.
 * The optional display fields cannot supply a missing review or checksum. */
export function readPreprint({ id, notes, pdf, tex, manifest = '', indexed = false, metadata = {} }) {
  if (!slug.test(id) || metadata.status === 'hold' || !notes || !pdf || !tex) return null
  for (const [key, value] of Object.entries(metadata)) {
    if (!['area', 'shortTitle', 'summary', 'status', 'date'].includes(key) || typeof value !== 'string' || !value.trim()) {
      throw Error(`Invalid preprint field for ${id}: ${key}`)
    }
  }
  if (metadata.status && metadata.status !== 'preprint') throw Error(`Invalid preprint status for ${id}`)
  if (metadata.date && !validDate(metadata.date)) throw Error(`Invalid preprint date for ${id}`)
  if (!pdf.subarray(0, 5).equals(Buffer.from('%PDF-')) || !/\\author\s*\{[^}]*Jaime[~\s]+Nistal/i.test(tex) ||
      !reviewed(notes, tex, indexed) || !matchesReceipt(notes, manifest, pdf, tex)) return null

  const sections = notes.trim().split(/\n\s*\n/)
  const title = sections[0].match(/^# (.+)$/m)?.[1]?.trim()
  const result = sections.findIndex(p => /^\*\*(?:Results?|Scope|Statement)[.:]\*\*/i.test(p))
  const first = result >= 0 ? result : sections.findIndex((p, index) => index > 0 &&
    !/^(?:#|\[|\||```|[-*] |Jaime Nistal|The mirror matches|\*\*(?:Verification|Prior work|Review|Status)|Three independent|This preprint passed|Independent AI|Exact release|Rebuild|To build)/i.test(p))
  if (!title || first < 1) return null
  const includeScope = ['countable-similarity-products', 'elliptic-islands-circular-caps',
    'escaping-balls-circular-caps', 'prime-avoidance-fibonacci', 'positive-curvature-outer-billiards'].includes(id)
  const statement = prose(sections.slice(first, first + (includeScope ? 2 : 1)).join(' '))
  if (!statement || /(?:SHA-?256|[a-f0-9]{64}|^Three (?:fresh|independent)|^Independent AI review)/i.test(statement)) return null
  const [firstSentence] = sentence.segment(statement)
  const shortTitle = metadata.shortTitle ?? title
  const summary = metadata.summary ?? firstSentence.segment.trim()
  const area = metadata.area ?? subject(title)
  const references = [...notes.matchAll(markdownLink)].filter(([, , url]) => url.startsWith('https://'))
  const aixiv = publicationLink(id, references)
  const sources = references.filter(([, , url]) => !url.startsWith('https://aixiv.online/src/') &&
    url !== aixiv && !url.startsWith('https://aixiv.online/pdf/'))
    .map(([, title, url]) => ({ title: prose(title), url }))
  const bundle = references.find(([, , url]) => url.startsWith('https://aixiv.online/src/'))?.[2]
  return {
    area, title, shortTitle, summary, statement, sources, aixiv, check: bundle,
    date: metadata.date ?? paperDate(tex),
    verification: 'This preprint received independent AI review. It has no Lean formalization or human peer review.',
  }
}

// One history traversal keeps individual release pins stable across unrelated
// site changes. A depth-one clone sees just the checked-out revision. An
// exported source tree has no history, so use the supplied build SHA below.
function paperRevisions(revision) {
  const editions = new Map()
  let log
  try {
    log = execFileSync('git', ['log', '--format=%H %cs', '--name-only', revision, '--', 'papers/'], {
      cwd: root, encoding: 'utf8', stdio: ['ignore', 'pipe', 'ignore'],
    })
  } catch {
    return editions
  }
  let edition
  for (const line of log.split('\n')) {
    if (/^[0-9a-f]{40} /.test(line)) {
      const [commit, date] = line.split(' ')
      edition = { commit, date }
    } else {
      const id = line.match(/^papers\/([\w-]+)\//)?.[1]
      if (id && !editions.has(id)) editions.set(id, edition)
    }
  }
  return editions
}

function discoverPreprints(records, revision) {
  const metadata = existsSync(new URL(overridesPath, root)) ? json(overridesPath) : {}
  const catalogued = new Set(records.map(r => r.id))
  const index = read('papers/README.md').split('## Independently reviewed preprints')[1] ?? ''
  const directories = readdirSync(new URL('papers/', root), { withFileTypes: true })
    .filter(d => d.isDirectory() && slug.test(d.name)).map(d => d.name).sort()
  const history = paperRevisions(revision)
  const results = []
  for (const id of directories) {
    if (catalogued.has(id) || Object.hasOwn(archive, id)) continue
    const project = `papers/${id}`
    const contents = readdirSync(new URL(project, root), { withFileTypes: true })
    const files = contents.filter(f => f.isFile()).map(f => f.name)
    if (!['README.md', 'paper.pdf', 'paper.tex'].every(file => files.includes(file))) continue
    const paper = readPreprint({
      id, metadata: Object.hasOwn(metadata, id) ? metadata[id] : undefined,
      indexed: index.includes(`](${id}/paper.pdf)`),
      notes: read(`${project}/README.md`), tex: read(`${project}/paper.tex`),
      pdf: readFileSync(new URL(`${project}/paper.pdf`, root)),
      manifest: files.includes('SHA256SUMS') ? read(`${project}/SHA256SUMS`) : '',
    })
    if (!paper) continue
    // The byline and citation name the models in the release's own disclosure.
    paper.models = /^\*\*Disclosure\.\*\*.*\bClaude\b/m.test(read(`${project}/README.md`))
      ? 'OpenAI and Anthropic models' : 'OpenAI models'
    // On a shallow clone this is the checkout date. A dated TeX source or
    // optional metadata takes precedence over that last-resort fallback.
    const commit = history.get(id)?.commit ?? revision
    paper.date ??= history.get(id)?.date
    if (!validDate(paper.date)) {
      console.warn(`Skipping ${id} without a release date. Supply Git history or set the date in ${overridesPath}.`)
      continue
    }
    const scripts = files.filter(name => /\.(py|js|cjs)$/.test(name))
    const checks = contents.some(f => f.isDirectory() && f.name === 'checks')
    // A complete source bundle can include witnesses missing from a standalone checker.
    paper.check ??= checks || scripts.length > 1 ? tree(commit, project)
      : scripts.length === 1 ? blob(commit, `${project}/${scripts[0]}`) : null
    results.push(manuscriptEntry(id, commit, paper))
  }
  // Existing editorial order is explicit. Newly discovered preprints follow
  // the curated set, newest first. Neither tier affects the featured list.
  const rank = new Map(Object.keys(metadata).map((id, i) => [id, i]))
  return results.sort((a, b) => (rank.get(a.id) ?? rank.size) - (rank.get(b.id) ?? rank.size) ||
    b.date.localeCompare(a.date))
}

function manuscriptEntry(id, revision, paper) {
  const archived = Object.hasOwn(archive, id) ? archive[id] : null
  const [date, commit] = archived ? releases[id] : [paper.date, revision]
  const m = archived ?? paper
  const track = archived ? 'archive' : 'preprint'
  const project = archived ? `research/${m.project}` : `papers/${id}`
  const source = tree(commit, project)
  const citationKey = `nistal${date.slice(0, 4)}${id.replaceAll('-', '')}`
  const statusLabel = archived ? (m.earlier ? 'Earlier version' : 'Manuscript') : 'AI-reviewed preprint'
  const bibtex = `@misc{${citationKey},
  author = {Nistal, Jaime},
  title = {{${m.title}}},
  year = {${date.slice(0, 4)}},
  url = {${blob(commit, `papers/${id}/paper.pdf`)}},
  note = {Conjecture Lab, ${statusLabel}, AI-assisted research with ${archived ? 'OpenAI Codex' : m.models}, source commit ${commit}}
}`
  return {
    id, date, track, status: track, statusLabel, kind: statusLabel, registered: false, registration: null,
    verificationStatus: null, preflight: null, models: archived ? null : m.models,
    title: m.title, shortTitle: m.shortTitle, summary: m.summary, statement: m.statement,
    area: m.area ?? 'Quantum information', problem: m.title, groupId: id, groupScope: null, commit,
    verification: m.verification, bibtex, citationKey, theorems: m.theorems ?? [],
    sources: Object.hasOwn(bibliography, id) ? bibliography[id] : m.sources ?? [],
    credits: [], citations: [], versions: [], relatedIds: [], companions: [],
    links: {
      ...manuscriptLinks(id, commit), source, registry: null, catalogue: null, aixiv: m.aixiv ?? null,
      proof: blob(commit, `${project}/${m.proof ?? 'README.md'}`),
      lean: m.leanUrl ?? (m.lean ? blob(commit, `${project}/${m.lean}`) : null),
      check: archived && m.check ? blob(commit, `${project}/${m.check}`) : (m.check ?? null),
    },
  }
}

// Related papers are separate from the formal problem grouping. In particular,
// earlier versions must remain findable without increasing the group count.
const relatedSets = [
  ['frankl-bound-385', 'frankl-union-closed'],
  ['schmidt-k-strict-purity-ball', 'schmidt-k-purity-ball', 'schmidt-two-purity-ball'],
  ['optimal-binary-hamming-words', 'distinct-hamming-distances'],
  ['baker-kong-multinacci-q2', 'baker-kong-critical-base'],
  ['fermi-acceleration-continuous-velocity', 'fermi-ulam-bernoulli-returns'],
  ['infinite-entropy-outer-billiards', 'one-flat-outer-billiards', 'quadratic-zero-entropy'],
  ['elliptic-islands-circular-caps', 'escaping-balls-circular-caps', 'hyperbolic-satellites-circular-caps'],
  ['periodic-planar-spectral-gaps', 'extremal-triangular-tori'],
  ['ghra-capacity-one', 'ghra-all-compact-variational', 'ghra-disk-entropy', 'ehp-1958-capacity-only-gap'],
  ['erdos-1991-fixed-chebyshev-dimension', 'erdos-1991-uniform-cesaro-convergence', 'turan-erdos-1980-wrong-limit'],
  ['erdos-hanani-1962-problem1', 'erdos-hanani-1962-problem2', 'erdos-hanani-1962-problem5'],
  ['erdos-sos-weak-intersections-1986', 'erdos-sos-weak-intersections-high-girth-1986', 'erdos-sos-weak-intersections-problem7-1986'],
]

function workingNotes(revision) {
  // The Frankl notebook and the historical manuscript share a file stem.
  // Keep navigation and search keys distinct without moving either source.
  const active = read('research/README.md').split('## Additional checked investigations')[0]
  const notebooks = [...active.matchAll(/^\| \[([^\]]+)\]\(([\w-]+)\.md\) \| (.+?) \| Open \| (.+?) \|$/gm)]
    .map(([, title, id, area, summary]) => ({ id: `notebook-${id}`, title, area, summary, url: blob(revision, `research/${id}.md`) }))
  const path = 'research/2026-12-09-quantum'
  const notes = read(`${path}/README.md`)
  const items = [...notes.matchAll(/^\| \[([^\]]+)\]\(([\w-]+)\/PROOF\.md\) \| (.+?) \|/gm)]
    .map(([, title, id, summary]) => ({ id: `note-${id}`, title, summary: prose(summary), url: blob(revision, `${path}/${id}/PROOF.md`) }))
  const count = items.length
  if (!notebooks.length || !count || !notes.includes(`${count} mathematical proof records`)) {
    throw Error('Review notebook indexes before publishing')
  }
  return { notebooks, notebookArchive: {
    title: 'Mathematics and quantum science', count, items, url: blob(revision, `${path}/README.md`),
    description: 'These provisional arguments received internal AI audits. They remain outside the formal catalogue and have no external peer review.',
  } }
}

/**
 * Load the repository's public records. All copy is unescaped text. Dates are
 * ISO calendar dates, URLs are HTTPS except for site-local paths to PDFs.
 *
 * entries[] in editorial order:
 *   id, title, shortTitle, summary, statement, kind, area, date, problem,
 *   track ('catalogue' | 'preprint' | 'archive'), status, statusLabel,
 *   verification, verificationStatus, preflight, registered, registration (Palomar object or null),
 *   featured, impactReason (string or null), commit, citationKey, bibtex,
 *   groupId, groupScope, relatedIds[], theorems[], companions[{title,pdf,tex}],
 *   sources[{url,title?,location?,relationship?}], credits[{name,role,note,url}],
 *   citations[{title,url,note,cited_source,verified_on}], received[] (including reviews and mentions),
 *   versions[{title,commit,proof,lean,paper,check,source,theorems}],
 *   links {pdf,tex,proof,lean,source,check,registry,catalogue,aixiv} (missing = null).
 * groups[] and counts.groups refer only to original catalogue problem records.
 * Keep notebooks and notebookArchive separate from formal results and preprints.
 */
export function loadCorpus({ revision = revisionOfCheckout() } = {}) {
  if (!/^[a-f0-9]{40}$/.test(revision)) throw Error('Build from a Git checkout or supply its full commit SHA')
  const data = json('results.json')
  if (data.schema_version !== 1 || data.repository !== repository) throw Error('Unexpected catalogue schema or repository')
  const groups = data.problem_groups
  const byGroup = new Map(groups.map(g => [g.id, g]))
  const originals = new Map(json('results/registry.json').map(r => [r.id, r]))
  const bib = new Map(read('CITATIONS.bib').trim().split(/\n\s*\n(?=@misc\{)/).map(s => [s.match(/^@misc\{([^,]+),/)[1], s]))
  const records = data.results.map(r => catalogueEntry(r, byGroup.get(r.problem_group), bib.get(r.citation_key), revision, originals.get(r.id)))
  const preprints = discoverPreprints(records, revision)
  const papers = [...preprints, ...Object.keys(archive).map(id => manuscriptEntry(id, revision))]
  const byId = new Map([...records, ...papers].map(r => [r.id, r]))
  if (byId.size !== records.length + papers.length) throw Error('Duplicate release id. Reconcile the paper with its catalogue entry.')
  const selected = new Set(json('docs/catalogue-seeds.json').featured_problems.map(g => g.id))
  const featured = Object.keys(highlights).map(id => {
    const entry = byId.get(id)
    if (!entry?.links.pdf || !selected.has(entry.groupId)) throw Error(`Review featured result: ${id}`)
    return entry
  })
  for (const set of relatedSets) {
    const visible = set.filter(id => byId.has(id))
    for (const id of visible) {
      const entry = byId.get(id)
      entry.relatedIds = [...new Set([...entry.relatedIds, ...visible.filter(other => other !== id)])]
    }
  }

  // Keep the catalogue's editorial priority within each tier. Scope and
  // verification stay attached to every entry, including historical records.
  const selectedRecords = records.filter(r => selected.has(r.groupId) && !highlights[r.id])
  const entries = [
    ...featured, ...selectedRecords, ...papers.filter(r => r.track === 'preprint'),
    ...records.filter(r => !selected.has(r.groupId)), ...papers.filter(r => r.track === 'archive'),
  ]
  for (const entry of entries) {
    entry.featured = Object.hasOwn(highlights, entry.id)
    entry.impactReason = highlights[entry.id] ?? null
  }
  const notes = workingNotes(revision)
  const citationIndex = linkCitations(json('docs/received-citations.json'), json('website/data/citation-links.json'),
    entries, [...notes.notebooks, ...notes.notebookArchive.items])
  return {
    entries, groups, repository, revision, citationIndex,
    areas: [...new Set(entries.map(r => r.area))].sort(),
    counts: {
      entries: entries.length, catalogue: records.length, groups: groups.length,
      registered: records.filter(r => r.registered).length,
      papers: entries.filter(r => r.links.pdf).length,
      companions: entries.reduce((sum, r) => sum + r.companions.length, 0),
      preprints: preprints.length, archive: Object.keys(archive).length,
    },
    impactNote: 'The lab puts broad classifications, sharp bounds and counterexamples to original questions first. The order reflects editorial judgment. Verification and registration are reported separately.',
    ...notes,
  }
}
