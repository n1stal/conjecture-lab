import assert from 'node:assert/strict'
import { execFileSync } from 'node:child_process'
import { createHash } from 'node:crypto'
import { existsSync, readFileSync, readdirSync } from 'node:fs'
import { test } from 'node:test'
import { loadCorpus, readPreprint } from './corpus.mjs'

const root = new URL('../../', import.meta.url)
const read = file => readFileSync(new URL(file, root), 'utf8')
const sha256 = file => createHash('sha256').update(readFileSync(new URL(file, root))).digest('hex')
const data = JSON.parse(read('results.json'))
const corpus = loadCorpus()
const { counts, entries, groups, revision } = corpus
const byId = new Map(entries.map(e => [e.id, e]))

test('each release appears once with complete reading and citation metadata', () => {
  assert.equal(byId.size, entries.length)
  assert.equal(counts.entries, counts.catalogue + counts.preprints + counts.archive)
  assert.equal(new Set(entries.map(e => e.citationKey)).size, entries.length)
  for (const e of entries) {
    assert.match(e.id, /^[a-z0-9]+(?:-[a-z0-9]+)*$/)
    assert.match(e.commit, /^[a-f0-9]{40}$/)
    assert.equal(new Date(e.date).toISOString().slice(0, 10), e.date)
    for (const key of ['title', 'shortTitle', 'area', 'summary', 'statement', 'statusLabel', 'verification']) {
      assert.ok(e[key]?.trim(), `${e.id} missing ${key}`)
    }
    assert.ok(e.bibtex.startsWith(`@misc{${e.citationKey},`), e.id)
    assert.ok(e.bibtex.includes(e.commit), e.id)
    if (e.track === 'catalogue') assert.ok(e.sources.some(s => s.title || s.location), e.id)
    for (const link of [...Object.values(e.links), ...e.sources.map(s => s.url),
      ...e.credits.map(s => s.url), ...e.citations.map(s => s.url)]) {
      if (link !== null && link !== e.links.pdf) assert.equal(new URL(link).protocol, 'https:', link)
    }
    for (const other of e.relatedIds) {
      assert.notEqual(other, e.id)
      assert.ok(byId.get(other)?.relatedIds.includes(e.id), `${e.id} ↔ ${other}`)
    }
  }
  assert.throws(() => loadCorpus({ revision: 'main' }), /commit SHA/)
})

test('preserves formal scopes, credits, checks, citations and prior versions at their source commits', () => {
  const citations = read('CITATIONS.bib')
  assert.deepEqual(groups, data.problem_groups)
  assert.equal(counts.groups, groups.length)
  assert.equal(counts.catalogue, data.results.length)
  assert.equal(counts.registered, data.results.filter(r => r.palomar).length)
  assert.deepEqual(groups.flatMap(g => g.members).sort(), data.results.map(r => r.id).sort())
  for (const r of data.results) {
    const e = byId.get(r.id)
    assert.equal(e.track, 'catalogue')
    assert.equal(e.groupId, r.problem_group)
    assert.equal(e.commit, r.commit)
    assert.equal(e.statement, r.statement)
    assert.deepEqual(e.theorems, r.theorems)
    assert.deepEqual(e.sources, r.original_sources)
    assert.deepEqual(e.credits, r.statement_credits)
    assert.deepEqual(e.citations, r.received_citations)
    assert.equal(e.verification, r.verification_label)
    assert.equal(e.verificationStatus, r.verification_status)
    assert.equal(e.preflight, r.preflight_url)
    assert.equal(e.registered, r.verification_status === 'registered')
    assert.deepEqual(e.registration, r.palomar)
    assert.equal(e.links.registry, r.palomar?.url ?? null)
    assert.equal(e.links.check, r.palomar?.verification_url ?? r.preflight_url)
    assert.equal(e.links.proof, r.proof_url)
    assert.equal(e.links.lean, r.lean_url)
    assert.equal(e.links.source, r.source_url)
    assert.ok(e.links.lean.includes(r.commit))
    assert.ok(citations.includes(e.bibtex))
    const year = r.publication_date.slice(0, 4)
    assert.equal(e.citationKey, `nistal${year}${e.id.replaceAll('-', '')}`)
    assert.ok(e.bibtex.includes(`year = {${year}}`), e.id)
    assert.equal(e.versions.length, r.prior_versions.length)
    for (const [i, version] of e.versions.entries()) {
      const prior = r.prior_versions[i]
      assert.equal(version.commit, prior.commit)
      assert.deepEqual(version.theorems, prior.theorems)
      assert.equal(version.paper, prior.paper ?? null)
      for (const key of ['proof', 'lean']) {
        const path = [prior.commit, prior.project, prior[key]].filter(Boolean).join('/')
        assert.ok(version[key].endsWith('/' + path))
      }
    }
  }
})

test('one Barbados record retains the full family and the earlier finite proof', () => {
  const entry = byId.get('five-holed-clique-deletion')
  assert.equal(entry.track, 'catalogue')
  assert.equal(entry.verificationStatus, 'local_lean_checked')
  assert.equal(entry.registered, false)
  assert.equal(entry.featured, false)
  assert.equal(entry.date, '2027-01-01')
  assert.deepEqual(entry.theorems, ['Barbados.Family.exact_family'])
  assert.ok(entry.links.lean.endsWith(`/${entry.commit}/Proofs/BarbadosFamily.lean`))
  assert.ok(entry.links.proof.endsWith(`/${entry.commit}/results/${entry.id}/PROOF.md`))
  assert.equal(entry.versions.length, 1)
  const [finite] = entry.versions
  assert.deepEqual(finite.theorems, ['Barbados.counterexample', 'Barbados.problem8_false'])
  assert.equal(finite.commit, 'ac9fba97329970a701e054ce7f7f845463627fde')
  assert.ok(finite.source.endsWith(`/tree/${finite.commit}`))
  assert.ok(finite.lean.endsWith(`/${finite.commit}/Proofs/Barbados.lean`))
  assert.ok(finite.proof.endsWith(`/${finite.commit}/results/${entry.id}/PROOF.md`))
  assert.equal(entry.links.aixiv, 'https://aixiv.online/abs/2701.00085')
  assert.equal(entry.sources.length, 4)
  assert.match(entry.sources[0].url, /2024bbd\.pdf#page=2$/)
  assert.match(entry.editionNote, /21-vertex counterexample/)
  assert.match(entry.editionNote, /full theorem for every positive k/)
  assert.match(entry.statement, /Exactly k clique deletions/)
  assert.ok(entry.links.pdf && entry.links.tex)
})

test('feature selection excludes provisional, partial, historical and unregistered preprint records', () => {
  const selections = JSON.parse(read('docs/catalogue-seeds.json')).featured_problems.map(g => g.id)
  const featured = entries.filter(e => e.featured)
  assert.ok(featured.length)
  assert.deepEqual(entries.slice(0, featured.length), featured)
  assert.equal(new Set(featured.map(e => e.groupId)).size, featured.length)
  for (const e of featured) {
    assert.equal(e.track, 'catalogue')
    assert.ok(selections.includes(e.groupId))
    assert.ok(e.impactReason && e.links.pdf && e.links.proof && e.links.lean)
    assert.doesNotMatch(e.kind, /partial|progress|remains open/i)
  }
  assert.ok(!byId.get('frankl-bound-385').featured)
  assert.match(byId.get('frankl-bound-385').statement, /stronger family-wise/)
  assert.equal(byId.get('frankl-union-closed').track, 'archive')
  assert.equal(byId.get('clarisse-ii1-rank-two').registered, false)
  assert.equal(byId.get('inverse-z-rank-four').featured, false)
  assert.equal(byId.get('inverse-z-rank-four').registered, true)
  assert.equal(byId.get('hegarty-ognissanti-dilates').status, 'unavailable')
  for (const n of [...corpus.notebooks, ...corpus.notebookArchive.items]) {
    assert.ok(!byId.has(n.id), n.id)
    assert.ok(n.url.includes(`/${revision}/research/`))
  }
})

test('indexes every distinct released paper and companion once, including supplemental versions', () => {
  const files = readdirSync(new URL('papers/', root), { recursive: true })
    .filter(path => path.endsWith('.pdf') && byId.has(path.split('/')[0])).map(path => `papers/${path}`)
  const covered = new Set()
  const indexed = []
  for (const e of entries) {
    assert.equal(Boolean(e.links.pdf), Boolean(e.links.tex))
    if (e.links.pdf) {
      const path = `papers/${e.id}/paper.pdf`
      assert.equal(e.links.pdf, `/${path}?v=${sha256(path).slice(0, 16)}`)
      indexed.push(path)
    }
    for (const c of e.companions) {
      assert.equal(c.tex, c.pdf.replace(/\.pdf$/, '.tex'))
      indexed.push(c.pdf.split(`/blob/${revision}/`)[1])
    }
  }
  assert.equal(indexed.length, counts.papers + counts.companions)
  for (const file of indexed) {
    assert.ok(files.includes(file), file)
    assert.ok(existsSync(new URL(file.replace(/\.pdf$/, '.tex'), root)), file)
    assert.equal(readFileSync(new URL(file, root)).subarray(0, 5).toString(), '%PDF-', file)
    covered.add(sha256(file))
  }
  // Release mirrors include two byte-identical aliases. Counting by content
  // catches new companions without treating a different filename as new work.
  assert.equal(covered.size, indexed.length)
  // The self-contained LaTeX bundle also carries the original vector figure.
  // Only that exact published input can be outside the manuscript index.
  const slug = 'golden-quadrilateral-symplectic-periods'
  const chart = `papers/${slug}/charts.pdf`
  assert.ok(files.includes(chart))
  assert.match(read(`papers/${slug}/paper.tex`), /\\includegraphics(?:\[[^\]]*\])?\{charts\.pdf\}/)
  assert.equal(sha256(chart), sha256(`research/preprint-figures/${slug}/charts.pdf`))
  assert.ok(!covered.has(sha256(chart)))
  for (const file of files) {
    if (file !== chart) assert.ok(covered.has(sha256(file)), `Unindexed manuscript: ${file}`)
  }
})

test('reviewed preprints stay outside the formal list and match both published file hashes', () => {
  const preprints = entries.filter(e => e.track === 'preprint')
  const identifiers = new Map()
  assert.equal(preprints.length, counts.preprints)
  const overrides = 'website/data/preprints.json'
  if (existsSync(new URL(overrides, root))) {
    for (const [id, metadata] of Object.entries(JSON.parse(read(overrides)))) {
      if (metadata.status === 'hold') assert.notEqual(byId.get(id)?.track, 'preprint', id)
      else assert.ok(byId.get(id)?.links.pdf, `Review release receipts or set status to hold: ${id}`)
    }
  }
  for (const e of preprints) {
    if (e.links.aixiv) {
      const id = e.links.aixiv.replace(/v\d+$/, '')
      assert.ok(!identifiers.has(id), `Duplicate aiXiv record for ${identifiers.get(id)} and ${e.id}: ${id}`)
      identifiers.set(id, e.id)
    }
    const dir = `papers/${e.id}/`
    const notes = read(`${dir}README.md`)
    const manifest = (notes + (existsSync(new URL(`${dir}SHA256SUMS`, root)) ? read(`${dir}SHA256SUMS`) : '')).toLowerCase()
    for (const path of ['paper.pdf', 'paper.tex']) {
      assert.ok(manifest.includes(sha256(dir + path)), `Hash mismatch: ${dir}${path}`)
    }
    assert.equal(notes.split(/\r?\n/, 1)[0].trim(), `# ${e.title}`)
    assert.doesNotMatch(e.statement, /\]\(|\*\*|sha-256/i)
    assert.equal(e.registered, false)
    assert.equal(e.links.lean, null)
    assert.equal(e.links.registry, null)
    assert.equal(e.links.catalogue, null)
    assert.equal(e.theorems.length, 0)
    assert.ok(e.links.tex.includes(e.commit))
  }
})

test('links verification files in subdirectories to the released commit', () => {
  const paper = byId.get('perfect-graph-sandwich')
  assert.equal(paper.links.check, `https://github.com/n1stal/conjecture-lab/tree/${paper.commit}/papers/${paper.id}`)
})

test('an earlier aiXiv citation cannot become the release or replace its identifier', () => {
  const fixture = paperFixture('perfect-graph-sandwich')
  const earlier = 'https://aixiv.online/abs/2612.03491'
  const record = 'https://aixiv.online/abs/2612.13748'
  const notes = fixture.notes.replace(/\[aiXiv:[^\]]+\]\([^)]+\)/g, '') + `\n\n[Earlier work](${earlier})`
  const readWith = label => readPreprint({ ...fixture, notes: notes + label })
  assert.equal(readWith('').aixiv, null)
  const paper = readWith(` · [aiXiv:2612.13748](${record})`)
  assert.equal(paper.aixiv, record)
  assert.ok(paper.sources.some(s => s.url === earlier))
  assert.throws(() => readWith(` · [aiXiv:2612.13748](${earlier})`), /Conflicting aiXiv record/)
  assert.throws(() => readWith(` · [aiXiv preprint](${record}) · [aiXiv preprint](${earlier})`), /Conflicting aiXiv record/)
})

function paperFixture(id = 'symplectic-hexhouse-octagon') {
  const dir = `papers/${id}/`
  return {
    id, notes: read(`${dir}README.md`), tex: read(`${dir}paper.tex`),
    pdf: readFileSync(new URL(`${dir}paper.pdf`, root)),
    manifest: existsSync(new URL(`${dir}SHA256SUMS`, root)) ? read(`${dir}SHA256SUMS`) : '',
  }
}

test('discovers new papers from release receipts alone, with or without display metadata', () => {
  const fixture = { ...paperFixture(), id: 'a-new-paper' }
  const release = readPreprint(fixture)
  assert.equal(release.title, 'Periodic symplectic billiards in Hexhouses and special octagons')
  assert.equal(release.area, 'Dynamical systems')
  assert.equal(release.date, '2026-12-20')
  assert.match(release.statement, /nonsingular orbit/)
  assert.match(release.summary, /Conjectures 6\.1 and 6\.2/)
  assert.ok(release.sources.some(s => s.url === 'https://arxiv.org/abs/1912.09404'))
  const metadata = { area: 'Geometry', date: '2026-12-21', shortTitle: 'A new title', summary: 'A short description.' }
  assert.deepEqual(readPreprint({ ...fixture, metadata }), { ...release, ...metadata })
  // Markdown table, named bullets and a separate SHA256SUMS file.
  for (const id of ['derandomized-sunflowers', 'optimal-binary-hamming-words', 'distinct-hamming-distances']) {
    const released = readPreprint(paperFixture(id))
    assert.ok(released?.title && released?.statement, id)
  }
})

test('a proof-assistant disclaimer still requires independent AI review and the exact files', () => {
  const fixture = paperFixture('vancott-zhang-nine-ten')
  const release = readPreprint(fixture)
  assert.equal(release.area, 'Combinatorics')
  assert.match(release.statement, /does not classify all orderly nine-coin systems/)
  assert.equal(readPreprint({ ...fixture, notes: fixture.notes.replace('No formal proof-assistant verification or', 'No') }), null)
  assert.equal(readPreprint({ ...fixture, notes: fixture.notes.replace('independent AI reviewers', 'informal readers') }), null)
  assert.equal(readPreprint({ ...fixture, manifest: '' }), null)
})

test('a hold, incomplete release, failed review or missing exact receipt prevents publication', () => {
  const fixture = paperFixture()
  const { notes, tex, pdf } = fixture
  for (const patch of [
    { metadata: { status: 'hold' } }, { notes: '' }, { pdf: null }, { tex: null },
    { tex: tex + '\n' }, { pdf: pdf.subarray(0, -1) },
    { notes: notes.replaceAll('paper.pdf', 'old-paper.pdf') },
    { notes: notes.replaceAll('paper.tex', 'backup.tex') },
    { notes: notes.split('Exact release SHA-256')[0] },
    { notes: notes.replace('Independent AI review', 'Informal discussion') },
    { notes: notes.replace('Independent AI review', 'No independent AI review') },
    { notes: notes.replace('Independent AI review', 'Independent AI review has not passed. A check') },
    { notes: notes + '\n\nReview pending.' }, { notes: notes + '\n\nDraft.' },
    { notes: notes + '\n\nThe latest independent review failed.' },
    { notes: notes + '\n\nThe current edition is not yet reviewed.' },
    { notes: notes.replace(/\*\*Result\.\*\* .+/, '') },
    { notes: notes.split('**Verification.**')[0], metadata: { status: 'preprint' } },
    { notes: notes.replace('neither Lean-formalized nor human peer-reviewed', 'complete') },
    { manifest: '0'.repeat(64) + '  paper.tex' },
  ]) {
    assert.equal(readPreprint({ ...fixture, ...patch }), null, Object.keys(patch).join(', '))
  }
  assert.throws(() => readPreprint({ ...fixture, metadata: { status: 'registered' } }), /Invalid preprint status/)
  assert.throws(() => readPreprint({ ...fixture, metadata: { featured: true } }), /Invalid preprint field/)
  assert.throws(() => readPreprint({ ...fixture, metadata: { date: '2026-02-31' } }), /Invalid preprint date/)
})

test('preprint links use the supplied checkout SHA if history is unavailable', () => {
  const sha = '7890'.repeat(10)
  const snapshot = loadCorpus({ revision: sha })
  for (const e of snapshot.entries.filter(e => e.track === 'preprint')) {
    assert.equal(e.commit, sha)
    assert.ok(e.links.source.includes(sha))
    assert.ok(e.links.tex.includes(sha))
    assert.ok(e.bibtex.includes(sha))
  }
})

test('resolves immutable repository URLs against local Git objects when available', t => {
  // Pages builds use a shallow clone. Validate all available revisions without
  // fetching detached historical proof commits or relying on network access.
  const gitBatch = refs => execFileSync('git', ['cat-file', '--batch-check=%(objecttype)'], {
    cwd: root, encoding: 'utf8', env: { ...process.env, GIT_NO_LAZY_FETCH: '1' },
    input: refs.join('\n') + '\n',
  }).trimEnd().split('\n')
  const paths = new Set()
  const pattern = /https:\/\/github\.com\/n1stal\/conjecture-lab\/(?:blob|tree)\/([a-f0-9]{40})\/([^"#?\\}\s]+)/g
  for (const [, pin, path] of JSON.stringify(corpus).matchAll(pattern)) {
    paths.add(`${pin}:${decodeURIComponent(path)}`)
  }
  const commits = [...new Set([...paths].map(path => path.slice(0, 40)))]
  const types = gitBatch(commits)
  const available = new Set(commits.filter((_, n) => types[n] === 'commit'))
  const targets = [...paths].filter(path => available.has(path.slice(0, 40)))
  if (!targets.length) return t.skip('No matching Git revisions in this checkout')
  const results = gitBatch(targets)
  t.diagnostic(`${targets.length}/${paths.size} pinned paths available for local verification`)
  for (const [n, path] of targets.entries()) assert.match(results[n], /^(?:tree|blob)$/, path)
})
