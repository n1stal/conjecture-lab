"""Adversarial tests for the offline manuscript index."""
import hashlib
from pathlib import Path
import unittest

import extract_paper_contents as e

checkout = Path(__file__).resolve().parents[1]

class IndexTests(unittest.TestCase):
    def setUp(self):
        self.raw = (checkout / 'papers/duffus-sands-1999/paper.pdf').read_bytes()
        self.sha = hashlib.sha256(self.raw).hexdigest()
        self.doc = e.pdf.open(stream=self.raw, filetype='pdf')
        self.addCleanup(self.doc.close)
        self.names = self.doc.resolve_names()
        self.item = next(item for item in self.doc.get_toc(simple=False)
                         if item[-1].get('nameddest') == 'section.2')

    def check(self, action=None, names=None, title=None, page=None):
        level, original, physical, dest = self.item
        bookmark = (level, original if title is None else title, physical if page is None else page,
                    dest if action is None else action)
        return e.check_bookmark(self.doc, self.names if names is None else names, bookmark, self.sha)

    def test_exact_edition(self):
        section, proof = self.check()
        self.assertEqual(section, {'page': 2, 'title': 'Order-ideal counts'})
        self.assertEqual(proof['destination'], 'section.2')

    def test_invalid_page_and_unresolved_actions(self):
        for page in [0, -1, 1, self.doc.page_count + 1, 2.0]:
            with self.assertRaises(e.Skip): self.check(page=page)
        for override in [{'kind':e.pdf.LINK_URI}, {'nameddest':None}, {'nameddest':'section.fiction'},
                         {'page':0}, {'to':None}, {'to':(0,0)}]:
            with self.assertRaises(e.Skip): self.check(action={**self.item[-1], **override})
        with self.assertRaises(e.Skip): self.check(names={})

    def test_jointly_displaced_physical_page(self):
        bad = {**self.names['section.2'], 'page':0}
        with self.assertRaisesRegex(e.Skip,'matching heading'):
            self.check(action={**self.item[-1], 'page':0}, page=1, names={'section.2':bad})

    def test_jointly_displaced_point(self):
        bad = {**self.names['section.2'], 'to':(70, 50)}
        with self.assertRaisesRegex(e.Skip,'matching heading'):
            self.check(action={**self.item[-1], 'to':(70, 50)}, names={'section.2':bad})

    def test_unmatched_and_unresolved_titles(self):
        for title in ['Order-idealcounts','Order ideal counts','??',r'\ref{foo}',r'$x$', 'bad�', 'qquad', 't\t', ' ']:
            with self.assertRaises(e.Skip): self.check(title=title)

    def test_unknown_edition_cannot_reuse_math_repair(self):
        path=checkout / 'papers/baxter-four-questions/paper.pdf'
        with e.pdf.open(path) as doc:
            item=next(i for i in doc.get_toc(simple=False) if i[-1].get('nameddest')=='section.2')
            label,_=e.check_bookmark(doc,doc.resolve_names(),item,e.BAXTER)
            self.assertIn('L²',label['title'])
            with self.assertRaises(e.Skip): e.check_bookmark(doc,doc.resolve_names(),item,'0'*64)

    def test_rejects_noncanonical_links(self):
        for links in [{'../x':'/papers/../x/paper.pdf'}, {'id':'/papers/id/companion.pdf'}, {}]:
            with self.assertRaises(ValueError): e.make_index(checkout,links)

    def test_versioned_links_require_the_published_pdf(self):
        slug = 'duffus-sands-1999'
        path = f'/papers/{slug}/paper.pdf'
        url = f'{path}?v={self.sha[:16]}'
        records, _ = e.make_index(checkout, {slug: url})
        self.assertEqual(records[slug]['sha256'], self.sha)
        for bad in [path+'?v=0000000000000000', url+'#page=1', url+'&v=2',
                    path+'?download=1', path+'?', None]:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                e.make_index(checkout, {slug: bad})

    def test_no_inferred_sections(self):
        slug='hare-sidorov-pisot'
        result,audit=e.make_index(checkout,{slug:f'/papers/{slug}/paper.pdf'})
        self.assertEqual(result[slug]['sections'],[])
        self.assertGreater(result[slug]['pages'],0)
        self.assertEqual(audit['no_outline'],[slug])

if __name__ == "__main__":
    unittest.main()
