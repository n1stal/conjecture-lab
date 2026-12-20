import { createHash } from 'node:crypto'
import contents from '../data/paper-contents.json' with { type: 'json' }

const suspect = /[\p{C}\uFFFD\\{}$]|\?\?|\b(?:qquad|texorpdfstring|numberline)\b/u

// The optional index is derived from one particular edition of each PDF.
// Suppress the whole record, including the page count, on any mismatch.
export function paperContents(id, pdfBytes, index = contents) {
  if (typeof id !== 'string' || !Object.hasOwn(index, id) || !(pdfBytes instanceof Uint8Array)) return null
  const record = index[id]
  if (!Number.isSafeInteger(record?.pages) || record.pages < 1 || !Array.isArray(record.sections)) return null
  if (record.sha256 !== createHash('sha256').update(pdfBytes).digest('hex')) return null

  let previous = 0
  for (const section of record.sections) {
    const { title, page } = section ?? {}
    if (!Number.isSafeInteger(page) || page < 1 || page > record.pages || page < previous) return null
    if (typeof title !== 'string' || !title || title !== title.trim() || suspect.test(title)) return null
    previous = page
  }
  return record
}
