#!/usr/bin/env python3
import pathlib,hashlib,json
root=pathlib.Path(__file__).parent
manifest=json.loads((root/'MANIFEST.json').read_text())
for rel,row in manifest['files'].items():
    data=(root/rel).read_bytes()
    assert len(data)==row['bytes'],(rel,'size')
    assert hashlib.sha256(data).hexdigest()==row['sha256'],(rel,'hash')
actual={str(p.relative_to(root)) for p in root.rglob('*') if p.is_file()}
assert actual==set(manifest['files'])|{'MANIFEST.json'},actual-set(manifest['files'])
print('verified',len(manifest['files']),'payload files')
