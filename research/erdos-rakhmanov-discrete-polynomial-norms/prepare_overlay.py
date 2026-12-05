"""Fresh official mathlib cache view. Do not copy or link any proof artifact scheduled for replay."""
import os,pathlib
w=pathlib.Path(__file__).resolve().parent
cache=pathlib.Path(os.environ['SS_PACKAGES']).resolve()/'mathlib/.lake/build/lib/lean/Mathlib'
assert cache.is_dir()
o=w/'objects';o.mkdir()
mods=[m.split('.')[1:] for m in (w/'MODULES.txt').read_text().splitlines() if m.startswith('Mathlib.')]
def project(dst,src,rows):
 dst.mkdir()
 for p in (src.iterdir() if src.is_dir() else []):
  if p.is_dir():
   sub=[r[1:] for r in rows if len(r)>1 and r[0]==p.name]
   if sub:project(dst/p.name,p,sub)
   else:(dst/p.name).symlink_to(p)
  elif not any(len(r)==1 and (p.name==r[0] or p.name.startswith(r[0]+'.')) for r in rows):
   (dst/p.name).symlink_to(p)
if mods:project(o/'Mathlib',cache,mods)
else:(o/'Mathlib').symlink_to(cache)
