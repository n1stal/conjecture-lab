"""Prepare a fresh public-mathlib cache view only. Refuses to touch an existing object tree."""
import os,pathlib
w=pathlib.Path(__file__).resolve().parent
p=pathlib.Path(os.environ['SS_PACKAGES']).resolve()
root=p/'mathlib/.lake/build/lib/lean/Mathlib'
assert root.is_dir()
obj=w/'objects'
obj.mkdir()
for f in root.rglob('*'):
 t=obj/'Mathlib'/f.relative_to(root)
 if f.is_dir(): t.mkdir(parents=True,exist_ok=True)
 else:t.symlink_to(f)
