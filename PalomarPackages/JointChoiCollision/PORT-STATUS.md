# V4 source-only canonical raw model and extensional bridges

Hosted v3 source build succeeded, but Comparator rejected a structural comparison
at C19.rawState (run 47240761269). The earlier rawState source was identical
textual code elaborated under different import contexts. V4 avoids that
structural ambiguity by independently elaborating all the literal physical
definitions in exactly the same import context and exposed namespace
C19.Registry, in two byte-identical source prefixes: Challenge.lean and
RegistryModel.lean. Challenge imports ONLY allowlisted Mathlib; no project
helper import and no proof import. Solution imports RegistryModel plus unchanged
Proven.lean, using explicit equality/extensional bridges to the original
physical definitions and original endpoint statement. Same all-h scope, all
conjuncts, no spectral stand-in or changed physical law. The named proposition
Registry.JointPhysicalCollision is fully exposed and its literal existential
body is byte-identical to the earlier independently strict theorem.

The V4 wrapper has not been compiled or structurally compared yet. Hosted
preflight remains essential. The independently fresh 23/23 underlying
proof files are byte-for-byte preserved. Only new canonical statement source,
bridge wrapper, project root/module list, and status/manifest are changed.
