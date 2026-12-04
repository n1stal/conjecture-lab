# Hereditary cross-intersection and strict EKR for signed sets
Source-only registry-format draft, not submitted to any registry and not
claimed to have passed its comparator. The unchanged original fourteen-module
legacy proof passed both staged and isolated fresh strict Lean verification.
The new module-system port modifies only module headers/import paths and adds
one raw declaration in independent Challenge/Solution modules. A strict replay
and comparator are required before this port is accepted as checked.

The actual legacy proof and paper credit the September 2026 resolution of
Chvatal's conjecture. No independent priority claim is made about already-known
weak signed EKR consequences.

To verify this port with pinned dependencies, use a fresh object directory:
  BORG_OBJECT_DIR=/tmp/borg-port-new LEAN_DEPS_PATH=... python3 replay.py
The Solution must pass strict Lean. The independent Challenge contains exactly
one intended placeholder and imports only Mathlib. With LeanExport, set the
same object/dependency paths and invoke compare.py; it compares the separately
exported raw declarations. No original proof file is imported by Challenge.
The port is intentionally private. LICENSE is the exact existing n1stal/conjecture-lab
Apache-2.0 license; cited third-party papers remain under their own licenses.
