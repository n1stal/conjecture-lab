# A38 QSP Newton independent raw-statement registry port

This package preserves the full strict 13-module mathematical proof source
and changes only local module import prefixes and separate comparison
wrappers. The theorem's independently expanded raw type contains ordinary
Mathlib constants, local finite matrix recursion, real Chebyshev polynomials
and actual Fréchet derivatives. Neither the physical response nor the map
being differentiated is defined by a candidate proof constant in the
compared type. The compared statement requires a coefficient map that
synthesizes the actual complete physical response at every phase vector and
every signal angle, and requires that this map is unique. The checked original
construction provides that map; the wrapper's exact comparison remains
pending hosted verification.

For every ε>0, the exact target has even degree 2m, nonzero top coefficient,
uniform bound below both ε and 1 on [-1,1], unique first Newton update c/2,
physical saturation at θ=π/4, and an inconsistent second Newton linear
equation. The target is not the zero polynomial. There is no degree-dependent
scale premise, numerical tolerance, or surrogate model. This answers the
undamped Newton part of OQP A38; the separate fixed-point iteration, adaptive
globalization, sharp minimal degree, and exhaustive priority are outside scope.

The original exact 13-module proof and fresh isolated replay have passed
strict Lean, with standard axioms only. The independently expanded
Challenge contains exactly one intended comparison placeholder and no proof
module imports. The new wrapper has not been compiled or comparator-checked.
No object files included. Run strict hosted comparator before treating this
port as registration-ready.

Author: Jaime Nistal (n1stal), Conjecture Lab. Substantial AI-assisted research,
proof, formalization and independent checking by OpenAI Codex.
