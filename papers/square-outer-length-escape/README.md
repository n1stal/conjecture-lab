# Escaping islands for the outer length billiard on a square

Jaime Nistal · [aiXiv:2612.05554](https://aixiv.online/abs/2612.05554) · [PDF](paper.pdf) · [LaTeX](paper.tex)

An open positive-lower-density set of orbits escapes under the outer length billiard on a square at an explicit square-root rate, with bounded additive error. The construction persists for nearby rectangles. It answers [Edwards-Costa’s Question 5.2 and Conjecture 5.4](https://arxiv.org/abs/2510.11869). Separately, arbitrarily distant open disks cross the forward singular set and are visited only finitely often by any genuine orbit. This rules out the orbit-closure clause of Conjecture 5.3, not its dimension assertion.

The paper credits the limiting Fermi–Ulam accelerator of [de Simoi and Dolgopyat](https://arxiv.org/abs/1112.2400) and the [formalization’s itinerary correction and literal-set obstruction](https://github.com/google-deepmind/formal-papers-2025/tree/c35046c6f54f42487dcdc813a46d326f771723eb/arxiv/2510.11869). Those are distinct from the escape proof and orbit-closure obstruction. This paper is about the outer **length** billiard, not the ordinary outer billiard.

The companion scripts reproduce numerical branch and drift checks; neither is needed for the proofs. Run `python3 check-escape.py` with standard Python and `python3 check-nondensity.py` with `mpmath` available.

The arguments and text were developed by OpenAI models under Jaime Nistal’s direction and passed three independent AI review rounds across versions. These are not human peer review or formal verification.

- TeX SHA-256: `35737b99162844b8bbf0ae0b98f9f3e300b3351d4dafd92ca8728885facd82ea`
- PDF SHA-256: `a9fb22d0132b66c990b147b042ac6a7938083b9e42e9d2868aa88405784f112d`
