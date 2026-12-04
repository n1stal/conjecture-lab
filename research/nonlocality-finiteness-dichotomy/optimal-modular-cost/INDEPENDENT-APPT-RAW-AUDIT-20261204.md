# Independent raw mathematical and source audit

Astra 6.2 Max APPT worker, 4 December 2026, no duplicate compilation.
Audited strict OptimalLaw.lean SHA
3c73a5f4a17e528a7753846274e831316fa5a2f165187d29b95bd83d2571c84b
and mathematical paper.tex SHA
f9d4c55e29f420437686b8b209f182fb6ae871cb799901594dff08516c971c42.
The final TeX differs only by formatting the verification endpoint names
on their own lines and replacing the slashed phrase "label/input/output";
no mathematical text, theorem, algorithm or claim changed.

PASS. Script.ask chooses label/input before the one local answer; the
continuation reads only that answer, and the local stage arithmetic never
consults the tape other than via actual execution. TraceOK covers precisely
the prefix labels except the pending one, no repeated labels, actual flip.
The full machineRun_good and terminal_from_accept prove exact stopping;
residual disjointness and accepted-prefix-free rule out an earlier/later
terminal. machineRun_congr guarantees unused tape values irrelevant.
Bob queries ascending with fixed y and first accepted prefix;
raw_terminal_unique uses common-label parity and prefix-free acceptance to
force equal depths. The resource product correctly uses the union range
max and per-label 1/2 factors for compatible branches. The physical joint
can equivalently be generated from independent Bob bits with fixed input
y followed by Alice's locally causal transformed bits, so no circular
dependency. The counted output law and mean follow from exact labels and
positive finite-prefix telescoping. Ordinary-seed lower uses arbitrary
probability measure and per-cell nonnegative integral to force AE perfect
support, then cyclic uniformity; hMarg/hCost are the actual fair-bit/tail
projection, transparently proved mathematically rather than a pretend
universal infinite transcript formalization. Pointwise input lower
OptimalSeedInput exact.

The d=5 output-dependent three-box illustration is correct. At x=1,
label0 is read; if alpha0=0 rank0 queries label1, if alpha0=1 the last
rank color1 join delays label1 and retains a pending pair at depth2.
Then label2 is queried before label1. At depth3 cut3, any residual
pending label can be filled with input0, all prior inputs0 on residual,
and accepted matching stays inside suffix. Both flags therefore succeed
on exactly the five of eight words. E5=18/5; E3=8/3 prior.

The primary-source credit is accurate: Knuth–Yao uniform-sampling
optimum and Lumbroso Eq (3) supply classical formula; Bodor–Kálmán–
Koniorczyk arXiv:2201.09554v2 §IV explicitly asks common-order and
output-dependent-order questions and gives prior crossed modular
interconversion. No absolute priority, no quantum-realizability,
no arbitrary fixed-order impossibility beyond the separately proven
criterion, no unproved general protocol semantics claimed.

No additional compiler or external submission used by auditor.
