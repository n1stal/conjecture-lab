// These six articles have separate proof packages rather than catalogue
// records. Preserve each version, and never infer registration from a checker.
export const archive = {
  'eb-pauli-magic': {
    title: 'Entanglement breaking need not erase multiqubit magic',
    shortTitle: 'A Pauli channel that produces magic',
    summary: 'A seven-qubit Pauli channel breaks entanglement yet produces a state outside the convex hull of pure stabilizer states.',
    statement: 'An explicit seven-qubit channel has a separable normalized Choi state and a non-stabilizer output, refuting Kitzinger–Eisert–Kunjwal Conjecture 4. The construction leaves the minimum number of qubits open.',
    verification: 'The release records a clean Lean replay of all 20 modules using only standard axioms. The manuscript is separate from the formal catalogue.',
    project: 'eb-pauli-magic', lean: 'lean/Solution.lean', proof: 'PROOF.md', check: 'VERIFICATION.md',
    theorems: ['EBMagic.explicit_eb_pauli_counterexample', 'EBMagic.eb_pauli_counterexample'],
    sources: [{ title: 'Kitzinger–Eisert–Kunjwal, Conjecture 4', url: 'https://arxiv.org/html/2611.34872v1' }],
  },
  'schmidt-k-strict-purity-ball': {
    title: 'Purity balls of bounded absolute Schmidt number (version 3)',
    shortTitle: 'A strict Schmidt-number purity bound',
    summary: 'A dimension-independent improvement is possible for every Schmidt rank bound k ≥ 2.',
    statement: 'For each k ≥ 2 there is εₖ > 0, independent of both local dimensions, such that purity at most 1/(D − k − εₖ) guarantees Schmidt number at most k after every global unitary, for total dimension D > k + εₖ. Optimality and the general absolute-PPT question remain open.',
    verification: 'The release reports a strict Lean replay of all 157 mathematical modules and the endpoint using the three standard axioms. The proof package is pinned separately from the article.',
    project: 'schmidt-k-strict-purity-ball',
    // The local PROOF.md describes version 2. Use the version 3 release record instead.
    leanUrl: 'https://github.com/n1stal/conjecture-lab/blob/b3e48578ff589c595753f766079db1802249f846/PalomarPackages/SchmidtKPurityBall/Solution.lean',
    theorems: ['SchmidtCollar.strict_schmidt_radius', 'SchmidtCollar.strict_absolute_schmidt_purity'],
  },
  'ppt-ball-contact': {
    title: 'Closest positive-partial-transpose entanglement to the maximally mixed state',
    shortTitle: 'How close can PPT entanglement get?',
    summary: 'For both local dimensions at least three, the sharp purity infimum for ordinary PPT entangled states is 1/(D − 1).',
    statement: 'For complex bipartite systems with m, n ≥ 3 and D = mn, ordinary PPT entangled states have purity infimum 1/(D − 1) and Hilbert–Schmidt distance infimum 1/√(D(D − 1)) from the maximally mixed state. Neither infimum is attained. The qubit case and the absolute-PPT problem are outside this result.',
    verification: 'The release marks this artifact as under audit. Its Lean files, written argument, prior-work acknowledgements and replay instructions are available separately from the formal catalogue.',
    project: 'ppt-ball-contact-complete', lean: 'MetricContact.lean', proof: 'PROOF-NOTES.md',
    theorems: ['PPTBoundary.closest_ordinary_PPT_entangled_HS_locus'],
  },
  'schmidt-k-purity-ball': {
    title: 'Purity balls of bounded absolute Schmidt number (version 2)',
    shortTitle: 'Absolute Schmidt number in every rank',
    summary: 'The second edition extends the purity bound to every k ≥ 1. Version 3 strengthens the result for k ≥ 2.',
    statement: 'For a finite complex bipartite system of total dimension D > k, purity at most 1/(D − k) guarantees Schmidt number at most k after every global unitary. This sufficient condition includes the classical Gurvits–Barnum result for k = 1.',
    verification: 'The release records a strict Lean verification and a separate AI mathematical audit. Version 3 gives an improved sufficient condition for k ≥ 2.',
    project: 'schmidt-k-purity-ball-v2', lean: 'SNkComplete.lean', proof: 'PROOF.md', earlier: true,
    theorems: ['SchmidtK.schmidtK_frobenius_radius', 'SchmidtK.absolute_schmidtK_purity_ball'],
  },
  'schmidt-two-purity-ball': {
    title: 'A purity ball of absolute Schmidt number two (version 1)',
    shortTitle: 'Absolute Schmidt number two',
    summary: 'The first edition gives a purity threshold for Schmidt number two. Later editions cover every rank and strengthen the bound.',
    statement: 'In finite bipartite dimensions with D > 2, a trace-one density operator of purity at most 1/(D − 2) has Schmidt number at most two under every global unitary conjugation. This is a sufficient condition.',
    verification: 'The release records five new Lean modules and terminal declarations using only the standard axioms. The credited Gurvits–Barnum result supplies the radius-one input.',
    project: 'schmidt-two-purity-ball', lean: 'SN2Complete.lean', check: 'REPLAY-RECEIPT.md', earlier: true,
    theorems: ['SchmidtTwo.schmidtTwo_frobenius_radius_two', 'SchmidtTwo.absolute_schmidtTwo_purity_ball'],
  },
  'frankl-union-closed': {
    title: 'A universal abundance bound of 0.38318 for union-closed families',
    shortTitle: 'An earlier bound for Frankl’s conjecture',
    summary: 'The original 0.38318 frequency bound was superseded. The full half-frequency conjecture remains open.',
    statement: 'Every finite union-closed family of finite sets containing at least one nonempty set has some element in strictly more than 19159/50000 of its members. A subsequent paper improved the bound to 0.385000001, itself later surpassed.',
    verification: 'The original Lean source archive, exact replay instructions and audit of the endpoint are preserved. This version has been superseded.',
    area: 'Combinatorics', project: 'frankl-bound-38318', lean: 'frankl-formal-38318-final-20261203.tar.gz', earlier: true,
    theorems: ['FranklEntropy.Packed38318.union_closed_frequency_gt_38318'],
  },
}

export const companions = {
  'nonlocality-finiteness-dichotomy': [
    ['Exact finite simulation of permutation boxes', 'crossed-affine-permutation/paper'],
    ['Exact common-order simulation of permutation boxes', 'monodromy-common-order/paper'],
    ['Interconversion of nonlocal boxes, expanded version', 'common-fixed-order/expanded-v2/paper'],
    ['Interconversion in a common definite causal order', 'common-fixed-order/paper'],
    ['Optimal error-free modular-box conversion', 'optimal-modular-cost/paper'],
  ],
  'frederickson-yepremyan-generic-relations': [
    ['An elementary square-root bound for prescribed generic relations over finite fields', 'prescribed-relations'],
  ],
}

// Pinned release commits make the archive reproducible even in a shallow checkout.
export const releases = {
  'eb-pauli-magic': ['2026-12-03', 'bdc25fbf863c45999e93bc8f60742e3e48ea51e5'],
  'schmidt-k-strict-purity-ball': ['2026-12-03', 'db4d810fd1500a167cf0fae66e3bda9890501f71'],
  'ppt-ball-contact': ['2026-12-03', 'aa7f93d4f0d053350dc349cab702236e5ca40d74'],
  'schmidt-k-purity-ball': ['2026-12-03', '35b226a73e705aef7305faefce6d48c77bf554b5'],
  'schmidt-two-purity-ball': ['2026-12-03', 'fdfad65fe8342f3928292ddf3e0946b29663356c'],
  'frankl-union-closed': ['2026-12-03', 'ec259d05ae6eee551cad9417d4f367c283b71b60'],
}

// Some release notes put the references in the manuscript bibliography only.
// Include the relevant background here as well as linking the complete paper.
const ballReferences = [
  { title: 'Gurvits and Barnum on the largest separable balls', url: 'https://arxiv.org/abs/quant-ph/0204159' },
  { title: 'Mallick, Mukherjee, Ganguly and Majumdar on absolute Schmidt number, §VI', url: 'https://arxiv.org/abs/2604.02439' },
  { title: 'Clarisse on Schmidt balls around the identity', url: 'https://arxiv.org/abs/quant-ph/0512012' },
]
const entropyReferences = [
  { title: 'Bolotin and Treschev, The anti-integrable limit', url: 'https://doi.org/10.1070/RM2015v070n06ABEH004972' },
  { title: 'Genin on hyperbolic outer billiards', url: 'https://doi.org/10.1088/0951-7715/19/6/010' },
]
export const bibliography = {
  'quadratic-zero-entropy': entropyReferences,
  'infinite-entropy-outer-billiards': entropyReferences,
  'outer-symplectic-growth': [
    { title: 'Albers, Chavez Caliz and Tabachnikov, Outer symplectic billiard map at infinity', url: 'https://arxiv.org/abs/2508.15142' },
    { title: 'Dolgopyat on piecewise smooth perturbations of integrable systems', url: 'https://math.umd.edu/~dolgop/PWSmoothrev.pdf' },
  ],
  'schmidt-k-strict-purity-ball': ballReferences,
  'schmidt-k-purity-ball': ballReferences,
  'schmidt-two-purity-ball': ballReferences,
  'ppt-ball-contact': [
    { title: 'Gurvits and Barnum on the largest separable balls', url: 'https://doi.org/10.1103/PhysRevA.66.062311' },
    { title: 'Bandyopadhyay and Roychowdhury on maximally disordered distillable states', url: 'https://doi.org/10.1103/PhysRevA.69.040302' },
    { title: 'Miller and Olkiewicz on positive maps, equations 3.28 and 3.31', url: 'https://arxiv.org/abs/1412.7469' },
  ],
  'frankl-union-closed': [
    { title: 'Gilmer on a constant lower bound for union-closed sets', url: 'https://arxiv.org/abs/2211.09055' },
    { title: 'Sawin on an improved lower bound', url: 'https://arxiv.org/abs/2211.11504' },
    { title: 'Alweiss, Huang and Sellke on the union-closed sets conjecture', url: 'https://arxiv.org/abs/2211.11731' },
  ],
}
