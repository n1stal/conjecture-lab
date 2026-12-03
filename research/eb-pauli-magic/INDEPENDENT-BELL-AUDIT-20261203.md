# Independent mathematical audit (2026-12-03)

**Verdict: PASS on the exact conjecture counterexample.** Scope is a genuine entanglement-breaking Pauli channel on seven qubits with a physical output outside the convex hull of stabilizer states. This is not merely a PPT example or a nonphysical surrogate. This audit does not itself claim historical priority or verify the separate Lean development.

Files independently checked:
- PROOF.md SHA-256 1eec75d6afc501db34d0f43f010267e4a7f8ebc2d9e367909a6b4149d5ac7c4a.
- exact_counterexample.py SHA-256 a965df48372604690b7b9b45ac3c37e25aa828a13ef718c703d5af5ddb9becbc.

## Exact source
Kitzinger–Eisert–Kunjwal, arXiv:2611.34872v1, explicitly defines Pauli mixtures and the convex hull of outputs of entanglement-breaking Pauli channels. Conjecture 4 states equality of that output hull with STAB_n. An individual EB output outside STAB_7 refutes the universal equality. The source's prior inclusion of PPT-Pauli outputs in its bound-magic set can be invoked as prior work; this audit is not an independent nondistillability proof.

## Physical EB Pauli channel
Let G=F_2^n, d=2^n, chi(z,i)=(-1)^(z dot i), and real normalized psi=u/sqrt(S). For P_xz=X_x Z_z set Q_xz=P_xz psi psi^* P_xz^*. Its entries are chi(z,i+j) psi_(i+x) psi_(j+x). Summing z kills every offdiagonal; summing x makes each diagonal 1. Thus sum Q=dI and N(rho)=sum Tr(Q rho)Q/d is exactly the normalized measure/prepare channel. It is trace preserving, completely positive, and entanglement breaking (including arbitrary ancillas).

Expanding the trace and summing z gives N(rho)_ij=sum_a rho_(i+a,j+a) sum_v f_a(v) f_a(v+i+j), where f_a(v)=psi_v psi_(v+a). Walsh orthogonality gives the inner autocorrelation equal to sum_b chi(b,i+j)(sum_v chi(b,v)f_a(v))^2/d. This is exactly the Pauli-mixture action of nonnegative weights p_ab. Parseval gives sum_ab p_ab=sum_av f_a(v)^2=1. This checks the actual channel, not just the Choi of a candidate. Hermitian-Pauli phase choices are immaterial to conjugation.

## Witness on every pure stabilizer
For e=|0>, f=|+>^n, W=ee^*+ff^*−c(ef^*+fe^*), c=3/(2sqrt(2)). A stabilizer projector has entries Gaussian integers divided by d from its signed Hermitian-Pauli group sum. Its overlaps a=|<e|s>|^2 and b=|<f|s>|^2 each either vanish or equal 2^r/d: only diagonal pure-Z or pure-X intersections survive, and their eigenvalue signs sum either zero or the full intersection size. If both nonzero and unequal, their ratio at least two (after swapping) yields a+b >= (3/sqrt(2))sqrt(ab), hence Tr(W|s><s|)>=0. A zero overlap is immediate.

If a=b>0, g=<e|s><s|f>=(M+iN)/(d sqrt(d)), M,N integers. Then M^2+N^2=2^(n+2r). For odd n, repeated mod-four descent reduces this to M'^2+N'^2=2, so |Re g|=a/sqrt(2). Consequently 2c Re g <=3a/2<2a. This proves witness positivity over all pure stabilizers and their convex hull, without enumeration.

## Exact negative output
For n=7,d=128,t=1/sqrt(d)=sqrt(2)/16, input phi=(e+f)/sqrt(2(1+t)). The prepared orbit state's e/f amplitudes are A/sqrt(S),tB/sqrt(S), where A=chi(x,z)u_x, B=h_z ordinary Walsh transform. Outcome probability=(A+tB)^2/[2d(1+t)S]; witness expectation=(dA^2+B^2−24AB)/(dS). With E=dA^2+B^2,F=AB, (A+tB)^2=(E+16sqrt(2)F)/d. Overall expectation numerator R+sqrt(2)T over 2d^3(1+t)S^2, with R=sum E(E−24F), T=16 sum F(E−24F). Independent expansion uses sum E^2=d^3 U4+2d^2 S^2+d H4, sum EF=d^2 U4+H4, sum F^2=dS^2, where U4=sum u^4, H4=sum h^4; both direct and compressed arithmetic agree.

Replayed exact standard-library certificate (UTC 14:26) with output:

    PASS exact integer certificate; S, A4, B4: 10028 887384 14593487872
    M = 143887/546526
    Direct witness numerator R,T: 6324944052224 -4476645457920 2T²−R²: 75791848067779342106624

R>0, T<0, 2T^2>R^2 prove strict negativity with no floating-point premise.

## Attribution caution
The impossibility of a jointly real flat orbit seed at odd n by itself excludes that specific real-seed orbit construction, not every possible measure/prepare decomposition of a given Fano channel. If discussing the source's non-EB example, give its independent justification or restrict the new mechanism's flatness obstruction to its exact scope. This is nonblocking and does not affect any step of the new counterexample.
