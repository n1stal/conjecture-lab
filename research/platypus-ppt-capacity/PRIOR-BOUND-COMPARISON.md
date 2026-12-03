# Exact comparison with the prior transpose upper bound

3 December 2026 UTC. Companion mathematical note to the sealed audited
all-profile manuscript SHA 7ca09d0205566c42d1fe4339a4c30773d50efd0d0da5c08be8287153edc8cf4c.
Not an independent full unassisted-capacity result and not a Lean claim yet.

Wu, Zhao and Ma, *Superadditivity of quantum capacity in simple channels*,
arXiv:2505.24661, Phys. Rev. A 112, 032615 (2025),
https://doi.org/10.1103/14j4-6tfc (see https://arxiv.org/pdf/2505.24661),
study the very same generalized O_mu channel as Leditzky et al.'s Eq.30.
Theorem 1 / Eq.(6) and its Appendix proof give the upper bound
log_2(1+sqrt(q_max)) via a transpose diamond-norm SDP certificate.
They obtain other ordinary classical/private capacities and superadditivity
criteria, but no completely PPT-preserving-assisted capacity formula.
Their numerical spectral refinement elsewhere concerns complementary-output
entropy in superadditivity comparisons, not an exact general assisted rate.

Our exact all-profile PPT-assisted value R (natural log units) satisfies
**R <= ln(1+sqrt(q_max)), with equality if and only if the probability
vector is uniform on its positive support.** In particular the new R
strictly improves the simple 2025 upper bound on the ordinary capacity
for every nonuniform support profile. This should not be presented as a
solution of unassisted Q, nor a claim to beat every other possible bound.

Proof. Remove zero entries by the exact support simulation in the main
manuscript. At the root let T=sum_i(q_i-lambda)_+, x=lambda/T>0,
M=max_i q_i, and r_i=q_i/min(q_i,lambda)=max(1,q_i/lambda)>0.
Then
  ln(1+x)=sum_i q_i ln r_i
          <= ln(sum_i q_i r_i)
          = ln(1+sum_{q_i>lambda} q_i(q_i-lambda)/lambda)
          <= ln(1+M*T/lambda)=ln(1+M/x).
The first inequality is weighted Jensen for log; the second uses
q_i<=M and q_i-lambda>0 on active labels. Consequently x²<=M.
If q is nonuniform on its positive support then the r_i are not all
equal: at least one active label exists because T>0; if any positive
label is inactive its ratio is 1, whereas active ratios exceed 1; if
all labels are active their unequal q_i give unequal ratios. Strict
concavity of log therefore makes the first inequality strict, giving
x<sqrt(M) and the claimed strict rate gap. For uniform q on m labels,
all ratios equal and the root reduces to x=1/sqrt(m), so equality holds.

In fact the prior transpose-diamond upper is exact as a norm:
  ||T O_q||_diamond = 1+sqrt(M).
The upper is Wu et al.'s explicit SDP certificate above. For the lower,
choose i with q_i=M and the normalized locally prepared entangled
input chi=(|ff>+|ii>)/sqrt(2). Its output has trace 1, diagonal cross
weights q_j/2 at |fj> and 1/2 at |if>; the only off-diagonal term is
sqrt(M)/2 between |fi> and |if>. Its partial transpose consists of
the same nonnegative diagonal block plus an orthogonal 2x2 block
on |ff>,|ii> with off-diagonal sqrt(M)/2 and zeros on its diagonal.
Thus the trace norm equals 1+sqrt(M), giving equality in the
diamond norm. This is an elementary accompanying observation, not a
new priority claim for the prior upper bound.

Adjacent literature follows the same distinctions:
- Smith–Wu, arXiv:2409.03927v3 §V Eq.(77),
  https://arxiv.org/html/2409.03927v3, analyzes a two-parameter qutrit
  extension with a third flag-output component, and unassisted additivity
  in specified boundary cases. Their analysis does not give the
  all-positive-profile adaptive PPT rate.
- Wang–Duan, arXiv:1606.09421v3 Proposition 3, Eq.(7)–(10),
  PRL119 180506 (2017), already gives the exact uniform two-branch
  qutrit antisymmetric state's PPT distillation rate, which directly
  combines with Leditzky et al.'s upper bound for the symmetric m=2
  channel. This prior case is explicitly credited.
- Lami, arXiv:2610.12454v1, https://arxiv.org/abs/2610.12454,
  gives a regularized general PPT-distillable-entanglement formula,
  exact one-shot isotropic map ingredients and examples showing the
  regularized Rains bound can be strictly loose. It gives no explicit
  platypus all-profile adaptive-channel rate located.
- Barber–Pirandola, arXiv:2610.26783v2,
  https://arxiv.org/abs/2610.26783, determines exact PPT-assisted
  capacities of bosonic thermal loss/amplification/additive-noise
  channels. These are distinct infinite-dimensional families, not
  this finite-dimensional flag-swap family.

Targeted primary search does not certify exhaustive novelty. No
author correspondence or external publishing action.
