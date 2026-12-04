module
public import WalshFinite
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Field

/-! Actual computational-basis Pauli entries and the bipartite Schmidt ket. -/
@[expose] public section
noncomputable section
namespace E27
open scoped BigOperators
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedTactic false

/-- The actual one-qubit Pauli matrix, labelled (a,b)=(0,0),(1,0),(1,1),(0,1)
for I,X,Y,Z respectively. -/
def pauliBit (a b:Bit):Matrix Bit Bit ℂ:=fun x y=>
  if x=y+a then (if a=1∧b=1 then Complex.I else 1)*(bitChar (b*y):ℂ) else 0

def pauliPhase {n}(a b:H n):ℂ:=Complex.I^((Finset.univ.filter (fun i=>a i=1∧b i=1)).card)

def pauli {n}(a b:H n):Matrix (H n) (H n) ℂ:=fun x y=>
  if x=y+a then pauliPhase a b*(char b y:ℂ) else 0

/-- The explicit shifted-diagonal expression is precisely the tensor
of actual one-qubit Pauli matrices. -/
theorem pauli_tensor {n}(a b x y:H n):pauli a b x y=∏i:Fin n,pauliBit (a i) (b i) (x i) (y i):=by
  classical
  by_cases h:x=y+a
  · have hi:∀i,x i=y i+a i:=fun i=>congrFun h i
    simp only[pauli,ite_eq_left h,pauliBit,hi,ite_true,Finset.prod_mul_distrib]
    have hp:(∏i:Fin n,if a i=1∧b i=1 then Complex.I else 1)=pauliPhase a b:=by
      unfold pauliPhase
      rw[←Finset.prod_filter]
      simp
    have hc: (∏i:Fin n,(bitChar (b i*y i):ℂ))=(char b y:ℂ):=by
      rw[char,dot,bitChar_sum]
      push_cast
      rfl
    rw[hp,hc]
  · rw[pauli,ite_eq_right h]
    have hex:∃i:Fin n,x i≠y i+a i:=by
      by_contra hn; apply h; funext i; by_contra hi; exact hn ⟨i,hi⟩
    obtain ⟨i,hi⟩:=hex
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp[pauliBit,hi]

lemma phase_norm {n}(a b:H n):‖pauliPhase a b‖=1:=by simp[pauliPhase,norm_pow]

def normSq {n}(f:H n→ℝ):ℝ:=∑x:H n,(f x)^2

def corrRaw {n}(f:H n→ℝ)(x:H n×H n):ℂ:=if x.1=x.2 then f x.1 else 0

def correlated {n}(f:H n→ℝ)(x:H n×H n):ℂ:=corrRaw f x/(Real.sqrt (normSq f):ℂ)

/-- The genuine matrix of P_ab tensor P_cd on the bipartite system. -/
def pauliPair {n}(a b c d:H n):Matrix (H n×H n) (H n×H n) ℂ:=fun x y=>
  pauli a b x.1 y.1*pauli c d x.2 y.2

def expectation {ι:Type*}[Fintype ι](P:Matrix ι ι ℂ)(ψ:ι→ℂ):ℂ:=
  ∑x:ι,star (ψ x)*(∑y:ι,P x y*ψ y)

def correlation {n}(f:H n→ℝ)(a b c d:H n):ℂ:=expectation (pauliPair a b c d) (correlated f)

lemma normSq_pos {n}(f:H n→ℝ)(h:∃x,f x≠0):0<normSq f:=by
  classical
  obtain ⟨x,hx⟩:=h
  exact (sq_pos_of_ne_zero hx).trans_le (Finset.single_le_sum (fun z _=>sq_nonneg (f z)) (Finset.mem_univ x))

theorem correlated_norm_one {n}(f:H n→ℝ)(hs:0<normSq f):
    ∑x:H n×H n,‖correlated f x‖^2=1:=by
  classical
  have hn:Real.sqrt (normSq f)≠0:=ne_of_gt (Real.sqrt_pos.2 hs)
  rw[Fintype.sum_prod_type]
  have he (x:H n):(∑y:H n, ‖correlated f (x,y)‖^2)=(f x)^2/normSq f:=by
    rw[Finset.sum_eq_single x]
    · simp[correlated,corrRaw,norm_div,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _),div_pow,sq_abs,Real.sq_sqrt hs.le]
    · intro y _ hy
      simp[correlated,corrRaw,Ne.symm hy]
    · simp
  simp_rw[he]
  rw[←Finset.sum_div]
  exact div_self hs.ne'

/-- The two local Pauli expectations collapse to the literal shared Walsh
correlation. In particular unequal flip labels vanish exactly. -/
lemma raw_expect {n}(f:H n→ℝ)(a b c d:H n):
    expectation (pauliPair a b c d) (corrRaw f)=
      if a=c then pauliPhase a b*pauliPhase c d*(walshAF f a (b+d):ℂ) else 0:=by
  classical
  have hcollapse:expectation (pauliPair a b c d) (corrRaw f)=
      ∑ y:H n,∑ x:H n,(f x:ℂ)*(f y:ℂ)*pauli a b x y*pauli c d x y:=by
    unfold expectation
    rw[Fintype.sum_prod_type]
    have he (x:H n):(∑z:H n,star (corrRaw f (x,z)) *
      ∑y:H n×H n,pauliPair a b c d (x,z) y*corrRaw f y)=
      (f x:ℂ)*∑y:H n,pauli a b x y*pauli c d x y*(f y:ℂ):=by
      rw[Finset.sum_eq_single x]
      · simp only[corrRaw,ite_true,Complex.star_def,Complex.conj_ofReal]
        congr 1
        rw[Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro y _
        rw[Finset.sum_eq_single y]
        · simp[pauliPair,corrRaw]
        · intro z _ hz; simp[corrRaw,Ne.symm hz]
        · simp
      · intro z _ hz; simp[corrRaw,Ne.symm hz]
      · simp
    simp_rw[he,Finset.mul_sum]
    rw[Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw[hcollapse]
  by_cases h:a=c
  · subst c
    rw[ite_eq_left rfl]
    have he (y:H n):(∑x:H n,(f x:ℂ)*(f y:ℂ)*pauli a b x y*pauli a d x y)=
        pauliPhase a b*pauliPhase a d*(f y:ℂ)*(f (y+a):ℂ)*(char (b+d) y:ℂ):=by
      rw[Finset.sum_eq_single (y+a)]
      · simp[pauli,char_add_left]; ring
      · intro x _ hx; simp[pauli,hx]
      · simp
    simp_rw[he]
    unfold walshAF
    push_cast
    rw[Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    ring
  · rw[ite_eq_right h]
    apply Finset.sum_eq_zero
    intro y _
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx:x=y+a
    · have hy:x≠y+c:=by
        intro he
        exact h (add_left_cancel (hx.symm.trans he))
      simp[pauli,hy]
    · simp[pauli,hx]

lemma correlated_expect_scale {n}(f:H n→ℝ)(hs:0<normSq f)(a b c d:H n):
    correlation f a b c d=expectation (pauliPair a b c d) (corrRaw f)/(normSq f:ℂ):=by
  classical
  have hn:(Real.sqrt (normSq f):ℂ)≠0:=by exact_mod_cast (Real.sqrt_pos.2 hs).ne'
  unfold correlation expectation correlated
  simp only[star_div₀,Complex.star_def,Complex.conj_ofReal,←mul_div_assoc,←Finset.sum_div]
  have hh:(Real.sqrt (normSq f):ℂ)*(Real.sqrt (normSq f):ℂ)=(normSq f:ℂ):=by
    rw[←pow_two,←Complex.ofReal_pow,Real.sq_sqrt hs.le]
  rw[←hh]
  simp only[Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  field_simp

/-- The physically normalized correlation magnitude (not a proxy moment). -/
theorem correlation_abs {n}(f:H n→ℝ)(hs:0<normSq f)(a b c d:H n):
    ‖correlation f a b c d‖=if a=c then |walshAF f a (b+d)|/normSq f else 0:=by
  rw[correlated_expect_scale f hs,raw_expect]
  by_cases h:a=c
  · simp[h,norm_div,norm_mul,phase_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  · simp[h]

/-- Tensor-product label permutations of the actual normalized ket. -/
theorem correlated_permute {n}(f:H n→ℝ)(p:Equiv.Perm (H n))(x:H n×H n):
    correlated (f∘p) x=correlated f (p x.1,p x.2):=by
  have he:normSq (f∘p)=normSq f:=Equiv.sum_comp p (fun x=>f x^2)
  simp[correlated,corrRaw,he,p.apply_eq_iff_eq]

#print axioms pauli_tensor
#print axioms correlated_norm_one
#print axioms correlation_abs
#print axioms correlated_permute
end E27
end
