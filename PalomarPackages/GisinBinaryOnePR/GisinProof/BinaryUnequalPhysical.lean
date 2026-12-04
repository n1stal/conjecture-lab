module
public import GisinProof.BinaryDiagonalKet
public import GisinProof.BinaryBlockGrid
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section

open scoped BigOperators Matrix
namespace BinaryOnePR
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open AllPartialPR
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096

abbrev BlockI (n:ℕ) := Sum (Fin 2) (Fin n)

def firstAmp (q:ℝ)(i:Fin 2) : ℝ := if i=0 then 1 else q
def blockAmp {n:ℕ}(q:ℝ)(r:Fin n→ℝ) : BlockI n→ℝ := Sum.elim (firstAmp q) r

def rightProj (n:ℕ)(det out:Bool) : Matrix (Fin n) (Fin n) ℂ :=
  if out=det then 1 else 0

def blockProj (n:ℕ)(v:Vec3)(det out:Bool) : Matrix (BlockI n) (BlockI n) ℂ :=
  Matrix.fromBlocks (pauliProj v out) 0 0 (rightProj n det out)

theorem right_idem (n:ℕ)(det out:Bool) :
    rightProj n det out*rightProj n det out=rightProj n det out := by
  by_cases h:out=det <;> simp [rightProj,h]

theorem right_herm (n:ℕ)(det out:Bool) :
    (rightProj n det out)ᴴ=rightProj n det out := by
  by_cases h:out=det <;> simp [rightProj,h]

theorem right_complete (n:ℕ)(det:Bool) :
    rightProj n det true+rightProj n det false=1 := by
  cases det <;> simp [rightProj]

theorem block_proj_idem (n:ℕ)(v:Vec3)(det out:Bool) :
    blockProj n v det out*blockProj n v det out=blockProj n v det out := by
  unfold blockProj
  rw [Matrix.fromBlocks_multiply]
  simp [proj_idempotent,right_idem]

theorem block_proj_herm (n:ℕ)(v:Vec3)(det out:Bool) :
    (blockProj n v det out)ᴴ=blockProj n v det out := by
  unfold blockProj
  rw [Matrix.fromBlocks_conjTranspose]
  simp [proj_hermitian,right_herm]

theorem block_proj_complete (n:ℕ)(v:Vec3)(det:Bool) :
    blockProj n v det true+blockProj n v det false=1 := by
  unfold blockProj
  rw [Matrix.fromBlocks_add]
  simp [proj_complete,right_complete,Matrix.fromBlocks_one]

theorem first_norm (q:ℝ) : (∑ i:Fin 2,(firstAmp q i)^2)=1+q^2 := by
  simp [firstAmp,Fin.sum_univ_two]

theorem block_norm {n:ℕ}(q:ℝ)(r:Fin n→ℝ) :
    (∑ i:BlockI n,(blockAmp q r i)^2)=1+q^2+∑ i:Fin n,(r i)^2 := by
  rw [Fintype.sum_sum_type]
  simp [blockAmp,firstAmp,Fin.sum_univ_two]

theorem first_diag_ket (q:ℝ) : diagonalKet (firstAmp q)=ket q := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [diagonalKet,firstAmp,ket]

theorem first_born (q:ℝ)(v u:Vec3)(a b:Bool) :
    diagBorn (firstAmp q) (pauliProj v a) (pauliProj u b)=Born q v u a b := by
  unfold diagBorn Born
  rw [first_diag_ket,first_norm]

def cnum {I:Type} [Fintype I] (amp:I→ℝ)(A B:Matrix I I ℂ) : ℂ :=
  ∑ i:I,∑ j:I,(amp i:ℂ)*A i j*B i j*(amp j:ℂ)

theorem cnum_born {I:Type}[Fintype I][DecidableEq I]
    (amp:I→ℝ)(A B:Matrix I I ℂ) :
    diagBorn amp A B=(cnum amp A B).re/(∑ i,(amp i)^2) := by
  rw [diagBorn_contract]
  rfl

theorem block_cnum {n:ℕ}(q:ℝ)(r:Fin n→ℝ)(v u:Vec3)(α β a b:Bool) :
    cnum (blockAmp q r) (blockProj n v α a) (blockProj n u β b)=
      cnum (firstAmp q) (pauliProj v a) (pauliProj u b)+
      cnum r (rightProj n α a) (rightProj n β b) := by
  unfold cnum
  simp [Fintype.sum_sum_type,blockAmp,blockProj]

theorem right_cnum {n:ℕ}(r:Fin n→ℝ)(α β a b:Bool) :
    (cnum r (rightProj n α a) (rightProj n β b)).re=
      (∑ i:Fin n,(r i)^2)*(if α=a∧β=b then 1 else 0) := by
  classical
  by_cases h1:a=α <;> by_cases h2:b=β
  · have ht (i:Fin n) :
        (∑ j:Fin n,(r i:ℂ)*(1:Matrix (Fin n) (Fin n) ℂ) i j*
          (1:Matrix (Fin n) (Fin n) ℂ) i j*(r j:ℂ)) =
          ((r i)^2:ℝ) := by
      rw [Finset.sum_eq_single i]
      · simp [Matrix.one_apply,Complex.ofReal_pow,pow_two]
      · intro j hj hne
        simp [Matrix.one_apply,Ne.symm hne]
      · simp
    unfold cnum
    simp only [rightProj,h1,h2,ite_true]
    simp_rw [ht,←Complex.ofReal_sum,Complex.ofReal_re]
    simp [h1,h2]
  · simp [cnum,rightProj,h1,h2,Ne.symm h2]
  · simp [cnum,rightProj,h1,h2,Ne.symm h1]
  · simp [cnum,rightProj,h1,h2,Ne.symm h1]

def normTail {n:ℕ}(r:Fin n→ℝ) : ℝ := ∑ i,(r i)^2
def weightBlock {n:ℕ}(q:ℝ)(r:Fin n→ℝ) : ℝ := (1+q^2)/(1+q^2+normTail r)

theorem tail_nonneg {n:ℕ}(r:Fin n→ℝ) : 0≤normTail r := by
  unfold normTail
  exact Finset.sum_nonneg (fun i _=>sq_nonneg (r i))

theorem total_norm_pos {n:ℕ}(q:ℝ)(r:Fin n→ℝ) : 0<1+q^2+normTail r := by
  have h:=tail_nonneg r
  nlinarith [sq_nonneg q]

theorem weight_pos {n:ℕ}(q:ℝ)(r:Fin n→ℝ) : 0<weightBlock q r := by
  unfold weightBlock
  exact div_pos (by nlinarith [sq_nonneg q]) (total_norm_pos q r)

theorem weight_le_one {n:ℕ}(q:ℝ)(r:Fin n→ℝ) : weightBlock q r≤1 := by
  unfold weightBlock
  apply (div_le_iff₀ (total_norm_pos q r)).2
  have h := tail_nonneg r
  linarith

theorem block_born_mix {n:ℕ}(q:ℝ)(r:Fin n→ℝ)(v u:Vec3)(α β a b:Bool) :
    diagBorn (blockAmp q r) (blockProj n v α a) (blockProj n u β b)=
      weightBlock q r*Born q v u a b+
      (1-weightBlock q r)*(if α=a∧β=b then 1 else 0) := by
  have h1 : 0<1+q^2 := by nlinarith [sq_nonneg q]
  have hnum : (cnum (firstAmp q) (pauliProj v a) (pauliProj u b)).re=
      (1+q^2)*Born q v u a b := by
    have hh := first_born q v u a b
    rw [cnum_born,first_norm] at hh
    rw [←hh]
    field_simp [ne_of_gt h1] <;> ring
  rw [cnum_born,block_norm,block_cnum,Complex.add_re,hnum,right_cnum]
  unfold weightBlock normTail
  have htot : (1+q^2+∑ i:Fin n,(r i)^2)≠0 := ne_of_gt (total_norm_pos q r)
  field_simp [htot] <;> ring

/-- Actual Born table for a nontrivial unequal Schmidt pair and arbitrary
remaining Schmidt amplitudes. Zero and repeated extra amplitudes are allowed.
It is not a postselected two-level behavior. -/
def unequalTarget {n:ℕ}(q:ℝ)(r:Fin n→ℝ)(N m:ℕ)
    (x:AInput N (2*m))(y:BInput N (2*m))(a b:Bool) : ℝ :=
  diagBorn (blockAmp q r)
    (blockProj n (aDir q N m x) (detA N (2*m) x) a)
    (blockProj n (bDir q N m y) (detB N (2*m) y) b)

theorem unequalTarget_eq {n:ℕ}(q:ℝ)(r:Fin n→ℝ)(N m:ℕ) :
    unequalTarget q r N m=mixTarget (weightBlock q r) q N m := by
  funext x y a b
  unfold unequalTarget
  rw [block_born_mix]
  rfl

/-- Every finite pure Schmidt-diagonal state with a pair of unequal
nonzero coefficients (after scaling/reordering to 1,q) fails one-PR
simulation on some finite set of actual binary projective measurements. -/
theorem unequal_schmidt_no_one_PR {n:ℕ}(q:ℝ)(r:Fin n→ℝ)
    (hq:0<q)(h1:q<1) :
    ∃ N m:ℕ,0<N∧0<m∧¬OnePR (unequalTarget q r N m) := by
  obtain ⟨N,m,hN,hm,hn⟩ := unequal_mix_no_one_PR q (weightBlock q r) hq h1 (weight_pos q r)
  refine ⟨N,m,hN,hm,?_⟩
  rw [unequalTarget_eq]
  exact hn

#print axioms unequal_schmidt_no_one_PR
#print axioms block_proj_idem
end BinaryOnePR
