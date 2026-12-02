module

public import PancakeSixRoots
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Sort

@[expose] public section

-- These options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

namespace Pancake
open scoped BigOperators Matrix ComplexConjugate ComplexOrder
open Finset Complex Matrix
noncomputable section
set_option maxHeartbeats 3000000

def canonCharge (q : ℕ) (i : Fin n) : ZMod 2 := if i.val < q then 1 else 0

theorem canon_card (q n : ℕ) (h:q≤n) :
    (chargedSet (canonCharge (n:=n) q)).card=q := by
  have hset : chargedSet (canonCharge (n:=n) q) =
    univ.filter (fun i : Fin n => i.val < q) := by
    ext i
    simp [canonCharge]
  rw [hset, ← Fintype.card_coe]
  let e : Fin q ≃ ↥(univ.filter (fun i : Fin n => i.val < q)) :=
    { toFun i := ⟨⟨i.val, by omega⟩, by simp⟩
      invFun i := ⟨i.val.val, (mem_filter.mp i.property).2⟩
      left_inv i := rfl
      right_inv i := by ext; rfl }
  rw [←Fintype.card_congr e, Fintype.card_fin]

theorem canon_relabel (r : Fin n → ZMod 2) :
    ∃ e : Perm n, ∀ i, r (e i)=canonCharge ((chargedSet r).card) i := by
  classical
  let q := (chargedSet r).card
  have hq : q≤n := by
    have h:=card_le_univ (chargedSet r)
    simpa [q] using h
  let p : Fin n → Prop := fun i => i ∈ chargedSet (canonCharge q)
  let s : Fin n → Prop := fun i => i ∈ chargedSet r
  have hc : Fintype.card {i // p i} = Fintype.card {i // s i} := by
    change Fintype.card ↥(chargedSet (canonCharge q)) = Fintype.card ↥(chargedSet r)
    rw [Fintype.card_coe, Fintype.card_coe, canon_card q n hq]
  let f : {i // p i} ≃ {i // s i} := (Fintype.card_eq.mp hc).some
  refine ⟨f.extendSubtype, fun i => ?_⟩
  by_cases hi : p i
  · have h1 := charge_one_of_nonzero _ ((mem_chargedSet _ _).mp (f.extendSubtype_mem i hi))
    have h2 := charge_one_of_nonzero _ ((mem_chargedSet _ _).mp hi)
    exact h1.trans h2.symm
  · have h1 := f.extendSubtype_not_mem i hi
    change f.extendSubtype i ∉ chargedSet r at h1
    change i ∉ chargedSet (canonCharge q) at hi
    exact (show r (f.extendSubtype i)=0 from by simpa using h1).trans (show canonCharge q i=0 from by simpa using hi).symm

def relabelPerm (e : Perm n) : Perm n ≃ Perm n where
  toFun p := e.trans p
  invFun p := e.symm.trans p
  left_inv p := by ext i; simp
  right_inv p := by ext i; simp

theorem chargeSum_relabel (r : Fin n → ZMod 2) (e : Perm n) (p : Perm n) (k : Fin n) :
    chargeSum (fun i=>r (e i)) (relabelPerm e p) k=chargeSum r p k := by
  unfold chargeSum
  change (∑ i : Fin n, if (p (e i)).val ≤ k.val then r (e i) else 0) = _
  exact Equiv.sum_comp e (fun j : Fin n => if (p j).val ≤ k.val then r j else 0)

theorem sector_relabel (r : Fin n → ZMod 2) (e : Perm n) :
    (sectorMatrix (fun i=>r (e i))).submatrix (relabelPerm e) (relabelPerm e)=sectorMatrix r := by
  ext p q
  simp only [Matrix.submatrix_apply, sectorMatrix]
  apply sum_congr rfl
  intro k hk
  rw [chargeSum_relabel]
  have h1 : relabelPerm e p = relabelPerm e q ↔ p=q := (relabelPerm e).injective.eq_iff
  have h2 : posFlip k (relabelPerm e p)=relabelPerm e (posFlip k p) := by ext i; rfl
  simp only [h1,h2,(relabelPerm e).injective.eq_iff]

theorem shifted_relabel (r : Fin n → ZMod 2) (e : Perm n) :
    (sectorMatrix (fun i=>r (e i)) - 1).submatrix (relabelPerm e) (relabelPerm e)=sectorMatrix r-1 := by
  ext p q
  simp only [Matrix.submatrix_apply, Matrix.sub_apply]
  have h := congrFun (congrFun (sector_relabel r e) p) q
  rw [Matrix.submatrix_apply] at h
  rw [h]
  simp [Matrix.one_apply, (relabelPerm e).injective.eq_iff]

theorem posNorm_le_of_shift_psd (r : Fin n → ZMod 2)
    (h : (sectorMatrix r-1).PosSemidef) (u : Perm n→ℂ) :
    posNorm u≤posEnergy r u := by
  have hh := h.re_dotProduct_nonneg u
  change 0 ≤ (star u ⬝ᵥ ((sectorMatrix r - 1) *ᵥ u)).re at hh
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sectorMatrix_mulVec] at hh
  unfold dotProduct at hh
  change 0 ≤ (∑ p, conj (u p) * (sectorLap r u p-u p)).re at hh
  simp_rw [mul_sub, sum_sub_distrib, Complex.sub_re] at hh
  exact sub_nonneg.mp hh

def tablePerm (t : Fin N→Fin n→Fin n) (ht:∀ i,Function.Bijective (t i)) (i:Fin N) : Perm n :=
  Equiv.ofBijective (t i) (ht i)

theorem tablePerm_apply (t : Fin N→Fin n→Fin n) (ht:∀ i,Function.Bijective (t i)) (i:Fin N) (j:Fin n) :
    tablePerm t ht i j=t i j := rfl

def tableEnum (t:Fin N→Fin n→Fin n) (ht:∀i,Function.Bijective (t i)) (hi:Function.Injective t)
    (hN:N=n.factorial) : Fin N ≃ Perm n :=
  Equiv.ofBijective (tablePerm t ht) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,?_⟩
    · intro i j hij
      apply hi
      funext a
      exact DFunLike.congr_fun hij a
    · rw [Fintype.card_fin,Fintype.card_perm,Fintype.card_fin,hN])

def signedIntMatrix (t:Fin N→Fin n→Fin n) (q:ℕ) (i j:Fin N) : ℤ :=
    (∑ k:Fin n, ((if i=j then (1:ℤ) else 0) -
       if ∀ a:Fin n,t j a=reverseAt k (t i a) then
         (if (∑ a:Fin n,if (t i a).val≤k.val then canonCharge q a else 0)=0 then 1 else -1)
       else 0)) - if i=j then 1 else 0

theorem signedIntMatrix_eq (t:Fin N→Fin n→Fin n) (ht:∀i,Function.Bijective (t i)) (hi:Function.Injective t)
    (hN:N=n.factorial) (q:ℕ) (i j:Fin N) :
    (signedIntMatrix t q i j : ℂ)=((sectorMatrix (canonCharge q)-1).submatrix (tableEnum t ht hi hN) (tableEnum t ht hi hN)) i j := by
  unfold signedIntMatrix
  push_cast
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, sectorMatrix, Matrix.one_apply]
  have he1 : tableEnum t ht hi hN i=tableEnum t ht hi hN j ↔ i=j := (tableEnum t ht hi hN).injective.eq_iff
  simp only [he1]
  congr 1
  apply sum_congr rfl
  intro k hk
  have he : (tableEnum t ht hi hN j=posFlip k (tableEnum t ht hi hN i)) ↔ ∀a:Fin n,t j a=reverseAt k (t i a) := by
    constructor
    · intro h a; exact DFunLike.congr_fun h a
    · intro h; apply Equiv.ext; intro a; exact h a
  simp only [he]
  unfold chargeSum
  change _ = (if i=j then 1 else 0) - if ∀a:Fin n,t j a=reverseAt k (t i a) then
    ((root (∑ a:Fin n,if (t i a).val≤k.val then canonCharge q a else 0)).re : ℂ) else 0
  rw [rootTwo_re]
  split_ifs <;> norm_num

def intGram (w:Fin K→ℤ) (G:Fin K→Fin N→ℤ) (i j:Fin N) : ℤ :=
  ∑ k, w k*G k i*G k j

theorem gram_certificate {M:Matrix (Fin N) (Fin N) ℂ} (D:ℤ) (hD:0<D)
    (w:Fin K→ℤ) (G:Fin K→Fin N→ℤ) (hw:∀ k,0≤w k)
    (h:∀ i j,(D:ℂ)*M i j=(intGram w G i j:ℂ)) : M.PosSemidef := by
  let v (k:Fin K) (i:Fin N) : ℂ := G k i
  let R (k:Fin K) : Matrix (Fin N) (Fin N) ℂ := ((w k:ℤ):ℝ) • vecMulVec (v k) (star (v k))
  have hpos (k:Fin K) : (R k).PosSemidef := by
    apply (posSemidef_vecMulVec_self_star (v k)).smul
    exact_mod_cast hw k
  have hsum : (∑k:Fin K,R k).PosSemidef :=
    Matrix.posSemidef_sum _ (fun k _=>hpos k)
  have he : ∑k:Fin K,R k = ((D:ℤ):ℝ) • M := by
    ext i j
    simp only [Matrix.sum_apply, R, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, v, star_intCast, Complex.real_smul, Complex.ofReal_intCast]
    rw [h i j]
    push_cast [intGram]
    simp only [mul_assoc]
  rw [he] at hsum
  have hDreal : 0 < (D:ℝ) := by exact_mod_cast hD
  have hh := hsum.smul (inv_nonneg.mpr hDreal.le)
  simpa [smul_smul,inv_mul_cancel₀ (ne_of_gt hDreal)] using hh

theorem signedInt_certificate (t:Fin N→Fin n→Fin n) (ht:∀i,Function.Bijective (t i)) (hi:Function.Injective t)
    (hN:N=n.factorial) (q:ℕ) (D:ℤ) (hD:0<D)
    (w:Fin K→ℤ) (G:Fin K→Fin N→ℤ) (hw:∀ k,0≤w k)
    (h:∀ i j,D*signedIntMatrix t q i j=intGram w G i j) :
    (sectorMatrix (canonCharge (n:=n) q)-1).PosSemidef := by
  apply (Matrix.posSemidef_submatrix_equiv (tableEnum t ht hi hN)).mp
  apply gram_certificate D hD w G hw
  intro i j
  rw [←signedIntMatrix_eq t ht hi hN]
  exact_mod_cast h i j

end
end Pancake
