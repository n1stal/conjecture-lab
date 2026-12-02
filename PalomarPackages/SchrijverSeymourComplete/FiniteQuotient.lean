module
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.EuclideanDomain.Int
@[expose] public section
namespace DeterminantalKneser
open Finset Submodule Module
noncomputable section
variable {ι M:Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M]
set_option linter.unusedSectionVars false

/-- Smith coordinates separate a nonmember of an integral lattice:
either a free coordinate is nonzero, or a diagonal coordinate is
not divisible by its Smith coefficient. -/
theorem smith_nonmember {N:Submodule ℤ M}{n:ℕ}
    (B:Module.Basis.SmithNormalForm N ι n) (x:M) (hx:x∉N) :
    (∃ i:ι,i∉Set.range B.f ∧ B.bM.repr x i≠0) ∨
    (∃ j:Fin n,¬ B.a j ∣ B.bM.repr x (B.f j)) := by
  classical
  by_contra! h
  have h0:∀i:ι,i∉Set.range B.f → B.bM.repr x i=0:=by
    exact h.1
  choose c hc using h.2
  let y:M:=∑ j:Fin n,c j • (B.bN j:M)
  have hy:y∈N:=Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ (B.bN j).property
  have hxy:x=y:=by
    apply B.bM.repr.injective
    ext i
    by_cases hi:i∈Set.range B.f
    · obtain ⟨j,rfl⟩:=hi
      change B.bM.repr x (B.f j)=B.bM.repr y (B.f j)
      unfold y
      simp only [map_sum,Finsupp.finsetSum_apply,map_smul,B.snf,Basis.repr_self,Finsupp.smul_apply,Finsupp.single_apply]
      rw [Finset.sum_eq_single j]
      · simp [hc j,mul_comm]
      · intro b _ hb
        simp [show B.f b≠B.f j from fun h=>hb (B.f.injective h)]
      · simp
    · rw [h0 i hi]
      symm
      exact B.repr_eq_zero_of_notMem_range ⟨y,hy⟩ hi
  exact hx (hxy ▸ hy)

lemma smith_coeff_nonzero {N:Submodule ℤ M}{n:ℕ}
    (B:Module.Basis.SmithNormalForm N ι n)(j:Fin n): B.a j≠0 :=by
  intro h
  have hh:=B.snf j
  rw [h,zero_smul] at hh
  exact B.bN.ne_zero j (Subtype.ext hh)

theorem smith_coord_divisible {N:Submodule ℤ M}{n:ℕ}
    (B:Module.Basis.SmithNormalForm N ι n)(y:N)(j:Fin n):
    B.a j ∣ B.bM.repr (y:M) (B.f j) :=by
  exact ⟨B.bN.repr y j,by simp⟩

/-- Separation by an actual finite cyclic quotient, for any point outside
an arbitrary sublattice of a finite free integral module. -/
theorem lattice_separate (b:Module.Basis ι ℤ M)(N:Submodule ℤ M)
    (x:M)(hx:x∉N) :
    ∃ m:ℕ,0<m ∧ ∃ f:M→ₗ[ℤ] ZMod m, N≤LinearMap.ker f ∧ f x≠0 :=by
  classical
  let B:Module.Basis.SmithNormalForm N ι (N.smithNormalForm b).1:=(N.smithNormalForm b).2
  rcases smith_nonmember B x hx with ⟨i,hi,hix⟩|⟨j,hj⟩
  · let m:ℕ:=(B.bM.repr x i).natAbs+1
    let f:M→ₗ[ℤ] ZMod m := (Int.castAddHom (ZMod m)).toIntLinearMap.comp (B.bM.coord i)
    refine ⟨m,by dsimp [m];omega,f,?_,?_⟩
    · intro y hy
      rw [LinearMap.mem_ker]
      change ((B.bM.repr y i:ℤ):ZMod m)=0
      rw [B.repr_eq_zero_of_notMem_range ⟨y,hy⟩ hi]
      simp
    · intro h
      change ((B.bM.repr x i:ℤ):ZMod m)=0 at h
      have hd: (m:ℤ) ∣ B.bM.repr x i := (CharP.intCast_eq_zero_iff _ _ _).mp h
      have hlt: (B.bM.repr x i).natAbs < (m:ℤ).natAbs:=by rw [Int.natAbs_natCast]; dsimp [m]; omega
      exact hix (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt)
  · let m:ℕ:=(B.a j).natAbs
    let f:M→ₗ[ℤ] ZMod m := (Int.castAddHom (ZMod m)).toIntLinearMap.comp (B.bM.coord (B.f j))
    refine ⟨m,Int.natAbs_pos.mpr (smith_coeff_nonzero B j),f,?_,?_⟩
    · intro y hy
      rw [LinearMap.mem_ker]
      change ((B.bM.repr y (B.f j):ℤ):ZMod m)=0
      apply (CharP.intCast_eq_zero_iff _ _ _).mpr
      exact (Int.natAbs_dvd).mpr (smith_coord_divisible B ⟨y,hy⟩ j)
    · intro h
      change ((B.bM.repr x (B.f j):ℤ):ZMod m)=0 at h
      have hh: (m:ℤ) ∣ B.bM.repr x (B.f j) := (CharP.intCast_eq_zero_iff _ _ _).mp h
      exact hj ((Int.natAbs_dvd).mp hh)

#print axioms lattice_separate
end
end DeterminantalKneser
