module
public import MWModel
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.FieldTheory.Finiteness
@[expose] public section
namespace BinaryMW
open Matrix Module Submodule Classical Finset
noncomputable section
variable {R C:Type*} [hR:Fintype R] [hC:Fintype C] [hDR:DecidableEq R] [hDC:DecidableEq C]

def kernelFib (A:Matrix R C F) := {v:C→F // A.mulVec v=0}
noncomputable instance (A:Matrix R C F):Fintype (kernelFib A):=by unfold kernelFib;infer_instance

def rowFib (v:C→F) := {a:C→F // a⬝ᵥv=0}
noncomputable instance (v:C→F):Fintype (rowFib v):=by unfold rowFib;infer_instance

def matFib (v:C→F) := {A:Matrix R C F // A.mulVec v=0}
noncomputable instance (v:C→F):Fintype (matFib (R:=R) v):=by unfold matFib;infer_instance

omit hDR in
theorem kernel_card (A:Matrix R C F) :
    Fintype.card (kernelFib A)=2^(Fintype.card C-A.rank) := by
  let K:=A.mulVecLin.ker
  let :Fintype K:=Fintype.ofFinite K
  let e:kernelFib A≃K:=Equiv.subtypeEquivRight (by intro v; simp [K,LinearMap.mem_ker])
  rw [Fintype.card_congr e,Module.card_eq_pow_finrank (K:=F),ZMod.card]
  congr 1
  have hd:=A.mulVecLin.finrank_range_add_finrank_ker
  change A.rank+finrank F K=finrank F (C→F) at hd
  rw [finrank_fintype_fun_eq_card] at hd
  omega

def rowMap (v:C→F) : (C→F)→ₗ[F]F :=
  dotProductBilin F F v

omit hDC in
theorem rowMap_apply (v a:C→F) : rowMap v a=a⬝ᵥv := by
  change v⬝ᵥa=_
  exact dotProduct_comm _ _

theorem row_card (v:C→F) (hv:v≠0) : Fintype.card (rowFib v)=2^(Fintype.card C-1) := by
  have hi:∃ i:C,v i≠0:=by by_contra h;apply hv;funext i;by_contra he;exact h ⟨i,he⟩
  obtain ⟨i,hi⟩:=hi
  let K:=(rowMap v).ker
  let :Fintype K:=Fintype.ofFinite K
  let e:rowFib v≃K:=Equiv.subtypeEquivRight (by intro a; simp [K,LinearMap.mem_ker,rowMap_apply])
  have hsurj:Function.Surjective (rowMap v):=by
    intro y
    refine ⟨Pi.single i (y/(v i)),?_⟩
    rw [rowMap_apply,single_dotProduct,div_mul_cancel₀ _ hi]
  have hr:finrank F (rowMap v).range=1:=by rw [LinearMap.range_eq_top.mpr hsurj,finrank_top,finrank_self]
  have hd:finrank F (rowMap v).range+finrank F K=finrank F (C→F):=(rowMap v).finrank_range_add_finrank_ker
  rw [hr,finrank_fintype_fun_eq_card] at hd
  rw [Fintype.card_congr e,Module.card_eq_pow_finrank (K:=F),ZMod.card]
  congr 1
  omega

def matRowsEquiv (v:C→F) : matFib (R:=R) v≃(R → rowFib v) where
  toFun A i:=⟨A.val i,by
    have h:=congrFun A.property i
    exact h⟩
  invFun f:=⟨fun i=>(f i).val,by funext i; exact (f i).property⟩
  left_inv A:=by apply Subtype.ext; rfl
  right_inv f:=by funext i; apply Subtype.ext; rfl

theorem mat_card_nonzero (v:C→F) (hv:v≠0) :
    Fintype.card (matFib (R:=R) v)=(2^(Fintype.card C-1))^Fintype.card R := by
  rw [Fintype.card_congr (matRowsEquiv (R:=R) v),Fintype.card_fun,row_card v hv]

theorem mat_card_zero :
    Fintype.card (matFib (R:=R) (0:C→F))=Fintype.card (Matrix R C F) := by
  apply Fintype.card_congr
  exact Equiv.subtypeUnivEquiv (fun A=>Matrix.mulVec_zero A)

theorem card_vec : Fintype.card (C→F)=2^Fintype.card C := by simp [ZMod.card]

theorem card_mats : Fintype.card (Matrix R C F)=2^(Fintype.card C*Fintype.card R) := by
  change Fintype.card (R→C→F)=_
  simp [ZMod.card,pow_mul]

theorem sum_kernel_eq_sum_mats :
    ∑ A:Matrix R C F,Fintype.card (kernelFib A)=∑v:C→F,Fintype.card (matFib (R:=R) v) := by
  classical
  have h1:∀A:Matrix R C F,Fintype.card (kernelFib A)=∑v:C→F,if A.mulVec v=0 then 1 else 0:=by
    intro A
    unfold kernelFib
    rw [Finset.sum_ite]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact Fintype.card_of_subtype _ (by simp)
  have h2:∀v:C→F,Fintype.card (matFib (R:=R) v)=∑A:Matrix R C F,if A.mulVec v=0 then 1 else 0:=by
    intro v
    unfold matFib
    rw [Finset.sum_ite]
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    exact Fintype.card_of_subtype _ (by simp)
  simp only [h1,h2]
  exact Finset.sum_comm

theorem expected_kernel (h: Fintype.card C≤Fintype.card R) :
    avg (fun A:Matrix R C F=>(2:ℝ)^(Fintype.card C-A.rank))≤2 := by
  classical
  have hS:∑A:Matrix R C F,2^(Fintype.card C-A.rank)≤2*Fintype.card (Matrix R C F):=by
    simp only [←kernel_card]
    rw [sum_kernel_eq_sum_mats,←Finset.sum_erase_add _ _ (Finset.mem_univ (0:C→F)),mat_card_zero]
    have hs:∑v∈(Finset.univ.erase (0:C→F)),Fintype.card (matFib (R:=R) v)≤Fintype.card (Matrix R C F):=by
      apply le_trans (Finset.sum_le_sum (fun x hx=>show Fintype.card (matFib (R:=R) x)≤(2^(Fintype.card C-1))^Fintype.card R from by rw [mat_card_nonzero x (Finset.mem_erase.mp hx).1]))
      rw [Finset.sum_const,nsmul_eq_mul,card_mats]
      have hcard:(Finset.univ.erase (0:C→F)).card≤2^Fintype.card C:=by
        exact (Finset.card_erase_le).trans (by rw [Finset.card_univ,card_vec])
      apply le_trans (Nat.mul_le_mul_right _ hcard)
      rw [←pow_mul,←pow_add]
      apply Nat.pow_le_pow_right (by decide)
      by_cases hz:Fintype.card C=0
      · simp [hz]
      · have h1: (Fintype.card C-1)*Fintype.card R+Fintype.card R=Fintype.card C*Fintype.card R:=by
          calc
            _ = (Fintype.card C-1+1)*Fintype.card R := by ring
            _ = _ := by rw [Nat.sub_add_cancel (by omega)]
        omega
    omega
  unfold avg
  have hn:0<(Fintype.card (Matrix R C F):ℝ):=by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hn).mpr
  have hS' : (Nat.cast (∑ A:Matrix R C F,(2:ℕ)^(Fintype.card C-A.rank)):ℝ) ≤ ((2*Fintype.card (Matrix R C F):ℕ):ℝ):=Nat.cast_le.mpr hS
  push_cast at hS'
  simpa using hS'

def transEquiv : Matrix R C F≃Matrix C R F := ⟨Matrix.transpose,Matrix.transpose,Matrix.transpose_transpose,Matrix.transpose_transpose⟩

theorem expected_deficit :
    avg (fun A:Matrix R C F=>(2:ℝ)^(min (Fintype.card R) (Fintype.card C)-A.rank))≤2 := by
  by_cases h:Fintype.card C≤Fintype.card R
  · rw [min_eq_right h]
    exact expected_kernel h
  · rw [min_eq_left (by omega)]
    unfold avg
    rw [Fintype.card_congr (transEquiv (R:=R) (C:=C))]
    have he:(∑A:Matrix R C F,(2:ℝ)^(Fintype.card R-A.rank)) =
        ∑A:Matrix C R F,(2:ℝ)^(Fintype.card R-A.rank):=by
      apply Fintype.sum_equiv (transEquiv (R:=R) (C:=C))
      intro A
      change _=(2:ℝ)^(Fintype.card R-A.transpose.rank)
      rw [Matrix.rank_transpose]
    rw [he]
    exact expected_kernel (R:=C) (C:=R) (by omega)
#print axioms expected_deficit
end
end BinaryMW
