module
public import LinearSetCount
public import SquarePrincipal
@[expose] public section
namespace BinaryTwoClub
open Module Classical Finset Polynomial
noncomputable section
set_option linter.unusedSectionVars false
variable {K:Type*} [Field K] [Fintype K] [CharP K 2] [Algebra (ZMod 2) K]

def extraFiber (f:K→ₗ[ZMod 2] K)(a:K):ℕ := (fiberSize f a-1)/2

def extraTotal (f:K→ₗ[ZMod 2] K):ℕ := ∑a:K,extraFiber f a

def extraPoly (f:K→ₗ[ZMod 2] K):K[X] := ∏a:K,(X+C a)^(extraFiber f a)

theorem fiber_even_excess (W:Submodule (ZMod 2) (K×K))(f:K→ₗ[ZMod 2] K)
    (hg:∀p:K×K,p∈W↔p.2=f p.1)(a:K):
    fiberSize f a+(if a∈missingValues f then 1 else 0)=1+2*extraFiber f a := by
  have h:=pointWeight_slope W f hg a
  generalize pointWeight W (projectiveLine (some a))=d at h
  cases d with
  | zero => simp [missingValues,extraFiber,h]
  | succ d =>
    rw [pow_succ'] at h
    have hp:0<2^d:=pow_pos (by decide : 0<(2:ℕ)) _
    have hne:fiberSize f a≠0:=by omega
    simp [missingValues,hne,extraFiber]
    omega

theorem missing_card_extra (W:Submodule (ZMod 2) (K×K))(f:K→ₗ[ZMod 2] K)
    (hg:∀p:K×K,p∈W↔p.2=f p.1): (missingValues f).card=1+2*extraTotal f := by
  have hs:=Finset.sum_congr (rfl: (univ:Finset K)=univ) (fun a _=>fiber_even_excess W f hg a)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,←mul_sum] at hs
  have h1:(∑a:K,if a∈missingValues f then (1:ℕ) else 0)=(missingValues f).card:=by simp
  have hsum:Fintype.card K-1+(missingValues f).card=Fintype.card K+2*extraTotal f:=by
    rw [sum_fiberSize,h1] at hs
    simpa [extraTotal,h1] using hs
  have hpos:0<Fintype.card K:=Fintype.card_pos
  omega

theorem extra_total_positive (W:Submodule (ZMod 2) (K×K))(f:K→ₗ[ZMod 2] K)
    (hg:∀p:K×K,p∈W↔p.2=f p.1)(hw:NonScattered W):0<extraTotal f := by
  obtain ⟨a,ha⟩:=graph_nonscattered_fiber W f hg hw
  have hpos:0<extraFiber f a:=by unfold extraFiber;omega
  unfold extraTotal
  exact lt_of_lt_of_le hpos (single_le_sum (f:=extraFiber f) (fun _ _=>Nat.zero_le _) (mem_univ a))

theorem extraPoly_monic (f:K→ₗ[ZMod 2] K):(extraPoly f).Monic := by
  unfold extraPoly
  exact monic_prod_of_monic _ _ (fun a _=>(monic_X_add_C a).pow _)

theorem extraPoly_degree (f:K→ₗ[ZMod 2] K):(extraPoly f).natDegree=extraTotal f := by
  unfold extraPoly extraTotal
  rw [natDegree_prod_of_monic univ _ (fun a _=>(monic_X_add_C a).pow _)]
  simp [natDegree_pow]

theorem slope_square_product (W:Submodule (ZMod 2) (K×K))(f:K→ₗ[ZMod 2] K)
    (hg:∀p:K×K,p∈W↔p.2=f p.1):
    slopePoly f * missingPoly (missingValues f) = (X^Fintype.card K+X)*(extraPoly f)^2 := by
  have hM: (∏a:K,(X+C a)^(if a∈missingValues f then 1 else 0:ℕ))=missingPoly (missingValues f):=by
    rw [prod_pow_mem];simp [missingPoly]
  rw [slopePoly_fibers,←hM,←all_field_linear_factors,extraPoly,←Finset.prod_pow,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  rw [←pow_add,←pow_mul,←pow_succ']
  congr 1
  simpa [Nat.mul_comm,Nat.add_comm] using fiber_even_excess W f hg a

#print axioms slope_square_product
end
end BinaryTwoClub
