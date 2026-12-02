module
public import AUModel
public import AUCodeOrth
@[expose] public section
namespace PureMulti
open Set Submodule Module Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {F:Type*}[Field F] {n m k:ℕ}

theorem au_code_properties (X:Submodule F (Fin n→F))(hX:finrank F X=k)(hk:k<n)
    (_hm:0<m)(C:Submodule F (Matrix (Fin n) (Fin m) F))
    (hC:∀U:Submodule F (Fin n→F),matrixCodeRank C U=m*auRank X k U):
    finrank F C=k*m ∧
      (∀A∈C,A≠0→n-k≤finrank F A.mulVecLin.range) ∧
      (∀A∈C,A≠0→finrank F A.mulVecLin.range=n-k→A.mulVecLin.range=auDotOrth X):=by
  have htop:finrank F (⊤:Submodule F (Fin n→F))=n:=by simp
  have hne:(⊤:Submodule F (Fin n→F))≠X:=fun h=>by rw [h] at htop;omega
  have hc:=hC ⊤
  rw [matrixCodeRank,orthCode_top,inf_bot_eq,finrank_bot,Nat.sub_zero,auRank,ite_eq_right hne,
    Nat.min_eq_left (by omega),Nat.mul_comm] at hc
  have haux:∀(A:Matrix (Fin n) (Fin m) F),A∈C→A≠0→
      auRank X k (auDotOrth A.mulVecLin.range)<k:=by
    intro A hA hz
    let U:=auDotOrth A.mulVecLin.range
    have hAU:A∈orthCode U:=by
      rw [orthCode_range_iff]
      change A.mulVecLin.range≤auDotOrth (auDotOrth A.mulVecLin.range)
      rw [auDotOrth_invol]
    have h:=rankCode_of_mem_nonzero C U A hA hz hAU
    rw [hC,hc,Nat.mul_comm k m] at h
    exact Nat.lt_of_mul_lt_mul_left h
  refine ⟨hc,?_,?_⟩
  · intro A hA hz
    have h:=haux A hA hz
    have hd:=auDotOrth_dim_sub A.mulVecLin.range
    by_contra! hn
    have hnot:auDotOrth A.mulVecLin.range≠X:=fun he=>by rw [he,hX] at hd;omega
    rw [auRank,ite_eq_right hnot,Nat.min_eq_left (by omega)] at h
    omega
  · intro A hA hz hd
    have h:=haux A hA hz
    have hu:finrank F (auDotOrth A.mulVecLin.range)=k:=by
      rw [auDotOrth_dim_sub,hd]
      omega
    have he:auDotOrth A.mulVecLin.range=X:=by
      by_contra hn
      rw [auRank,ite_eq_right hn,hu,Nat.min_self] at h
      omega
    rw [←he,auDotOrth_invol]

theorem au_linearized_properties (X:Submodule F (Fin n→F))(hX:finrank F X=k)(hk:k<n)
    (hm:0<m)(C:Submodule F (Matrix (Fin n) (Fin m) F))
    (hC:∀U:Submodule F (Fin n→F),matrixCodeRank C U=m*auRank X k U):
    ∃D:Submodule F ((Fin m→F)→ₗ[F](Fin n→F)),finrank F D=k*m ∧
      (∀A∈D,A≠0→n-k≤finrank F A.range) ∧
      (∀A∈D,A≠0→finrank F A.range=n-k→A.range=auDotOrth X):=by
  obtain ⟨hc,hmin,hfix⟩:=au_code_properties X hX hk hm C hC
  let e:Matrix (Fin n) (Fin m) F≃ₗ[F]((Fin m→F)→ₗ[F](Fin n→F)):=Matrix.toLin'
  let D:=C.map e.toLinearMap
  refine ⟨D,(LinearEquiv.finrank_eq (e.submoduleMap C)).symm.trans hc,?_,?_⟩
  · intro A hA hz
    obtain ⟨M,hM,rfl⟩:=hA
    have hzM:M≠0:=fun H=>hz (by rw [H];exact map_zero _)
    exact hmin M hM hzM
  · intro A hA hz hd
    obtain ⟨M,hM,rfl⟩:=hA
    have hzM:M≠0:=fun H=>hz (by rw [H];exact map_zero _)
    exact hfix M hM hzM hd

#print axioms au_code_properties
#print axioms au_linearized_properties
end
end PureMulti
