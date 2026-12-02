module
public import AUOrth
@[expose] public section
namespace PureMulti
open Matrix Module Submodule Set Classical
noncomputable section
universe u v
variable {F:Type u} {K:Type v} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] {n:ℕ}

theorem auRank_one_eq (X U:Submodule F (Fin n→F)) (hX:finrank F X=1) :
    auRank X 1 U=if U≤X then 0 else 1 := by
  classical
  by_cases h:U≤X
  · rw [ite_eq_left h]
    by_cases he:U=X
    · simp [auRank,he]
    · have hlt:finrank F U<finrank F X:=by
        by_contra! hn
        exact he (Submodule.eq_of_le_of_finrank_le h hn)
      have hd:finrank F U=0:=by omega
      simp [auRank,he,hd]
  · rw [ite_eq_right h]
    have hne:U≠X:=fun e=>h e.le
    have hd:finrank F U≠0:=by
      intro hh
      apply h
      rw [Submodule.finrank_eq_zero.mp hh]
      exact bot_le
    unfold auRank
    rw [ite_eq_right hne,min_eq_left (by omega)]

theorem rank_one_vector_code (hn:2≤n) (hK:finrank F K=n-1)
    (X:Submodule F (Fin n→F)) (hX:finrank F X=1) :
    ∃ C:Submodule K (Fin n→K), finrank K C=1 ∧
      ∀U:Submodule F (Fin n→F),auVectorRank (algebraMap F K) C U=auRank X 1 U := by
  classical
  have hq := X.finrank_quotient_add_finrank
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at hq
  let E : ((Fin n→F) ⧸ X) ≃ₗ[F] K :=
    LinearEquiv.ofFinrankEq _ _ (by omega)
  let g : (Fin n→F)→ₗ[F] K := E.toLinearMap.comp X.mkQ
  have hker : ∀u:Fin n→F,g u=0 ↔ u∈X := by
    intro u
    change E (X.mkQ u)=0 ↔ _
    rw [←map_zero E]
    rw [E.injective.eq_iff,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  let v:Fin n→K := fun i=>g (Pi.single i 1)
  have hg (u:Fin n→F) : g u=(algebraMap F K ∘ u)⬝ᵥv := by
    have he : u=∑i:Fin n,u i • Pi.single i (1:F) := by
      funext j
      simp [Pi.single_apply]
    conv_lhs => rw [he]
    rw [map_sum]
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro i _
    change g (u i • Pi.single i (1:F))=(algebraMap F K) (u i)*g (Pi.single i 1)
    rw [map_smul,Algebra.smul_def]
  have hv : v≠0 := by
    intro hz
    have hit : X=⊤ := by
      apply top_unique
      intro u _
      apply (hker u).mp
      rw [hg,hz,dotProduct_zero]
    rw [hit,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin] at hX
    omega
  let C:Submodule K (Fin n→K) := K∙v
  have hd : finrank K C=1:=finrank_span_singleton hv
  refine ⟨C,hd,?_⟩
  intro U
  have hiff : v∈auDotOrth (auBaseSpan (algebraMap F K) U) ↔ U≤X := by
    constructor
    · intro h u hu
      apply (hker u).mp
      rw [hg]
      exact mem_auDotOrth.mp h _ (subset_span ⟨u,hu,rfl⟩)
    · intro h
      apply mem_auDotOrth.mpr
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨u,hu,rfl⟩:=hw
        change (algebraMap F K ∘ u)⬝ᵥv=0
        rw [←hg]
        exact (hker u).mpr (h hu)
      | zero => simp
      | add x y _ _ hx hy => rw [add_dotProduct,hx,hy,add_zero]
      | smul a x _ hx => rw [smul_dotProduct,hx,smul_zero]
  have hle : C≤auDotOrth (auBaseSpan (algebraMap F K) U) ↔ U≤X := by
    change span K {v}≤_ ↔ _
    rw [span_singleton_le_iff_mem,hiff]
  rw [auRank_one_eq X U hX]
  unfold auVectorRank
  by_cases h:U≤X
  · rw [ite_eq_left h,inf_eq_left.mpr (hle.mpr h),Nat.sub_self]
  · rw [ite_eq_right h]
    have hlt : finrank K ↥(C⊓auDotOrth (auBaseSpan (algebraMap F K) U)) < finrank K C := by
      by_contra! hn'
      have he := Submodule.eq_of_le_of_finrank_le
        (show C⊓auDotOrth (auBaseSpan (algebraMap F K) U)≤C from inf_le_left) hn'
      exact h (hle.mp (inf_eq_left.mp he))
    omega

theorem au_orth_le_iff (U X:Submodule F (Fin n→F)) :
    auDotOrth U≤auDotOrth X ↔ X≤U := by
  constructor
  · intro h
    have hh:=auDotOrth_anti h
    simpa only [auDotOrth_invol] using hh
  · exact auDotOrth_anti

theorem rank_corank_one_vector_code (hn:2≤n) (hK:finrank F K=n-1)
    (X:Submodule F (Fin n→F)) (hX:finrank F X=n-1) :
    ∃ C:Submodule K (Fin n→K), finrank K C=n-1 ∧
      ∀U:Submodule F (Fin n→F),auVectorRank (algebraMap F K) C U=auRank X (n-1) U := by
  have hY:=auDotOrth_dim X
  have hy : finrank F (auDotOrth X)=1:=by omega
  obtain ⟨D,hD,hrep⟩:=rank_one_vector_code (K:=K) hn hK (auDotOrth X) hy
  refine ⟨auDotOrth D,by have :=auDotOrth_dim D;omega,?_⟩
  intro U
  have he:=auVectorRank_dual (algebraMap F K) D U
  rw [hrep,auRank_one_eq _ _ hy,au_orth_le_iff,hD] at he
  have hdim:=Submodule.finrank_le U
  rw [finrank_fintype_fun_eq_card,Fintype.card_fin] at hdim
  by_cases h:X≤U
  · have hd:=Submodule.finrank_mono h
    rw [ite_eq_left h] at he
    by_cases hu:U=X
    · subst U
      simp [auRank]
      omega
    · have hlt:finrank F X<finrank F U:=by
        by_contra! hn'
        exact hu (Submodule.eq_of_le_of_finrank_le h hn').symm
      have hu':finrank F U=n:=by omega
      simp [auRank,hu,hu']
      omega
  · rw [ite_eq_right h] at he
    have hu:U≠X:=fun e=>h e.ge
    have hlt:finrank F U<n:=by
      by_contra! hc
      have htop:U=⊤:=Submodule.eq_top_of_finrank_eq (by
        rw [finrank_fintype_fun_eq_card,Fintype.card_fin]; omega)
      exact h (htop ▸ le_top)
    simp [auRank,hu]
    omega

#print axioms rank_one_vector_code
#print axioms rank_corank_one_vector_code
end
end PureMulti
