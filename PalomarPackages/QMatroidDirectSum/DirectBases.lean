module
public import DirectAxioms
@[expose] public section
namespace QDirectSum
noncomputable section
open Set Submodule Module QMatroidConnectivity
set_option linter.unusedSectionVars false
variable {F V:Type*}[hFieldF:Field F][hAddV:AddCommGroup V][hModuleFV:Module F V][hDimFV:FiniteDimensional F V]

theorem independent_extension {r:Submodule F V→ℕ}(hr:QRank r)
    {A U:Submodule F V}(hAU:A≤U)(hA:r A=dim A):
    ∃I,A≤I ∧ I≤U ∧ r I=dim I ∧ dim I=r U := by
  classical
  let P : ℕ→Prop := fun n=>∃I,A≤I ∧ I≤U ∧ r I=dim I ∧ finrank F V-dim I=n
  have hP : ∃ n,P n:=⟨finrank F V-dim A,A,le_rfl,hAU,hA,rfl⟩
  obtain ⟨I,hAI,hIU,hId,hdI⟩:=Nat.find_spec hP
  refine ⟨I,hAI,hIU,hId,?_⟩
  have hIr:=hr.monotone hIU
  by_contra hneq
  have hlt:r I<r U:=by omega
  obtain ⟨C,hIC,hCI,hCflat⟩:=FulcherCoord.closure_exists hr I
  have hnUC : ¬U≤C:=fun h=>by
    have hm:=hr.monotone h
    omega
  have hx:∃x∈U,x∉C:=by
    by_contra hn
    push Not at hn
    exact hnUC hn
  obtain ⟨x,hxU,hxC⟩:=hx
  have hxne:x≠0:=fun h=>hxC (h.symm ▸ zero_mem C)
  let L:Submodule F V:=span F {x}
  have hL:dim L=1:=by
    unfold dim L
    exact finrank_span_singleton hxne
  have hLU:L≤U:=span_le.mpr (by simpa using hxU)
  have hnLC:¬L≤C:=fun h=>hxC (h (subset_span (by simp)))
  have hnLI:¬L≤I:=fun h=>hnLC (h.trans hIC)
  have hiLt:I⊓L<L:=lt_of_le_of_ne inf_le_right (fun h=>hnLI (h ▸ inf_le_left))
  have hiD:dim (I⊓L)<dim L:=Submodule.finrank_lt_finrank_of_lt hiLt
  have hdim:=dim_modular I L
  have hdimNext:dim (I⊔L)=dim I+1:=by omega
  have hCNext:=hCflat L hL hnLC
  have hsub:=hr.submodular C (I⊔L)
  have hsup:C⊔(I⊔L)=C⊔L:=by rw [←sup_assoc,sup_eq_left.mpr hIC]
  rw [hsup] at hsub
  have hinf:=hr.monotone (show I≤C⊓(I⊔L) from le_inf hIC le_sup_left)
  have hb:=hr.bounded (I⊔L)
  have hNext:r (I⊔L)=dim (I⊔L):=by omega
  have h1:dim (I⊔L)≤finrank F V:=Submodule.finrank_le _
  have hfind:=Nat.find_min' hP (show P (finrank F V-dim (I⊔L)) from
    ⟨I⊔L,hAI.trans le_sup_left,sup_le hIU hLU,hNext,rfl⟩)
  omega

theorem exists_independent_basis {r:Submodule F V→ℕ}(hr:QRank r)(U:Submodule F V):
    ∃A≤U,r A=dim A ∧ dim A=r U := by
  have hb:r (⊥:Submodule F V)=dim (⊥:Submodule F V):=by
    have h:=hr.bounded (⊥:Submodule F V)
    simp [dim] at h ⊢
    exact h
  obtain ⟨A,_,hAU,hA,hd⟩:=independent_extension hr (A:=⊥) (U:=U) bot_le hb
  exact ⟨A,hAU,hA,hd⟩

/-- Rank equality follows from the full-dimensional basis tests and the
everywhere upper bound. -/
theorem rank_eq_of_full_bases {r s:Submodule F V→ℕ}(hr:QRank r)(hs:QRank s)
    (hle:∀U,s U≤r U)
    (hfull:∀B:Submodule F V,dim B = r ⊤ → r B = dim B → s B = dim B):
    ∀U,s U=r U := by
  intro U
  apply le_antisymm (hle U)
  obtain ⟨A,hAU,hA,hdA⟩:=exists_independent_basis hr U
  obtain ⟨B,hAB,_,hB,hdB⟩:=independent_extension hr (U:=⊤) le_top hA
  have hh:=hfull B hdB hB
  have hinc:=FulcherCoord.rank_dim_increment hs hAB
  have hm:=hs.monotone hAU
  omega

#print axioms independent_extension
#print axioms rank_eq_of_full_bases
end
end QDirectSum
