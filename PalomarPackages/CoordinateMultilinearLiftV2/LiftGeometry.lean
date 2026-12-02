module
public import LiftMinRank
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Module Submodule
open FulcherCoord QMatroidConnectivity
set_option linter.unusedSectionVars false
variable {F V:Type*}[Field F][AddCommGroup V][Module F V][FiniteDimensional F V]

theorem line_not_le {A B:Submodule F V}(h:¬A≤B):
    ∃L:Submodule F V,dim L=1∧L≤A∧¬L≤B:=by
  classical
  have hw : ∃ x, x∈A ∧ x∉B := by
    by_contra hn
    push Not at hn
    exact h (fun x hx => hn x hx)
  obtain ⟨x,hx,hxB⟩:=hw
  have h0:x≠0:=fun h0=>hxB (h0.symm ▸ B.zero_mem)
  refine ⟨span F {x},?_,span_le.mpr (Set.singleton_subset_iff.mpr hx),?_⟩
  · exact finrank_span_singleton h0
  · intro hle
    exact hxB (hle (subset_span (Set.mem_singleton x)))

theorem hyperplane_between {A U:Submodule F V}(hAU:A<U):
    ∃B:Submodule F V,A≤B∧B<U∧dim B+1=dim U:=by
  classical
  let P:=fun n:ℕ=>∃ B:Submodule F V,A≤B∧B<U∧dim U-dim B=n
  have hP:∃ n,P n:=⟨dim U-dim A,A,le_rfl,hAU,rfl⟩
  obtain ⟨B,hAB,hBU,hDim⟩:=Nat.find_spec hP
  refine ⟨B,hAB,hBU,?_⟩
  by_contra hbad
  have hlt:=Submodule.finrank_lt_finrank_of_lt hBU
  obtain ⟨L,hL,hLU,hLB⟩:=line_not_le (A:=U) (B:=B) (not_le_of_gt hBU)
  have hsup:B<B⊔L:=lt_of_le_of_ne le_sup_left (fun he=>hLB (he ▸ le_sup_right))
  have hdim:=Submodule.finrank_sup_add_finrank_inf_eq B L
  have hinf:dim (B⊓L)=0:=by
    have hlt':B⊓L<L:=lt_of_le_of_ne inf_le_right (fun he=>hLB (he ▸ inf_le_left))
    have hh:=Submodule.finrank_lt_finrank_of_lt hlt'
    unfold dim at *
    omega
  have hDim2:dim (B⊔L)=dim B+1:=by
    unfold dim at *
    omega
  have hsub:B⊔L≤U:=sup_le hBU.le hLU
  have hltU:B⊔L<U:=lt_of_le_of_ne hsub (fun he=>by rw [he] at hDim2;omega)
  have hmin:=Nat.find_min' hP (show P (dim U-dim (B⊔L)) from ⟨B⊔L,hAB.trans le_sup_left,hltU,rfl⟩)
  unfold dim at *
  omega

theorem qflat_eq_of_rank_le {r:Submodule F V→ℕ}(hr:QRank r){A B:Submodule F V}
    (hA:QFlat r A)(hAB:A≤B)(hR:r A=r B):A=B:=by
  by_contra hne
  have hlt:A<B:=lt_of_le_of_ne hAB hne
  obtain ⟨L,hL,hLB,hLA⟩:=line_not_le (A:=B) (B:=A) (not_le_of_gt hlt)
  have hInc:=hA L hL hLA
  have hle:=hr.monotone (sup_le hAB hLB)
  omega

end
end CoordinateMulti
