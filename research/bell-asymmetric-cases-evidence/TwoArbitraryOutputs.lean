module
public import TwoSupport
@[expose] public section
namespace GillBell.TwoAny
open scoped BigOperators
noncomputable section
variable {Y Z O:Type} [Fintype Y] [DecidableEq Y] [DecidableEq Z] [DecidableEq O]
abbrev NoQ (W:Y→Bool→Z→O→ℝ) (L:ℝ) :=
  ∀a₀ a₁ b₀ b₁ ε u v,0<ε → restrictedBornScore W a₀ a₁ b₀ b₁ ε u v≤L

private theorem extrema {U:Type} [Fintype U] [Nonempty U] (f:U→ℝ) :
    ∃l h:U,(∀u,f l≤f u) ∧ (∀u,f u≤f h) := by
  classical
  obtain ⟨l,_,hl⟩:= Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  obtain ⟨h,_,hh⟩:= Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  exact ⟨l,h,(fun u=>hl u (by simp)),(fun u=>hh u (by simp))⟩

theorem flat_cell [Fintype O] [Nonempty O] (W:Y→Bool→Z→O→ℝ) (L:ℝ)
    (hf:ProperFacet W L) (hm:∀b a,payoff W b a≤L) (hn:NoQ W L)
    (y:Y) (p q:Z) (i:Bool) (s t:O) :
    W y i p s-W y i q s=W y i p t-W y i q t := by
  let f (u:O):=W y i p u-W y i q u
  let g (u:O):=W y (!i) p u-W y (!i) q u
  obtain ⟨l,h,fl,fh⟩:=extrema f
  obtain ⟨l',h',gl,gh⟩:=extrema g
  have d (a:Bool→O) : rowContrast W y p q a=0+f (a i)+g (a (!i)) := by
    cases i <;>simp [rowContrast,f,g,add_comm] <;> ring
  have eq:=no_advantage_two_support W L hm hf hn y i (!i) p q 0 f g l h l' h'
    d (by intro _;rfl) fl fh gl gh
  change f s=f t
  have h₁:=fl s;have h₂:=fh s;have h₃:=fl t;have h₄:=fh t
  linarith

/-- Both finite outcome alphabets arbitrary; the first party also has arbitrarily many inputs.
Two settings on the second party suffice for the original proper-facet statement. -/
theorem two_settings_all_outputs_violation [Fintype O] [Nonempty O] [Nonempty Y] [Nonempty Z]
    (W:Y→Bool→Z→O→ℝ) (L:ℝ) (hf:ProperFacet W L) (hm:∀b a,payoff W b a≤L) :
    ∃a₀ a₁ b₀ b₁ ε u v,0<ε ∧ L<restrictedBornScore W a₀ a₁ b₀ b₁ ε u v := by
  classical
  by_contra! hn
  let o:O:=Classical.ofNonempty
  let z:Z:=Classical.ofNonempty
  let y₀:Y:=Classical.ofNonempty
  have row (y:Y) (p q:Z) (a:Bool→O) : rowContrast W y p q a=0 := by
    have same (a':Bool→O) : rowContrast W y p q a'=rowContrast W y p q a := by
      exact Finset.sum_congr rfl (fun i _=>flat_cell W L hf hm hn y p q i (a' i) (a i))
    obtain ⟨b₀,a₀,h₀,hb₀,_⟩:=facet_event_coverage W L hf y false p o
    obtain ⟨b₁,a₁,h₁,hb₁,_⟩:=facet_event_coverage W L hf y false q o
    have hp:=row_contrast_nonneg W L hm b₀ a₀ h₀ y p q hb₀
    have hq:=row_contrast_nonpos W L hm b₁ a₁ h₁ y p q hb₁
    rw [same] at hp hq;exact le_antisymm hq hp
  have same (b b':Y→Z) (a:Bool→O) : payoff W b a=payoff W b' a := by
    apply Finset.sum_congr rfl
    intro y _
    have h:=row y (b y) (b' y) a
    rw [rowContrast,Finset.sum_sub_distrib] at h;exact sub_eq_zero.mp h
  let b₀:Y→Z:=fun _=>z
  have ex (i:Bool) (s:O) : ∃a:Bool→O,payoff W b₀ a=L ∧ a i=s := by
    obtain ⟨b',a,h,_,e⟩:=facet_event_coverage W L hf y₀ i z s
    exact ⟨a,(same b₀ b' a).trans h,e⟩
  have ac (i:Bool) (s t:O) : (∑y,W y i (b₀ y) s)=(∑y,W y i (b₀ y) t) := by
    obtain ⟨a,h,e⟩:=ex i t
    obtain ⟨a',h',e'⟩:=ex i s
    have h₀:=column_optimal W L hm b₀ a h i s
    have h₁:=column_optimal W L hm b₀ a' h' i t
    rw [e] at h₀;rw [e'] at h₁
    exact le_antisymm h₀ h₁
  obtain ⟨a₀,h₀,_⟩:=ex false o
  have allflat (b:Y→Z) (a:Bool→O) : payoff W b a=L := by
    rw [same b b₀ a,←h₀]
    unfold payoff
    rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
      (f:=fun y i=>W y i (b₀ y) (a₀ i))]
    exact Finset.sum_congr rfl (fun i _=>ac i (a i) (a₀ i))
  exact hf.2 y₀ false z o 0 (fun b a=>by simp [allflat])

#print axioms two_settings_all_outputs_violation
end
end GillBell.TwoAny
