module
public import Carrier

@[expose] public section
namespace DouaiStellar
open Matrix Finset
variable {D : Type*} [Fintype D] [DecidableEq D]

theorem measure_replacement (A:ZMat D) (w:ZVec D) (j:D) (d:RVec D) (v:ZVec D) :
    measure (A.updateCol j w) d v=measure A (residual j d) v+(if w=v then d j else 0) := by
  classical
  unfold measure
  rw [←sum_erase_add univ (fun i=>if column (A.updateCol j w) i=v then d i else 0) (mem_univ j)]
  rw [←sum_erase_add univ (fun i=>if column A i=v then residual j d i else 0) (mem_univ j)]
  have he : ∀ i∈univ.erase j,
      (if column (A.updateCol j w) i=v then d i else 0)=
      if column A i=v then residual j d i else 0 := by
    intro i hi
    have hne := (mem_erase.mp hi).1
    have hcol:column (A.updateCol j w) i=column A i := by ext p;simp [column,hne]
    simp [hcol,residual,hne]
  rw [sum_congr rfl he]
  have hj:column (A.updateCol j w) j=w := by ext p;simp [column]
  rw [hj]
  simp [residual]

/-- How an old nonsingular cone is replaced: keep unaffected cones,
and subdivide each containing the carrier by replacing one positive
carrier column. -/
inductive LocalRefinement (A:ZMat D) (α:RVec D) (w:ZVec D) (B:ZMat D) : ZMat D→Prop
  | keep : (¬carrier A α⊆rays B)→LocalRefinement A α w B B
  | replace (j:D) : carrier A α⊆rays B→0<transfer A α B j→
      LocalRefinement A α w B (B.updateCol j w)

/-- Expansion certificate used to prove the refined fan's exact common
face coefficient compatibility. The "missing carrier" point forces
the coefficient of the new ray to be the unique minimum ratio. -/
structure Expanded (A:ZMat D) (α:RVec D) (w:ZVec D)
    (B M:ZMat D) (d:RVec D) where
  c : RVec D
  t : ℝ
  nonneg : ∀ i,0≤c i
  rep : castMat B *ᵥ c=castMat M *ᵥ d
  coeff_new : measure M d w=t
  formula : ∀ v,measure B c v=(if v=w then 0 else measure M d v)+t*measure A α v
  missing : ∃ v,0<measure A α v ∧ measure B c v=t*measure A α v

theorem LocalRefinement.expand {A B M:ZMat D} {α:RVec D} {w:ZVec D}
    (h:LocalRefinement A α w B M)
    (hA:A.det≠0) (hB:B.det≠0)
    (hα:∀ j,0≤α j) (hw: w∉rays B)
    (hrep:castMat A *ᵥ α=castVec w)
    (d:RVec D) (hd:∀ j,0≤d j) :
    Nonempty (Expanded A α w B M d) := by
  classical
  cases h with
  | keep hn =>
    have hc : ∃ v∈carrier A α,v∉rays B := by
      by_contra! hbad
      exact hn hbad
    obtain ⟨v,hv,hnot⟩ := hc
    refine ⟨⟨d,0,hd,rfl,measure_outside B d hw,?_,⟨v,(mem_carrier A α v).mp hv,?_⟩⟩⟩
    · intro x
      by_cases he:x=w
      · subst x;simp [measure_outside B d hw]
      · simp [he]
    · simp [measure_outside B d hnot]
  | replace j hsub hj =>
    let β := transfer A α B
    let c := DouaiStellar.expand j β d
    have hβ : ∀ i,0≤β i := fun i=>measure_nonneg A α hα _
    have hβrep : castMat B *ᵥ β=castVec w :=
      (transfer_rep A B hA hB α hα hsub).trans hrep
    have htransfer := measure_transfer A B hB α hα hsub
    have hcformula : ∀ v,measure B c v=measure B (residual j d) v+d j*measure A α v := by
      intro v
      unfold c DouaiStellar.expand
      rw [measure_add_smul,htransfer]
    refine ⟨⟨c,d j,expand_nonneg j β d hβ hd,
      (replace_expansion B w j β d hβrep).symm,?_,?_,?_⟩⟩
    · rw [measure_replacement,measure_outside B _ hw]
      simp
    · intro v
      rw [hcformula,measure_replacement]
      by_cases he:v=w
      · subst v
        rw [measure_outside B _ hw]
        simp
      · have he':w≠v := Ne.symm he
        simp [he,he']
    · refine ⟨column B j,hj,?_⟩
      rw [hcformula,measure_column B hB]
      simp [residual]

omit [DecidableEq D] in
/-- If two expansion certificates recover the same coefficient
measure in the old fan, the coefficient of the inserted ray is equal,
and then their new coefficient measures are equal as well. -/
theorem Expanded.coherent {A B C M N:ZMat D} {α:RVec D} {w:ZVec D}
    {d e:RVec D} (X:Expanded A α w B M d) (Y:Expanded A α w C N e)
    (hd:∀ i,0≤d i) (he:∀ i,0≤e i)
    (hold:∀ v,measure B X.c v=measure C Y.c v) :
    ∀ v,measure M d v=measure N e v := by
  classical
  obtain ⟨v,hvp,hv⟩ := X.missing
  obtain ⟨z,hzp,hz⟩ := Y.missing
  have ht1 : Y.t≤X.t := by
    have hh := hold v
    rw [hv,Y.formula v] at hh
    have hnn : 0≤(if v=w then 0 else measure N e v) := by split<;>simp [measure_nonneg N e he]
    by_contra! hgt
    have hp := mul_pos (sub_pos.mpr hgt) hvp
    nlinarith
  have ht2 : X.t≤Y.t := by
    have hh := hold z
    rw [hz,X.formula z] at hh
    have hnn : 0≤(if z=w then 0 else measure M d z) := by split<;>simp [measure_nonneg M d hd]
    by_contra! hgt
    have hp := mul_pos (sub_pos.mpr hgt) hzp
    nlinarith
  have ht : X.t=Y.t := le_antisymm ht2 ht1
  intro v'
  by_cases hw:v'=w
  · subst v'
    rw [X.coeff_new,Y.coeff_new,ht]
  · have hh := hold v'
    rw [X.formula v',Y.formula v',ht] at hh
    simp [hw] at hh
    exact hh

#print axioms LocalRefinement.expand
#print axioms Expanded.coherent
end DouaiStellar


