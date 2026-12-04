module
public import GisinProof.BinaryMaxPhysical
public import GisinProof.BinaryFrameObstruction
public import GisinProof.BinaryExtract
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff
@[expose] public section
noncomputable section

open scoped BigOperators
namespace BinaryOnePR
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
open AllPartialPR
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def IsClique {d:ℕ}(S:Finset (DirD d)) : Prop :=
  ∀ x∈S,∀ y∈S,x≠y→dotD x y=0

theorem complete_mass {d:ℕ}(hd:0<d)(S:Finset (DirD d))(hcard:S.card=d) :
    (∑ x∈S,maxTarget d x x true true)=1 := by
  simp only [max_diag_tt, Finset.sum_const, nsmul_eq_mul, hcard]
  have hn : (d:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hd)
  field_simp [hn]

def axis {d:ℕ}(i:Fin d) : DirD d :=
  ⟨fun j=>if j=i then 6 else 5,⟨i,by simp⟩⟩

theorem axis_injective {d:ℕ} : Function.Injective (@axis d) := by
  intro i j he
  by_contra hn
  have hh := congrArg (fun u:DirD d => u.val i) he
  simp [axis,hn] at hh

theorem dot_axis_right {d:ℕ}(u:DirD d)(i:Fin d) :
    dotD u (axis i)=coord (u.val i) := by
  unfold dotD
  rw [Finset.sum_eq_single i]
  · simp [axis,coord]
  · intro j hj hne
    simp [axis,hne,coord]
  · simp

theorem axis_orth {d:ℕ}{i j:Fin d}(h:i≠j) : dotD (axis i) (axis j)=0 := by
  rw [dot_axis_right]
  simp [axis,Ne.symm h,coord]

theorem axes_clique {d:ℕ}(I:Finset (Fin d)) : IsClique (I.image axis) := by
  classical
  intro u hu v hv hne
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
  exact axis_orth (fun e => hne (congrArg axis e))

theorem axis_sum_two {d:ℕ}(hd:0<d)
    (E:ExtractedWeights (maxTarget d) (fun u v=>dotD u v=0)) :
    (∑ i:Fin d,E.w (axis i))=2 := by
  classical
  let S := (Finset.univ:Finset (Fin d)).image axis
  have hc : S.card=d := by
    unfold S
    rw [Finset.card_image_of_injective _ axis_injective]
    simp
  have he := E.complete S (axes_clique _) (complete_mass hd S hc)
  unfold S at he
  rw [Finset.sum_image axis_injective.injOn] at he
  exact he

structure TripleIndices (d:ℕ) where
  a : Fin d
  b : Fin d
  c : Fin d
  ab : a≠b
  ac : a≠c
  bc : b≠c

def indices {d:ℕ}(t:TripleIndices d) : Finset (Fin d) := {t.a,t.b,t.c}

theorem indices_card {d:ℕ}(t:TripleIndices d) : (indices t).card=3 := by
  simp [indices,t.ab,t.ac,t.bc]

/-- At most two coordinate axes have positive integer weight.  Extend
their support to a three-coordinate set and leave every outside weight
zero, using the complete standard-basis sum. -/
theorem choose_triple {d:ℕ}(hd:3≤d)(w:Fin d→ℤ)
    (h0:∀ i,0≤w i)(hs:(∑ i,w i)=2) :
    ∃ t:TripleIndices d, ∀ i,i∉indices t→w i=0 := by
  classical
  let T := (Finset.univ:Finset (Fin d)).filter (fun i=>0<w i)
  have hcardI : (T.card:ℤ)≤2 := by
    calc
      _ = ∑ i∈T,(1:ℤ) := by simp
      _ ≤ ∑ i∈T,w i := by
        apply Finset.sum_le_sum
        intro i hi
        have hh := (Finset.mem_filter.mp hi).2
        omega
      _ ≤ ∑ i,w i := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun i _ _=>h0 i)
      _ = 2 := hs
  have hcard : T.card≤3 := by
    have hh : T.card≤2 := by exact_mod_cast hcardI
    omega
  have hdc : 3≤(Finset.univ:Finset (Fin d)).card := by simpa using hd
  obtain ⟨U,hTU,_,hUcard⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ T) hcard hdc
  obtain ⟨a,b,c,hab,hac,hbc,hU⟩ := Finset.card_eq_three.mp hUcard
  let t : TripleIndices d := ⟨a,b,c,hab,hac,hbc⟩
  have hindices : U=indices t := hU
  refine ⟨t,?_⟩
  intro i hi
  have hn : ¬ 0<w i := by
    intro hpos
    have hm : i∈T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpos⟩
    apply hi
    rw [←hindices]
    exact hTU hm
  exact le_antisymm (le_of_not_gt hn) (h0 i)

def embedVal {d:ℕ}(t:TripleIndices d)(r:Ray3)(i:Fin d) : Fin 11 :=
  if i=t.a then r.1 else if i=t.b then r.2.1 else if i=t.c then r.2.2 else 5

theorem embed_a {d:ℕ}(t:TripleIndices d)(r:Ray3) : embedVal t r t.a=r.1 := by
  simp [embedVal]
theorem embed_b {d:ℕ}(t:TripleIndices d)(r:Ray3) : embedVal t r t.b=r.2.1 := by
  simp [embedVal,Ne.symm t.ab]
theorem embed_c {d:ℕ}(t:TripleIndices d)(r:Ray3) : embedVal t r t.c=r.2.2 := by
  simp [embedVal,Ne.symm t.ac,Ne.symm t.bc]
theorem embed_outside {d:ℕ}(t:TripleIndices d)(r:Ray3){i:Fin d}(hi:i∉indices t) :
    embedVal t r i=5 := by
  have ha : i≠t.a := fun h=>hi (by simp [indices,h])
  have hb : i≠t.b := fun h=>hi (by simp [indices,h])
  have hc : i≠t.c := fun h=>hi (by simp [indices,h])
  simp [embedVal,ha,hb,hc]

theorem embed_nonzero {d:ℕ}(t:TripleIndices d)(r:Ray3)(hr:good r) :
    ∃ i,embedVal t r i≠5 := by
  by_contra hn
  have hh (i:Fin d) : embedVal t r i=5 := by
    by_contra hne
    exact hn ⟨i,hne⟩
  have ha := hh t.a
  have hb := hh t.b
  have hc := hh t.c
  rw [embed_a] at ha
  rw [embed_b] at hb
  rw [embed_c] at hc
  apply hr
  rcases r with ⟨a,b,c⟩
  change a=5 at ha
  change b=5 at hb
  change c=5 at hc
  simp [z3,ha,hb,hc]

def embedRay {d:ℕ}(t:TripleIndices d)(r:Ray3)(hr:good r) : DirD d :=
  ⟨embedVal t r,embed_nonzero t r hr⟩

theorem dot_embed {d:ℕ}(t:TripleIndices d)(r s:Ray3)(hr:good r)(hs:good s) :
    dotD (embedRay t r hr) (embedRay t s hs)=dot3 r s := by
  classical
  unfold dotD
  change (∑ i:Fin d,coord (embedVal t r i)*coord (embedVal t s i))=dot3 r s
  calc
    _ = ∑ i∈indices t,coord (embedVal t r i)*coord (embedVal t s i) := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i hi hout
      rw [embed_outside t r hout]
      simp [coord]
    _ = _ := by
      simp [indices,embed_a,embed_b,embed_c,t.ab,t.ac,t.bc,dot3,add_assoc]

theorem embed_axis_ort {d:ℕ}(t:TripleIndices d)(r:Ray3)(hr:good r)
    {i:Fin d}(hi:i∉indices t) :
    dotD (embedRay t r hr) (axis i)=0 := by
  rw [dot_axis_right]
  change coord (embedVal t r i)=0
  rw [embed_outside t r hi]
  decide

theorem clique_trio {d:ℕ}{x y z:DirD d}
    (hxy:dotD x y=0)(hxz:dotD x z=0)(hyz:dotD y z=0) :
    IsClique {x,y,z} := by
  classical
  intro u hu v hv hne
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact (hne rfl).elim | assumption | rw [dotD_symm]; assumption

theorem clique_union {d:ℕ}{S T:Finset (DirD d)}
    (hs:IsClique S)(ht:IsClique T)
    (hcross:∀ x∈S,∀ y∈T,dotD x y=0) : IsClique (S∪T) := by
  classical
  intro x hx y hy hne
  rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
  · exact hs x hx y hy hne
  · exact hcross x hx y hy
  · exact (dotD_symm x y).trans (hcross y hy x hx)
  · exact ht x hx y hy hne

/-- Any three-ray basis supported on the chosen coordinates, together
with the outside coordinate axes, is a full d-element orthogonal set.
Its total seed weight is two, and all outside contributions vanish. -/
theorem embedded_triple_sum {d:ℕ}(hd:3≤d)
    (E:ExtractedWeights (maxTarget d) (fun u v=>dotD u v=0))
    (t:TripleIndices d)(hout:∀ i,i∉indices t→E.w (axis i)=0)
    (r s z:Ray3)(hr:good r)(hs:good s)(hz:good z)
    (hrs:dot3 r s=0)(hrz:dot3 r z=0)(hsz:dot3 s z=0) :
    E.w (embedRay t r hr)+E.w (embedRay t s hs)+E.w (embedRay t z hz)=2 := by
  classical
  let x := embedRay t r hr
  let y := embedRay t s hs
  let v := embedRay t z hz
  have hxy : dotD x y=0 := (dot_embed t r s hr hs).trans hrs
  have hxv : dotD x v=0 := (dot_embed t r z hr hz).trans hrz
  have hyv : dotD y v=0 := (dot_embed t s z hs hz).trans hsz
  have hne1 := orth_ne hxy
  have hne2 := orth_ne hxv
  have hne3 := orth_ne hyv
  let S : Finset (DirD d) := {x,y,v}
  let I := (Finset.univ:Finset (Fin d)) \ indices t
  let T : Finset (DirD d) := I.image axis
  have hScard : S.card=3 := by simp [S,hne1,hne2,hne3]
  have hIcard : I.card=d-3 := by
    unfold I
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),indices_card]
    simp
  have hTcard : T.card=d-3 := by
    unfold T
    rw [Finset.card_image_of_injective _ axis_injective,hIcard]
  have hcross : ∀ u∈S,∀ j∈T,dotD u j=0 := by
    intro u hu j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    have hio : i∉indices t := (Finset.mem_sdiff.mp hi).2
    change u∈({x,y,v}:Finset (DirD d)) at hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl|rfl
    · exact embed_axis_ort t r hr hio
    · exact embed_axis_ort t s hs hio
    · exact embed_axis_ort t z hz hio
  have hdisj : Disjoint S T := Finset.disjoint_left.mpr (fun u hu hj =>
    (ne_of_gt (dotD_pos u)) (hcross u hu u hj))
  have hcard : (S∪T).card=d := by
    rw [Finset.card_union_of_disjoint hdisj,hScard,hTcard]
    omega
  have hh := E.complete (S∪T)
    (clique_union (clique_trio hxy hxv hyv) (axes_clique I) hcross)
    (complete_mass (by omega) (S∪T) hcard)
  have hTzero : (∑ j∈T,E.w j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact hout i (Finset.mem_sdiff.mp hi).2
  rw [Finset.sum_union hdisj,hTzero,add_zero] at hh
  change E.w x+E.w y+E.w v=2
  simpa [S,hne1,hne2,hne3,add_assoc] using hh

/-- All maximally entangled pure states of rank at least three fail
one-PR simulation already for a finite set of binary rank-one PVMs.
The ambient finite setting set consists only of literal integer rays. -/
theorem max_entangled_no_one_PR (d:ℕ)(hd:3≤d) :
    ¬OnePR (maxTarget d) := by
  intro h
  obtain ⟨E⟩ := extract_weights (maxTarget d) (fun u v=>dotD u v=0)
    (fun u v huv=>(dotD_symm v u).trans huv)
    (fun u => ⟨max_diag_tf u,max_diag_ft u⟩)
    max_orthogonal_zero h
  obtain ⟨t,hout⟩ := choose_triple hd (fun i=>E.w (axis i))
    (fun i=>(E.bound (axis i)).1) (axis_sum_two (by omega) E)
  let W (r:Ray3) : ℤ := if hr:good r then E.w (embedRay t r hr) else 0
  have hW (r:Ray3)(hr:good r) : W r=E.w (embedRay t r hr) := by simp [W,hr]
  apply no_frame W
  refine ⟨?_,?_,?_⟩
  · intro r hr
    rw [hW r hr]
    exact E.bound _
  · intro r s hr hs hrs
    rw [hW r hr,hW s hs]
    exact E.pair _ _ ((dot_embed t r s hr hs).trans hrs)
  · intro r s z hr hs hz hrs hrz hsz
    rw [hW r hr,hW s hs,hW z hz]
    exact embedded_triple_sum hd E t hout r s z hr hs hz hrs hrz hsz

#print axioms max_entangled_no_one_PR
end BinaryOnePR
