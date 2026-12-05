module
public import SSNearTail
@[expose] public section

namespace SimonovitsSos
open Finset
open scoped Classical
open NearModel

structure NearDatum (n : ℕ) (R S : Finset ℕ) where
  P : Finset ℕ
  longest : Longest S P
  near : 9*S.card<10*P.card
  hit : n.sqrt≤S.card ∨ (P∩R).Nonempty
  d : ℕ
  r : ℕ
  b : ℕ
  pos : 0<d
  res : r<d
  rep : P=nativeAP d r b P.card

lemma nearDatum_exists {n : ℕ} {R S : Finset ℕ} (h : NearCount n R S)
    (hbig : 128≤S.card) : Nonempty (NearDatum n R S) := by
  obtain ⟨P,hP,hn,hh⟩:=h
  have hcard:2≤P.card := by omega
  obtain ⟨d,r,b,hd,hr,he⟩:=prog_native_rep hP.2.1 hcard
  exact ⟨⟨P,hP,hn,hh,d,r,b,hd,hr,he⟩⟩

/-- Exact near-row endpoint using finite native buckets and dyadic induction.
    The bounded-smallest-row case is treated by the independent pencil bound. -/
theorem near_total : ∃ C : ℕ, ∀ n (F : Finset (Finset ℕ)), Admissible n F →
    ∀ R∈F, (∀ S∈F,R.card≤S.card) → 128≤R.card →
    (F.filter (fun S => NearCount n R S)).card ≤ C*(n+1)*(n.sqrt+1) := by
  refine ⟨240000,?_⟩
  intro n F hF R hR hmin hRbig
  let G := F.filter (fun S=>NearCount n R S)
  have hsub : G⊆F := Finset.filter_subset _ _
  have hG : Admissible n G := subfamily hF hsub
  let chooseData : ∀ S : Finset ℕ,S∈G→NearDatum n R S := fun S hS=>
    Classical.choice (nearDatum_exists (Finset.mem_filter.mp hS).2 (hRbig.trans (hmin S (hsub hS))))
  let P : Finset ℕ→Finset ℕ := fun S=>if hS:S∈G then (chooseData S hS).P else ∅
  let d : Finset ℕ→ℕ := fun S=>if hS:S∈G then (chooseData S hS).d else 1
  let r : Finset ℕ→ℕ := fun S=>if hS:S∈G then (chooseData S hS).r else 0
  let b : Finset ℕ→ℕ := fun S=>if hS:S∈G then (chooseData S hS).b else 0
  let M : NearModel G := {
    P := P
    d := d
    r := r
    b := b
    longest := by intro S hS; simpa [P,hS] using (chooseData S hS).longest
    near := by intro S hS; simpa [P,hS] using (chooseData S hS).near
    pos := by intro S hS; simpa [d,hS] using (chooseData S hS).pos
    res := by intro S hS; simpa [d,r,hS] using (chooseData S hS).res
    rep := by intro S hS; simpa [P,d,r,b,hS] using (chooseData S hS).rep }
  have hcases : ∀ S∈G,n.sqrt≤S.card ∨ (M.P S∩R).Nonempty := by
    intro S hS
    have h := (chooseData S hS).hit
    simpa [M,P,hS] using h
  let Gs:=G.filter (fun S=>S.card<n.sqrt)
  let Gl:=G.filter (fun S=>n.sqrt≤S.card)
  have hGs : Gs⊆G := Finset.filter_subset _ _
  have hGl : Gl⊆G := Finset.filter_subset _ _
  let Ms:=M.restrict hGs
  let Ml:=M.restrict hGl
  have h1 := Ms.near_small_total (subfamily hG hGs) R (by
    intro S hS
    have h := hcases S (hGs hS)
    exact h.resolve_left (not_le_of_gt (Finset.mem_filter.mp hS).2))
    (fun S hS=>hmin S (hsub (hGs hS))) hRbig (fun S hS=>(Finset.mem_filter.mp hS).2)
  have h2 := Ml.near_large_total (subfamily hG hGl) (fun S hS=>(Finset.mem_filter.mp hS).2)
    (fun S hS=>hRbig.trans (hmin S (hsub (hGl hS))))
  have hsum : Gs.card+Gl.card=G.card := by
    simpa [Gs,Gl,Nat.not_lt] using Finset.card_filter_add_card_filter_not (s:=G) (fun S=>S.card<n.sqrt)
  change G.card≤240000*(n+1)*(n.sqrt+1)
  rw [←hsum]
  calc
    Gs.card+Gl.card≤230400*n*(n.sqrt+1)+800*n*(n.sqrt+1) := Nat.add_le_add h1 h2
    _=231200*n*(n.sqrt+1) := by ring
    _≤240000*(n+1)*(n.sqrt+1) := by nlinarith

end SimonovitsSos
