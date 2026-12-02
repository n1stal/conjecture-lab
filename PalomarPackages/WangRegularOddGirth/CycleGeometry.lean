module
public import OddWalk
public import WangFourierDefs
@[expose] public section
namespace WangRegular
open SimpleGraph
noncomputable section
variable {V:Type*} (G:SimpleGraph V)

lemma odd_sum_split {a b : ℕ} (h : Odd (a+b)) : Odd a ∨ Odd b := by
  simp only [Nat.odd_iff] at *
  omega

abbrev cycleVertex {v:V} (p:G.Walk v v) {m:ℕ} (i:Fin (2*m+1)) : V :=
  p.getVert i.val

lemma cycle_arcs {v:V} (p:G.Walk v v) {m:ℕ}
    (hl:p.length=2*m+1) (i j:Fin (2*m+1)) :
    ∃ a b : G.Walk (cycleVertex G p i) (cycleVertex G p j),
      a.length=i.val-j.val+(j.val-i.val) ∧
      b.length=(2*m+1)-(i.val-j.val+(j.val-i.val)) := by
  suffices H : ∀ i j:Fin (2*m+1), i.val≤j.val →
      ∃ a b: G.Walk (cycleVertex G p i) (cycleVertex G p j),
      a.length=j.val-i.val ∧ b.length=(2*m+1)-(j.val-i.val) by
    rcases le_total i.val j.val with h|h
    · obtain ⟨a,b,ha,hb⟩:=H i j h
      refine ⟨a,b,?_,?_⟩ <;> omega
    · obtain ⟨a,b,ha,hb⟩:=H j i h
      refine ⟨a.reverse,b.reverse,?_,?_⟩ <;> rw [Walk.length_reverse] <;> omega
  intro a b h
  have ha:a.val<p.length:=by rw [hl]; exact a.isLt
  have hb:b.val<p.length:=by rw [hl]; exact b.isLt
  let x := (p.drop a.val).take (b.val-a.val)
  have hx:(p.drop a.val).getVert (b.val-a.val)= p.getVert b.val:=by
    rw [Walk.drop_getVert,show a.val+(b.val-a.val)=b.val by omega]
  refine ⟨x.copy rfl hx,((p.drop b.val).append (p.take a.val)).reverse,?_,?_⟩
  · rw [Walk.length_copy]
    dsimp [x]
    rw [Walk.take_length,Walk.drop_length,Nat.min_eq_left (show b.val-a.val≤p.length-a.val by omega)]
  · rw [Walk.length_reverse,Walk.length_append,Walk.drop_length,Walk.take_length,
      Nat.min_eq_left (show a.val≤p.length by omega)]
    omega

lemma cycle_reachable {v:V} (p:G.Walk v v) {m:ℕ} (hl:p.length=2*m+1)
    (i j:Fin (2*m+1)): G.Reachable (cycleVertex G p i) (cycleVertex G p j) := by
  obtain ⟨a,_,_,_⟩:=cycle_arcs G p hl i j
  exact a.reachable

lemma cycle_isometric {v:V} (p:G.Walk v v) {m:ℕ} (hl:p.length=2*m+1)
    (hm:NoShortOddWalk G p.length) (i j:Fin (2*m+1)) :
    G.dist (cycleVertex G p i) (cycleVertex G p j)=cycDist i j := by
  obtain ⟨a,b,ha,hb⟩:=cycle_arcs G p hl i j
  obtain ⟨w,hw⟩:=a.reachable.exists_walk_length_eq_dist
  have hul:=G.dist_le a
  have hur:=G.dist_le b
  unfold cycDist
  apply le_antisymm
  · exact le_min (ha ▸ hul) (hb ▸ hur)
  · by_contra h
    have hs:w.length<a.length ∧ w.length<b.length:=by omega
    have hsum:a.length+b.length=p.length:=by
      have hlt:=i.isLt
      have hrt:=j.isLt
      omega
    let w₁:=w.append a.reverse
    let w₂:=w.append b.reverse
    have h₁:w₁.length=w.length+a.length:=by simp [w₁]
    have h₂:w₂.length=w.length+b.length:=by simp [w₂]
    have hodd:Odd w₁.length ∨ Odd w₂.length:=by
      simp only [Nat.odd_iff]
      omega
    rcases hodd with h₁'|h₂'
    · have :=hm _ w₁ h₁'
      omega
    · have :=hm _ w₂ h₂'
      omega

lemma cycle_neighbor_distance_two {v:V} (p:G.Walk v v) {m:ℕ} (hl:p.length=2*m+1)
    (hm:NoShortOddWalk G p.length) (hm2:2≤m) (i j:Fin (2*m+1))
    (hne:i≠j) (x:V) (hi:G.Adj (cycleVertex G p i) x)
    (hj:G.Adj (cycleVertex G p j) x):
    cycDist i j=2 := by
  obtain ⟨a,b,ha,hb⟩:=cycle_arcs G p hl i j
  have hne':i.val≠j.val:=fun h=>hne (Fin.ext h)
  let w:=hi.toWalk.append hj.symm.toWalk
  let w₁:=w.append a.reverse
  let w₂:=w.append b.reverse
  have hw:w.length=2:=by simp [w]
  have h₁:w₁.length=2+a.length:=by simp [w₁,hw]
  have h₂:w₂.length=2+b.length:=by simp [w₂,hw]
  have hsum:a.length+b.length=p.length:=by
    have hlt:=i.isLt
    have hrt:=j.isLt
    omega
  have hpos : 0<a.length ∧ 0<b.length := by
    have hlt:=i.isLt
    have hrt:=j.isLt
    omega
  have hodd:Odd w₁.length ∨ Odd w₂.length:=by simp only [Nat.odd_iff];omega
  unfold cycDist
  rcases hodd with h₁'|h₂'
  · have :=hm _ w₁ h₁'
    simp only [Nat.odd_iff] at h₁'
    omega
  · have :=hm _ w₂ h₂'
    simp only [Nat.odd_iff] at h₂'
    omega

lemma cycDist_symm {g:ℕ} (i j:Fin g):cycDist i j=cycDist j i:=by
  unfold cycDist
  congr 1 <;> omega

lemma cycle_no_three {m:ℕ} (i j k:Fin (2*m+1))
    (hij:cycDist i j=2) (hik:cycDist i k=2) (hjk:cycDist j k=2): False:=by
  suffices h : ∀ a b c:Fin (2*m+1), a.val≤b.val→b.val≤c.val→
      cycDist a b=2→cycDist a c=2→cycDist b c=2→False by
    rcases le_total i.val j.val with h₁|h₁
    · rcases le_total j.val k.val with h₂|h₂
      · exact h i j k h₁ h₂ hij hik hjk
      · rcases le_total i.val k.val with h₃|h₃
        · exact h i k j h₃ h₂ hik hij (cycDist_symm j k ▸ hjk)
        · exact h k i j h₃ h₁ (cycDist_symm i k ▸ hik) (cycDist_symm j k ▸ hjk) hij
    · rcases le_total i.val k.val with h₂|h₂
      · exact h j i k h₁ h₂ (cycDist_symm i j ▸ hij) hjk hik
      · rcases le_total j.val k.val with h₃|h₃
        · exact h j k i h₃ h₂ hjk (cycDist_symm i j ▸ hij) (cycDist_symm i k ▸ hik)
        · exact h k j i h₃ h₁ (cycDist_symm j k ▸ hjk) (cycDist_symm i k ▸ hik) (cycDist_symm i j ▸ hij)
  intro a b c hab hbc h₁ h₂ h₃
  have hc:=c.isLt
  unfold cycDist at h₁ h₂ h₃
  omega

#print axioms cycle_isometric
#print axioms cycle_neighbor_distance_two
#print axioms cycle_no_three
end
end WangRegular
