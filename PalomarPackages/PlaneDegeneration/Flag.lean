module
public import MatroidBridge
@[expose] public section
namespace PlaneDeg.Plane
variable {P L : Type} [Fintype P] [DecidableEq P] [Fintype L] [DecidableEq L]
variable (G : Plane P L) {inf : Option L} {M N : Matroid P}
variable {p x y z : P}

def loopless (inf : Option L) (N : Matroid P) : Prop :=
  ∀ p∈G.visible inf, N.Indep ({p}:Set P)
def hasThree (N : Matroid P) : Prop := ∃ I : Finset P, I.card=3 ∧ N.Indep (I:Set P)

noncomputable def point (N : Matroid P) (p : P) : Finset P := clFin N {p}
noncomputable def flat (N : Matroid P) (p x : P) : Finset P := clFin N {p,x}

lemma point_sub (hN:N.E=(G.visible inf:Set P)) : point N p ⊆ G.visible inf :=
  G.clFin_ground hN
lemma flat_sub (hN:N.E=(G.visible inf:Set P)) : flat N p x ⊆ G.visible inf :=
  G.clFin_ground hN
lemma mem_point_of_visible (hN:N.E=(G.visible inf:Set P)) (hp:p∈G.visible inf) : p∈point N p := by
  exact clFin_contains (by simpa [hN] using hp) (by simp)
lemma mem_flat_left (hN:N.E=(G.visible inf:Set P)) (hp:p∈G.visible inf) (hx:x∈G.visible inf) : p∈flat N p x := by
  exact clFin_contains (by
    rw [hN]
    apply Finset.coe_subset.mpr
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl <;> assumption) (by simp)
lemma mem_flat_right (hN:N.E=(G.visible inf:Set P)) (hp:p∈G.visible inf) (hx:x∈G.visible inf) : x∈flat N p x := by
  exact clFin_contains (by
    rw [hN]
    apply Finset.coe_subset.mpr
    intro u hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at hu
    rcases hu with rfl|rfl <;> assumption) (by simp)
lemma point_sub_flat : point N p ⊆ flat N p x := clFin_mono (by simp)

lemma pair_iff_not_mem_point (hN:N.E=(G.visible inf:Set P)) (hl:G.loopless inf N)
    (hp:p∈G.visible inf) (hx:x∈G.visible inf) (hpx:p≠x) :
    N.Indep ({p,x}:Set P) ↔ x∉point N p := by
  refine ⟨fun hi hc => ?_, fun h => pair_indep_of_outside (hl p hp) (by simpa [hN] using hx) h⟩
  have hI : N.Indep (({p,x}:Finset P):Set P) := by simpa using hi
  have hsub : ({p,x}:Finset P) ⊆ point N p := by
    intro w hw
    simp only [Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact G.mem_point_of_visible hN hp
    · exact hc
  have hc' := indep_card_le_cl hI hsub
  simp [hpx] at hc'

lemma point_eq_of_mem (hN:N.E=(G.visible inf:Set P)) (hl:G.loopless inf N)
    (hp:p∈G.visible inf) (hx:x∈point N p) : point N x = point N p :=
  singleton_cl_eq (hl p hp) (hl x (G.point_sub hN hx)) hx

lemma point_pair_dep (hN:N.E=(G.visible inf:Set P)) (hl:G.loopless inf N)
    (hp:p∈G.visible inf) (hx:x∈point N p) (hy:y∈point N p) (hxy:x≠y) :
    ¬ N.Indep ({x,y}:Set P) := by
  intro hi
  have he := G.point_eq_of_mem hN hl hp hx
  exact ((G.pair_iff_not_mem_point hN hl (G.point_sub hN hx) (G.point_sub hN hy) hxy).mp hi) (he.symm ▸ hy)

lemma flat_eq_of_mem (hN:N.E=(G.visible inf:Set P)) (hl:G.loopless inf N)
    (hp:p∈G.visible inf) (hx:x∈G.visible inf) (hxp:x∉point N p)
    (hy:y∈flat N p x) (hyp:y∉point N p) : flat N p y = flat N p x := by
  have hpp := G.mem_point_of_visible hN hp
  have hpx : p≠x := fun h => hxp (h ▸ hpp)
  have hpy : p≠y := fun h => hyp (h ▸ hpp)
  exact pair_cl_eq ((G.pair_iff_not_mem_point hN hl hp hx hpx).mpr hxp)
    ((G.pair_iff_not_mem_point hN hl hp (G.flat_sub hN hy) hpy).mpr hyp) hpx hpy hy

lemma flat_eq_by_pair (hN:N.E=(G.visible inf:Set P)) (hl:G.loopless inf N)
    (hp:p∈G.visible inf) (hx:x∈G.visible inf) (hxp:x∉point N p)
    (hy:y∈point N p) (hz:z∈flat N p x) (hzp:z∉point N p) :
    N.Indep ({y,z}:Set P) ∧ flat N y z = flat N p x := by
  have he := G.point_eq_of_mem hN hl hp hy
  have hyz : y≠z := fun h => hzp (h ▸ hy)
  have hp' := G.mem_point_of_visible hN hp
  have hpx : p≠x := fun h => hxp (h ▸ hp')
  have hind : N.Indep ({y,z}:Set P) :=
    (G.pair_iff_not_mem_point hN hl (G.point_sub hN hy) (G.flat_sub hN hz) hyz).mpr (he.symm ▸ hzp)
  refine ⟨hind, ?_⟩
  apply clFin_eq_of_indep_card (by simpa using (G.pair_iff_not_mem_point hN hl hp hx hpx).mpr hxp)
    (by simpa using hind) (by simp [hpx,hyz])
  intro u hu
  simp only [Finset.mem_insert,Finset.mem_singleton] at hu
  rcases hu with rfl|rfl
  · exact point_sub_flat hy
  · exact hz

noncomputable def flagColor (P0 F : Finset P) (x : P) : Fin 3 :=
  if x∈P0 then 0 else if x∈F then 1 else 2

omit [Fintype P] in
lemma flag_zero_iff {P0 F : Finset P} {u:P} : flagColor P0 F u=0 ↔ u∈P0 := by
  by_cases h : u∈P0 <;> by_cases h' : u∈F <;> simp [flagColor,h,h']
omit [Fintype P] in
lemma flag_one_iff {P0 F : Finset P} {u:P} : flagColor P0 F u=1 ↔ u∈F ∧ u∉P0 := by
  by_cases h : u∈P0 <;> by_cases h' : u∈F <;> simp [flagColor,h,h']
omit [Fintype P] in
lemma flag_two_iff {P0 F : Finset P} {u:P} (hP:P0⊆F) : flagColor P0 F u=2 ↔ u∉F := by
  by_cases h : u∈P0
  · simp [flagColor,h,hP h]
  · by_cases h' : u∈F <;> simp [flagColor,h,h']

lemma flag_classes {P0 F : Finset P} (hP:P0⊆F) (hF:F⊆G.visible inf) :
    G.colorClass inf (flagColor P0 F) 0=P0 ∧
    G.colorClass inf (flagColor P0 F) 1=F\P0 ∧
    G.colorClass inf (flagColor P0 F) 2=G.visible inf\F := by
  refine ⟨?_,?_,?_⟩
  · ext u
    simp [colorClass,flag_zero_iff]
    exact fun hu => hF (hP hu)
  · ext u
    simp [colorClass,flag_one_iff]
    exact fun h _ => hF h
  · ext u
    simp [colorClass,flag_two_iff hP]

lemma flag_usesAll (hN:N.E=(G.visible inf:Set P)) (h3:hasThree N)
    (hp:p∈G.visible inf) (hx:x∈G.visible inf) (hxp:x∉point N p) :
    G.usesAll inf (flagColor (point N p) (flat N p x)) := by
  have hpp := G.mem_point_of_visible hN hp
  have hpx : p≠x := fun h => hxp (h ▸ hpp)
  obtain ⟨z,hz,hzf⟩ := G.rank3_outside_pair hN h3 hpx
  intro i
  fin_cases i
  · exact ⟨p,hp,flag_zero_iff.mpr hpp⟩
  · exact ⟨x,hx,flag_one_iff.mpr ⟨G.mem_flat_right hN hp hx,hxp⟩⟩
  · exact ⟨z,hz,(flag_two_iff point_sub_flat).mpr hzf⟩

lemma flag_no_ordered_rainbow (hM:G.orig inf M) (hNM:weakLE N M)
    (hN:N.E=(G.visible inf:Set P)) (hl:G.loopless inf N)
    (hp:p∈G.visible inf) (hx:x∈G.visible inf) (hxp:x∉point N p)
    {l:L} {a b c:P} (ha:a∈G.slice inf l) (hb:b∈G.slice inf l) (hc:c∈G.slice inf l)
    (haP:a∈point N p) (hbF:b∈flat N p x) (hbP:b∉point N p) (hcF:c∉flat N p x) : False := by
  obtain ⟨hi,he⟩ := G.flat_eq_by_pair hN hl hp hx hxp haP hbF hbP
  have hc' : c∉flat N a b := by rw [he]; exact hcF
  have hci : N.Indep ({a,b,c}:Set P) := triple_indep_of_outside hi (by simpa [hN] using G.slice_sub hc) hc'
  have hab : a≠b := fun h => hbP (h ▸ haP)
  have hac : a≠c := fun h => hcF (h ▸ point_sub_flat haP)
  have hbc : b≠c := fun h => hcF (h ▸ hbF)
  exact G.triple_not_indep_of_line hM hab hac hbc ha hb hc (hNM _ hci)

lemma distinct_fin3_permute {a b c : Fin 3} (hab:a≠b) (hac:a≠c) (hbc:b≠c) :
    (a=0 ∧ b=1 ∧ c=2) ∨ (a=0 ∧ c=1 ∧ b=2) ∨
    (b=0 ∧ a=1 ∧ c=2) ∨ (b=0 ∧ c=1 ∧ a=2) ∨
    (c=0 ∧ a=1 ∧ b=2) ∨ (c=0 ∧ b=1 ∧ a=2) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

lemma flag_rainbowFree (hM:G.orig inf M) (hNM:weakLE N M)
    (hN:N.E=(G.visible inf:Set P)) (hl:G.loopless inf N)
    (hp:p∈G.visible inf) (hx:x∈G.visible inf) (hxp:x∉point N p) :
    G.rainbowFree inf (flagColor (point N p) (flat N p x)) := by
  intro l _ a ha b hb c hc
  by_contra h
  push Not at h
  have hh := distinct_fin3_permute h.1 h.2.1 h.2.2
  have bad {a b c:P} (ha:a∈G.slice inf l) (hb:b∈G.slice inf l) (hc:c∈G.slice inf l)
      (h0:flagColor (point N p) (flat N p x) a=0)
      (h1:flagColor (point N p) (flat N p x) b=1)
      (h2:flagColor (point N p) (flat N p x) c=2) : False :=
    G.flag_no_ordered_rainbow hM hNM hN hl hp hx hxp ha hb hc
      (flag_zero_iff.mp h0) (flag_one_iff.mp h1).1 (flag_one_iff.mp h1).2 ((flag_two_iff point_sub_flat).mp h2)
  rcases hh with hh|hh|hh|hh|hh|hh
  · exact bad ha hb hc hh.1 hh.2.1 hh.2.2
  · exact bad ha hc hb hh.1 hh.2.1 hh.2.2
  · exact bad hb ha hc hh.1 hh.2.1 hh.2.2
  · exact bad hb hc ha hh.1 hh.2.1 hh.2.2
  · exact bad hc ha hb hh.1 hh.2.1 hh.2.2
  · exact bad hc hb ha hh.1 hh.2.1 hh.2.2

def ColorTheorem (inf:Option L) : Prop := ∀ c:P→Fin 3, G.rainbowFree inf c →
  G.usesAll inf c → G.colorShape inf c

lemma flag_shape (hColor:G.ColorTheorem inf) (hM:G.orig inf M) (hNM:weakLE N M)
    (hN:N.E=(G.visible inf:Set P)) (hl:G.loopless inf N)
    (h3:hasThree N) (hp:p∈G.visible inf) (hx:x∈G.visible inf) (hxp:x∉point N p)
    (hbig:1<(point N p).card) :
    (∃ l:L, active inf l ∧ point N p=G.visible inf\G.slice inf l) ∨
    (∃ z:P, flat N p x\point N p={z}) ∨
    (∃ z:P, G.visible inf\flat N p x={z}) ∨
    (∃ l:L, active inf l ∧ flat N p x\point N p=G.visible inf\G.slice inf l) ∨
    (∃ l:L, active inf l ∧ flat N p x=G.slice inf l) := by
  let c := flagColor (point N p) (flat N p x)
  have hs := hColor c (G.flag_rainbowFree hM hNM hN hl hp hx hxp) (G.flag_usesAll hN h3 hp hx hxp)
  obtain ⟨h0,h1,h2⟩ := G.flag_classes point_sub_flat (G.flat_sub hN)
  have h0' : G.colorClass inf c 0=point N p := h0
  have h1' : G.colorClass inf c 1=flat N p x\point N p := h1
  have h2' : G.colorClass inf c 2=G.visible inf\flat N p x := h2
  rcases hs with ⟨z,_,hz⟩ | ⟨l,hl',i,hi⟩
  · have hc : c z=0 ∨ c z=1 ∨ c z=2 := by omega
    rcases hc with hc|hc|hc
    · rw [hc,h0'] at hz
      simp [hz] at hbig
    · rw [hc,h1'] at hz
      exact Or.inr (Or.inl ⟨z,hz⟩)
    · rw [hc,h2'] at hz
      exact Or.inr (Or.inr (Or.inl ⟨z,hz⟩))
  · have hc : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases hc with hc|hc|hc
    · rw [hc,h0'] at hi
      exact Or.inl ⟨l,hl',hi⟩
    · rw [hc,h1'] at hi
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨l,hl',hi⟩)))
    · rw [hc,h2'] at hi
      have he : flat N p x=G.slice inf l := by
        ext z
        have hz := Finset.ext_iff.mp hi z
        simp only [Finset.mem_sdiff] at hz
        have hF := G.flat_sub hN (inf:=inf) (p:=p) (x:=x)
        have hL := G.slice_sub (inf:=inf) (l:=l)
        constructor
        · intro h
          have hv := hF h
          by_contra hn
          exact ((hz.mpr ⟨hv,hn⟩).2) h
        · intro h
          have hv := hL h
          by_contra hn
          exact ((hz.mp ⟨hv,hn⟩).2) h
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨l,hl',he⟩)))
end PlaneDeg.Plane
