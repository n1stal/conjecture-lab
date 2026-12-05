module
public import FSSFreeEdge
public import FSSFactorReconstruct
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical

section FineEdge

variable {q : ℕ} {V : Fin q → Type*} [∀i,Fintype (V i)]
variable [∀i,DecidableEq (V i)] (head : ∀i,V i)

/-- Either orientation of the free block can be chosen to disagree at any
specified actual original coordinate, not just at the orientation head. -/
theorem exists_free_disagree (x : Input V head) (c : Fin q → Bool)
    (i : Fin q) (v : V i) (b : Bool) :
    ∃ a, EdgeWord i c a ∧ assemble head x a i v ≠ b := by
  classical
  have h0 : EdgeWord i c (freeWord i c false) := edgeWord_freeWord i c false
  have h1 : EdgeWord i c (freeWord i c true) := edgeWord_freeWord i c true
  by_cases he : assemble head x (freeWord i c false) i v = b
  · refine ⟨freeWord i c true,h1,?_⟩
    intro hbad
    have hh := he.trans hbad.symm
    by_cases hv : v=head i
    · simp [assemble,hv] at hh
    · have heq : x i ⟨v,hv⟩ = !(x i ⟨v,hv⟩) := by
        simpa [assemble,hv,flipBit] using hh
      cases x i ⟨v,hv⟩ <;> simp_all
  · exact ⟨freeWord i c false,h0,he⟩

variable (F : Finset (Word V)) (tail : Fin q)
variable (j : Input V head → Fin q) (c : Input V head → Fin q → Bool)
variable (hSlice : ∀ x a, a∈slice head F x ↔ EdgeWord (j x) (c x) a)
variable (hFine : ∀ h, h≠tail → ∀ i, i≠h → ∃ v : V i,
  ∀ u∈F, ∀ w∈F, (∀ z : V h, u h z ≠ w h z) → u i v = w i v)

include hSlice hFine

/-- The unique fine interval avoiding a non-tail group supplies a marker in
every other group. If x is free at i, opposite unchanged orientations in
non-tail h are impossible, since the free bit of x can violate that marker. -/
theorem r1_fine_forbids {x y : Input V head} {i h : Fin q}
    {b : Fin q → Bool} (hx : j x=i) (hh : h≠tail) (hih : i≠h)
    (hxy : x h=y h) (hb : EdgeWord (j y) (c y) b)
    (hbits : c x h ≠ b h) : False := by
  obtain ⟨v,hv⟩ := hFine h hh i hih
  obtain ⟨a,ha,hd⟩ := exists_free_disagree head x (c x) i v
    (assemble head y b i v)
  have ha' : EdgeWord (j x) (c x) a := by simpa [hx] using ha
  have hu : assemble head x a∈F := (mem_slice head).mp ((hSlice x a).mpr ha')
  have hw : assemble head y b∈F := (mem_slice head).mp ((hSlice y b).mpr hb)
  apply hd
  apply hv _ hu _ hw
  intro z he
  have hcontra := (blockAgree_assemble head x y a b h).mp ⟨z,he⟩
  rcases hcontra with hbad | hbad
  · exact hbad hxy
  · exact hbits ((ha h hih.symm).symm.trans hbad)

variable (htail : ∀ x y : Input V head, x tail=y tail)
variable (hlocal : ∀ x y i, SameOff x y i → ∀ a b,
  EdgeWord (j x) (c x) a → EdgeWord (j y) (c y) b →
  OneDiffOn (univ.erase i) a b)

include hlocal in
/-- Only the update coordinate and the singleton tail can exchange free label. -/
theorem r1_label_switch (x y : Input V head) (i : Fin q)
    (hxy : SameOff x y i) (hne : j x≠j y) :
    (j x=i ∧ j y=tail) ∨ (j x=tail ∧ j y=i) := by
  have hstep := (edge_labels_local (c x) (c y) (hlocal x y i hxy)).1 hne
  rcases hstep with hx | hy
  · left
    refine ⟨hx,?_⟩
    by_contra hnt
    have hih : i≠j y := by simpa [hx] using hne
    let b := freeWord (j y) (c y) (!(c x (j y)))
    have hb : EdgeWord (j y) (c y) b := edgeWord_freeWord _ _ _
    have hbne : c x (j y) ≠ b (j y) := by
      change c x (j y) ≠ freeWord (j y) (c y) (!(c x (j y))) (j y)
      rw [freeWord_at]
      cases c x (j y) <;> decide
    exact r1_fine_forbids head F tail j c hSlice hFine hx hnt hih
      (hxy _ hih.symm) hb hbne
  · right
    refine ⟨?_,hy⟩
    by_contra hnt
    have hih : i≠j x := by simpa [hy] using hne.symm
    let a := freeWord (j x) (c x) (!(c y (j x)))
    have ha : EdgeWord (j x) (c x) a := edgeWord_freeWord _ _ _
    have hane : c y (j x) ≠ a (j x) := by
      change c y (j x) ≠ freeWord (j x) (c x) (!(c y (j x))) (j x)
      rw [freeWord_at]
      cases c y (j x) <;> decide
    exact r1_fine_forbids head F tail j c hSlice hFine hy hnt hih
      (hxy _ hih.symm).symm ha hane

/-- When both edges are free at the update input, no other non-tail fixed
orientation is allowed to flip. -/
theorem r1_samefree_fixed (x y : Input V head) (i h : Fin q)
    (hxy : SameOff x y i) (hx : j x=i) (hy : j y=i)
    (hht : h≠tail) (hhi : h≠i) : c x h=c y h := by
  by_contra hbad
  exact r1_fine_forbids head F tail j c hSlice hFine hx hht hhi.symm
    (hxy h hhi) (edgeWord_center (j y) (c y)) hbad

include hlocal in
/-- Free-label occurrence away from the tail depends only on that label's
own quotient input. -/
theorem r1_label_dep (h : Fin q) (hht : h≠tail)
    (x y : Input V head) (hxy : x h=y h) : (j x=h ↔ j y=h) := by
  classical
  let f : Input V head → Bool := fun z => decide (j z=h)
  have hloc : ∀ i∉({h} : Finset (Fin q)), ∀ u v,
      SameOff u v i → f u=f v := by
    intro i hi u v huv
    have hih : i≠h := by simpa using hi
    by_cases he : j u=j v
    · simp [f,he]
    · rcases r1_label_switch head F tail j c hSlice hFine hlocal u v i huv he with h₁ | h₂
      · have hu : j u≠h := by rw [h₁.1]; exact hih
        have hv : j v≠h := by rw [h₁.2]; exact hht.symm
        simp [f,hu,hv]
      · have hu : j u≠h := by rw [h₂.1]; exact hht.symm
        have hv : j v≠h := by rw [h₂.2]; exact hih
        simp [f,hu,hv]
  have he := depends_only f ({h} : Finset (Fin q)) hloc
    (x:=x) (y:=y) (by
      intro i hi
      have hih : i=h := by simpa using hi
      subst i
      exact hxy)
  change decide (j x=h) = decide (j y=h) at he
  by_cases hx : j x=h <;> by_cases hy : j y=h <;> simp_all

include hlocal in
/-- At most one non-tail free label occurs anywhere. -/
theorem r1_unique_nontail (x y : Input V head) (hx : j x≠tail) (hy : j y≠tail) :
    j x=j y := by
  classical
  by_contra hne
  let z := patch x y ({j y} : Finset (Fin q))
  have hzx : x (j x)=z (j x) := by simp [z,patch,hne]
  have hzy : y (j y)=z (j y) := by simp [z,patch]
  have h₁ := (r1_label_dep head F tail j c hSlice hFine hlocal (j x) hx x z hzx).mp rfl
  have h₂ := (r1_label_dep head F tail j c hSlice hFine hlocal (j y) hy y z hzy).mp rfl
  exact hne (h₁.symm.trans h₂)

end FineEdge

/-- Full coarse r=1 factorization. The hypothesis hFine is proved from the
unique fine cyclic interval avoiding any non-tail coarse block. -/
theorem r1_factor {q : ℕ} (hq : 3≤q) {V : Fin q → Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)] (head : ∀i,V i)
    (F : Finset (Word V)) (tail : Fin q)
    (htail : ∀ x y : Input V head,x tail=y tail)
    (j : Input V head → Fin q) (c : Input V head → Fin q → Bool)
    (hSlice : ∀ x a,a∈slice head F x ↔ EdgeWord (j x) (c x) a)
    (hlocal : ∀ x y i,SameOff x y i → ∀ a b,
      EdgeWord (j x) (c x) a → EdgeWord (j y) (c y) b →
      OneDiffOn (univ.erase i) a b)
    (hFine : ∀ h,h≠tail → ∀ i,i≠h → ∃ v : V i,
      ∀ u∈F,∀ w∈F,(∀ z : V h,u h z≠w h z) → u i v=w i v) :
    ∃ a : Fin q, a≠tail ∧
      ∃ H : ∀ i,Finset (V i→Bool), ∃ G : Finset (V a⊕V tail→Bool),
      (∀ i∈univ \ ({a,tail} : Finset (Fin q)), ComplementSelector (H i)) ∧
      ComplementSelector G ∧
      ∀ w,w∈F ↔ (∀ i∈univ \ ({a,tail} : Finset (Fin q)),w i∈H i) ∧
        pairWord a tail w∈G := by
  classical
  have ha : ∃ a : Fin q,a≠tail ∧ ∀ x : Input V head,j x=a ∨ j x=tail := by
    by_cases hh : ∃x : Input V head,j x≠tail
    · obtain ⟨x,hx⟩ := hh
      refine ⟨j x,hx,?_⟩
      intro y
      by_cases hy : j y=tail
      · exact Or.inr hy
      · exact Or.inl (r1_unique_nontail head F tail j c hSlice hFine hlocal y x hy hx)
    · have he : ∀ x : Input V head,j x=tail := by simpa using hh
      have hsome : ∃ a : Fin q,a≠tail := by
        by_cases h0 : tail.val=0
        · refine ⟨⟨1,by omega⟩,?_⟩
          intro hbad
          have := congrArg Fin.val hbad
          simp at this
          omega
        · refine ⟨⟨0,by omega⟩,?_⟩
          intro hbad
          apply h0
          have heq := congrArg Fin.val hbad
          simpa using heq.symm
      obtain ⟨a,hat⟩ := hsome
      exact ⟨a,hat,fun x => Or.inr (he x)⟩
  obtain ⟨a,hat,hRange⟩ := ha
  let T : Finset (Fin q) := univ \ ({a,tail} : Finset (Fin q))
  have haT : a∉T := by simp [T]
  have htT : tail∉T := by simp [T]
  have hT : ∀ i∈T,i≠a ∧ i≠tail := by
    intro i hi
    simpa [T] using hi
  have hCoreLocal : ∀ h∈T, ∀ i, i≠h → ∀ x y : Input V head,
      SameOff x y i → c x h=c y h := by
    intro h hh i hih x y hxy
    have hh' := hT h hh
    have hjx : h≠j x := by
      rcases hRange x with hx|hx <;> simp_all
    have hjy : h≠j y := by
      rcases hRange y with hy|hy <;> simp_all
    by_cases hfix : j x≠i ∨ j y≠i
    · exact (edge_labels_local (c x) (c y) (hlocal x y i hxy)).2.1
        hfix h hih.symm hjx hjy
    · push_neg at hfix
      exact r1_samefree_fixed head F tail j c hSlice hFine x y i h
        hxy hfix.1 hfix.2 hh'.2 hih.symm
  have hCore : ∀ h∈T, ∀ x y : Input V head,x h=y h → c x h=c y h := by
    intro h hh x y hxy
    exact depends_only (fun z=>c z h) ({h} : Finset (Fin q))
      (fun i hi u v huv => hCoreLocal h hh i (by simpa using hi) u v huv)
      (x:=x) (y:=y) (by
        intro i hi
        have he : i=h := by simpa using hi
        subst i
        exact hxy)
  let pick : Input V head → Bool := fun x => decide (j x=tail)
  let val : Input V head → Bool := fun x => c x (if pick x then a else tail)
  have hLabelLocal : ∀ i, i≠a → i≠tail → ∀ x y : Input V head,
      SameOff x y i → j x=j y := by
    intro i hia hit x y hxy
    by_contra hne
    have hh := r1_label_switch head F tail j c hSlice hFine hlocal x y i hxy hne
    have hx : j x≠i := by
      rcases hRange x with he|he
      · rw [he]; exact hia.symm
      · rw [he]; exact hit.symm
    have hy : j y≠i := by
      rcases hRange y with he|he
      · rw [he]; exact hia.symm
      · rw [he]; exact hit.symm
    rcases hh with hh|hh
    · exact hx hh.1
    · exact hy hh.2
  have hPick : ∀ x y : Input V head,x a=y a → x tail=y tail → pick x=pick y := by
    intro x y hxa hxt
    refine depends_only pick ({a,tail} : Finset (Fin q)) ?_ (x:=x) (y:=y) ?_
    · intro i hi u v huv
      have hia : i≠a := by
        intro he
        apply hi
        simp [he]
      have hit : i≠tail := by
        intro he
        apply hi
        simp [he]
      simp [pick,hLabelLocal i hia hit u v huv]
    · intro i hi
      rcases mem_insert.mp hi with he|he
      · subst i
        exact hxa
      · have he' : i=tail := by simpa using he
        subst i
        exact hxt
  have hVal : ∀ x y : Input V head,x a=y a → x tail=y tail → val x=val y := by
    intro x y hxa hxt
    refine depends_only val ({a,tail} : Finset (Fin q)) ?_ (x:=x) (y:=y) ?_
    · intro i hi u v huv
      have hia : i≠a := by intro he; apply hi; simp [he]
      have hit : i≠tail := by intro he; apply hi; simp [he]
      have hj := hLabelLocal i hia hit u v huv
      rcases hRange u with hu|hu
      · have hv : j v=a := hj.symm.trans hu
        have hfix : j u≠i := by rw [hu]; exact hia.symm
        have he := (edge_labels_local (c u) (c v) (hlocal u v i huv)).2.1
          (Or.inl hfix) tail hit.symm (by rw [hu]; exact hat.symm)
          (by rw [hv]; exact hat.symm)
        simp [val,pick,hu,hv,hat,he]
      · have hv : j v=tail := hj.symm.trans hu
        have hfix : j u≠i := by rw [hu]; exact hit.symm
        have he := (edge_labels_local (c u) (c v) (hlocal u v i huv)).2.1
          (Or.inl hfix) a hia.symm (by rw [hu]; exact hat)
          (by rw [hv]; exact hat)
        simp [val,pick,hu,hv,he]
    · intro i hi
      rcases mem_insert.mp hi with he|he
      · subst i
        exact hxa
      · have he' : i=tail := by simpa using he
        subst i
        exact hxt
  have hForm : ∀ x z,z∈slice head F x ↔
      (∀ h∈T,z h=c x h) ∧ z (if pick x then a else tail)=val x := by
    intro x z
    rw [hSlice x z]
    rcases hRange x with hx|hx
    · have he : (if pick x then a else tail)=tail := by simp [pick,hx,hat]
      rw [he]
      have hv : val x=c x tail := by simp [val,he]
      rw [hv,hx]
      constructor
      · intro hw
        exact ⟨fun h hh=>hw h (hT h hh).1,hw tail hat.symm⟩
      · rintro ⟨hcore,hval⟩ h hha
        by_cases ht : h=tail
        · simpa [ht] using hval
        · exact hcore h (by simp [T,hha,ht])
    · have he : (if pick x then a else tail)=a := by simp [pick,hx]
      rw [he]
      have hv : val x=c x a := by simp [val,he]
      rw [hv,hx]
      constructor
      · intro hw
        exact ⟨fun h hh=>hw h (hT h hh).2,hw a hat⟩
      · rintro ⟨hcore,hval⟩ h hht
        by_cases ha : h=a
        · simpa [ha] using hval
        · exact hcore h (by simp [T,ha,hht])
  obtain ⟨H,G,hHt,hG,hF⟩ := reconstruct_factor head F T hat haT htT
    c pick val hCore hPick hVal hForm
  exact ⟨a,hat,H,G,hHt,hG,hF⟩

end FSS1986
