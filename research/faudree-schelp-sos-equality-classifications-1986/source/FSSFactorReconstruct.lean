module
public import FSSFaceLocal
public import FSSSelectors
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical

section LocalEncoding
variable {q : ℕ} {V : Fin q → Type*} [∀i,Fintype (V i)]
variable [∀i,DecidableEq (V i)] (head : ∀i,V i)

theorem local_word_eq_iff (w u : Word V) (i : Fin q) :
    w i=u i ↔ input head w i=input head u i ∧ orient head w i=orient head u i := by
  constructor
  · intro h
    constructor
    · funext v
      simp [input,orient,h]
    · simp [orient,h]
  · rintro ⟨hin,hor⟩
    funext v
    by_cases hv : v=head i
    · simpa [orient,hv] using hor
    · have he := congrFun hin ⟨v,hv⟩
      change flipBit (orient head w i) (w i v)=
        flipBit (orient head u i) (u i v) at he
      rw [hor] at he
      exact (flipBit_eq_iff _ _ _).mp he

theorem local_word_complement (w u : Word V) (i : Fin q)
    (h : u i=compWord (w i)) :
    input head u i=input head w i ∧ orient head u i= !(orient head w i) := by
  have ho : orient head u i= !(orient head w i) := by
    simp [orient,h,compWord]
  refine ⟨?_,ho⟩
  funext v
  simp only [input,ho,h,compWord]
  cases orient head w i <;> cases w i v.1 <;> rfl

theorem exists_word_local (i : Fin q) (u : V i→Bool) : ∃w : Word V,w i=u := by
  classical
  refine ⟨Function.update (fun _ _=>false) i u,?_⟩
  simp

theorem exists_word_pair {a b : Fin q} (hab : a≠b)
    (u : V a ⊕ V b → Bool) : ∃w : Word V,pairWord a b w=u := by
  classical
  let w : Word V := Function.update
    (Function.update (fun _ _=>false) a (fun v=>u (Sum.inl v)))
    b (fun v=>u (Sum.inr v))
  refine ⟨w,?_⟩
  funext v
  rcases v with v|v
  · simp [w,pairWord,hab]
  · simp [w,pairWord]

theorem pairWord_eq_iff {a b : Fin q} (w u : Word V) :
    pairWord a b w=pairWord a b u ↔ w a=u a ∧ w b=u b := by
  constructor
  · intro h
    exact ⟨funext fun v=>congrFun h (Sum.inl v),
      funext fun v=>congrFun h (Sum.inr v)⟩
  · rintro ⟨ha,hb⟩
    funext v
    rcases v with v|v <;> simp [pairWord,ha,hb]

theorem pairWord_comp_iff {a b : Fin q} (w u : Word V) :
    pairWord a b u=compWord (pairWord a b w) ↔
      u a=compWord (w a) ∧ u b=compWord (w b) := by
  constructor
  · intro h
    exact ⟨funext fun v=>congrFun h (Sum.inl v),
      funext fun v=>congrFun h (Sum.inr v)⟩
  · rintro ⟨ha,hb⟩
    funext v
    rcases v with v|v <;> simp [pairWord,compWord,ha,hb]

end LocalEncoding

/-- Factorization from actual orbit faces with independent core bits and one
optional endpoint pair. All selectors are realized as actual projections of F. -/
theorem reconstruct_factor {q : ℕ} {V : Fin q → Type*} [∀i,Fintype (V i)]
    [∀i,DecidableEq (V i)] (head : ∀i,V i)
    (F : Finset (Word V)) (T : Finset (Fin q)) {a b : Fin q}
    (hab : a≠b) (haT : a∉T) (hbT : b∉T)
    (c : Input V head→Fin q→Bool)
    (pick : Input V head→Bool) (val : Input V head→Bool)
    (hCore : ∀j∈T,∀ x y : Input V head,x j=y j→c x j=c y j)
    (hPick : ∀x y : Input V head,x a=y a→x b=y b→pick x=pick y)
    (hVal : ∀x y : Input V head,x a=y a→x b=y b→val x=val y)
    (hForm : ∀x z,z∈slice head F x ↔
      (∀j∈T,z j=c x j) ∧ z (if pick x then a else b)=val x) :
    ∃ H : ∀j,Finset (V j→Bool),∃ G : Finset (V a⊕V b→Bool),
      (∀j∈T,ComplementSelector (H j)) ∧ ComplementSelector G ∧
      ∀w,w∈F ↔ (∀j∈T,w j∈H j) ∧ pairWord a b w∈G := by
  classical
  let H : ∀j,Finset (V j→Bool) := fun j=>F.image (fun w=>w j)
  let G : Finset (V a⊕V b→Bool) := F.image (pairWord a b)
  have hLocal : ∀w : Word V,∀j∈T,w j∈H j ↔
      orient head w j=c (input head w) j := by
    intro w j hj
    constructor
    · intro hw
      obtain ⟨u,hu,he⟩ := mem_image.mp hw
      have hl := (local_word_eq_iff head u w j).mp he
      have hcu := (hForm (input head u) (orient head u)).mp (by simpa using hu)
      exact hl.2.symm.trans ((hcu.1 j hj).trans (hCore j hj _ _ hl.1))
    · intro hw
      let x:=input head w
      let z : Fin q→Bool := fun j' => if j'=(if pick x then a else b)
        then val x else c x j'
      have hz : z∈slice head F x := (hForm x z).mpr (by
        constructor
        · intro j' hj'
          have hn : j'≠(if pick x then a else b) := by
            intro heq
            cases he : pick x
            · have hjb:j'=b:=by simpa [he] using heq
              exact hbT (hjb ▸ hj')
            · have hja:j'=a:=by simpa [he] using heq
              exact haT (hja ▸ hj')
          simp [z,hn]
        · simp [z])
      have hn : j≠(if pick x then a else b) := by
        intro heq
        cases he : pick x
        · have hjb:j=b:=by simpa [he] using heq
          exact hbT (hjb ▸ hj)
        · have hja:j=a:=by simpa [he] using heq
          exact haT (hja ▸ hj)
      refine mem_image.mpr ⟨assemble head x z,(mem_slice head).mp hz,?_⟩
      apply (local_word_eq_iff head _ _ j).mpr
      simp [x,z,hn,hw]
  have hPair : ∀w : Word V,pairWord a b w∈G ↔
      orient head w (if pick (input head w) then a else b)=val (input head w) := by
    intro w
    constructor
    · intro hw
      obtain ⟨u,hu,he⟩ := mem_image.mp hw
      have he' := (pairWord_eq_iff u w).mp he
      have hea := (local_word_eq_iff head u w a).mp he'.1
      have heb := (local_word_eq_iff head u w b).mp he'.2
      have hp := hPick _ _ hea.1 heb.1
      have hv := hVal _ _ hea.1 heb.1
      have hc := (hForm (input head u) (orient head u)).mp (by simpa using hu)
      rw [hp,hv] at hc
      cases hn : pick (input head w)
      · simpa [hn,heb.2] using hc.2
      · simpa [hn,hea.2] using hc.2
    · intro hw
      let x := input head w
      let z : Fin q→Bool := fun j => if j=a ∨ j=b then orient head w j else c x j
      have hz : z∈slice head F x := (hForm x z).mpr (by
        constructor
        · intro j hj
          have ha : j≠a := fun h=>haT (by simpa [h] using hj)
          have hb : j≠b := fun h=>hbT (by simpa [h] using hj)
          simp [z,ha,hb]
        · cases he : pick x <;> simp_all [z,x])
      refine mem_image.mpr ⟨assemble head x z,(mem_slice head).mp hz,?_⟩
      apply (pairWord_eq_iff _ _).mpr
      constructor
      · apply (local_word_eq_iff head _ _ a).mpr
        simp [x,z]
      · apply (local_word_eq_iff head _ _ b).mpr
        simp [x,z]
  refine ⟨H,G,?_,?_,?_⟩
  · intro j hj u
    obtain ⟨w,hw⟩:=exists_word_local (V:=V) j u
    obtain ⟨v,hv⟩:=exists_word_local (V:=V) j (compWord u)
    have hc := local_word_complement head w v j (by simp [hw,hv])
    have he := hCore j hj _ _ hc.1
    have hwMem : u∈H j ↔ orient head w j=c (input head w) j := by
      rw [←hw]; exact hLocal w j hj
    have hvMem : compWord u∈H j ↔ orient head v j=c (input head v) j := by
      rw [←hv]; exact hLocal v j hj
    rw [hwMem,hvMem,hc.2,he]
    cases orient head w j <;> cases c (input head w) j <;> decide
  · intro u
    obtain ⟨w,hw⟩:=exists_word_pair (V:=V) hab u
    obtain ⟨v,hv⟩:=exists_word_pair (V:=V) hab (compWord u)
    have hcomp := (pairWord_comp_iff (a:=a) (b:=b) w v).mp (hv.trans (congrArg compWord hw.symm))
    have hca := local_word_complement head w v a hcomp.1
    have hcb := local_word_complement head w v b hcomp.2
    have hp := hPick _ _ hca.1 hcb.1
    have hval := hVal _ _ hca.1 hcb.1
    have hwMem : u∈G ↔ orient head w (if pick (input head w) then a else b)=
        val (input head w) := by rw [←hw]; exact hPair w
    have hvMem : compWord u∈G ↔ orient head v (if pick (input head v) then a else b)=
        val (input head v) := by rw [←hv]; exact hPair v
    rw [hwMem,hvMem,hp,hval]
    cases he : pick (input head w)
    · simp only [he,Bool.false_eq_true,ite_false,hcb.2]
      cases orient head w b <;> cases val (input head w) <;> decide
    · simp only [he,ite_true,hca.2]
      cases orient head w a <;> cases val (input head w) <;> decide
  · intro w
    have hm : w∈F ↔ orient head w∈slice head F (input head w) := by simp
    rw [hm,hForm]
    constructor
    · intro h
      exact ⟨fun j hj=>(hLocal w j hj).mpr (h.1 j hj),(hPair w).mpr h.2⟩
    · intro h
      exact ⟨fun j hj=>(hLocal w j hj).mp (h.1 j hj),(hPair w).mp h.2⟩

end FSS1986
