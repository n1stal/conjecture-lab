module
public import FSSProduct
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical BigOperators
universe u

/-- The exact cardinality of a product of selector constraints on disjoint
actual coordinate groups, with any remaining coordinates free. -/
theorem factor_product_card {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] [DecidableEq ι] {V : ι→Type*}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)]
    (emb : ∀i,V i→α)
    (hinj : Function.Injective (fun p:Sigma V=>emb p.1 p.2))
    (H : ∀i,Finset (V i→Bool)) (hH:∀i,ComplementSelector (H i))
    (A:Finset (α→Bool))
    (hprod:∀w,w∈A↔∀i,(fun v=>w (emb i v))∈H i) :
    A.card*2^Fintype.card ι=Fintype.card (α→Bool) := by
  classical
  let im : Finset α := univ.image (fun p:Sigma V=>emb p.1 p.2)
  let R := {a:α // a∉im}
  have hIm : ∀a:α,a∈im↔∃p:Sigma V,emb p.1 p.2=a := by simp [im]
  let extWord : ((∀i,V i→Bool) × (R→Bool)) → (α→Bool) := fun p a =>
    if h:a∈im then
      let v:Sigma V := Classical.choose ((hIm a).mp h)
      p.1 v.1 v.2
    else p.2 ⟨a,h⟩
  have hExtI : ∀p:((∀i,V i→Bool)×(R→Bool)),∀i v,extWord p (emb i v)=p.1 i v := by
    intro p i v
    have hmem : emb i v∈im := (hIm _).mpr ⟨⟨i,v⟩,rfl⟩
    unfold extWord
    rw [dite_eq_left hmem]
    have he : (Classical.choose ((hIm (emb i v)).mp hmem):Sigma V)=⟨i,v⟩ :=
      hinj (Classical.choose_spec ((hIm (emb i v)).mp hmem))
    rw [he]
  have hExtR : ∀p:((∀i,V i→Bool)×(R→Bool)),∀a:R,extWord p a.1=p.2 a := by
    intro p a
    simp [extWord,a.property]
  let e : (α→Bool) ≃ ((∀i,V i→Bool)×(R→Bool)) :=
    { toFun:=fun w=>(fun i v=>w (emb i v),fun a=>w a.1)
      invFun:=extWord
      left_inv:=by
        intro w
        funext a
        by_cases ha:a∈im
        · obtain ⟨⟨i,v⟩,he⟩:=(hIm a).mp ha
          rw [←he,hExtI]
        · exact hExtR _ ⟨a,ha⟩
      right_inv:=by
        intro p
        apply Prod.ext
        · funext i v; exact hExtI p i v
        · funext a; exact hExtR p a }
  have hEq : A.map e.toEmbedding=(Fintype.piFinset H).product (univ:Finset (R→Bool)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨w,hw,he⟩:=mem_map.mp hp
      apply mem_product.mpr
      refine ⟨?_,mem_univ _⟩
      rw [←he,Fintype.mem_piFinset]
      exact (hprod w).mp hw
    · intro hp
      have hh := (mem_product.mp hp).1
      refine mem_map.mpr ⟨e.symm p,?_,e.apply_symm_apply p⟩
      apply (hprod _).mpr
      intro i
      have he : (fun v=>e.symm p (emb i v))=p.1 i := funext fun v=>hExtI p i v
      rw [he]
      exact Fintype.mem_piFinset.mp hh i
  have hAcard : A.card=(Fintype.piFinset H).card*Fintype.card (R→Bool) := by
    have he:=congrArg Finset.card hEq
    simpa [card_map,card_product] using he
  have hProd : (Fintype.piFinset H).card*2^Fintype.card ι=
      Fintype.card (∀i,V i→Bool) := by
    rw [Fintype.card_piFinset,Fintype.card_pi]
    calc
      (∏i:ι,(H i).card)*2^Fintype.card ι =
          (∏i:ι,(H i).card)*(∏_i:ι,(2:ℕ)) := by simp
      _ = ∏i:ι,((H i).card*2) := by rw [Finset.prod_mul_distrib]
      _ = ∏i:ι,Fintype.card (V i→Bool) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [Fintype.card_fun,Fintype.card_bool,Nat.mul_comm]
        exact selector_card_twice (hH i)
  rw [hAcard,Fintype.card_congr e,Fintype.card_prod]
  -- The ambient equivalence gives the desired product of all constrained bits
  -- and the unconstrained remainder, without any assumption on coverage.
  rw [show (Fintype.piFinset H).card*Fintype.card (R→Bool)*2^Fintype.card ι =
      ((Fintype.piFinset H).card*2^Fintype.card ι)*Fintype.card (R→Bool) by ac_rfl,hProd]

/-- Flatten an actual partition word to its literal common ground. -/
def flattenWord {q:ℕ} {V:Fin q→Type*} : Word V ≃ (Sigma V→Bool) where
  toFun w := fun p=>w p.1 p.2
  invFun w := fun i v=>w ⟨i,v⟩
  left_inv w := by funext i v; rfl
  right_inv w := by funext p; cases p; rfl

/-- Counting a product of single core-block selectors and one selector on two
additional actual blocks. This also proves the sharp middle converse. -/
theorem pair_core_count {q:ℕ} {V:Fin q→Type u}
    [∀i,Fintype (V i)] [∀i,DecidableEq (V i)]
    (T:Finset (Fin q)) {a b:Fin q} (hab:a≠b) (haT:a∉T) (hbT:b∉T)
    (H:∀i,Finset (V i→Bool)) (G:Finset (V a⊕V b→Bool))
    (hH:∀i∈T,ComplementSelector (H i)) (hG:ComplementSelector G)
    (F:Finset (Word V))
    (hMem:∀w,w∈F↔(∀i∈T,w i∈H i)∧pairWord a b w∈G) :
    F.card*2^(T.card+1)=Fintype.card (Word V) := by
  classical
  let ι:=Option {i:Fin q//i∈T}
  let W:ι→Type u:=fun i=>match i with
    | none=>V a⊕V b
    | some j=>V j.1
  let : ∀i,Fintype (W i):=fun i=>by cases i <;> dsimp [W] <;> infer_instance
  let : ∀i,DecidableEq (W i):=fun i=>by cases i <;> dsimp [W] <;> infer_instance
  let emb:∀i,W i→Sigma V:=fun i=>match i with
    | none=>Sum.elim (fun v=>⟨a,v⟩) (fun v=>⟨b,v⟩)
    | some j=>fun v=>⟨j.1,v⟩
  let K:∀i,Finset (W i→Bool):=fun i=>match i with
    | none=>G
    | some j=>H j.1
  have hK:∀i,ComplementSelector (K i):=by
    intro i
    cases i with
    | none=>exact hG
    | some j=>exact hH j.1 j.property
  have hinj:Function.Injective (fun p:Sigma W=>emb p.1 p.2) := by
    rintro ⟨i,v⟩ ⟨j,w⟩ he
    cases i with
    | none=>
      cases j with
      | none=>
        cases v with
        | inl v=>
          cases w with
          | inl w=>
            have hh : v=w := by simpa [emb] using he
            subst w; rfl
          | inr w=>exact (hab (congrArg Sigma.fst he)).elim
        | inr v=>
          cases w with
          | inl w=>exact (hab (congrArg Sigma.fst he).symm).elim
          | inr w=>
            have hh : v=w := by simpa [emb] using he
            subst w; rfl
      | some j=>
        cases v with
        | inl v=>
          have h:a=j.1:=congrArg Sigma.fst he
          exact (haT (by simpa [h] using j.property)).elim
        | inr v=>
          have h:b=j.1:=congrArg Sigma.fst he
          exact (hbT (by simpa [h] using j.property)).elim
    | some i=>
      cases j with
      | none=>
        cases w with
        | inl w=>
          have h:i.1=a:=congrArg Sigma.fst he
          exact (haT (by simpa [h] using i.property)).elim
        | inr w=>
          have h:i.1=b:=congrArg Sigma.fst he
          exact (hbT (by simpa [h] using i.property)).elim
      | some j=>
        have h:i.1=j.1:=congrArg Sigma.fst he
        obtain rfl:i=j:=Subtype.ext h
        have hh : v=w := by simpa [emb] using he
        subst w
        rfl
  let A:=F.map (flattenWord (V:=V)).toEmbedding
  have hprod:∀w,w∈A↔∀i,(fun v=>w (emb i v))∈K i := by
    intro w
    let u:Word V:=(flattenWord (V:=V)).symm w
    have he : w∈A↔u∈F := by
      constructor
      · intro h
        obtain ⟨z,hz,hEq⟩:=mem_map.mp h
        have : z=u := (flattenWord (V:=V)).injective (by simpa [u] using hEq)
        simpa [this] using hz
      · intro h
        exact mem_map.mpr ⟨u,h,(flattenWord (V:=V)).apply_symm_apply w⟩
    rw [he,hMem]
    constructor
    · intro h i
      cases i with
      | none=>
        have he' : (fun v:W none=>w (emb none v))=pairWord a b u := by
          funext v; cases v <;> rfl
        simpa [K,he'] using h.2
      | some i=>exact h.1 i.1 i.property
    · intro h
      constructor
      · intro i hi
        exact h (some ⟨i,hi⟩)
      · have he' : (fun v:W none=>w (emb none v))=pairWord a b u := by
          funext v; cases v <;> rfl
        simpa [K,he'] using h none
  have hCount:=factor_product_card emb hinj K hK A hprod
  have hI:Fintype.card ι=T.card+1 := by simp [ι,Nat.add_comm]
  rw [show A.card=F.card by simp [A],hI,←Fintype.card_congr (flattenWord (V:=V))] at hCount
  exact hCount

end FSS1986
