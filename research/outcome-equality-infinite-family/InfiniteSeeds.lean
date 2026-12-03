module
public import InfiniteCore
@[expose] public section
namespace InfiniteEquality
open scoped BigOperators
noncomputable section
variable {X Y C V:Type}
def dropV (D:Shape X Y V)(C:Type):Prop:=∀v:V,∃a:X→C,∃b:Y→C,
  ∀x y,D.va x≠v→D.vb y≠v→pass D.w a b (x,y)
def dropA (D:Shape X Y V)(C:Type):Prop:=∀x:X,D.ma x=false→∃a:X→C,∃b:Y→C,
  ∀i y,i≠x→pass D.w a b (i,y)
def dropB (D:Shape X Y V)(C:Type):Prop:=∀y:Y,D.mb y=false→∃a:X→C,∃b:Y→C,
  ∀x j,j≠y→pass D.w a b (x,j)
def extended (D:Shape X Y V)(C:Type):Prop:=∃a:X→Option C,∃b:Y→Option C,∃p q:Option C,
  p≠q∧perfect D.w a b∧(∀y,D.mb y=true→b y≠p)∧(∀x,D.ma x=true→a x≠q)
def impossible (D:Shape X Y V)(C:Type):Prop:=∀a:X→C,∀b:Y→C,¬perfect D.w a b
theorem reserve_old_pass (D:Shape X Y V)(a:X→C)(b:Y→C)(x:X)(y:Y):
    pass (liftW D) (reserve a) (reserve b) (some x,some y)↔pass D.w a b (x,y):=by
  simp[pass,reserve,liftW]
theorem reserve_new_pass (D:Shape X Y V)(a:X→C)(b:Y→C)(x:Option X)(y:Option Y)
    (h:x=none∨y=none):pass (liftW D) (reserve a) (reserve b) (x,y):=by
  cases x <;> cases y
  · simp[pass,liftW,reserve]
  · rename_i j;cases e:D.mb j<;>simp[pass,liftW,reserve,e]
  · rename_i i;cases e:D.ma i<;>simp[pass,liftW,reserve,e]
  · simp at h
theorem lift_dropV (D:Shape X Y V)(H:dropV D C)(E:extended D C):dropV (liftShape D) (Option C):=by
  intro v;cases v with
  | none=>
    obtain ⟨a,b,p,q,_,h,_,_⟩:=E
    refine ⟨attach a p,attach b q,?_⟩
    intro x y hx hy;cases x<;>cases y
    · simp[liftShape] at hx
    · simp[liftShape] at hx
    · simp[liftShape] at hy
    · exact h _
  | some v=>
    obtain ⟨a,b,h⟩:=H v
    refine ⟨reserve a,reserve b,?_⟩
    intro x y hx hy;cases x<;>cases y
    · exact reserve_new_pass D a b _ _ (Or.inl rfl)
    · exact reserve_new_pass D a b _ _ (Or.inl rfl)
    · exact reserve_new_pass D a b _ _ (Or.inr rfl)
    · rename_i i j
      exact (reserve_old_pass D a b i j).mpr (h i j (by simpa[liftShape] using hx) (by simpa[liftShape] using hy))
theorem lift_dropA (D:Shape X Y V)(H:dropA D C):dropA (liftShape D) (Option C):=by
  intro x hx;cases x with
  | none=>simp[liftShape] at hx
  | some x=>
    obtain ⟨a,b,h⟩:=H x hx
    refine ⟨reserve a,reserve b,?_⟩
    intro i y hi;cases i<;>cases y
    · exact reserve_new_pass D a b _ _ (Or.inl rfl)
    · exact reserve_new_pass D a b _ _ (Or.inl rfl)
    · exact reserve_new_pass D a b _ _ (Or.inr rfl)
    · exact (reserve_old_pass D a b _ _).mpr (h _ _ (by simpa using hi))
theorem lift_dropB (D:Shape X Y V)(H:dropB D C)(E:extended D C):dropB (liftShape D) (Option C):=by
  intro y hy;cases y with
  | none=>
    obtain ⟨a,b,p,q,_,h,bp,_⟩:=E
    refine ⟨attach a p,attach b q,?_⟩
    intro x j hj;cases j with
    | none=>contradiction
    | some j=>
      cases x with
      | none=>
        cases e:D.mb j
        · exact pass_zero (by simp[liftShape,liftW,e])
        · apply pass_neg
          · simp[liftShape,liftW,e]
          · exact (bp j e).symm
      | some i=>exact h (i,j)
  | some y=>
    obtain ⟨a,b,h⟩:=H y hy
    refine ⟨reserve a,reserve b,?_⟩
    intro x j hj;cases x<;>cases j
    · exact reserve_new_pass D a b _ _ (Or.inl rfl)
    · exact reserve_new_pass D a b _ _ (Or.inl rfl)
    · exact reserve_new_pass D a b _ _ (Or.inr rfl)
    · exact (reserve_old_pass D a b _ _).mpr (h _ _ (by simpa using hj))
theorem lift_extended (D:Shape X Y V)(E:extended D C):extended (liftShape D) (Option C):=by
  obtain ⟨a,b,p,q,ne,h,bp,aq⟩:=E
  refine ⟨reserve a,reserve b,some p,some q,fun eq=>ne (Option.some.inj eq),?_,?_,?_⟩
  · rintro ⟨x,y⟩;cases x<;>cases y
    · exact reserve_new_pass D a b _ _ (Or.inl rfl)
    · exact reserve_new_pass D a b _ _ (Or.inl rfl)
    · exact reserve_new_pass D a b _ _ (Or.inr rfl)
    · exact (reserve_old_pass D a b _ _).mpr (h _)
  · intro y hm;cases y with
    | none=>simp[liftShape] at hm
    | some y=>exact fun eq=>bp y hm (Option.some.inj eq)
  · intro x hm;cases x with
    | none=>simp[reserve]
    | some x=>exact fun eq=>aq x hm (Option.some.inj eq)
theorem lift_impossible (D:Shape X Y V)(H:impossible D C):impossible (liftShape D) (Option C):=by
  classical
  intro a b perf
  have sync:a none=b none:=(perf (none,none)).1 rfl
  let d:=a none
  have mA(x:X)(hm:D.ma x=true):a (some x)≠d:=by
    intro eq
    exact (perf (some x,none)).2 (by simp[liftShape,liftW,hm]) (eq.trans sync)
  have mB(y:Y)(hm:D.mb y=true):b (some y)≠d:=by
    intro eq
    exact (perf (none,some y)).2 (by simp[liftShape,liftW,hm]) eq.symm
  have A(x:X):a (some x)≠d:=by
    cases h:D.ma x
    · obtain ⟨y,hm,eq⟩:=D.partnerA x h
      have e:a (some x)=b (some y):=(perf (some x,some y)).1 ((D.pos x y).mpr eq)
      exact fun t=>mB y hm (e.symm.trans t)
    · exact mA x h
  have B(y:Y):b (some y)≠d:=by
    cases h:D.mb y
    · obtain ⟨x,hm,eq⟩:=D.partnerB y h
      have e:a (some x)=b (some y):=(perf (some x,some y)).1 ((D.pos x y).mpr eq)
      exact fun t=>mA x hm (e.trans t)
    · exact mB y h
  let π:Equiv.Perm (Option C):=Equiv.swap d none
  have pnone:π d=none:=Equiv.swap_apply_left _ _
  have exA(x:X):∃c:C,π (a (some x))=some c:=by
    cases h:π (a (some x)) with
    | none=>exact (A x (π.injective (h.trans pnone.symm))).elim
    | some c=>exact ⟨c,rfl⟩
  have exB(y:Y):∃c:C,π (b (some y))=some c:=by
    cases h:π (b (some y)) with
    | none=>exact (B y (π.injective (h.trans pnone.symm))).elim
    | some c=>exact ⟨c,rfl⟩
  choose aa ha using exA
  choose bb hb using exB
  apply H aa bb
  rintro ⟨x,y⟩
  have P:=perf (some x,some y)
  constructor
  · intro hp
    apply Option.some.inj
    rw[←ha,←hb,P.1 hp]
  · intro hn he
    apply P.2 hn
    apply π.injective
    rw[ha,hb,he]
/-- The three purely classical witness invariants lift without any
enumeration of higher-dimensional setting or colour sets. -/
structure Seeds (D:Shape X Y V)(C:Type) where
  dv:dropV D C
  da:dropA D C
  db:dropB D C
  ep:extended D C
  bad:impossible D C
theorem liftSeeds (D:Shape X Y V)(P:Seeds D C):Seeds (liftShape D) (Option C) where
  dv:=lift_dropV D P.dv P.ep
  da:=lift_dropA D P.da
  db:=lift_dropB D P.db P.ep
  ep:=lift_extended D P.ep
  bad:=lift_impossible D P.bad
end
end InfiniteEquality
