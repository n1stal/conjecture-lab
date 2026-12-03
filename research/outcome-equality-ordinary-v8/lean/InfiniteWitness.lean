module
public import InfiniteSeeds
@[expose] public section
namespace InfiniteEquality
open scoped BigOperators
noncomputable section
variable {X Y C V:Type} [Fintype X][Fintype Y]
def exceptOne {Z P:Type}(a:Z→P)(x:Z):Option Z→Option P:=by
  classical exact fun i=>i.elim none (fun j=>if j=x then none else some (a j))
def exceptVertex {Z P V:Type}(a:Z→P)(m:Z→V)(v:V):Option Z→Option P:=by
  classical exact fun i=>i.elim none (fun j=>if m j=v then none else some (a j))
theorem unmonA_isolate (D:Shape X Y V)(H:dropA D C)(x:X)(hm:D.ma x=false):
    ∃a:Option X→Option C,∃b:Option Y→Option C,loss (liftW D) a b=1∧
     a none=b none ∧ (∀i:X,a (some i)=b none↔i=x) ∧ (∀j:Y,a none≠b (some j)):=by
  classical
  obtain ⟨y,_,xy⟩:=D.partnerA x hm
  obtain ⟨a,b,H⟩:=H x hm
  let A:=exceptOne a x
  let B:=reserve b
  have fail:¬pass (liftW D) A B (some x,some y):=by
    intro h
    have e:=h.1 ((D.pos x y).mpr xy)
    simp[A,B,exceptOne,reserve] at e
  have all:∀p:Option X×Option Y,p≠(some x,some y)→pass (liftW D) A B p:=by
    rintro ⟨i,j⟩ hn;cases i<;>cases j
    · simp[A,B,exceptOne,reserve,pass,liftW]
    · rename_i j;cases k:D.mb j<;>simp[A,B,exceptOne,reserve,pass,liftW,k]
    · rename_i i
      by_cases k:i=x
      · subst i;simp[A,B,exceptOne,reserve,pass,liftW,hm]
      · cases e:D.ma i<;>simp[A,B,exceptOne,reserve,pass,liftW,k,e]
    · rename_i i j
      by_cases k:i=x
      · subst i
        have jy:j≠y:=fun z=>hn (by simp[z])
        have n:D.w (x,j)≠1:=fun z=>jy (D.bi (((D.pos x j).mp z).symm.trans xy))
        exact pass_neg n (by simp[A,B,exceptOne,reserve])
      · simpa[A,B,exceptOne,reserve,pass,liftW,k] using H i j k
  exact ⟨A,B,only_fail _ _ _ _ fail all,rfl,
    fun i=>by simp[A,B,exceptOne,reserve],fun j=>by simp[A,B,exceptOne,reserve]⟩
theorem unmonB_isolate (D:Shape X Y V)(H:dropB D C)(y:Y)(hm:D.mb y=false):
    ∃a:Option X→Option C,∃b:Option Y→Option C,loss (liftW D) a b=1∧
      a none=b none ∧ (∀i:X,a (some i)≠b none) ∧ (∀j:Y,a none=b (some j)↔j=y):=by
  classical
  obtain ⟨x,_,xy⟩:=D.partnerB y hm
  obtain ⟨a,b,H⟩:=H y hm
  let A:=reserve a
  let B:=exceptOne b y
  have fail:¬pass (liftW D) A B (some x,some y):=by
    intro h
    have e:=h.1 ((D.pos x y).mpr xy)
    simp[A,B,exceptOne,reserve] at e
  have all:∀p:Option X×Option Y,p≠(some x,some y)→pass (liftW D) A B p:=by
    rintro ⟨i,j⟩ hn;cases i<;>cases j
    · simp[A,B,exceptOne,reserve,pass,liftW]
    · rename_i j
      by_cases k:j=y
      · subst j;simp[A,B,exceptOne,reserve,pass,liftW,hm]
      · cases e:D.mb j<;>simp[A,B,exceptOne,reserve,pass,liftW,k,e]
    · rename_i i;cases k:D.ma i<;>simp[A,B,exceptOne,reserve,pass,liftW,k]
    · rename_i i j
      by_cases k:j=y
      · subst j
        have ix:i≠x:=fun z=>hn (by simp[z])
        have n:D.w (i,y)≠1:=fun z=>ix (D.ai (((D.pos i y).mp z).trans xy.symm))
        exact pass_neg n (by simp[A,B,exceptOne,reserve])
      · simpa[A,B,exceptOne,reserve,pass,liftW,k] using H i j k
  exact ⟨A,B,only_fail _ _ _ _ fail all,rfl,
    fun i=>by simp[A,B,exceptOne,reserve],fun j=>by simp[A,B,exceptOne,reserve]⟩
omit [Fintype X] [Fintype Y] in
theorem vertex_old_pass (D:Shape X Y V)(v:V)(a:X→C)(b:Y→C)
    (H:∀x y,D.va x≠v→D.vb y≠v→pass D.w a b (x,y))(x:X)(y:Y):
    pass (liftW D) (exceptVertex a D.va v) (exceptVertex b D.vb v) (some x,some y):=by
  classical
  by_cases h:D.va x=v <;>by_cases k:D.vb y=v
  · have pos:= (D.pos x y).mpr (h.trans k.symm)
    simp[pass,liftW,exceptVertex,h,k,pos]
  · have n:D.w (x,y)≠1:=fun z=>k (((D.pos x y).mp z).symm.trans h)
    exact pass_neg n (by simp[exceptVertex,h,k])
  · have n:D.w (x,y)≠1:=fun z=>h (((D.pos x y).mp z).trans k)
    exact pass_neg n (by simp[exceptVertex,h,k])
  · simpa[pass,liftW,exceptVertex,h,k] using H x y h k
omit [Fintype X] [Fintype Y] in
theorem vertex_newA (D:Shape X Y V)(v:V)(a:X→C)(b:Y→C)(x:X):
    pass (liftW D) (exceptVertex a D.va v) (exceptVertex b D.vb v) (some x,none)↔
      ¬(D.ma x=true∧D.va x=v):=by
  classical
  cases h:D.ma x <;>by_cases k:D.va x=v <;>simp[pass,liftW,exceptVertex,h,k]
omit [Fintype X] [Fintype Y] in
theorem vertex_newB (D:Shape X Y V)(v:V)(a:X→C)(b:Y→C)(y:Y):
    pass (liftW D) (exceptVertex a D.va v) (exceptVertex b D.vb v) (none,some y)↔
      ¬(D.mb y=true∧D.vb y=v):=by
  classical
  cases h:D.mb y <;>by_cases k:D.vb y=v <;>simp[pass,liftW,exceptVertex,h,k]
theorem monA_isolate (D:Shape X Y V)(H:dropV D C)(x:X)(hm:D.ma x=true):
    ∃a:Option X→Option C,∃b:Option Y→Option C,loss (liftW D) a b=1∧
      a none=b none ∧ (∀i:X,a (some i)=b none↔D.va i=D.va x) ∧
      (∀j:Y,a none=b (some j)↔D.vb j=D.va x):=by
  classical
  obtain ⟨a,b,H⟩:=H (D.va x)
  let A:=exceptVertex a D.va (D.va x)
  let B:=exceptVertex b D.vb (D.va x)
  have fail:¬pass (liftW D) A B (some x,none):=by
    intro h
    exact (vertex_newA D _ a b x).mp h ⟨hm,rfl⟩
  have all:∀p:Option X×Option Y,p≠(some x,none)→pass (liftW D) A B p:=by
    rintro ⟨i,j⟩ hn;cases i<;>cases j
    · simp[A,B,exceptVertex,pass,liftW]
    · rename_i j
      apply (vertex_newB D _ a b j).mpr
      intro ⟨hmj,eq⟩
      have z:=D.otherMonA hm eq
      simp[hmj] at z
    · rename_i i
      apply (vertex_newA D _ a b i).mpr
      intro ⟨_,eq⟩
      exact hn (by simp[D.ai eq])
    · exact vertex_old_pass D _ a b H _ _
  exact ⟨A,B,only_fail _ _ _ _ fail all,rfl,
    fun i=>by simp[A,B,exceptVertex],fun j=>by simp[A,B,exceptVertex]⟩
theorem monB_isolate (D:Shape X Y V)(H:dropV D C)(y:Y)(hm:D.mb y=true):
    ∃a:Option X→Option C,∃b:Option Y→Option C,loss (liftW D) a b=1∧
      a none=b none ∧ (∀i:X,a (some i)=b none↔D.va i=D.vb y) ∧
      (∀j:Y,a none=b (some j)↔D.vb j=D.vb y):=by
  classical
  obtain ⟨a,b,H⟩:=H (D.vb y)
  let A:=exceptVertex a D.va (D.vb y)
  let B:=exceptVertex b D.vb (D.vb y)
  have fail:¬pass (liftW D) A B (none,some y):=by
    intro h
    exact (vertex_newB D _ a b y).mp h ⟨hm,rfl⟩
  have all:∀p:Option X×Option Y,p≠(none,some y)→pass (liftW D) A B p:=by
    rintro ⟨i,j⟩ hn;cases i<;>cases j
    · simp[A,B,exceptVertex,pass,liftW]
    · rename_i j
      apply (vertex_newB D _ a b j).mpr
      intro ⟨_,eq⟩
      exact hn (by simp[D.bi eq])
    · rename_i i
      apply (vertex_newA D _ a b i).mpr
      intro ⟨hmi,eq⟩
      have z:=D.otherMonB hm eq
      simp[hmi] at z
    · exact vertex_old_pass D _ a b H _ _
  exact ⟨A,B,only_fail _ _ _ _ fail all,rfl,
    fun i=>by simp[A,B,exceptVertex],fun j=>by simp[A,B,exceptVertex]⟩
theorem diag_isolate (D:Shape X Y V)(E:extended D C):
    ∃a:Option X→Option C,∃b:Option Y→Option C,loss (liftW D) a b=1∧a none≠b none:=by
  classical
  obtain ⟨a,b,p,q,ne,H,bp,aq⟩:=E
  let A:=attach a p
  let B:=attach b q
  have fail:¬pass (liftW D) A B (none,none):=by
    intro h;exact ne (h.1 rfl)
  have all:∀r:Option X×Option Y,r≠(none,none)→pass (liftW D) A B r:=by
    rintro ⟨i,j⟩ hn;cases i<;>cases j
    · contradiction
    · rename_i j;cases h:D.mb j
      · simp[A,B,attach,liftW,pass,h]
      · exact pass_neg (by simp[liftW,h]) (bp j h).symm
    · rename_i i;cases h:D.ma i
      · simp[A,B,attach,liftW,pass,h]
      · exact pass_neg (by simp[liftW,h]) (aq i h)
    · exact H _
  exact ⟨A,B,only_fail _ _ _ _ fail all,ne⟩
end
end InfiniteEquality
