module
public import TernaryGeometry
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace ExcessSharp
open InfiniteEquality
open scoped BigOperators
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
attribute [local instance] Classical.propDecidable
abbrev C (n:ℕ):=Fin (12+n)
abbrev P:=Fin 3
abbrev D:=Fin 4
abbrev T:=P→D
abbrev X(n:ℕ):=C n⊕P
abbrev Y(n:ℕ):=C n⊕T
abbrev V(n:ℕ):=C n⊕(P⊕T)
def pal {n:ℕ}(p:P)(h:D):C n:=⟨4*p.val+h.val,by have hp:=p.isLt;have hh:=h.isLt;omega⟩
def allowed {n:ℕ}(p:P)(i:C n):Prop:=∃h:D,pal p h=i
def tag {n:ℕ}(t:T)(p:P):C n:=pal p (t p)
def inTag {n:ℕ}(t:T)(i:C n):Prop:=∃p:P,tag t p=i
theorem pal_eq {n:ℕ}{p q:P}{h l:D}(e:(pal p h:C n)=pal q l):p=q∧h=l:=by
  have E:=congrArg Fin.val e
  change 4*p.val+h.val=4*q.val+l.val at E
  have ph:=p.isLt;have qh:=q.isLt;have hh:=h.isLt;have lh:=l.isLt
  exact ⟨Fin.ext (by omega),Fin.ext (by omega)⟩
theorem pal_ne {n:ℕ}{p q:P}{h l:D}(e:p≠q∨h≠l):(pal p h:C n)≠pal q l:=by
  intro h;obtain ⟨a,b⟩:=pal_eq h;rcases e with e|e
  · exact e a
  · exact e b
theorem tag_inj {n:ℕ}(t:T):Function.Injective (tag (n:=n) t):=fun a b e=>(pal_eq e).1
theorem tag_allowed {n:ℕ}(t:T)(p:P):allowed p (tag (n:=n) t p):=⟨t p,rfl⟩
theorem tag_mem {n:ℕ}(t:T)(p:P):inTag t (tag (n:=n) t p):=⟨p,rfl⟩
theorem allowed_disjoint {n:ℕ}{p q:P}{i:C n}(h:p≠q)(a:allowed p i)(b:allowed q i):False:=by
  obtain ⟨s,rfl⟩:=a
  obtain ⟨t,e⟩:=b
  exact h (pal_eq e).1.symm
theorem tag_cross {n:ℕ}(s t:T){p q:P}(ne:p≠q):tag (n:=n) s p≠tag t q:=pal_ne (Or.inl ne)
theorem tag_eq_iff {n:ℕ}(s t:T)(p q:P):tag (n:=n) s p=tag t q↔p=q∧s p=t q:=by
  constructor
  · exact pal_eq
  · rintro ⟨rfl,h⟩;simp[tag,h]
theorem allowed_exists_other {n:ℕ}(p:P):∃i:C n,¬allowed p i:=by
  let q:P:=if p=0 then 1 else 0
  have ne:p≠q:=by dsimp[q];split_ifs <;>simp_all
  refine ⟨pal q 0,?_⟩
  intro h;exact allowed_disjoint ne h ⟨0,rfl⟩
theorem tag_avoid {n:ℕ}(t:T)(i j:C n):∃p:P,tag t p≠i∧tag t p≠j:=by
  by_contra h
  have E(p:P):tag t p=i∨tag t p=j:=by
    by_cases a:tag t p=i
    · exact Or.inl a
    · right;by_contra b;exact h ⟨p,a,b⟩
  have h0:=E 0;have h1:=E 1;have h2:=E 2
  have a01:tag (n:=n) t (0:P)≠tag t (1:P):=tag_cross t t (by decide)
  have a02:tag (n:=n) t (0:P)≠tag t (2:P):=tag_cross t t (by decide)
  have a12:tag (n:=n) t (1:P)≠tag t (2:P):=tag_cross t t (by decide)
  rcases h0 with h0|h0 <;>rcases h1 with h1|h1 <;>rcases h2 with h2|h2 <;>simp_all
theorem pal_avoid {n:ℕ}(p:P)(i j l:C n):∃h:D,pal p h≠i∧pal p h≠j∧pal p h≠l:=by
  by_contra h
  have E(s:D):pal p s=i∨pal p s=j∨pal p s=l:=by
    by_cases a:pal p s=i
    · exact Or.inl a
    · right;by_cases b:pal p s=j
      · exact Or.inl b
      · right;by_contra c;exact h ⟨s,a,b,c⟩
  have h0:=E 0;have h1:=E 1;have h2:=E 2;have h3:=E 3
  have a01:(pal p (0:D):C n)≠pal p 1:=pal_ne (Or.inr (by decide))
  have a02:(pal p (0:D):C n)≠pal p 2:=pal_ne (Or.inr (by decide))
  have a03:(pal p (0:D):C n)≠pal p 3:=pal_ne (Or.inr (by decide))
  have a12:(pal p (1:D):C n)≠pal p 2:=pal_ne (Or.inr (by decide))
  have a13:(pal p (1:D):C n)≠pal p 3:=pal_ne (Or.inr (by decide))
  have a23:(pal p (2:D):C n)≠pal p 3:=pal_ne (Or.inr (by decide))
  rcases h0 with h0|h0|h0 <;>rcases h1 with h1|h1|h1 <;>rcases h2 with h2|h2|h2 <;>rcases h3 with h3|h3|h3 <;>simp_all
def goes {n:ℕ}(i j:C n):Prop:=
  if (i.val=0∧j.val=2)∨(i.val=2∧j.val=0) then j.val < i.val else i.val < j.val
theorem goes_ne {n:ℕ}{i j:C n}(h:goes i j):i≠j:=by
  intro e;subst j;unfold goes at h;split_ifs at h <;>omega
theorem goes_total {n:ℕ}{i j:C n}(h:i≠j):goes i j∨goes j i:=by
  have E:i.val≠j.val:=fun e=>h (Fin.ext e)
  unfold goes;split_ifs <;>omega
theorem goes_asym {n:ℕ}{i j:C n}(h:goes i j):¬goes j i:=by
  unfold goes at *;split_ifs at * <;>omega
def w(n:ℕ):Table (X n) (Y n):=by classical exact
  fun p=>match p with
    | (Sum.inl i,Sum.inl j)=>if i=j then 1 else if goes i j then -1 else 0
    | (Sum.inr p,Sum.inl j)=>if allowed p j then 0 else -1
    | (Sum.inl i,Sum.inr t)=>if inTag t i then 0 else -1
    | (Sum.inr _,Sum.inr _)=>-1
theorem w_aa {n:ℕ}(i j:C n):w n (Sum.inl i,Sum.inl j)=(if i=j then 1 else if goes i j then -1 else 0):=by classical rfl
theorem w_ea {n:ℕ}(p:P)(j:C n):w n (Sum.inr p,Sum.inl j)=(if allowed p j then 0 else -1):=by classical rfl
theorem w_ab {n:ℕ}(i:C n)(t:T):w n (Sum.inl i,Sum.inr t)=(if inTag t i then 0 else -1):=by classical rfl
theorem w_eb {n:ℕ}(p:P)(t:T):w n (Sum.inr p,Sum.inr t)= -1:=rfl
theorem w_signed(n:ℕ):signed (w n):=by
  classical
  rintro ⟨x,y⟩;cases x <;>cases y <;>simp only[w_aa,w_ea,w_ab,w_eb]
  all_goals try split_ifs
  all_goals norm_num
def shape(n:ℕ):Shape (X n) (Y n) (V n) where
  w:=w n
  va:=fun x=>x.elim Sum.inl (Sum.inr∘Sum.inl)
  vb:=fun y=>y.elim Sum.inl (Sum.inr∘Sum.inr)
  ma:=fun _=>true
  mb:=fun y=>y.elim (fun _=>false) (fun _=>true)
  ai:=by intro x y h;cases x <;>cases y <;>simp_all
  bi:=by intro x y h;cases x <;>cases y <;>simp_all
  signs:=w_signed n
  pos:=by
    classical
    intro x y;cases x <;>cases y <;>simp only[w_aa,w_ab,w_ea,w_eb,Sum.elim_inl,Sum.elim_inr,Function.comp_apply]
    all_goals try split_ifs
    all_goals simp_all
  cov:=by
    intro v;rcases v with i|(p|t)
    · exact Or.inl ⟨Sum.inl i,rfl,rfl⟩
    · exact Or.inl ⟨Sum.inr p,rfl,rfl⟩
    · exact Or.inr ⟨Sum.inr t,rfl,rfl⟩
  ex:=by intro x y h;cases x <;>cases y <;>simp_all
def aw {n:ℕ}(a:C n→C n)(e:P→C n):X n→C n:=Sum.elim a e
def bw {n:ℕ}(b:C n→C n)(z:T→C n):Y n→C n:=Sum.elim b z
theorem pos_count(n:ℕ):posCount (w n)=12+n:=by
  classical
  unfold posCount
  simp only[Fintype.sum_prod_type,Fintype.sum_sum_type,w_aa,w_ab,w_ea,w_eb]
  have eq(i j:C n):(if (if i=j then (1:ℤ) else if goes i j then -1 else 0)=1 then (1:ℕ) else 0)=if i=j then 1 else 0:=by by_cases h:i=j <;>by_cases g:goes i j <;>simp[h,g]
  have a(i:C n)(t:T):(if (if inTag t i then (0:ℤ) else -1)=1 then (1:ℕ) else 0)=0:=by by_cases h:inTag t i <;>simp[h]
  have b(p:P)(j:C n):(if (if allowed p j then (0:ℤ) else -1)=1 then (1:ℕ) else 0)=0:=by by_cases h:allowed p j <;>simp[h]
  simp only[eq,a,b,show (-1:ℤ)≠1 by decide,ite_false,Finset.sum_const_zero,add_zero,zero_add]
  simp
theorem pass_aa {n:ℕ}(a b:C n→C n)(e:P→C n)(z:T→C n)(i j:C n):
    pass (w n) (aw a e) (bw b z) (Sum.inl i,Sum.inl j)↔
    (i=j→a i=b j)∧(goes i j→a i≠b j):=by
  classical
  by_cases h:i=j
  · subst j;have ng:¬goes i i:=fun h=>goes_ne h rfl
    simp[pass,w_aa,aw,bw,ng]
  · by_cases g:goes i j <;>simp[pass,w_aa,aw,bw,h,g]
theorem pass_ea {n:ℕ}(a b:C n→C n)(e:P→C n)(z:T→C n)(p:P)(j:C n):
    pass (w n) (aw a e) (bw b z) (Sum.inr p,Sum.inl j)↔(¬allowed p j→e p≠b j):=by
  classical
  by_cases t:allowed p j <;>simp[pass,w_ea,aw,bw,t]
theorem pass_ab {n:ℕ}(a b:C n→C n)(e:P→C n)(z:T→C n)(i:C n)(t:T):
    pass (w n) (aw a e) (bw b z) (Sum.inl i,Sum.inr t)↔(¬inTag t i→a i≠z t):=by
  classical
  by_cases h:inTag t i <;>simp[pass,w_ab,aw,bw,h]
theorem pass_eb {n:ℕ}(a b:C n→C n)(e:P→C n)(z:T→C n)(p:P)(t:T):
    pass (w n) (aw a e) (bw b z) (Sum.inr p,Sum.inr t)↔e p≠z t:=by
  simp[pass,w_eb,aw,bw]
theorem impossible_anchor(n:ℕ):impossible (shape n) (C n):=by
  classical
  intro A B H
  let a:=A∘Sum.inl;let b:=B∘Sum.inl;let e:=A∘Sum.inr;let z:=B∘Sum.inr
  have ea:aw a e=A:=by funext x;cases x <;>rfl
  have eb:bw b z=B:=by funext x;cases x <;>rfl
  have hp:perfect (w n) (aw a e) (bw b z):=by simpa[ea,eb,shape] using H
  have sync(i:C n):a i=b i:=((pass_aa a b e z i i).mp (hp _)).1 rfl
  have inj:Function.Injective a:=by
    intro i j he
    by_contra ne
    rcases goes_total ne with g|g
    · exact ((pass_aa a b e z i j).mp (hp _)).2 g (he.trans (sync j))
    · exact ((pass_aa a b e z j i).mp (hp _)).2 g (he.symm.trans (sync i))
  have surj:Function.Surjective a:=Finite.surjective_of_injective inj
  have E(p:P):∃h:D,e p=a (pal p h):=by
    obtain ⟨i,hi⟩:=surj (e p)
    have al:allowed p i:=by
      by_contra hn
      exact ((pass_ea a b e z p i).mp (hp _)) hn (hi.symm.trans (sync i))
    obtain ⟨h,rfl⟩:=al
    exact ⟨h,hi.symm⟩
  choose t ht using E
  obtain ⟨i,hi⟩:=surj (z t)
  have tg:inTag t i:=by
    by_contra hn
    exact ((pass_ab a b e z i t).mp (hp _)) hn hi
  obtain ⟨p,rfl⟩:=tg
  exact ((pass_eb a b e z p t).mp (hp _)) ((ht p).trans hi)
#print axioms impossible_anchor
end
end ExcessSharp
