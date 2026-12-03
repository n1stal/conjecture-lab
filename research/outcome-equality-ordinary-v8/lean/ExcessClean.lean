module
public import ExcessCore
public import Mathlib.Logic.Function.Basic
@[expose] public section
namespace ExcessSharp
open InfiniteEquality
open scoped BigOperators
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false
attribute [local instance] Classical.propDecidable
variable {n:ℕ}
def AAok (a b:C n→C n):Prop:=∀i j,(i=j→a i=b j)∧(goes i j→a i≠b j)
def EAok (b:C n→C n)(e:P→C n):Prop:=∀p j,e p=b j→allowed p j
def ABok (a:C n→C n)(z:T→C n):Prop:=∀i t,a i=z t→inTag t i
def EBok (e:P→C n)(z:T→C n):Prop:=∀p t,e p≠z t
theorem idAA : AAok (@id (C n)) id:=by
  intro i j;exact ⟨id,goes_ne⟩
theorem idEA (e:P→C n)(h:∀p,allowed p (e p)):EAok id e:=by
  intro p j he;change e p=j at he;rw[←he];exact h p
theorem idAB (z:T→C n)(h:∀t,inTag t (z t)):ABok id z:=by
  intro i t he;change i=z t at he;rw[he];exact h t
theorem tightAA (a b:C n→C n)(e:P→C n)(z:T→C n)(i j:C n)
    (bad:¬((i=j→a i=b j)∧(goes i j→a i≠b j)))
    (ok:∀x y,(x,y)≠(i,j)→(x=y→a x=b y)∧(goes x y→a x≠b y))
    (E:EAok b e)(B:ABok a z)(D:EBok e z):
    loss (w n) (aw a e) (bw b z)=1:=by
  apply only_fail _ _ _ (Sum.inl i,Sum.inl j)
  · exact fun h=>bad ((pass_aa _ _ _ _ _ _).mp h)
  · rintro ⟨x,y⟩ ne
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        apply (pass_aa _ _ _ _ _ _).mpr
        exact ok x y (fun h=>ne (by cases h;rfl))
      | inr t=>exact (pass_ab _ _ _ _ _ _).mpr (fun h e=>h (B x t e))
    | inr p =>
      cases y with
      | inl y=>exact (pass_ea _ _ _ _ _ _).mpr (fun h e=>h (E p y e))
      | inr t=>exact (pass_eb _ _ _ _ _ _).mpr (D p t)
theorem tightEA (a b:C n→C n)(e:P→C n)(z:T→C n)(p:P)(j:C n)
    (bad:¬allowed p j∧e p=b j)
    (ok:∀q i,(q,i)≠(p,j)→e q=b i→allowed q i)
    (A:AAok a b)(B:ABok a z)(D:EBok e z):
    loss (w n) (aw a e) (bw b z)=1:=by
  apply only_fail _ _ _ (Sum.inr p,Sum.inl j)
  · exact fun h=>((pass_ea _ _ _ _ _ _).mp h) bad.1 bad.2
  · rintro ⟨x,y⟩ ne
    cases x with
    | inl x =>
      cases y with
      | inl y=>exact (pass_aa _ _ _ _ _ _).mpr (A x y)
      | inr t=>exact (pass_ab _ _ _ _ _ _).mpr (fun h e=>h (B x t e))
    | inr q =>
      cases y with
      | inl y=>exact (pass_ea _ _ _ _ _ _).mpr (fun h e=>h (ok q y (fun h=>ne (by cases h;rfl)) e))
      | inr t=>exact (pass_eb _ _ _ _ _ _).mpr (D q t)
theorem tightAB (a b:C n→C n)(e:P→C n)(z:T→C n)(i:C n)(t:T)
    (bad:¬inTag t i∧a i=z t)
    (ok:∀j s,(j,s)≠(i,t)→a j=z s→inTag s j)
    (A:AAok a b)(E:EAok b e)(D:EBok e z):
    loss (w n) (aw a e) (bw b z)=1:=by
  apply only_fail _ _ _ (Sum.inl i,Sum.inr t)
  · exact fun h=>((pass_ab _ _ _ _ _ _).mp h) bad.1 bad.2
  · rintro ⟨x,y⟩ ne
    cases x with
    | inl x =>
      cases y with
      | inl y=>exact (pass_aa _ _ _ _ _ _).mpr (A x y)
      | inr s=>exact (pass_ab _ _ _ _ _ _).mpr (fun h e=>h (ok x s (fun h=>ne (by cases h;rfl)) e))
    | inr p =>
      cases y with
      | inl y=>exact (pass_ea _ _ _ _ _ _).mpr (fun h e=>h (E p y e))
      | inr s=>exact (pass_eb _ _ _ _ _ _).mpr (D p s)
theorem tightEB (a b:C n→C n)(e:P→C n)(z:T→C n)(p:P)(t:T)
    (bad:e p=z t)
    (ok:∀q s,(q,s)≠(p,t)→e q≠z s)
    (A:AAok a b)(E:EAok b e)(B:ABok a z):
    loss (w n) (aw a e) (bw b z)=1:=by
  apply only_fail _ _ _ (Sum.inr p,Sum.inr t)
  · exact fun h=>((pass_eb _ _ _ _ _ _).mp h) bad
  · rintro ⟨x,y⟩ ne
    cases x with
    | inl x =>
      cases y with
      | inl y=>exact (pass_aa _ _ _ _ _ _).mpr (A x y)
      | inr s=>exact (pass_ab _ _ _ _ _ _).mpr (fun h e=>h (B x s e))
    | inr q =>
      cases y with
      | inl y=>exact (pass_ea _ _ _ _ _ _).mpr (fun h e=>h (E q y e))
      | inr s=>exact (pass_eb _ _ _ _ _ _).mpr (ok q s (fun h=>ne (by cases h;rfl)))
def Avoid (e:T)(t:T)(z:C n):Prop:=inTag t z∧∀p,tag e p≠z
theorem avoid_exists (e t:T)(h:t≠e):∃z:C n,Avoid e t z:=by
  have hp:∃p:P,t p≠e p:=by
    by_contra h';apply h;funext p;by_contra ne;exact h' ⟨p,ne⟩
  obtain ⟨p,ne⟩:=hp
  refine ⟨tag t p,tag_mem t p,?_⟩
  intro q he
  obtain ⟨eq,v⟩:q=p∧e q=t p:=(tag_eq_iff e t q p).mp he
  subst q;exact ne v.symm
def safe (e t:T)(h:t≠e):C n:=Classical.choose (avoid_exists (n:=n) e t h)
theorem safe_spec (e t:T)(h:t≠e):Avoid e t (safe e t h:C n):=Classical.choose_spec (avoid_exists e t h)
def blk (e:T)(p:P)(t:T):C n:=if h:t=e then tag e p else safe e t h
theorem blk_eq (e:T)(p:P):blk (n:=n) e p e=tag e p:=by simp[blk]
theorem blk_avoid (e:T)(p:P)(t:T)(ne:t≠e):Avoid e t (blk (n:=n) e p t):=by simpa[blk,ne] using safe_spec (n:=n) e t ne
theorem cleanTight (e:T)(p:P)(z:T→C n)(hat:z e=tag e p)(other:∀t,t≠e→Avoid e t (z t)):
    loss (w n) (aw id (tag e)) (bw id z)=1:=by
  apply tightEB _ _ _ _ p e hat.symm ?_ idAA (idEA _ (tag_allowed e)) (idAB _ ?_)
  · intro q t ne
    by_cases h:t=e
    · subst t
      rw[hat]
      exact tag_cross e e (fun h=>ne (by subst q;rfl))
    · exact (other t h).2 q
  · intro t
    by_cases h:t=e
    · subst t;rw[hat];exact tag_mem e p
    · exact (other t h).1
theorem blk_tight (e:T)(p:P):loss (w n) (aw id (tag (n:=n) e)) (bw id (blk e p))=1:=
  cleanTight e p _ (blk_eq e p) (blk_avoid e p)
theorem tight_exists(n:ℕ):∃a:X n→C n,∃b:Y n→C n,loss (w n) a b=1:=by
  exact ⟨aw id (tag (fun _=>0)),bw id (blk (fun _=>0) 0),blk_tight _ _⟩
def fAA (f:Arr (X n) (Y n))(i j:C n):ℝ:=f (Sum.inl i,Sum.inl j)
def fEA (f:Arr (X n) (Y n))(p:P)(j:C n):ℝ:=f (Sum.inr p,Sum.inl j)
def fAB (f:Arr (X n) (Y n))(i:C n)(t:T):ℝ:=f (Sum.inl i,Sum.inr t)
def fEB (f:Arr (X n) (Y n))(p:P)(t:T):ℝ:=f (Sum.inr p,Sum.inr t)
def corner (f:Arr (X n) (Y n))(a b:C n→C n):ℝ:=∑i,∑j,if a i=b j then fAA f i j else 0
theorem ite_fun_irrel (p:Prop)(d1 d2:Decidable p):@ite ℝ p d1=@ite ℝ p d2:=by
  have h:d1=d2:=Subsingleton.elim _ _
  subst d2;rfl
theorem lin_blocks (f:Arr (X n) (Y n))(a b:C n→C n)(e:P→C n)(z:T→C n):
    lin f (aw a e) (bw b z)=corner f a b+
    (∑p,∑j,if e p=b j then fEA f p j else 0)+
    (∑t,∑i,if a i=z t then fAB f i t else 0)+
    ∑p,∑t,if e p=z t then fEB f p t else 0:=by
  classical
  unfold lin corner fAA fEA fAB fEB aw bw
  simp only[Fintype.sum_prod_type,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib]
  rw[Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun t i=>if a i=z t then f (Sum.inl i,Sum.inr t) else 0)]
  simp only[add_assoc]
  congr! 12
  all_goals exact ite_fun_irrel _ _ _
def diag (f:Arr (X n) (Y n)):ℝ:=∑i,fAA f i i
theorem id_corner (f:Arr (X n) (Y n)):corner f id id=diag f:=by simp[corner,diag]
theorem lin_clean (f:Arr (X n) (Y n))(e:P→C n)(z:T→C n):
    lin f (aw id e) (bw id z)=diag f+(∑p,fEA f p (e p))+
      (∑t,fAB f (z t) t)+∑p,∑t,if e p=z t then fEB f p t else 0:=by
  rw[lin_blocks,id_corner]
  simp[id]
theorem clean_score (f:Arr (X n) (Y n))(e:T)(p:P)(z:T→C n)
    (hat:z e=tag e p)(other:∀t,t≠e→Avoid e t (z t)):
    lin f (aw id (tag e)) (bw id z)=diag f+
      (∑q,fEA f q (tag e q))+(∑t,fAB f (z t) t)+fEB f p e:=by
  rw[lin_clean]
  have h(q:P)(t:T):(tag e q=z t)↔(q=p∧t=e):=by
    constructor
    · intro h'
      by_cases ne:t=e
      · subst t;rw[hat] at h';exact ⟨tag_inj e h',rfl⟩
      · exact ((other t ne).2 q h').elim
    · rintro ⟨rfl,rfl⟩;exact hat.symm
  simp_rw[h]
  have E(q:P):(∑t:T,if q=p∧t=e then fEB f q t else 0)=if q=p then fEB f q e else 0:=by
    by_cases h:q=p <;>simp[h]
  simp[E]
theorem sum_delta {ι:Type}[Fintype ι](i:ι)(u v:ι→ℝ)(h:∀j,j≠i→u j=v j):
    (∑j,u j)-(∑j,v j)=u i-v i:=by
  classical
  rw[←Finset.sum_sub_distrib,Finset.sum_eq_single i]
  · intro j _ ne;simp[h j ne]
  · simp
#print axioms blk_tight
#print axioms clean_score
end
end ExcessSharp
