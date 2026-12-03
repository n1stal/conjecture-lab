module
public import OrdinaryBitWords
public import InfiniteOrdinaryScore
@[expose] public section
namespace OrdinaryExcess
open InfiniteEquality ExcessSharp
open scoped BigOperators Matrix
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedVariables false

abbrev An:=Fin 12
abbrev Bl:=Fin 64
def anchor (j:An):J:=Fin.castAdd 64 j
def block (t:Bl):J:=Fin.natAdd 12 t
def ia (q:Word)(i:I):L0:=labelAt q.a i.val
def ib (q:Word)(j:J):L0:=labelAt q.b j.val
/-- Exactly the previously proved raw signed equality tightness. -/
def IndexedTight (a:I→L0)(b:J→L0):Prop:=loss (w 0) (a∘ax) (b∘byx)=1
theorem idx_word_tight (q:Word)(e:I×J)(H:WordCheck q e):IndexedTight (ia q) (ib q):=word_tight q e H
structure PairWord where
  u:Word
  v:Word
  eu:I×J
  ev:I×J
def pairCheck (t:Bl)(r:PairWord):Prop:=
  WordCheck r.u r.eu∧WordCheck r.v r.ev∧r.u.a=r.v.a∧
  ∀y:J,y≠block t→ib r.u y=ib r.v y
instance (t:Bl)(r:PairWord):Decidable (pairCheck t r):=by
  unfold pairCheck
  infer_instance
def hfun (u:L0):ℤ:=(if u=0 then 1 else 0)-(if u=1 then 1 else 0)
def sfun (u:L0):ℤ:=(if u=2 then 1 else 0)-(if u=3 then 1 else 0)
def gs (u v:L0):ℤ:=hfun u*sfun v+sfun u*hfun v
def ga (u v:L0):ℤ:=hfun u*sfun v-sfun u*hfun v
def gh (u v:L0):ℤ:=if u=v then hfun u else 0
def joint (g:L0→L0→ℤ)(c:I→J→ℝ)(a:I→L0)(b:J→L0):ℝ:=
  ∑x:I,∑y:J,c x y*(g (a x) (b y):ℝ)
def withMarg (c:I→J→ℝ)(α:I→ℝ)(β:J→ℝ)(a:I→L0)(b:J→L0):ℝ:=
  joint gh c a b+(∑x,α x*(hfun (a x):ℝ))+(∑y,β y*(hfun (b y):ℝ))
def NullJoint (g:L0→L0→ℤ)(c:I→J→ℝ):Prop:=∀a b,IndexedTight a b→joint g c a b=0
def NullMarg (c:I→J→ℝ)(α:I→ℝ)(β:J→ℝ):Prop:=∀a b,IndexedTight a b→withMarg c α β a b=0
def colRow (g:L0→L0→ℤ)(t:Bl)(r:PairWord)(x:I):ℤ:=
  g (ia r.u x) (ib r.v (block t))-g (ia r.u x) (ib r.u (block t))
def margDiff (t:Bl)(r:PairWord):ℤ:=hfun (ib r.v (block t))-hfun (ib r.u (block t))
def colRowH (t:Bl)(r:PairWord):Fin 16→ℤ:=Fin.snoc (colRow gh t r) (margDiff t r)
theorem pair_joint (g:L0→L0→ℤ)(c:I→J→ℝ)(t:Bl)(r:PairWord)(H:pairCheck t r):
    joint g c (ia r.v) (ib r.v)-joint g c (ia r.u) (ib r.u)=
      ∑x:I,(colRow g t r x:ℝ)*c x (block t):=by
  have eq:ia r.v=ia r.u:=by unfold ia;rw[H.2.2.1]
  rw[eq];unfold joint;rw[←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro x _
  have d:=sum_delta (block t)
    (fun y=>c x y*(g (ia r.u x) (ib r.v y):ℝ))
    (fun y=>c x y*(g (ia r.u x) (ib r.u y):ℝ))
    (by intro y hy;rw[H.2.2.2 y hy])
  rw[d];unfold colRow;push_cast;ring
theorem pair_marg (c:I→J→ℝ)(α:I→ℝ)(β:J→ℝ)(t:Bl)(r:PairWord)(H:pairCheck t r):
    withMarg c α β (ia r.v) (ib r.v)-withMarg c α β (ia r.u) (ib r.u)=
      (∑x:I,(colRow gh t r x:ℝ)*c x (block t))+(margDiff t r:ℝ)*β (block t):=by
  have j:=pair_joint gh c t r H
  have eq:ia r.v=ia r.u:=by unfold ia;rw[H.2.2.1]
  have d:=sum_delta (block t)
    (fun y=>β y*(hfun (ib r.v y):ℝ))
    (fun y=>β y*(hfun (ib r.u y):ℝ))
    (by intro y hy;rw[H.2.2.2 y hy])
  unfold withMarg margDiff
  push_cast
  rw[eq]
  rw[eq] at j
  linarith [d,j]
def squareMatches {n:ℕ}(M:Matrix (Fin n) (Fin n) ℤ)(rows:Fin n→TernaryRank.Packed):Prop:=
  ∀i j,TernaryRank.val (rows i) j.val=(M i j:ZMod 3)
def squareInverse {n:ℕ}(rows inv:Fin n→TernaryRank.Packed):Prop:=
  ∀i,TernaryRank.combine rows (inv i)=TernaryRank.unit i.val
structure ColCert (g:L0→L0→ℤ)(t:Bl) where
  words:Fin 15→PairWord
  rows:Fin 15→TernaryRank.Packed
  inv:Fin 15→TernaryRank.Packed
  tight:∀i,pairCheck t (words i)
  matchRows:squareMatches (fun i j=>colRow g t (words i) j) rows
  inverse:squareInverse rows inv
structure ColCertH (t:Bl) where
  words:Fin 16→PairWord
  rows:Fin 16→TernaryRank.Packed
  inv:Fin 16→TernaryRank.Packed
  tight:∀i,pairCheck t (words i)
  matchRows:squareMatches (fun i j=>colRowH t (words i) j) rows
  inverse:squareInverse rows inv
theorem col_kill (g:L0→L0→ℤ)(c:I→J→ℝ)(t:Bl)(R:ColCert g t)(N:NullJoint g c):
    ∀x:I,c x (block t)=0:=by
  let M:Matrix (Fin 15) (Fin 15) ℤ:=fun i j=>colRow g t (R.words i) j
  apply TernaryRank.real_null M (TernaryRank.det_ne M R.rows R.inv R.matchRows R.inverse)
  intro i
  have h:=pair_joint g c t (R.words i) (R.tight i)
  rw[N _ _ (idx_word_tight _ _ (R.tight i).2.1),N _ _ (idx_word_tight _ _ (R.tight i).1),sub_self] at h
  exact h.symm
theorem col_killH (c:I→J→ℝ)(α:I→ℝ)(β:J→ℝ)(t:Bl)(R:ColCertH t)(N:NullMarg c α β):
    (∀x:I,c x (block t)=0)∧β (block t)=0:=by
  let M:Matrix (Fin 16) (Fin 16) ℤ:=fun i j=>colRowH t (R.words i) j
  let v:Fin 16→ℝ:=Fin.snoc (fun x:I=>c x (block t)) (β (block t))
  have H:∀j,v j=0:=by
    apply TernaryRank.real_null M (TernaryRank.det_ne M R.rows R.inv R.matchRows R.inverse)
    intro i
    have h:=pair_marg c α β t (R.words i) (R.tight i)
    rw[N _ _ (idx_word_tight _ _ (R.tight i).2.1),N _ _ (idx_word_tight _ _ (R.tight i).1),sub_self] at h
    rw[Fin.sum_univ_castSucc]
    simpa only[M,v,colRowH,Fin.snoc_castSucc,Fin.snoc_last] using h.symm
  constructor
  · intro x;simpa[v] using H x.castSucc
  · simpa only[v,Fin.snoc_last] using H (Fin.last 15)
structure SingleWord where
  w:Word
  e:I×J
def singleCheck (r:SingleWord):Prop:=WordCheck r.w r.e
instance (r:SingleWord):Decidable (singleCheck r):=by unfold singleCheck;infer_instance
def flat {α:Type}(v:I→An→α):Fin 180→α:=fun i=>v ((finProdFinEquiv (m:=15) (n:=12)).symm i).1 ((finProdFinEquiv (m:=15) (n:=12)).symm i).2
def append {α:Type}{m n:ℕ}(v:Fin m→α)(u:Fin n→α):Fin (m+n)→α:=
  fun i=>Sum.elim v u (finSumFinEquiv.symm i)
theorem sum_split {α:Type}[AddCommMonoid α]{m n:ℕ}(f:Fin (m+n)→α):
    (∑i,f i)=(∑x:Fin m,f (Fin.castAdd n x))+(∑y:Fin n,f (Fin.natAdd m y)):=by
  calc
    _=∑s:Fin m⊕Fin n,f (finSumFinEquiv s):=Fintype.sum_equiv finSumFinEquiv.symm _ _ (fun i=>by simp)
    _=_:=by simp[Fintype.sum_sum_type]
theorem dot_append {m n:ℕ}(a:Fin m→ℤ)(b:Fin n→ℤ)(x:Fin m→ℝ)(y:Fin n→ℝ):
    (∑i,(append (α:=ℤ) a b i:ℝ)*append x y i)=(∑i,(a i:ℝ)*x i)+(∑j,(b j:ℝ)*y j):=by
  rw[sum_split]
  simp[append]
theorem dot_flat (a:I→An→ℤ)(c:I→An→ℝ):
    (∑i:Fin 180,(flat (α:=ℤ) a i:ℝ)*flat c i)=∑x:I,∑j:An,(a x j:ℝ)*c x j:=by
  calc
    _=∑p:I×An,(a p.1 p.2:ℝ)*c p.1 p.2:=Fintype.sum_equiv (finProdFinEquiv (m:=15) (n:=12)).symm _ _ (fun _=>rfl)
    _=_:=Fintype.sum_prod_type _
def anchorRow (g:L0→L0→ℤ)(r:SingleWord):Fin 180→ℤ:=
  flat (fun x j=>g (ia r.w x) (ib r.w (anchor j)))
def anchorRowH (r:SingleWord):Fin 207→ℤ:=
  append (anchorRow gh r) (append (fun x:I=>hfun (ia r.w x)) (fun j:An=>hfun (ib r.w (anchor j))))
structure AnchorCert (g:L0→L0→ℤ) where
  words:Fin 180→SingleWord
  rows:Fin 180→TernaryRank.Packed
  inv:Fin 180→TernaryRank.Packed
  tight:∀i,singleCheck (words i)
  matchRows:squareMatches (fun i j=>anchorRow g (words i) j) rows
  inverse:squareInverse rows inv
structure AnchorCertH where
  words:Fin 207→SingleWord
  rows:Fin 207→TernaryRank.Packed
  inv:Fin 207→TernaryRank.Packed
  tight:∀i,singleCheck (words i)
  matchRows:squareMatches (fun i j=>anchorRowH (words i) j) rows
  inverse:squareInverse rows inv
theorem anchor_joint (g:L0→L0→ℤ)(c:I→J→ℝ)(B:∀x t,c x (block t)=0)(a:I→L0)(b:J→L0):
    joint g c a b=∑x:I,∑j:An,(g (a x) (b (anchor j)):ℝ)*c x (anchor j):=by
  unfold joint
  apply Finset.sum_congr rfl;intro i _
  rw[sum_split (m:=12) (n:=64)]
  have hb(t:Bl):c i (Fin.natAdd 12 t)=0:=B i t
  simp[anchor,hb,mul_comm]
theorem anchor_kill (g:L0→L0→ℤ)(c:I→J→ℝ)(R:AnchorCert g)(N:NullJoint g c)
    (B:∀x t,c x (block t)=0):∀x j,c x (anchor j)=0:=by
  let M:Matrix (Fin 180) (Fin 180) ℤ:=fun i j=>anchorRow g (R.words i) j
  let v:Fin 180→ℝ:=flat (fun x j=>c x (anchor j))
  have H:∀j,v j=0:=by
    apply TernaryRank.real_null M (TernaryRank.det_ne M R.rows R.inv R.matchRows R.inverse)
    intro i
    have h:=N _ _ (idx_word_tight _ _ (R.tight i))
    rw[anchor_joint g c B] at h
    change (∑j,(flat (α:=ℤ) (fun x t=>g (ia (R.words i).w x) (ib (R.words i).w (anchor t))) j:ℝ)*
      flat (fun x t=>c x (anchor t)) j)=0
    rwa[dot_flat]
  intro x j
  simpa[v,flat] using H (finProdFinEquiv (x,j))
theorem anchor_marg (c:I→J→ℝ)(α:I→ℝ)(β:J→ℝ)(B:∀x t,c x (block t)=0)(D:∀t,β (block t)=0)
    (a:I→L0)(b:J→L0):
    withMarg c α β a b=(∑x:I,∑j:An,(gh (a x) (b (anchor j)):ℝ)*c x (anchor j))+
      (∑x:I,(hfun (a x):ℝ)*α x)+(∑j:An,(hfun (b (anchor j)):ℝ)*β (anchor j)):=by
  unfold withMarg;rw[anchor_joint gh c B,sum_split (m:=12) (n:=64) (f:=fun y=>β y*(hfun (b y):ℝ))]
  have hb(t:Bl):β (Fin.natAdd 12 t)=0:=D t
  simp[anchor,hb,mul_comm]
theorem anchor_killH (c:I→J→ℝ)(α:I→ℝ)(β:J→ℝ)(R:AnchorCertH)(N:NullMarg c α β)
    (B:∀x t,c x (block t)=0)(D:∀t,β (block t)=0):
    (∀x j,c x (anchor j)=0)∧(∀x,α x=0)∧∀j,β (anchor j)=0:=by
  let M:Matrix (Fin 207) (Fin 207) ℤ:=fun i j=>anchorRowH (R.words i) j
  let v:Fin 207→ℝ:=append (flat (fun x j=>c x (anchor j))) (append α (fun j:An=>β (anchor j)))
  have H:∀j,v j=0:=by
    apply TernaryRank.real_null M (TernaryRank.det_ne M R.rows R.inv R.matchRows R.inverse)
    intro i
    have h:=N _ _ (idx_word_tight _ _ (R.tight i))
    rw[anchor_marg c α β B D] at h
    change (∑j,(append (α:=ℤ) (anchorRow gh (R.words i)) (append (fun x:I=>hfun (ia (R.words i).w x))
      (fun t:An=>hfun (ib (R.words i).w (anchor t)))) j:ℝ)*v j)=0
    unfold v
    rw[dot_append,dot_append]
    unfold anchorRow
    rw[dot_flat]
    linarith
  refine ⟨?_,?_,?_⟩
  · intro x j
    have z:=H (finSumFinEquiv (Sum.inl (finProdFinEquiv (x,j)) : Fin 180⊕Fin 27))
    simpa[v,append,flat] using z
  · intro x
    have z:=H (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inl x : I⊕An)) : Fin 180⊕Fin 27))
    simpa[v,append] using z
  · intro j
    have z:=H (finSumFinEquiv (Sum.inr (finSumFinEquiv (Sum.inr j : I⊕An)) : Fin 180⊕Fin 27))
    simpa[v,append] using z
theorem split_zero (c:I→J→ℝ)(A:∀x j,c x (anchor j)=0)(B:∀x t,c x (block t)=0):∀x y,c x y=0:=by
  intro x y
  obtain ⟨z,rfl⟩:=(finSumFinEquiv (m:=12) (n:=64)).surjective y
  cases z with
  | inl j=>exact A x j
  | inr t=>exact B x t
theorem split_zero_marg (β:J→ℝ)(A:∀j,β (anchor j)=0)(B:∀t,β (block t)=0):∀y,β y=0:=by
  intro y
  obtain ⟨z,rfl⟩:=(finSumFinEquiv (m:=12) (n:=64)).surjective y
  cases z with
  | inl j=>exact A j
  | inr t=>exact B t
theorem no_null_joint (g:L0→L0→ℤ)(C:∀t,ColCert g t)(A:AnchorCert g)(c:I→J→ℝ)(N:NullJoint g c):
    ∀x y,c x y=0:=by
  have B (x:I)(t:Bl):c x (block t)=0:=col_kill g c t (C t) N x
  exact split_zero c (anchor_kill g c A N B) B
theorem no_null_marg (C:∀t,ColCertH t)(A:AnchorCertH)(c:I→J→ℝ)(α:I→ℝ)(β:J→ℝ)(N:NullMarg c α β):
    (∀x y,c x y=0)∧(∀x,α x=0)∧∀y,β y=0:=by
  have B (x:I)(t:Bl):c x (block t)=0:=(col_killH c α β t (C t) N).1 x
  have D (t:Bl):β (block t)=0:=(col_killH c α β t (C t) N).2
  have H:=anchor_killH c α β A N B D
  exact ⟨split_zero c H.1 B,H.2.1,split_zero_marg β H.2.2 D⟩
#print axioms no_null_joint
#print axioms no_null_marg
end
end OrdinaryExcess
