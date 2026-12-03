module
public import InfiniteStage
public import QuantumUnrestricted
@[expose] public section
namespace InfiniteEquality
open scoped BigOperators
noncomputable section
abbrev Beh (X Y C:Type):Type:=X→Y→C→C→ℝ
def normalised {X Y C:Type}[Fintype C](p:Beh X Y C):Prop:=
  (∀i j c d,0≤p i j c d)∧(∀i j,∑c,∑d,p i j c d=1)
def noSignal {X Y C:Type}[Fintype C](p:Beh X Y C):Prop:=
  normalised p∧(∀i j j' c,∑d,p i j c d=∑d,p i j' c d)∧
    (∀i i' j d,∑c,p i j c d=∑c,p i' j c d)
def diagZ {X Y C:Type}[Fintype C](p:Beh X Y C):Arr X Y:=fun e=>∑c,p e.1 e.2 c c
def group {U V C D:Type}[Fintype U][Fintype V](T:U→V→ℝ)(a:U→C)(b:V→D)(c:C)(d:D):ℝ:=by
  classical exact ∑u,∑v,if a u=c∧b v=d then T u v else 0
variable {U V C D P Q:Type} [Fintype U][Fintype V]
theorem group_nonneg (T:U→V→ℝ)(a:U→C)(b:V→D)(c:C)(d:D)(h:∀u v,0≤T u v):
    0≤group T a b c d:=by
  classical unfold group
  apply Finset.sum_nonneg;intro u _
  apply Finset.sum_nonneg;intro v _
  split <;>simp[h]
theorem group_left [Fintype C] (T:U→V→ℝ)(a:U→C)(b:V→D)(d:D):
    (by classical exact (∑c,group T a b c d)=(∑u,∑v,if b v=d then T u v else 0)):=by
  classical unfold group
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro u _
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro v _
  rw[Finset.sum_eq_single (a u)]
  · by_cases h:b v=d <;>simp[h]
  · intro c _ h;simp[Ne.symm h]
  · simp
theorem group_right [Fintype D] (T:U→V→ℝ)(a:U→C)(b:V→D)(c:C):
    (by classical exact (∑d,group T a b c d)=(∑u,∑v,if a u=c then T u v else 0)):=by
  classical unfold group
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro u _
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro v _
  rw[Finset.sum_eq_single (b v)]
  · by_cases h:a u=c <;>simp[h]
  · intro d _ h;simp[Ne.symm h]
  · simp
theorem group_total [Fintype C][Fintype D](T:U→V→ℝ)(a:U→C)(b:V→D):
    (∑c,∑d,group T a b c d)=∑u,∑v,T u v:=by
  classical
  simp_rw[group_right]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro u _
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro v _
  rw[Finset.sum_eq_single (a u)]
  · simp
  · intro c _ h;simp[Ne.symm h]
  · simp
theorem group_diag [Fintype C](T:U→V→ℝ)(a:U→C)(b:V→C):
    (by classical exact (∑c,group T a b c c)=∑u,∑v,if a u=b v then T u v else 0):=by
  classical unfold group
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro u _
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro v _
  rw[Finset.sum_eq_single (a u)]
  · by_cases h:a u=b v
    · simp[h]
    · simp[h,Ne.symm h]
  · intro c _ h;simp[Ne.symm h]
  · simp
theorem grouping_id (T:U→V→ℝ)(u:U)(v:V):group T id id u v=T u v:=by
  classical unfold group
  rw[Finset.sum_eq_single u]
  · rw[Finset.sum_eq_single v]
    · simp
    · intro b _ ne;simp[ne]
    · simp
  · intro a _ ne;simp[ne]
  · simp
theorem group_comp [Fintype C][Fintype D](T:U→V→ℝ)(a:U→C)(b:V→D)
    (f:C→P)(g:D→Q)(p:P)(q:Q):
    group (group T a b) f g p q=group T (f∘a) (g∘b) p q:=by
  classical
  unfold group
  have combine(c:C)(d:D):
      (if f c=p∧g d=q then ∑u,∑v,if a u=c∧b v=d then T u v else 0 else 0)=
        ∑u,∑v,if (f c=p∧g d=q)∧(a u=c∧b v=d) then T u v else 0:=by
    by_cases h:f c=p∧g d=q <;>simp[h]
  simp_rw[combine]
  have first(c:C):
      (∑d,∑u,∑v,if (f c=p∧g d=q)∧(a u=c∧b v=d) then T u v else 0)=
      ∑u,∑d,∑v,if (f c=p∧g d=q)∧(a u=c∧b v=d) then T u v else 0:=Finset.sum_comm
  simp_rw[first]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro u _
  have second(c:C):
      (∑d,∑v,if (f c=p∧g d=q)∧(a u=c∧b v=d) then T u v else 0)=
      ∑v,∑d,if (f c=p∧g d=q)∧(a u=c∧b v=d) then T u v else 0:=Finset.sum_comm
  simp_rw[second]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro v _
  rw[Finset.sum_eq_single (a u)]
  · rw[Finset.sum_eq_single (b v)]
    · simp
    · intro d _ h;simp[Ne.symm h]
    · simp
  · intro c _ h;simp[Ne.symm h]
  · simp
section Push
variable {X Y X' Y' C' :Type} [Fintype C][Fintype C']
def push (p:Beh X Y C)(x:X'→X)(y:Y'→Y)(a:X'→C→C')(b:Y'→C→C'):Beh X' Y' C':=
  fun i j c d=>group (p (x i) (y j)) (a i) (b j) c d
theorem push_normal (p:Beh X Y C)(x:X'→X)(y:Y'→Y)(a:X'→C→C')(b:Y'→C→C')
    (h:normalised p):normalised (push p x y a b):=by
  constructor
  · intro i j c d
    exact group_nonneg _ _ _ _ _ (h.1 _ _)
  · intro i j
    exact (group_total _ _ _).trans (h.2 _ _)
theorem push_ns (p:Beh X Y C)(x:X'→X)(y:Y'→Y)(a:X'→C→C')(b:Y'→C→C')
    (h:noSignal p):noSignal (push p x y a b):=by
  classical
  refine ⟨push_normal p x y a b h.1,?_,?_⟩
  · intro i j j' c
    simp only[push,group_right]
    apply Finset.sum_congr rfl;intro u _
    by_cases t:a i u=c
    · simpa[t] using h.2.1 (x i) (y j) (y j') u
    · simp[t]
  · intro i i' j d
    simp only[push,group_left]
    rw[Finset.sum_comm,show (∑u:C,∑v:C,if b j v=d then p (x i') (y j) u v else 0)=
        ∑v:C,∑u:C,if b j v=d then p (x i') (y j) u v else 0 from Finset.sum_comm]
    apply Finset.sum_congr rfl;intro v _
    by_cases t:b j v=d
    · simpa[t] using h.2.2 (x i) (x i') (y j) v
    · simp[t]
end Push
section Add
variable {X Y:Type}[Fintype C]
def outputMap (i:Option X)(c:C):Option C:=i.elim none (fun _=>some c)
def pad (p:Beh X Y C)(i:X)(j:Y):Beh (Option X) (Option Y) (Option C):=
  push p (fun x=>x.getD i) (fun y=>y.getD j) outputMap outputMap
theorem pad_diag_old (p:Beh X Y C)(i:X)(j:Y)(x:X)(y:Y):
    diagZ (pad p i j) (some x,some y)=diagZ p (x,y):=by
  classical
  unfold diagZ pad push
  rw[group_diag]
  simp only[outputMap,Option.elim_some,Option.getD_some,Option.some.injEq]
  apply Finset.sum_congr rfl;intro c _
  rw[Finset.sum_eq_single c]
  · simp
  · intro d _ ne;simp[Ne.symm ne]
  · simp
theorem pad_diag_A (p:Beh X Y C)(i:X)(j:Y)(x:X):
    diagZ (pad p i j) (some x,none)=0:=by
  classical simp[diagZ,pad,push,group_diag,outputMap]
theorem pad_diag_B (p:Beh X Y C)(i:X)(j:Y)(y:Y):
    diagZ (pad p i j) (none,some y)=0:=by
  classical simp[diagZ,pad,push,group_diag,outputMap]
theorem pad_diag_new (p:Beh X Y C)(i:X)(j:Y)(h:normalised p):
    diagZ (pad p i j) (none,none)=1:=by
  classical
  unfold diagZ pad push
  rw[group_diag]
  simpa[outputMap] using h.2 i j
end Add
end
end InfiniteEquality
