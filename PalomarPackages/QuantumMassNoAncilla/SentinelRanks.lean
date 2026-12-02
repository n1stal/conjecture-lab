module
public import SortCorrect
@[expose] public section
namespace MassProduction

def cmpPerm {n:ℕ} {α:Type*} [LinearOrder α] (p:Fin n×Fin n) (x:Fin n→α) : Equiv.Perm (Fin n) :=
  if x p.2 < x p.1 then Equiv.swap p.1 p.2 else Equiv.refl _

def netPerm {n:ℕ} {α:Type*} [LinearOrder α] (N:Network n) (x:Fin n→α) : Equiv.Perm (Fin n) :=
  match N with
  | [] => Equiv.refl _
  | p::ps => (netPerm ps (comparator p x)).trans (cmpPerm p x)

theorem comparator_eq_perm {n:ℕ} {α:Type*} [LinearOrder α] (p:Fin n×Fin n) (x:Fin n→α) :
    comparator p x=x ∘ cmpPerm p x := by
  simp only [comparator,cmpPerm]
  split <;> rfl

theorem runNet_eq_perm {n:ℕ} {α:Type*} [LinearOrder α] (N:Network n) (x:Fin n→α) :
    runNet N x=x ∘ netPerm N x := by
  induction N generalizing x with
  | nil => rfl
  | cons p ps ih =>
    rw [runNet,ih,netPerm]
    rw [comparator_eq_perm p x]
    rfl

def keys {D:ℕ} (x:Fin D→Fin D) : Fin (2*D)→ℕ :=
  fun i => if h:i.val<D then 2*i.val else 2*(x ⟨i.val-D,by omega⟩).val+1

theorem keys_left {D:ℕ} (x:Fin D→Fin D) (v:Fin D) :
    keys x (leftIndex D v)=2*v.val := by
  unfold keys
  have h : (leftIndex D v).val<D := v.isLt
  rw [dite_eq_left h]
  rfl

theorem keys_right {D:ℕ} (x:Fin D→Fin D) (i:Fin D) :
    keys x (rightIndex D i)=2*(x i).val+1 := by
  unfold keys
  have h : ¬(rightIndex D i).val<D := by dsimp [rightIndex];omega
  rw [dite_eq_right h]
  have he : (⟨(rightIndex D i).val-D,by have := (rightIndex D i).isLt;omega⟩:Fin D)=i :=
    Fin.ext (by simp [rightIndex])
  rw [he]

theorem keys_sentinel_unique {D:ℕ} (x:Fin D→Fin D) (v:Fin D) (i:Fin (2*D))
    (h:keys x i=2*v.val) : i=leftIndex D v := by
  obtain ⟨j,rfl⟩:=(halfEquiv D).surjective i
  cases j with
  | inl j =>
    rw [halfEquiv_left,keys_left] at h
    rw [halfEquiv_left]
    congr 1
    exact Fin.ext (by omega)
  | inr j =>
    rw [halfEquiv_right,keys_right] at h
    omega

def belowCount {D:ℕ} (x:Fin D→Fin D) (v:Fin D) : ℕ :=
  (Finset.univ.filter (fun i=> x i < v)).card

def belowKeyEquiv {D:ℕ} (x:Fin D→Fin D) (v:Fin D) :
    {i:Fin (2*D)//keys x i<2*v.val} ≃ Fin v.val ⊕ {i:Fin D//x i<v} :=
  let E := Equiv.subtypeEquiv (halfEquiv D).symm (p:=fun i=>keys x i<2*v.val)
    (q:=fun i=>keys x (halfEquiv D i)<2*v.val) (by intro i;simp)
  E.trans (Equiv.subtypeSum.trans (Equiv.sumCongr
    { toFun := fun i=>⟨i.val.val,by have h:=i.property;rw [halfEquiv_left,keys_left] at h;omega⟩
      invFun := fun i=>⟨⟨i.val,by omega⟩,by rw [halfEquiv_left,keys_left];have hi:=i.isLt;change 2*i.val<2*v.val;omega⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
    { toFun := fun i=>⟨i.val,by have h:=i.property;rw [halfEquiv_right,keys_right] at h;change (x i.val).val<v.val;omega⟩
      invFun := fun i=>⟨i.val,by rw [halfEquiv_right,keys_right];have h:=i.property;change (x i.val).val<v.val at h;omega⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }))

theorem belowKey_count {D:ℕ} (x:Fin D→Fin D) (v:Fin D) :
    Fintype.card {i:Fin (2*D)//keys x i<2*v.val} = v.val+belowCount x v := by
  rw [Fintype.card_congr (belowKeyEquiv x v),Fintype.card_sum,Fintype.card_fin]
  simp [belowCount,Fintype.card_subtype]

def uniqueRankEquiv {n:ℕ} (y:Fin n→ℕ) (hm:Monotone y) (j:Fin n)
    (hu:∀i,y i=y j→i=j) :
    {i:Fin n//y i<y j}≃Fin j.val where
  toFun i := ⟨i.val.val,by
    by_contra hn
    have h:y j≤y i.val:=hm (by change j.val≤i.val.val;omega)
    have hi:=i.property
    omega⟩
  invFun i := ⟨⟨i.val,by omega⟩,by
    have h : y ⟨i.val,by omega⟩≤y j:=hm (by change i.val≤j.val;omega)
    by_contra hc
    have h' : y ⟨i.val,by omega⟩=y j := by omega
    have he:=congrArg Fin.val (hu _ h')
    change i.val=j.val at he
    have hi:=i.isLt
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem sentinel_rank {D:ℕ} (x:Fin D→Fin D) (σ:Equiv.Perm (Fin (2*D)))
    (hs:Monotone (keys x ∘ σ)) (v:Fin D) :
    (σ.symm (leftIndex D v)).val = v.val + belowCount x v := by
  let j := σ.symm (leftIndex D v)
  have hkey : (keys x ∘ σ) j=2*v.val := by simp [j,keys_left]
  have hu : ∀i,(keys x ∘ σ) i=(keys x ∘ σ) j→i=j := by
    intro i hi
    rw [hkey] at hi
    have hh:=keys_sentinel_unique x v (σ i) hi
    exact σ.injective (by simpa [j] using hh)
  have he:=Fintype.card_congr (uniqueRankEquiv (keys x ∘ σ) hs j hu)
  rw [Fintype.card_fin] at he
  let eqv : {i:Fin (2*D)//(keys x ∘ σ) i < (keys x ∘ σ) j} ≃ {i:Fin (2*D)//keys x i<2*v.val} :=
    Equiv.subtypeEquiv σ (by intro i;simp only [hkey,Function.comp_apply])
  rw [← he,Fintype.card_congr eqv,belowKey_count]

#print axioms sentinel_rank
end MassProduction
