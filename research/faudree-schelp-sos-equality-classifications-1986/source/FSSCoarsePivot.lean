module
public import FSSCoarseGeometry
public import FSSPivotFactor
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical

theorem coarse_mem {k m r:ℕ} {hk:0<k} {A:Finset (Fin (m*k+r)→Bool)}
    (w:Fin (m*k+r)→Bool) :
    coarseEquiv k m r hk w∈coarseFamily hk A↔w∈A := by
  classical
  unfold coarseFamily
  constructor
  · intro h
    obtain ⟨v,hv,he⟩:=mem_map.mp h
    exact (coarseEquiv k m r hk).injective he ▸ hv
  · intro h
    exact mem_map.mpr ⟨w,h,rfl⟩

/-- The factor groups are literal disjoint subsets of the original l-cycle. -/
theorem coarse_full_pivot {k m:ℕ} (hk:2≤k) (hm:0<m)
    (A:Finset (Fin (m*k+0)→Bool)) (hA:CubeAgree k A)
    (H:∀i,Finset (CoarseV k m 0 (by omega : 0<k) i→Bool))
    (hH:∀i,ComplementSelector (H i))
    (hM:∀w:Word (CoarseV k m 0 (by omega : 0<k)),w∈coarseFamily (by omega : 0<k) A↔∀i,w i∈H i) :
    IntervalFace k A := by
  classical
  let V:=CoarseV k m 0 (by omega : 0<k)
  let emb:∀i,V i→Fin (m*k+0):=fun _ v=>v.1
  have hinj : Function.Injective (fun p:Sigma V=>emb p.1 p.2) := by
    rintro ⟨i,v⟩ ⟨j,w⟩ he
    have hvw : v.1=w.1 := he
    have hij : i=j := v.property.symm.trans ((congrArg
      (coarseIndex k m 0 (by omega : 0<k)) hvw).trans w.property)
    subst j
    have hEq : v=w := Subtype.ext hvw
    subst w
    rfl
  apply pivot_factor_face hk (by have:=coarse_mul_ge (k:=k) hm; omega)
    (ι:=Fin (k+0)) (by simp) emb hinj H hH A hA
  intro w
  rw [←coarse_mem w,hM]
  rfl

/-- Core+two-endpoint factorization of the coarse orbit system becomes
exactly k selector factors on disjoint original coordinate groups. -/
theorem coarse_pair_pivot {k m r:ℕ} (hk:2≤k) (hm:0<m)
    (A:Finset (Fin (m*k+r)→Bool)) (hA:CubeAgree k A)
    (T:Finset (Fin (k+r))) (hT:T.card=k-1) {a b:Fin (k+r)}
    (hab:a≠b) (haT:a∉T) (hbT:b∉T)
    (H:∀i,Finset (CoarseV k m r (by omega : 0<k) i→Bool))
    (G:Finset (CoarseV k m r (by omega : 0<k) a⊕CoarseV k m r (by omega : 0<k) b→Bool))
    (hH:∀i∈T,ComplementSelector (H i)) (hG:ComplementSelector G)
    (hM:∀w:Word (CoarseV k m r (by omega : 0<k)),w∈coarseFamily (by omega : 0<k) A↔
      (∀i∈T,w i∈H i)∧pairWord a b w∈G) :
    IntervalFace k A := by
  classical
  let W:=CoarseV k m r (by omega : 0<k)
  let ι:=Option {i:Fin (k+r)//i∈T}
  let V:ι→Type:=fun i=>match i with
    | none=>W a⊕W b
    | some j=>W j.1
  letI : ∀i,Fintype (V i):=fun i=>by cases i <;> dsimp [V,W] <;> infer_instance
  letI : ∀i,DecidableEq (V i):=fun i=>by cases i <;> dsimp [V,W] <;> infer_instance
  let emb:∀i,V i→Fin (m*k+r):=fun i=>match i with
    | none=>Sum.elim Subtype.val Subtype.val
    | some j=>Subtype.val
  let K:∀i,Finset (V i→Bool):=fun i=>match i with
    | none=>G
    | some j=>H j.1
  have hK : ∀i,ComplementSelector (K i) := by
    intro i
    cases i with
    | none=>exact hG
    | some i=>exact hH i.1 i.property
  have hinj : Function.Injective (fun p:Sigma V=>emb p.1 p.2) := by
    intro p q he
    rcases p with ⟨i,v⟩
    rcases q with ⟨j,w⟩
    cases i with
    | none =>
      cases j with
      | none =>
        change (Sum.elim Subtype.val Subtype.val v : Fin (m*k+r))=
          Sum.elim Subtype.val Subtype.val w at he
        cases v with
        | inl v =>
          cases w with
          | inl w =>
            have hval : v.1=w.1:=he
            obtain rfl : v=w:=Subtype.ext hval
            rfl
          | inr w =>
            have hval : v.1=w.1:=he
            exact (hab (v.property.symm.trans ((congrArg
              (coarseIndex k m r (by omega : 0<k)) hval).trans w.property))).elim
        | inr v =>
          cases w with
          | inl w =>
            have hval : v.1=w.1:=he
            exact (hab ((w.property.symm.trans ((congrArg
              (coarseIndex k m r (by omega : 0<k)) hval.symm).trans v.property)))).elim
          | inr w =>
            have hval : v.1=w.1:=he
            obtain rfl : v=w:=Subtype.ext hval
            rfl
      | some j =>
        change (Sum.elim Subtype.val Subtype.val v : Fin (m*k+r))=w.1 at he
        cases v with
        | inl v =>
          have hvw : v.1=w.1:=he
          have h : a=j.1:=v.property.symm.trans ((congrArg
            (coarseIndex k m r (by omega : 0<k)) hvw).trans w.property)
          exact (haT (by simpa [h] using j.property)).elim
        | inr v =>
          have hvw : v.1=w.1:=he
          have h : b=j.1:=v.property.symm.trans ((congrArg
            (coarseIndex k m r (by omega : 0<k)) hvw).trans w.property)
          exact (hbT (by simpa [h] using j.property)).elim
    | some i =>
      cases j with
      | none =>
        change v.1=(Sum.elim Subtype.val Subtype.val w : Fin (m*k+r)) at he
        cases w with
        | inl w =>
          have hvw : v.1=w.1:=he
          have h : i.1=a:=v.property.symm.trans ((congrArg
            (coarseIndex k m r (by omega : 0<k)) hvw).trans w.property)
          exact (haT (by simpa [h] using i.property)).elim
        | inr w =>
          have hvw : v.1=w.1:=he
          have h : i.1=b:=v.property.symm.trans ((congrArg
            (coarseIndex k m r (by omega : 0<k)) hvw).trans w.property)
          exact (hbT (by simpa [h] using i.property)).elim
      | some j =>
        have hvw : v.1=w.1:=he
        have h : i.1=j.1:=v.property.symm.trans ((congrArg
          (coarseIndex k m r (by omega : 0<k)) hvw).trans w.property)
        obtain rfl : i=j:=Subtype.ext h
        obtain rfl : v=w:=Subtype.ext hvw
        rfl
  have hcard : Fintype.card ι=k := by
    simp only [ι,Fintype.card_option,Fintype.card_coe,hT]
    omega
  apply pivot_factor_face hk (by have:=coarse_mul_ge (k:=k) hm; omega)
    hcard emb hinj K hK A hA
  intro w
  rw [←coarse_mem w,hM]
  constructor
  · intro h i
    cases i with
    | none =>
      have he : (fun v:V none=>w (emb none v))=pairWord a b (coarseEquiv k m r _ w) := by
        funext v
        cases v <;> rfl
      simpa [K,he] using h.2
    | some i=>exact h.1 i.1 i.property
  · intro h
    constructor
    · intro i hi
      exact h (some ⟨i,hi⟩)
    · have he : (fun v:V none=>w (emb none v))=pairWord a b (coarseEquiv k m r _ w) := by
        funext v
        cases v <;> rfl
      simpa [K,he] using h none

end FSS1986
