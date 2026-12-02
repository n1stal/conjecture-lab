module
public import Specs
@[expose] public section
open Finset
namespace FSPrefix
variable {κ:Type} [Fintype κ] [DecidableEq κ] {a:κ→ℕ}

omit [DecidableEq κ] in
theorem classSum_zero_iff (x:Ground a→ℝ) (hx:x∈Q a) (i:κ) :
    classSum x i=0 ↔ ∀ j:Fin (a i),x ⟨i,j⟩=0 := by
  unfold classSum
  rw [sum_eq_zero_iff_of_nonneg (fun j _=>hx.1 ⟨i,j⟩)]
  simp

noncomputable def unsat (x:Ground a→ℝ) :Finset κ := by
  classical exact univ.filter (fun i=>classSum x i<1)

noncomputable def supp (x:Ground a→ℝ) (i:κ):Finset (Fin (a i)) := by
  classical exact univ.filter (fun j=>0<x ⟨i,j⟩)

omit [DecidableEq κ] in
@[simp] theorem mem_unsat (x:Ground a→ℝ) (i:κ) :i∈unsat x ↔ classSum x i<1 := by
  classical simp [unsat]

omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem mem_supp (x:Ground a→ℝ) (i:κ) (j:Fin (a i)) :j∈supp x i ↔ 0<x ⟨i,j⟩ := by
  classical simp [supp]

omit [DecidableEq κ] in
theorem unsat_nonempty (x:Ground a→ℝ) (hx:x∈Q a) : (unsat x).Nonempty :=by
  by_contra hn
  have hh:∀i,classSum x i=1:=fun i=>le_antisymm (hx.2.1 i) (le_of_not_gt (fun h=>hn ⟨i,(mem_unsat x i).mpr h⟩))
  have hs:=deficit_sum x hx
  simp [hh] at hs

theorem support_nonempty_iff (x:Ground a→ℝ) (hx:x∈Q a) (i:κ) :
    (supp x i).Nonempty ↔ unsat x≠{i} := by
  classical
  have hzero:(supp x i).Nonempty ↔ classSum x i≠0 := by
    rw [ne_eq,classSum_zero_iff x hx]
    simp only [Finset.Nonempty,mem_supp,not_forall]
    exact exists_congr (fun j=>⟨ne_of_gt,fun h=>lt_of_le_of_ne (hx.1 ⟨i,j⟩) (Ne.symm h)⟩)
  rw [hzero]
  apply not_congr
  constructor
  · intro hi
    have hmem:i∈unsat x :=(mem_unsat x i).mpr (by rw [hi];norm_num)
    apply le_antisymm
    · intro j hj
      by_contra hne
      have hn:j≠i:=by simpa using hne
      have h1:=deficit_sum x hx
      rw [←sum_erase_add _ _ (mem_univ i),hi] at h1
      have hsum:(∑ j∈univ.erase i,(1-classSum x j))=0:=by linarith
      have hj0:= (sum_eq_zero_iff_of_nonneg (fun j _=>sub_nonneg.mpr (hx.2.1 j))).mp hsum j (mem_erase.mpr ⟨hn,mem_univ _⟩)
      have := (mem_unsat x j).mp hj
      linarith
    · intro j hj
      have he:j=i:=by simpa using hj
      rwa [he]
  · intro hi
    have ho:∀j,j≠i→classSum x j=1 := by
      intro j hj
      apply le_antisymm (hx.2.1 j)
      apply le_of_not_gt
      intro h
      have hh: j∈unsat x := (mem_unsat x j).mpr h
      rw [hi,mem_singleton] at hh
      exact hj hh
    have h1:=deficit_sum x hx
    rw [←sum_erase_add _ _ (mem_univ i)] at h1
    have hh:(∑ j∈univ.erase i,(1-classSum x j))=0 :=
      sum_eq_zero (fun j hj=>by rw [ho j (mem_erase.mp hj).1,sub_self])
    rw [hh] at h1
    linarith

noncomputable def specAt (x:Ground a→ℝ) (hx:x∈Q a):FaceSpec a :=
  ⟨unsat x,supp x,unsat_nonempty x hx,support_nonempty_iff x hx⟩

theorem active_eq_spec (x:Ground a→ℝ) (hx:x∈Q a):
    ActiveFace ineqDual ineqBound totalDual ((Fintype.card κ:ℝ)-1) x=FaceOf (specAt x hx) := by
  ext y
  simp only [ActiveFace,FaceOf,Set.mem_ofPred_eq,←Q_eq_polyhed]
  constructor
  · rintro ⟨hy,hj⟩
    refine ⟨hy,?_,?_⟩
    · intro e he
      have hxe:x e=0:=le_antisymm (le_of_not_gt (fun h=>he ((mem_supp x e.1 e.2).mpr h))) (hx.1 e)
      have hh:=hj (Sum.inl e) (by simp [ineqBound,hxe])
      simpa [ineqBound] using hh
    · intro i hi
      have hxi:classSum x i=1:=le_antisymm (hx.2.1 i) (le_of_not_gt (fun h=>hi ((mem_unsat x i).mpr h)))
      have hh:=hj (Sum.inr i) (by simp [ineqBound,hxi])
      simpa [ineqBound] using hh
  · rintro ⟨hy,hS,hT⟩
    refine ⟨hy,?_⟩
    intro j hj
    cases j with
    | inl e =>
      have he:x e=0 :=by simpa [ineqBound] using hj
      have hn:e.2∉(specAt x hx).S e.1:=by change _∉supp x _; simp [he]
      simpa [ineqBound] using hS e hn
    | inr i =>
      have he:classSum x i=1 :=by simpa [ineqBound] using hj
      have hn:i∉(specAt x hx).T:=by change _∉unsat x; simp [he]
      simpa [ineqBound] using hT i hn

theorem faceOf_subset {d e:FaceSpec a} (h:FaceOf d⊆FaceOf e):
    d.T⊆e.T ∧ ∀ i,d.S i⊆e.S i := by
  have hm:=h (point_mem_face d)
  refine ⟨?_,?_⟩
  · intro i hi
    by_contra he
    have h1:=hm.2.2 i he
    rw [point_classSum] at h1
    exact (ne_of_lt ((mass_lt_one d i).mpr hi)) h1
  · intro i j hj
    by_contra he
    have h1:=hm.2.1 ⟨i,j⟩ he
    exact (ne_of_gt ((point_pos d ⟨i,j⟩).mpr hj)) h1

theorem faceOf_injective : Function.Injective (FaceOf (a:=a)) := by
  intro d e h
  have h1:=faceOf_subset (show FaceOf d⊆FaceOf e by rw [h])
  have h2:=faceOf_subset (show FaceOf e⊆FaceOf d by rw [h])
  have hT:=le_antisymm h1.1 h2.1
  have hS: d.S=e.S:=funext (fun i=>le_antisymm (h1.2 i) (h2.2 i))
  cases d; cases e; simp_all

noncomputable def faceEquiv : FaceSpec a ≃ {F:Set (Ground a→ℝ) // F.Nonempty ∧ IsExposed ℝ (Q a) F} :=
  Equiv.ofBijective (fun d=>⟨FaceOf d,⟨point d,point_mem_face d⟩,face_exposed d⟩) (by
    constructor
    · intro d e h; exact faceOf_injective (congrArg Subtype.val h)
    · rintro ⟨F,hN,hE⟩
      rw [Q_eq_polyhed] at hE
      obtain ⟨x,hx,hF⟩:=nonempty_active_of_exposed _ _ _ _ hN hE
      have hxQ:x∈Q a:= by rw [Q_eq_polyhed]; exact (hF ▸ hx).1
      refine ⟨specAt x hxQ,Subtype.ext ?_⟩
      change FaceOf (specAt x hxQ)=F
      exact (active_eq_spec x hxQ).symm.trans hF.symm)

end FSPrefix
