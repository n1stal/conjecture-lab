module
public import Specs
public import BlockLinear
@[expose] public section
open Finset
namespace FSPrefix
noncomputable section
variable {κ:Type} [Fintype κ] [DecidableEq κ] {a:κ→ℕ}
set_option maxHeartbeats 1000000

abbrev Support (d:FaceSpec a) := Σ i:κ, ↥(d.S i)
abbrev Block (d:FaceSpec a) := {i:κ // i∉d.T} ⊕ {_u:Unit // 2≤d.T.card}

omit [Fintype κ] [DecidableEq κ] in theorem support_slack_card (d:FaceSpec a) (e:Support d) (hi:e.1∈d.T):2≤d.T.card := by
  by_contra! h
  have h1:d.T.card=1:=by have:=d.nonempty.card_pos;omega
  obtain ⟨i,hi'⟩:=card_eq_one.mp h1
  have he:e.1=i:=by simpa [hi'] using hi
  have hh:d.T≠{e.1}:=(d.support_nonempty e.1).mp ⟨e.2.val,e.2.property⟩
  exact hh (by simpa [he] using hi')

def blockOf (d:FaceSpec a) (e:Support d):Block d :=
  if hi:e.1∈d.T then Sum.inr ⟨(),support_slack_card d e hi⟩ else Sum.inl ⟨e.1,hi⟩

omit [Fintype κ] in theorem blockOf_left_iff (d:FaceSpec a) (e:Support d) (i:{i:κ//i∉d.T}):
    blockOf d e=Sum.inl i ↔ e.1=i.val := by
  unfold blockOf
  split_ifs with h
  · simp
    intro hh
    exact i.property (hh ▸ h)
  · simp [Subtype.ext_iff]

omit [Fintype κ] in theorem blockOf_surj (d:FaceSpec a):Function.Surjective (blockOf d) := by
  intro b
  cases b with
  | inl i =>
    have hn:d.T≠{i.val}:=fun h=>i.property (by simp [h])
    obtain ⟨e,he⟩: (d.S i.val).Nonempty := (d.support_nonempty _).mpr hn
    exact ⟨⟨i.val,⟨e,he⟩⟩,(blockOf_left_iff d _ i).mpr rfl⟩
  | inr u =>
    obtain ⟨i,hi⟩:=d.nonempty
    have hn:d.T≠{i} := by intro h; have hh:=u.property; simp [h] at hh
    obtain ⟨e,he⟩: (d.S i).Nonempty := (d.support_nonempty _).mpr hn
    refine ⟨⟨i,⟨e,he⟩⟩,?_⟩
    unfold blockOf
    rw [dite_eq_left hi]

def supportedExtend (d:FaceSpec a) (v:Support d→ℝ) : Ground a→ℝ :=
  fun e=>if h:e.2∈d.S e.1 then v ⟨e.1,⟨e.2,h⟩⟩ else 0

omit [Fintype κ] [DecidableEq κ] in theorem supportedExtend_class (d:FaceSpec a) (v:Support d→ℝ) (i:κ):
    classSum (supportedExtend d v) i = ∑ e:↥(d.S i),v ⟨i,e⟩ := by
  change (∑j:Fin (a i),if h:j∈d.S i then v ⟨i,⟨j,h⟩⟩ else 0)=_
  calc
    _ = ∑ j∈d.S i,if h:j∈d.S i then v ⟨i,⟨j,h⟩⟩ else 0 := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ hj
      simp [hj]
    _ = _ := by
      rw [←Finset.sum_attach]
      change _ = ∑ e∈(d.S i).attach, v ⟨i,e⟩
      apply sum_congr rfl
      intro e _
      simp [e.property]

theorem blockSum_left (d:FaceSpec a) (v:Support d→ℝ) (i:{i:κ//i∉d.T}):
    blockSum (blockOf d) v (Sum.inl i)=classSum (supportedExtend d v) i.val := by
  rw [blockSum_apply,supportedExtend_class,Fintype.sum_sigma]
  simp_rw [blockOf_left_iff]
  rw [Finset.sum_eq_single i.val]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [DecidableEq κ] in theorem supportedExtend_total (d:FaceSpec a)(v:Support d→ℝ):
    totalDual (supportedExtend d v)=∑e:Support d,v e := by
  rw [totalDual_apply,Fintype.sum_sigma]
  simp_rw [supportedExtend_class]

theorem block_ker_iff (d:FaceSpec a)(v:Support d→ℝ):
    v∈LinearMap.ker (blockSum (blockOf d)) ↔
      totalDual (supportedExtend d v)=0 ∧ ∀ i∉d.T,classSum (supportedExtend d v) i=0 := by
  constructor
  · intro h
    have he:blockSum (blockOf d) v=0:=h
    refine ⟨?_,?_⟩
    · rw [supportedExtend_total,←blockSum_total (blockOf d) v,he]; simp
    · intro i hi
      rw [←blockSum_left d v ⟨i,hi⟩,he];rfl
  · rintro ⟨ht,hi⟩
    have hleft (i:{i:κ//i∉d.T}): blockSum (blockOf d) v (Sum.inl i)=0 := by
      rw [blockSum_left];exact hi i.val i.property
    have hsum:(∑b:Block d,blockSum (blockOf d) v b)=0:=by
      rw [blockSum_total,←supportedExtend_total]
      exact ht
    change blockSum (blockOf d) v=0
    funext b
    cases b with
    | inl i => exact hleft i
    | inr u =>
      have hzero (j:{u:Unit//2≤d.T.card}):j=u:=Subsingleton.elim _ _
      rw [Fintype.sum_sum_type] at hsum
      simp only [hleft,sum_const_zero,zero_add] at hsum
      rw [Finset.sum_eq_single u (fun j _ hj=>False.elim (hj (hzero j))) (by simp)] at hsum
      exact hsum

theorem actDir_iff (d:FaceSpec a)(v:Ground a→ℝ):
    v∈actDir ineqDual ineqBound totalDual (point d) ↔
      totalDual v=0 ∧ (∀e,e.2∉d.S e.1→v e=0) ∧ (∀i∉d.T,classSum v i=0) := by
  change (totalDual v=0 ∧ ∀ j,ineqDual j (point d)=ineqBound j→ineqDual j v=0) ↔ _
  constructor
  · rintro ⟨ht,hv⟩
    refine ⟨ht,?_,?_⟩
    · intro e he
      have hp:point d e=0:=(point_mem_face d).2.1 e he
      have h:=hv (Sum.inl e) (by simp [ineqBound,hp])
      simpa using h
    · intro i hi
      have hp:classSum (point d) i=1:=(point_mem_face d).2.2 i hi
      have h:=hv (Sum.inr i) (by simp [ineqBound,hp])
      simpa using h
  · rintro ⟨ht,he,hi⟩
    refine ⟨ht,?_⟩
    intro j hj
    cases j with
    | inl e =>
      have h:point d e=0:=by simpa [ineqBound] using hj
      have hn:e.2∉d.S e.1:=fun hb=> (ne_of_gt ((point_pos d e).mpr hb)) h
      simp [he e hn]
    | inr i =>
      have h:classSum (point d) i=1:=by simpa [ineqBound] using hj
      have hn:i∉d.T:=fun hm => (ne_of_lt ((mass_lt_one d i).mpr hm)) ((point_classSum d i).symm.trans h)
      simp [hi i hn]

def supportEquiv (d:FaceSpec a):
    actDir ineqDual ineqBound totalDual (point d) ≃ₗ[ℝ] LinearMap.ker (blockSum (blockOf d)) where
  toFun v:=⟨fun e=>v.val ⟨e.1,e.2.val⟩,by
    apply (block_ker_iff d _).mpr
    have hv:=(actDir_iff d v.val).mp v.property
    have he:supportedExtend d (fun e=>v.val ⟨e.1,e.2.val⟩)=v.val:=by
      funext e
      unfold supportedExtend
      split_ifs with h
      · rfl
      · exact (hv.2.1 e h).symm
    rw [he]
    exact ⟨hv.1,hv.2.2⟩⟩
  invFun v:=⟨supportedExtend d v.val,by
    apply (actDir_iff d _).mpr
    have hv:=(block_ker_iff d v.val).mp v.property
    refine ⟨hv.1,?_,hv.2⟩
    intro e he
    simp [supportedExtend,he]⟩
  left_inv v:=by
    apply Subtype.ext
    funext e
    have hv:=(actDir_iff d v.val).mp v.property
    change supportedExtend d (fun e=>v.val ⟨e.1,e.2.val⟩) e=v.val e
    unfold supportedExtend
    split_ifs with h
    · rfl
    · exact (hv.2.1 e h).symm
  right_inv v:=by
    apply Subtype.ext
    funext e
    change supportedExtend d v.val ⟨e.1,e.2.val⟩=v.val e
    simp [supportedExtend,e.2.property]
  map_add' v w:=rfl
  map_smul' c v:=rfl

theorem face_dimension (d:FaceSpec a):
    Module.finrank ℝ (affineSpan ℝ (FaceOf d)).direction =
      (∑ i,(d.S i).card)-(Fintype.card κ-d.T.card+if 2≤d.T.card then 1 else 0) := by
  have hx:point d∈Polyhed (ineqDual (a:=a)) ineqBound totalDual ((Fintype.card κ:ℝ)-1):=(Q_eq_polyhed (a:=a)) ▸ point_in_Q d
  rw [face_active,direction_active _ _ _ _ _ hx,(supportEquiv d).finrank_eq,
    blockSum_ker_finrank _ (blockOf_surj d),Fintype.card_sigma,Fintype.card_sum]
  simp only [Fintype.card_coe]
  have h1:Fintype.card {i:κ//i∉d.T}=Fintype.card κ-d.T.card:=by
    rw [Fintype.card_subtype_compl]
    simp
  rw [h1]
  congr 1
  split_ifs with h
  · simp [h]
  · simp [h]

#print axioms face_dimension
end
end FSPrefix
