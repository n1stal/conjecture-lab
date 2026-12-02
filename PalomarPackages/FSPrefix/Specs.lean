module
public import Active
public import Polytope
@[expose] public section
open Finset
namespace FSPrefix
variable {κ:Type} [Fintype κ] [DecidableEq κ] {a:κ→ℕ}

def coordDual (e:Ground a):StrongDual ℝ (Ground a→ℝ) where
  toLinearMap := {toFun := fun x=>x e, map_add' := fun _ _=>rfl, map_smul' := fun _ _=>rfl}
  cont := continuous_apply e

noncomputable def classDual (i:κ):StrongDual ℝ (Ground a→ℝ) :=
  ∑ j:Fin (a i),coordDual ⟨i,j⟩
omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem classDual_apply (i:κ) (x:Ground a→ℝ):classDual i x=classSum x i := by
  unfold classDual classSum
  rw [_root_.sum_apply]
  rfl

noncomputable def totalDual :StrongDual ℝ (Ground a→ℝ) := ∑ i:κ,classDual i
omit [DecidableEq κ] in
@[simp] theorem totalDual_apply (x:Ground a→ℝ):totalDual x=∑ i,classSum x i := by
  unfold totalDual
  rw [_root_.sum_apply]
  simp

noncomputable def ineqDual : Ground a ⊕ κ → StrongDual ℝ (Ground a→ℝ)
  | Sum.inl e => -coordDual e
  | Sum.inr i => classDual i
def ineqBound : Ground a ⊕ κ → ℝ
  | Sum.inl _ => 0
  | Sum.inr _ => 1
omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem ineqLeft (e:Ground a) (x:Ground a→ℝ) : ineqDual (Sum.inl e) x= -x e :=rfl
omit [Fintype κ] [DecidableEq κ] in
@[simp] theorem ineqRight (i:κ) (x:Ground a→ℝ) : ineqDual (a:=a) (Sum.inr i) x=classSum x i :=classDual_apply i x

omit [DecidableEq κ] in
theorem Q_eq_polyhed : Q a=Polyhed ineqDual ineqBound totalDual ((Fintype.card κ:ℝ)-1) := by
  ext x
  constructor
  · intro hx; refine ⟨?_, by simpa using hx.2.2⟩
    intro j
    cases j with
    | inl e => simpa [ineqBound] using hx.1 e
    | inr i => simpa [ineqBound] using hx.2.1 i
  · intro hx; refine ⟨?_,?_,by simpa using hx.2⟩
    · intro e; simpa [ineqBound] using hx.1 (Sum.inl e)
    · intro i; simpa [ineqBound] using hx.1 (Sum.inr i)

structure FaceSpec (a:κ→ℕ) where
  T : Finset κ
  S : ∀ i, Finset (Fin (a i))
  nonempty : T.Nonempty
  support_nonempty : ∀ i, (S i).Nonempty ↔ T≠{i}

def FaceOf (d:FaceSpec a): Set (Ground a→ℝ) :=
  {x ∈ Q a | (∀ e, e.2∉d.S e.1→ x e=0) ∧ (∀ i,i∉d.T→classSum x i=1)}

noncomputable def mass (d:FaceSpec a) (i:κ):ℝ :=
  if i∈d.T then 1-1/(d.T.card:ℝ) else 1
noncomputable def point (d:FaceSpec a) (e:Ground a):ℝ :=
  if e.2∈d.S e.1 then mass d e.1 / ((d.S e.1).card:ℝ) else 0

omit [Fintype κ] in
theorem mass_nonneg (d:FaceSpec a) (i:κ):0≤mass d i := by
  unfold mass
  split_ifs
  · have h:(1:ℝ)≤d.T.card :=by exact_mod_cast d.nonempty.card_pos
    have h' :0<(d.T.card:ℝ) := by linarith
    exact sub_nonneg.mpr ((div_le_iff₀ h').2 (by simpa using h))
  · norm_num
omit [Fintype κ] in
theorem mass_le_one (d:FaceSpec a) (i:κ):mass d i≤1 := by
  unfold mass
  split_ifs
  · exact sub_le_self _ (by positivity)
  · rfl
omit [Fintype κ] in
theorem mass_lt_one (d:FaceSpec a) (i:κ):mass d i<1 ↔ i∈d.T := by
  unfold mass
  split_ifs with h
  · simp only [h,iff_true]
    have h':0<(d.T.card:ℝ):=by exact_mod_cast d.nonempty.card_pos
    linarith [one_div_pos.mpr h']
  · simp [h]
omit [Fintype κ] in
theorem mass_pos (d:FaceSpec a) (i:κ):0<mass d i ↔ (d.S i).Nonempty := by
  rw [d.support_nonempty]
  unfold mass
  split_ifs with hi
  · have hpos : 0<(d.T.card:ℝ) :=by exact_mod_cast d.nonempty.card_pos
    rw [sub_pos,div_lt_iff₀ hpos,one_mul]
    have he : d.T.card=1 ↔ d.T={i} := by
      constructor
      · intro hc
        obtain ⟨j,hj⟩ := card_eq_one.mp hc
        have : i=j := by simpa [hj] using hi
        simpa [this] using hj
      · intro h; simp [h]
    constructor
    · intro h hEq; have := he.mpr hEq; exact (by assumption : (1:ℝ)<d.T.card).not_ge (by exact_mod_cast this.le)
    · intro h
      have hc:d.T.card≠1 := fun e=>h (he.mp e)
      have hh:1<d.T.card :=by have:=d.nonempty.card_pos; omega
      exact_mod_cast hh
  · have hn:d.T≠{i}:=fun h=>hi (by simp [h])
    simp [hn]
omit [Fintype κ] in
theorem point_classSum (d:FaceSpec a) (i:κ):classSum (point d) i=mass d i := by
  classical
  unfold classSum point
  simp only
  rw [←Finset.sum_filter]
  have hf : (univ.filter (fun j:Fin (a i)=>j∈d.S i))=d.S i := by ext j; simp
  rw [hf,sum_const,nsmul_eq_mul]
  by_cases h:(d.S i).Nonempty
  · have hpos:((d.S i).card:ℝ)≠0 :=by exact_mod_cast h.card_pos.ne'
    field_simp
  · have hm:mass d i=0:=le_antisymm (le_of_not_gt (fun hp=>h ((mass_pos d i).mp hp))) (mass_nonneg d i)
    rw [hm]
    simp

omit [Fintype κ] in
theorem point_pos (d:FaceSpec a) (e:Ground a):0<point d e ↔ e.2∈d.S e.1 := by
  unfold point
  split_ifs with h
  · simp only [h,iff_true]
    exact div_pos ((mass_pos d e.1).mpr ⟨_,h⟩) (by exact_mod_cast (show 0<(d.S e.1).card from Finset.Nonempty.card_pos (⟨e.2,h⟩ : (d.S e.1).Nonempty)))
  · simp [h]
omit [Fintype κ] in
theorem point_nonneg (d:FaceSpec a) (e:Ground a):0≤point d e :=by
  unfold point
  split_ifs
  · exact div_nonneg (mass_nonneg d e.1) (by positivity)
  · rfl
theorem point_in_Q (d:FaceSpec a):point d∈Q a :=by
  refine ⟨point_nonneg d,fun i=>by rw [point_classSum]; exact mass_le_one d i,?_⟩
  simp_rw [point_classSum,mass]
  have h:(∑ i:κ,if i∈d.T then (1-1/(d.T.card:ℝ)) else 1)=
      ∑ i:κ, (1-(if i∈d.T then (1/(d.T.card:ℝ)) else 0)) := by
    apply sum_congr rfl
    intro i _; split_ifs <;> ring
  rw [h,sum_sub_distrib,←Finset.sum_filter]
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,sum_const, nsmul_eq_mul]
  have hc:(d.T.card:ℝ)≠0:=by exact_mod_cast d.nonempty.card_pos.ne'
  field_simp
  simp
theorem point_mem_face (d:FaceSpec a):point d∈FaceOf d := by
  refine ⟨point_in_Q d,fun e he=>?_,fun i hi=>?_⟩
  · exact le_antisymm (le_of_not_gt (fun h=>he ((point_pos d e).mp h))) (point_nonneg d e)
  · rw [point_classSum,mass,ite_eq_right hi]

theorem face_active (d:FaceSpec a) : FaceOf d=ActiveFace ineqDual ineqBound totalDual ((Fintype.card κ:ℝ)-1) (point d) := by
  ext x
  simp only [FaceOf,ActiveFace,Set.mem_ofPred_eq,Q_eq_polyhed]
  constructor
  · rintro ⟨hx,hS,hT⟩
    refine ⟨hx,?_⟩
    intro j hj
    cases j with
    | inl e =>
      have he:point d e=0:=by simpa [ineqBound] using hj
      have hn:e.2∉d.S e.1 := fun h=> (ne_of_gt ((point_pos d e).mpr h)) he
      simpa [ineqBound] using hS e hn
    | inr i =>
      have hi:classSum (point d) i=1:=by simpa [ineqBound] using hj
      rw [point_classSum] at hi
      have hn:i∉d.T:=fun h=> (ne_of_lt ((mass_lt_one d i).mpr h)) hi
      simpa [ineqBound] using hT i hn
  · rintro ⟨hx,hj⟩
    refine ⟨hx,?_,?_⟩
    · intro e he
      have hp:point d e=0:=(point_mem_face d).2.1 e he
      have hh:=hj (Sum.inl e) (by simp [ineqBound,hp])
      simpa [ineqBound] using hh
    · intro i hi
      have hp:classSum (point d) i=1:=(point_mem_face d).2.2 i hi
      have hh:=hj (Sum.inr i) (by simp [ineqBound,hp])
      simpa [ineqBound] using hh
theorem face_exposed (d:FaceSpec a):IsExposed ℝ (Q a) (FaceOf d) := by
  rw [face_active,Q_eq_polyhed]
  apply active_isExposed
  exact (Q_eq_polyhed (a:=a)) ▸ point_in_Q d
end FSPrefix
