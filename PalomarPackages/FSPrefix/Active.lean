module
public import FaceModel
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Abel
@[expose] public section
open Finset
namespace FSPrefix
variable {ι E:Type} [Fintype ι] [DecidableEq ι]
variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

def Polyhed (A:ι→StrongDual ℝ E) (b:ι→ℝ) (eqA:StrongDual ℝ E) (eqb:ℝ) : Set E :=
  {x | (∀ j,A j x≤b j) ∧ eqA x=eqb}

def ActiveFace (A:ι→StrongDual ℝ E) (b:ι→ℝ) (eqA:StrongDual ℝ E) (eqb:ℝ) (x:E) : Set E :=
  {z ∈ Polyhed A b eqA eqb | ∀ j,A j x=b j→A j z=b j}

omit [Fintype ι] [DecidableEq ι] in
theorem polyhed_convex (A:ι→StrongDual ℝ E) (b:ι→ℝ) (eqA:StrongDual ℝ E) (eqb:ℝ) :
    Convex ℝ (Polyhed A b eqA eqb) := by
  intro x hx z hz u v hu hv huv
  refine ⟨fun j=>?_,?_⟩
  · simp only [map_add,map_smul,smul_eq_mul]
    have h1:=mul_le_mul_of_nonneg_left (hx.1 j) hu
    have h2:=mul_le_mul_of_nonneg_left (hz.1 j) hv
    calc
      _ ≤ u*b j+v*b j := add_le_add h1 h2
      _ = _ := by rw [←add_mul,huv,one_mul]
  · simp only [map_add,map_smul,smul_eq_mul,hx.2,hz.2]
    rw [←add_mul,huv,one_mul]

theorem exposed_convex {Q F:Set E} (hQ:Convex ℝ Q) (hF:Set.Nonempty F)
    (hE:IsExposed ℝ Q F) : Convex ℝ F := by
  obtain ⟨l,rfl⟩:=hE hF
  intro x hx y hy u v hu hv huv
  refine ⟨hQ hx.1 hy.1 hu hv huv,?_⟩
  intro z hz
  simp only [map_add,map_smul,smul_eq_mul]
  have h1:=mul_le_mul_of_nonneg_left (hx.2 z hz) hu
  have h2:=mul_le_mul_of_nonneg_left (hy.2 z hz) hv
  calc
    l z = u*l z+v*l z := by rw [←add_mul,huv,one_mul]
    _ ≤ _ := add_le_add h1 h2

omit [Fintype ι] in
theorem step_finite (A:ι→StrongDual ℝ E) (b:ι→ℝ) (eqA:StrongDual ℝ E) (eqb:ℝ)
    (x v:E) (hx:x∈Polyhed A b eqA eqb)
    (hv:∀ j,A j x=b j→A j v=0) (S:Finset ι) :
    ∃ δ:ℝ,0<δ ∧ ∀ j∈S,A j x+δ*A j v≤b j := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert j S hj ih =>
    obtain ⟨r,hr,hR⟩:=ih
    by_cases hn:A j v≤0
    · refine ⟨r,hr,?_⟩
      intro i hi
      rcases mem_insert.mp hi with h|h
      · subst i
        have h0:=mul_nonpos_of_nonneg_of_nonpos hr.le hn
        linarith [hx.1 j]
      · exact hR i h
    · have hp:0<A j v:=lt_of_not_ge hn
      have hslack:A j x<b j := by
        apply lt_of_le_of_ne (hx.1 j)
        intro he; exact hn (le_of_eq (hv j he))
      let t:ℝ:=(b j-A j x)/(A j v)
      have ht:0<t:=div_pos (sub_pos.mpr hslack) hp
      have hteq : t*A j v=b j-A j x := by dsimp [t]; field_simp
      refine ⟨min r t,lt_min hr ht,?_⟩
      intro i hi
      rcases mem_insert.mp hi with h|h
      · subst i
        have hle:=mul_le_mul_of_nonneg_right (min_le_right r t) hp.le
        linarith
      · by_cases hvi:0≤A i v
        · have hle:=mul_le_mul_of_nonneg_right (min_le_left r t) hvi
          linarith [hR i h]
        · have hvi':A i v≤0:=le_of_not_ge hvi
          have hle:=mul_nonpos_of_nonneg_of_nonpos (lt_min hr ht).le hvi'
          linarith [hx.1 i]

theorem exists_polyhed_step (A:ι→StrongDual ℝ E) (b:ι→ℝ) (eqA:StrongDual ℝ E) (eqb:ℝ)
    (x v:E) (hx:x∈Polyhed A b eqA eqb)
    (hv:∀ j,A j x=b j→A j v=0) (heq:eqA v=0) :
    ∃δ:ℝ,0<δ ∧ x+δ•v∈ActiveFace A b eqA eqb x := by
  obtain ⟨δ,hδ,hδs⟩:=step_finite A b eqA eqb x v hx hv univ
  refine ⟨δ,hδ,⟨fun j=>?_,?_⟩,?_⟩
  · simpa only [map_add,map_smul,smul_eq_mul] using hδs j (mem_univ _)
  · simp [hx.2,heq]
  · intro j hj
    simp [hj,hv j hj]

theorem nonempty_active_of_exposed (A:ι→StrongDual ℝ E) (b:ι→ℝ)
    (eqA:StrongDual ℝ E) (eqb:ℝ) {F:Set E}
    (hF:F.Nonempty) (hE:IsExposed ℝ (Polyhed A b eqA eqb) F) :
    ∃ x∈F, F=ActiveFace A b eqA eqb x := by
  classical
  obtain ⟨x0,hx0⟩:=hF
  have hFsub:=hE.subset
  have hc:=exposed_convex (polyhed_convex A b eqA eqb) ⟨x0,hx0⟩ hE
  let z : Option ι→E := fun o=>o.elim x0 fun j=>
    if h:∃ y∈F,A j y<b j then Classical.choose h else x0
  have hz (o:Option ι) : z o∈F := by
    cases o with
    | none => exact hx0
    | some j =>
      unfold z
      dsimp
      split_ifs with h
      · exact (Classical.choose_spec h).1
      · exact hx0
  let N:ℝ := Fintype.card (Option ι)
  have hN:0<N := by dsimp [N]; simp; positivity
  let x : E :=∑ o:Option ι,(1/N)•z o
  have hx:x∈F := by
    unfold x
    apply hc.sum_mem
    · intro o _; positivity
    · rw [sum_const,card_univ,nsmul_eq_mul]
      change N*(1/N)=1
      field_simp
    · intro o _; exact hz o
  have hxQ:=hFsub hx
  have hactive (j:ι) (hj:A j x=b j) : ∀y∈F,A j y=b j := by
    intro y hy
    by_contra hne
    have hlt:A j y<b j :=lt_of_le_of_ne ((hFsub hy).1 j) hne
    have hsome : A j (z (some j))<b j := by
      unfold z
      dsimp
      have hh : ∃ y∈F,A j y<b j := ⟨y,hy,hlt⟩
      rw [dite_eq_left hh]
      exact (Classical.choose_spec hh).2
    have hsum : (∑ o:Option ι,A j (z o)) < ∑ _o:Option ι,b j := by
      apply sum_lt_sum
      · intro o _; exact (hFsub (hz o)).1 j
      · exact ⟨some j,mem_univ _,hsome⟩
    have hj' : (1/N)*(∑ o:Option ι,A j (z o))=b j := by
      unfold x at hj
      simp only [map_sum,map_smul,smul_eq_mul,←mul_sum] at hj
      exact hj
    have hsum' : (∑ o:Option ι,A j (z o))<N*b j := by simpa [N] using hsum
    have hh:=mul_lt_mul_of_pos_left hsum' (one_div_pos.mpr hN)
    rw [hj'] at hh
    have hcancel : (1/N)*(N*b j)=b j :=by field_simp
    rw [hcancel] at hh
    exact (lt_irrefl _) hh
  refine ⟨x,hx,Set.Subset.antisymm (fun y hy=>⟨hFsub hy,fun j hj=>hactive j hj y hy⟩) ?_⟩
  intro y hy
  have hv (j:ι) (hj:A j x=b j) : A j (x-y)=0 := by
    rw [map_sub,hj,hy.2 j hj,sub_self]
  have heq:eqA (x-y)=0:=by rw [map_sub,hxQ.2,hy.1.2,sub_self]
  obtain ⟨δ,hδ,hzQ⟩:=exists_polyhed_step A b eqA eqb x (x-y) hxQ hv heq
  obtain ⟨l,hl⟩:=hE ⟨x0,hx0⟩
  have hxmax : ∀ w∈Polyhed A b eqA eqb,l w≤l x := (hl ▸ hx).2
  have hzmax:=hxmax _ hzQ.1
  simp only [map_add,map_smul,map_sub,smul_eq_mul] at hzmax
  have hxy:l x≤l y := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr (hxmax y hy.1))]
  rw [hl]
  exact ⟨hy.1,fun w hw=>(hxmax w hw).trans hxy⟩


omit [DecidableEq ι] in
theorem active_isExposed (A:ι→StrongDual ℝ E) (b:ι→ℝ) (eqA:StrongDual ℝ E) (eqb:ℝ)
    (x:E) (hx:x∈Polyhed A b eqA eqb) :
    IsExposed ℝ (Polyhed A b eqA eqb) (ActiveFace A b eqA eqb x) := by
  classical
  intro _
  let S:Finset ι:=univ.filter (fun j=>A j x=b j)
  let l:StrongDual ℝ E:=∑ j∈S,A j
  have hmax (y:E) (hy:y∈Polyhed A b eqA eqb) : l y≤∑ j∈S,b j := by
    unfold l
    rw [_root_.sum_apply]
    exact sum_le_sum (fun j _=>hy.1 j)
  have hxmax:l x=∑ j∈S,b j := by
    unfold l; rw [_root_.sum_apply]
    exact sum_congr rfl (fun j hj=>(mem_filter.mp hj).2)
  refine ⟨l,Set.Subset.antisymm ?_ ?_⟩
  · intro z hz
    have hlz:l z=∑ j∈S,b j := by
      unfold l; rw [_root_.sum_apply]
      exact sum_congr rfl (fun j hj=>hz.2 j (mem_filter.mp hj).2)
    exact ⟨hz.1,fun y hy=>hlz ▸ hmax y hy⟩
  · intro z hz
    refine ⟨hz.1,fun j hj=>?_⟩
    by_contra hne
    have hlt:A j z<b j:=lt_of_le_of_ne (hz.1.1 j) hne
    have hjS:j∈S:=mem_filter.mpr ⟨mem_univ _,hj⟩
    have hstrict:l z<∑ j∈S,b j := by
      unfold l; rw [_root_.sum_apply]
      exact sum_lt_sum (fun i _=>hz.1.1 i) ⟨j,hjS,hlt⟩
    exact (not_lt_of_ge (hxmax ▸ hz.2 x hx)) hstrict

def actDir (A:ι→StrongDual ℝ E) (b:ι→ℝ) (eqA:StrongDual ℝ E) (x:E) : Submodule ℝ E where
  carrier := {v | eqA v=0 ∧ ∀ j,A j x=b j→A j v=0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    exact ⟨by simp [hu.1,hv.1],fun j hj=>by simp [hu.2 j hj,hv.2 j hj]⟩
  smul_mem' := by
    intro c v hv
    exact ⟨by simp [hv.1],fun j hj=>by simp [hv.2 j hj]⟩

theorem direction_active (A:ι→StrongDual ℝ E) (b:ι→ℝ) (eqA:StrongDual ℝ E) (eqb:ℝ)
    (x:E) (hx:x∈Polyhed A b eqA eqb) :
    (affineSpan ℝ (ActiveFace A b eqA eqb x)).direction=actDir A b eqA x := by
  have hxF:x∈ActiveFace A b eqA eqb x:=⟨hx,fun _ h=>h⟩
  apply le_antisymm
  · rw [direction_affineSpan,vectorSpan_eq_span_vsub_set_right ℝ hxF,Submodule.span_le]
    rintro v ⟨z,hz,rfl⟩
    change eqA (z-x)=0 ∧ ∀ j,A j x=b j→A j (z-x)=0
    exact ⟨by rw [map_sub,hz.1.2,hx.2,sub_self],
      fun j hj=>by rw [map_sub,hz.2 j hj,hj,sub_self]⟩
  · intro v hv
    have hmem : eqA v=0 ∧ ∀ j,A j x=b j→A j v=0 :=hv
    obtain ⟨δ,hδ,hz⟩:=exists_polyhed_step A b eqA eqb x v hx hmem.2 hmem.1
    have hspan := AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ _ hz) (subset_affineSpan ℝ _ hxF)
    have he : (x+δ•v)-ᵥx=δ•v :=by change x+δ•v-x=δ•v; abel
    rw [he] at hspan
    exact (Submodule.smul_mem_iff _ hδ.ne').mp hspan

end FSPrefix
