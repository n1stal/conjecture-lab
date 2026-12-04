import HereditaryLarge
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! Proof-free source draft until a dedicated guarded replay is authorized.
Integer version of the fair-cube OR coupling: no probabilistic or entropy
library is used. All families and unions are actual finite sets. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UCSizeStability.DenseFC
open Finset EcclesDimensionFree Hered
open scoped BigOperators
noncomputable section
variable {α : Type*} [DecidableEq α] [Fintype α]

/-- Relative upward closure in the actual finite ground, including support. -/
def UpperOn (J : Finset α) (U : Family α) : Prop :=
  support U J ∧ ∀ X∈U, ∀ Y:Finset α, X⊆Y → Y⊆J → Y∈U

def miss (Q V : Family α) : ℕ := (Q\V).card

theorem upper_zero {J : Finset α} {U : Family α} (hU : UpperOn J U) (i : α) :
    UpperOn (J.erase i) (U.nonMemberSubfamily i) := by
  refine ⟨support_zero hU.1 i,?_⟩
  intro X hX Y hXY hY
  obtain ⟨hXU,_⟩ := Finset.mem_nonMemberSubfamily.mp hX
  exact Finset.mem_nonMemberSubfamily.mpr
    ⟨hU.2 _ hXU _ hXY (hY.trans (Finset.erase_subset _ _)),
      fun hi=> (Finset.mem_erase.mp (hY hi)).1 rfl⟩

theorem upper_one {J : Finset α} {U : Family α} (hU : UpperOn J U) (i : α) (hi:i∈J) :
    UpperOn (J.erase i) (U.memberSubfamily i) := by
  refine ⟨support_one hU.1 i,?_⟩
  intro X hX Y hXY hY
  obtain ⟨hXU,_⟩ := Finset.mem_memberSubfamily.mp hX
  refine Finset.mem_memberSubfamily.mpr ⟨hU.2 _ hXU _ ?_ ?_,?_⟩
  · exact Finset.insert_subset_insert _ hXY
  · exact Finset.insert_subset_iff.mpr ⟨hi,hY.trans (Finset.erase_subset _ _)⟩
  · exact fun h=> (Finset.mem_erase.mp (hY h)).1 rfl

theorem upper_nested {J : Finset α} {U : Family α} (hU : UpperOn J U) (i : α) (hi:i∈J) :
    U.nonMemberSubfamily i ⊆ U.memberSubfamily i := by
  intro X hX
  obtain ⟨hXU,hXi⟩ := Finset.mem_nonMemberSubfamily.mp hX
  exact Finset.mem_memberSubfamily.mpr
    ⟨hU.2 _ hXU _ (Finset.subset_insert _ _) (Finset.insert_subset_iff.mpr ⟨hi,hU.1 _ hXU⟩),hXi⟩

theorem miss_zero (A B : Family α) (i : α) :
    (A\B).nonMemberSubfamily i=A.nonMemberSubfamily i\B.nonMemberSubfamily i := by
  ext X
  simp only [Finset.mem_nonMemberSubfamily,Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hA,hB⟩,hi⟩
    exact ⟨⟨hA,hi⟩,fun h=>hB h.1⟩
  · rintro ⟨⟨hA,hi⟩,hB⟩
    exact ⟨⟨hA,fun h=>hB ⟨h,hi⟩⟩,hi⟩

theorem miss_one (A B : Family α) (i : α) :
    (A\B).memberSubfamily i=A.memberSubfamily i\B.memberSubfamily i := by
  ext X
  simp only [Finset.mem_memberSubfamily,Finset.mem_sdiff]
  constructor
  · rintro ⟨⟨hA,hB⟩,hi⟩
    exact ⟨⟨hA,hi⟩,fun h=>hB h.1⟩
  · rintro ⟨⟨hA,hi⟩,hB⟩
    exact ⟨⟨hA,fun h=>hB ⟨h,hi⟩⟩,hi⟩

theorem miss_split (A B : Family α) (i : α) :
    miss A B=miss (A.nonMemberSubfamily i) (B.nonMemberSubfamily i) +
      miss (A.memberSubfamily i) (B.memberSubfamily i) := by
  unfold miss
  rw [←miss_zero,←miss_one]
  exact (Elem.slices_card (A\B) i).symm

theorem powerset_zero (J:Finset α) (i:α) :
    J.powerset.nonMemberSubfamily i=(J.erase i).powerset := by
  ext X
  simp only [Finset.mem_nonMemberSubfamily,Finset.mem_powerset]
  constructor
  · rintro ⟨hX,hi⟩ z hz
    exact Finset.mem_erase.mpr ⟨fun h=>hi (h ▸ hz),hX hz⟩
  · intro hX
    exact ⟨hX.trans (Finset.erase_subset _ _),fun hi=>(Finset.mem_erase.mp (hX hi)).1 rfl⟩

theorem powerset_one (J:Finset α) (i:α) (hi:i∈J) :
    J.powerset.memberSubfamily i=(J.erase i).powerset := by
  ext X
  simp only [Finset.mem_memberSubfamily,Finset.mem_powerset]
  constructor
  · rintro ⟨hX,hno⟩ z hz
    exact Finset.mem_erase.mpr ⟨fun h=>hno (h ▸ hz),hX (Finset.mem_insert_of_mem hz)⟩
  · intro hX
    exact ⟨Finset.insert_subset_iff.mpr ⟨hi,hX.trans (Finset.erase_subset _ _)⟩,
      fun h=>(Finset.mem_erase.mp (hX h)).1 rfl⟩

def unionsInto (A B C : Family α) : Prop := ∀ X∈A, ∀ Y∈B, X∪Y∈C

theorem union_zero_zero {A B C : Family α} (h:unionsInto A B C) (i:α) :
    unionsInto (A.nonMemberSubfamily i) (B.nonMemberSubfamily i) (C.nonMemberSubfamily i) := by
  intro X hX Y hY
  obtain ⟨hm,hi⟩:=Finset.mem_nonMemberSubfamily.mp hX
  obtain ⟨hn,hj⟩:=Finset.mem_nonMemberSubfamily.mp hY
  exact Finset.mem_nonMemberSubfamily.mpr ⟨h _ hm _ hn,by simp [hi,hj]⟩

theorem union_one_zero {A B C : Family α} (h:unionsInto A B C) (i:α) :
    unionsInto (A.memberSubfamily i) (B.nonMemberSubfamily i) (C.memberSubfamily i) := by
  intro X hX Y hY
  obtain ⟨hm,hi⟩:=Finset.mem_memberSubfamily.mp hX
  obtain ⟨hn,hj⟩:=Finset.mem_nonMemberSubfamily.mp hY
  refine Finset.mem_memberSubfamily.mpr ⟨?_,by simp [hi,hj]⟩
  have hc:=h _ hm _ hn
  simpa only [Finset.insert_union] using hc

theorem union_zero_one {A B C : Family α} (h:unionsInto A B C) (i:α) :
    unionsInto (A.nonMemberSubfamily i) (B.memberSubfamily i) (C.memberSubfamily i) := by
  intro X hX Y hY
  obtain ⟨hm,hi⟩:=Finset.mem_nonMemberSubfamily.mp hX
  obtain ⟨hn,hj⟩:=Finset.mem_memberSubfamily.mp hY
  refine Finset.mem_memberSubfamily.mpr ⟨?_,by simp [hi,hj]⟩
  have hc:=h _ hm _ hn
  simpa only [Finset.union_insert] using hc

theorem union_one_one {A B C : Family α} (h:unionsInto A B C) (i:α) :
    unionsInto (A.memberSubfamily i) (B.memberSubfamily i) (C.memberSubfamily i) := by
  intro X hX Y hY
  obtain ⟨hm,hi⟩:=Finset.mem_memberSubfamily.mp hX
  obtain ⟨hn,hj⟩:=Finset.mem_memberSubfamily.mp hY
  refine Finset.mem_memberSubfamily.mpr ⟨?_,by simp [hi,hj]⟩
  have hc:=h _ hm _ hn
  have he : insert i X∪insert i Y=insert i (X∪Y) := by ext z; simp
  rwa [he] at hc

/-- Exact weights of the four possible input bit-pairs: 2*m0, m1-m0,
m1-m0, 2*m0, scaled by twice the upper-family size. -/
theorem join_arithmetic (N m0 m1 a0 a1 b0 b1 c0 c1 : ℕ) (hm:m0≤m1)
    (h00:N*c0≤m0*(a0+b0))
    (h10:N*c1≤m1*(a1+b0))
    (h01:N*c1≤m1*(a0+b1))
    (h11:N*c1≤m1*(a1+b1))
    (hcz : m1=0 → c1=0) :
    2*N*(c0+c1)≤(m0+m1)*(a0+a1+(b0+b1)) := by
  by_cases h0:m1=0
  · have h0' : m0=0 := by omega
    have hc0 : N*c0=0 := by
      rw [h0',Nat.zero_mul] at h00
      exact Nat.eq_zero_of_le_zero h00
    simp [h0,h0',hcz h0,show 2*N*c0=0 from by rw [Nat.mul_assoc,hc0,Nat.mul_zero]]
  let t:=m1-m0
  have ht : t+m0=m1 := by dsimp [t];omega
  have hw10:=Nat.mul_le_mul_left t h10
  have hw01:=Nat.mul_le_mul_left t h01
  have hw11:=Nat.mul_le_mul_left (2*m0) h11
  have hs:=Nat.add_le_add (Nat.add_le_add hw10 hw01) hw11
  have hcancel : m1*(2*N*c1)≤m1*(t*(a0+b0)+(m0+m1)*(a1+b1)) := by
    calc
      m1*(2*N*c1)=t*(N*c1)+t*(N*c1)+(2*m0)*(N*c1) := by rw [←ht];ring
      _≤t*(m1*(a1+b0))+t*(m1*(a0+b1))+(2*m0)*(m1*(a1+b1)) := hs
      _=m1*(t*(a0+b0)+(m0+m1)*(a1+b1)) := by rw [←ht];ring
  have hc : 2*N*c1≤t*(a0+b0)+(m0+m1)*(a1+b1) :=
    Nat.le_of_mul_le_mul_left hcancel (by omega)
  have hfirst : 2*N*c0≤2*m0*(a0+b0) := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 2 h00
  calc
    2*N*(c0+c1)=2*N*c0+2*N*c1 := by rw [Nat.mul_add]
    _≤2*m0*(a0+b0)+(t*(a0+b0)+(m0+m1)*(a1+b1)) := Nat.add_le_add hfirst hc
    _=(m0+m1)*(a0+a1+(b0+b1)) := by rw [←ht];ring

/-- For any actual upset, the proportion of missing output unions is at most
the sum of the two missing-input proportions in the fair cube. The product
form is valid also when the upset is empty. -/
theorem fair_union_bound (J : Finset α) (U A B C : Family α)
    (hU:UpperOn J U) (h:unionsInto A B C) :
    2^J.card*miss U C≤U.card*(miss J.powerset A+miss J.powerset B) := by
  classical
  induction J using Finset.induction_on generalizing U A B C with
  | empty =>
    have hsub : U⊆({∅}:Family α) := by
      intro X hX
      have h0 : X⊆(∅:Finset α):=hU.1 _ hX
      simpa using h0
    by_cases hUn:U.Nonempty
    · obtain ⟨X,hX⟩:=hUn
      have hXe : X=∅ := Finset.mem_singleton.mp (hsub hX)
      have he : U={∅} := Finset.Subset.antisymm hsub (by simpa [hXe] using hX)
      subst U
      have hs (V:Family α) : miss ({∅}:Family α) V =
          if (∅:Finset α)∈V then 0 else 1 := by
        by_cases hv:(∅:Finset α)∈V
        · have he : ({∅}:Family α)\V=∅ := Finset.sdiff_eq_empty_iff_subset.mpr
            (fun X hX=>(Finset.mem_singleton.mp hX).symm ▸ hv)
          simp [miss,he,hv]
        · have he : ({∅}:Family α)\V={∅} := by
            ext X
            simp only [Finset.mem_sdiff,Finset.mem_singleton]
            constructor
            · exact fun hh=>hh.1
            · intro hh
              subst X
              exact ⟨rfl,hv⟩
          simp [miss,he,hv]
      simp only [Finset.card_empty,pow_zero,one_mul,Finset.powerset_empty,
        Finset.card_singleton,hs]
      by_cases ha:(∅:Finset α)∈A
      · by_cases hb:(∅:Finset α)∈B
        · have hc:(∅:Finset α)∈C := by simpa using h ∅ ha ∅ hb
          simp [hc,ha,hb]
        · by_cases hc:(∅:Finset α)∈C <;> simp [hc,ha,hb]
      · by_cases hc:(∅:Finset α)∈C <;> simp [hc,ha]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hUn]
      simp [miss]
  | @insert i J hi ih =>
    let U0:=U.nonMemberSubfamily i
    let U1:=U.memberSubfamily i
    let A0:=A.nonMemberSubfamily i
    let A1:=A.memberSubfamily i
    let B0:=B.nonMemberSubfamily i
    let B1:=B.memberSubfamily i
    let C0:=C.nonMemberSubfamily i
    let C1:=C.memberSubfamily i
    have hJ : (insert i J).erase i=J := Finset.erase_insert hi
    have hu0:UpperOn J U0 := by simpa only [hJ] using upper_zero hU i
    have hu1:UpperOn J U1 := by simpa only [hJ] using upper_one hU i (Finset.mem_insert_self _ _)
    have hu01 : U0.card≤U1.card := Finset.card_le_card (upper_nested hU i (Finset.mem_insert_self _ _))
    have h00:=ih U0 A0 B0 C0 hu0 (union_zero_zero h i)
    have h10:=ih U1 A1 B0 C1 hu1 (union_one_zero h i)
    have h01:=ih U1 A0 B1 C1 hu1 (union_zero_one h i)
    have h11:=ih U1 A1 B1 C1 hu1 (union_one_one h i)
    have hh:=join_arithmetic (2^J.card) U0.card U1.card
      (miss J.powerset A0) (miss J.powerset A1) (miss J.powerset B0) (miss J.powerset B1)
      (miss U0 C0) (miss U1 C1) hu01 h00 h10 h01 h11
      (fun h0=>by have he:=Finset.card_eq_zero.mp h0; simp [miss,he])
    rw [Finset.card_insert_of_notMem hi,pow_succ,Nat.mul_comm (2^J.card) 2]
    rw [miss_split U C i,miss_split (insert i J).powerset A i,miss_split (insert i J).powerset B i]
    rw [powerset_zero, powerset_one _ _ (Finset.mem_insert_self _ _),hJ]
    rw [←Elem.slices_card U i]
    exact hh

#print axioms fair_union_bound
end
end UCSizeStability.DenseFC
