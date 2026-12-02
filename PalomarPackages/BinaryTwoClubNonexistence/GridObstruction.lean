module
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace BinaryTwoClub

variable {K:Type*} [Field K]

def LineAffine (v:Fin 3→K) (a b:K) : Prop :=
  v 2=a*v 0+b*v 1

theorem line_two_zeros {v:Fin 3→K}{a b:K}(ha:a≠0) (hb:b≠0)
    (hv:LineAffine v a b){i j:Fin 3}(hij:i≠j) (hi:v i=0) (hj:v j=0):
    ∀ k,v k=0 := by
  unfold LineAffine at hv
  have h01 (h0:v 0=0) (h1:v 1=0):v 2=0 := by simp [hv,h0,h1]
  have h02 (h0:v 0=0) (h2:v 2=0):v 1=0 := by
    have hh:=hv
    rw [h0,h2,mul_zero,zero_add] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left hb
  have h12 (h1:v 1=0) (h2:v 2=0):v 0=0 := by
    have hh:=hv
    rw [h1,h2,mul_zero,add_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left ha
  intro k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all

theorem line_disjoint {v w:Fin 3→K}{a b:K}(ha:a≠0) (hb:b≠0)
    (hv:LineAffine v a b) (hw:LineAffine w a b)
    (h:∀j,v j*w j=0) : (∀j,v j=0)∨(∀j,w j=0) := by
  classical
  by_cases hz:∀j,v j=0
  · exact Or.inl hz
  · right
    have hy (i:Fin 3) (hi:v i≠0):w i=0 := (mul_eq_zero.mp (h i)).resolve_left hi
    by_cases h0:v 0=0
    · have h1:v 1≠0 := fun h1=>hz (line_two_zeros ha hb hv (by decide : (0:Fin 3)≠1) h0 h1)
      have h2:v 2≠0 := fun h2=>hz (line_two_zeros ha hb hv (by decide : (0:Fin 3)≠2) h0 h2)
      exact line_two_zeros ha hb hw (by decide : (1:Fin 3)≠2) (hy _ h1) (hy _ h2)
    · by_cases h1:v 1=0
      · have h2:v 2≠0 := fun h2=>hz (line_two_zeros ha hb hv (by decide : (1:Fin 3)≠2) h1 h2)
        exact line_two_zeros ha hb hw (by decide : (0:Fin 3)≠2) (hy _ h0) (hy _ h2)
      · exact line_two_zeros ha hb hw (by decide : (0:Fin 3)≠1) (hy _ h0) (hy _ h1)

theorem other_two (k:Fin 3):∃ i j:Fin 3,i≠k∧j≠k∧i≠j := by
  fin_cases k
  · exact ⟨1,2,by decide,by decide,by decide⟩
  · exact ⟨0,2,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩

theorem slice_zero_row (X Y:Fin 3→Fin 3→K) (a b c d:K)
    (ha:a≠0) (hb:b≠0) (hc:c≠0) (hd:d≠0)
    (hXrow:∀ i,LineAffine (X i) c d)
    (hYrow:∀ i,LineAffine (Y i) c d)
    (hYcol:∀ j,LineAffine (fun i=>Y i j) a b)
    (k:Fin 3) (hprod:∀ i j,X i j*Y i j≠0↔i=k∧j=k):
    ∃ i,∀ j,X i j=0 := by
  classical
  by_contra hn
  obtain ⟨i,j,hik,hjk,hij⟩:=other_two k
  have hz (i:Fin 3) (hi:i≠k):∀j,Y i j=0 := by
    have hp : ∀ j,X i j*Y i j=0 := by
      intro j
      by_contra hh
      exact hi ((hprod i j).mp hh).1
    exact (line_disjoint hc hd (hXrow i) (hYrow i) hp).resolve_left (fun h=>hn ⟨i,h⟩)
  have hh :∀ j,Y k j=0 := fun t=>
    line_two_zeros ha hb (hYcol t) hij (hz i hik t) (hz j hjk t) k
  exact (hprod k k).mpr ⟨rfl,rfl⟩ (by simp [hh])

structure GridAffine (X:Fin 3→Fin 3→Fin 3→K) (a b:Fin 3→K):Prop where
  first : ∀ j k, LineAffine (fun i=>X i j k) (a 0) (b 0)
  second : ∀ i k, LineAffine (fun j=>X i j k) (a 1) (b 1)
  third : ∀ i j, LineAffine (fun k=>X i j k) (a 2) (b 2)

theorem slice_shape (X Y:Fin 3→Fin 3→Fin 3→K) (a b:Fin 3→K)
    (ha:∀i,a i≠0) (hb:∀i,b i≠0) (hX:GridAffine X a b) (hY:GridAffine Y a b)
    (hprod:∀ i j k,X i j k*Y i j k≠0↔i=j∧j=k) (k:Fin 3):
    ∃r c:Fin 3,∀ i j,X i j k=0↔i=r∨j=c := by
  have hp (i j:Fin 3): X i j k*Y i j k≠0↔i=k∧j=k := by
    rw [hprod]
    exact ⟨fun h=>⟨h.1.trans h.2,h.2⟩,fun h=>⟨h.1.trans h.2.symm,h.2⟩⟩
  obtain ⟨r,hr⟩:=slice_zero_row (fun i j=>X i j k) (fun i j=>Y i j k)
    (a 0) (b 0) (a 1) (b 1) (ha _) (hb _) (ha _) (hb _)
    (fun i=>hX.second i k) (fun i=>hY.second i k) (fun j=>hY.first j k) k hp
  have hp' (j i:Fin 3):X i j k*Y i j k≠0↔j=k∧i=k := by
    rw [hp]; exact and_comm
  obtain ⟨c,hc⟩:=slice_zero_row (fun j i=>X i j k) (fun j i=>Y i j k)
    (a 1) (b 1) (a 0) (b 0) (ha _) (hb _) (ha _) (hb _)
    (fun j=>hX.first j k) (fun j=>hY.first j k) (fun i=>hY.second i k) k hp'
  refine ⟨r,c,fun i j=>?_⟩
  constructor
  · intro hz
    by_contra hn
    push Not at hn
    have hrow :∀ t,X i t k=0 :=
      line_two_zeros (ha _) (hb _) (hX.second i k) hn.2 hz (hc i)
    have hcol :∀ t,X t k k=0 :=
      line_two_zeros (ha _) (hb _) (hX.first k k) hn.1 (hrow k) (hr k)
    exact (hp k k).mpr ⟨rfl,rfl⟩ (by simp [hcol])
  · rintro (rfl|rfl)
    · exact hr j
    · exact hc i

theorem grid_impossible (X Y:Fin 3→Fin 3→Fin 3→K) (a b:Fin 3→K)
    (ha:∀i,a i≠0) (hb:∀i,b i≠0) (hX:GridAffine X a b) (hY:GridAffine Y a b)
    (hprod:∀ i j k,X i j k*Y i j k≠0↔i=j∧j=k):False := by
  obtain ⟨r0,c0,h0⟩:=slice_shape X Y a b ha hb hX hY hprod 0
  obtain ⟨r1,c1,h1⟩:=slice_shape X Y a b ha hb hX hY hprod 1
  obtain ⟨r2,c2,h2⟩:=slice_shape X Y a b ha hb hX hY hprod 2
  by_cases hr:r0=r1
  · have hcommon (j k:Fin 3):X r0 j k=0 :=
      line_two_zeros (ha _) (hb _) (hX.third r0 j) (by decide:(0:Fin 3)≠1)
        ((h0 r0 j).mpr (Or.inl rfl)) ((h1 r0 j).mpr (Or.inl hr)) k
    exact (hprod r0 r0 r0).mpr ⟨rfl,rfl⟩ (by simp [hcommon])
  by_cases hc:c0=c1
  · have hcommon (i k:Fin 3):X i c0 k=0 :=
      line_two_zeros (ha _) (hb _) (hX.third i c0) (by decide:(0:Fin 3)≠1)
        ((h0 i c0).mpr (Or.inr rfl)) ((h1 i c0).mpr (Or.inr hc)) k
    exact (hprod c0 c0 c0).mpr ⟨rfl,rfl⟩ (by simp [hcommon])
  by_cases hrr:r2=r0
  · have hz0 : X r2 c0 0=0 := (h0 r2 c0).mpr (Or.inr rfl)
    have hz1 : X r2 c0 1≠0 := by
      show ¬ X r2 c0 1=0
      rw [h1 r2 c0]
      exact not_or.mpr ⟨hrr.trans_ne hr,hc⟩
    have hz2 : X r2 c0 2=0 := (h2 r2 c0).mpr (Or.inl rfl)
    have hh:=hX.third r2 c0
    simp only [LineAffine] at hh
    rw [hz0,hz2,mul_zero,zero_add] at hh
    exact (mul_ne_zero (hb _) hz1) hh.symm
  · have hz0 : X r2 c1 0≠0 := by
      show ¬ X r2 c1 0=0
      rw [h0 r2 c1]
      exact not_or.mpr ⟨hrr,Ne.symm hc⟩
    have hz1 : X r2 c1 1=0 := (h1 r2 c1).mpr (Or.inr rfl)
    have hz2 : X r2 c1 2=0 := (h2 r2 c1).mpr (Or.inl rfl)
    have hh:=hX.third r2 c1
    simp only [LineAffine] at hh
    rw [hz1,hz2,mul_zero,add_zero] at hh
    exact (mul_ne_zero (ha _) hz0) hh.symm

#print axioms grid_impossible
end BinaryTwoClub
