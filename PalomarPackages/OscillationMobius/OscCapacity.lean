module
public import OscFamilySplit
public import Mathlib.Tactic.Ring
@[expose] public section
namespace Oscillation

def capSingle (h b:Block) (l t:Bool) : ℕ :=
  (h.size+stride b-b.size-firstStart h.phase 0 b-2*(l.toNat+t.toNat))/stride b

def hostCap (b:Block) (l t:Bool) : List Block→ℕ
  | [] => 0
  | [h] => capSingle h b l t
  | h::h'::hs => capSingle h b l false + hostCap b false t (h'::hs)

theorem stride_bound (b:Block) : b.size+1≤stride b := by
  unfold stride; split_ifs <;> omega

theorem single_cap_pos {h b:Block} (hh:h.Valid) (hb:b.Valid)
    (r:ℕ) (hr:0<r) (l t:Bool) :
    WordOccurs (family b r l t) [h] ↔ r≤capSingle h b l t := by
  have hcanon:=canonical_of_block hh hh.2.1 (Or.inr rfl)
  rw [←hcanon,exact_packing hh.2.1 (family_valid hb r l t)]
  obtain ⟨s,hs⟩ : ∃ s,r=s+1 := ⟨r-1,by omega⟩
  rw [hs,packed_family b hb]
  unfold capSingle
  have hst:=stride_bound b
  rw [Nat.le_div_iff_mul_le (by omega : 0<stride b)]
  simp only [Nat.add_mul,Nat.one_mul]
  omega

theorem single_cap_side {h b:Block} (hh:h.Valid) (hb:b.Valid)
    (r:ℕ) (l t:Bool) (hside:l=false ∨ t=false) :
    WordOccurs (family b r l t) [h] ↔ r≤capSingle h b l t := by
  by_cases hr:0<r
  · exact single_cap_pos hh hb r hr l t
  · have he:r=0:=by omega
    subst r
    have hv : ∀ c∈[h],c.Valid:=by intro c hc; simp at hc; rwa [hc]
    have hnon : ([h]:List Block)≠[] := by simp
    constructor
    · intro _; omega
    · intro _
      rcases hside with he|he
      · subst l; simpa [family,endpoints] using endpoints_occurs hv hnon t
      · subst t; simpa [family,endpoints] using endpoints_occurs hv hnon l

theorem split_le_add_iff (r a b:ℕ) :
    (∃ i j,r=i+j ∧ i≤a ∧ j≤b) ↔ r≤a+b := by
  constructor
  · rintro ⟨i,j,h,hi,hj⟩; omega
  · intro h
    by_cases he:r≤a
    · exact ⟨r,0,by omega,he,by omega⟩
    · exact ⟨a,r-a,by omega,le_rfl,by omega⟩

theorem host_cap_side (w:List Block) (hw:∀ h∈w,h.Valid) (hne:w≠[])
    {b:Block} (hb:b.Valid) (r:ℕ) (l t:Bool) (hside:l=false ∨ t=false) :
    WordOccurs (family b r l t) w ↔ r≤hostCap b l t w := by
  induction w generalizing r l t with
  | nil => contradiction
  | cons h w ih =>
    have hh:=hw h (by simp)
    cases w with
    | nil =>
      rw [hostCap]
      exact single_cap_side hh hb r l t hside
    | cons h' w =>
      have hW:∀ c∈h'::w,c.Valid:=fun c hc=>hw c (by simp [hc])
      have hN:h'::w≠[]:=by simp
      have hH:∀ c∈[h],c.Valid:=by intro c hc; simp at hc; rwa [hc]
      change WordOccurs (family b r l t) ([h]++(h'::w)) ↔ _
      rw [family_split hH hW (by simp) hN b r l t,hostCap]
      simp only [single_cap_side hh hb _ l false (Or.inr rfl), ih hW hN _ false t (Or.inl rfl)]
      exact split_le_add_iff _ _ _

theorem host_cap_all {w:List Block} (hw:∀ h∈w,h.Valid) (hlen:2≤w.length)
    {b:Block} (hb:b.Valid) (r:ℕ) (l t:Bool) :
    WordOccurs (family b r l t) w ↔ r≤hostCap b l t w := by
  cases w with
  | nil => simp at hlen
  | cons h w =>
    cases w with
    | nil => simp at hlen
    | cons h' w =>
      have hh:=hw h (by simp)
      have hW:∀ c∈h'::w,c.Valid:=fun c hc=>hw c (by simp [hc])
      have hN:h'::w≠[]:=by simp
      have hH:∀ c∈[h],c.Valid:=by intro c hc; simp at hc; rwa [hc]
      change WordOccurs (family b r l t) ([h]++(h'::w)) ↔ _
      rw [family_split hH hW (by simp) hN b r l t,hostCap]
      simp only [single_cap_side hh hb _ l false (Or.inr rfl),host_cap_side _ hW hN hb _ false t (Or.inl rfl)]
      exact split_le_add_iff _ _ _

theorem host_cap_cancel {w:List Block} (hlen:2≤w.length) (b:Block) :
    (hostCap b false false w:ℤ) - hostCap b true false w -
      hostCap b false true w + hostCap b true true w = 0 := by
  cases w with
  | nil => simp at hlen
  | cons h w =>
    cases w with
    | nil => simp at hlen
    | cons h' w =>
      simp only [hostCap,Nat.cast_add]
      ring

#print axioms single_cap_pos
#print axioms host_cap_all
#print axioms host_cap_cancel
end Oscillation
