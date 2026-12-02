module
public import OscCapacity
public import OscDivisor
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.Ring
@[expose] public section
namespace Oscillation
open scoped BigOperators

noncomputable def ind (P:Prop) : ℤ := by
  classical
  exact if P then 1 else 0

theorem ind_true {P:Prop} (h:P): ind P=1 := by simp [ind,h]
theorem ind_false {P:Prop} (h:¬P): ind P=0 := by simp [ind,h]
theorem ind_congr {P Q:Prop} (h:P↔Q) : ind P=ind Q := by
  classical
  by_cases hp:P
  · rw [ind_true hp,ind_true (h.mp hp)]
  · rw [ind_false hp,ind_false (fun hq=>hp (h.mpr hq))]

noncomputable def matchInd (q:Perm) (w:List Block) : ℤ := ind (q=decode w)

noncomputable def occInd (w W:List Block) : ℤ := ind (WordOccurs w W)

theorem sum_matchInd (w W:List Block) (hw:∀ b∈w,b.Valid) (hW:∀ b∈W,b.Valid) :
    ∑ q∈downset (decode W), matchInd q w = occInd w W := by
  classical
  have hiff : decode w∈downset (decode W) ↔ WordOccurs w W :=
    mem_downset.trans (exact_word_order hW hw)
  by_cases h : WordOccurs w W
  · have hd:=hiff.mpr h
    rw [occInd,ind_true h]
    calc
      _ = matchInd (decode w) w := Finset.sum_eq_single (decode w) (fun q _ hq=>ind_false hq) (fun hn=>(hn hd).elim)
      _=1 := ind_true rfl
  · rw [occInd,ind_false h]
    apply Finset.sum_eq_zero
    intro q hq
    exact ind_false (fun he=>h (hiff.mp (he ▸ hq)))

noncomputable def candidate (B:Finset Block) (R:ℕ) (v:Block→ℤ) (q:Perm) : ℤ :=
    matchInd q [singleton] - matchInd q [singleton,singleton] +
    ∑ b∈B, ∑ r∈Finset.range R, v b *
      (matchInd q (family b (r+1) false false) -
       matchInd q (family b (r+1) true false) -
       matchInd q (family b (r+1) false true) +
       matchInd q (family b (r+1) true true))

theorem candidate_sum (B:Finset Block) (R:ℕ) (v:Block→ℤ) (W:List Block)
    (hB:∀ b∈B,b.Valid) (hW:∀ b∈W,b.Valid) :
    ∑ q∈downset (decode W),candidate B R v q =
      occInd [singleton] W - occInd [singleton,singleton] W +
      ∑ b∈B, ∑ r∈Finset.range R, v b *
        (occInd (family b (r+1) false false) W -
         occInd (family b (r+1) true false) W -
         occInd (family b (r+1) false true) W +
         occInd (family b (r+1) true true) W) := by
  classical
  have hs1 : ∀ b∈[singleton],b.Valid := by simp [singleton_valid]
  have hs2 : ∀ b∈[singleton,singleton],b.Valid := by simp [singleton_valid]
  simp only [candidate,Finset.sum_add_distrib,Finset.sum_sub_distrib,sum_matchInd _ _ hs1 hW,
    sum_matchInd _ _ hs2 hW]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp only [←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    sum_matchInd _ _ (family_valid (hB b hb) _ _ _) hW]

theorem family_size (b:Block) (r:ℕ) (l t:Bool) :
    sizeSum (family b r l t)=r*b.size+l.toNat+t.toNat := by
  have hrep : sizeSum (List.replicate r b)=r*b.size := by
    induction r with
    | zero => simp [sizeSum]
    | succ r ih => simp [List.replicate_succ,sizeSum,ih,Nat.succ_mul]; omega
  have he : ∀ f:Bool,sizeSum (endpoints f)=f.toNat := by intro f; cases f <;> rfl
  rw [family,sizeSum_append,sizeSum_append,hrep,he,he]
  omega

theorem family_cap_le_size {b:Block} (hb:b.Valid) {W:List Block} (hW:∀ h∈W,h.Valid)
    (hne:W≠[]) (l t:Bool) : hostCap b l t W≤sizeSum W := by
  by_cases hc:hostCap b l t W=0
  · simp [hc]
  · let r:=hostCap b l t W
    have hr:0<r:=by dsimp [r]; omega
    have ho : WordOccurs (family b r l t) W := by
      cases W with
      | nil => contradiction
      | cons h Ws =>
        cases Ws with
        | nil => exact (single_cap_pos (hW h (by simp)) hb r hr l t).mpr le_rfl
        | cons j Ws => exact (host_cap_all hW (by simp) hb r l t).mpr le_rfl
    have hsize: r*b.size+l.toNat+t.toNat≤sizeSum W := by
      simpa [family_size] using (wordOccurs_size ho).1
    have hpos := hb.1
    have hh : r=r*1:=by simp
    have hmul : r*1≤r*b.size := Nat.mul_le_mul_left r (by omega)
    omega

theorem sum_range_le_ind (R c:ℕ) (hc:c≤R) :
    ∑ r∈Finset.range R, ind (r+1≤c) = (c:ℤ) := by
  classical
  have he : (Finset.range R).filter (fun r=>r+1≤c)=Finset.range c := by
    ext r; simp; omega
  have hsum : (∑ r∈Finset.range R, ind (r+1≤c)) =
      ∑ _r∈(Finset.range R).filter (fun r=>r+1≤c), (1:ℤ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro r _
    by_cases h:r+1≤c <;> simp [ind,h]
  rw [hsum,he]
  simp

theorem occurrence_sum_cap {b:Block} (hb:b.Valid) {W:List Block} (hW:∀ h∈W,h.Valid)
    (hne:W≠[]) (R:ℕ) (hR:sizeSum W≤R) (l t:Bool) :
    ∑ r∈Finset.range R, occInd (family b (r+1) l t) W = hostCap b l t W := by
  have he (r:ℕ) : occInd (family b (r+1) l t) W =
      ind (r+1≤hostCap b l t W) := by
    unfold occInd
    apply ind_congr
    cases W with
    | nil => contradiction
    | cons h Ws =>
      cases Ws with
      | nil => exact single_cap_pos (hW h (by simp)) hb _ (by omega) l t
      | cons j Ws => exact host_cap_all hW (by simp) hb _ l t
  rw [Finset.sum_congr rfl (fun r _=>he r)]
  exact sum_range_le_ind _ _ ((family_cap_le_size hb hW hne l t).trans hR)

theorem candidate_capacity (B:Finset Block) (R:ℕ) (v:Block→ℤ) (W:List Block)
    (hB:∀ b∈B,b.Valid) (hW:∀ b∈W,b.Valid) (hne:W≠[]) (hR:sizeSum W≤R) :
    ∑ q∈downset (decode W),candidate B R v q =
      occInd [singleton] W - occInd [singleton,singleton] W +
      ∑ b∈B, v b * ((hostCap b false false W:ℤ)-hostCap b true false W-
          hostCap b false true W+hostCap b true true W) := by
  rw [candidate_sum B R v W hB hW]
  congr 1
  apply Finset.sum_congr rfl
  intro b hb
  rw [←Finset.mul_sum]
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
    occurrence_sum_cap (hB b hb) hW hne R hR]

theorem decomposable_zeta (B:Finset Block) (R:ℕ) (v:Block→ℤ) (W:List Block)
    (hB:∀ b∈B,b.Valid) (hW:∀ b∈W,b.Valid) (hlen:2≤W.length) (hR:sizeSum W≤R) :
    ∑ q∈downset (decode W),candidate B R v q = 0 := by
  have hne:W≠[] := by intro he; simp [he] at hlen
  have h1:=singleton_occurs hW hne
  have h2:WordOccurs [singleton,singleton] W := by
    cases W with
    | nil => contradiction
    | cons h ws =>
      have hws:ws≠[] := by intro he; simp [he] at hlen
      have hH:∀ b∈[h],b.Valid:=by intro b hb; simp at hb; subst b; exact hW h (by simp)
      have hWs:∀ b∈ws,b.Valid:=fun b hb=>hW b (by simp [hb])
      exact wordOccurs_append (singleton_occurs hH (by simp)) (singleton_occurs hWs hws)
  rw [candidate_capacity B R v W hB hW hne hR]
  simp [occInd,ind_true h1,ind_true h2,host_cap_cancel hlen]

#print axioms candidate_capacity
#print axioms decomposable_zeta
end Oscillation
