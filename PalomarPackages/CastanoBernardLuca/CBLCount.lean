module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
@[expose] public section
open Finset
namespace CBL

/-- Count partitions into the explicitly listed positive weights and unlimited
copies of 1. For a list of distinct weights at least 2, this is exactly the
ordinary restricted partition count for that set together with 1. -/
def part (W : List ℕ) (n : ℤ) : ℤ :=
  List.rec (motive := fun _list : List ℕ => ℤ → ℤ)
    (fun z => if z<0 then 0 else 1)
    (fun a _tail f z =>
      if z<0 then 0 else ∑ j∈range (z.toNat/a+1), f (z-(a:ℤ)*j)) W n

lemma part_neg (W:List ℕ) {n:ℤ} (hn:n<0) : part W n=0 := by
  cases W <;> simp [part,hn]

lemma part_cons (a:ℕ) (W:List ℕ) (n:ℤ) (hn:0≤n) :
    part (a::W) n=∑ j∈range (n.toNat/a+1), part W (n-(a:ℤ)*j) := by
  change (if n<0 then 0 else ∑ j∈range (n.toNat/a+1), part W (n-(a:ℤ)*j)) = _
  rw [ite_eq_right (not_lt.mpr hn)]

lemma part_nonneg (W:List ℕ) (n:ℤ) : 0≤part W n := by
  induction W generalizing n with
  | nil => simp [part]; split <;> omega
  | cons a W ih =>
    by_cases hn:n<0
    · rw [part_neg _ hn]
    · rw [part_cons _ _ _ (by omega)]
      exact sum_nonneg (fun j _=>ih _)

def positiveWeights (W:List ℕ) : Prop := ∀ a∈W,0<a

lemma positive_tail {a:ℕ} {W:List ℕ} (h:positiveWeights (a::W)) : positiveWeights W :=
  fun b hb => h b (List.mem_cons_of_mem a hb)

lemma part_upper (W:List ℕ) (hW:positiveWeights W) (n:ℤ) (hn:0≤n) :
    part W n≤(n+1)^W.length := by
  induction W generalizing n with
  | nil => simp [part,not_lt.mpr hn]
  | cons a W ih =>
    have ha:0<a:=hW a (by simp)
    have htail:=positive_tail hW
    have hnat:(n.toNat:ℤ)=n:=Int.toNat_of_nonneg hn
    have hq:((n.toNat/a:ℕ):ℤ)≤n:=by
      have hqI : ((n.toNat/a:ℕ):ℤ)≤(n.toNat:ℤ):=by exact_mod_cast Nat.div_le_self n.toNat a
      simpa only [hnat] using hqI
    rw [part_cons _ _ _ hn,List.length_cons]
    calc
      _ ≤ ∑ _j∈range (n.toNat/a+1), (n+1)^W.length := by
        apply sum_le_sum
        intro j hj
        have hjq:j≤n.toNat/a:=by simpa [mem_range] using hj
        have hjm:a*j≤n.toNat:=by rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le ha).mp hjq
        have hjR:(a:ℤ)*(j:ℤ)≤n:=by exact_mod_cast (show (a*j:ℤ)≤n by rw [←hnat]; exact_mod_cast hjm)
        have hj0:0≤n-(a:ℤ)*j:=by omega
        apply (ih htail _ hj0).trans
        gcongr
        have hmul:0≤(a:ℤ)*(j:ℤ):=by positivity
        linarith
      _ = ((n.toNat/a+1:ℕ):ℤ)*(n+1)^W.length := by simp
      _ ≤ (n+1)*(n+1)^W.length := by gcongr; push_cast; omega
      _ = _ := by rw [pow_succ']

lemma part_lower (W:List ℕ) (hW:positiveWeights W) (n:ℤ) (q:ℕ)
    (hn: (W.sum:ℤ)*(q:ℤ)≤n) :
    ((q:ℤ)+1)^W.length≤part W n := by
  have hn0:0≤n:=le_trans (by positivity) hn
  induction W generalizing n with
  | nil => simp [part,not_lt.mpr hn0]
  | cons a W ih =>
    have ha:0<a:=hW a (by simp)
    have ht:=positive_tail hW
    have hsum:((a::W).sum:ℤ)=(a:ℤ)+(W.sum:ℤ):=by simp
    have hq : a*q≤n.toNat:=by
      rw [hsum,add_mul] at hn
      have hn0':0≤(W.sum:ℤ)*(q:ℤ):=by positivity
      have hh:(a:ℤ)*(q:ℤ)≤(n.toNat:ℤ):=by rw [Int.toNat_of_nonneg hn0]; linarith
      exact_mod_cast hh
    have hq':q≤n.toNat/a:=by
      apply (Nat.le_div_iff_mul_le ha).mpr
      simpa [Nat.mul_comm] using hq
    rw [part_cons _ _ _ hn0,List.length_cons]
    calc
      _ = ∑ _j∈range (q+1), ((q:ℤ)+1)^W.length := by
        simp [pow_succ']
      _ ≤ ∑ j∈range (q+1), part W (n-(a:ℤ)*j) := by
        apply sum_le_sum
        intro j hj
        have hle:j≤q:=by simpa [mem_range] using hj
        have hh:(a:ℤ)*(j:ℤ)≤(a:ℤ)*(q:ℤ):=by gcongr
        rw [hsum,add_mul] at hn
        have hsumle:(W.sum:ℤ)*(q:ℤ)≤n-(a:ℤ)*j:=by linarith
        exact ih ht _ hsumle (le_trans (by positivity) hsumle)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _=>part_nonneg _ _)

lemma part_small (a:ℕ) (W:List ℕ) (n:ℤ) (_ha:0<a) (hn:n<a) :
    part (a::W) n=part W n := by
  by_cases hn0:n<0
  · rw [part_neg _ hn0,part_neg _ hn0]
  · rw [part_cons _ _ _ (by omega)]
    have hnN:n.toNat<a:=by omega
    rw [Nat.div_eq_of_lt hnN]
    simp

lemma part_step (a:ℕ) (W:List ℕ) (n:ℤ) (ha:0<a) :
    part (a::W) n-part (a::W) (n-a)=part W n := by
  by_cases hn:n<a
  · rw [part_small a W n ha hn,part_neg (a::W) (show n-(a:ℤ)<0 by omega),sub_zero]
  · have hn0:0≤n:=by omega
    have hna:0≤n-(a:ℤ):=by omega
    rw [part_cons _ _ _ hn0,part_cons _ _ _ hna]
    have hnat:n.toNat=(n-(a:ℤ)).toNat+a:=by omega
    have hdiv:n.toNat/a+1=(n-(a:ℤ)).toNat/a+2:=by
      rw [hnat,Nat.add_div_right _ ha]
    rw [hdiv,sum_range_succ']
    simp only [Nat.cast_zero,mul_zero,sub_zero]
    rw [add_comm]
    have hs: (∑ j∈range ((n-(a:ℤ)).toNat/a+1), part W (n-(a:ℤ)*(j+1:ℕ))) =
        ∑ j∈range ((n-(a:ℤ)).toNat/a+1), part W (n-(a:ℤ)-(a:ℤ)*j) := by
      apply sum_congr rfl
      intro j hj
      congr 1
      push_cast
      ring
    rw [hs]
    ring

/-- Telescoping the exact multiplicity-removal identity over a multiple of a. -/
lemma part_step_mult (a d:ℕ) (W:List ℕ) (n:ℤ) (ha:0<a) :
    part (a::W) n-part (a::W) (n-(a:ℤ)*d)=
      ∑ j∈range d, part W (n-(a:ℤ)*j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ]
    rw [←ih,←part_step a W (n-(a:ℤ)*d) ha]
    have he:n-(a:ℤ)*(d+1:ℕ)=n-(a:ℤ)*d-(a:ℤ):=by push_cast; ring
    rw [he]
    ring

lemma step_nonneg (a d:ℕ) (W:List ℕ) (n:ℤ) (ha:0<a) :
    0≤part (a::W) n-part (a::W) (n-(a:ℤ)*d) := by
  rw [part_step_mult a d W n ha]
  exact sum_nonneg (fun j _=>part_nonneg _ _)

lemma step_upper (a d:ℕ) (W:List ℕ) (hW:positiveWeights W) (n:ℤ) (hn:0≤n) (ha:0<a) :
    part (a::W) n-part (a::W) (n-(a:ℤ)*d)≤(d:ℤ)*(n+1)^W.length := by
  rw [part_step_mult a d W n ha]
  calc
    _ ≤ ∑ _j∈range d, (n+1)^W.length := by
      apply sum_le_sum
      intro j hj
      by_cases hneg : n-(a:ℤ)*j<0
      · rw [part_neg _ hneg]; positivity
      · have hh:=part_upper W hW (n-(a:ℤ)*j) (by omega)
        apply hh.trans
        apply pow_le_pow_left₀ (by omega)
        nlinarith [(show 0≤(a:ℤ)*(j:ℤ) by positivity)]
    _ = _ := by simp

lemma step_lower (a d:ℕ) (W:List ℕ) (n:ℤ) (ha:0<a) (hd:0<d) :
    part W n≤part (a::W) n-part (a::W) (n-(a:ℤ)*d) := by
  rw [part_step_mult a d W n ha]
  simpa using single_le_sum (s:=range d) (f:=fun j:ℕ=>part W (n-(a:ℤ)*j)) (fun j _=>part_nonneg _ _) (show 0∈range d by simp [hd])

end CBL
