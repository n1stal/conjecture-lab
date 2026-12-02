module
public import TDTools
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def mean3 (g:(I→Fin 3)→ℚ) : ℚ :=
  (∑ f, g f) / (3:ℚ)^Fintype.card I

theorem card_colors : Fintype.card (I→Fin 3) = 3 ^ Fintype.card I := by
  simp [Fintype.card_pi]

theorem mean3_const (c:ℚ) : mean3 (fun _ : I→Fin 3=>c) = c := by
  unfold mean3
  simp only [sum_const,card_univ,nsmul_eq_mul,card_colors,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem mean3_mono {g h:(I→Fin 3)→ℚ} (hle:∀f,g f≤h f):mean3 g≤mean3 h :=by
  unfold mean3
  exact div_le_div_of_nonneg_right (sum_le_sum (fun f _=>hle f)) (by positivity)

theorem mean3_add (g h:(I→Fin 3)→ℚ):mean3 (fun x=>g x+h x)=mean3 g+mean3 h:=by
  simp [mean3,sum_add_distrib,add_div]

theorem mean3_sum {J:Type*} (A:Finset J) (g:J→(I→Fin 3)→ℚ):
    mean3 (fun f=>∑j∈A,g j f)=∑j∈A,mean3 (g j):=by
  unfold mean3
  rw[sum_comm,sum_div]

theorem exists_le_mean3 (g:(I→Fin 3)→ℚ):∃f,g f≤mean3 g:=by
  classical
  by_contra! hn
  have hpos:0<(3:ℚ)^Fintype.card I:=by positivity
  have hsum: (∑ f:I→Fin 3,mean3 g)<∑f,g f:=sum_lt_sum_of_nonempty univ_nonempty (fun f _=>hn f)
  simp only[sum_const,card_univ,nsmul_eq_mul,card_colors,Nat.cast_pow,Nat.cast_ofNat] at hsum
  unfold mean3 at hsum
  rw[mul_div_cancel₀ _ (ne_of_gt hpos)] at hsum
  exact (lt_irrefl _ hsum)

theorem mean3_avoid (A:Finset I):
    mean3 (fun f=>if ∀i∈A,f i≠0 then (1:ℚ) else 0) = (2/3:ℚ)^A.card :=by
  classical
  let U : I→Finset (Fin 3):= fun i=>if i∈A then univ.erase 0 else univ
  have hU:(univ.filter (fun f:I→Fin 3=>∀i∈A,f i≠0))=Fintype.piFinset U :=by
    ext f
    simp only[mem_filter,mem_univ,true_and,Fintype.mem_piFinset,U]
    constructor
    · intro h i
      split_ifs with hi
      · simp [h i hi]
      · simp
    · intro h i hi
      simpa [hi] using h i
  have hc:(Fintype.piFinset U).card=2^A.card*3^(Fintype.card I-A.card):=by
    rw[Fintype.card_piFinset]
    have hpart : A ∪ (univ\A)= (univ:Finset I) := by ext i; simp
    rw[←hpart,prod_union disjoint_sdiff]
    rw [show (∏i∈A,(U i).card)=2^A.card by
      trans ∏ i∈A,(2:ℕ)
      · apply prod_congr rfl
        intro i hi
        simp [U,hi]
      · simp]
    rw [show (∏i∈univ\A,(U i).card)=3^(univ\A : Finset I).card by
      trans ∏i∈univ\A,(3:ℕ)
      · apply prod_congr rfl
        intro i hi
        simp [U,(mem_sdiff.mp hi).2]
      · simp]
    simp[card_sdiff]
  unfold mean3
  rw[←sum_filter,hU,sum_const,hc]
  simp only[nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_one,div_pow]
  have he:Fintype.card I=A.card+(Fintype.card I-A.card):=by
    have h:=card_le_univ A
    omega
  conv_lhs => rw[he,pow_add]
  rw[Nat.add_sub_cancel_left]
  field_simp

theorem mean3_zero (i:I):mean3 (fun f=>if f i=0 then (1:ℚ) else 0)=1/3:=by
  have h:=mean3_avoid ({i}:Finset I)
  rw[card_singleton,pow_one] at h
  have he:(fun f:I→Fin 3=>if f i=0 then (1:ℚ) else 0)=
      (fun f=>1-(if ∀j∈({i}:Finset I),f j≠0 then (1:ℚ) else 0)):=by
    funext f
    simp only[mem_singleton,forall_eq]
    by_cases h : f i = 0 <;> simp[h]
  rw[he]
  have hr:mean3 (fun _ : I→Fin 3=>1)=
      mean3 (fun f=>1-(if ∀j∈({i}:Finset I),f j≠0 then (1:ℚ) else 0))+
        mean3 (fun f=>if ∀j∈({i}:Finset I),f j≠0 then (1:ℚ) else 0):=by
    rw[←mean3_add]
    congr 1
    funext f
    ring
  rw[mean3_const,h] at hr
  linarith

end TotalAnnihilation
