module
public import DKCost
@[expose] public section
namespace DK
open Finset BigOperators
lemma prv_succ {n:ℕ} (i:Fin n) : prv i.succ=i.castSucc := by
  apply (nxt (n:=n+1)).injective
  rw [nxt_prv]
  simp [nxt]
lemma alternating_formula {n:ℕ} (f:Fin (n+1)→ℝ)
    (h:∀ i,f i= -f (prv i)) (i:Fin (n+1)) :
    f i=(-1:ℝ)^i.val*f 0 := by
  induction i using Fin.induction with
  | zero=>simp
  | succ i ih=>
    rw [h i.succ,prv_succ,ih]
    simp only [Fin.val_succ,Fin.val_castSucc,pow_succ]
    ring
lemma alternating_zero {n:ℕ} (hn:Even n) (f:Fin (n+1)→ℝ)
    (h:∀ i,f i= -f (prv i)) : ∀ i,f i=0 := by
  have hl:=alternating_formula f h (Fin.last n)
  rw [Fin.val_last,hn.neg_one_pow,one_mul] at hl
  have h0:=h 0
  rw [prv_zero,hl] at h0
  intro i
  rw [alternating_formula f h,show f 0=0 by linarith,mul_zero]
lemma max_sub_lipschitz (x y z:ℝ) : |max 0 (x-y)-max 0 (x-z)|≤|y-z| := by
  rcases le_total (x-y) 0 with hy|hy <;> rcases le_total (x-z) 0 with hz|hz
  · simp [max_eq_left hy,max_eq_left hz]
  · rw [max_eq_left hy,max_eq_right hz,abs_of_nonpos (by linarith),abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_right hy,max_eq_left hz,abs_of_nonneg (by linarith),abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_right hy,max_eq_right hz]
    rw [show x-y-(x-z)= -(y-z) by ring,abs_neg]
lemma cyclic_unique {n:ℕ} (hn:Even n) {x d e:Fin (n+1)→ℝ}
    (hd:cyclic x d) (he:cyclic x e) : d=e := by
  let f:=fun i=>d i-e i
  have hle:∀ i,|f i|≤|f (prv i)|:=by
    intro i
    dsimp [f]
    rw [hd i,he i]
    exact max_sub_lipschitz _ _ _
  have heq:∀ i,|f i|=|f (prv i)|:=by
    intro i
    by_contra hne
    have hlt:|f i| < |f (prv i)|:=lt_of_le_of_ne (hle i) hne
    have hsum:(∑ j,|f j|)<∑ j,|f (prv j)| :=
      sum_lt_sum (fun j _=>hle j) ⟨i,mem_univ _,hlt⟩
    rw [sum_prv (fun j=>|f j|)] at hsum
    exact (lt_irrefl _ hsum)
  have halt:∀ i,f i= -f (prv i):=by
    intro i
    have ham:=heq i
    dsimp [f] at ham ⊢
    rcases le_total (d (prv i)) (e (prv i)) with h|h
    · have hle:d i≥e i:=by
        rw [hd i,he i];exact max_le_max le_rfl (by linarith)
      rw [abs_of_nonneg (by linarith),abs_of_nonpos (by linarith)] at ham
      linarith
    · have hle:d i≤e i:=by
        rw [hd i,he i];exact max_le_max le_rfl (by linarith)
      rw [abs_of_nonpos (by linarith),abs_of_nonneg (by linarith)] at ham
      linarith
  funext i
  have h:=alternating_zero hn f halt i
  dsimp [f] at h
  linarith
def integral (r:ℝ) : Prop := ∃ k:ℤ,r=(k:ℝ)
lemma integral_sub {x y:ℝ} (hx:integral x) (hy:integral y) : integral (x-y) := by
  obtain ⟨a,rfl⟩:=hx
  obtain ⟨b,rfl⟩:=hy
  exact ⟨a-b,by push_cast;rfl⟩
lemma integral_max_zero {x:ℝ} (hx:integral x) : integral (max 0 x) := by
  rcases le_total x 0 with h|h
  · rw [max_eq_left h];exact ⟨0,by norm_num⟩
  · rwa [max_eq_right h]
lemma integral_nat (k:ℕ) : integral (k:ℝ) := ⟨(k:ℤ),by norm_num⟩
lemma integral_to_nat {r:ℝ} (hr:integral r) (hn:0≤r) : ∃ k:ℕ,r=(k:ℝ) := by
  obtain ⟨a,ha⟩:=hr
  have h:0≤a:=by exact_mod_cast ha ▸ hn
  exact ⟨a.toNat,by rw [ha,←Int.cast_natCast,Int.toNat_of_nonneg h]⟩
lemma cyclic_integral_of_zero {n:ℕ} {x:Fin (n+1)→ℕ} {d:Fin (n+1)→ℝ}
    (hd:cyclic (fun i=>(x i:ℝ)) d) (hz:∃ i,d i=0) : ∀ i,integral (d i) := by
  apply all_of_nxt (P:=fun i=>integral (d i))
  · intro i hi
    rw [hd (nxt i),prv_nxt]
    exact integral_max_zero (integral_sub (integral_nat _) hi)
  · obtain ⟨i,hi⟩:=hz
    exact ⟨i,0,by simp [hi]⟩
lemma linear_affine_integer {n:ℕ} {x:Fin (n+1)→ℕ} {d:Fin (n+1)→ℝ}
    (h:∀ i,(x i:ℝ)=d i+d (prv i)) (i:Fin (n+1)) :
    integral (d i-(-1:ℝ)^i.val*d 0) := by
  induction i using Fin.induction with
  | zero=>simp;exact ⟨0,by norm_num⟩
  | succ i ih=>
    have hi:=h i.succ
    rw [prv_succ] at hi
    have he:d i.succ-(-1:ℝ)^i.succ.val*d 0 =
      (x i.succ:ℝ)-(d i.castSucc-(-1:ℝ)^i.castSucc.val*d 0):=by
        simp only [Fin.val_succ,Fin.val_castSucc,pow_succ]
        linarith
    rw [he]
    exact integral_sub (integral_nat _) ih
lemma linear_double_integral {n:ℕ} (hn:Even n) {x:Fin (n+1)→ℕ} {d:Fin (n+1)→ℝ}
    (h:∀ i,(x i:ℝ)=d i+d (prv i)) : ∀ i,integral (2*d i) := by
  have hl:=linear_affine_integer h (Fin.last n)
  rw [Fin.val_last,hn.neg_one_pow,one_mul] at hl
  have hz:=h 0
  rw [prv_zero] at hz
  have hi:integral (2*d 0):=by
    have he:2*d 0=(x 0:ℝ)-(d (Fin.last n)-d 0):=by linarith
    rw [he]
    exact integral_sub (integral_nat _) hl
  apply all_of_nxt (P:=fun i=>integral (2*d i))
  · intro i hi
    have he:=h (nxt i)
    rw [prv_nxt] at he
    have hh:2*d (nxt i)=(↑(2*x (nxt i)):ℝ)-2*d i:=by push_cast;linarith
    rw [hh]
    exact integral_sub (integral_nat _) hi
  · exact ⟨0,hi⟩
#print axioms cyclic_unique
#print axioms linear_double_integral
end DK
