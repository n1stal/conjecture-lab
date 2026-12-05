module
public import CentroidInterlace
public import Mathlib.Data.Finset.Max

@[expose] public section
noncomputable section
namespace Erdos1976Centroid
open Polynomial Finset
open scoped BigOperators Classical

private theorem sign_pow_sq (k : ℕ) : (-1:ℝ)^k * (-1:ℝ)^k = 1 := by
  rw [← mul_pow]
  norm_num

/-- At n distinct real roots a monic polynomial of degree n equals the
actual linear-factor product, since the leading terms of the difference cancel. -/
theorem monic_eq_rootPoly_of_distinct {n : ℕ} (hn : 0<n)
    (p : ℝ[X]) (hp : p.Monic) (hd : p.natDegree=n)
    (x : Fin n→ℝ) (hx : Function.Injective x)
    (hz : ∀ i, p.eval (x i)=0) : p=rootPoly x := by
  have hp' : IsMonicOfDegree p n := ⟨hd,hp⟩
  have hx' : IsMonicOfDegree (rootPoly x) n := ⟨rootPoly_degree _,rootPoly_monic _⟩
  have hdeg := hp'.natDegree_sub_lt hn.ne' hx'
  have he : ∀ i, (p-rootPoly x).eval (x i)=0 := by
    intro i
    simp only [Polynomial.eval_sub,hz i,eval_rootPoly_at,sub_zero]
  have hzero := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero
      (p-rootPoly x) hx he (by simpa using hdeg)
  exact sub_eq_zero.mp hzero

/-- Alternating signs at ordered n+1 cuts give n distinct roots in disjoint gaps. -/
theorem roots_between_alternating {n : ℕ} (p : ℝ[X]) (u : Fin (n+1)→ℝ)
    (hu : StrictMono u)
    (hsign : ∀ i, 0<(-1:ℝ)^(n-i.val)*p.eval (u i)) :
    ∃ y : Fin n→ℝ, StrictMono y ∧ (∀ i, p.eval (y i)=0) ∧
      ∀ i, u i.castSucc<y i ∧ y i<u i.succ := by
  classical
  have hex (i : Fin n) : ∃ t, u i.castSucc<t ∧ t<u i.succ ∧ p.eval t=0 := by
    have hlt : u i.castSucc < u i.succ := hu (by change i.val < i.val+1;omega)
    have hlo := hsign i.castSucc
    have hhi := hsign i.succ
    change 0<(-1:ℝ)^(n-i.val)*p.eval (u i.castSucc) at hlo
    change 0<(-1:ℝ)^(n-(i.val+1))*p.eval (u i.succ) at hhi
    have he : n-i.val=(n-(i.val+1))+1 := by omega
    rw [he,pow_succ] at hlo
    let s : ℝ := (-1:ℝ)^(n-(i.val+1))
    have hsq : s*s=1 := sign_pow_sq _
    change 0<s*(-1)*p.eval (u i.castSucc) at hlo
    change 0<s*p.eval (u i.succ) at hhi
    have hneg : p.eval (u i.castSucc)*p.eval (u i.succ)<0 := by
      calc
        p.eval (u i.castSucc)*p.eval (u i.succ)
            = -(s*s * (s*(-1)*p.eval (u i.castSucc) *
                    (s*p.eval (u i.succ)))) := by
              rw [hsq,one_mul]
              calc
                p.eval (u i.castSucc)*p.eval (u i.succ) =
                    (s*s)*(p.eval (u i.castSucc)*p.eval (u i.succ)) := by rw [hsq,one_mul]
                _ = _ := by ring
        _ < 0 := by rw [hsq,one_mul]; exact neg_neg_of_pos (mul_pos hlo hhi)
    rcases (mul_neg_iff.mp hneg) with h|h
    · -- First value positive, second negative.
      obtain ⟨t,ht,hzero⟩ := intermediate_value_Ioo' hlt.le ((Polynomial.differentiable p).continuous.continuousOn)
        (show (0:ℝ)∈Set.Ioo (p.eval (u i.succ)) (p.eval (u i.castSucc)) from ⟨h.2,h.1⟩)
      exact ⟨t,ht.1,ht.2,hzero⟩
    · obtain ⟨t,ht,hzero⟩ := intermediate_value_Ioo hlt.le ((Polynomial.differentiable p).continuous.continuousOn)
        (show (0:ℝ)∈Set.Ioo (p.eval (u i.castSucc)) (p.eval (u i.succ)) from ⟨h.1,h.2⟩)
      exact ⟨t,ht.1,ht.2,hzero⟩
  choose y hyL hyR hyZ using hex
  refine ⟨y,?_,hyZ,fun i=>⟨hyL i,hyR i⟩⟩
  intro i j hij
  have hle : i.succ ≤ j.castSucc := by
    change i.val+1≤j.val
    change i.val<j.val at hij
    omega
  exact (hyR i).trans ((hu.monotone hle).trans_lt (hyL j))

/-- Insert the two interval endpoints around the n−1 ordered critical points. -/
private theorem extend_critical_cuts {n : ℕ} (hn : 2≤n) (p : ℝ[X])
    (a b : ℝ) (hab : a<b) (c : Fin (n-1)→ℝ) (hc : StrictMono c)
    (hinside : ∀ i,a<c i ∧ c i<b)
    (hsign : ∀ i,0<(-1:ℝ)^(n-1-i.val)*p.eval (c i))
    (ha : 0<(-1:ℝ)^n*p.eval a) (hb : 0<p.eval b) :
    ∃ u : Fin (n+1)→ℝ, StrictMono u ∧ u ⟨0,by omega⟩=a ∧
      u ⟨n,by omega⟩=b ∧ ∀ i,0<(-1:ℝ)^(n-i.val)*p.eval (u i) := by
  let u (i : Fin (n+1)) : ℝ :=
    if h0 : i.val=0 then a
    else if hi : i.val<n then c ⟨i.val-1,by omega⟩
    else b
  have h0 : u ⟨0,by omega⟩=a := by simp [u]
  have hlast : u ⟨n,by omega⟩=b := by simp [u,show n≠0 by omega]
  have hmid (i : Fin (n+1)) (hi0 : i.val≠0) (hin : i.val<n) :
      u i=c ⟨i.val-1,by omega⟩ := by simp only [u, dif_neg hi0, dif_pos hin]
  have hmono : StrictMono u := by
    intro i j hij
    change i.val<j.val at hij
    by_cases hi0 : i.val=0
    · have hui : u i=a := by simp only [u, dif_pos hi0]
      rw [hui]
      by_cases hjn : j.val<n
      · have hj0 : j.val≠0 := by omega
        rw [hmid j hj0 hjn]
        exact (hinside _).1
      · rw [show u j=b by simp only [u,dif_neg (show j.val ≠ 0 by omega),dif_neg hjn]]
        exact hab
    · have hin : i.val<n := by omega
      rw [hmid i hi0 hin]
      by_cases hjn : j.val<n
      · rw [hmid j (by omega) hjn]
        apply hc
        change i.val-1<j.val-1
        omega
      · rw [show u j=b by simp only [u,dif_neg (show j.val ≠ 0 by omega),dif_neg hjn]]
        exact (hinside _).2
  refine ⟨u,hmono,h0,hlast,?_⟩
  intro i
  by_cases hi0 : i.val=0
  · rw [show u i = a by simp only [u,dif_pos hi0], hi0, Nat.sub_zero]
    exact ha
  · by_cases hin : i.val<n
    · rw [hmid i hi0 hin]
      have h := hsign ⟨i.val-1,by omega⟩
      change 0<(-1:ℝ)^(n-1-(i.val-1))*p.eval (c ⟨i.val-1,by omega⟩) at h
      rwa [show n-1-(i.val-1)=n-i.val by omega] at h
    · have hiv : i.val=n := by omega
      rw [show u i = b by simp only [u,dif_neg hi0,dif_neg hin], hiv, Nat.sub_self, pow_zero, one_mul]
      exact hb

/-- Small perturbations preserve the signs at a finite ordered list of test points. -/
private theorem finite_signed_perturb {n : ℕ} (p h : ℝ[X]) (u : Fin (n+1)→ℝ)
    (hsign : ∀ i,0<(-1:ℝ)^(n-i.val)*p.eval (u i)) :
    ∃ η : ℝ,0<η ∧ ∀ ε : ℝ,0<ε→ε<η→
      ∀ i,0<(-1:ℝ)^(n-i.val)*(p+C ε*h).eval (u i) := by
  classical
  let f (i : Fin (n+1)) :=
    ((-1:ℝ)^(n-i.val)*p.eval (u i))/(1+|h.eval (u i)|)
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image
    (Finset.univ : Finset (Fin (n+1))) f Finset.univ_nonempty
  have hf (i) : 0 < f i := div_pos (hsign i) (by positivity)
  refine ⟨f j,hf j,?_⟩
  intro ε hε hεη i
  have hlt : ε<f i := hεη.trans_le (hmin i (Finset.mem_univ i))
  have hd : 0 < 1+|h.eval (u i)| := by positivity
  have hmul : ε*(1+|h.eval (u i)|) <
      (-1:ℝ)^(n-i.val)*p.eval (u i) := (lt_div_iff₀ hd).mp hlt
  let s := (-1:ℝ)^(n-i.val)
  have habs : |s*h.eval (u i)|=|h.eval (u i)| := by
    rw [abs_mul,show |s|=1 from abs_neg_one_pow _,one_mul]
  have hneg : -|h.eval (u i)| ≤ s*h.eval (u i) := by
    rw [← habs]
    exact neg_abs_le _
  have hpert := mul_le_mul_of_nonneg_left hneg hε.le
  change 0<s*(p+C ε*h).eval (u i)
  rw [Polynomial.eval_add,Polynomial.eval_C_mul,mul_add]
  change ε*(1+|h.eval (u i)|)<s*p.eval (u i) at hmul
  calc
    0 < ε + ε*|h.eval (u i)| - ε*|h.eval (u i)| := by linarith
    _ < s*p.eval (u i) - ε*|h.eval (u i)| := by linarith
    _ ≤ s*p.eval (u i) + ε*(s*h.eval (u i)) := by linarith only [hpert]
    _ = s*p.eval (u i) + s*(ε*h.eval (u i)) := by ring

/-- A sufficiently small positive perturbation of degree at most n−2 has
n actual real roots in the same open interval and preserves their sum. -/
theorem perturbed_real_roots {n : ℕ} (hn : 2≤n) (x : Fin n→ℝ)
    (hinj : Function.Injective x) (hmean : ∑ i,x i=0) (a b : ℝ)
    (hinside : ∀ i,a<x i ∧ x i<b) (h : ℝ[X]) (hdeg : h.natDegree≤n-2) :
    ∃ η : ℝ,0<η ∧ ∀ ε : ℝ,0<ε→ε<η→
      ∃ y : Fin n→ℝ,(∑ i,y i=0) ∧ (∀ i,a<y i ∧ y i<b) ∧
        rootPoly y=rootPoly x+C ε*h := by
  classical
  obtain ⟨c,hc,hci,_,hcs,_⟩ := critical_interlace hn x hinj a b hinside
  have ha : 0<(-1:ℝ)^n*(rootPoly x).eval a := by
    have hh := rootPoly_signed_eval_pos x a (fun i=>ne_of_lt (hinside i).1)
    have hS : (Finset.univ.filter fun i => a<x i) = (Finset.univ : Finset (Fin n)) := by
      ext i
      simp [(hinside i).1]
    simpa [hS] using hh
  have hb : 0<(rootPoly x).eval b := rootPoly_eval_pos_right x b (fun i=>(hinside i).2)
  have hab : a<b := (hinside ⟨0,by omega⟩).1.trans (hinside ⟨0,by omega⟩).2
  obtain ⟨u,hu,hu0,hun,hus⟩ := extend_critical_cuts hn (rootPoly x) a b hab c hc hci hcs ha hb
  obtain ⟨η,hη,hηprop⟩ := finite_signed_perturb (rootPoly x) h u hus
  refine ⟨η,hη,?_⟩
  intro ε hε hεη
  let q := rootPoly x+C ε*h
  obtain ⟨y,hy,hyz,hyg⟩ := roots_between_alternating q u hu (hηprop ε hε hεη)
  have hyinside (i : Fin n) : a<y i ∧ y i<b := by
    have h0 : (⟨0,by omega⟩ : Fin (n+1)) ≤ i.castSucc := by
      change 0 ≤ i.val
      omega
    have hn' : i.succ ≤ (⟨n,by omega⟩ : Fin (n+1)) := by
      change i.val+1 ≤ n
      omega
    have hl : a≤u i.castSucc := by rw [← hu0];exact hu.monotone h0
    have hr : u i.succ≤b := by rw [← hun];exact hu.monotone hn'
    exact ⟨hl.trans_lt (hyg i).1,(hyg i).2.trans_le hr⟩
  have hdeg' : (C ε*h).natDegree<n-1 :=
    (Polynomial.natDegree_C_mul_le ε h).trans_lt (by omega)
  have hq : IsMonicOfDegree q n := by
    exact (show IsMonicOfDegree (rootPoly x) n from ⟨rootPoly_degree _,rootPoly_monic _⟩).add_right
      (hdeg'.trans (by omega))
  have hqeq : q=rootPoly y :=
    monic_eq_rootPoly_of_distinct (by omega) q hq.monic hq.natDegree_eq y hy.injective hyz
  have heq : (rootPoly y).coeff (n-1)=(rootPoly x).coeff (n-1) := by
    rw [← hqeq]
    exact Polynomial.coeff_add_eq_left_of_lt hdeg'
  rw [rootPoly_coeff_pred (by omega) y,rootPoly_coeff_pred (by omega) x,hmean] at heq
  exact ⟨y,by linarith,hyinside,hqeq.symm⟩

end Erdos1976Centroid
