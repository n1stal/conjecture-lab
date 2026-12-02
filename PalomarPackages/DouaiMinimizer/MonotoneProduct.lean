module
public import MonotoneRigidity
@[expose] public section
namespace DouaiSharp
open Finset
theorem prod_transfer {I:Type*} (A:Finset I) (b t:I→ℝ) (r:ℝ)
  (_hr:0≤r) (hb:∀i∈A,0≤b i)(hle:∀i∈A,b i≤t i)
  (head:∀i∈A,r+∑j∈A,(t j-b j)≤b i) :
  r*∏i∈A,t i ≤ (r+∑j∈A,(t j-b j))*∏i∈A,b i :=by
  classical
  induction A using Finset.induction_on with
  | empty=>simp
  | @insert a A ha ih=>
    rw [prod_insert ha,prod_insert ha,sum_insert ha]
    have hb' (i)(hi:i∈A):0≤b i:=hb i (mem_insert_of_mem hi)
    have hle'(i)(hi:i∈A):b i≤t i:=hle i (mem_insert_of_mem hi)
    have ha':b a≤t a:=hle a (mem_insert_self _ _)
    have hh(i)(hi:i∈A):r+∑j∈A,(t j-b j)≤b i:=by
      have h:=head i (mem_insert_of_mem hi);rw [sum_insert ha] at h;linarith
    have hh':r+∑j∈A,(t j-b j)≤b a:=by
      have h:=head a (mem_insert_self _ _);rw [sum_insert ha] at h;linarith
    have e:=mul_le_mul_of_nonneg_right (ih hb' hle' hh) ((hb a (mem_insert_self _ _)).trans ha')
    have f:=mul_nonneg (sub_nonneg.mpr hh') (sub_nonneg.mpr ha')
    have g:=mul_nonneg f (prod_nonneg hb')
    nlinarith only [e,g]
theorem term_prod (k:ℕ) : (∏i∈range k,term i)=1/(den k:ℝ):=by
  induction k with
  | zero=>norm_num [den]
  | succ k ih=>rw [prod_range_succ,ih,den];push_cast;unfold term;rw [div_mul_div_comm];simp
theorem window_product {n:ℕ}(hn:2≤n)(b:ℕ→ℝ)(hb:∀i≤n,0<b i)
    (ho:∀i<n,b (i+1)≤b i)(ht:pref b (n+1)=1)
    (win:∀i<n-1,b i≤term i ∧ (den (n-1):ℝ)*term i < ((den (n-1):ℝ)+1)*b i):
    1/(2*(den n:ℝ))≤∏i∈range n,b i :=by
  obtain ⟨k,rfl⟩:∃k,n=k+2:=⟨n-2,by omega⟩
  let K:ℝ:=den (k+1)
  have hK:0<K:=by dsimp [K];exact_mod_cast den_pos (k+1)
  have win'(i)(hi:i<k+1): b i≤term i ∧ K*term i<(K+1)*b i := win i hi
  have tots:pref b (k+1)+b (k+1)+b (k+2)=1:=by simpa only [pref_succ] using ht
  have hle:=ho (k+1) (by omega)
  have q: (1-(pref b (k+1)))/2 ≤ b (k+1):=by linarith
  by_cases zero:k=0
  · subst k
    have h0:=win' 0 (by omega)
    norm_num [term,den,K] at h0
    have h2:=ho 1 (by omega)
    norm_num [pref,sum_range_succ] at tots
    have h1: (1:ℝ)/4≤b 1:=by linarith
    have hh:=mul_le_mul (show (1:ℝ)/3≤b 0 by linarith [h0.2]) h1 (by norm_num) (hb 0 (by omega)).le
    norm_num [prod_range_succ,den] at *
    nlinarith
  have hp: (K+1)*(pref b (k+1))≥K*(pref term (k+1)):=by
    simp only [pref,mul_sum]
    exact sum_le_sum (fun i hi=>(win' i (mem_range.mp hi)).2.le)
  let R:=1-pref b (k+1)
  have hR:R≤2/(K+1):=by
    rw [term_pref] at hp
    change K*(1-1/K)≤_ at hp
    have hK1:K*(1-1/K)=K-1:=by field_simp
    rw [hK1] at hp
    apply (le_div_iff₀ (by linarith:0<K+1)).mpr
    dsimp [R];nlinarith
  have low(i)(hi:i<k+1):2/(K+1)≤b i:=by
    have H:=term_antitone (show i≤k by omega)
    have Kt:K*term k=(den k:ℝ):=by dsimp [K,term];rw [den];push_cast;field_simp
    have d2:(2:ℝ)≤den k:=by exact_mod_cast den_mono (show 1≤k by omega)
    apply (div_le_iff₀ (by linarith:0<K+1)).mpr
    nlinarith only [d2,Kt,mul_nonneg hK.le (sub_nonneg.mpr H),(win' i hi).2]
  have rem : 1/K+∑i∈range (k+1),(term i-b i)=R:=by
    rw [sum_sub_distrib];change 1/K+ (pref term (k+1)-pref b (k+1))=_
    rw [term_pref];dsimp [R,K];ring
  have tr:=prod_transfer (range (k+1)) b term (1/K) (by positivity)
    (fun i hi=>(hb i (by have:=mem_range.mp hi;omega)).le)
    (fun i hi=>(win' i (mem_range.mp hi)).1)
    (fun i hi=>rem ▸ hR.trans (low i (mem_range.mp hi)))
  rw [term_prod,rem] at tr
  change 1/K*(1/K)≤_ at tr
  have pq:=mul_le_mul_of_nonneg_right q (Finset.prod_nonneg (s:=range (k+1)) (f:=b) (fun i hi=>(hb i (by have:=mem_range.mp hi;omega)).le))
  change R/2 * _≤_ at pq
  have Hrec:(den (k+2):ℝ)=K*(K+1):=by dsimp [K];rw [den];push_cast;rfl
  rw [prod_range_succ,Hrec]
  have dsmall:1/(2*(K*(K+1)))≤1/(2*K^2):=by
    apply one_div_le_one_div_of_le (by positivity);nlinarith
  apply dsmall.trans
  have rid:1/(2*K^2)=(1/K*(1/K))/2:=by ring
  rw [rid];nlinarith only [tr,pq]
end DouaiSharp
#print axioms DouaiSharp.window_product
