module
public import SharpExtremal
public import DimensionalLimit
@[expose] public section
namespace DouaiSharp
open Finset Filter
open scoped Topology
noncomputable def cut (n:ℕ):ℝ:=pref (fun j=>(term j)^2) n-1/(den n:ℝ)^2
theorem cut_succ (n:ℕ):cut (n+1)=cut n+2/(den (n+1):ℝ):=by
  simp only [cut,pref_succ,den,Nat.cast_mul,Nat.cast_add,Nat.cast_one,term]
  have hK:(den n:ℝ)≠0:=by exact_mod_cast (den_pos n).ne'
  have h1:(den n:ℝ)+1≠0:=by positivity
  field_simp
  ring
theorem cut_mono:Monotone cut:=monotone_nat_of_le_succ (fun i=>by rw [cut_succ];exact le_add_of_nonneg_right (by positivity))
theorem finite_rounding_gap (K:ℝ)(hk:2≤K):
 let H:=K*(K+1)
 1/H^2-1/(H+1)^2+1/(H*(H+1))^2≤(1/((K+1)*(H+1)))*((K-1)/H) :=by
  dsimp
  have hK:0<K:=by linarith
  have h1:0<K+1:=by linarith
  have h2:0<K*(K+1)+1:=by positivity
  have hc:2≤K*(K-1):=by nlinarith [mul_nonneg (show 0≤K-2 by linarith) (show 0≤K+1 by linarith)]
  have he:1/(K*(K+1))^2-1/(K*(K+1)+1)^2+1/(K*(K+1)*(K*(K+1)+1))^2=
      2/((K*(K+1))^2*(K*(K+1)+1)):=by field_simp;ring
  rw [he]
  have hmul := mul_nonneg (show 0≤K*(K-1)-2 by linarith) (show 0 ≤ K^2*(K+1)^2*(K*(K+1)+1) by positivity)
  field_simp
  nlinarith only [hc]
theorem prefix_failure_cut {d k j:ℕ} (hk:2≤k) (hkd:k≤d) (hj:j<k) (b:ℕ→ℝ)
    (hb : ∀ i≤d, 0≤b i) (hdesc : ∀ i<d, b (i+1)≤b i)
    (htotal : pref b (d+1)=1) (hp : ∀ i<k, b i≤term i)
    (hfail : ((den k:ℝ)+1)*b j ≤ (den k:ℝ)*term j) :
    (∑ i∈range (d+1),(b i)^2) ≤ cut (k+1) := by
  have hm (i:ℕ) (hi:i≤k) : pref b i≤pref (padded k) i := by
    rw [padded_pref_le (by omega),model_pref hi]
    apply sum_le_sum; intro l hl; exact hp _ (by have := mem_range.mp hl; omega)
  have maj (i:ℕ) (hi:i<d) : pref b (i+1)≤pref (padded k) (i+1) := by
    by_cases h:i+1≤k
    · exact hm _ h
    · rw [padded_total (by omega),←htotal]
      apply sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      intro l hl _; exact hb _ (by have hh:=mem_range.mp hl; omega)
  have diff : term j - b j ≤ pref (padded k) (j+1) - pref b (j+1) := by
    rw [pref_succ, pref_succ]
    have hpp : padded k j=term j := by simp [padded,model,hj,hj.le]
    rw [hpp]; linarith [hm j hj.le]
  let K : ℝ := den (k-1)
  let H : ℝ := den k
  have hk2 : 2≤K := by dsimp [K]; exact_mod_cast den_mono (show 1 ≤ k-1 by omega)
  have hH : 0<H := by dsimp [H]; exact_mod_cast den_pos k
  have hK : 0<K := by linarith
  have hrec : H=K*(K+1) := by
    obtain ⟨m,rfl⟩ : ∃ m,k=m+1 := ⟨k-1,by omega⟩
    simp [H,K,den]
  have htj : 1/(K+1) ≤ term j := term_antitone (show j≤k-1 by omega)
  have defic : 1/((K+1)*(H+1)) ≤ pref (padded k) (j+1) - pref b (j+1) := by
    apply le_trans _ diff
    have ew : 1/((K+1)*(H+1)) = (1/(K+1))/(H+1) := by field_simp
    rw [ew]
    apply (div_le_iff₀ (by linarith)).mpr
    change (H+1)*b j ≤ H*term j at hfail
    nlinarith
  have hg := square_gap d j b (padded k) (by omega) (by rw [htotal,padded_total (by omega)])
    maj hdesc (fun i _ => padded_antitone hk)
  have hmul := mul_le_mul defic (padded_min_gap hk hj)
    (show 0≤(K-1)/H by apply div_nonneg <;> linarith)
    (show 0≤pref (padded k) (j+1)-pref b (j+1) by linarith [maj j (by omega)])
  have hcmp : 1/H^2-1/(H+1)^2+1/(H*(H+1))^2 ≤ (1/((K+1)*(H+1)))*((K-1)/H) := by simpa only [hrec] using finite_rounding_gap K hk2
  rw [padded_sq_total hkd] at hg
  have ht:=hmul.trans hg
  change _ ≤ (∑ i∈range k,(term i)^2) + 1/H^2 - ∑ i∈range (d+1),(b i)^2 at ht
  change 1/((K+1)*(H+1))*((K-1)/H) ≤ _ at ht
  unfold cut
  rw [pref_succ,den]
  push_cast
  change _ ≤ (∑ i∈range k,(term i)^2)+(1/(H+1))^2-1/(H*(H+1))^2
  rw [div_pow,one_pow]
  linarith

end DouaiSharp
#print axioms DouaiSharp.prefix_failure_cut
