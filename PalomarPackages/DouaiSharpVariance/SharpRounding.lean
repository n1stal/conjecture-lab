module
public import SharpResidue
public import Vertices
public import Mathlib.LinearAlgebra.AffineSpace.Independent
@[expose] public section
namespace DouaiSharp
open Finset
noncomputable def padded (k i:ℕ) : ℝ := if i≤k then model k i else 0

theorem padded_pref_le {k i:ℕ} (h:i≤k+1) : pref (padded k) i=pref (model k) i := by
  unfold pref; apply sum_congr rfl; intro j hj
  simp [padded, show j≤k by have := mem_range.mp hj;omega]

theorem padded_total {k i:ℕ} (h : k+1 ≤ i) : pref (padded k) i=1 := by
  rw [←model_total k,←padded_pref_le (le_refl (k+1))]
  symm
  apply sum_subset (range_mono h)
  intro j hj hnj
  simp [padded,show ¬j≤k by simp at hnj; omega]

theorem padded_sq_total {d k:ℕ} (h:k≤d) :
    (∑ i∈range (d+1),(padded k i)^2) = (∑ i∈range k,(term i)^2)+1/(den k:ℝ)^2 := by
  rw [←model_square_sum]
  have h1 : (∑ i∈range (k+1),(padded k i)^2) = ∑ i∈range (d+1),(padded k i)^2 := by
    apply sum_subset (range_mono (by omega))
    intro j hj hnj; simp [padded,show ¬j≤k by simp at hnj; omega]
  rw [←h1]; apply sum_congr rfl; intro i hi
  simp [padded,show i≤k by have := mem_range.mp hi; omega]

theorem term_antitone : Antitone term := by
  intro i j h
  have hh : (den i:ℝ)≤den j := by exact_mod_cast den_mono h
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem padded_min_gap {k i:ℕ} (hk:2≤k) (hi:i<k) :
    ((den (k-1):ℝ)-1)/(den k:ℝ) ≤ padded k i - padded k (i+1) := by
  simp only [padded, show i≤k by omega, show i+1≤k by omega, ite_true]
  by_cases h3 : 3≤k
  · exact model_consecutive_gap h3 hi
  · have : k=2 := by omega
    subst k; have ei:i=0 ∨ i=1:=by omega
    rcases ei with rfl|rfl <;> norm_num [model,term,den]

theorem padded_antitone {k i:ℕ} (hk:2≤k) :
    padded k (i+1) ≤ padded k i := by
  by_cases hi:i<k
  · have hpos : (1:ℝ)≤den (k-1) := by exact_mod_cast den_pos (k-1)
    have h := padded_min_gap hk hi
    have H : 0 ≤ ((den (k-1):ℝ)-1)/(den k:ℝ) := by positivity
    linarith
  by_cases he : i=k
  · subst i; simp [padded,model]
  · simp [padded,show ¬i≤k by omega,show ¬i+1≤k by omega]

theorem rounding_gap_tail (K : ℝ) (hk:2≤K) :
    let H:=K*(K+1)
    1/H^2-1/(H+1)^2 < (1/((K+1)*(H+1)))*((K-1)/H) := by
  dsimp
  have hK : 0<K := by linarith
  have hc : 2 ≤ K*(K-1) := by nlinarith [mul_nonneg (show 0≤K-2 by linarith) (show 0≤K+1 by linarith)]
  have he : 0 < K*(K-1)*(K*(K+1)+1)-(2*(K*(K+1))+1) := by
    nlinarith [mul_nonneg (show 0≤K*(K-1)-2 by linarith) (show 0≤K*(K+1) by positivity)]
  field_simp
  nlinarith [mul_pos (show 0<K^2*(K+1)^3*(K*(K+1)+1) by positivity) he]

theorem prefix_failure {d k j:ℕ} (hk:2≤k) (hkd:k≤d) (hj:j<k) (b:ℕ→ℝ)
    (hb : ∀ i≤d, 0≤b i) (hdesc : ∀ i<d, b (i+1)≤b i)
    (htotal : pref b (d+1)=1) (hp : ∀ i<k, b i≤term i)
    (hfail : ((den k:ℝ)+1)*b j ≤ (den k:ℝ)*term j) :
    (∑ i∈range (d+1),(b i)^2) < squareSeries := by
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
  have hcmp : 1/H^2-1/(H+1)^2 < (1/((K+1)*(H+1)))*((K-1)/H) := by simpa only [hrec] using rounding_gap_tail K hk2
  rw [padded_sq_total hkd] at hg
  have := hmul.trans hg
  change _ ≤ (∑ i∈range k,(term i)^2) + 1/H^2 - ∑ i∈range (d+1),(b i)^2 at this
  have hter : (term k)^2 =1/(H+1)^2 := by simp [term,H]
  apply lt_of_lt_of_le _ (prefix_le_series (k+1))
  rw [sum_range_succ (f:=fun i => (term i)^2),hter]
  change 1/((K+1)*(H+1))*((K-1)/H) ≤ _ at this
  linarith


def rounded (k i:ℕ) : ℕ := if i<k then coef k i else if i=k then 1 else 0
theorem rounded_real (k i:ℕ) : (rounded k i:ℝ) = (den k:ℝ)*padded k i := by
  by_cases hi:i<k
  · simp [rounded,padded,model,hi,hi.le,coef_eq k i hi]
  by_cases he:i=k
  · subst i; simp [rounded,padded,model,(Nat.ne_of_gt (den_pos k))]
  · simp [rounded,padded,hi,he,show ¬i≤k by omega]

theorem rounded_sum {k d:ℕ} (h:k≤d) : (∑ i∈range (d+1), rounded k i)=den k := by
  suffices hh : (∑ i∈range (d+1), (rounded k i:ℝ))=(den k:ℝ) by exact_mod_cast hh
  simp_rw [rounded_real]; rw [←mul_sum]
  change (den k:ℝ)*pref (padded k) (d+1)=_
  rw [padded_total (by omega),mul_one]

/-- Every lattice rounding which remains strictly interior must reproduce the
unique barycentric coordinates of the origin after normalization. -/
def RoundingLaw (d:ℕ) (b:ℕ→ℝ) : Prop :=
  ∀ (m:ℕ→ℕ) (H:ℕ), (∑ i∈range (d+1), m i)=H →
    (∀ i≤d, (m i:ℝ)<((H:ℝ)+1)*b i) → ∀ i≤d, (m i:ℝ)=(H:ℝ)*b i

theorem small_largest {d:ℕ} (b:ℕ→ℝ) (hp:∀i≤d,0≤b i)
    (ht:pref b (d+1)=1) (hm:∀i≤d,b i≤1/3) :
    (∑ i∈range (d+1),(b i)^2) < squareSeries := by
  have h : (∑ i∈range (d+1),(b i)^2) ≤ (∑ i∈range (d+1),b i)*(1/3) := by
    rw [sum_mul]; apply sum_le_sum; intro i hi
    have H := Nat.le_of_lt_succ (mem_range.mp hi)
    exact (by nlinarith [mul_nonneg (hp i H) (sub_nonneg.mpr (hm i H))])
  change pref b (d+1)*(1/3) ≥ _ at h
  rw [ht,one_mul] at h
  have hs := prefix_le_series 2
  norm_num [sum_range_succ,term,den] at hs
  linarith

theorem sorted_prefix {d:ℕ} (b:ℕ→ℝ) (ho:∀i<d,b (i+1)≤b i) :
    ∀ i≤d, b i≤b 0 := by
  intro i; induction i with
  | zero=>simp
  | succ i ih=>intro h; exact (ho i (by omega)).trans (ih (by omega))

theorem greedy_or_small {d:ℕ} (hd:1≤d) (b:ℕ→ℝ) (hb:∀i≤d,0<b i)
    (ho:∀i<d,b (i+1)≤b i) (ht:pref b (d+1)=1) (hround:RoundingLaw d b) :
    (∑ i∈range (d+1),(b i)^2)<squareSeries ∨ (∀i≤d,b i=model d i) := by
  by_cases solved : (∑ i∈range (d+1),(b i)^2)<squareSeries
  · exact Or.inl solved
  right
  have hstart : b 0 ≤ term 0 := by
    by_contra! h
    norm_num [term,den] at h
    let m : ℕ→ℕ:= fun i => if i=0 then 1 else 0
    have hr := hround m 1 (by simp [m]) (by
      intro i hi; by_cases eq:i=0
      · subst i; simp [m]; linarith
      · simp [m,eq]; linarith [hb i hi]) 1 hd
    norm_num [m] at hr; linarith [hb 1 hd]
  have next (k:ℕ) (hk:1≤k) (hkd:k≤d) (base:∀i<k,b i≤term i) :
      (∀i≤d, b i = padded k i) ∨ (b k ≤ term k) := by
    by_cases sn : ∃j<k, ((den k:ℝ)+1)*b j ≤ (den k:ℝ)*term j
    · obtain ⟨j,hj,hf⟩:=sn
      by_cases last:k=1
      · subst k
        have eje : j=0 := by omega
        subst j; norm_num [den,term] at hf
        exact False.elim (solved (small_largest b (fun i hi => (hb i hi).le) ht
          (fun i hi => by linarith [sorted_prefix b ho i hi])))
      · exact False.elim (solved (prefix_failure (by omega) hkd hj b (fun i hi => (hb i hi).le) ho ht base hf))
    · push Not at sn
      by_cases large : b k ≤ term k
      · exact Or.inr large
      left
      have hkreal : 0<(den k:ℝ) := by exact_mod_cast den_pos k
      have hr := hround (rounded k) (den k) (rounded_sum hkd) (by
        intro i hi
        by_cases pre:i<k
        · rw [rounded_real]
          simp [padded,model,pre,pre.le]; exact sn i pre
        by_cases eq:i=k
        · subst i
          simp [rounded]
          have hx := (div_lt_iff₀ (show (0:ℝ)<den k+1 by positivity)).mp (lt_of_not_ge large)
          linarith
        · simp [rounded,pre,eq]; exact mul_pos (by positivity) (hb i hi))
      intro i hi
      have H:=hr i hi; rw [rounded_real] at H
      exact (mul_left_cancel₀ hkreal.ne' H).symm
  have base : ∀k, k≤d → ∀i<k, b i ≤ term i := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      intro hk i hi
      by_cases iz : i<k
      · exact ih (by omega) i iz
      have ie:i=k := by omega
      subst i
      by_cases kz:k=0
      · simpa [kz] using hstart
      rcases next k (by omega) (by omega) (ih (by omega)) with eq|small
      · have eo:=eq (k+1) (by omega)
        simp [padded] at eo
        linarith [hb (k+1) (by omega)]
      · exact small
  rcases next d hd (le_refl d) (base d (le_refl d)) with eq|small
  · intro i hi; simpa [padded,hi] using eq i hi
  · have hn := sum_le_sum (s:=range d) (f:=b) (g:=term)
      (fun i hi => base d (le_refl d) i (mem_range.mp hi))
    change pref b d ≤ pref term d at hn
    rw [term_pref] at hn
    rw [pref_succ] at ht
    dsimp [term] at small
    have hdpos : (0:ℝ)<den d := by exact_mod_cast den_pos d
    have hs : 1/((den d:ℝ)+1) < 1/(den d:ℝ) :=
      one_div_lt_one_div_of_lt hdpos (by linarith)
    linarith



/-- The rounding law follows from ordinary affine independence and uniqueness
of the interior lattice point. No bounds on simplex volume or weights. -/
theorem rounding_of_simplex {d n:ℕ} (u:ℕ→Fin n→ℤ) (b:ℕ→ℝ)
    (ht:pref b (d+1)=1) (hbal:∀j,(∑ i∈range (d+1), b i*(u i j:ℝ))=0)
    (haff:AffineIndependent ℝ (fun i:Fin (d+1) => fun j:Fin n => (u i j:ℝ)))
    (hunique:DouaiVariance.StrictUnique (fun i:Fin (d+1) => u i)) :
    RoundingLaw d b := by
  intro m H hm hpos
  let c := fun i => ((H:ℝ)+1)*b i-(m i:ℝ)
  let z := fun j => -(∑ i∈range (d+1), (m i:ℤ)*u i j)
  have he : (∑ i∈range (d+1),(m i:ℝ))=H := by exact_mod_cast hm
  have hc : ∑ i∈range (d+1),c i=1 := by
    simp only [c,sum_sub_distrib,←mul_sum,he]; change ((H:ℝ)+1)*pref b (d+1)-H=1;rw [ht];ring
  have hcz (j:Fin n) : (∑ i∈range (d+1), c i*(u i j:ℝ))=(z j:ℝ) := by
    simp only [c,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum,hbal,mul_zero,zero_sub,z,Int.cast_neg,Int.cast_sum,Int.cast_mul,Int.cast_natCast]
  have hz : z=0 := hunique (fun i => c i) (fun i => sub_pos.mpr (hpos i (by omega)))
    ((Fin.sum_univ_eq_sum_range c (d+1)).trans hc) z (fun j =>
       (Fin.sum_univ_eq_sum_range (fun i => c i*(u i j:ℝ)) (d+1)).trans (hcz j))
  have hg (j:Fin n) : (∑ i∈range (d+1),c i*(u i j:ℝ))=0 := by simp [hcz,hz]
  intro i hi
  let p := fun i:Fin (d+1) => fun j:Fin n => (u i j:ℝ)
  have hb' : (∑ i:Fin (d+1), b i)=1 := (Fin.sum_univ_eq_sum_range b (d+1)).trans ht
  have hmass : (∑ i:Fin (d+1),c i) = ∑ i:Fin (d+1), b i := by
    rw [hb', Fin.sum_univ_eq_sum_range];exact hc
  have hvec : (∑ i:Fin (d+1), c i • p i) = ∑ i:Fin (d+1), b i • p i := by
    funext j
    rw [Finset.sum_apply j univ (fun i:Fin (d+1)=> c i • p i), Finset.sum_apply j univ (fun i:Fin (d+1)=> b i • p i)]
    dsimp [p]
    rw [Fin.sum_univ_eq_sum_range (fun i => c i*(u i j:ℝ)), Fin.sum_univ_eq_sum_range (fun i => b i*(u i j:ℝ)),hg,hbal]
  have hh := haff.eq_of_sum_eq_sum hmass hvec ⟨i,by omega⟩ (mem_univ _)
  change ((H:ℝ)+1)*b i-(m i:ℝ)=b i at hh
  linarith

/-- All canonical simplex circuits contained in a reflexive polar, expressed
directly by integral normals, actual affine independence, primal vertices
and strict separation. No Averkov/product-tail or volume hypothesis. -/
theorem sharp_simplex_from_vertices {d n:ℕ} {V:Type*} (u:ℕ→Fin n→ℤ) (x:V→Fin n→ℤ) (b:ℕ→ℝ)
    (hd:1≤d) (hp:∀i≤d,0<b i) (ho:∀i<d,b (i+1)≤b i)
    (ht:pref b (d+1)=1) (hbal:∀j,(∑ i∈range (d+1),b i*(u i j:ℝ))=0)
    (haff:AffineIndependent ℝ (fun i:Fin (d+1) => fun j:Fin n => (u i j:ℝ)))
    (hw:∀i≤d,∀v,DouaiVariance.dotZ (u i) (x v)≤1)
    (hsep:∀z:Fin n→ℤ,z≠0→∃v,0<DouaiVariance.dotZ z (x v)) :
    penalty (range (d+1)) (residue u) b < squareSeries := by
  classical
  have hu := DouaiVariance.strictUnique_of_vertices (I:=Fin (d+1)) (fun i=>u i) x (fun i=>b i)
    ((Fin.sum_univ_eq_sum_range b (d+1)).trans ht) (fun j =>
     (Fin.sum_univ_eq_sum_range (fun i=>b i*(u i j:ℝ)) (d+1)).trans (hbal j))
    (fun i v=>hw i (by omega) v) hsep
  have hr:=rounding_of_simplex u b ht hbal haff hu
  rcases greedy_or_small hd b hp ho ht hr with small|eq
  · exact lt_of_le_of_lt (penalty_le _ _ (fun i hi=>(hp i (by have := mem_range.mp hi;omega)).le)) small
  have same := penalty_congr (A:=range (d+1)) (residue u) (fun i hi=>eq i (by have:=mem_range.mp hi;omega))
  rw [same]
  have hh j : (∑ i∈range (d+1), model d i*(u i j:ℝ))=0 := by
    rw [← hbal j]; apply sum_congr rfl; intro i hi; rw [←eq i (by have:=mem_range.mp hi;omega)]
  by_cases htwo : 2≤d
  · exact (model_penalty htwo u hh).trans_le (prefix_le_series _)
  have h1:d=1 := by omega
  subst d
  have hres : residue u 0=residue u 1 := funext (fun j => greedy_collision_of_balance (d:=1) (by decide) (fun i=>u i j) (hh j))
  have h := penalty_pair (A:=range 2) (residue u) (model 1) (fun i hi => by
    simp only [model];split <;> first | exact (term_pos _).le | positivity)
    (mem_range.mpr (by decide : 0<2)) (mem_range.mpr (by decide:1<2)) (by decide) hres
  norm_num [sum_range_succ,model,term,den] at h
  have hh := prefix_le_series 1
  norm_num [sum_range_succ,term,den] at hh
  linarith

end DouaiSharp
#print axioms DouaiSharp.prefix_failure

#print axioms DouaiSharp.greedy_or_small
#print axioms DouaiSharp.sharp_simplex_from_vertices
