module
public import SharpSylvester
@[expose] public section
namespace DouaiSharp
open Finset

theorem discrete_abel (δ g:ℕ→ℝ) (d:ℕ) :
 (∑ i∈range (d+1),(δ (i+1)-δ i)*g i)=
 δ (d+1)*g d-δ 0*g 0+∑ i∈range d,δ (i+1)*(g i-g (i+1)) := by
 induction d with
 | zero => simp; ring
 | succ d ih =>
   rw [Finset.sum_range_succ (f:=fun i=>(δ (i+1)-δ i)*g i),ih,
     Finset.sum_range_succ (f:=fun i=>δ (i+1)*(g i-g (i+1)))]
   ring

/-- Quantitative majorization deficit, using the descending property of both sequences. -/
theorem square_gap (d j:ℕ) (b B:ℕ→ℝ) (hj:j<d)
 (ht:pref b (d+1)=pref B (d+1))
 (hmaj:∀i<d,pref b (i+1)≤pref B (i+1))
 (hb:∀i<d,b (i+1)≤b i) (hB:∀i<d,B (i+1)≤B i) :
 (pref B (j+1)-pref b (j+1))*(B j-B (j+1))≤
 (∑ i∈range (d+1),(B i)^2)-(∑ i∈range (d+1),(b i)^2) := by
 let δ:=fun i=>pref B i-pref b i
 let g:=fun i=>B i+b i
 have h0:δ 0=0:=by simp [δ,pref]
 have ht':δ (d+1)=0:=by simp [δ,ht]
 have he (i:ℕ):δ (i+1)-δ i=B i-b i := by
   simp only [δ,pref_succ]
   ring
 have hs : (∑ i∈range (d+1),(B i)^2)-(∑ i∈range (d+1),(b i)^2)=
    ∑ i∈range d,δ (i+1)*(g i-g (i+1)) := by
   calc
     _=∑i∈range (d+1),(δ (i+1)-δ i)*g i := by
       rw [←Finset.sum_sub_distrib]
       apply sum_congr rfl
       intro i hi
       rw [he]
       dsimp [g]
       ring
     _=_ := by rw [discrete_abel,h0,ht']; simp
 rw [hs]
 calc
   _≤δ (j+1)*(g j-g (j+1)) := by
     apply mul_le_mul_of_nonneg_left
     · dsimp [g]; linarith [hb j hj]
     · exact sub_nonneg.mpr (hmaj j hj)
   _≤_ := single_le_sum (s:=range d) (f:=fun i:ℕ=>δ (i+1)*(g i-g (i+1))) (fun i hi=>mul_nonneg
     (sub_nonneg.mpr (hmaj i (mem_range.mp hi)))
     (by dsimp [g]; linarith [hb i (mem_range.mp hi),hB i (mem_range.mp hi)]))
     (mem_range.mpr hj)

theorem model_consecutive_gap {k i:ℕ} (hk:3≤k) (hi:i<k) :
 ((den (k-1):ℝ)-1)/(den k:ℝ)≤model k i-model k (i+1) := by
 let K:ℝ:=den (k-1)
 let H:ℝ:=den k
 have hK:0<K := by dsimp [K]; exact_mod_cast den_pos (k-1)
 have hH:0<H := by dsimp [H]; exact_mod_cast den_pos k
 have hrec:H=K*(K+1) := by
   obtain ⟨m,rfl⟩ : ∃ m,k=m+1 := ⟨k-1,by omega⟩
   simp [H,K,den]
 have hK6:6≤K := by
   have h := den_mono (show 2≤k-1 by omega)
   norm_num [den] at h
   dsimp [K]
   exact_mod_cast h
 have hbase:(K-1)/H≤1/K := by
   rw [div_le_div_iff₀ hH hK,hrec]
   nlinarith
 change (K-1)/H≤_
 by_cases hlast:i+1=k
 · have hprev:i=k-1:=by omega
   subst i
   rw [model,ite_eq_left (by omega : k-1<k),model,ite_eq_right (by omega : ¬k-1+1<k)]
   unfold term
   change (K-1)/H≤1/(K+1)-1/H
   rw [hrec]
   have hK1 : K+1≠0:=by linarith
   field_simp
   ring_nf
   exact le_rfl
 · have hnext:i+1<k:=by omega
   rw [model,ite_eq_left hi,model,ite_eq_left hnext]
   apply le_trans hbase
   by_cases hz:i=0
   · subst i
     calc
       1/K≤1/(6:ℝ):=one_div_le_one_div_of_le (by norm_num) hK6
       _≤_:=by norm_num [term,den]
   · let A:ℝ:=den i
     let B:ℝ:=den (i+1)
     have hA:2≤A:=by
       have hi1 : 1 ≤ i := by omega
       have h:=den_mono hi1
       norm_num [den] at h
       dsimp [A]
       exact_mod_cast h
     have hB:0<B:=by dsimp [B]; exact_mod_cast den_pos (i+1)
     have hBrec:B=A*(A+1):=by simp [A,B,den]
     have hBK:B≤K:=by
       dsimp [B,K]
       exact_mod_cast den_mono (show i+1≤k-1 by omega)
     have h1:1/K≤1/B:=one_div_le_one_div_of_le hB hBK
     have h2:2/B≤1/(A+1):=by
       rw [div_le_div_iff₀ hB (by linarith : 0<A+1),hBrec]
       nlinarith [mul_nonneg (show 0≤A-2 by linarith) (show 0≤A+1 by linarith)]
     have h3:1/(B+1)≤1/B:=one_div_le_one_div_of_le hB (by linarith)
     change 1/K≤1/(A+1)-1/(B+1)
     ring_nf at h1 h2 h3 ⊢
     linarith

end DouaiSharp
#print axioms DouaiSharp.square_gap
#print axioms DouaiSharp.model_consecutive_gap
