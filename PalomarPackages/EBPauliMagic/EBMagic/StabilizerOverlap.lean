module

public import EBMagic.StabilizerGroup
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section


/-! Exact dyadic overlaps and Gaussian-integer off-diagonal moments of
 every actual seven-qubit pure stabilizer projector. -/
namespace EBMagic
open scoped BigOperators Matrix
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false

noncomputable local instance (L : AddSubgroup StabLabels) : Fintype L := Fintype.ofFinite L

def stabX (H:SignedPauliGroup) : H.labels →+ G where
  toFun a := a.val.1
  map_zero' := rfl
  map_add' _ _ := rfl

def stabZ (H:SignedPauliGroup) : H.labels →+ G where
  toFun a := a.val.2
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable def stabAxis (H:SignedPauliGroup) (f:H.labels→+G) : Finset H.labels :=
  Finset.univ.filter (fun a=>f a=0)

/-- Lagrange in the actual label group, whose cardinal is 2^7. -/
lemma stab_axis_dyadic (H:SignedPauliGroup) (f:H.labels→+G) :
    ∃ r:ℕ,(stabAxis H f).card=2^r := by
  classical
  let e : ↥(stabAxis H f) ≃ ↥f.ker :=
    { toFun := fun a=>⟨a.val,by simpa [stabAxis] using a.property⟩
      invFun := fun a=>⟨a.val,by
        have ha:f a.val=0 := a.property
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }
  have hc : Nat.card f.ker ∣ (128:ℕ) := by
    rw [←H.card_labels]
    exact AddSubgroup.card_addSubgroup_dvd_card f.ker
  have hc' : Nat.card f.ker ∣ 2^7 := by simpa using hc
  obtain ⟨r,_,hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hc'
  refine ⟨r,?_⟩
  calc
    (stabAxis H f).card = Fintype.card ↥(stabAxis H f) := (Fintype.card_coe _).symm
    _ = Nat.card ↥(stabAxis H f) := Nat.card_eq_fintype_card.symm
    _ = Nat.card f.ker := Nat.card_congr e
    _ = 2^r := hr

lemma stab_op_act (H:SignedPauliGroup) (a:H.labels) (s:StabKet) (i:G) :
    (H.op a).mulVec s i = H.phase a * (ch a.val.2 (i+a.val.1):ℂ)*s (i+a.val.1) := by
  classical
  have he (j:G):i=j+a.val.1 ↔ j=i+a.val.1 := by
    constructor <;> intro h
    · rw [h,add_cancel_two]
    · rw [h,add_cancel_two]
  change (∑ j:G,H.op a i j*s j)=_
  simp only [SignedPauliGroup.op,stabPhased,stabRaw,Matrix.smul_apply,smul_eq_mul,he]
  simp_rw [mul_ite,mul_zero,ite_mul,zero_mul]
  rw [Finset.sum_eq_single (i+a.val.1)]
  · simp
  · intro j _ hj; simp [hj]
  · simp

lemma stab_phase_of_fix_z (H:SignedPauliGroup) (s:StabKet)
    (hs:∀ a:H.labels,(H.op a).mulVec s=s)
    (h0:s 0≠0) (a:H.labels) (hx:stabX H a=0) : H.phase a=1 := by
  have h := congrFun (hs a) 0
  rw [stab_op_act] at h
  change a.val.1=0 at hx
  simp [hx] at h
  apply mul_right_cancel₀ h0
  simpa using h

lemma stab_phase_of_fix_x (H:SignedPauliGroup) (s:StabKet)
    (hs:∀ a:H.labels,(H.op a).mulVec s=s)
    (h0:(∑ i:G,s i)≠0) (a:H.labels) (hz:stabZ H a=0) : H.phase a=1 := by
  classical
  change a.val.2=0 at hz
  have h:∀i:G,H.phase a*s (i+a.val.1)=s i:=by
    intro i
    have hh:=congrFun (hs a) i
    rw [stab_op_act] at hh
    simpa [hz] using hh
  have hh : (∑ i:G,H.phase a*s (i+a.val.1))=∑ i:G,s i := Finset.sum_congr rfl (fun i _=>h i)
  have hs' : (∑ i:G,s (i+a.val.1))=∑ i:G,s i := Equiv.sum_comp (Equiv.addRight a.val.1) s
  rw [←Finset.mul_sum,hs'] at hh
  apply mul_right_cancel₀ h0
  simpa using hh

lemma stab_axis_sum_one (H:SignedPauliGroup) (f:H.labels→+G)
    (h:∀a:H.labels,f a=0→H.phase a=1) :
    (∑ a:H.labels, if f a=0 then H.phase a else 0) =
      ((stabAxis H f).card:ℂ) := by
  classical
  rw [←Finset.sum_filter]
  change (∑ a∈stabAxis H f,H.phase a)=_
  have hh : ∀ a∈stabAxis H f,H.phase a=1 := by
    intro a ha
    exact h a (by simpa [stabAxis] using ha)
  rw [Finset.sum_congr rfl hh]
  simp

lemma stab_avg_zero (H:SignedPauliGroup) :
    H.average 0 0 = (1/128:ℂ)*∑ a:H.labels, if stabX H a=0 then H.phase a else 0 := by
  classical
  simp only [SignedPauliGroup.average,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change H.phase a * (if (0:G)=0+a.val.1 then (ch a.val.2 0:ℂ) else 0) = if a.val.1=0 then H.phase a else 0
  by_cases hh:a.val.1=0 <;> simp [hh,eq_comm]

lemma stab_a_quantized (H:SignedPauliGroup) (s:StabKet)
    (hn:∑ i:G,Complex.normSq (s i)=1)
    (hs:∀ a:H.labels,(H.op a).mulVec s=s) :
    Complex.normSq (s 0)=0 ∨ ∃ r:ℕ,Complex.normSq (s 0)=2^r/128 := by
  by_cases h0:s 0=0
  · left; simp [h0]
  · right
    obtain ⟨r,hr⟩:=stab_axis_dyadic H (stabX H)
    refine ⟨r,?_⟩
    have h:=congrArg (fun M:StabMat=>M 0 0) (stab_average_pure H s hn hs)
    change H.average 0 0 = s 0*star (s 0) at h
    rw [stab_avg_zero,stab_axis_sum_one H (stabX H) (stab_phase_of_fix_z H s hs h0),
      hr,show s 0*star (s 0)=(Complex.normSq (s 0):ℂ) from Complex.mul_conj (s 0)] at h
    have hh:=congrArg Complex.re h
    simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,Complex.ofReal_re,Complex.ofReal_im] at hh
    norm_num at hh
    push_cast at hh
    linarith

lemma stab_op_sum (H:SignedPauliGroup) (a:H.labels) :
    (∑ i:G,∑ j:G,H.op a i j) =
      if stabZ H a=0 then (128:ℂ)*H.phase a else 0 := by
  classical
  have h (i:G):(∑ j:G,H.op a i j)=
      H.phase a*(ch a.val.2 (i+a.val.1):ℂ) := by
    have hh:=stab_op_act H a (fun _=>1) i
    simpa [Matrix.mulVec,dotProduct] using hh
  simp_rw [h]
  rw [←Finset.mul_sum]
  have hp := Equiv.sum_comp (Equiv.addRight a.val.1) (fun i:G=>(ch a.val.2 i:ℂ))
  change (∑ i:G,(ch a.val.2 (i+a.val.1):ℂ))=∑ i:G,(ch a.val.2 i:ℂ) at hp
  rw [hp,stab_chC_sum]
  change _ = if a.val.2=0 then _ else _
  split <;> simp [mul_comm]

lemma stab_avg_sum (H:SignedPauliGroup) :
    (∑ i:G,∑ j:G,H.average i j) =
      (1/128:ℂ)*∑ a:H.labels,∑ i:G,∑ j:G,H.op a i j := by
  classical
  simp only [SignedPauliGroup.average,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  simp_rw [←Finset.mul_sum]
  congr 1
  calc
    (∑ i:G,∑ j:G,∑ a:H.labels,H.op a i j) = ∑ i:G,∑ a:H.labels,∑ j:G,H.op a i j := by
      apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]
    _ = _ := by rw [Finset.sum_comm]

lemma stab_pure_sum (s:StabKet) :
    (∑ i:G,∑ j:G,stabPure s i j) =
      (Complex.normSq (∑ i:G,s i):ℂ) := by
  simp only [stabPure]
  simp_rw [←Finset.mul_sum]
  rw [←Finset.sum_mul]
  have h:(∑ j:G,star (s j))=star (∑ j:G,s j):=by simp
  rw [h]
  exact Complex.mul_conj _

lemma stab_b_unscaled (H:SignedPauliGroup) (s:StabKet)
    (hn:∑ i:G,Complex.normSq (s i)=1)
    (hs:∀ a:H.labels,(H.op a).mulVec s=s) :
    Complex.normSq (∑ i:G,s i)=0 ∨ ∃ r:ℕ,Complex.normSq (∑ i:G,s i)=2^r := by
  by_cases h0:(∑ i:G,s i)=0
  · left; simp [h0]
  · right
    obtain ⟨r,hr⟩:=stab_axis_dyadic H (stabZ H)
    refine ⟨r,?_⟩
    have h:=congrArg (fun M:StabMat=>∑ i:G,∑ j:G,M i j) (stab_average_pure H s hn hs)
    change (∑ i:G,∑ j:G,H.average i j)=(∑ i:G,∑ j:G,stabPure s i j) at h
    rw [stab_avg_sum,stab_pure_sum] at h
    simp_rw [stab_op_sum] at h
    have hh (a:H.labels):(if stabZ H a=0 then (128:ℂ)*H.phase a else 0)=
        (128:ℂ)*(if stabZ H a=0 then H.phase a else 0):=by split <;> simp_all
    simp_rw [hh,←Finset.mul_sum] at h
    rw [stab_axis_sum_one H (stabZ H) (stab_phase_of_fix_x H s hs h0),hr] at h
    have h1:(1/128:ℂ)*128=1:=by norm_num
    rw [←mul_assoc,h1,one_mul] at h
    exact_mod_cast h.symm

/-- Every signed raw Pauli entry is a Gaussian integer, with zero included. -/
lemma stab_entry_gauss (H:SignedPauliGroup) (a:H.labels) (i j:G) :
    ∃ m n:ℤ,(H.op a i j).re=(m:ℝ) ∧ (H.op a i j).im=(n:ℝ) := by
  classical
  by_cases h:i=j+a.val.1
  · have he : H.op a i j = H.phase a*(ch a.val.2 j:ℂ) := by
      simp [SignedPauliGroup.op,stabPhased,stabRaw,Matrix.smul_apply,smul_eq_mul,h]
    rcases H.phase_cases a with hp|hp|hp|hp <;>
      rcases ch_sign a.val.2 j with hc|hc <;> rw [he,hp,hc]
    · exact ⟨1,0,by norm_num,by norm_num⟩
    · exact ⟨-1,0,by norm_num,by norm_num⟩
    · exact ⟨-1,0,by norm_num,by norm_num⟩
    · exact ⟨1,0,by norm_num,by norm_num⟩
    · exact ⟨0,1,by norm_num,by norm_num⟩
    · exact ⟨0,-1,by norm_num,by norm_num⟩
    · exact ⟨0,-1,by norm_num,by norm_num⟩
    · exact ⟨0,1,by norm_num,by norm_num⟩
  · have he : H.op a i j=0 := by
      simp [SignedPauliGroup.op,stabPhased,stabRaw,Matrix.smul_apply,h]
    rw [he]
    exact ⟨0,0,by norm_num,by norm_num⟩

lemma stab_cross_sum (s:StabKet) : ∑ j:G,stabPure s 0 j =
    s 0*star (∑ j:G,s j) := by
  simp [stabPure,←Finset.mul_sum]

lemma stab_avg_cross (H:SignedPauliGroup) :
    (∑ j:G,H.average 0 j) =
      (1/128:ℂ)*∑ a:H.labels,∑ j:G,H.op a 0 j := by
  classical
  simp only [SignedPauliGroup.average,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  rw [←Finset.mul_sum,Finset.sum_comm]

lemma stab_cross_quantized (H:SignedPauliGroup) (s:StabKet)
    (hn:∑ i:G,Complex.normSq (s i)=1)
    (hs:∀ a:H.labels,(H.op a).mulVec s=s) :
    ∃ m n:ℤ,(s 0*star (∑ j:G,s j)).re=(m:ℝ)/128 ∧
      (s 0*star (∑ j:G,s j)).im=(n:ℝ)/128 := by
  classical
  have h:=congrArg (fun M:StabMat=>∑ j:G,M 0 j) (stab_average_pure H s hn hs)
  change (∑ j:G,H.average 0 j)=(∑ j:G,stabPure s 0 j) at h
  rw [stab_avg_cross,stab_cross_sum] at h
  have hg:∀ a:H.labels,∀j:G,∃m n:ℤ,(H.op a 0 j).re=(m:ℝ) ∧ (H.op a 0 j).im=(n:ℝ) :=
    fun a j=>stab_entry_gauss H a 0 j
  choose m n hm hni using hg
  refine ⟨∑ a:H.labels,∑ j:G,m a j, ∑ a:H.labels,∑ j:G,n a j, ?_, ?_⟩
  · have h0:((1/128:ℂ).re)=1/128:=by norm_num
    have h1:((1/128:ℂ).im)=0:=by norm_num
    rw [←h,Complex.mul_re,h0,h1,zero_mul,sub_zero]
    simp only [Complex.re_sum,hm]
    push_cast <;> ring
  · have h0:((1/128:ℂ).re)=1/128:=by norm_num
    have h1:((1/128:ℂ).im)=0:=by norm_num
    rw [←h,Complex.mul_im,h0,h1,zero_mul,add_zero]
    simp only [Complex.im_sum,hni]
    push_cast <;> ring

#print axioms stab_a_quantized
#print axioms stab_b_unscaled
#print axioms stab_cross_quantized
end EBMagic
