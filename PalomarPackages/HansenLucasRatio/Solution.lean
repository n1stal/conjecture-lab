module
public import HLInfinite

@[expose] public section
namespace HL
open scoped BigOperators

lemma norm7 (x : Fin 7 → ℝ) :
    normSq x = x 0^2+x 1^2+x 2^2+x 3^2+x 4^2+x 5^2+x 6^2 := by
  simp [normSq, Fin.sum_univ_succ]
  ring

lemma Q3 (x : Fin 7 → ℝ) :
    Qform 3 x = (x 0+x 1)^2+(x 0+x 2)^2+(x 1+x 2)^2+(x 2+x 3)^2+
      (x 3+x 4)^2+(x 4+x 5)^2+(x 5+x 6)^2 := by
  simp [Qform, kiteEdge, Fin.sum_univ_succ]
  ring

lemma L3 (x : Fin 7 → ℝ) :
    Lform 3 x = (x 0-x 1)^2+(x 0-x 2)^2+(x 1-x 2)^2+(x 2-x 3)^2+
      (x 3-x 4)^2+(x 4-x 5)^2+(x 5-x 6)^2 := by
  simp [Lform, kiteEdge, Fin.sum_univ_succ]
  ring

lemma Q4 (x : Fin 7 → ℝ) :
    Qform 4 x = (x 0+x 1)^2+(x 0+x 2)^2+(x 0+x 3)^2+(x 1+x 2)^2+
      (x 1+x 3)^2+(x 2+x 3)^2+(x 3+x 4)^2+(x 4+x 5)^2+(x 5+x 6)^2 := by
  simp [Qform, kiteEdge, Fin.sum_univ_succ]
  ring

lemma L4 (x : Fin 7 → ℝ) :
    Lform 4 x = (x 0-x 1)^2+(x 0-x 2)^2+(x 0-x 3)^2+(x 1-x 2)^2+
      (x 1-x 3)^2+(x 2-x 3)^2+(x 3-x 4)^2+(x 4-x 5)^2+(x 5-x 6)^2 := by
  simp [Lform, kiteEdge, Fin.sum_univ_succ]
  ring

lemma sum7 (x : Fin 7 → ℝ) :
    (∑ i, x i) = x 0+x 1+x 2+x 3+x 4+x 5+x 6 := by
  simp [Fin.sum_univ_succ]
  ring

lemma Q3_bound (x : Fin 7 → ℝ) : Qform 3 x ≤ (467/100:ℝ)*normSq x := by
  apply sub_nonneg.mp
  rw [Q3, norm7]
  calc
    _ = ((267:ℝ)/100)*(((1:ℝ))*x 0 + ((-100:ℝ)/267)*x 1 + ((-100:ℝ)/267)*x 2)^2+
      ((61289:ℝ)/26700)*(((1:ℝ))*x 1 + ((-100:ℝ)/167)*x 2)^2+
      ((7889:ℝ)/16700)*(((1:ℝ))*x 2 + ((-16700:ℝ)/7889)*x 3)^2+
      ((436363:ℝ)/788900)*(((1:ℝ))*x 3 + ((-788900:ℝ)/436363)*x 4)^2+
      ((37618921:ℝ)/43636300)*(((1:ℝ))*x 4 + ((-43636300:ℝ)/37618921)*x 5)^2+
      ((5680621907:ℝ)/3761892100)*(((1:ℝ))*x 5 + ((-3761892100:ℝ)/5680621907)*x 6)^2+
      ((1708599029869:ℝ)/568062190700)*(((1:ℝ))*x 6)^2 := by ring
    _ ≥ 0 := by positivity

lemma L3_bound (x : Fin 7 → ℝ) (h : (∑ i, x i) = 0) :
    (224/1000:ℝ)*normSq x ≤ Lform 3 x := by
  rw [sum7] at h
  have h6 : x 6 = -(x 0+x 1+x 2+x 3+x 4+x 5) := by linarith
  apply sub_nonneg.mp
  rw [L3, norm7, h6]
  calc
    _ = ((319:ℝ)/125)*(((1:ℝ))*x 0 + ((-28:ℝ)/319)*x 1 + ((-28:ℝ)/319)*x 2 + ((97:ℝ)/319)*x 3 + ((97:ℝ)/319)*x 4 + ((222:ℝ)/319)*x 5)^2+
      ((100977:ℝ)/39875)*(((1:ℝ))*x 1 + ((-28:ℝ)/291)*x 2 + ((1:ℝ)/3)*x 3 + ((1:ℝ)/3)*x 4 + ((74:ℝ)/97)*x 5)^2+
      ((127636:ℝ)/36375)*(((1:ℝ))*x 2 + ((-679:ℝ)/31909)*x 3 + ((33659:ℝ)/127636)*x 4 + ((38517:ℝ)/63818)*x 5)^2+
      ((1621837:ℝ)/797725)*(((1:ℝ))*x 3 + ((-2878363:ℝ)/8109185)*x 4 + ((2541012:ℝ)/8109185)*x 5)^2+
      ((6221765561:ℝ)/4054592500)*(((1:ℝ))*x 4 + ((-30946702:ℝ)/64141913)*x 5)^2+
      ((57988217:ℝ)/8017739125)*(((1:ℝ))*x 5)^2 := by ring
    _ ≥ 0 := by positivity

def qWitness : Fin 7 → ℝ := ![100,100,100,139,34,8,1]
def lWitness : Fin 7 → ℝ := ![100,100,100,70,-39,-137,-194]

lemma qWitness_norm : 0 < normSq qWitness := by norm_num [norm7, qWitness]
lemma lWitness_norm : 0 < normSq lWitness := by norm_num [norm7, lWitness]
lemma lWitness_sum : (∑ i, lWitness i) = 0 := by norm_num [sum7, lWitness]
lemma qWitness_bound : (639/100:ℝ) ≤ Qform 4 qWitness / normSq qWitness := by
  norm_num [Q4, norm7, qWitness]
lemma lWitness_bound : Lform 4 lWitness / normSq lWitness ≤ (296/1000:ℝ) := by
  norm_num [L4, norm7, lWitness]

lemma L4_pos (x : Fin 7 → ℝ) (h : (∑ i, x i) = 0) :
    (1/10:ℝ)*normSq x ≤ Lform 4 x := by
  rw [sum7] at h
  have h6 : x 6 = -(x 0+x 1+x 2+x 3+x 4+x 5) := by linarith
  apply sub_nonneg.mp
  rw [L4, norm7, h6]
  calc
    _ = ((19:ℝ)/5)*(((1:ℝ))*x 0 + ((-1:ℝ)/38)*x 1 + ((-1:ℝ)/38)*x 2 + ((-1:ℝ)/38)*x 3 + ((9:ℝ)/38)*x 4 + ((1:ℝ)/2)*x 5)^2+
      ((1443:ℝ)/380)*(((1:ℝ))*x 1 + ((-1:ℝ)/37)*x 2 + ((-1:ℝ)/37)*x 3 + ((9:ℝ)/37)*x 4 + ((19:ℝ)/37)*x 5)^2+
      ((702:ℝ)/185)*(((1:ℝ))*x 2 + ((-1:ℝ)/36)*x 3 + ((1:ℝ)/4)*x 4 + ((19:ℝ)/36)*x 5)^2+
      ((115:ℝ)/24)*(((1:ℝ))*x 3 + ((-3:ℝ)/575)*x 4 + ((247:ℝ)/575)*x 5)^2+
      ((6109:ℝ)/2875)*(((1:ℝ))*x 4 + ((-2957:ℝ)/12218)*x 5)^2+
      ((95669:ℝ)/122180)*(((1:ℝ))*x 5)^2 := by ring
    _ ≥ 0 := by positivity

lemma qr_nonempty (k : ℕ) : (QRatios 7 k).Nonempty :=
  ⟨_, qWitness, qWitness_norm, rfl⟩

lemma lr_nonempty (k : ℕ) : (LRatios 7 k).Nonempty :=
  ⟨_, lWitness, lWitness_norm, lWitness_sum, rfl⟩

lemma Q4_bound (x : Fin 7 → ℝ) : Qform 4 x ≤ 8 * normSq x := by
  rw [Q4, norm7]
  nlinarith [sq_nonneg (x 0-x 1),sq_nonneg (x 0-x 2),sq_nonneg (x 0-x 3),
    sq_nonneg (x 1-x 2),sq_nonneg (x 1-x 3),sq_nonneg (x 2-x 3),
    sq_nonneg (x 3-x 4),sq_nonneg (x 4-x 5),sq_nonneg (x 5-x 6),
    sq_nonneg (x 0),sq_nonneg (x 1),sq_nonneg (x 2),sq_nonneg (x 4),
    sq_nonneg (x 5),sq_nonneg (x 6)]

lemma q3_upper : qIndex 7 3 ≤ 467/100 := by
  apply csSup_le (qr_nonempty 3)
  rintro r ⟨x,hx,rfl⟩
  exact (div_le_iff₀ hx).2 (Q3_bound x)

lemma l3_lower : 224/1000 ≤ algebraicConnectivity 7 3 := by
  apply le_csInf (lr_nonempty 3)
  rintro r ⟨x,hx,hs,rfl⟩
  exact (le_div_iff₀ hx).2 (L3_bound x hs)

lemma l4_lower : 1/10 ≤ algebraicConnectivity 7 4 := by
  apply le_csInf (lr_nonempty 4)
  rintro r ⟨x,hx,hs,rfl⟩
  exact (le_div_iff₀ hx).2 (L4_pos x hs)

lemma q4_lower : 639/100 ≤ qIndex 7 4 := by
  apply qWitness_bound.trans
  apply le_csSup
  · refine ⟨8, ?_⟩
    rintro r ⟨x,hx,rfl⟩
    exact (div_le_iff₀ hx).2 (Q4_bound x)
  · exact ⟨qWitness,qWitness_norm,rfl⟩

lemma l4_upper : algebraicConnectivity 7 4 ≤ 296/1000 := by
  apply le_trans _ lWitness_bound
  apply csInf_le
  · refine ⟨1/10,?_⟩
    rintro r ⟨x,hx,hs,rfl⟩
    exact (le_div_iff₀ hx).2 (L4_pos x hs)
  · exact ⟨lWitness,lWitness_norm,lWitness_sum,rfl⟩

/-- A strict disproof of the maximizer claimed in the last sentence of
Hansen–Lucas Conjecture 25. -/
theorem conjecture25_ratio_counterexample :
    ∃ n k : ℕ, 6 ≤ n ∧ 2 ≤ k ∧ k < n ∧
      0 < algebraicConnectivity n (n/3+1) ∧ 0 < algebraicConnectivity n k ∧
      qIndex n (n/3+1) / algebraicConnectivity n (n/3+1) <
        qIndex n k / algebraicConnectivity n k := by
  refine ⟨7,4,by decide,by decide,by decide,?_,?_,?_⟩
  · exact lt_of_lt_of_le (by norm_num) l3_lower
  · exact lt_of_lt_of_le (by norm_num) l4_lower
  · change qIndex 7 3 / algebraicConnectivity 7 3 <
      qIndex 7 4 / algebraicConnectivity 7 4
    have h3 : 0 < algebraicConnectivity 7 3 := lt_of_lt_of_le (by norm_num) l3_lower
    have h4 : 0 < algebraicConnectivity 7 4 := lt_of_lt_of_le (by norm_num) l4_lower
    have hupper : qIndex 7 3 / algebraicConnectivity 7 3 ≤ (467/100:ℝ)/(224/1000) := by
      apply (div_le_iff₀ h3).2
      calc
        _ ≤ 467/100 := q3_upper
        _ = ((467/100:ℝ)/(224/1000))*(224/1000) := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left l3_lower (by norm_num)
    have hlower : (639/100:ℝ)/(296/1000) ≤ qIndex 7 4 / algebraicConnectivity 7 4 := by
      apply (le_div_iff₀ h4).2
      calc
        _ ≤ ((639/100:ℝ)/(296/1000))*(296/1000) := mul_le_mul_of_nonneg_left l4_upper (by norm_num)
        _ = 639/100 := by norm_num
        _ ≤ _ := q4_lower
    exact hupper.trans_lt (lt_of_lt_of_le (by norm_num) hlower)
#print axioms conjecture25_ratio_counterexample
end HL
