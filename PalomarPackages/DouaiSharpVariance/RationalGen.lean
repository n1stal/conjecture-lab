module
public import FanPolynomial

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Polynomial Classical
variable {D:Type*} [Fintype D] [DecidableEq D]

noncomputable def rayDen (P:ReflexiveHV D) (G:MatrixFan D) (r:↥(allRays G)) : ℤ[X] :=
  1-X^(P.height r.val)

noncomputable def fanDen (P:ReflexiveHV D) (G:MatrixFan D) : ℤ[X] :=
  ∏ r:↥(allRays G),rayDen P G r

noncomputable def rayNum (P:ReflexiveHV D) (G:MatrixFan D)
    (f:Finset (LV D)) (r:↥(allRays G)) : ℤ[X] :=
  if r.val∈f then X^(P.height r.val) else rayDen P G r

noncomputable def fanNum (P:ReflexiveHV D) (G:MatrixFan D) : ℤ[X] :=
  ∑ f∈smoothFaces G,∏ r:↥(allRays G),rayNum P G f r

theorem rayFactor_of_notmem (P:ReflexiveHV D) (G:MatrixFan D) (k:ℕ)
    (f:Finset (LV D)) (r:↥(allRays G)) (hr:r.val∉f) :
    rayFactor P G k f r=1 := by
  unfold rayFactor
  rw [sum_eq_single (0:Fin (k+1))]
  · simp [hr]
  · intro j _ hj
    have hp:0<(j:ℕ) := Nat.pos_of_ne_zero (fun h=>hj (Fin.ext h))
    simp [hp,hr]
  · simp

theorem rayFactor_of_mem (P:ReflexiveHV D) (G:MatrixFan D) (k:ℕ)
    (f:Finset (LV D)) (r:↥(allRays G)) (hr:r.val∈f) :
    rayFactor P G k f r=
      X^(P.height r.val) * ∑ j∈range k,(X^(P.height r.val):ℤ[X])^j := by
  unfold rayFactor
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,lt_self_iff_false,hr,iff_true,ite_false,zero_add]
  have h:∀ j:Fin k,0<(j.succ:ℕ) := fun j=>Nat.succ_pos _
  simp_rw [ite_eq_left (h _)]
  rw [←Fin.sum_univ_eq_sum_range,mul_sum]
  apply sum_congr rfl
  intro j _
  change (X:ℤ[X])^((j.val+1)*P.height r.val)=X^(P.height r.val)*(X^(P.height r.val))^j.val
  rw [Nat.add_mul,Nat.one_mul,pow_add,←pow_mul]
  ring

theorem rayFactor_cancel (P:ReflexiveHV D) (G:MatrixFan D) (k:ℕ)
    (f:Finset (LV D)) (r:↥(allRays G)) :
    rayDen P G r * rayFactor P G k f r =
      rayNum P G f r - if r.val∈f then X^((k+1)*P.height r.val) else 0 := by
  by_cases hr:r.val∈f
  · rw [rayFactor_of_mem P G k f r hr]
    simp only [rayNum,hr,ite_true,rayDen]
    have he := geom_sum_mul_neg (X^(P.height r.val):ℤ[X]) k
    calc
      _=X^(P.height r.val)*((∑ j∈range k,(X^(P.height r.val):ℤ[X])^j)*(1-X^(P.height r.val))) := by ring
      _=X^(P.height r.val)*(1-(X^(P.height r.val):ℤ[X])^k) := by rw [he]
      _= _ := by
        rw [mul_sub,mul_one,←pow_mul,←pow_add]
        congr 2
        ring
  · rw [rayFactor_of_notmem P G k f r hr]
    simp [rayNum,hr]

theorem poly_congr_prod {ι:Type*} (s:Finset ι) (a b:ι→ℤ[X]) (d:ℤ[X])
    (h:∀ i∈s,d∣a i-b i) : d∣(∏ i∈s,a i)-(∏ i∈s,b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    have h₁ := h i (mem_insert_self _ _)
    have h₂ := ih (fun j hj=>h j (mem_insert_of_mem hj))
    have he : a i*(∏ j∈s,a j)-b i*(∏ j∈s,b j)
      =(a i-b i)*(∏ j∈s,a j)+b i*((∏ j∈s,a j)-(∏ j∈s,b j)) := by ring
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_right h₂ _)

theorem poly_congr_sum {ι:Type*} (s:Finset ι) (a b:ι→ℤ[X]) (d:ℤ[X])
    (h:∀ i∈s,d∣a i-b i) : d∣(∑ i∈s,a i)-(∑ i∈s,b i) := by
  classical
  rw [←sum_sub_distrib]
  exact Finset.dvd_sum h

/-- Clearing all common geometric denominators is exact modulo
X^(k+1) for the truncation at degree k. -/
theorem fan_clear_truncation (P:ReflexiveHV D) (G:MatrixFan D) (k:ℕ) :
    (X:ℤ[X])^(k+1)∣fanDen P G*fanPolynomial P G k-fanNum P G := by
  classical
  unfold fanDen fanPolynomial fanNum
  rw [mul_sum]
  apply poly_congr_sum
  intro f _
  rw [←prod_mul_distrib]
  apply poly_congr_prod
  intro r _
  rw [rayFactor_cancel]
  by_cases hr:r.val∈f
  · simp only [hr,ite_true]
    have hp:=P.ray_height_pos G r
    have hle:k+1≤(k+1)*P.height r.val := Nat.le_mul_of_pos_right _ hp
    obtain ⟨j,hj⟩:=Nat.exists_eq_add_of_le hle
    refine ⟨-X^j,?_⟩
    rw [hj,pow_add]
    ring
  · simp [hr]

theorem coeff_eq_of_Xpow_dvd_sub {a b:ℤ[X]} (k j:ℕ)
    (h:j≤k) (hd:(X:ℤ[X])^(k+1)∣a-b) :
    a.coeff j=b.coeff j := by
  obtain ⟨c,hc⟩:=hd
  have hh:=congrArg (fun p:ℤ[X]=>p.coeff j) hc
  rw [coeff_sub,coeff_X_pow_mul',ite_eq_right (by omega : ¬k+1≤j)] at hh
  exact sub_eq_zero.mp hh

theorem fanNum_coeff (P:ReflexiveHV D) (G:MatrixFan D) (k:ℕ) :
    (fanNum P G).coeff k=(fanDen P G*fanPolynomial P G k).coeff k :=
  (coeff_eq_of_Xpow_dvd_sub k k le_rfl (fan_clear_truncation P G k)).symm

#print axioms fan_clear_truncation
#print axioms fanNum_coeff
end DouaiBarycentric


