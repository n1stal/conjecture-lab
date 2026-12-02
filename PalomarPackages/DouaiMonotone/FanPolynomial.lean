module
public import Count

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset Polynomial
variable {D:Type*} [Fintype D] [DecidableEq D]
open Classical

noncomputable def smoothFaces (G:MatrixFan D) : Finset (Finset (LV D)) :=
  G.cones.biUnion (fun A=>(rays A).powerset)

theorem mem_smoothFaces (G:MatrixFan D) (f:Finset (LV D)) :
    f∈smoothFaces G↔∃ A∈G.cones,f⊆rays A := by
  classical
  simp [smoothFaces]

theorem mem_smoothFaces_sub (G:MatrixFan D) {f:Finset (LV D)} (hf:f∈smoothFaces G) :
    f⊆allRays G := by
  classical
  obtain ⟨A,hA,hs⟩:=(mem_smoothFaces G f).mp hf
  exact fun r hr=>mem_biUnion.mpr ⟨A,hA,hs hr⟩

noncomputable def rayFactor (P:ReflexiveHV D) (G:MatrixFan D) (k:ℕ)
    (f:Finset (LV D)) (r:↥(allRays G)) : ℤ[X] :=
  ∑ j : Fin (k+1),if (0<(j:ℕ) ↔ r.val∈f) then X^(j.val*P.height r.val) else 0

noncomputable def fanPolynomial (P:ReflexiveHV D) (G:MatrixFan D) (k:ℕ) : ℤ[X] :=
  ∑ f∈smoothFaces G,∏ r:↥(allRays G),rayFactor P G k f r

theorem weightSupport_all (G:MatrixFan D) (c:↥(allRays G)→ℕ)
    (f:Finset (LV D)) (hf:f⊆allRays G) :
    weightSupport G c=f ↔ ∀ r:↥(allRays G),(0<c r↔r.val∈f) := by
  constructor
  · intro he r
    rw [←he,weightSupport_mem]
    exact ⟨fun hp=>⟨r.property,hp⟩,fun h=>by obtain ⟨hr,hp⟩:=h; exact hp⟩
  · intro h
    classical
    ext r
    rw [weightSupport_mem]
    constructor
    · rintro ⟨hr,hp⟩
      exact (h ⟨r,hr⟩).mp hp
    · intro hr
      exact ⟨hf hr,(h ⟨r,hf hr⟩).mpr hr⟩

/-- Finite expansion of a product of truncated geometric factors
is exactly the enumeration of bounded coefficient vectors with
a prescribed positive support. -/
theorem fan_face_expand (P:ReflexiveHV D) (G:MatrixFan D) (k:ℕ)
    (f:Finset (LV D)) (hf:f⊆allRays G) :
    (∏ r:↥(allRays G),rayFactor P G k f r)=
      ∑ c:FinWeights G k,if weightSupport G (fun r=>(c r:ℕ))=f then
        X^(weightedHeight P G (fun r=>(c r:ℕ))) else 0 := by
  classical
  unfold rayFactor
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro c _
  by_cases h:weightSupport G (fun r=>(c r:ℕ))=f
  · rw [ite_eq_left h]
    have hn:∀ r:↥(allRays G),0<(c r:ℕ)↔r.val∈f :=
      (weightSupport_all G _ f hf).mp h
    simp_rw [ite_eq_left (hn _)]
    rw [prod_pow_eq_pow_sum]
    rfl
  · rw [ite_eq_right h]
    have h' : ¬∀ r:↥(allRays G),0<(c r:ℕ)↔r.val∈f :=
      fun hn=>h ((weightSupport_all G _ f hf).mpr hn)
    push Not at h'
    obtain ⟨r,hr⟩:=h'
    apply prod_eq_zero (mem_univ r)
    apply ite_eq_right
    intro hh
    rcases hr with ⟨hp,hn⟩|⟨hn,hp⟩
    · exact hn (hh.mp hp)
    · exact (not_lt_of_ge hn) (hh.mpr hp)

theorem fanPolynomial_expand (P:ReflexiveHV D) (G:MatrixFan D) (k:ℕ) :
    fanPolynomial P G k=
      ∑ c:FinWeights G k,if Admissible G (fun r=>(c r:ℕ)) then
        X^(weightedHeight P G (fun r=>(c r:ℕ))) else 0 := by
  classical
  unfold fanPolynomial
  have h : (∑ f∈smoothFaces G,∏ r:↥(allRays G),rayFactor P G k f r)=
      ∑ f∈smoothFaces G,∑ c:FinWeights G k,if weightSupport G (fun r=>(c r:ℕ))=f then
        X^(weightedHeight P G (fun r=>(c r:ℕ))) else 0 := by
    exact sum_congr rfl (fun f hf=>fan_face_expand P G k f (mem_smoothFaces_sub G hf))
  rw [h,sum_comm]
  apply sum_congr rfl
  intro c _
  let f:=weightSupport G (fun r=>(c r:ℕ))
  have hmem:f∈smoothFaces G↔Admissible G (fun r=>(c r:ℕ)) :=
    mem_smoothFaces G f
  rw [←hmem]
  by_cases hf:f∈smoothFaces G
  · rw [ite_eq_left hf]
    change (∑ g∈smoothFaces G,if f=g then X^_ else 0)=_
    rw [sum_eq_single f]
    · simp
    · intro g _ hg; simp [Ne.symm hg]
    · exact fun h=>(h hf).elim
  · rw [ite_eq_right hf]
    apply sum_eq_zero
    intro g hg
    have hne:f≠g:=fun he=>hf (he.symm ▸ hg)
    simp [f] at hne
    simp [hne]

/-- Exact height shell coefficient of the finite product formula, at
every degree k, equals the number of genuine lattice points. -/
theorem ReflexiveHV.heightCount_fanPolynomial (P:ReflexiveHV D)
    (G:MatrixFan D) (hG:RefinesGeneral G P.radialFan)
    (hu:∀ A∈G.cones,A.det.natAbs=1) (k:ℕ) :
    (P.heightCount k:ℤ)=(fanPolynomial P G k).coeff k := by
  classical
  rw [P.heightCount_eq_bounded G hG hu k,fanPolynomial_expand]
  rw [←Polynomial.lcoeff_apply,map_sum]
  simp only [Polynomial.lcoeff_apply]
  have h : ∀ c:FinWeights G k,
      (if Admissible G (fun r=>(c r:ℕ)) then X^(weightedHeight P G (fun r=>(c r:ℕ))) else (0:ℤ[X])).coeff k
        = if Admissible G (fun r=>(c r:ℕ)) ∧ weightedHeight P G (fun r=>(c r:ℕ))=k then (1:ℤ) else 0 := by
    intro c
    by_cases hc:Admissible G (fun r=>(c r:ℕ)) <;> simp [hc,Polynomial.coeff_X_pow,eq_comm]
  simp_rw [h]
  rw [sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem ReflexiveHV.heightCount_fanPolynomial_of_le (P:ReflexiveHV D)
    (G:MatrixFan D) (hG:RefinesGeneral G P.radialFan)
    (hu:∀ A∈G.cones,A.det.natAbs=1) (k j:ℕ) (hj:j≤k) :
    (P.heightCount j:ℤ)=(fanPolynomial P G k).coeff j := by
  classical
  rw [P.heightCount_eq_bounded_of_le G hG hu k j hj,fanPolynomial_expand]
  rw [←Polynomial.lcoeff_apply,map_sum]
  simp only [Polynomial.lcoeff_apply]
  have h : ∀ c:FinWeights G k,
      (if Admissible G (fun r=>(c r:ℕ)) then X^(weightedHeight P G (fun r=>(c r:ℕ))) else (0:ℤ[X])).coeff j
        = if Admissible G (fun r=>(c r:ℕ)) ∧ weightedHeight P G (fun r=>(c r:ℕ))=j then (1:ℤ) else 0 := by
    intro c
    by_cases hc:Admissible G (fun r=>(c r:ℕ)) <;> simp [hc,Polynomial.coeff_X_pow,eq_comm]
  simp_rw [h]
  rw [sum_boole,Nat.card_eq_fintype_card,Fintype.card_subtype]

#print axioms ReflexiveHV.heightCount_fanPolynomial
end DouaiBarycentric


