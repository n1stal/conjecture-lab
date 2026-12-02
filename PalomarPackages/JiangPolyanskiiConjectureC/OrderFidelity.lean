module
public import ConjectureModel
@[expose] public section
namespace JiangPolyanskii
noncomputable section

def RadiusOrderSet (t:ℝ):Set ℕ :=
  {n:ℕ|∃ G:SimpleGraph (Fin n),∃ d:DecidableRel G.Adj,@graphRadius (Fin n) _ _ G d t}

lemma radius_order_member_positive {t:ℝ}{n:ℕ} (h:n∈RadiusOrderSet t) : 0<n :=by
  obtain ⟨G,d,he⟩:=h
  let :=d
  obtain ⟨j,_⟩:=he.1
  have hj:=j.isLt
  simpa using (Nat.zero_lt_of_lt hj)

theorem spectralOrder_finite_min {t:ℝ}(h:(RadiusOrderSet t).Nonempty) :
    spectralOrder t∈RadiusOrderSet t ∧ 0<spectralOrder t ∧
    ∀ n∈RadiusOrderSet t,spectralOrder t≤n := by
  have hm:spectralOrder t∈RadiusOrderSet t:=Nat.sInf_mem h
  exact ⟨hm,radius_order_member_positive hm,fun _ hn=>Nat.sInf_le hn⟩

theorem spectralOrder_zero_iff (t:ℝ) :
    spectralOrder t=0 ↔ RadiusOrderSet t=∅ :=by
  constructor
  · intro h
    by_contra hn
    have he:=spectralOrder_finite_min (Set.nonempty_iff_ne_empty.mpr hn)
    omega
  · intro h
    change sInf (RadiusOrderSet t)=0
    rw [h,Nat.sInf_empty]

/-- With finite positive spectral-radius order, the natural-number quotient
encodes the original real bound exactly. With no realizing graph it is
zero, the standard |V|/infinity convention. -/
theorem source_bound_real_iff (m n:ℕ)(t:ℝ):
    m≤n/spectralOrder t ↔
      if RadiusOrderSet t=∅ then m=0 else (m:ℝ)≤(n:ℝ)/(spectralOrder t:ℝ) :=by
  classical
  by_cases h:RadiusOrderSet t=∅
  · rw [ite_eq_left h,(spectralOrder_zero_iff t).mpr h,Nat.div_zero]
    omega
  · rw [ite_eq_right h]
    have hp:0<spectralOrder t:=(spectralOrder_finite_min (Set.nonempty_iff_ne_empty.mpr h)).2.1
    have hpR:(0:ℝ)<spectralOrder t:=by exact_mod_cast hp
    rw [Nat.le_div_iff_mul_le hp,le_div_iff₀ hpR]
    norm_cast

#print axioms source_bound_real_iff
end
end JiangPolyanskii
