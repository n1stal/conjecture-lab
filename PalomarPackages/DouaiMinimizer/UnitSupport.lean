module
public import UnitFinite
public import SimplexVariance
@[expose] public section
namespace DouaiSharp
open DouaiBarycentric DouaiStellar DouaiStar Finset Matrix
noncomputable def normalEval {n:ℕ}(A:Finset (Fin n→ℤ)):
    (ℝ × (Fin n→ℝ)) →ₗ[ℝ] (A→ℝ):=LinearMap.pi fun i=>
    (LinearMap.fst ℝ ℝ (Fin n→ℝ)) + (scalarMap (castVec i.1)).comp (LinearMap.snd ℝ ℝ (Fin n→ℝ))
theorem normalEval_surj {n:ℕ}(P:ReflexiveHV (Fin n))(hc:P.normals.card=n+1):
    Function.Surjective (normalEval P.normals):=by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp [Module.finrank_prod,hc,add_comm])).mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨a,w⟩ h
  have he:∀i∈P.normals,a+scalar (castVec i) w=0:=fun i hi=>congrFun h (⟨i,hi⟩:P.normals)
  have hw:w=0:=by
    by_contra hn
    obtain ⟨u,hu,hp⟩:=P.positive_normal hn
    obtain ⟨v,hv,hq⟩:=P.positive_normal (neg_ne_zero.mpr hn)
    change 0<scalarMap (castVec v) (-w) at hq
    rw [map_neg] at hq
    change 0< -scalar (castVec v) w at hq
    linarith [he u hu,he v hv]
  obtain ⟨u,hu⟩:=P.normals_nonempty
  have ha:=he u hu
  rw [hw] at ha
  change a+(scalarMap (castVec u)) 0=0 at ha
  rw [map_zero,add_zero] at ha
  simp [ha,hw]
theorem balanced_scalar_sum {n:ℕ}(A:Finset (Fin n→ℤ))(b:(Fin n→ℤ)→ℝ)
    (hb:∀j,∑u∈A,b u*(u j:ℝ)=0)(w:Fin n→ℝ):∑u∈A,b u*scalar (castVec u) w=0:=by
  simp only [DouaiBarycentric.scalar,mul_sum,castVec]
  rw [sum_comm]
  apply sum_eq_zero;intro j _
  simp_rw [←mul_assoc]
  rw [←sum_mul,hb,zero_mul]
theorem simplex_support_of_card {n:ℕ}(P:ReflexiveHV (Fin n))(hc:P.normals.card=n+1)
    (b:(Fin n→ℤ)→ℝ)(ht:∑u∈P.normals,b u=1)(hb:∀j,∑u∈P.normals,b u*(u j:ℝ)=0):
    SimplexSupportLaw P.normals b:=by
  refine ⟨ht,?_⟩
  intro h;obtain ⟨⟨a,w⟩,he⟩:=normalEval_surj P hc (fun i=>h i.1)
  have hx:∀i∈P.normals,h i=a+dotProduct (castVec i) w:=fun i hi=>(congrFun he (⟨i,hi⟩:P.normals)).symm
  have hav:supportMean P.normals b h=a:=by
    unfold supportMean
    rw [sum_congr rfl (fun i hi=>congrArg (fun x:ℝ=>b i*x) (hx i hi))]
    simp only [mul_add,sum_add_distrib,←sum_mul,ht,one_mul]
    change a+∑i∈P.normals,b i*scalar (castVec i) w=a
    rw [balanced_scalar_sum _ b hb w,add_zero]
  exact ⟨w,fun i hi=>hav.symm ▸ hx i hi⟩
#print axioms normalEval_surj
#print axioms simplex_support_of_card
end DouaiSharp
