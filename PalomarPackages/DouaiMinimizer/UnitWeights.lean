module
public import UnitSupport
@[expose] public section
namespace DouaiSharp
open DouaiBarycentric DouaiStellar DouaiStar Finset Matrix
theorem simplex_unit_weights {n:ℕ}(P:ReflexiveHV (Fin n))(b:(Fin n→ℤ)→ℝ)
    (law:SimplexSupportLaw P.normals b)(hb:∀j,∑u∈P.normals,b u*(u j:ℝ)=0):
    ∀u∈P.normals,0<b u ∧ ∃q:ℕ,b u=1/(q:ℝ):=by
  classical
  intro u hu
  let h:(Fin n→ℤ)→ℝ:=fun z=>if z=u then 1 else 0
  have hav:supportMean P.normals b h=b u:=by simp [supportMean,h,mul_ite,hu]
  obtain ⟨w,hw⟩:=law.2 h
  have hw':∀z∈P.normals,scalar (castVec z) w=h z-b u:=by
    intro z hz;have he:=hw z hz;rw [hav] at he
    change h z=b u+scalar (castVec z) w at he
    linarith
  have hp:0<b u:=by
    by_contra! h0
    by_cases hw0:w=0
    · have hwu:=hw' u hu
      rw [hw0] at hwu;change scalarMap (castVec u) 0=h u-b u at hwu
      simp [h] at hwu;linarith
    · obtain ⟨z,hz,hz'⟩:=P.positive_normal (neg_ne_zero.mpr hw0)
      change 0<scalarMap (castVec z) (-w) at hz'
      rw [map_neg] at hz';change 0< -scalar (castVec z) w at hz'
      have hnon:0≤h z:=by dsimp [h];split <;> norm_num
      linarith [hw' z hz]
  let x:Fin n→ℝ:=(-(1/b u)) • w
  have hxz (z:Fin n→ℤ)(hz:z∈P.normals): scalar (castVec z) x=1-h z/b u:=by
    dsimp [x];rw [scalar_smul,hw' z hz];field_simp;ring
  have hx:∀z∈P.normals,scalar (castVec z) x≤1:=by
    intro z hz;rw [hxz z hz]
    have hnon:0≤h z:=by dsimp [h];split <;> norm_num
    linarith [div_nonneg hnon hp.le]
  obtain ⟨c,hc,hct⟩:=P.hv x hx
  obtain ⟨v,hv,hcv⟩:∃v∈P.vertices,0<c v:=by
    by_contra! hh
    have hz:=sum_nonpos hh
    linarith
  have facet (z:Fin n→ℤ)(hz:z∈P.normals)(ne:z≠u):scalar (castVec z) (castVec v)=1:=by
    apply (mem_facet.mp (P.equality_support hz hc _ v hv hcv)).2
    rw [hct,hxz z hz];simp [h,ne]
  have ba:=balanced_scalar_sum _ b hb (castVec v)
  rw [←add_sum_erase _ _ hu] at ba
  have tail : ∑z∈P.normals.erase u,b z*scalar (castVec z) (castVec v)=
      ∑z∈P.normals.erase u,b z:=by
    apply sum_congr rfl;intro z hz
    rw [facet z (mem_of_mem_erase hz) (mem_erase.mp hz).1,mul_one]
  rw [tail] at ba
  have sm:=law.1
  rw [←add_sum_erase _ _ hu] at sm
  let m:ℤ:=1-∑j,u j*v j
  have hm:(m:ℝ)=1-scalar (castVec u) (castVec v):=by simp [m,DouaiBarycentric.scalar,castVec]
  have hm1:b u*(m:ℝ)=1:=by rw [hm];nlinarith only [sm,ba]
  have hmpos:0<(m:ℝ):=by by_contra! hn;linarith [mul_nonpos_of_nonneg_of_nonpos hp.le hn]
  have hmp:0<m:=by exact_mod_cast hmpos
  refine ⟨hp,m.toNat,?_⟩
  have he:(m.toNat:ℝ)=(m:ℝ):=by exact_mod_cast (Int.toNat_of_nonneg hmp.le)
  rw [he];apply (eq_div_iff hmpos.ne').mpr;exact hm1
#print axioms simplex_unit_weights
end DouaiSharp
