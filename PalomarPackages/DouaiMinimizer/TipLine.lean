module
public import UnitSupport
public import PolarFin
@[expose] public section
namespace DouaiSharp
open DouaiBarycentric DouaiStellar DouaiStar Finset Matrix
noncomputable def tipEval {k:ℕ}(v:Fin k→Fin (k+1)→ℤ):
    (Fin (k+1)→ℝ)→ₗ[ℝ](Fin k→ℝ):=LinearMap.pi fun i=>scalarMap (castVec (v i))
theorem tipEval_surjective {k:ℕ}(v g:Fin k→Fin (k+1)→ℤ)
    (dual:∀i j,scalar (castVec (v i)) (castVec (g j))=if i=j then 1 else 0):
    Function.Surjective (tipEval v):=by
  intro x;refine ⟨∑j,x j • castVec (g j),?_⟩
  funext i;change scalarMap (castVec (v i)) _=x i
  rw [map_sum];simp only [map_smul]
  change ∑j,x j*scalar (castVec (v i)) (castVec (g j))=x i
  simp [dual,mul_ite]
theorem unique_tip_line {k:ℕ}(v g:Fin k→Fin (k+1)→ℤ)
    (dual:∀i j,scalar (castVec (v i)) (castVec (g j))=if i=j then 1 else 0)
    (a o:Fin (k+1)→ℝ)(hne:a≠o)(ha:tipEval v a=tipEval v o):
    ∀z,tipEval v z=tipEval v o→∃c:ℝ,z=o+c • (a-o):=by
  let T:=tipEval v
  have hr:T.range=⊤:=LinearMap.range_eq_top.mpr (tipEval_surjective v g dual)
  have hk:=LinearMap.finrank_range_add_finrank_ker T
  rw [hr] at hk;simp only [finrank_top,Module.finrank_pi,Fintype.card_fin] at hk
  have hk':Module.finrank ℝ T.ker=1:=by omega
  have inKer {x:Fin (k+1)→ℝ}(hx:tipEval v x=tipEval v o): x-o∈T.ker:=by
    change tipEval v (x-o)=0;rw [map_sub,hx,sub_self]
  let d:T.ker:=⟨a-o,inKer ha⟩
  have dn:d≠0:=by
    intro h;have hh:=congrArg Subtype.val h
    change a-o=0 at hh;exact hne (sub_eq_zero.mp hh)
  intro z hz
  obtain ⟨c,hc⟩:=exists_smul_eq_of_finrank_eq_one hk' dn (⟨z-o,inKer hz⟩:T.ker)
  use c
  have e:=congrArg Subtype.val hc
  change c • (a-o)=z-o at e
  rw [e];abel
theorem polar_combo {n:ℕ}(P:ReflexiveHV (Fin n))(y:Fin n→ℝ)
    (hy:∀v∈P.vertices,scalar y (castVec v)≤1):
    ∃c:(Fin n→ℤ)→ℝ,(∀u∈P.normals,0≤c u) ∧ (∑u∈P.normals,c u)=1 ∧ (∑u∈P.normals,c u • castVec u)=y:=by
  have hpol:y∈polarBodyFin P:=by
    intro x hx
    obtain ⟨d,hd,hs⟩:=P.hv x hx
    rw [←hd.2,scalar_rep,←hs]
    apply sum_le_sum;intro v hv
    simpa using mul_le_mul_of_nonneg_left (hy v hv) (hd.1 v hv)
  rw [polarBodyFin_convexHull] at hpol
  obtain ⟨c,hn,hs,hr⟩:=Finset.mem_convexHull'.mp hpol
  have hi:Function.Injective (castVec (D:=Fin n)):=by
    intro x z hh;funext j;have he:(x j:ℝ)=(z j:ℝ):=congrFun hh j;exact_mod_cast he
  refine ⟨fun u=>c (castVec u),fun u hu=>hn _ (mem_image.mpr ⟨u,hu,rfl⟩),?_,?_⟩
  · rw [sum_image (fun _ _ _ _ h=>hi h)] at hs;exact hs
  · rw [sum_image (fun _ _ _ _ h=>hi h)] at hr;exact hr
theorem polar_combo_on_tips {k n:ℕ}(P:ReflexiveHV (Fin n))(y:Fin n→ℝ)(v:Fin k→Fin n→ℤ)
    (hy:∀p∈P.vertices,scalar y (castVec p)≤1)(hv:∀i,v i∈P.vertices)
    (hfix:∀i,scalar y (castVec (v i))=1):
    ∃c:(Fin n→ℤ)→ℝ,(∀u∈P.normals,0≤c u) ∧ (∑u∈P.normals,c u)=1 ∧
       (∑u∈P.normals,c u • castVec u)=y ∧
       ∀u∈P.normals,0<c u→∀i,scalar (castVec u) (castVec (v i))=1:=by
  obtain ⟨c,hc,hs,hr⟩:=polar_combo P y hy
  refine ⟨c,hc,hs,hr,?_⟩
  intro u hu hpos i
  have HE:=congrArg (scalarMap (castVec (v i))) hr
  rw [map_sum] at HE
  simp only [map_smul] at HE
  change ∑a∈P.normals,c a*scalar (castVec (v i)) (castVec a)=scalar (castVec (v i)) y at HE
  simp_rw [scalar_comm_fin (castVec (v i))] at HE
  rw [hfix] at HE
  have hz:∑a∈P.normals,c a*(1-scalar (castVec a) (castVec (v i)))=0:=by simp_rw [mul_sub,mul_one];rw [sum_sub_distrib,hs,HE,sub_self]
  have nn:∀a∈P.normals,0≤c a*(1-scalar (castVec a) (castVec (v i))):=fun a ha=>mul_nonneg (hc a ha) (sub_nonneg.mpr (P.vertex_bound a ha _ (hv i)))
  have eq:=single_le_sum nn hu;rw [hz] at eq
  have eq0:=le_antisymm eq (nn u hu)
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq0).resolve_left hpos.ne') |>.symm
#print axioms unique_tip_line
#print axioms polar_combo_on_tips
end DouaiSharp
