module
public import SharpExtremal
public import SupportNormalized

@[expose] public section

open Matrix MeasureTheory Set Finset Filter DouaiStellar DouaiBarycentric
open scoped Topology Pointwise
namespace DouaiSharp
theorem hv_separating_vertices {n:ℕ} (P:ReflexiveHV (Fin n)) (z:Fin n→ℤ) (ne:z≠0):
    ∃v∈P.vertices,0<DouaiVariance.dotZ z v:=by
  classical
  by_contra! h
  let Z:=castVec z
  have nz:Z≠0:=by
    intro hz;apply ne;ext i;have H:=congrFun hz i;change (z i:ℝ)=0 at H;exact_mod_cast H
  have zz:0<dotProduct Z Z:=lt_of_le_of_ne (sum_nonneg (fun _ _=>mul_self_nonneg _))
    (Ne.symm (fun eq=>nz (dotProduct_self_eq_zero.mp eq)))
  let B:=1+∑i∈P.normals,|dotProduct (castVec i) Z|
  have bp:0<B:=by dsimp only [B];linarith [sum_nonneg (s:=P.normals) (fun i _=>abs_nonneg (dotProduct (castVec i) Z))]
  have mem:B⁻¹ • Z∈bodyOn P.normals:=by
    intro i hi;rw [dotProduct_smul,smul_eq_mul,←div_eq_inv_mul,(div_le_iff₀ bp),one_mul]
    have H:=single_le_sum (f:=fun i=>|dotProduct (castVec i) Z|) (fun _ _=>abs_nonneg _) hi
    dsimp only [B];linarith [le_abs_self (dotProduct (castVec i) Z)]
  obtain ⟨c,hc,_⟩:=P.hv _ mem
  have neg:(∑v∈P.vertices,c v*scalar Z (castVec v))≤0:=by
    apply sum_nonpos;intro v hv;apply mul_nonpos_of_nonneg_of_nonpos (hc.1 v hv)
    change (∑j,(z j:ℝ)*(v j:ℝ))≤0
    exact_mod_cast h v hv
  rw [←scalar_rep,hc.2,scalar_smul] at neg
  exact (not_lt_of_ge neg) (mul_pos (inv_pos.mpr bp) zz)

/-- The sharp constant bounds the actual intrinsic ridge expression of
every reflexive lattice polytope, with no supplied matrix, surface area,
local support geometry, or convex-analytic inequality. -/
theorem hv_sharp_measured_ridges {n:ℕ} (P:ReflexiveHV (Fin (n+2))) (A:Finset (Fin (n+2)→ℤ))
    (sub:A⊆P.normals) (same:bodyOn A=bodyOn P.normals) (exp:∀u∈A,exposedAt A u):
    sharpConstant < (∑i∈A,∑j∈A,if i=j then 0 else
        ridgeMatrix A i j*(latticeLength i j:ℝ)^2)/12:=by
  classical
  obtain ⟨a,unit,bal,rows,off⟩:=hv_weights_normalized P A sub same exp
  have mass:(∑i∈A,∑j∈A,ridgeMatrix A i j)=1:=by
    rw [←unit];apply sum_congr rfl;intro i hi;exact rows i hi
  apply sharp_lattice_ridge_bound (I:=Fin (n+2)→ℤ) (V:=↥P.vertices) A id (fun v=>v.1)
    (areaWeight A) (ridgeMatrix A) a unit bal _ _ _ _ off mass (hv_ridge_quadratic P A sub same exp)
  · intro i hi v
    have H:=P.vertex_bound i (sub hi) v.1 v.2
    change (∑j,(i j:ℝ)*(v.1 j:ℝ))≤1 at H
    exact_mod_cast H
  · intro i hi eq
    obtain ⟨x,hx,_⟩:=exp i hi
    change i=0 at eq;subst i
    have H:(castVec (0:Fin (n+2)→ℤ))=0:=by ext;simp [castVec]
    rw [H,zero_dotProduct] at hx;norm_num at hx
  · intro i _ j _ eq;exact eq
  · intro z nz;obtain ⟨v,hv,gt⟩:=hv_separating_vertices P z nz;exact ⟨⟨v,hv⟩,gt⟩
theorem hv_exists_sharp_measured_ridges {n:ℕ} (P:ReflexiveHV (Fin (n+2))):
    ∃ A:Finset (Fin (n+2)→ℤ), A⊆P.normals ∧ bodyOn A=bodyOn P.normals ∧
      (∀i∈A,exposedAt A i) ∧ sharpConstant<(∑i∈A,∑j∈A,if i=j then 0 else
          ridgeMatrix A i j*(latticeLength i j:ℝ)^2)/12:=by
  obtain ⟨A,sub,same,exp⟩:=prune_normals P.normals
  exact ⟨A,sub,same,exp,hv_sharp_measured_ridges P A sub same exp⟩
end DouaiSharp
#print axioms DouaiSharp.hv_exists_sharp_measured_ridges
