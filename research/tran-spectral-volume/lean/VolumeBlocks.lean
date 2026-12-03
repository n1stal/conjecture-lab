module
public import VolumeNorms
@[expose] public section
open Finset Matrix Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 1600000
variable {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]

abbrev Bipartite(A B:Type*):=Matrix (A×B) (A×B) ℂ

/-- Actual block positivity on arbitrary product vectors. Hermiticity is stated separately. -/
def bp(W:Bipartite A B):Prop:=
  ∀a:A→ℂ,∀b:B→ℂ,0≤(star (fun p:A×B=>a p.1*b p.2) ⬝ᵥ (W *ᵥ (fun p=>a p.1*b p.2))).re

def block(W:Bipartite A B)(i j:A):Matrix B B ℂ:=fun b c=>W (i,b) (j,c)
def body(W:Bipartite A B)(b:B→ℂ):Matrix A A ℂ:=
  fun i j=>∑k:B,∑l:B,conj (b k)*W (i,k) (j,l)*b l

theorem body_herm {W:Bipartite A B}(hW:W.IsHermitian)(b:B→ℂ):(body W b).IsHermitian:=by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [body,star_sum,star_mul,starRingEnd_apply,star_star]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  rw [hW.apply (i,k) (j,l)]
  ring

theorem body_quad(W:Bipartite A B)(a:A→ℂ)(b:B→ℂ):
  star a ⬝ᵥ ((body W b)*ᵥa)=star (fun p:A×B=>a p.1*b p.2) ⬝ᵥ (W*ᵥ(fun p=>a p.1*b p.2)):=by
  simp only [body,Matrix.mulVec,dotProduct,Pi.star_apply,Complex.star_def,Fintype.sum_prod_type,map_mul]
  simp only [Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro l _
  ring

theorem body_psd {W:Bipartite A B}(hW:W.IsHermitian)(hb:bp W)(b:B→ℂ):
    (body W b).PosSemidef:=by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (body_herm hW b)
  intro a
  exact Complex.nonneg_iff.mpr ⟨by rw [body_quad]; exact hb a b,
    ((body_herm hW b).im_star_dotProduct_mulVec_self a).symm⟩

theorem diagonal_block_psd {W:Bipartite A B}(hW:W.IsHermitian)(hb:bp W)(i:A):
    (block W i i).PosSemidef:=by
  have hh:(block W i i).IsHermitian:=by
    apply Matrix.IsHermitian.ext
    intro b c
    exact hW.apply (i,b) (i,c)
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh
  intro b
  have e:star b ⬝ᵥ ((block W i i)*ᵥ b)=body W b i i:=by
    simp [dotProduct,Matrix.mulVec,block,body,Pi.star_apply,Complex.star_def,Finset.mul_sum,mul_assoc]
  rw [e]
  exact (body_psd hW hb b).diag_nonneg (i:=i)

theorem body_conjDiag (W:Bipartite A B)(V:Matrix B B ℂ)(k:B)(i j:A):
    (Vᴴ*block W i j*V) k k=body W (fun l=>V l k) i j:=by
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,block,body,Complex.star_def,Finset.sum_mul]
  rw [sum_comm]

theorem sum_body_diag (W:Bipartite A B)(V:unitary (Matrix B B ℂ))(i:A):
    ∑k:B,(body W (fun l=>(V:Matrix B B ℂ) l k) i i).re=(block W i i).trace.re:=by
  simp_rw [←body_conjDiag]
  rw [←Complex.re_sum]
  change (((V:Matrix B B ℂ)ᴴ*block W i i*(V:Matrix B B ℂ)).trace).re=_
  have vv:(V:Matrix B B ℂ)*(V:Matrix B B ℂ)ᴴ=1:=V.property.2
  rw [Matrix.trace_mul_cycle,vv,Matrix.one_mul]

/-- The geometric-mean block trace-norm bound, expressed with any unitary
polar factorization. This uses the genuine block positivity property. -/
theorem polar_block_trace_le {W:Bipartite A B}(hW:W.IsHermitian)(hb:bp W)
    (i j:A)(U:unitary (Matrix B B ℂ))(P:Matrix B B ℂ)(hP:P.PosSemidef)
    (hblock:block W i j=(U:Matrix B B ℂ)*P):
    P.trace.re≤Real.sqrt ((block W i i).trace.re)*Real.sqrt ((block W j j).trace.re):=by
  obtain ⟨V,z,hz,hU⟩:=exists_unitary_diagonalization (star U)
  have e:P=(star U:unitary (Matrix B B ℂ)) * block W i j:=by
    rw [hblock]
    change P=(U:Matrix B B ℂ)ᴴ*((U:Matrix B B ℂ)*P)
    have uu:(U:Matrix B B ℂ)ᴴ*(U:Matrix B B ℂ)=1:=U.property.1
    rw [←Matrix.mul_assoc,uu,Matrix.one_mul]
  have te:P.trace=∑k:B,z k*body W (fun l=>(V:Matrix B B ℂ) l k) i j:=by
    let v:Matrix B B ℂ:=V
    calc
      _ = (v*(diagonal z*vᴴ*block W i j)).trace:=by rw [e,hU];simp [v,Matrix.mul_assoc]
      _ = ((diagonal z*vᴴ*block W i j)*v).trace:=Matrix.trace_mul_comm _ _
      _ = (diagonal z*(vᴴ*block W i j*v)).trace:=by simp [Matrix.mul_assoc]
      _ = _:=by simp only [Matrix.trace,Matrix.diag_apply,Matrix.diagonal_mul,body_conjDiag,v]
  rw [te,Complex.re_sum]
  let x:B→ℝ:=fun k=>(body W (fun l=>(V:Matrix B B ℂ) l k) i i).re
  let y:B→ℝ:=fun k=>(body W (fun l=>(V:Matrix B B ℂ) l k) j j).re
  have nx(k:B):0≤x k:=
    (Complex.nonneg_iff.mp ((body_psd hW hb _).diag_nonneg (i:=i))).1
  have ny(k:B):0≤y k:=
    (Complex.nonneg_iff.mp ((body_psd hW hb _).diag_nonneg (i:=j))).1
  have point(k:B):(z k*body W (fun l=>(V:Matrix B B ℂ) l k) i j).re≤Real.sqrt (x k)*Real.sqrt (y k):=by
    calc
      _≤‖z k*body W (fun l=>(V:Matrix B B ℂ) l k) i j‖:=Complex.re_le_norm _
      _=‖body W (fun l=>(V:Matrix B B ℂ) l k) i j‖:=by rw [norm_mul,hz k,one_mul]
      _≤_:=psd_entry_le (body_psd hW hb _) _ _
  refine (sum_le_sum fun k _=>point k).trans ?_
  have cs:=Real.sum_sqrt_mul_sqrt_le (s:=univ) (f:=x) (g:=y) nx ny
  simpa [x,y,sum_body_diag] using cs

#print axioms body_psd
#print axioms polar_block_trace_le
end
end AbsoluteVolume
