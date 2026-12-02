module
public import WangModel
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.Norm
@[expose] public section
namespace WangRegular
open Matrix Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {V:Type*} [Fintype V] [DecidableEq V]
variable (G:SimpleGraph V) [DecidableRel G.Adj]

lemma graphMin_psd : (G.adjMatrix ℝ - graphMin G • (1:Matrix V V ℝ)).PosSemidef := by
  let hA:=adjHermitian G
  let U:=hA.eigenvectorUnitary
  let D:Matrix V V ℝ:=diagonal hA.eigenvalues
  let L:=graphMin G
  have hd:D-L•1=diagonal (fun i=>hA.eigenvalues i-L):=by
    ext i j
    by_cases hh:i=j
    · subst j
      simp [D]
    · simp [D,Matrix.diagonal_apply_ne _ hh,Matrix.one_apply_ne hh]
  have hp:(D-L•1).PosSemidef:=by
    rw [hd]
    apply PosSemidef.diagonal
    intro i
    exact sub_nonneg.mpr (graphMin_le_eig G i)
  let T:=Unitary.conjStarAlgAut ℝ _ U
  have hT:T D = G.adjMatrix ℝ:=by
    simpa [T,D,U,hA] using (adjHermitian G).spectral_theorem.symm
  have hshift:T (D-L•1)=G.adjMatrix ℝ-L•1:=by
    rw [map_sub,map_smul,hT,map_one]
  rw [←hshift]
  rw [Unitary.conjStarAlgAut_apply]
  simpa only [Matrix.star_eq_conjTranspose] using hp.mul_mul_conjTranspose_same (U:Matrix V V ℝ)

lemma graphMin_real_rayleigh (x:V→ℝ) :
    graphMin G*(∑v:V,x v^2) ≤ x ⬝ᵥ (G.adjMatrix ℝ*ᵥ x):=by
  have h:0≤star x ⬝ᵥ ((G.adjMatrix ℝ - graphMin G • (1:Matrix V V ℝ))*ᵥ x):=
    (graphMin_psd G).dotProduct_mulVec_nonneg x
  rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul] at h
  have hs:star x=x:=by ext i;simp
  rw [hs] at h
  have hn:x⬝ᵥx=∑v:V,x v^2:=by simp [dotProduct,pow_two]
  rw [hn] at h
  simp only [smul_eq_mul] at h
  linarith

lemma row_term (d:ℕ) (hd:∀u:V,G.degree u=d) (f:V→ℝ) :
    (∑u:V,∑v:V,if G.Adj u v then f u else 0)=(d:ℝ)*∑u:V,f u := by
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  rw [←Finset.sum_filter,←SimpleGraph.neighborFinset_eq_filter]
  simp [hd, mul_comm]

lemma col_term (d:ℕ)(hd:∀u:V,G.degree u=d)(f:V→ℝ):
    (∑u:V,∑v:V,if G.Adj u v then f v else 0)=(d:ℝ)*∑u:V,f u:=by
  rw [Finset.sum_comm]
  convert row_term G d hd f using 1
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  by_cases h:G.Adj u v
  · simp [h,h.symm]
  · have h' : ¬G.Adj v u:=fun he=>h he.symm
    simp [h,h']

lemma adjForm_eq_dot (x:V→ℝ):
    (∑ u:V,∑ v:V, if G.Adj u v then x u*x v else 0)
      = x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
  simp only [dotProduct,Matrix.mulVec]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

lemma signless_real (d:ℕ)(hd:∀u:V,G.degree u=d)(x:V→ℝ):
    2*((d:ℝ)+graphMin G)*(∑u:V,x u^2)≤
      ∑u:V,∑v:V,if G.Adj u v then (x u+x v)^2 else 0:=by
  have he:
      (∑u:V,∑v:V,if G.Adj u v then (x u+x v)^2 else 0)=
      2*(d:ℝ)*(∑u:V,x u^2)+2*(x⬝ᵥ(G.adjMatrix ℝ*ᵥx)):=by
    calc
      _ = ∑u:V,∑v:V,
        ((if G.Adj u v then (x u)^2 else 0)+(if G.Adj u v then (x v)^2 else 0)+
          2*(if G.Adj u v then x u*x v else 0)):=by
        apply sum_congr rfl;intro u _
        apply sum_congr rfl;intro v _
        split_ifs <;> ring
      _ = _:=by
        simp only [sum_add_distrib,←mul_sum]
        rw [row_term G d hd,col_term G d hd,adjForm_eq_dot]
        ring
  rw [he]
  nlinarith only [graphMin_real_rayleigh G x]

lemma norm_sq_parts (z:ℂ):‖z‖^2=z.re^2+z.im^2:=by
  rw [Complex.sq_norm]
  simp [Complex.normSq_apply,pow_two]

theorem signless_rayleigh (d:ℕ)(hd:∀u:V,G.degree u=d)(F:V→ℂ):
    2*((d:ℝ)+graphMin G)*(∑u:V,‖F u‖^2)≤
      ∑u:V,∑v:V,if G.Adj u v then ‖F u+F v‖^2 else 0:=by
  have h₁:=signless_real G d hd (fun u=>(F u).re)
  have h₂:=signless_real G d hd (fun u=>(F u).im)
  simp only [norm_sq_parts,Complex.add_re,Complex.add_im,Finset.sum_add_distrib]
  have he : (∑u:V,∑v:V,if G.Adj u v then
    ((F u).re+(F v).re)^2+((F u).im+(F v).im)^2 else 0)=
      (∑u:V,∑v:V,if G.Adj u v then ((F u).re+(F v).re)^2 else 0)+
      (∑u:V,∑v:V,if G.Adj u v then ((F u).im+(F v).im)^2 else 0):=by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro u _
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro v _
    split_ifs <;> ring
  rw [he]
  linarith

#print axioms signless_rayleigh
end
end WangRegular
