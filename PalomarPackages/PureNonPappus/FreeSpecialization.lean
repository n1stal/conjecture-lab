module
public import DiagonalSpecialization
public import RecskiMinor
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section
namespace QFreeProduct
open Matrix MvPolynomial Finset Set
open scoped BigOperators
noncomputable section
universe u
variable {K:Type u} [Field K] {R I P:Type*} [Fintype R] [Fintype I] [Fintype P]
variable {J:I→Type*} [∀ i,Fintype (J i)]

theorem exists_rank_minor {C:Type*} [Fintype C] (A:Matrix R C K) (m:ℕ) (hm:m≤A.rank) :
    ∃ f:Fin m→R,∃g:Fin m→C,(A.submatrix f g).det≠0 := by
  classical
  obtain ⟨B,hB,hBc⟩:=RecskiRank.rank_basis (K:=K) A.col
  have hcard : B.card=A.rank := by
    rw [hBc,RecskiRank.vrank,Set.image_univ,←A.rank_eq_finrank_span_cols]
  obtain ⟨S,hSB,hS⟩:=Finset.exists_subset_card_eq (s:=B) (n:=m) (by omega)
  let e:Fin m≃↥(S:Set C):=Fintype.equivOfCardEq (by simp [hS])
  let g:Fin m→C:=fun i=>(e i).val
  let gB:Fin m→↥(B:Set C):=fun i=>⟨g i,hSB (e i).property⟩
  have hgi:Function.Injective gB := by
    intro x y hxy
    apply e.injective
    apply Subtype.ext
    exact congrArg (fun z:↥(B:Set C)=>z.val) hxy
  have hlin:LinearIndependent K (fun i:Fin m=>A.col (g i)):=hB.comp gB hgi
  obtain ⟨f,_,hdet⟩:=(RecskiRank.independent_iff_square_minor (fun i:Fin m=>A.col (g i))).mp hlin
  refine ⟨f,g,?_⟩
  rw [←Matrix.det_transpose]
  exact hdet

omit [Fintype R] [Fintype P] in theorem matrix_minor_eval {L:Type*}[Field L] {C:Type*} (A:Matrix R C (MvPolynomial P K))
    (f:K→+*L) (t:P→L) {m:ℕ}(r:Fin m→R)(c:Fin m→C):
    eval₂Hom f t ((A.submatrix r c).det)=((A.map (eval₂Hom f t)).submatrix r c).det := by
  rw [RingHom.map_det]
  rfl

/-- Uniform finite-field specialization preserving one achievable rank lower bound
for each of any finite collection of rectangular polynomial matrices. -/
theorem finite_matrix_rank_specialization
    (A:(i:I)→Matrix R (J i) (MvPolynomial P K)) (m:I→ℕ)
    (h:∀i,∃t:P→K,m i≤((A i).map (eval t)).rank) :
    ∃ T:IntermediateField K (AlgebraicClosure K), FiniteDimensional K T ∧
      ∃ t:P→T,∀i,m i≤((A i).map (eval₂Hom (algebraMap K T) t)).rank := by
  classical
  have hex:∀ i,∃r:Fin (m i)→R,∃c:Fin (m i)→J i,((A i).submatrix r c).det≠0 := by
    intro i
    obtain ⟨t,ht⟩:=h i
    obtain ⟨r,c,hc⟩:=exists_rank_minor ((A i).map (eval t)) (m i) ht
    refine ⟨r,c,?_⟩
    intro he
    have he':=congrArg (eval₂Hom (RingHom.id K) t) he
    rw [map_zero,matrix_minor_eval] at he'
    exact hc he'
  choose r c hrc using hex
  let polys:I→MvPolynomial P K:=fun i=>((A i).submatrix (r i) (c i)).det
  obtain ⟨T,hT,t,_,hp⟩:=FulcherCoordinate.simultaneous_nonvanishing polys hrc
  refine ⟨T,hT,t,?_⟩
  intro i
  have hd:=hp i
  change eval₂Hom (algebraMap K T) t ((A i).submatrix (r i) (c i)).det≠0 at hd
  rw [matrix_minor_eval] at hd
  have hh:=Matrix.rank_of_det_ne_zero hd
  have hle:=Matrix.rank_submatrix_le ((A i).map (eval₂Hom (algebraMap K T) t)) (r i) (c i)
  rw [hh,Fintype.card_fin] at hle
  exact hle

#print axioms finite_matrix_rank_specialization
end
end QFreeProduct
