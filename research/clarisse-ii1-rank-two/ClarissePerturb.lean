module
public import ClarisseGram

@[expose] public section
open Finset Matrix Set
open scoped BigOperators
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option maxHeartbeats 1000000
variable {I:Type*}[Fintype I][DecidableEq I]

abbrev SymFour := {ij : Fin 4 × Fin 4 // ij.1 ≤ ij.2}
theorem symFour_card:Fintype.card SymFour=10:=by decide

def symIndex (i j:Fin 4):SymFour:=⟨(min i j,max i j),min_le_max⟩
theorem symIndex_comm (i j:Fin 4):symIndex i j=symIndex j i:=by
  apply Subtype.ext
  simp [symIndex,min_comm,max_comm]
theorem symIndex_self (s:SymFour):symIndex s.val.1 s.val.2=s:=by
  apply Subtype.ext
  simp [symIndex,min_eq_left s.property,max_eq_right s.property]

def symPad {p:ℕ}(u:SymFour→ℝ):Matrix (Fin p) (Fin p) ℝ:=fun i j=>
  if hi:i.val<4 then if hj:j.val<4 then u (symIndex ⟨i.val,hi⟩ ⟨j.val,hj⟩) else 0 else 0

theorem symPad_hermitian {p:ℕ}(u:SymFour→ℝ):(symPad (p:=p) u).IsHermitian:=by
  apply Matrix.IsHermitian.ext
  intro i j
  by_cases hi:i.val<4 <;> by_cases hj:j.val<4 <;>
    simp [symPad,hi,hj,symIndex_comm]

theorem symPad_add {p:ℕ}(u w:SymFour→ℝ):symPad (p:=p) (u+w)=symPad u+symPad w:=by
  ext i j
  by_cases hi:i.val<4 <;> by_cases hj:j.val<4 <;> simp [symPad,hi,hj]
theorem symPad_smul {p:ℕ}(c:ℝ)(u:SymFour→ℝ):symPad (p:=p) (c •u)=c •symPad u:=by
  ext i j
  by_cases hi:i.val<4 <;> by_cases hj:j.val<4 <;> simp [symPad,hi,hj]
theorem symPad_ne_zero {p:ℕ}(hp:4≤p){u:SymFour→ℝ}(hu:u≠0):symPad (p:=p) u≠0:=by
  intro h
  apply hu
  funext i
  have e:=congrArg (fun M:Matrix (Fin p) (Fin p) ℝ=>M (Fin.castLE hp i.val.1) (Fin.castLE hp i.val.2)) h
  simpa [symPad,i.val.1.isLt,i.val.2.isLt,symIndex_self] using e

def perturbEval {p:ℕ}(V:Matrix I (Fin p) ℝ):(SymFour→ℝ)→ₗ[ℝ](I→ℝ) where
  toFun u:=fun i=>(V*symPad (p:=p) u*Vᵀ : Matrix I I ℝ) i i
  map_add' u w:=by
    funext i
    simp [symPad_add,Matrix.mul_add,Matrix.add_mul]
  map_smul' r u:=by
    funext i
    simp [symPad_smul,Matrix.mul_smul,Matrix.smul_mul]

/-- At most nine quadratic equations cannot kill the ten-parameter
symmetric perturbations of a four-coordinate section. -/
theorem symmetric_perturb {p:ℕ}(hp:4≤p)(hI:Fintype.card I≤9)(V:Matrix I (Fin p) ℝ):
    ∃T:Matrix (Fin p) (Fin p) ℝ,T.IsHermitian∧T≠0∧∀i,(V*T*Vᵀ) i i=0:=by
  let L:=perturbEval V
  have hdim:Module.finrank ℝ (I→ℝ)<Module.finrank ℝ (SymFour→ℝ):=by
    simp only [Module.finrank_fintype_fun_eq_card,symFour_card]
    omega
  have hh:L.ker≠⊥:=LinearMap.ker_ne_bot_of_finrank_lt hdim
  obtain ⟨u,hu,hne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hh
  refine ⟨symPad u,symPad_hermitian u,symPad_ne_zero hp hne,?_⟩
  intro i
  rw [LinearMap.mem_ker] at hu
  simpa [L,perturbEval] using congrFun hu i

def realGram {p:ℕ}(v:I→Fin p→ℝ):Matrix I I ℝ:=fun i j=>∑k,v i k*v j k
theorem realGram_matrix {p:ℕ}(v:I→Fin p→ℝ):
    realGram v=(Matrix.of v)*(Matrix.of v)ᵀ:=by
  ext i j;rfl

theorem real_conjTranspose {A B:Type*}(M:Matrix A B ℝ):Mᴴ=Mᵀ:=by
  ext i j;simp
theorem real_spectral {J:Type*}[Fintype J][DecidableEq J]{T:Matrix J J ℝ}
    (h:T.IsHermitian):
    T=(h.eigenvectorUnitary:Matrix J J ℝ)*diagonal h.eigenvalues*(h.eigenvectorUnitary:Matrix J J ℝ)ᵀ:=by
  simpa [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,real_conjTranspose,Function.comp_def] using h.spectral_theorem

/-- Every real PSD matrix has a finite coordinate Gram representation. -/
theorem realPSD_gram {G:Matrix I I ℝ}(h:G.PosSemidef):
    ∃v:I→Fin (Fintype.card I)→ℝ,G=realGram v:=by
  let U:Matrix I I ℝ:=h.isHermitian.eigenvectorUnitary
  let l:=h.isHermitian.eigenvalues
  let e:=Fintype.equivFin I
  let v (i:I)(j:Fin (Fintype.card I)):ℝ:=U i (e.symm j)*Real.sqrt (l (e.symm j))
  refine ⟨v,?_⟩
  rw [real_spectral h.isHermitian]
  change U*diagonal l*Uᵀ=realGram v
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,realGram,v]
  rw [←e.sum_comp]
  apply sum_congr rfl;intro k _
  have hsq:=Real.sq_sqrt (h.eigenvalues_nonneg k)
  rw [Equiv.symm_apply_apply]
  change (Real.sqrt (l k))^2=l k at hsq
  calc
    _=U i k*U j k*l k:=by ring
    _=U i k*U j k*(Real.sqrt (l k))^2:=by rw [hsq]
    _=_:=by ring

/-- Diagonalize a nonzero perturbation, preserving the Gram matrix. -/
theorem rotate_perturb {p:ℕ}(v:I→Fin p→ℝ)(T:Matrix (Fin p) (Fin p) ℝ)
    (hT:T.IsHermitian)(hT0:T≠0)(hz:∀i,((Matrix.of v)*T*(Matrix.of v)ᵀ) i i=0):
    ∃w:I→Fin p→ℝ,∃l:Fin p→ℝ,l≠0∧realGram w=realGram v∧
      ∀i,∑k,l k*(w i k)^2=0:=by
  let U:=hT.eigenvectorUnitary
  let M:Matrix (Fin p) (Fin p) ℝ:=U
  let V:Matrix I (Fin p) ℝ:=Matrix.of v
  let W:=V*M
  let l:=hT.eigenvalues
  have lne:l≠0:=fun h=>hT0 ((hT.eigenvalues_eq_zero_iff).mp h)
  have mu:M*Mᵀ=1:=by
    simpa [Matrix.star_eq_conjTranspose,real_conjTranspose,M,U] using U.property.2
  have spec:T=M*diagonal l*Mᵀ:=real_spectral hT
  refine ⟨fun i j=>W i j,l,lne,?_,?_⟩
  · rw [realGram_matrix,realGram_matrix]
    change W*Wᵀ=V*Vᵀ
    unfold W
    rw [transpose_mul]
    simp only [Matrix.mul_assoc,←Matrix.mul_assoc M Mᵀ Vᵀ,mu,Matrix.one_mul]
  · intro i
    have h0:((W*diagonal l)*Wᵀ) i i=0:=by
      have he:W*diagonal l*Wᵀ=V*T*Vᵀ:=by
        unfold W;rw [transpose_mul,spec];simp only [Matrix.mul_assoc]
      rw [he]
      exact hz i
    rw [Matrix.mul_apply] at h0
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply] at h0
    calc
      _=∑k,W i k*l k*W i k:=by
        apply sum_congr rfl;intro k _;ring
      _=0:=h0

#print axioms symmetric_perturb
#print axioms realPSD_gram
#print axioms rotate_perturb
end
end ClarisseK2

