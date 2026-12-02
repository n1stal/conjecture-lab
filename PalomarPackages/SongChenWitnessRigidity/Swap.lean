module
public import Reflection
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SongChen
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {α : Type*} [Fintype α] [DecidableEq α]

theorem norm2_smul (c : ℂ) (v : α → ℂ) : norm2 (c • v)=Complex.normSq c * norm2 v := by
  simp [norm2,Pi.smul_apply,smul_eq_mul,Complex.normSq_mul,← Finset.mul_sum]

theorem block_factor_mulVec (H : Matrix (α × α) (α × α) ℂ)
    (u : α → α → ℂ) (c : α → α → ℂ)
    (hc : ∀ i j a b, H (i,a) (j,b)=c i j * u j a * conj (u i b))
    (i j : α) (v : α → ℂ) : block H i j *ᵥ v=(c i j * ip (u i) v) • u j := by
  funext a
  simp only [Matrix.mulVec,dotProduct,block,hc,ip,Pi.star_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl; intro b _; simp only [starRingEnd_apply]; ring

theorem coefficients_norm_one (H : Matrix (α × α) (α × α) ℂ) (h : reflectionHyp H)
    (u : α → α → ℂ) (c : α → α → ℂ)
    (hu : ∀ i, block H i i=outer (u i) ∧ norm2 (u i)=1)
    (hc : ∀ i j a b, H (i,a) (j,b)=c i j * u j a * conj (u i b)) :
    ∀ i j, Complex.normSq (c i j)=1 := by
  have hunit : Hᴴ*H=1 := by rw [h.1.eq,h.2.1]
  have hle (i j : α) : Complex.normSq (c i j)≤1 := by
    have he := block_norm_le H hunit i j (u i)
    rw [block_factor_mulVec H u c hc,ip_self,(hu i).2] at he
    simpa [norm2_smul,(hu j).2] using he
  have hsum_col (j b : α) : (∑ i : α, ∑ a : α, Complex.normSq (H (i,a) (j,b)))=1 := by
    have he := norm2_unitary H hunit (Pi.single (j,b) 1)
    simpa [norm2,Matrix.mulVec_single,Matrix.col,Fintype.sum_prod_type,Pi.single_apply,apply_ite Complex.normSq] using he
  have hcol (j b : α) : (∑ i : α, Complex.normSq (c i j) * Complex.normSq (u i b))=1 := by
    rw [← hsum_col j b]
    apply sum_congr rfl; intro i _
    simp only [hc,Complex.normSq_mul,Complex.normSq_conj]
    symm
    rw [← Finset.sum_mul,← Finset.mul_sum]
    change Complex.normSq (c i j)*norm2 (u j)*Complex.normSq (u i b)=_
    simp [(hu j).2]
  have hsum (j : α) : (∑ i : α, Complex.normSq (c i j))=Fintype.card α := by
    calc
      _ = ∑ i : α, Complex.normSq (c i j) * ∑ b : α, Complex.normSq (u i b) := by
        apply sum_congr rfl; intro i _; change _ = _ * norm2 (u i); simp [(hu i).2]
      _ = ∑ b : α, ∑ i : α, Complex.normSq (c i j)*Complex.normSq (u i b) := by
        simp only [Finset.mul_sum]; rw [sum_comm]
      _ = _ := by simp [hcol]
  intro i j
  have hz : (∑ i : α, (1-Complex.normSq (c i j)))=0 := by simp [sum_sub_distrib,hsum]
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (hle i j))).mp hz i (mem_univ _)
  linarith

theorem orthonormal_u (H : Matrix (α × α) (α × α) ℂ) (h : reflectionHyp H)
    (u : α → α → ℂ) (c : α → α → ℂ)
    (hu : ∀ i, block H i i=outer (u i) ∧ norm2 (u i)=1)
    (hc : ∀ i j a b, H (i,a) (j,b)=c i j * u j a * conj (u i b))
    (hn : ∀ i j, Complex.normSq (c i j)=1) : ∀ i j, ip (u i) (u j)=if i=j then 1 else 0 := by
  intro i j; by_cases he : i=j
  · subst j; simp [ip_self,(hu i).2]
  · have hb := offdiag_ann H h u hu i j he
    rw [block_factor_mulVec H u c hc] at hb
    have hi := congrArg (ip (u j)) hb
    have hzero : ip (u j) 0 = 0 := by simp [ip]
    rw [ip_smul_right,ip_self,(hu j).2,Complex.ofReal_one,mul_one,hzero] at hi
    have hcn : c i j ≠0 := by
      intro hc0; have := hn i j; simp [hc0] at this
    have hip : ip (u i) (u j)=0 := (mul_eq_zero.mp hi).resolve_left hcn
    simp [he,hip]

theorem coefficient_psd (H : Matrix (α × α) (α × α) ℂ) (h : reflectionHyp H)
    (u : α → α → ℂ) (c : α → α → ℂ)
    (hc : ∀ i j a b, H (i,a) (j,b)=c i j * u j a * conj (u i b))
    (ho : ∀ i j, ip (u i) (u j)=if i=j then 1 else 0) : (Matrix.of c).PosSemidef := by
  let y : α → ℂ := ∑ i : α, u i
  have hy (j : α) : ip (u j) y=1 := by
    unfold y ip dotProduct
    simp only [Finset.sum_apply,Finset.mul_sum]
    rw [sum_comm]
    change (∑ i : α, ip (u j) (u i))=1
    simp [ho]
  have hy' (j : α) : ip y (u j)=1 := by rw [← ip_conj,hy,map_one]
  have he : compress (flip H) y=Matrix.of c := by
    ext i j
    change quad (block H i j) y=c i j
    rw [quad_eq_ip,block_factor_mulVec H u c hc,ip_smul_right,hy,hy']
    simp
  rw [← he]
  exact compress_psd _ (h.1.submatrix Prod.swap) (BP_flip H h.2.2.2.1) y

theorem coefficient_diag_one (H : Matrix (α × α) (α × α) ℂ)
    (u : α → α → ℂ) (c : α → α → ℂ)
    (hu : ∀ i, block H i i=outer (u i) ∧ norm2 (u i)=1)
    (hc : ∀ i j a b, H (i,a) (j,b)=c i j * u j a * conj (u i b)) : ∀ i, c i i=1 := by
  intro i
  have he := block_factor_mulVec H u c hc i i (u i)
  rw [(hu i).1,outer_mulVec,ip_self,(hu i).2] at he
  have hh := congrArg (ip (u i)) he
  simpa [ip_smul_right,ip_self,(hu i).2] using hh.symm

theorem reflection_swap (H : Matrix (α × α) (α × α) ℂ) (h : reflectionHyp H) :
    ∃ U : Matrix α α ℂ, Uᴴ*U=1 ∧ ∀ i j a b, H (i,a) (j,b)=U a j * conj (U b i) := by
  obtain ⟨u,c,hu,hc⟩ := reflection_block_factors H h
  have hn := coefficients_norm_one H h u c hu hc
  have ho := orthonormal_u H h u c hu hc hn
  have hd := coefficient_diag_one H u c hu hc
  let C : Matrix α α ℂ := Matrix.of c
  have hp : C.PosSemidef := coefficient_psd H h u c hc ho
  have htrace : (trace C).re=Fintype.card α := by simp [trace,C,hd]
  have heq : (trace (C*C)).re=((trace C).re)^2 := by
    rw [htrace]
    simp only [trace,diag_apply,Matrix.mul_apply,Complex.re_sum]
    have hm (i j : α) : (C i j*C j i).re=1 := by
      rw [← hp.1.apply i j]
      change (conj (C j i)*C j i).re=1
      rw [mul_comm,Complex.mul_conj,Complex.ofReal_re]
      exact hn j i
    simp [hm,pow_two]
  obtain ⟨v,hv⟩ := psd_rankone_of_eq C hp heq
  have hvn (i : α) : Complex.normSq (v i)=1 := by
    have he := congrFun (congrFun hv i) i
    change c i i= v i*conj (v i) at he
    rw [hd,Complex.mul_conj] at he
    exact_mod_cast he.symm
  let U : Matrix α α ℂ := fun a i => conj (v i)*u i a
  refine ⟨U,?_,?_⟩
  · ext i j
    change (∑ a : α, conj (U a i)*U a j) = _
    simp only [U,map_mul,starRingEnd_apply,star_star,Matrix.one_apply]
    calc
      _ = v i*conj (v j)*ip (u i) (u j) := by
        unfold ip dotProduct; simp only [Pi.star_apply,Finset.mul_sum];
        apply sum_congr rfl; intro a _; simp only [starRingEnd_apply]; ring
      _ = _ := by
        rw [ho]
        by_cases he : i=j
        · subst j; simp [Complex.mul_conj,hvn]
        · simp [he]
  · intro i j a b
    rw [hc]
    have he := congrFun (congrFun hv i) j
    change c i j=v i*conj (v j) at he
    rw [he]
    simp [U,map_mul]
    ring

end
end SongChen
