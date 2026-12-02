module
public import Blocks
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SongChen
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {α : Type*} [Fintype α] [DecidableEq α]

def reflectionHyp (H : Matrix (α × α) (α × α) ℂ) : Prop :=
  H.IsHermitian ∧ H*H=1 ∧ trace H=(Fintype.card α : ℂ) ∧ BP H ∧ (1-H).PosSemidef

theorem diag_unit_vectors (H : Matrix (α × α) (α × α) ℂ) (h : reflectionHyp H) :
    ∃ u : α → α → ℂ, ∀ i, block H i i=outer (u i) ∧ norm2 (u i)=1 := by
  have hf : (trace (H*H)).re = ((trace H).re)^2 := by
    rw [h.2.1,h.2.2.1]
    simp [Matrix.trace_one, Fintype.card_prod, pow_two]
  have hu (i : α) : ∃ v, block H i i = outer v := by
    have hp := compress_psd H h.1 h.2.2.2.1 (Pi.single i 1)
    have he := equality_basis H h.1 h.2.2.2.1 hf i
    rw [block_basis] at hp he
    exact psd_rankone_of_eq _ hp he
  choose u hu using hu
  have ht (i : α) : norm2 (u i) ≤ 1 := by
    have hn := h.2.2.2.2.dotProduct_mulVec_nonneg (embed i (u i))
    have hr := Complex.nonneg_iff.mp hn |>.1
    rw [← quad_eq_dot,quad_sub,quad_one,norm2_embed,quad_embed,hu i,quad_outer] at hr
    simp [Complex.sub_re,Complex.mul_re,pow_two] at hr
    nlinarith [norm2_nonneg (u i)]
  have hs : (∑ i, norm2 (u i)) = Fintype.card α := by
    have he := congrArg Complex.re (h.2.2.1)
    rw [trace_blocks] at he
    simpa [Complex.re_sum,hu,trace_outer] using he
  have hz : (∑ i : α, (1-norm2 (u i))) = 0 := by simp [sum_sub_distrib,hs]
  refine ⟨u,fun i => ⟨hu i,?_⟩⟩
  have hi := (sum_eq_zero_iff_of_nonneg (fun i _ => sub_nonneg.mpr (ht i))).mp hz i (mem_univ _)
  linarith

theorem fixed_embed (H : Matrix (α × α) (α × α) ℂ) (h : reflectionHyp H)
    (u : α → α → ℂ) (hu : ∀ i, block H i i=outer (u i) ∧ norm2 (u i)=1) (i : α) :
    H *ᵥ embed i (u i)=embed i (u i) := by
  have hq : quad (1-H) (embed i (u i))=0 := by
    rw [quad_sub,quad_one,norm2_embed,quad_embed,(hu i).1,quad_outer,(hu i).2]
    norm_num
  rw [quad_eq_dot] at hq
  have hz := h.2.2.2.2.dotProduct_mulVec_zero_iff.mp hq
  rw [sub_mulVec,one_mulVec,sub_eq_zero] at hz
  exact hz.symm

theorem offdiag_ann (H : Matrix (α × α) (α × α) ℂ) (h : reflectionHyp H)
    (u : α → α → ℂ) (hu : ∀ i, block H i i=outer (u i) ∧ norm2 (u i)=1)
    (i j : α) (hij : i≠j) : block H i j *ᵥ u j = 0 := by
  have he := fixed_embed H h u hu j
  funext a
  have e := congrFun he (i,a)
  rw [mulVec_embed] at e
  simpa [embed,hij] using e

theorem quad_adj (A : Matrix α α ℂ) (y : α → ℂ) : quad Aᴴ y = conj (quad A y) := by
  rw [quad_eq_ip,quad_eq_ip,ip_conj,ip_mulVec_adj,conjTranspose_conjTranspose]

theorem block_ann (H : Matrix (α × α) (α × α) ℂ) (h : reflectionHyp H)
    (u : α → α → ℂ) (hu : ∀ i, block H i i=outer (u i) ∧ norm2 (u i)=1)
    (i j : α) (v : α → ℂ) (hv : ip (u i) v=0) : block H i j *ᵥ v=0 := by
  by_cases hij : i=j
  · subst j; rw [(hu i).1,outer_mulVec,hv,zero_smul]
  · have hr : ∀ w, ip (u i) (block H i j *ᵥ w)=0 := by
      intro w
      rw [ip_mulVec_adj,block_adj H h.1,offdiag_ann H h u hu j i (Ne.symm hij)]
      simp [ip]
    have hquad : ∀ w, ip (u i) w=0 → quad (block H i j) w=0 := by
      intro w hw
      have hz : quad (block H i i) w=0 := by
        rw [(hu i).1,quad_eq_ip,outer_mulVec,hw,zero_smul]; simp [ip]
      have he := quad_vanish_of_block H h.1 h.2.2.2.1 i j w hz
      rw [← block_adj H h.1 i j,quad_adj] at he
      have hc := congrArg conj he
      simpa using hc
    exact annihilate_orthogonal _ _ hr hquad v hv

theorem ip_single_left (i : α) (v : α → ℂ) : ip (Pi.single i 1) v=v i := by
  simp [ip,dotProduct,Pi.star_apply,Pi.single_apply,apply_ite conj,ite_mul]

theorem ip_single_right (i : α) (v : α → ℂ) : ip v (Pi.single i 1)=conj (v i) := by
  simp [ip,dotProduct,Pi.star_apply,Pi.single_apply,mul_ite]

theorem rankone_block_factor (B : Matrix α α ℂ) (u v : α → ℂ)
    (hu : norm2 u=1) (hv : norm2 v=1)
    (ha : ∀ w, ip u w=0 → B *ᵥ w=0)
    (hb : ∀ w, ip v w=0 → Bᴴ *ᵥ w=0) :
    ∃ c : ℂ, ∀ a b, B a b=c * v a * conj (u b) := by
  let c := ip (Bᴴ *ᵥ v) u
  have he : B *ᵥ u = c • v := by
    funext a
    rw [← ip_single_left a (B *ᵥ u), ip_mulVec_adj,
      factor_through_line Bᴴ v hv hb,ip_smul_left,ip_single_right]
    simp [Pi.smul_apply,smul_eq_mul,c,mul_comm]
  refine ⟨c,fun a b => ?_⟩
  have hf := congrFun (factor_through_line B u hu ha (Pi.single b 1)) a
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col, ip_single_right, he] at hf
  simp only [Pi.smul_apply,smul_eq_mul] at hf
  change B a b = conj (u b) * (c * v a) at hf
  rw [hf]
  ring

theorem reflection_block_factors (H : Matrix (α × α) (α × α) ℂ) (h : reflectionHyp H) :
    ∃ (u : α → α → ℂ) (c : α → α → ℂ),
      (∀ i, block H i i=outer (u i) ∧ norm2 (u i)=1) ∧
      (∀ i j a b, H (i,a) (j,b)=c i j * u j a * conj (u i b)) := by
  obtain ⟨u,hu⟩ := diag_unit_vectors H h
  have he (i j : α) : ∃ c : ℂ, ∀ a b, block H i j a b=c * u j a * conj (u i b) := by
    apply rankone_block_factor _ _ _ (hu i).2 (hu j).2 (block_ann H h u hu i j)
    rw [block_adj H h.1]
    exact block_ann H h u hu j i
  choose c hc using he
  exact ⟨u,c,hu,hc⟩

end
end SongChen
