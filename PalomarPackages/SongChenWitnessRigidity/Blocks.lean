module
public import RankOne
@[expose] public section
open Matrix Finset Complex
open scoped BigOperators ComplexConjugate ComplexOrder
namespace SongChen
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]


theorem ip_self (u : α → ℂ) : ip u u = (norm2 u : ℂ) := by
  simp [ip, dotProduct, Pi.star_apply, norm2, mul_comm, Complex.mul_conj]

theorem ip_conj (u v : α → ℂ) : conj (ip u v) = ip v u := by
  simp [ip, dotProduct, Pi.star_apply, map_sum, map_mul, mul_comm]

theorem ip_add_left (u v w : α → ℂ) : ip (u+v) w = ip u w + ip v w := by
  simp [ip, dotProduct, Pi.star_apply, Pi.add_apply, map_add, add_mul, sum_add_distrib]

theorem ip_add_right (u v w : α → ℂ) : ip u (v+w) = ip u v + ip u w := by
  simp [ip, dotProduct, Pi.add_apply, mul_add, sum_add_distrib]

theorem ip_smul_left (c : ℂ) (u v : α → ℂ) : ip (c • u) v = conj c * ip u v := by
  simp [ip, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]

theorem ip_smul_right (c : ℂ) (u v : α → ℂ) : ip u (c • v) = c * ip u v := by
  simp [ip, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm, mul_left_comm]
  rw [Finset.mul_sum]
  apply sum_congr rfl; intro i _; ring

theorem ip_sub_right (u v w : α → ℂ) : ip u (v-w) = ip u v - ip u w := by
  simp [ip, dotProduct, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem ip_mulVec_adj (A : Matrix α α ℂ) (u v : α → ℂ) :
    ip u (A *ᵥ v) = ip (Aᴴ *ᵥ u) v := by
  simp [ip, dotProduct_mulVec, star_mulVec]

theorem norm2_zero_iff (u : α → ℂ) : norm2 u = 0 ↔ u=0 := by
  constructor
  · intro h
    apply funext; intro i
    have hi := (sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (u j))).mp h i (mem_univ _)
    exact Complex.normSq_eq_zero.mp hi
  · intro h; simp [h,norm2]

theorem outer_mulVec (u v : α → ℂ) : outer u *ᵥ v = (ip u v) • u := by
  funext i
  simp [outer_apply, Matrix.mulVec, dotProduct, ip, Pi.star_apply, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_assoc]
  ring

theorem quad_eq_ip (A : Matrix α α ℂ) (u : α → ℂ) : quad A u = ip u (A *ᵥ u) := quad_eq_dot A u

theorem quad_outer (u : α → ℂ) : quad (outer u) u = (norm2 u : ℂ)^2 := by
  rw [quad_eq_ip, outer_mulVec, ip_smul_right, ip_self, pow_two]

theorem quad_one (u : α → ℂ) : quad (1 : Matrix α α ℂ) u = (norm2 u : ℂ) := by
  rw [quad_eq_ip, one_mulVec, ip_self]

theorem quad_sub (A B : Matrix α α ℂ) (u : α → ℂ) : quad (A-B) u = quad A u - quad B u := by
  simp [quad_eq_ip, sub_mulVec, ip_sub_right]

def block (H : Matrix (α × β) (α × β) ℂ) (i j : α) : Matrix β β ℂ := fun a b => H (i,a) (j,b)
def embed (i : α) (u : β → ℂ) : α × β → ℂ := fun p => if p.1=i then u p.2 else 0

theorem block_basis (H : Matrix (α × β) (α × β) ℂ) (i : α) :
    compress H (Pi.single i 1) = block H i i := by
  ext a b; simp [compress, quad, Pi.single_apply, block, mul_ite, ite_mul]

theorem block_adj (H : Matrix (α × β) (α × β) ℂ) (hH : H.IsHermitian) (i j : α) :
    (block H i j)ᴴ = block H j i := by
  ext a b; exact hH.apply (j,a) (i,b)

theorem ip_embed (i : α) (u : β → ℂ) (v : α × β → ℂ) :
    ip (embed i u) v = ip u (fun b => v (i,b)) := by
  simp [ip, dotProduct, Pi.star_apply, embed, Fintype.sum_prod_type, apply_ite conj, mul_ite, ite_mul]

theorem mulVec_embed (H : Matrix (α × β) (α × β) ℂ) (i j : α) (u : β → ℂ) (a : β) :
    (H *ᵥ embed j u) (i,a) = (block H i j *ᵥ u) a := by
  simp [Matrix.mulVec, dotProduct, embed, block, Fintype.sum_prod_type, mul_ite]

theorem quad_embed (H : Matrix (α × β) (α × β) ℂ) (i : α) (u : β → ℂ) :
    quad H (embed i u) = quad (block H i i) u := by
  rw [quad_eq_ip, ip_embed, quad_eq_ip]
  congr 1; funext a; apply mulVec_embed

theorem norm2_embed (i : α) (u : β → ℂ) : norm2 (embed i u) = norm2 u := by
  simp [norm2, embed, Fintype.sum_prod_type, apply_ite Complex.normSq]

theorem trace_blocks (H : Matrix (α × β) (α × β) ℂ) : trace H = ∑ i : α, trace (block H i i) := by
  simp [trace, diag_apply, Fintype.sum_prod_type, block]

theorem norm2_unitary (H : Matrix α α ℂ) (hu : Hᴴ*H=1) (x : α → ℂ) : norm2 (H *ᵥ x) = norm2 x := by
  have he : ip (H *ᵥ x) (H *ᵥ x) = ip x x := by
    rw [ip_mulVec_adj, Matrix.mulVec_mulVec, hu, Matrix.one_mulVec]
  simp only [ip_self] at he
  exact_mod_cast he

theorem block_norm_le (H : Matrix (α × β) (α × β) ℂ) (hu : Hᴴ*H=1)
    (i j : α) (u : β → ℂ) : norm2 (block H i j *ᵥ u) ≤ norm2 u := by
  have he := norm2_unitary H hu (embed j u)
  rw [norm2_embed] at he
  rw [← he]
  unfold norm2
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ a : β, Complex.normSq ((H *ᵥ embed j u) (i,a)) := by
      apply sum_congr rfl; intro a _; rw [mulVec_embed]
    _ ≤ _ := Finset.single_le_sum (f := fun k : α => ∑ a : β, Complex.normSq ((H *ᵥ embed j u) (k,a))) (fun _k _ => sum_nonneg (fun _a _ => Complex.normSq_nonneg _)) (mem_univ i)

theorem quad_vanish_of_block (H : Matrix (α × β) (α × β) ℂ) (hH : H.IsHermitian) (hp : BP H)
    (i j : α) (y : β → ℂ) (hz : quad (block H i i) y = 0) : quad (block H j i) y = 0 := by
  let C := compress (flip H) y
  have hc : C.PosSemidef := compress_psd _ (hH.submatrix Prod.swap) (BP_flip H hp) y
  have hval : C i i = 0 := hz
  have hq : star (Pi.single i (1:ℂ) : α → ℂ) ⬝ᵥ (C *ᵥ Pi.single i 1) = 0 := by
    simp [Matrix.mulVec_single, dotProduct, Pi.single_apply, Matrix.col, hval]
  have hzero := hc.dotProduct_mulVec_zero_iff.mp hq
  have hj := congrFun hzero j
  simp only [Matrix.mulVec_single, Matrix.col, MulOpposite.op_one, one_smul, Pi.zero_apply] at hj
  exact hj

theorem annihilate_orthogonal (B : Matrix β β ℂ) (u : β → ℂ)
    (hrange : ∀ v, ip u (B *ᵥ v) = 0)
    (hquad : ∀ v, ip u v=0 → quad B v=0) (v : β → ℂ) (hv : ip u v=0) : B *ᵥ v=0 := by
  let w := B *ᵥ v
  have hw : ip u w=0 := hrange v
  have h1 := hquad v hv
  have h2 := hquad w hw
  have h3 := hquad (v+w) (by rw [ip_add_right,hv,hw,zero_add])
  have h4 := hquad (v+I • w) (by rw [ip_add_right,ip_smul_right,hv,hw,mul_zero,zero_add])
  rw [quad_eq_ip] at h1 h2 h3 h4
  simp only [mulVec_add, ip_add_left, ip_add_right, mulVec_smul, ip_smul_right, ip_smul_left, Complex.conj_I] at h3 h4
  have hcross : ip w (B *ᵥ v) = 0 := by
    rw [h1,h2] at h3 h4
    have he : (2*I) * ip w (B *ᵥ v)=0 := by linear_combination I*h3-h4
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
  apply (norm2_zero_iff _).mp
  have he : ip w w=0 := hcross
  rw [ip_self] at he
  exact_mod_cast he

theorem factor_through_line (B : Matrix β β ℂ) (u : β → ℂ) (hu : norm2 u=1)
    (hann : ∀ v, ip u v=0 → B *ᵥ v=0) (v : β → ℂ) :
    B *ᵥ v = (ip u v) • (B *ᵥ u) := by
  let w := v - (ip u v) • u
  have hw : ip u w=0 := by
    simp [w, ip_sub_right, ip_smul_right, ip_self, hu]
  have hz := hann w hw
  simp [w, mulVec_sub, mulVec_smul, sub_eq_zero] at hz
  exact hz

end
end SongChen
