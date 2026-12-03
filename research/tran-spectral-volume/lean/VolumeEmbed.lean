module
public import VolumeBlocks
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
set_option maxHeartbeats 1200000
variable {A B:Type*}[Fintype A][Fintype B][DecidableEq A][DecidableEq B]

def emb(i:A):Matrix (A×B) B ℂ:=fun p b=>if p=(i,b) then 1 else 0

theorem emb_star_mul(i j:A):(emb (B:=B) i)ᴴ * emb (B:=B) j =
    if i=j then 1 else 0:=by
  ext b c
  by_cases h:i=j
  · subst j
    simp [emb,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
      Prod.mk.injEq,Complex.star_def,Matrix.one_apply,eq_comm]
  · simp [emb,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,
      Prod.mk.injEq,Complex.star_def,h,Ne.symm h]

theorem emb_self(i:A):(emb (B:=B) i)ᴴ * emb (B:=B) i=1:=by simp [emb_star_mul]

theorem emb_norm(i:A):‖emb (B:=B) i‖≤1:=by
  have h:=Matrix.l2_opNorm_conjTranspose_mul_self (emb (B:=B) i)
  rw [emb_self] at h
  have hh:‖(1:Matrix B B ℂ)‖≤1:=by
    rw [←Matrix.diagonal_one,Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (by simp)
  nlinarith [norm_nonneg (emb (B:=B) i)]

theorem emb_star_norm(i:A):‖(emb (B:=B) i)ᴴ‖≤1:=by rw [Matrix.l2_opNorm_conjTranspose];exact emb_norm i

theorem emb_proj_apply(i:A)(p q:A×B):
    ((emb (B:=B) i)*(emb (B:=B) i)ᴴ) p q=if p=q ∧ p.1=i then 1 else 0:=by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  by_cases ha:a=i <;> by_cases hc:c=i <;> by_cases hb:b=d <;>
    simp [emb,Matrix.mul_apply,Matrix.conjTranspose_apply,Prod.mk.injEq,Complex.star_def,ha,hc,hb,Ne.symm]

theorem sum_emb_proj: (∑i:A,(emb (B:=B) i)*(emb (B:=B) i)ᴴ)=(1:Bipartite A B):=by
  ext p q
  simp only [Matrix.sum_apply,emb_proj_apply,Matrix.one_apply]
  by_cases h:p=q <;> simp [h]

theorem block_emb(W:Bipartite A B)(i j:A):
    (emb (B:=B) i)ᴴ*W*emb (B:=B) j=block W i j:=by
  ext b c
  simp [emb,block,Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type,Prod.mk.injEq,Complex.star_def]

theorem embedded_apply(X:Matrix B B ℂ)(i j:A)(p q:A×B):
    ((emb (B:=B) i)*X*(emb (B:=B) j)ᴴ) p q=
      if p.1=i ∧ q.1=j then X p.2 q.2 else 0:=by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  by_cases ha:a=i <;> by_cases hc:c=j <;>
    simp [emb,Matrix.mul_apply,Matrix.conjTranspose_apply,Prod.mk.injEq,Complex.star_def,ha,hc]

theorem block_reconstruct(W:Bipartite A B):
    W=∑i:A,∑j:A,emb (B:=B) i*block W i j*(emb (B:=B) j)ᴴ:=by
  ext p q
  simp only [Matrix.sum_apply,embedded_apply,block]
  rw [sum_eq_single p.1]
  · rw [sum_eq_single q.1]
    · rcases p with ⟨a,b⟩;rcases q with ⟨c,d⟩;simp
    · intro j _ hj;simp [Ne.symm hj]
    · simp
  · intro i _ hi;simp [Ne.symm hi]
  · simp

theorem trace_block_product(S W:Bipartite A B):
    (S*W).trace=∑i:A,∑j:A,(block S j i*block W i j).trace:=by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,block]
  calc
    _=∑j:A,∑i:A,∑b:B,∑c:B,S (j,b) (i,c)*W (i,c) (j,b):=by
      apply sum_congr rfl;intro j _;rw [sum_comm]
    _=_:=by rw [sum_comm]

theorem block_star(S:Bipartite A B)(i j:A):(block S i j)ᴴ=block Sᴴ j i:=by
  ext b c
  rfl

theorem col_gram_sum(S:unitary (Bipartite A B))(j:A):
    (∑i:A,(block (S:Bipartite A B) i j)ᴴ*block (S:Bipartite A B) i j)=1:=by
  ext b c
  have h:(S:Bipartite A B)ᴴ*(S:Bipartite A B)=1:=S.property.1
  have e:=congrArg (fun M:Bipartite A B=>M (j,b) (j,c)) h
  simpa [Matrix.sum_apply,block,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Fintype.sum_prod_type,Matrix.one_apply] using e

/-- Norm of arbitrary square diagonal blocks assembled by the coordinate
embeddings. It is enough to assume each is bounded in Hermitian order. -/
theorem embedded_psd_mono {X Y:Matrix B B ℂ}(h:X≤Y)(i:A):
    emb (B:=B) i*X*(emb (B:=B) i)ᴴ≤emb (B:=B) i*Y*(emb (B:=B) i)ᴴ:=by
  apply Matrix.le_iff.mpr
  have hh: (Y-X).PosSemidef:=Matrix.le_iff.mp h
  have hp:=hh.mul_mul_conjTranspose_same (emb (B:=B) i)
  simpa only [Matrix.mul_sub,Matrix.sub_mul] using hp

theorem diagonal_assembly_le (X:A→Matrix B B ℂ)(b:ℝ)
    (h:∀i,X i≤algebraMap ℝ (Matrix B B ℂ) b):
    (∑i:A,emb (B:=B) i*X i*(emb (B:=B) i)ᴴ)≤algebraMap ℝ (Bipartite A B) b:=by
  have hh:=sum_le_sum (s:=univ) fun i _=>embedded_psd_mono (h i) i
  have sum_eq:(∑i:A,emb (B:=B) i*algebraMap ℝ (Matrix B B ℂ) b*(emb (B:=B) i)ᴴ)=
      algebraMap ℝ (Bipartite A B) b:=by
    simp only [Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,←Finset.smul_sum,sum_emb_proj]
  rw [←sum_eq]
  exact hh

#print axioms emb_star_mul
#print axioms block_reconstruct
#print axioms col_gram_sum
#print axioms diagonal_assembly_le
end
end AbsoluteVolume
