module

public import EBMagic.ChannelBase

@[expose] public section

namespace EBMagic
open scoped BigOperators ComplexConjugate Matrix
set_option maxRecDepth 12000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
noncomputable def entryWeight (ψ:G→ℝ)(ρ:Op)(i j x k l:G):ℂ :=
  ((ψ (i+x)*ψ (j+x)*ψ (k+x)*ψ (l+x):ℝ):ℂ)*ρ l k
lemma branch_entry (ψ:G→ℝ)(ρ:Op)(i j x z:G):
  tracePair (prep ψ x z) ρ * prep ψ x z i j =
    ∑k:G,∑l:G,(ch z (k+l+(i+j)):ℂ)*entryWeight ψ ρ i j x k l:=by
  unfold tracePair
  simp_rw[Finset.sum_mul]
  apply Finset.sum_congr rfl;intro k _
  apply Finset.sum_congr rfl;intro l _
  rw[prep_entry ψ x z k l,prep_entry ψ x z i j,entryWeight,ch_add_right z (k+l) (i+j)]
  push_cast
  ring
lemma contract_char (ψ:G→ℝ)(ρ:Op)(i j x k l:G):
    (1/128:ℂ)*(∑z:G,(ch z (k+l+(i+j)):ℂ)*entryWeight ψ ρ i j x k l)=
      if l=k+i+j then entryWeight ψ ρ i j x k l else 0:=by
  rw[←Finset.sum_mul,←Complex.ofReal_sum,sum_ch_left]
  have hf:(k+l+(i+j)=0)↔l=k+i+j:=by
    rw[show k+l+(i+j)=l+(k+i+j) by ac_rfl,add_eq_zero_iff_eq]
  by_cases h:l=k+i+j
  · have h0:=hf.mpr h
    have hz:(if k+l+(i+j)=0 then (128:ℝ) else 0)=128:=by simp[h0]
    rw[hz]
    simp[h]
  · have h0: k+l+(i+j)≠0:= fun q=>h (hf.mp q)
    simp[h,h0]
lemma reorder_z (g:G→G→G→G→ℂ):
    (1/128:ℂ)*(∑x:G,∑z:G,∑k:G,∑l:G,g x z k l)=
      ∑x:G,∑k:G,∑l:G,(1/128:ℂ)*(∑z:G,g x z k l):=by
  rw[Finset.mul_sum]
  apply Finset.sum_congr rfl;intro x _
  rw[Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro k _
  rw[Finset.sum_comm,Finset.mul_sum]
lemma channel_entry_restricted (ψ:G→ℝ)(ρ:Op)(i j:G):
    channel ψ ρ i j = ∑x:G,∑k:G,entryWeight ψ ρ i j x k (k+i+j):=by
  unfold channel
  simp only[Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  simp_rw[branch_entry]
  rw[reorder_z (fun x z k l=> (ch z (k+l+(i+j)):ℂ)*entryWeight ψ ρ i j x k l)]
  simp_rw[contract_char]
  apply Finset.sum_congr rfl;intro x _
  apply Finset.sum_congr rfl;intro k _
  simp
noncomputable def corrWeight (ψ:G→ℝ)(i j a:G):ℝ :=
  ∑x:G,ψ (i+x)*ψ (j+x)*ψ (j+a+x)*ψ (i+a+x)
lemma reindex_k (ψ:G→ℝ)(ρ:Op)(i j x:G):
    (∑k:G,entryWeight ψ ρ i j x k (k+i+j))=
      ∑a:G,((ψ (i+x)*ψ (j+x)*ψ (j+a+x)*ψ (i+a+x):ℝ):ℂ)*ρ (i+a) (j+a):=by
  calc
    _=∑a:G,entryWeight ψ ρ i j x (a+j) (a+j+i+j):=
      (sum_shift (fun k=>entryWeight ψ ρ i j x k (k+i+j)) j).symm
    _=_:=by
      apply Finset.sum_congr rfl;intro a _
      have h1:a+j+i+j=i+a:=by rw[show a+j+i+j=(i+a)+(j+j) by ac_rfl,add_self,add_zero]
      rw[entryWeight,h1,add_comm a j]
lemma channel_entry_cov (ψ:G→ℝ)(ρ:Op)(i j:G):
    channel ψ ρ i j=∑a:G,(corrWeight ψ i j a:ℂ)*ρ (i+a) (j+a):=by
  rw[channel_entry_restricted]
  simp_rw[reindex_k]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl;intro a _
  rw[←Finset.sum_mul,←Complex.ofReal_sum]
  rfl
#print axioms channel_entry_cov
end EBMagic
