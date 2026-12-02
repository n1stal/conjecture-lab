module
public import Count
public import Distinct
public import FullDimension
@[expose] public section
open Finset Polynomial
namespace FSPrefix

abbrev Classes {L:ℕ} (m:Fin L→ℕ) := Σ i:Fin L,Fin (m i)
def sizeAt {L:ℕ} (m:Fin L→ℕ) (o:Classes m) :ℕ := lengthAt o.1.val

theorem sizes_positive {L:ℕ} (m:Fin L→ℕ) :∀ o,0<sizeAt m o :=by intro o; unfold sizeAt lengthAt; positivity

theorem classes_card {L:ℕ} (m:Fin L→ℕ) :Fintype.card (Classes m)=∑ i,m i :=by
  rw [Fintype.card_sigma]
  simp

theorem ground_size {L:ℕ} (m:Fin L→ℕ) :Fintype.card (Ground (sizeAt m))=∑ i,lengthAt i.val*m i :=by
  rw [ground_card,Fintype.sum_sigma]
  simp [sizeAt,mul_comm]

theorem repeated_prod {L:ℕ} (m:Fin L→ℕ) : (∏ o:Classes m,P (sizeAt m o))=Vpoly m :=by
  rw [Fintype.prod_sigma]
  simp [Vpoly,sizeAt]

theorem repeated_erase {L:ℕ} (m:Fin L→ℕ) (hm:∀ i,0<m i) (o:Classes m) :
    (∏ q∈univ.erase o,P (sizeAt m q))=
    (P (lengthAt o.1.val))^(m o.1-1)*∏ j∈univ.erase o.1,(P (lengthAt j.val))^(m j) :=by
  have hp:P (lengthAt o.1.val)≠0 :=by
    intro h
    have hcoef:=congrArg (fun p:QPoly=>p.coeff 0) h
    rw [P_const (lengthAt o.1.val) (sizes_positive m o),Polynomial.coeff_zero] at hcoef
    have hpos:(0:ℚ)<(lengthAt o.1.val:ℕ):=by exact_mod_cast (sizes_positive m o)
    exact hpos.ne' hcoef
  apply mul_left_cancel₀ hp
  rw [←V_div_factor m hm o.1,←repeated_prod]
  rw [mul_comm]
  change (∏ q∈univ.erase o,P (sizeAt m q))*P (sizeAt m o)=_
  exact prod_erase_mul _ _ (mem_univ o)

theorem repeated_poly {L:ℕ} (m:Fin L→ℕ) (hm:∀ i,0<m i):
    specPoly (sizeAt m)=Fpoly m :=by
  rw [spec_poly_eq,repeated_prod,classes_card,Fpoly]
  congr 1
  simp_rw [repeated_erase m hm]
  rw [Fintype.sum_sigma]
  unfold Wpoly
  apply sum_congr rfl
  intro i _
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [←Polynomial.C_eq_natCast]
  ring

/-- Arbitrarily long identical initial face-vector entries do not determine the
entire face-vector, even among connected matroids of equal rank and ground size. -/
theorem ferroni_schroeter_no_prefix (c:ℕ) :
    ∃ m n:Fin (2*c+4)→ℕ, ∃ M:Matroid (Ground (sizeAt m)), ∃ N:Matroid (Ground (sizeAt n)),
    CircuitConnected M ∧ CircuitConnected N ∧
    Module.finrank ℝ (affineSpan ℝ (BasePolytope M)).direction=Fintype.card (Ground (sizeAt m))-1 ∧
    Module.finrank ℝ (affineSpan ℝ (BasePolytope N)).direction=Fintype.card (Ground (sizeAt n))-1 ∧
    Fintype.card (Ground (sizeAt m))=Fintype.card (Ground (sizeAt n)) ∧ M.eRank=N.eRank ∧
    (∀ j<c,FCount M j=FCount N j) ∧ ∃ j,FCount M j≠FCount N j :=by
  obtain ⟨m,n,hmn,hs,hN,hprefix,hdiff⟩:=full_poly_collision c
  have hm:∀ i,0<m i:=fun i=>(hmn i).1
  have hn:∀ i,0<n i:=fun i=>(hmn i).2
  have hcm:2≤Fintype.card (Classes m) :=by
    rw [classes_card]
    have hh:(∑ _i:Fin (2*c+4),1)≤∑ i,m i:=sum_le_sum (fun i _=>hm i)
    simp at hh
    omega
  have hcn:2≤Fintype.card (Classes n) :=by rw [classes_card,←hs,←classes_card];exact hcm
  let M:=truncPartition (sizeAt m) (by omega)
  let N:=truncPartition (sizeAt n) (by omega)
  have hM:IsTruncPartition M:=truncPartition_model (sizeAt m) (by omega)
  have hN':IsTruncPartition N:=truncPartition_model (sizeAt n) (by omega)
  have hmcount (j:ℕ):(FCount M j:ℚ)=(Fpoly m).coeff j:=by rw [faceCount_eq hM (sizes_positive m) (by omega),repeated_poly m hm]
  have hncount (j:ℕ):(FCount N j:ℚ)=(Fpoly n).coeff j:=by rw [faceCount_eq hN' (sizes_positive n) (by omega),repeated_poly n hn]
  refine ⟨m,n,M,N,trunc_circuitConnected hM (sizes_positive m) hcm,trunc_circuitConnected hN' (sizes_positive n) hcn,
    trunc_full_dimension hM (sizes_positive m) hcm,trunc_full_dimension hN' (sizes_positive n) hcn,?_,?_,?_,?_⟩
  · rw [ground_size,ground_size,hN]
  · rw [trunc_rank hM (sizes_positive m) (by omega),trunc_rank hN' (sizes_positive n) (by omega),classes_card,classes_card,hs]
  · intro j hj
    exact_mod_cast ((hmcount j).trans ((hprefix j hj).trans (hncount j).symm))
  · by_contra h
    have h : ∀ j,FCount M j=FCount N j :=fun j=>not_ne_iff.mp (fun hj=>h ⟨j,hj⟩)
    apply hdiff
    ext j
    rw [←hmcount,←hncount,h j]

#print axioms ferroni_schroeter_no_prefix
end FSPrefix
