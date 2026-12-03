module
public import VolumeSwap
@[expose] public section
open Finset Matrix Complex
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace AbsoluteVolume
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.style.haveILetI false
set_option linter.unnecessarySimpa false
set_option maxHeartbeats 2400000

def ascendingSwap(m n:ℕ)(i:Fin (physDim m n)):ℝ:=(mesPT_herm m n).eigenvalues₀ i.rev

theorem ascSwap_mono(m n:ℕ):Monotone (ascendingSwap m n):=fun i j hij=>
  (mesPT_herm m n).eigenvalues₀_antitone (Fin.rev_anti hij)
theorem ascSwap_trinary{m n:ℕ}(hmn:m≤ n)(i:Fin (physDim m n)):
    ascendingSwap m n i= -1∨ascendingSwap m n i=0∨ascendingSwap m n i=1:=by
  let p:Fin m×Fin n:=(coord m n).symm i.rev
  have e:ascendingSwap m n i=(mesPT_herm m n).eigenvalues p:=by
    unfold ascendingSwap Matrix.IsHermitian.eigenvalues
    congr 1
    change i.rev=coord m n p
    simp [p]
  rw [e]
  exact swap_eigenvalue_trinary hmn p

theorem swap_sum_comp{m n:ℕ}(h:ℝ→ℝ):
    (∑i:Fin (physDim m n),h (ascendingSwap m n i))=
    ∑p:Fin m×Fin n,h ((mesPT_herm m n).eigenvalues p):=by
  apply Fintype.sum_equiv ((Fin.revPerm : Equiv.Perm (Fin (physDim m n))).trans (coord m n).symm)
  intro i
  unfold ascendingSwap Matrix.IsHermitian.eigenvalues
  congr 2
  change i.rev=coord m n ((coord m n).symm i.rev)
  simp

theorem ascSwap_trace{m n:ℕ}(hmn:m≤ n):(∑i,ascendingSwap m n i)=m:=by
  change (∑i, id (ascendingSwap m n i))=_
  rw [swap_sum_comp]
  change (∑i,(mesPT_herm m n).eigenvalues i)=_
  rw [←trace_eigenvalues _ (mesPT_herm m n),swap_trace hmn]
theorem ascSwap_square_trace{m n:ℕ}(hmn:m≤ n):(∑i,(ascendingSwap m n i)^2)=(m:ℝ)^2:=by
  change (∑i,(fun x:ℝ=>x^2) (ascendingSwap m n i))=_
  rw [swap_sum_comp (m:=m) (n:=n) (fun x=>x^2)]
  rw [←trace_square_eigenvalues _ (mesPT_herm m n),swap_square_trace hmn]

theorem trinary_counts{J:Type*}[Fintype J](f:J→ℝ)(tr:∀i,f i = -1∨f i=0∨f i=1)
    (m:ℕ)(hs:∑i,f i=m)(hss:∑i,(f i)^2=(m:ℝ)^2):
    (univ.filter (fun i=>f i= -1)).card=negCount m ∧
    (univ.filter (fun i=>f i=1)).card=posCount m:=by
  classical
  let M:=univ.filter (fun i=>f i= -1)
  let P:=univ.filter (fun i=>f i=1)
  have s1:(∑i,f i)=(P.card:ℝ)-(M.card:ℝ):=by
    have e(i:J):f i=(if f i=1 then (1:ℝ) else 0)-(if f i= -1 then 1 else 0):=by
      rcases tr i with h|h|h <;> simp [h] <;> norm_num
    calc
      _=(∑i,((if f i=1 then (1:ℝ) else 0)-(if f i= -1 then 1 else 0))):=sum_congr rfl (fun i _=>e i)
      _=_:=by rw [Finset.sum_sub_distrib,Finset.sum_boole,Finset.sum_boole]
  have s2:(∑i,(f i)^2)=(P.card:ℝ)+(M.card:ℝ):=by
    have e(i:J):(f i)^2=(if f i=1 then (1:ℝ) else 0)+(if f i= -1 then 1 else 0):=by
      rcases tr i with h|h|h <;> simp [h] <;> norm_num
    calc
      _=(∑i,((if f i=1 then (1:ℝ) else 0)+(if f i= -1 then 1 else 0))):=sum_congr rfl (fun i _=>e i)
      _=_:=by rw [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_boole]
  rw [hs] at s1
  rw [hss] at s2
  have nq:(M.card:ℝ)=negCount m:=by
    rw [negCount_cast]
    linarith
  have pp:(P.card:ℝ)=posCount m:=by
    rw [posCount,Nat.cast_add,←nq]
    linarith
  exact ⟨Nat.cast_injective nq,Nat.cast_injective pp⟩

theorem trinary_sorted{D q p:ℕ}(hd:q+p≤ D)(f:Fin D→ℝ)(mono:Monotone f)
    (tri:∀i,f i= -1∨f i=0∨f i=1)
    (hq:(univ.filter (fun i=>f i= -1)).card=q)
    (hp:(univ.filter (fun i=>f i=1)).card=p)(i:Fin D):
    f i=if i.val<q then -1 else if i.val<D-p then 0 else 1:=by
  classical
  have lo(j:Fin D):-1≤ f j:=by rcases tri j with h|h|h <;> linarith
  have hi(j:Fin D):f j≤1:=by rcases tri j with h|h|h <;> linarith
  have negeq:f i= -1↔i.val<q:=by
    constructor
    · intro e
      have sub:Iic i⊆univ.filter (fun j=>f j= -1):=by
        intro j hj
        simp only [mem_filter,mem_univ,true_and]
        exact le_antisymm (by rw [←e];exact mono (mem_Iic.mp hj)) (lo j)
      have c:=card_le_card sub
      rw [Fin.card_Iic,hq] at c
      omega
    · intro h
      by_contra e
      have sub:univ.filter (fun j=>f j= -1)⊆Iio i:=by
        intro j hj
        simp only [mem_filter,mem_univ,true_and] at hj
        apply mem_Iio.mpr
        by_contra! hn
        have v:=mono hn
        rw [hj] at v
        exact e (le_antisymm v (lo i))
      have c:=card_le_card sub
      rw [Fin.card_Iio,hq] at c
      omega
  have poseq : Iff (f i = (1:ℝ)) (Nat.le (D - p) i.val) := by
    have iLt:=i.isLt
    constructor
    · intro e
      have sub:Ici i⊆univ.filter (fun j=>f j=1):=by
        intro j hj
        simp only [mem_filter,mem_univ,true_and]
        exact le_antisymm (hi j) (by rw [←e];exact mono (mem_Ici.mp hj))
      have c:=card_le_card sub
      rw [Fin.card_Ici,hp] at c
      have cc:=Nat.sub_le_iff_le_add.mp c
      exact Nat.sub_le_iff_le_add.mpr (by simpa [Nat.add_comm] using cc)
    · intro h
      by_contra e
      have sub:univ.filter (fun j=>f j=1)⊆Ioi i:=by
        intro j hj
        simp only [mem_filter,mem_univ,true_and] at hj
        apply mem_Ioi.mpr
        by_contra! hn
        have v:=mono hn
        rw [hj] at v
        exact e (le_antisymm (hi i) v)
      have c:=card_le_card sub
      rw [Fin.card_Ioi,hp] at c
      have hi1:i.val+1≤ D:=by omega
      have cc:=Nat.add_le_add_right c (i.val+1)
      rw [Nat.sub_sub,Nat.add_comm 1 i.val,Nat.sub_add_cancel hi1] at cc
      have hd':D≤ i.val+p:=Nat.sub_le_iff_le_add.mp h
      omega
  by_cases a:i.val<q
  · rw [ite_eq_left a];exact negeq.mpr a
  rw [ite_eq_right a]
  by_cases b:i.val<D-p
  · rw [ite_eq_left b]
    rcases tri i with e|e|e
    · exact False.elim (a (negeq.mp e))
    · exact e
    · exact False.elim (not_le.mpr b (poseq.mp e))
  · rw [ite_eq_right b]
    exact poseq.mpr (not_lt.mp b)

theorem ascSwap_profile{m n:ℕ}(hmn:m≤ n)(i:Fin (physDim m n)):
    ascendingSwap m n i=if i.val<negCount m then -1 else if i.val<physDim m n-posCount m then 0 else 1:=by
  classical
  have ds:negCount m+posCount m≤ physDim m n:=by rw [counts_sum,dim_eq];exact Nat.mul_le_mul_left m hmn
  obtain ⟨hq,hp⟩:=trinary_counts (ascendingSwap m n) (ascSwap_trinary hmn) m
    (ascSwap_trace hmn) (ascSwap_square_trace hmn)
  exact trinary_sorted ds _ (ascSwap_mono m n) (ascSwap_trinary hmn) hq hp i

/-- Exact cumulative sums of the ordered partial-transpose spectrum. -/
theorem ascSwap_prefix{m n j:ℕ}(hmn:m≤ n)(hj:j≤ physDim m n):
    (∑i:Fin (physDim m n),if i.val<j then ascendingSwap m n i else 0)=
    -gapH m (physDim m n) j:=by
  let D:=physDim m n
  let q:=negCount m
  let p:=posCount m
  have qp:q+p≤ D:=by dsimp [q,p,D];rw [counts_sum,dim_eq];exact Nat.mul_le_mul_left m hmn
  have p_eq:p=q+m:=rfl
  have point(i:Fin D):(if i.val<j then ascendingSwap m n i else 0)=
      (if i.val<j then (1:ℝ) else 0)-(if i.val<min j (D-p) then 1 else 0)-
        (if i.val<min j q then 1 else 0):=by
    rw [ascSwap_profile hmn]
    change (if i.val<j then (if i.val<q then -1 else if i.val<D-p then 0 else 1) else 0)=_
    by_cases hj':i.val<j <;> by_cases hq:i.val<q <;> by_cases hp:i.val<D-p <;>
      simp [hj',hq,hp,lt_min_iff] <;> try omega <;> norm_num
  simp_rw [point]
  simp only [Finset.sum_sub_distrib]
  rw [sum_fin_lt D j hj,sum_fin_lt D (min j (D-p)) (le_trans (min_le_left _ _) hj),
    sum_fin_lt D (min j q) (le_trans (min_le_left _ _) hj)]
  change (j:ℝ)-((min j (D-p):ℕ):ℝ)-((min j q:ℕ):ℝ) = -gapH m D j
  unfold gapH
  change (j:ℝ)-((min j (D-p):ℕ):ℝ)-((min j q:ℕ):ℝ) =
    -(if j<q then (j:ℝ) else if j≤ D-p then (q:ℝ) else (D:ℝ)-j-m)
  by_cases a:j<q
  · have b:j≤ D-p:=by omega
    rw [min_eq_left b,min_eq_left a.le,ite_eq_left a]
    ring
  rw [min_eq_right (not_lt.mp a),ite_eq_right a]
  by_cases b:j≤ D-p
  · rw [min_eq_left b,ite_eq_left b];ring
  · rw [min_eq_right (not_le.mp b).le,ite_eq_right b,Nat.cast_sub (by omega:p≤ D),p_eq,Nat.cast_add]
    ring

theorem ascSwap_gap_pair{m n:ℕ}(hmn:m≤ n)(b:ℝ)(g:Fin (physDim m n-1)→ℝ):
    (∑i,ascendingSwap m n i*gapSpectrum b g i)=(m:ℝ)*(b-gapB m (physDim m n) g):=by
  let D:=physDim m n
  let f:=ascendingSwap m n
  have e:(∑i,f i*gapSpectrum b g i)= b*(∑i,f i)+∑j,g j*(∑i:Fin D,if i.val<gapIndex j then f i else 0):=by
    unfold gapSpectrum
    simp only [mul_add,sum_add_distrib,Finset.mul_sum]
    rw [Finset.sum_comm (f:=fun i j=>f i*(if i.val<gapIndex j then g j else 0))]
    congr 1
    · apply sum_congr rfl;intro i _;ring
    · apply sum_congr rfl;intro j _
      apply sum_congr rfl;intro i _
      by_cases h:i.val<gapIndex j <;> simp [h] <;> ring
  rw [e]
  dsimp [f]
  rw [ascSwap_trace hmn]
  have eq:(∑j,g j*(∑i:Fin D,if i.val<gapIndex j then ascendingSwap m n i else 0))=
      -(m:ℝ)*gapB m D g:=by
    have pt(j:Fin (D-1)):(∑i:Fin D,if i.val<gapIndex j then ascendingSwap m n i else 0)=
        -gapH m D (gapIndex j):=ascSwap_prefix hmn (gapIndex_lt j).le
    simp_rw [pt]
    unfold gapB
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    have mp:(m:ℝ)≠0:=by
      by_contra h
      have hz:m=0:=Nat.cast_eq_zero.mp h
      have hd:physDim m n=0:=by simp [dim_eq,hz]
      have hi:=gapIndex_lt i
      omega
    field_simp
  rw [eq]
  ring

#print axioms ascSwap_profile
#print axioms ascSwap_prefix
#print axioms ascSwap_gap_pair
end
end AbsoluteVolume
