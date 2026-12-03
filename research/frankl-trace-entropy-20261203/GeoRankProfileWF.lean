import VariableGeoMarkerWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklGeo
open FranklJoinImage FranklWeighted
variable {I J V : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]

/-- Repeating a labelled UC fibre does not enlarge the join beyond the
join on the set of distinct labels. -/
theorem cross_map_subset (W:I→Finset (Finset V)) (huc:∀ i,UnionClosed (W i))
    (hne:∀ i,(W i).Nonempty) (X:J→Finset (Finset V))
    (f:J→I) (S:Finset J) (heq:∀ j∈S,X j=W (f j)) :
    cross X S ⊆ cross W (S.image f) := by
  classical
  intro R hR
  obtain ⟨a,rfl⟩:=mem_cross.mp hR
  let D (i:I) := S.filter (fun j=>f j=i)
  let b (i:I) : ↥(W i) := if hi:(D i).Nonempty then
    ⟨(D i).biUnion (fun j=>(a j).val),uc_biUnion _ (huc i) _
      hi _ (fun j hj=>by
        have h:=Finset.mem_filter.mp hj
        rw [←h.2,←heq j h.1]; exact (a j).prop)⟩
    else ⟨(hne i).choose,(hne i).choose_spec⟩
  apply mem_cross.mpr ⟨b,?_⟩
  ext x
  simp only [Finset.mem_biUnion,Finset.mem_image]
  constructor
  · rintro ⟨i,⟨j,hj,rfl⟩,hx⟩
    have hi:(D (f j)).Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,rfl⟩⟩
    have hh:x∈(D (f j)).biUnion (fun j=>(a j).val) := by simpa [b,hi] using hx
    obtain ⟨k,hk,hxk⟩:=Finset.mem_biUnion.mp hh
    exact ⟨k,(Finset.mem_filter.mp hk).1,hxk⟩
  · rintro ⟨j,hj,hx⟩
    have hi:(D (f j)).Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,rfl⟩⟩
    refine ⟨f j,⟨j,hj,rfl⟩,?_⟩
    have hh:x∈(D (f j)).biUnion (fun j=>(a j).val) :=
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,rfl⟩,hx⟩
    simpa [b,hi] using hh

/-- Universal geometric mean rank constraint for arbitrary labelled UC
fibres all of whose multiway joins have cardinality at most M. -/
theorem rank_profile_transfer (noEmpty:Bool) (c p:ℝ) (hc:0<c) (hc1:c<1)
    (hp:0≤p) (hpc:p<c) (hu:UniformBound noEmpty c)
    (W:I→Finset (Finset V)) (hI:0<Fintype.card I)
    (huc:∀ i,UnionClosed (W i)) (hne:∀ i,(W i).Nonempty)
    (M:ℕ) (hcap:∀ S:Finset I,S.Nonempty→(cross W S).card≤M)
    (hprofile:∀ x:V,(∑ i:I,rate (W i) x)≤p*Fintype.card I) :
    (∑ i:I,Real.log ((W i).card:ℝ))/Fintype.card I ≤
      ((1-c)/(1-p))*Real.log (M:ℝ) := by
  classical
  let L := (∑ i:I,Real.log ((W i).card:ℝ))/Fintype.card I
  let C := Real.log (M:ℝ)
  have hIR : 0<(Fintype.card I:ℝ) := by exact_mod_cast hI
  have hcard (i:I) : (W i).card≤M := by
    have h:=hcap {i} (Finset.singleton_nonempty i)
    rwa [cross_single W hne i] at h
  have hMC : 1≤M := by
    have hnon:Nonempty I := Fintype.card_pos_iff.mp hI
    let i := hnon.some
    exact (Finset.card_pos.mpr (hne i)).trans_le (hcard i)
  have hC : 0≤C := Real.log_nonneg (by exact_mod_cast hMC)
  have hLC : L≤C := by
    dsimp [L]
    rw [div_le_iff₀ hIR]
    have h (i:I) : Real.log ((W i).card:ℝ)≤C :=
      Real.log_le_log (by exact_mod_cast Finset.card_pos.mpr (hne i)) (by exact_mod_cast hcard i)
    calc
      _ ≤ ∑ _i:I,C := Finset.sum_le_sum (fun i _=>h i)
      _ = _ := by simp [mul_comm]
  change L≤((1-c)/(1-p))*C
  by_contra fail
  push Not at fail
  have hp1 : 0<1-p := by linarith
  have hL : 0<L := (mul_nonneg (div_nonneg (by linarith) hp1.le) hC).trans_lt fail
  have hM : 1<M := by
    have hh : 1<(M:ℝ) := (Real.log_pos_iff (by positivity)).1 (hL.trans_le hLC)
    exact_mod_cast hh
  let d := C-L
  have hd : 0≤d := sub_nonneg.mpr hLC
  have hineq : d*(1-c)<L*(c-p) := by
    have h := (div_lt_iff₀ hp1).mp (show (1-c)*C/(1-p)<L by rw [mul_div_right_comm]; exact fail)
    dsimp [d]; nlinarith
  obtain ⟨b,n,hnpos,hnb,hcontract,hsel0,hpr0⟩ :=
    choose_counts c p L d hc hc1 hp hpc hL hd hineq
  let B:Finset (Fin b) := Finset.univ.filter (fun i=>i.val<n)
  have hB:B.card=n := by dsimp [B]; rw [Fin.card_filter_val_lt,min_eq_right hnb]
  let T : Finset (Fin b × I) := B.product Finset.univ
  have hTcard : T.card=n*Fintype.card I := by simp [T,hB]
  have hT:T.Nonempty := Finset.card_pos.mp (by rw [hTcard]; positivity)
  let W' (j:Fin b × I) := if j.1∈B then W j.2 else {Finset.univ}
  have ht (j:Fin b×I) : j∈T↔j.1∈B := by simp [T]
  have hu' (j:Fin b×I) : UnionClosed (W' j) := by
    by_cases h:j.1∈B
    · simpa [W',h] using huc j.2
    · simp [W',h,UnionClosed]
  have hn' (j:Fin b×I) : (W' j).Nonempty := by
    by_cases h:j.1∈B
    · simpa [W',h] using hne j.2
    · simp [W',h]
  have hmark (j:Fin b×I) (h:j∉T) : W' j={Finset.univ} := by
    simp [W',show j.1∉B from fun hh=>h ((ht j).2 hh)]
  have hcap' (S:Finset (Fin b×I)) (hS:S.Nonempty) (hST:S⊆T) : (cross W' S).card≤M := by
    exact (Finset.card_le_card (cross_map_subset W huc hne W' Prod.snd S
      (fun j hj=>by simp [W',(ht j).1 (hST hj)]))).trans (hcap (S.image Prod.snd) (hS.image _))
  have hsum : (∑ i:I,Real.log ((W i).card:ℝ))=(Fintype.card I:ℝ)*L := by
    dsimp [L]; field_simp
  have havg : (∑ j∈T,Real.log ((W' j).card:ℝ))=(T.card:ℝ)*L := by
    change (∑ j∈B ×ˢ (Finset.univ:Finset I),Real.log ((W' j).card:ℝ)) = ((B ×ˢ (Finset.univ:Finset I)).card:ℝ)*L
    rw [Finset.sum_product,Finset.card_product]
    have hh (j:Fin b) (hj:j∈B) : (∑ i:I,Real.log ((W' (j,i)).card:ℝ))=(Fintype.card I:ℝ)*L := by
      simp [W',hj,hsum]
    rw [Finset.sum_congr rfl hh,Finset.sum_const,nsmul_eq_mul,Nat.cast_mul,Finset.card_univ]
    ring
  have hbR : 0<(b:ℝ) := by have h:0<b := hnpos.trans_le hnb; exact_mod_cast h
  have hcontract' : ((T.card:ℝ)/Fintype.card (Fin b×I))*Real.log (M:ℝ)<L := by
    rw [hTcard,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_mul]
    have hq: (n:ℝ)*Fintype.card I / ((b:ℝ)*Fintype.card I)=(n:ℝ)/b := by field_simp
    rw [hq]
    change (n:ℝ)/b*C<L
    have he:1+d/L=C/L := by dsimp [d]; field_simp; ring
    rw [he] at hcontract
    have h:(n:ℝ)/b*(C/L)<1 := hcontract
    rw [←mul_div_assoc,div_lt_one hL] at h
    exact h
  let ε := min (c*b-1) (c*b-((b:ℝ)-n*(1-p)+1))
  have heps:0<ε := lt_min (by linarith) (by linarith)
  have hsel':1+ε≤c*Fintype.card (Fin b×I) := by
    have he:=min_le_left (c*b-1) (c*b-((b:ℝ)-n*(1-p)+1))
    have he':1+ε≤c*b := by linarith
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    have h:1≤(Fintype.card I:ℝ) := by exact_mod_cast hI
    exact he'.trans (by nlinarith)
  have hpriv' (x:V) : (∑ j:Fin b×I,rate (W' j) x)+ε≤c*Fintype.card (Fin b×I) := by
    have hh (j:Fin b) : ∑ i:I,rate (W' (j,i)) x ≤
        ((Fintype.card I:ℝ)*(if j∈B then p else 1)) := by
      by_cases hj:j∈B
      · simpa [W',hj,mul_comm] using hprofile x
      · have h:=rate_le_one ({Finset.univ}:Finset (Finset V)) (by simp) x
        simp [W',hj,nsmul_eq_mul]
        have h0:0≤(Fintype.card I:ℝ) := by positivity
        nlinarith
    have hsum' : (∑ j:Fin b×I,rate (W' j) x) ≤
        (Fintype.card I:ℝ)*((b:ℝ)-n*(1-p)) := by
      rw [←Finset.univ_product_univ,Finset.sum_product]
      calc
        _ ≤ ∑ j:Fin b,(Fintype.card I:ℝ)*(if j∈B then p else 1) :=
          Finset.sum_le_sum (fun j _=>hh j)
        _ = _ := by
          rw [←Finset.mul_sum]
          congr 1
          have h (j:Fin b): (if j∈B then p else 1)=1-(if j∈B then (1-p) else 0) := by
            by_cases hj:j∈B <;> simp [hj]
          simp only [h,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
            nsmul_eq_mul,mul_one,Fintype.card_fin,←Finset.sum_filter]
          rw [show Finset.univ.filter (fun j:Fin b=>j∈B)=B by simp]
          simp [hB]
          ring
    have he:=min_le_right (c*b-1) (c*b-((b:ℝ)-n*(1-p)+1))
    have he' : (b:ℝ)-n*(1-p)+1+ε≤c*b := by linarith
    have h:1≤(Fintype.card I:ℝ) := by exact_mod_cast hI
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_right he' hIR.le,
      mul_nonneg (show 0≤(Fintype.card I:ℝ)-1 by linarith) (show 0≤ε by linarith)]
  obtain ⟨k,hUC,hNT,hE,hF⟩:=variable_marker_counterexample c ε L hc heps hL W' T M hM hT hu' hn' hmark hcap' havg hcontract' hsel' hpriv'
  obtain ⟨i,hi⟩:=@hu _ inferInstance (@instDecidableEqSum _ _ inferInstance inferInstance) _ hUC hNT (fun _=>hE)
  exact (not_lt_of_ge hi) (hF i)

#print axioms rank_profile_transfer
end FranklGeo
