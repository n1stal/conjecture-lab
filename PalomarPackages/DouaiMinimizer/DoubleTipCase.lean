module
public import RidgeBodyPoints
public import TipClassifier
public import VerticalRidges
public import CircuitVolume
@[expose] public section

namespace DouaiSharp
open DouaiBarycentric DouaiStellar DouaiStar Finset Matrix
noncomputable section
variable {m:ℕ}

lemma skipTip_injective {k:ℕ} (j:Fin k) :
    Function.Injective (fun i:Fin k=>if i=j then Sum.inr () else Sum.inl i : Fin k→Fin k⊕Unit) := by
  intro i l h
  by_cases hi:i=j
  · subst i
    by_cases hl:l=j
    · exact hl.symm
    · simp [hl] at h
  · by_cases hl:l=j
    · subst l
      simp [hi] at h
    · simpa [hi,hl] using h

lemma skipTip_ne {k:ℕ} (j i:Fin k) :
    (if i=j then Sum.inr () else Sum.inl i : Fin k⊕Unit)≠Sum.inl j := by
  by_cases hi:i=j <;> simp [hi]

lemma scalar_dotZ_cast {n:ℕ} (u x:Fin n→ℤ) :
    scalar (castVec u) (castVec x)=(DouaiVariance.dotZ u x:ℝ) :=
  (dotZ_real u x).symm

lemma dotZ_to_dotProduct {n:ℕ} (u x:Fin n→ℤ) :
    DouaiVariance.dotZ u x=dotProduct u x := rfl

/-- The doubled final corner forces two distinct genuine long ridges and
their measured surplus exceeds the remaining square-score gap. -/
theorem double_tip_surplus (hm:2≤m) (P:ReflexiveHV (Fin (m+2)))
    (exp:∀ u∈P.normals,exposedAt P.normals u)
    (u:ℕ→Fin (m+2)→ℤ) (hu:∀ i<m+1,u i∈P.normals)
    (shell:∀ x:↥P.vertices,slackNum (m+1) (primalSlack u Subtype.val x)≤den (m+1))
    (v:Fin (m+1)→↥P.vertices) (w:↥P.vertices)
    (hne:w.val≠(v (Fin.last m)).val)
    (hv:∀ i:Fin (m+1),IsTip (k:=m+1) u Subtype.val i (v i))
    (hw:IsTip (k:=m+1) u Subtype.val m w)
    (gap:ℝ)
    (hgap:gap≤41/(16*(den (m+1):ℝ)^2))
    (hV:((m+2).factorial:ℝ)*HVolume P.normals (fun _=>1)≤2*(den (m+1):ℝ)^2) :
    gap≤edgeSurplus P.normals (ridgeMatrix P.normals) := by
  classical
  let k:=m+1
  let A:=P.normals
  let x:↥P.vertices→Fin (m+2)→ℤ:=Subtype.val
  let p:=Fin.last m
  let z:=verticalNormal k u
  let i0:Fin k:=⟨0,by dsimp [k];omega⟩
  let i1:Fin k:=⟨1,by dsimp [k];omega⟩
  have hhead (j:ℕ) (hj:j<k) (t:↥P.vertices) : DouaiVariance.dotZ (u j) (x t)≤1 := by
    have h:=P.vertex_bound (u j) (hu j hj) t.val t.property
    rw [scalar_dotZ_cast] at h
    exact_mod_cast h
  have hp0:i0≠p:=by intro h; have he:=congrArg Fin.val h; dsimp [i0,p,k] at he;omega
  have hp1:i1≠p:=by intro h; have he:=congrArg Fin.val h; dsimp [i1,p,k] at he;omega
  have fam:=vertical_tip_family (k:=k) u x hhead v p w hne
    (fun i=>(hv i).1) (fun i=>(hv i).2) hw.1 hw.2
  let t:Fin k⊕Unit→Fin (m+2)→ℤ:=fun i=>x (Sum.elim v (fun _=>w) i)
  have hLI:LinearIndependent ℝ (fun i=>castVec (t i)):=fam.1
  have htV:∀ i,t i∈P.vertices:=fun i=>(Sum.elim v (fun _=>w) i).property
  have htBody:∀i,castVec (t i)∈bodyOn A:=by
    intro i a ha
    exact P.vertex_bound a ha _ (htV i)
  have hight:∀i,scalar (castVec z) (castVec (t i))=1:=by
    intro i
    rw [scalar_dotZ_cast]
    exact_mod_cast fam.2.1 i
  have hy:∀ a∈P.vertices,scalar (castVec z) (castVec a)≤1:=by
    intro a ha
    have hh:=vertical_support (k:=k) u x hhead shell ⟨a,ha⟩
    rw [scalar_dotZ_cast]
    exact_mod_cast hh
  let e:Fin (m+2)≃Fin k⊕Unit:=Fintype.equivOfCardEq (by simp [k,Fintype.card_sum])
  have hz:z∈A:=supporting_normal_mem_linear P z hy (fun i=>t (e i)) (fun i=>htBody (e i))
    (fun i=>hight (e i)) (hLI.comp e e.injective)
  have hlen (i:Fin k) : syl (i:ℕ)≤latticeLength z (u i) :=
    vertical_length_bound i.isLt u x hhead (v i) (hv i).1 (hv i).2
  have hL0:2≤latticeLength z (u i0):=by
    have h:=hlen i0
    change syl 0≤latticeLength z (u i0) at h
    simpa [syl,den] using h
  have hL1:3≤latticeLength z (u i1):=by
    have h:=hlen i1
    change syl 1≤latticeLength z (u i1) at h
    simpa [syl,den] using h
  have hne0:z≠u i0:=by
    intro h
    have hz0:latticeLength z (u i0)=0:=by rw [←h];simp [latticeLength,Finset.gcd_eq_zero_iff]
    omega
  have hne1:z≠u i1:=by
    intro h
    have hz0:latticeLength z (u i1)=0:=by rw [←h];simp [latticeLength,Finset.gcd_eq_zero_iff]
    omega
  have hn01:u i0≠u i1:=by
    intro h
    have hA:=primalSlack_int u x (v i0) i0 (hhead _ i0.isLt (v i0))
    have hB:=primalSlack_int u x (v i0) i1 (hhead _ i1.isLt (v i0))
    rw [(hv i0).1] at hA
    have hx:(i1:ℕ)≠i0:=by dsimp [i1,i0];omega
    rw [(hv i0).2 _ i1.isLt hx,Nat.cast_zero] at hB
    rw [h] at hA
    have hh:(0:ℤ)<syl (i0:ℕ):=by exact_mod_cast syl_pos (i0:ℕ)
    omega
  let V:ℝ:=((m+2).factorial:ℝ)*HVolume A (fun _=>1)
  have hc:IsCompact (bodyOn A):=hv_compact P
  have hVp:0<V:=by dsimp [V]; exact mul_pos (by positivity) (volume_base_pos A hc)
  have hridge (j:Fin k) (hj:j≠p) (hne:z≠u j) :
      1≤ridgeMatrix A z (u j)*(latticeLength z (u j):ℝ)*V := by
    let f:Fin k→Fin k⊕Unit:=fun i=>if i=j then Sum.inr () else Sum.inl i
    let q:Fin (m+1)→Fin (m+2)→ℤ:=fun i=>t (f i)
    have hq:∀i,castVec (q i)∈bodyOn P.normals:=fun i=>htBody (f i)
    have hq1:∀i,dotProduct z (q i)=1:=by
      intro i
      rw [←dotZ_to_dotProduct]
      exact fam.2.1 (f i)
    have hq2:∀i,dotProduct (u j) (q i)=1:=by
      intro i
      rw [←dotZ_to_dotProduct]
      exact fam.2.2 j hj (f i) (skipTip_ne j i)
    have hqLI:LinearIndependent ℝ (fun i=>castVec (q i)):=hLI.comp f (skipTip_injective j)
    have h:=ridgeMatrix_lattice_lower_linear P A (Subset.refl _) rfl exp hz (hu j j.isLt) hne q hq hq1 hq2 hqLI
    unfold V
    simpa [mul_assoc] using h
  have h0:=hridge i0 hp0 hne0
  have h1:=hridge i1 hp1 hne1
  obtain ⟨_,_,_,_,hM⟩:=hv_weights_normalized P A (Subset.refl _) rfl exp
  have hsym (a b:Fin (m+2)→ℤ) (ha:a∈A) (hb:b∈A) : ridgeMatrix A a b=ridgeMatrix A b a:=by
    unfold ridgeMatrix
    rw [hessian_symmetric P A (Subset.refl _) rfl exp ha hb]
  -- The generic estimate only needs symmetry on the two selected pairs.
  let M:(Fin (m+2)→ℤ)→(Fin (m+2)→ℤ)→ℝ:=fun a b=>if a∈A∧b∈A then ridgeMatrix A a b else 0
  have hME (a b:Fin (m+2)→ℤ) (ha:a∈A) (hb:b∈A) : M a b=ridgeMatrix A a b:=by simp [M,ha,hb]
  have hmM (a:Fin (m+2)→ℤ) (ha:a∈A) (b:Fin (m+2)→ℤ) (hb:b∈A) (hab:a≠b) : 0≤M a b:=by
    rw [hME _ _ ha hb]
    exact hM a ha b hb hab
  have hsM (a b:Fin (m+2)→ℤ):M a b=M b a:=by
    by_cases ha:a∈A <;> by_cases hb:b∈A <;> simp [M,ha,hb,hsym]
  have h0M:1≤M z (u i0)*(latticeLength z (u i0):ℝ)*V:=by rw [hME _ _ hz (hu _ i0.isLt)];exact h0
  have h1M:1≤M z (u i1)*(latticeLength z (u i1):ℝ)*V:=by rw [hME _ _ hz (hu _ i1.isLt)];exact h1
  have hs:=edgeSurplus_two_ridges A M hmM hsM z (u i0) (u i1) hz (hu _ i0.isLt) (hu _ i1.isLt)
    hne0 hne1 hn01 V hVp hL0 hL1 h0M h1M
  have he:edgeSurplus A M=edgeSurplus A (ridgeMatrix A):=by
    unfold edgeSurplus
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro b hb
    rw [hME _ _ ha hb]
  rw [he] at hs
  have hH:0<(den k:ℝ):=by exact_mod_cast den_pos k
  have hVb:V≤2*(den k:ℝ)^2:=hV
  have h1:41/(16*(den k:ℝ)^2)≤20/(3*V):=by
    have hD:0<16*(den k:ℝ)^2:=by positivity
    have hDV:0<3*V:=by positivity
    rw [div_le_div_iff₀ hD hDV]
    nlinarith [hVb,sq_nonneg (den k:ℝ)]
  exact hgap.trans (h1.trans hs)

#print axioms double_tip_surplus
end
end DouaiSharp
