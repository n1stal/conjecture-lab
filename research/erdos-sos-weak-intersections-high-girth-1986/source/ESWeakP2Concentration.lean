module
public import ESWeakP2AdaptiveStats

@[expose] public section
namespace ErdosSos1986.P2
open Finset
open scoped BigOperators Pointwise Classical

def noiseC : ℚ := 1/10^16
def noiseK : ℚ := 1/10^14
def noiseH : ℚ := 1/10^21
def bumpEta : ℚ := 1/10^20

theorem noiseC_pos : 0<noiseC := by norm_num [noiseC]
theorem noiseC_le_one : noiseC≤1 := by norm_num [noiseC]

theorem mean_indicator_member {n:ℕ} (A:Finset (Bits n)) :
    mean (ind (fun x=>x∈A))=density A := by
  rw [mean_ind]
  have h:(Finset.univ.filter (fun x:Bits n=>x∈A))=A:=by ext x; simp
  rw [h]

theorem noiseEval_indicator {n:ℕ} (p:Fin n→ℚ) (A:Finset (Bits n)) (x:Bits n) :
    noiseEval p (ind (fun y=>y∈A)) x=probNoise p (fun y=>x+y∈A) := by
  unfold noiseEval probNoise
  apply Finset.sum_congr rfl
  intro y _
  by_cases h:x+y∈A <;> simp [ind,h]

/-- The finite product perturbation result, by elementary conditional averaging
rather than imported probability theory. -/
theorem small_noise_concentration {n:ℕ} (A:Finset (Bits n))
    (hA:1/2-bumpEta≤density A) :
    ∃ Good:Finset (Bits n),1/2+bumpEta≤density Good ∧
      ∀x∈Good,∃p:Fin n→ℚ,(∀i,0≤p i ∧ p i≤1) ∧
        (∑i,(p i)^2)≤noiseK ∧ noiseH<probNoise p (fun y=>x+y∈A) := by
  let f:Bits n→ℚ:=ind (fun x=>x∈A)
  have hf:∀x,0≤f x∧f x≤1:=by
    intro x
    by_cases h:x∈A <;> simp [f,ind,h]
  have hm:mean f=density A:=mean_indicator_member A
  have hmf:1/2-bumpEta≤mean f:=hm.symm ▸ hA
  let st:=plan_stats noiseC_pos noiseC_le_one f hf
  let W:=result noiseC f
  let Dv:=drift noiseC f
  let B:=budget noiseC f
  let D:=mean Dv
  have hW (x:Bits n):0≤W x∧W x≤1:=result_bounds noiseC_pos noiseC_le_one hf x
  have hDv (x:Bits n):0≤Dv x:=st.drift_nonneg x
  have hB (x:Bits n):0≤B x:=by
    unfold B budget
    positivity
  have hD0:0≤D:=mean_nonneg hDv
  have hWmean:mean W=mean f+D:=by
    have hh:=drift_mean_eq noiseC_pos noiseC_le_one hf
    change mean W-mean f=D at hh
    linarith
  have hD1:D≤1:=by
    linarith [mean_le_one (fun x=>(hW x).2),mean_nonneg (fun x=>(hf x).1)]
  let BE : Bits n→Prop := fun x=>noiseK<B x
  let BW : Bits n→Prop := fun x=>W x≤noiseH
  let Good := (Finset.univ : Finset (Bits n)).filter (fun x=>B x≤noiseK ∧ noiseH<W x)
  let pe:=mean (ind BE)
  let pw:=mean (ind BW)
  have hepoint (x:Bits n):noiseK*ind BE x≤B x:=by
    by_cases h:BE x
    · simpa [ind,h] using (le_of_lt (show noiseK<B x from h))
    · simp [ind,h,hB x]
  have he:pe≤D/200:=by
    have h:=mean_mono hepoint
    rw [mean_mul] at h
    change noiseK*pe≤mean B at h
    have hb:mean B=noiseC*D/2:=st.budget_mean
    rw [hb] at h
    norm_num [noiseK,noiseC] at h
    linarith
  have hWpt (x:Bits n):W x≤1-(1-noiseH)*ind BW x:=by
    by_cases h:BW x
    · have hh:W x≤noiseH:=h
      simp only [ind,ite_eq_left h,mul_one]
      linarith
    · simpa [ind,h] using (hW x).2
  have hWfail:(1-noiseH)*pw≤1/2+bumpEta-D:=by
    have hh:=mean_mono hWpt
    rw [mean_sub,mean_const,mean_mul,hWmean] at hh
    change mean f+D≤1-(1-noiseH)*pw at hh
    linarith
  have hpw1:pw≤1:=mean_le_one (fun x=>by
    unfold ind
    split <;> norm_num)
  have hbad:pe+pw≤1/2-bumpEta:=by
    by_cases hsmall:D<noiseC/100
    · let Z:=fun x:Bits n=>W x-Dv x-mean f
      have hv:mean (fun x=>(Z x)^2)≤D/noiseC:=st.variance
      have hvc:mean (fun x=>(Z x)^2)<1/100:=by
        refine hv.trans_lt ?_
        exact (div_lt_iff₀ noiseC_pos).2 (by linarith)
      have hp (x:Bits n):(48/100:ℚ)^2*ind BW x≤(Z x)^2:=by
        by_cases hx:BW x
        · have hw:W x≤noiseH:=hx
          have hneg:48/100≤ -(Z x):=by
            dsimp [Z]
            norm_num [noiseH,bumpEta] at hw hmf
            linarith [hDv x]
          have hsq:(48/100:ℚ)^2≤ (-(Z x))^2 :=
            (sq_le_sq₀ (by norm_num) (by linarith)).mpr hneg
          simpa [ind,hx] using hsq
        · simp [ind,hx]
          positivity
      have hmz:=mean_mono hp
      rw [mean_mul] at hmz
      change (48/100:ℚ)^2*pw≤mean (fun x=>(Z x)^2) at hmz
      have hsmallpw:pw<1/20:=by nlinarith [hmz,hvc]
      norm_num [bumpEta]
      linarith [he,hD1,hsmallpw]
    · have hlarge:noiseC/100≤D:=le_of_not_gt hsmall
      have hη:100*bumpEta≤D:=by
        have heq:100*bumpEta=noiseC/100:=by norm_num [noiseC,bumpEta]
        simpa only [heq] using hlarge
      have hh:noiseH≤D/1000:=by
        have heq:noiseH=(noiseC/100)/1000:=by norm_num [noiseC,noiseH]
        rw [heq]
        exact div_le_div_of_nonneg_right hlarge (by norm_num)
      have hw:pw≤1/2+bumpEta-D+noiseH:=by
        nlinarith [hWfail,mul_le_mul_of_nonneg_left hpw1 (by norm_num [noiseH]:0≤noiseH)]
      linarith [he,hw,hη,hh]
  have hgpoint (x:Bits n) :
      1 - ind BE x - ind BW x ≤ ind (fun z=>B z≤noiseK ∧ noiseH<W z) x := by
    dsimp [BE,BW]
    by_cases h₁ : noiseK < B x
    · have h₁' : ¬ B x≤noiseK := not_le_of_gt h₁
      by_cases h₂ : W x≤noiseH
      · simp [ind,h₁,h₂,h₁']
      · simp [ind,h₁,h₂,h₁']
    · have h₁' : B x≤noiseK := le_of_not_gt h₁
      by_cases h₂ : W x≤noiseH
      · have h₂' : ¬noiseH<W x := not_lt_of_ge h₂
        simp [ind,h₁,h₂,h₁',h₂']
      · have h₂' : noiseH<W x := lt_of_not_ge h₂
        simp [ind,h₁,h₂,h₁',h₂']
  have hgm:=mean_mono hgpoint
  have hNg:mean (ind (fun z:Bits n=>B z≤noiseK ∧ noiseH<W z))=density Good:=mean_ind _
  rw [mean_sub,mean_sub,mean_const,hNg] at hgm
  change 1-pe-pw≤density Good at hgm
  refine ⟨Good,by linarith,?_⟩
  intro x hx
  have hx':B x≤noiseK ∧ noiseH<W x:=(Finset.mem_filter.mp hx).2
  let p:=(makePlan noiseC n f x).p
  refine ⟨p,st.probs x,?_,?_⟩
  · exact hx'.1
  · rw [←noiseEval_indicator p A x]
    exact hx'.2

end ErdosSos1986.P2
