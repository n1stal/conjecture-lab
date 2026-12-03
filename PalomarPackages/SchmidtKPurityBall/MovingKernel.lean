module
public import KernelFace

@[expose] public section
open Matrix Finset Complex Filter
open scoped Topology ComplexOrder ComplexConjugate BigOperators
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {K : Type*} [Fintype K] [DecidableEq K]

theorem movingKernel [Nonempty K] {X:ℕ→Matrix K K ℂ} {q:K→ℂ}
    (hx:Tendsto X atTop (𝓝 (rayHole q))) (hpos:∀i,(X i).PosSemidef) (hq:linf q q=1) :
    ∃ (r:ℕ→ℝ) (v:ℕ→K→ℂ) (v0:K→ℂ) (σ:ℕ→ℕ),StrictMono σ ∧
    (∀i,0≤r i ∧ linf (v i) (v i)=1 ∧
      (X (σ i) - r i • (1:Matrix K K ℂ))*ᵥv i=0) ∧
    Tendsto (fun i=>X (σ i)-r i • (1:Matrix K K ℂ)) atTop (𝓝 (rayHole q)) ∧
    Tendsto v atTop (𝓝 v0) ∧ linf v0 v0=1 ∧ rayHole q*ᵥv0=0 := by
  choose r v hr using fun i=>eigenFloor (hpos i) q hq
  have low:Tendsto (fun i=>(ses (X i) q q).re) atTop (𝓝 0) := by
    have c := (Complex.continuous_re.comp ses_cont_triple).tendsto (rayHole q,q,q)
    have cp:Tendsto (fun i=>(X i,(q,q))) atTop (𝓝 (rayHole q,(q,q))) :=
      hx.prodMk_nhds tendsto_const_nhds
    simpa [Function.comp_def,ses,hole_null hq] using c.comp cp
  have rt:=squeeze_zero (fun i=>(hr i).1) (fun i=>(hr i).2.1) low
  have subh : Tendsto (fun i=>X i-r i • (1:Matrix K K ℂ)) atTop (𝓝 (rayHole q)) := by
    simpa using hx.sub (rt.smul (tendsto_const_nhds (x:=(1:Matrix K K ℂ))))
  obtain ⟨v0,_,σ,hs,vt⟩:=
    (isCompact_closedBall (0:K→ℂ) 1).tendsto_subseq (x:=v)
      (fun i=>show v i∈Metric.closedBall 0 1 from by
        simpa [Metric.mem_closedBall,dist_zero_right] using unit_sup_le (hr i).2.2.1)
  have yseq:=subh.comp hs.tendsto_atTop
  have vn:= (linf_cont_pair.tendsto (v0,v0)).comp (vt.prodMk_nhds vt)
  have hm:= (mulVec_cont_pair.tendsto (rayHole q,v0)).comp (yseq.prodMk_nhds vt)
  refine ⟨r∘σ,v∘σ,v0,σ,hs,fun i=>⟨(hr _).1,(hr _).2.2⟩,yseq,vt,?_,?_⟩
  · apply tendsto_nhds_unique vn
    change Tendsto (fun i=>linf (v (σ i)) (v (σ i))) atTop (𝓝 1)
    simpa only [fun i=>(hr i).2.2.1] using (tendsto_const_nhds (f:=atTop) (x:=(1:ℂ)))
  · apply tendsto_nhds_unique hm
    change Tendsto (fun i=>(X (σ i)-r (σ i) • (1:Matrix K K ℂ))*ᵥv (σ i)) atTop (𝓝 0)
    simpa only [fun i=>(hr i).2.2.2] using (tendsto_const_nhds (f:=atTop) (x:=(0:K→ℂ)))

theorem same_unit_hole {v q:K→ℂ} (hv:linf v v=1) (hq:linf q q=1)
    (hk:rayHole q*ᵥv=0) :
    rayHole v=rayHole q ∧ ∃c:ℂ,q=c • v := by
  rw [hole_mulVec,sub_eq_zero] at hk
  let a:=linf q v
  have ht:v=a • q:=hk
  have n:conj a*a=1 := by
    rw [ht] at hv
    rw [mul_comm (conj a) a]
    simpa [linf,star_smul,smul_dotProduct,dotProduct_smul,←mul_assoc,
      show star q ⬝ᵥ q=1 from hq] using hv
  refine ⟨?_,conj a,?_⟩
  · ext i j; simp [rayHole,ht,dyad_apply]
    linear_combination q i*conj (q j)*n
  · rw [ht,smul_smul,n,one_smul]
end
end PPTBoundary
