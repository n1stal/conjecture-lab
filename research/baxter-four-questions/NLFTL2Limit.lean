module
public import NLFTLp2
public import Mathlib.Topology.MetricSpace.Cauchy

@[expose] public section
noncomputable section
namespace BaxterNLFT
open scoped BigOperators ENNReal Topology
open Filter Set
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false

/-- The literal compact ordered product over all native sites -N,...,N. -/
def bilateralPair (F:FourierL2) (N:ℕ) : LoopPair :=
  block .compact (fun k=>F k) (-(N:ℤ)) (2*N+1)

def pairEmb (p:LoopPair) : FourierL2 × FourierL2 := (l2Emb p.a,l2Emb p.b)

theorem pairEmb_dist_sq (p q:LoopPair) :
    dist (pairEmb p) (pairEmb q)^2≤pairL2Sq (pairSub p q) := by
  obtain ⟨ha,hb⟩:=l2Emb_pair_component p q
  rw [dist_eq_norm,Prod.norm_def]
  change (max ‖l2Emb p.a-l2Emb q.a‖ ‖l2Emb p.b-l2Emb q.b‖)^2≤_
  rcases le_total ‖l2Emb p.a-l2Emb q.a‖ ‖l2Emb p.b-l2Emb q.b‖ with h|h
  · rw [max_eq_right h];exact hb
  · rw [max_eq_left h];exact ha

/-- Exact split into the added left end, common ordered interval, and
added right end. This is the actual product, not its logarithmic proxy. -/
theorem bilateral_split (F:FourierL2) (M N:ℕ) (hMN:N≤M) :
    bilateralPair F M =
      pairMul .compact (block .compact (fun k=>F k) (-(M:ℤ)) (M-N))
        (pairMul .compact (bilateralPair F N)
          (block .compact (fun k=>F k) ((N:ℤ)+1) (M-N))) := by
  have hl:(2*M+1:ℕ)=(M-N)+(2*N+1+(M-N)):=by omega
  have hk:((M-N:ℕ):ℤ)=(M:ℤ)-(N:ℤ):=Int.ofNat_sub hMN
  unfold bilateralPair
  rw [hl,block_add]
  rw [show -(M:ℤ)+((M-N:ℕ):ℤ)=-(N:ℤ) by rw [hk];ring,block_add]
  rw [show -(N:ℤ)+((2*N+1:ℕ):ℤ)=(N:ℤ)+1 by push_cast;ring]

lemma bilateral_det (F:FourierL2) (N:ℕ) :
    pairDet .compact (bilateralPair F N)=1 :=
  block_det .compact (fun k=>F k) _ _ (fun _=>admissible_compact _)

private def intervalIndex (lo:ℤ) : ℕ↪ℤ :=
  ⟨fun i=>lo+(i:ℤ),by
    intro i j h
    have he:(i:ℤ)=(j:ℤ):=add_left_cancel h
    exact_mod_cast he⟩
private def energyInterval (lo:ℤ) (len:ℕ) : Finset ℤ :=
  (Finset.range len).map (intervalIndex lo)
private lemma energyInterval_sum (F:FourierL2) (lo:ℤ) (len:ℕ) :
    (∑ k∈energyInterval lo len,‖F k‖^2)=blockEnergy (fun k=>F k) lo len := by
  rw [energyInterval,Finset.sum_map] <;> rfl

theorem blockEnergy_le_total (F:FourierL2) (lo:ℤ) (len:ℕ) :
    blockEnergy (fun k=>F k) lo len≤‖F‖^2 := by
  rw [←energyInterval_sum]
  exact l2_sum_sq_le F _

private theorem finite_tail (F:FourierL2) (η:ℝ) (hη:0<η) :
    ∃ S:Finset ℤ, ∀ T:Finset ℤ, Disjoint S T→(∑ k∈T,‖F k‖^2)<η := by
  classical
  have hs:Tendsto (fun S:Finset ℤ=>∑ k∈S,‖F k‖^2) atTop
      (𝓝 (∑' k:ℤ,‖F k‖^2)) := (l2_summable F).hasSum
  obtain ⟨S,hS⟩:=Metric.tendsto_atTop.mp hs η hη
  have hclose:=hS S le_rfl
  rw [Real.dist_eq] at hclose
  refine ⟨S,?_⟩
  intro T hdis
  have hle: (∑ k∈S∪T,‖F k‖^2)≤∑' k:ℤ,‖F k‖^2 :=
    (l2_summable F).sum_le_tsum _ (fun _ _=>by positivity)
  rw [Finset.sum_union hdis] at hle
  have hlow: -η<(∑ k∈S,‖F k‖^2)-(∑' k:ℤ,‖F k‖^2):=(abs_lt.mp hclose).1
  linarith

/-- Arbitrarily small square-mass tails, uniformly in both finite added
ends of every larger centered truncation. -/
theorem bilateral_tails_small (F:FourierL2) (η:ℝ) (hη:0<η) :
    ∃ N:ℕ,∀ M≥N,
      blockEnergy (fun k=>F k) (-(M:ℤ)) (M-N)<η ∧
      blockEnergy (fun k=>F k) ((N:ℤ)+1) (M-N)<η := by
  classical
  obtain ⟨S,hS⟩:=finite_tail F η hη
  let N:=S.sup Int.natAbs
  have hinside:∀ k∈S,-(N:ℤ)≤k ∧ k≤(N:ℤ) := by
    intro k hk
    have ha:k.natAbs≤N:=Finset.le_sup (f:=Int.natAbs) hk
    have hb:(k.natAbs:ℤ)≤(N:ℤ):=by exact_mod_cast ha
    rw [←Int.abs_eq_natAbs] at hb
    exact abs_le.mp hb
  refine ⟨N,?_⟩
  intro M hMN
  have hcast:((M-N:ℕ):ℤ)=(M:ℤ)-(N:ℤ):=Int.ofNat_sub hMN
  have hL:Disjoint S (energyInterval (-(M:ℤ)) (M-N)) := by
    apply Finset.disjoint_left.mpr
    intro k hkS hkL
    obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hkL
    have hii:i<M-N:=Finset.mem_range.mp hi
    have hiZ:(i:ℤ)<((M-N:ℕ):ℤ):=by exact_mod_cast hii
    have hn:-(N:ℤ)≤(intervalIndex (-(M:ℤ))) i:=(hinside _ hkS).1
    change -(N:ℤ)≤-(M:ℤ)+(i:ℤ) at hn
    omega
  have hR:Disjoint S (energyInterval ((N:ℤ)+1) (M-N)) := by
    apply Finset.disjoint_left.mpr
    intro k hkS hkR
    obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hkR
    have hn:(intervalIndex ((N:ℤ)+1)) i≤(N:ℤ):=(hinside _ hkS).2
    change (N:ℤ)+1+(i:ℤ)≤(N:ℤ) at hn
    omega
  exact ⟨by rw [←energyInterval_sum];exact hS _ hL,
    by rw [←energyInterval_sum];exact hS _ hR⟩

/-- The left/right compact unitary multiplication isometric identities
give a two-tail L² estimate for the complete native products. -/
theorem bilateral_dist_small (F:FourierL2) (M N:ℕ) (hMN:N≤M)
    (ε:ℝ) (hε:0<ε)
    (hL:blockEnergy (fun k=>F k) (-(M:ℤ)) (M-N)<ε^2/8)
    (hR:blockEnergy (fun k=>F k) ((N:ℤ)+1) (M-N)<ε^2/8) :
    dist (pairEmb (bilateralPair F M)) (pairEmb (bilateralPair F N))<ε := by
  let L:=block .compact (fun k=>F k) (-(M:ℤ)) (M-N)
  let P:=bilateralPair F N
  let R:=block .compact (fun k=>F k) ((N:ℤ)+1) (M-N)
  let Q:=pairMul .compact P R
  have hP:pairDet .compact P=1:=bilateral_det F N
  have hRu:pairDet .compact R=1:=
    block_det .compact (fun k=>F k) _ _ (fun _=>admissible_compact _)
  have hQ:pairDet .compact Q=1:=by
    dsimp [Q];rw [pairDet_mul,hP,hRu,mul_one]
  have hML:bilateralPair F M=pairMul .compact L Q:=bilateral_split F M N hMN
  have hleft:pairL2Sq (pairSub (pairMul .compact L Q) Q)=pairL2Sq (pairSub L pairOne):=by
    simpa only [one_pairMul] using pair_distance_right L pairOne Q hQ
  have hright:pairL2Sq (pairSub Q P)=pairL2Sq (pairSub R pairOne):=by
    simpa only [pairMul_one] using pair_distance_left R pairOne P hP
  have hLa:dist (pairEmb (pairMul .compact L Q)) (pairEmb Q)^2<
      (ε/2)^2:=by
    calc
      _ ≤ pairL2Sq (pairSub (pairMul .compact L Q) Q):=pairEmb_dist_sq _ _
      _ = pairL2Sq (pairSub L pairOne):=hleft
      _ ≤ 2*blockEnergy (fun k=>F k) (-(M:ℤ)) (M-N):=
        block_identity_distance_le _ _ _
      _ < _:=by linarith
  have hRa:dist (pairEmb Q) (pairEmb P)^2<(ε/2)^2:=by
    calc
      _ ≤ pairL2Sq (pairSub Q P):=pairEmb_dist_sq _ _
      _ = pairL2Sq (pairSub R pairOne):=hright
      _ ≤ 2*blockEnergy (fun k=>F k) ((N:ℤ)+1) (M-N):=
        block_identity_distance_le _ _ _
      _ < _:=by linarith
  have hl:dist (pairEmb (pairMul .compact L Q)) (pairEmb Q)<ε/2:=
    (sq_lt_sq₀ dist_nonneg (by positivity)).mp hLa
  have hr:dist (pairEmb Q) (pairEmb P)<ε/2:=
    (sq_lt_sq₀ dist_nonneg (by positivity)).mp hRa
  rw [hML]
  change dist (pairEmb (pairMul .compact L Q)) (pairEmb P)<ε
  exact (dist_triangle _ (pairEmb Q) _).trans_lt (by linarith)

theorem bilateral_L2_cauchy (F:FourierL2) :
    CauchySeq (fun N=>pairEmb (bilateralPair F N)) := by
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨N,hN⟩:=bilateral_tails_small F (ε^2/8) (by positivity)
  exact ⟨N,fun M hMN=>bilateral_dist_small F M N hMN ε hε (hN M hMN).1 (hN M hMN).2⟩

/-- Genuine bilateral finite products converge in the actual Fourier lp2
space, for every square-summable native potential. -/
theorem bilateral_L2_exists (F:FourierL2) :
    ∃ a b:FourierL2,
      Tendsto (fun N=>l2Emb (bilateralPair F N).a) atTop (𝓝 a) ∧
      Tendsto (fun N=>l2Emb (bilateralPair F N).b) atTop (𝓝 b) := by
  obtain ⟨x,hx⟩:=cauchySeq_tendsto_of_complete (bilateral_L2_cauchy F)
  exact ⟨x.1,x.2,(continuous_fst.tendsto x).comp hx,(continuous_snd.tendsto x).comp hx⟩

/-- Coordinate evaluation is continuous in the actual Fourier L² norm. -/
theorem l2_eval_tendsto {u:ℕ→FourierL2} {a:FourierL2}
    (h:Tendsto u atTop (𝓝 a)) (k:ℤ) :
    Tendsto (fun n=>u n k) atTop (𝓝 (a k)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N,hN⟩:=Metric.tendsto_atTop.mp h ε hε
  refine ⟨N,?_⟩
  intro n hn
  rw [dist_eq_norm]
  have hh:=l2_coordinate_le (u n-a) k
  change ‖u n k-a k‖≤‖u n-a‖ at hh
  exact hh.trans_lt (by simpa only [dist_eq_norm] using hN n hn)

theorem bilateral_L2_unit_norm (F:FourierL2) (a b:FourierL2)
    (ha:Tendsto (fun N=>l2Emb (bilateralPair F N).a) atTop (𝓝 a))
    (hb:Tendsto (fun N=>l2Emb (bilateralPair F N).b) atTop (𝓝 b)) :
    ‖a‖^2+‖b‖^2=1 := by
  have hc:=((ha.norm).pow 2).add ((hb.norm).pow 2)
  have he:∀ N:ℕ,‖l2Emb (bilateralPair F N).a‖^2+
      ‖l2Emb (bilateralPair F N).b‖^2=1:=by
    intro N
    rw [l2Emb_norm_sq,l2Emb_norm_sq]
    exact pairL2Sq_unit _ (bilateral_det F N)
  have hfun:(fun N:ℕ=>‖l2Emb (bilateralPair F N).a‖^2+
       ‖l2Emb (bilateralPair F N).b‖^2)=(fun _:ℕ=>(1:ℝ)):=funext he
  rw [hfun] at hc
  exact tendsto_nhds_unique hc tendsto_const_nhds

#print axioms bilateral_split
#print axioms bilateral_tails_small
#print axioms bilateral_L2_exists
#print axioms bilateral_L2_unit_norm
end BaxterNLFT
end
