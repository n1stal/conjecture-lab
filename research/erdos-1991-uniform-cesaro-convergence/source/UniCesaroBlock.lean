module
public import UniCesaroPool
public import UniCesaroExpectedBound
public import UniCesaroConcentration
public import UniCesaroPerturbFinal

@[expose] public section
noncomputable section
namespace Erdos1991Cesaro.Uniform
open Finset Polynomial Real Set Filter
open scoped BigOperators Classical Polynomial Topology

def blockRows (N:ℕ) := (i:Fin N)→Row (N+i.val)

def blockPrefix {N:ℕ}(X:blockRows N)(T:ℕ)
    (f:Domain→ℝ)(x:Domain):ℝ :=
  ∑ i∈(Finset.univ:Finset (Fin N)).filter (fun i=>i.val<T),interpEval (X i) f x

theorem block_index_sum {A:Type*}[AddCommMonoid A]{N T:ℕ}
    (hT:0<T)(hTN:T≤N)(F:ℕ→A) :
    ∑ i∈(Finset.univ:Finset (Fin N)).filter (fun i=>i.val<T),F (N+i.val) =
    ∑ n∈Finset.Icc N (N+T-1),F n := by
  classical
  let e : Fin N↪ℕ := ⟨fun i=>N+i.val,by
    intro i j h
    change N+i.val=N+j.val at h
    apply Fin.ext
    omega⟩
  have hm : ((Finset.univ:Finset (Fin N)).filter (fun i=>i.val<T)).map e =
      Finset.Icc N (N+T-1) := by
    ext n
    constructor
    · intro hn
      obtain ⟨i,hi,rfl⟩:=Finset.mem_map.mp hn
      have hi':i.val<T := (Finset.mem_filter.mp hi).2
      apply Finset.mem_Icc.mpr
      change N≤N+i.val ∧ N+i.val≤N+T-1
      omega
    · intro hn
      have h := Finset.mem_Icc.mp hn
      let i:Fin N:=⟨n-N,by omega⟩
      exact Finset.mem_map.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp[i];omega⟩,
        by change N+(n-N)=n; omega⟩
  rw [←hm,Finset.sum_map]
  rfl

theorem tupleAtom_degree {n M:ℕ}(σ:Fin n→Fin M)(b:Fin M) :
    (tupleAtomPoly σ b).natDegree≤n-1 := by
  unfold tupleAtomPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  unfold cardPoly
  rw [Lagrange.natDegree_basis (node_inj (tupleRow σ)).injOn (Finset.mem_univ i)]
  simp

theorem tupleAtom_perturb_bound {a C:ℝ}(ha':a<1/4)
    (hpert: ∀ {n:ℕ}(hn:2≤n)(R:Row n)(ξ:Fin n→ℝ),
      (∀i,node R i=Real.cos (ξ i)) →
      (∀i,|ξ i-chebAngle i|≤a*Real.pi/(n:ℝ))→
      ∀θ,θ∈Set.Icc 0 Real.pi→∀i:Fin n,
        |(cardPoly R i).eval (Real.cos θ)|≤C*(n:ℝ)^(1/8:ℝ)/(1+(n:ℝ)*|θ-ξ i|))
    (hC:0<C) {N n M:ℕ}(hN:2≤N)(hn:N≤n)(hn2:n<2*N)
    (σ:Fin n→Fin M)(hσ:NearTuple a σ)(b:Fin M)(θ:ℝ)(hθ:θ∈Set.Icc 0 Real.pi) :
    |(tupleAtomPoly σ b).eval (Real.cos θ)|≤
      (2*C)*(N:ℝ)^(1/8:ℝ)/(1+(N:ℝ)*|θ-chebAngle b|) := by
  have hσinj:=nearTuple_injective ha' hσ
  rcases tupleAtomPoly_eval_single hσinj b (Real.cos θ) with hh|⟨i,hi,he⟩
  · rw [hh.2,abs_zero]
    positivity
  rw [he]
  let ξ:Fin n→ℝ:=fun i=>chebAngle (σ i)
  have hnode:∀i,node (tupleRow σ) i=Real.cos (ξ i) := by
    intro j
    rw [show node (tupleRow σ) j=(tupleRow σ j:ℝ) by rfl,tupleRow_apply σ hσinj j]
    rfl
  have hh:=hpert (by omega:2≤n) (tupleRow σ) ξ hnode hσ θ hθ i
  change |(cardPoly (tupleRow σ) i).eval (Real.cos θ)|≤
    C*(n:ℝ)^(1/8:ℝ)/(1+(n:ℝ)*|θ-chebAngle (σ i)|) at hh
  rw [hi] at hh
  refine hh.trans ?_
  have hnR:(N:ℝ)≤(n:ℝ):=by exact_mod_cast hn
  have hnR2:(n:ℝ)≤2*(N:ℝ):=by exact_mod_cast hn2.le
  have hp : (n:ℝ)^(1/8:ℝ)≤2*(N:ℝ)^(1/8:ℝ) := by
    calc
      _≤(2*(N:ℝ))^(1/8:ℝ) := Real.rpow_le_rpow (by positivity) hnR2 (by norm_num)
      _=(2:ℝ)^(1/8:ℝ)*(N:ℝ)^(1/8:ℝ) := Real.mul_rpow (by norm_num) (by positivity)
      _≤_ := by
        gcongr
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(2:ℝ)) (by norm_num:(1/8:ℝ)≤1)
  have hden:1+(N:ℝ)*|θ-chebAngle b|≤1+(n:ℝ)*|θ-chebAngle b| := by gcongr
  calc
    _ ≤ (2*C)*(N:ℝ)^(1/8:ℝ)/(1+(n:ℝ)*|θ-chebAngle b|) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hp hC.le]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hden

/-- The actual discrepancy evaluation is a finite weighted sum of the
shared atom coefficient errors. -/
theorem block_discrepancy_eval {a:ℝ}{N M:ℕ}
    (law:∀i:Fin N,RowLaw a (N+i.val) M)
    (σ:∀i:Fin N,Fin (N+i.val)→Fin M)
    (hinj:∀i,Function.Injective (σ i))
    (T:ℕ)(f:Domain→ℝ)(x:Domain) :
    blockPrefix (fun i=>tupleRow (σ i)) T f x -
      (∑i∈(Finset.univ:Finset (Fin N)).filter (fun i=>i.val<T),
        lawEval (law i) (fun b=>f (chebRow M b)) (x:ℝ))
    =
    ∑b:Fin M,f (chebRow M b)*
      (partialDiscrepancy (fun i=> (law i).mass)
        (fun _ τ b=>tupleAtomPoly τ b) σ T b).eval (x:ℝ) := by
  unfold blockPrefix
  rw [←Finset.sum_sub_distrib]
  have he : ∀ i:Fin N,interpEval (tupleRow (σ i)) f x -
      lawEval (law i) (fun b=>f (chebRow M b)) (x:ℝ) =
      ∑ b:Fin M,f (chebRow M b)*
        ((tupleAtomPoly (σ i) b).eval (x:ℝ)-(lawAtomPoly (law i) b).eval (x:ℝ)) := by
    intro i
    rw [tupleAtomPoly_interp (hinj i),lawEval,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [←Finset.mul_sum]
  congr 1
  simp [partialDiscrepancy,expectedCoeff,lawAtomPoly,Polynomial.eval_finsetSum,Polynomial.eval_sub]

theorem block_prefix_card_le {N T:ℕ}(hT:T≤N) :
    ((Finset.univ:Finset (Fin N)).filter (fun i=>i.val<T)).card≤N :=
  (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)

/-- For every sufficiently large integer block size there is one
deterministic collection of actual n-point rows, with all partial sums
bounded in the sup evaluation norm by K times the block size. -/
theorem exists_actual_blocks :
    ∃ K:ℝ,0<K ∧ ∃ N₀:ℕ,∀ N≥N₀,∃ X:blockRows N,
       (∀i:Fin N,∀j:Fin (N+i.val),|(node (X i) j)|<1) ∧
       ∀ T:ℕ,T≤N→∀ f:C(Domain,ℝ),∀ x:Domain,
         |blockPrefix X T f x|≤K*(N:ℝ)*‖f‖ := by
  obtain ⟨a,C,ha,ha',hC,hpert⟩:=perturb_cardinal_bound
  obtain ⟨w⟩:=exists_smooth_bump ha
  obtain ⟨K,hK,hIdeal⟩:=ideal_block_bound w ha ha'
  obtain ⟨Q,hQ,Nq,hpool⟩:=pool_eventual w ha ha'
  obtain ⟨Nc,hconc⟩:=exists_concentrated_block (2*C) (by positivity)
  refine ⟨K+2,by positivity,max 2 (max Nq Nc),?_⟩
  intro N hN
  have hN2:2≤N := by omega
  have hNq:Nq≤N := by omega
  have hNc:Nc≤N := by omega
  let M:=poolSize N
  obtain ⟨hNM,hMlo,hMhi⟩:=poolSize_bounds (by omega:1≤N)
  have hMpos:0<M := by dsimp[M];omega
  have hNR:0<(N:ℝ) := by positivity
  have hrowLaw : ∀ i:Fin N,∃ law:RowLaw a (N+i.val) M,
    ∀ f:Fin M→ℝ,∃ c:Fin (N+i.val)→ℝ,
      (∀ x:ℝ,lawEval law f x=∑ k,c k*(chebPoly k.val).eval x) ∧
      (∀j,∑ k,(∑b,bumpQ w (N+i.val) M j b*
        Real.cos ((k.val:ℝ)*chebAngle b))*c k=
        momentData (bumpQ w (N+i.val) M) f j) := by
    intro i
    have hi : N+i.val<2*N := by omega
    have hp:=hpool N hNq (N+i.val) (by omega) hi
    apply exists_rowLaw ha' (bumpQ w (N+i.val) M)
    · exact fun j b=>bumpQ_nonneg w j b
    · exact fun j=>bumpQ_row_pos w (by omega) hMpos hp.2.2.1 j
    · exact fun j b h=>bumpQ_near w j b h
  choose law hLaw using hrowLaw
  have hcenv : ∀i:Fin N,∀σ:Fin (N+i.val)→Fin M,∀b:Fin M,∀θ:ℝ,
     0<(law i).mass σ→θ∈Set.Icc 0 Real.pi→
     |(tupleAtomPoly σ b).eval (Real.cos θ)|≤
        (2*C)*(N:ℝ)^(1/8:ℝ)/(1+(N:ℝ)*|θ-chebAngle b|) := by
    intro i σ b θ hσ hθ
    exact tupleAtom_perturb_bound ha' hpert hC hN2 (by omega) (by omega)
       σ ((law i).near_of_pos σ hσ) b θ hθ
  obtain ⟨σ,hσpos,hDisc⟩:=hconc N hNc M hNM hMhi
    (Ω:=fun i=>Fin (N+i.val)→Fin M)
    (fun i=> (law i).mass) (fun i τ b=>tupleAtomPoly τ b)
    (fun i τ=>(law i).nonneg τ) (fun i=>(law i).total)
    hcenv (fun i τ b=>(tupleAtom_degree τ b).trans (by omega))
  let X:blockRows N:=fun i=>tupleRow (σ i)
  have hinj:∀i,Function.Injective (σ i) :=
    fun i=>nearTuple_injective ha' ((law i).near_of_pos _ (hσpos i))
  refine ⟨X,?_,?_⟩
  · intro i j
    change |node (tupleRow (σ i)) j|<1
    rw [show node (tupleRow (σ i)) j=(tupleRow (σ i) j:ℝ) by rfl,tupleRow_apply _ (hinj i)]
    change |Real.cos (chebAngle (σ i j))|<1
    have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (show 0≤(0:ℝ) by norm_num)
      (chebAngle_lt_pi (σ i j)).le (chebAngle_pos (σ i j))
    have h2 := Real.cos_lt_cos_of_nonneg_of_le_pi (chebAngle_pos (σ i j)).le le_rfl
      (chebAngle_lt_pi (σ i j))
    rw [Real.cos_zero] at h1
    rw [Real.cos_pi] at h2
    exact abs_lt.mpr ⟨h2,h1⟩
  intro T hT f x
  by_cases hT0:T=0
  · subst T
    simp [blockPrefix]
    positivity
  have hTpos:0<T := Nat.pos_of_ne_zero hT0
  let θ:=Real.arccos (x:ℝ)
  have hθ:θ∈Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _,Real.arccos_le_pi _⟩
  have hxcos:Real.cos θ=(x:ℝ) := Real.cos_arccos x.property.1 x.property.2
  let v:Fin M→ℝ:=fun b=>f (chebRow M b)
  have hv:∀b,|v b|≤‖f‖ := by
    intro b
    simpa [v,Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f (chebRow M b)
  let P:Finset (Fin N):=Finset.univ.filter (fun i=>i.val<T)
  let A:=∑i∈P,lawEval (law i) v (x:ℝ)
  let B:=∑i∈P,idealEval w (bumpQ w (N+i.val) M) v θ
  have hD:=hDisc T hT θ hθ
  rw [hxcos] at hD
  have hDiff1:|blockPrefix X T f x-A|≤(N:ℝ)*‖f‖ := by
    rw [show blockPrefix X T f x-A =
        ∑ b:Fin M,v b*(partialDiscrepancy (fun i=>(law i).mass)
          (fun i τ b=>tupleAtomPoly τ b) σ T b).eval (x:ℝ) by
      exact block_discrepancy_eval law σ hinj T f x]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑b:Fin M,‖f‖*|(partialDiscrepancy (fun i=>(law i).mass)
          (fun i τ b=>tupleAtomPoly τ b) σ T b).eval (x:ℝ)| := by
        apply Finset.sum_le_sum
        intro b _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hv b) (abs_nonneg _)
      _≤_ := by
        rw [←Finset.mul_sum,mul_comm (N:ℝ)]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg f)
        simpa using (div_le_iff₀ hNR).mp hD
  have hDiff2:|A-B|≤(N:ℝ)*‖f‖ := by
    dsimp[A,B]
    rw [←Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _≤∑i∈P,‖f‖ := by
        apply Finset.sum_le_sum
        intro i _
        obtain ⟨hi2,hiM,hiratio,hδ,hδ1,hsmall,hsmall2,hm⟩ :=
          hpool N hNq (N+i.val) (by omega) (by omega)
        rw [←hxcos]
        exact law_ideal_close w ha ha' (by omega)
          (bumpQ w (N+i.val) M) (law i)
          (Q*(((N+i.val:ℕ):ℝ)/(M:ℝ))^32) hδ hδ1
          (fun j b=>bumpQ_nonneg w j b) hm hsmall hsmall2 (hLaw i)
          v ‖f‖ (norm_nonneg f) hv θ
      _≤_ := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg f)
        exact_mod_cast block_prefix_card_le hT
  have hB:|B|≤K*(N:ℝ)*‖f‖ := by
    dsimp[B,P]
    rw [block_index_sum hTpos hT (fun n : ℕ => idealEval w (bumpQ w n M) v θ)]
    have hh := hIdeal hN2 hNM (by omega:N≤N+T-1) (by omega:N+T-1<2*N)
      v ‖f‖ (norm_nonneg f) hv θ
    rw [abs_div,abs_of_pos hNR] at hh
    have hm := (div_le_iff₀ hNR).mp hh
    nlinarith only [hm]
  have he:blockPrefix X T f x=(blockPrefix X T f x-A)+(A-B)+B := by ring
  rw [he]
  exact (abs_add_le _ _).trans (by
    have hh:=abs_add_le (blockPrefix X T f x-A) (A-B)
    linarith only [hh,hDiff1,hDiff2,hB])

#print axioms exists_actual_blocks
end Erdos1991Cesaro.Uniform
