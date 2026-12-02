module
public import WorkspaceReuse
public import Solution
@[expose] public section
open scoped BigOperators Topology
open Filter Set
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace NoAncilla
noncomputable section
open QuantumGate

-- Each fixed clean batch can be reused with a fixed number of reserved output
-- copies, and one-copy bare preparation completes the residue and reserves.
theorem bare_from_clean_batch {n D B C : ℕ} {ψ : StateFactor.State n}
    (hn : 0<n) (hD : 0<D) (hb : prepCopies n ψ D B)
    (hc : BarePrep ψ C) :
    ∃ K R : ℕ, ∀ r ≥ K, bareCopies n ψ r ((r/D)*B+R) := by
  obtain ⟨K,hK⟩ := workspace_from_clean (m:=n) hn hb
  have hwork : workspaceCopies n ψ K D B := hK
  refine ⟨K,(K+D)*C,?_⟩
  intro r hr
  let k := (r-K)/D
  let j := (r-K)%D
  have h1 := workspaceCopies_mul hwork k
  have h2 := workspaceCopies_finalize h1 (bareCopies_all hc K)
  have h3 := bareCopies_add h2 (bareCopies_all hc j)
  have he : k*D+K+j=r := by
    have h := Nat.div_add_mod (r-K) D
    dsimp [k,j]
    rw [Nat.mul_comm ((r-K)/D) D]
    omega
  rw [he] at h3
  apply bare_mono h3
  have hk : k≤r/D := Nat.div_le_div_right (Nat.sub_le _ _)
  have hj : j<D := Nat.mod_lt _ hD
  calc
    _ = k*B + (K+j)*C := by ring
    _ ≤ (r/D)*B + (K+D)*C :=
      Nat.add_le_add (Nat.mul_le_mul_right _ hk) (Nat.mul_le_mul_right _ (by omega))

theorem bare_batch_amortized {n D B C : ℕ} {ψ : StateFactor.State n}
    (hn : 0<n) (hD : 0<D) (hb : prepCopies n ψ D B)
    (hc : BarePrep ψ C) :
    ∀ ε : ℝ, 0<ε → ∃ N : ℕ, ∀ r ≥ N, ∃ c : ℕ,
      bareCopies n ψ r c ∧ (c:ℝ)/r≤(B:ℝ)/D+ε := by
  obtain ⟨K,R,hK⟩ := bare_from_clean_batch hn hD hb hc
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt ((R:ℝ)/ε+1)
  refine ⟨max K N,?_⟩
  intro r hr
  have hrK : K≤r := (le_max_left _ _).trans hr
  have hrN : N≤r := (le_max_right _ _).trans hr
  refine ⟨(r/D)*B+R,hK r hrK,?_⟩
  have hrR : (R:ℝ)/ε<r := by
    have hh : (N:ℝ)≤(r:ℝ) := by exact_mod_cast hrN
    linarith
  have hrpos : 0<(r:ℝ) := lt_of_le_of_lt (by positivity) hrR
  have hDpos : 0<(D:ℝ) := by exact_mod_cast hD
  have hq : ((r/D:ℕ):ℝ)*D≤r := by exact_mod_cast Nat.div_mul_le_self r D
  have hq2 : ((r/D:ℕ):ℝ)≤r/D := (le_div_iff₀ hDpos).2 hq
  have hR : (R:ℝ)/r≤ε := (div_le_iff₀ hrpos).2 (by
    have := (div_lt_iff₀ hε).1 hrR
    nlinarith)
  push_cast
  rw [add_div]
  have hm : ((r/D:ℕ):ℝ)*B/r≤(B:ℝ)/D := by
    apply (div_le_iff₀ hrpos).2
    calc
      _ ≤ (r:ℝ)/D*B := mul_le_mul_of_nonneg_right hq2 (by positivity)
      _ = (B:ℝ)/D*r := by ring
  linarith

theorem bare_to_clean {W : Type} {p : State W} {c : ℕ} (h : BarePrep p c) :
    PrepCost p c := by
  classical
  obtain ⟨gs,hv,hc,he⟩ := h
  refine ⟨Empty,inferInstance,gs.map (Gate.map Function.Embedding.inl),?_,?_,?_⟩
  · intro g hg
    obtain ⟨g',hg',rfl⟩ := List.mem_map.mp hg
    exact Gate.map_valid _ _ (hv g' hg')
  · rwa [map_cost]
  · have hh : eval (gs.map (Gate.map (Function.Embedding.inl : W↪W⊕Empty))) (embedClean zeroBasis) = embedClean p := by
      rw [map_left_eval,he]
    convert hh using 1 <;> congr <;> exact Subsingleton.elim _ _

def bareCnotCost (n : ℕ) (ψ : StateFactor.State n) (r : ℕ) : ℕ :=
  sInf {c : ℕ | bareCopies n ψ r c}

theorem bareCnotCost_spec {n : ℕ} {ψ : StateFactor.State n}
    (h : ∃ C, BarePrep ψ C) (r : ℕ) : bareCopies n ψ r (bareCnotCost n ψ r) := by
  obtain ⟨C,hC⟩ := h
  exact @Nat.sInf_mem {c : ℕ | bareCopies n ψ r c} ⟨r*C,bareCopies_all hC r⟩

theorem bareCnotCost_le {n r c : ℕ} {ψ : StateFactor.State n}
    (h : bareCopies n ψ r c) : bareCnotCost n ψ r≤c :=
  Nat.sInf_le h

theorem clean_le_bare {n : ℕ} {ψ : StateFactor.State n}
    (h : ∃ C,BarePrep ψ C) (r : ℕ) :
    cnotCost n ψ r≤bareCnotCost n ψ r :=
  Nat.sInf_le (bare_to_clean (bareCnotCost_spec h r))

-- The least bare circuit cost and least clean-ancillary circuit cost
-- have the very same asymptotic cost per output copy.
theorem no_extra_ancilla_same_limit (n : ℕ) (hn : 0<n)
    (ψ : StateFactor.State n) (h : ∑ x, ‖ψ x‖^2=1) :
    Tendsto (fun r:ℕ => (bareCnotCost n ψ r:ℝ)/r) atTop
      (𝓝 (sInf (ratioSet n ψ h))) := by
  let L := sInf (ratioSet n ψ h)
  obtain ⟨C,hC⟩ := bare_prep_single n hn ψ h
  have hlower (r : ℕ) (hr : 0<r) : L≤(bareCnotCost n ψ r:ℝ)/r := by
    calc
      _ ≤ (minCost n ψ h r:ℝ)/r := csInf_le (ratioSet_bddBelow n ψ h) ⟨r,hr,rfl⟩
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast (cnotCost_eq_minCost n ψ h r) ▸ clean_le_bare ⟨C,hC⟩ r
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [eventually_ge_atTop (1:ℕ)] with r hr
    exact ha.trans_le (hlower r (by omega))
  · intro a ha
    have hmid : L<(a+L)/2 := by linarith
    obtain ⟨v,⟨D,hD,rfl⟩,hv⟩ := exists_lt_of_csInf_lt (ratioSet_nonempty n ψ h) hmid
    let ε : ℝ := (a-L)/2
    have hε : 0<ε := by dsimp [ε]; linarith
    obtain ⟨N,hN⟩ := bare_batch_amortized hn hD (minCost_spec n ψ h D) hC ε hε
    filter_upwards [eventually_ge_atTop N] with r hr
    obtain ⟨c,hc,hcr⟩ := hN r hr
    have hm : (bareCnotCost n ψ r:ℝ)/r≤(c:ℝ)/r := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast bareCnotCost_le hc
    dsimp [ε] at hcr
    linarith

theorem no_extra_ancilla_polynomial (n : ℕ) (hn : 0<n)
    (ψ : StateFactor.State n) (h : ∑ x, ‖ψ x‖^2=1) :
    ∃ L : ℝ, 0≤L ∧ L≤284*(n+1:ℝ)^4 ∧
      Tendsto (fun r:ℕ => (cnotCost n ψ r:ℝ)/r) atTop (𝓝 L) ∧
      Tendsto (fun r:ℕ => (bareCnotCost n ψ r:ℝ)/r) atTop (𝓝 L) := by
  obtain ⟨L,hL,hbound,hlim⟩ := mass_production_limit n ψ h
  refine ⟨L,hL,hbound,hlim,?_⟩
  have h' := minCost_limit n ψ h
  rw [← show sInf (ratioSet n ψ h)=L from ?_]
  · exact no_extra_ancilla_same_limit n hn ψ h
  · apply tendsto_nhds_unique h'
    simpa only [cnotCost_eq_minCost n ψ h] using hlim

#print axioms bare_from_clean_batch
#print axioms no_extra_ancilla_same_limit
#print axioms no_extra_ancilla_polynomial
end
end NoAncilla
