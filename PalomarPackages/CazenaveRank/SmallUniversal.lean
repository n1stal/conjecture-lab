module

public import SmallConditions
public import IntRealScore
public import Threshold

@[expose] public section

namespace CazenaveRank
open PolyCert SmallCert Finset SimpleGraph
open scoped BigOperators
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem small_universal (hpos : ∀ v : V,0<G.degree v) (u : V) (D : ℕ)
    (hD : G.degree u=D) (h2 : 2≤D) (h8 : D≤8)
    (hc : Fintype.card V=D+1) (hdeg : ∀ v,G.degree v≤D)
    (hN : G.neighborFinset u=univ.erase u)
    (f : V→V) (hf : Function.Injective f) (hAdj : ∀ v,G.Adj v (f v)) :
    3*Real.sqrt ((D+1:ℕ):ℝ)+2-3*Real.sqrt 2≤2*randic G := by
  classical
  let T : Finset V := univ.erase u
  let a : V→ℕ := fun v=>G.degree v-1
  let l := (T.val.map a).sort (·≤·)
  obtain ⟨hlen,hs,hb,hz,he⟩ := small_list_valid G hpos u D hD hc hN hdeg f hf hAdj
  have hsc := small_score D h2 h8 l hlen hs hb hz he
  have hratio := int_score_bound G hpos u D hD h8 hdeg hN
  change score D l ≤ _ at hratio
  have hsum := hsc.trans hratio
  have hsumR : (threshold (D+1):ℝ)*(K:ℝ) ≤
      ((∑ v,intWeight G v * ∑ x∈G.neighborFinset v,intWeight G x : ℕ):ℝ) := by exact_mod_cast hsum
  have hk : 0<(K:ℝ) := by norm_num [K]
  have hmul := int_normalized_bound G hpos (fun v=>(hdeg v).trans (by omega))
  have hth := threshold_lb (D+1) (by omega) (by omega)
  have hh := div_le_div_of_nonneg_right hsumR (show 0≤(K:ℝ)^2 by positivity)
  have e : (threshold (D+1):ℝ)*(K:ℝ)/(K:ℝ)^2 = (threshold (D+1):ℝ)/(K:ℝ) := by
    generalize (threshold (D+1):ℝ)=z
    rw [pow_two, mul_div_mul_right _ _ hk.ne']
  rw [e] at hh
  exact hth.trans (hh.trans hmul)
end CazenaveRank
