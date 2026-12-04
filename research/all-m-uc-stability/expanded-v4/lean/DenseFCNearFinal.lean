import DenseFCNearCore

/-! A universal positive margin below 2/3 for **existential** Frankl-complete
marked configurations, in all extensions. This does not assert a smaller
uniform mean-weight threshold, and does not prove Frankl in full. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace UCSizeStability.DenseFC
open Finset FalgasRavry Hered
open EcclesDimensionFree (weight)
open scoped BigOperators
noncomputable section
variable {α:Type*}[DecidableEq α][Fintype α]

theorem omit_pureCore (F:Family α)(J:Finset α)(x:α) :
    omitRows (pureCore F J) x=pureCore F (J.erase x) := by
  ext A
  constructor
  · intro ha
    obtain ⟨hA,hx⟩:=Finset.mem_filter.mp ha
    obtain ⟨hF,hJ⟩:=Finset.mem_inter.mp hA
    exact Finset.mem_inter.mpr ⟨hF,Finset.mem_powerset.mpr (fun z hz=>Finset.mem_erase.mpr
      ⟨fun he=>hx (he ▸ hz),(Finset.mem_powerset.mp hJ) hz⟩)⟩
  · intro ha
    obtain ⟨hF,hJ⟩:=Finset.mem_inter.mp ha
    have hS:=Finset.mem_powerset.mp hJ
    exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hF,Finset.mem_powerset.mpr
      (hS.trans (Finset.erase_subset _ _))⟩,fun hx=>(Finset.mem_erase.mp (hS hx)).1 rfl⟩

/-- Strictly below 2/3: abundance in a specified marked dense core in
**every actual finite union-closed extension**. The exact positive rational
margin `fcEps` is expressed via natural hereditary/root stability constants. -/
theorem dense_below_two_thirds_frankl (F:Family α)(J:Finset α)(hF:UnionClosed F)
    (hJ:J.Nonempty)
    (hden:(2/3-fcEps)*((2^J.card:ℕ):ℝ)≤((F∩J.powerset).card:ℝ)) :
    ∃i∈J,F.card≤2*(F.filter (fun A=>i∈A)).card := by
  classical
  have hJpos:0<J.card:=Finset.card_pos.mpr hJ
  by_cases hn:J.card=1
  · rw [hn] at hden
    norm_num at hden
    have hc:(1:ℝ)<((F∩J.powerset).card:ℝ):=by linarith only [hden,fc_guard.2.1]
    have hcN:1<(F∩J.powerset).card:=by exact_mod_cast hc
    apply dense_two_thirds_frankl F J hF hJ
    rw [hn]
    norm_num
    omega
  have hn2:2≤J.card:=by omega
  by_contra hNo
  have hb:∀i∈J,2*degree F i<F.card:=by
    intro i hi
    by_contra! hh
    apply hNo
    exact ⟨i,hi,hh⟩
  have hs: (∑ i∈J,2*degree F i)<∑ _i∈J,F.card :=
    Finset.sum_lt_sum_of_nonempty hJ hb
  rw [←Finset.mul_sum,projected_degree_sum] at hs
  have hconst:(∑ _i∈J,F.card)=J.card*F.card:=by simp [Nat.nsmul_eq_mul]
  rw [hconst] at hs
  have hbad: ∃E∈traces F J,2*weight (fibre F J E)<J.card*(fibre F J E).card := by
    by_contra! hh
    have hhS := Finset.sum_le_sum (fun E (hE:E∈traces F J)=>hh E hE)
    rw [←Finset.mul_sum,←Finset.mul_sum,fibre_card_sum,fibre_weight_sum] at hhS
    omega
  obtain ⟨E,hE,hw⟩:=hbad
  have hCS:support (pureCore F J) J := fun A hA=>Finset.mem_powerset.mp (Finset.mem_inter.mp hA).2
  obtain ⟨x,hx,hxD⟩:=bad_fibre_near_core J (pureCore F J) (fibre F J E) hn2
    (pureCore_uc hF J) hCS (fibre_uc hF J E) (fibre_support F J E) (fibre_absorb hF J E) hden hw
  rw [omit_pureCore] at hxD
  have hpow:2^J.card=2*2^(J.erase x).card:=by
    calc
      _=2^((J.erase x).card+1):=by rw [Finset.card_erase_add_one hx]
      _=_:=by rw [pow_succ,Nat.mul_comm]
  have hJx:(J.erase x).Nonempty:=Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx];omega)
  rw [hpow] at hxD
  obtain ⟨i,hi,hh⟩:=dense_two_thirds_frankl F (J.erase x) hF hJx hxD
  exact hNo ⟨i,Finset.mem_of_mem_erase hi,hh⟩

/-- Literal arbitrary subconfiguration formulation. C need not exhaust all
pure rows: the actual pure core of the extension is only larger. -/
theorem dense_configuration_extension (F C:Family α)(J:Finset α)
    (hF:UnionClosed F)(hC:C⊆F)(hCS:support C J)(hJ:J.Nonempty)
    (hden:(2/3-fcEps)*((2^J.card:ℕ):ℝ)≤(C.card:ℝ)) :
    ∃i∈J,F.card≤2*(F.filter (fun A=>i∈A)).card := by
  apply dense_below_two_thirds_frankl F J hF hJ
  have hsub:C⊆F∩J.powerset:=fun A ha=>Finset.mem_inter.mpr ⟨hC ha,Finset.mem_powerset.mpr (hCS A ha)⟩
  exact hden.trans ((Nat.cast_le (α:=ℝ)).mpr (Finset.card_le_card hsub))

/-- The advertised universal existential density criterion; epsilon is
strictly positive, independent of both the marked and exterior grounds. -/
theorem marked_density_threshold_strict :
    ∃ε:ℝ,0<ε ∧ ε<2/3 ∧
      ∀ (F C:Family α)(J:Finset α),UnionClosed F→C⊆F→support C J→J.Nonempty→
        (2/3-ε)*((2^J.card:ℕ):ℝ)≤(C.card:ℝ)→
        ∃i∈J,F.card≤2*(F.filter (fun A=>i∈A)).card := by
  refine ⟨fcEps,fc_guard.1,by linarith only [fc_guard.2.1],?_⟩
  exact dense_configuration_extension

#print axioms dense_below_two_thirds_frankl
#print axioms dense_configuration_extension
#print axioms marked_density_threshold_strict
end
end UCSizeStability.DenseFC
