module
public import SSOrderBaseline
public import SSOrderMissing
public import SSUnifFinal
@[expose] public section
namespace SimonovitsSos
open Finset
open scoped Classical

/-- Two-sided second-order estimate against the true Basel leading constant.
The scale and implicit constants are uniform even when k varies with n. -/
theorem uniform_basel_second_order :
    ∃ B N : ℕ, 1≤B ∧ ∀ n≥N, ∀ k, 2≤k → k<n → ∀ F, IsExtremalK k n F →
      let S : ℝ := ((n*(k-1)*((n/(k-1)).sqrt+1):ℕ):ℝ)
      let D : ℝ := (Real.pi^2/24)*(n:ℝ)^2-(F.card:ℝ)
      S ≤ 512*D ∧ D ≤ B*S := by
  classical
  obtain ⟨B,hB,hdef⟩:=uniform_deficit_all
  obtain ⟨N₀,hpure⟩:=uniform_extremizer_purity
  obtain ⟨N₁,hbase⟩:=upperCell_basel_baseline 1024 (by decide)
  refine ⟨B+1,max 64 (max N₀ N₁),by omega,?_⟩
  intro n hn k hk hkn F hF
  let scale:=n*(k-1)*((n/(k-1)).sqrt+1)
  let env:=∑ d∈Icc 1 n,upperCell n d
  let mainTerm:ℝ:=(Real.pi^2/24)*(n:ℝ)^2
  obtain ⟨hbig,hub⟩:=hdef k n F hk hkn hF
  have hub' : deficit n F ≤ B*scale := by simpa [scale,Nat.mul_assoc] using hub
  have hlo:=order_direction_deficit_lower hk (Nat.le_of_lt hkn) (by omega) hF.1
  change scale≤256*deficit n F at hlo
  have hp:=hpure n (by omega) k hk hkn F hF
  have hall : apPart F=F := Finset.filter_true_of_mem (by intro S hS; exact hp S hS)
  have he : deficit n F+F.card=env := by
    change deficit n F + F.card = ∑ d∈Icc 1 n,upperCell n d
    nth_rw 2 [←hall]
    rw [apPart_card_sum hF.1 hbig hk]
    unfold deficit
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro d hd
    exact Nat.sub_add_cancel (apDir_upper hF.1 (mem_Icc.mp hd).1)
  have hbase' := hbase n (by omega)
  change 1024*|(env:ℝ)-mainTerm| ≤ (n:ℝ)*(n.sqrt+1) at hbase'
  have hs:=us_cut_sqrt_bound (n:=n) hk
  let f:=(k-1)*((n/(k-1)).sqrt+1)
  change n.sqrt≤f at hs
  have hf : 0<f := Nat.mul_pos (by omega) (by omega)
  have hs' : n.sqrt+1≤2*f := by omega
  have hscale : n*(n.sqrt+1)≤2*scale := by
    have hh:=Nat.mul_le_mul_left n hs'
    dsimp [f,scale] at *
    nlinarith only [hh]
  have hscaleR : (n:ℝ)*(n.sqrt+1) ≤ 2*(scale:ℝ) := by exact_mod_cast hscale
  have h1 : (scale:ℝ)≤256*(deficit n F:ℝ) := by exact_mod_cast hlo
  have h2 : (deficit n F:ℝ)≤(B:ℝ)*(scale:ℝ) := by exact_mod_cast hub'
  have h3 : (deficit n F:ℝ)+(F.card:ℝ)=(env:ℝ) := by exact_mod_cast he
  have ha:=le_abs_self ((env:ℝ)-mainTerm)
  have hb:=neg_abs_le ((env:ℝ)-mainTerm)
  change (scale:ℝ)≤512*(mainTerm-F.card) ∧ mainTerm-F.card≤((B+1:ℕ):ℝ)*(scale:ℝ)
  push_cast
  constructor <;> nlinarith
end SimonovitsSos
#print axioms SimonovitsSos.uniform_basel_second_order
