/-
# Licensed structural-to-final bridge for Erdős #272

Actual arbitrary finite arithmetic-intersection family, using only the
independent alternate structural proof and the Apache LTS Q6 omission
bound.
-/
module
public import LowerConstruction
public import LicensedDenseStructure

@[expose] public section
namespace Erdos272Eventual
open Finset Filter Erdos272Prior

def avoiders (F : Finset (Finset ℕ)) (c : ℕ) : Finset (Finset ℕ) :=
  F.filter (fun S=>c∉S)

lemma avoider_subset (F : Finset (Finset ℕ)) (c : ℕ) : avoiders F c⊆F :=
  Finset.filter_subset _ _

/-- Same genuine finite omission conclusion as the private staged endpoint,
now derived from the old published (licensed) witness bound O(n^(7/5)) and
our independent strict near-maximal crooked-density theorem. -/
theorem eventually_dense_avoiders :
    ∀ᶠ n : ℕ in atTop,∀ F : Finset (Finset ℕ),
      Erdos272.IsArithInterSet n F → targetSize n≤F.card →
      ∃ c∈Icc 1 n,∀ B∈avoiders F c,n≤B.card+n/10000 := by
  have hDense:=Erdos272Licensed.eventually_centered_crooked_dense_licensed
    (1/10000000000) (by norm_num)
  have hTail:=Szabo272.Qi (a:=7/5) (b:=2)
    (C:=16*(512:ℝ)^6*10000000000) (by norm_num)
  filter_upwards [hDense,hTail,Filter.eventually_ge_atTop (1:ℕ)]
    with n hD hpow hn F hF hsize
  have hbase : n.choose 2≤F.card := by unfold targetSize at hsize;omega
  have hbaseR : (n.choose 2:ℝ)≤F.card := by exact_mod_cast hbase
  rw [Nat.cast_choose_two] at hbaseR
  have hnear : (n:ℝ)^2/2-(n:ℝ)≤F.card := by
    nlinarith only [hbaseR,Nat.cast_nonneg (α:=ℝ) n]
  obtain ⟨c,hc,C,hCF,hCS,hsizeC⟩:=hD F hF hnear
  have herror : 16*(512:ℝ)^6*(n:ℝ)^((7:ℝ)/5)≤(n:ℝ)^2/10000000000 := by
    rw [Real.rpow_two] at hpow
    nlinarith only [hpow]
  refine ⟨c,hc,?_⟩
  intro B hB
  obtain ⟨hBF,hcB⟩:=Finset.mem_filter.mp hB
  have hsq:=Erdos272Licensed.avoider_omission_square hn hc hF hCF
    (fun S hS=>(hCS S hS).2) (fun S hS=>(hCS S hS).1) hBF hcB
  have hBcard : B.card≤n := by
    have hh:=Finset.card_le_card (Finset.mem_powerset.mp (hF.1 hBF))
    simpa using hh
  have hnB : 0≤(n:ℝ)-(B.card:ℝ) := sub_nonneg.mpr (by exact_mod_cast hBcard)
  have hbound : ((n:ℝ)-B.card)^2≤(n:ℝ)^2/100000000 := by
    nlinarith only [hsq,hsizeC,herror,sq_nonneg (n:ℝ)]
  have hdiff : (n:ℝ)-B.card≤(n:ℝ)/10000 := by
    apply (sq_le_sq₀ hnB (by positivity)).mp
    nlinarith only [hbound]
  have hdiffN : 10000*(n-B.card)≤n := by
    exact_mod_cast (show 10000*((n-B.card:ℕ):ℝ)≤n by
      rw [Nat.cast_sub hBcard];linarith)
  have hN := (Nat.le_div_iff_mul_le (by decide : 0<(10000:ℕ))).mpr
    (by simpa [Nat.mul_comm] using hdiffN : (n-B.card)*10000≤n)
  omega

end Erdos272Eventual
