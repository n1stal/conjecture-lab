module
public import MatrixBridge
public import EvalBasis
public import Sharpness
public import EvalBasisCard
@[expose] public section
namespace SuperStandardIncidence
open Finset Matrix Module LinearMap
open scoped BigOperators
noncomputable section

theorem actual_interpolation (K : Type*) [cr : CommRing K] {n k : ℕ}
    (hk : 3*k ≤ n+1) : HasInterpolation K n k := by
  intro f
  have he := eval_interpolation K n (StdFamily n k) f
  have hrep (c:Word n→K) :
      (evalSupport n (StdFamily n k) c ∧
       ∀ b, StdFamily n k b → evalSumK c b=f b) ↔ AmbientRep k f c := by
    unfold evalSupport AmbientRep
    simp_rw [game_standard_iff hk]
    have hE (b : Word n) : evalSumK c b=ambientEval c b := by
      unfold evalSumK ambientEval
      apply sum_congr rfl
      intro a _
      congr 1
      unfold evalEntryK evalEntry
      split_ifs <;> simp
    simp_rw [hE]
  obtain ⟨c,hc,hu⟩:=he
  exact ⟨c,(hrep c).mp hc,fun d hd=>hu d ((hrep d).mpr hd)⟩

theorem rank_eq_range_row {R C : Type*} [fr:Fintype R] [fc:Fintype C]
    (M:Matrix R C ℚ) : M.rank=finrank ℚ M.vecMulLinear.range := by
  rw [←Matrix.rank_transpose,Matrix.rank,Matrix.mulVecLin_transpose]

theorem source_linear_eq {K : Type*} [cr:CommRing K] {n i j}
    [fr:Fintype (SourceRows n i)] :
    sourceEval (n:=n) (i:=i) (j:=j) (K:=K) =
      fun c => ((sourceMatrix n i j).map (Int.castRingHom K)).vecMulLinear c := rfl

theorem rank_from_interpolation {n i j} [fr:Fintype (SourceRows n i)]
    [fc:Fintype (SourceCols n j)] (hj : 3*j ≤ n+1) :
    ((sourceMatrix n i j).map (Int.castRingHom ℚ)).rank =
      min (Fintype.card (SourceRows n i)) (Fintype.card (SourceCols n j)) := by
  let M:=((sourceMatrix n i j).map (Int.castRingHom ℚ))
  change M.rank = _
  rw [rank_eq_range_row]
  by_cases hij : i ≤ j
  · have h : Function.Injective M.vecMulLinear :=
      source_inj hij (actual_interpolation ℚ hj)
    have hdim:=M.vecMulLinear.finrank_le_finrank_of_injective h
    rw [finrank_pi,finrank_pi] at hdim
    rw [min_eq_left hdim]
    have hr:=M.vecMulLinear.finrank_range_add_finrank_ker
    rw [LinearMap.ker_eq_bot.mpr h,finrank_bot,Nat.add_zero,finrank_pi] at hr
    exact hr
  · have hle:j ≤ i := by omega
    have h : Function.Surjective M.vecMulLinear :=
      source_surj hle (actual_interpolation ℚ hj)
    have hdim:=M.vecMulLinear.finrank_le_finrank_of_surjective h
    rw [finrank_pi,finrank_pi] at hdim
    rw [min_eq_right hdim,LinearMap.range_eq_top.mpr h,finrank_top,finrank_pi]

theorem rows_mu {n k : ℕ} (hk : 3*k ≤ n+1) :
    Nat.card (SourceRows n k)=mu n k := by
  classical
  let fr : Fintype (SourceRows n k) := Fintype.ofFinite _
  let fc : Fintype (SourceCols n k) := Fintype.ofFinite _
  have hQ := actual_interpolation ℚ hk
  let M:=((sourceMatrix n k k).map (Int.castRingHom ℚ))
  have hi : Function.Injective M.vecMulLinear := source_inj (le_refl k) hQ
  have hs : Function.Surjective M.vecMulLinear := source_surj (le_refl k) hQ
  let e:=LinearEquiv.ofBijective M.vecMulLinear ⟨hi,hs⟩
  have he:=e.finrank_eq
  rw [finrank_pi,finrank_pi] at he
  have hkn:2*k ≤ n := by omega
  rw [←cols_mu hkn,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact he

theorem source_square_inverse (n k : ℕ) (hk : 3*k ≤ n+1)
    [fr:Fintype (SourceRows n k)] [fc:Fintype (SourceCols n k)] :
    ∃ N : Matrix (SourceCols n k) (SourceRows n k) ℤ,
      sourceMatrix n k k * N = 1 ∧ N * sourceMatrix n k k = 1 := by
  classical
  let M:=sourceMatrix n k k
  let L:=M.vecMulLinear
  have hZ:=actual_interpolation ℤ hk
  have hB : Function.Bijective L := ⟨source_inj (le_refl k) hZ,source_surj (le_refl k) hZ⟩
  -- for ℤ the map induced by the integer cast is literally M itself
  let e:=LinearEquiv.ofBijective L hB
  let N:=LinearMap.toMatrixRight' e.symm.toLinearMap
  have hN : N.vecMulLinear=e.symm.toLinearMap := by
    exact LinearEquiv.symm_apply_apply LinearMap.toMatrixRight' e.symm.toLinearMap
  refine ⟨N,?_ ,?_⟩
  · change M*N=1
    apply Matrix.ext_of_single_vecMul
    intro i
    rw [←Matrix.vecMul_vecMul,Matrix.vecMul_one]
    change N.vecMulLinear (L (Pi.single i 1)) = Pi.single i 1
    rw [hN]
    exact e.symm_apply_apply _
  · change N*M=1
    apply Matrix.ext_of_single_vecMul
    intro i
    rw [←Matrix.vecMul_vecMul,Matrix.vecMul_one]
    change L (N.vecMulLinear (Pi.single i 1)) = Pi.single i 1
    rw [hN]
    exact e.apply_symm_apply _

/-- Exact all-parameter statement, including source cardinalities, rational
matrix rank, and integral row-lattice saturation (index one). -/
theorem ducey_conjecture_E3 (n i j : ℕ) (hi : 3*i ≤ n+1) (hj : 3*j ≤ n+1)
    [fr:Fintype (SourceRows n i)] [fc:Fintype (SourceCols n j)] :
    Nat.card (SourceRows n i) = mu n i ∧
    Nat.card (SourceCols n j) = mu n j ∧
    ((sourceMatrix n i j).map (Int.castRingHom ℚ)).rank =
      min (Nat.card (SourceRows n i)) (Nat.card (SourceCols n j)) ∧
    IndexOne (sourceMatrix n i j) := by
  refine ⟨rows_mu hi,cols_mu (by omega),?_ ,?_⟩
  · rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    exact rank_from_interpolation hj
  · exact index_one_from_interpolation (actual_interpolation ℤ hj) (actual_interpolation ℚ hj)

#print axioms ducey_conjecture_E3
#print axioms source_square_inverse

theorem source_rows_excess (n k : ℕ) (hn : 2*k ≤ n) (hsmall : n+1 < 3*k) :
    mu n k < Nat.card (SourceRows n k) := by
  classical
  obtain ⟨a,ha,hnot⟩:=superstandard_extra_row hn hsmall
  let f : {a : Word n // GameWin n (StdFamily n k) a}→{a : Word n // RowFamily n k a} :=
    fun x=>⟨x.val,game_implies_row x.val x.property⟩
  have hi:Function.Injective f:=by
    intro x y he
    exact Subtype.ext (congrArg (fun z : {a : Word n // RowFamily n k a} => z.val) he)
  have hs : ¬Function.Surjective f := by
    intro h
    obtain ⟨x,hx⟩:=h ⟨a,ha⟩
    have he : x.val=a := congrArg Subtype.val hx
    exact hnot (he ▸ x.property)
  have hcard:=Fintype.card_lt_of_injective_not_surjective f hi hs
  rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card,
    game_card_eq,standard_card_mu hn,Nat.card_congr (rowEquiv n k)] at hcard
  exact hcard

theorem source_sharp_threshold (n k : ℕ) (hn : 2*k ≤ n) :
    Nat.card (SourceRows n k) = mu n k ↔ 3*k ≤ n+1 := by
  constructor
  · intro h
    by_contra! hs
    have he:=source_rows_excess n k hn hs
    omega
  · exact rows_mu

#print axioms source_rows_excess
#print axioms source_sharp_threshold
end
end SuperStandardIncidence
