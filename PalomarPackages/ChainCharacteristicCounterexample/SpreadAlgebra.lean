module
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Abel
@[expose] public section
namespace ChainChar
abbrev q : ℕ := 1019
abbrev F := ZMod q
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000
instance : Fact (Nat.Prime q) := ⟨by decide⟩
abbrev K := F × F
abbrev V := K × K

theorem neg_one_not_square (x:F) : x^2 ≠ -1 := by
  intro h
  have hx : x≠0 := by
    intro hx; subst x; norm_num at h
  have hh := ZMod.pow_card_sub_one_eq_one hx
  change x^1018=1 at hh
  have he : x^1018=(x^2)^509 := by rw [←pow_mul]
  rw [he,h] at hh
  norm_num at hh
  exact (by decide : (-1:F) ≠ 1) hh

theorem norm_ne_zero (x y:F) (h:x≠0 ∨ y≠0) : x*x+y*y≠0 := by
  intro hz
  by_cases hy:y=0
  · have hx : x≠0 := h.resolve_right (fun hn => hn hy)
    exact hx (mul_self_eq_zero.mp (by simpa [hy] using hz))
  have hn : (x/y)^2 = -1 := by
    field_simp
    linear_combination hz
  exact neg_one_not_square _ hn

abbrev rot (a:K) : K := (-a.2,a.1)
def graphLin (a b:K) : K →ₗ[F] K where
  toFun x := x.1 • a + x.2 • (rot a + b)
  map_add' x y := by ext <;> simp [smul_eq_mul] <;> ring
  map_smul' c x := by ext <;> simp [smul_eq_mul] <;> ring

def graphVal (a b c x:K) : K := graphLin a b x + c

theorem graph_params_unique {a b c a' b' c':K}
    (h:∀x:K,graphVal a b c x=graphVal a' b' c' x) : a=a' ∧ b=b' ∧ c=c' := by
  have hc := h 0
  simp [graphVal] at hc
  subst c'
  have ha := h (1,0)
  simp [graphVal,graphLin] at ha
  subst a'
  have hb := h (0,1)
  simp [graphVal,graphLin] at hb
  exact ⟨rfl,hb,rfl⟩

theorem eq_norm_zero {x:K} (h:x≠0) : x.1*x.1+x.2*x.2≠0 := by
  apply norm_ne_zero
  by_contra! hn
  exact h (Prod.ext hn.1 hn.2)

def solveGraph (x y b:K) : K :=
  let z := y-x.2 • b
  let d := x.1*x.1+x.2*x.2
  ((x.1*z.1+x.2*z.2)/d,(x.1*z.2-x.2*z.1)/d)

theorem solveGraph_spec (x y b:K)(hx:x≠0) : graphLin (solveGraph x y b) b x=y := by
  have hd := eq_norm_zero hx
  have hd' : x.1^2+x.2^2≠0 := by simpa [pow_two] using hd
  ext <;> simp [graphLin,solveGraph,smul_eq_mul] <;> field_simp [hd,hd'] <;> ring

theorem graphLin_inj (x b:K)(hx:x≠0) : Function.Injective (fun a:K=>graphLin a b x) := by
  intro a a' h
  have h1:=congrArg Prod.fst h
  have h2:=congrArg Prod.snd h
  simp [graphLin,smul_eq_mul] at h1 h2
  have hd := eq_norm_zero hx
  apply Prod.ext
  · apply mul_left_cancel₀ hd
    linear_combination x.1*h1+x.2*h2
  · apply mul_left_cancel₀ hd
    linear_combination x.1*h2-x.2*h1

theorem graph_through_two (x x' y y' b:K)(hx:x'≠x):
    ∃! ac:K×K,graphVal ac.1 b ac.2 x=y ∧ graphVal ac.1 b ac.2 x'=y' := by
  let a := solveGraph (x'-x) (y'-y) b
  let c := y-graphLin a b x
  have ha : graphLin a b (x'-x)=y'-y := solveGraph_spec _ _ _ (sub_ne_zero.mpr hx)
  refine ⟨(a,c),⟨by simp [graphVal,c],?_⟩,?_⟩
  · simp only [map_sub] at ha
    dsimp [graphVal,c]
    rw [sub_eq_sub_iff_add_eq_add] at ha
    calc
      graphLin a b x' + (y - graphLin a b x) = (graphLin a b x' + y) - graphLin a b x := by abel
      _ = (y' + graphLin a b x) - graphLin a b x := by rw [ha]
      _ = y' := by abel
  · intro ac hc
    have h : graphLin ac.1 b (x'-x)=y'-y := by
      rw [map_sub,←hc.1,←hc.2]
      simp [graphVal]
    have hae := graphLin_inj (x'-x) b (sub_ne_zero.mpr hx) (h.trans ha.symm)
    apply Prod.ext
    · exact hae
    · dsimp at hae ⊢
      simp [graphVal,hae] at hc
      exact (eq_sub_of_add_eq' hc.1)

end ChainChar
