import EntropyMixedLowerWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable

/-- A general shared-sign displacement, not restricted to a fixed
quadratic amplitude. Bounds are required only on genuine Bernoulli parameters. -/
structure Perturbation where
  f : ℝ→ℝ
  nonneg : ∀ s:ℝ,0≤s→s≤1→0≤f s
  le_self : ∀ s:ℝ,0≤s→s≤1→f s≤s
  le_compl : ∀ s:ℝ,0≤s→s≤1→f s≤1-s

def perturbProb (D:Perturbation) (s:ℝ) (σ:Bool):ℝ :=
  if σ then s+D.f s else s-D.f s

theorem perturbProb_bounds (D:Perturbation) (s:ℝ) (hs:0≤s) (ht:s≤1) (σ:Bool):
    0≤perturbProb D s σ ∧ perturbProb D s σ≤1 := by
  have h0:=D.nonneg s hs ht
  have h1:=D.le_self s hs ht
  have h2:=D.le_compl s hs ht
  cases σ <;> simp only [perturbProb,Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> linarith

def perturbBern (D:Perturbation) (s:ℝ) (hs:0≤s) (ht:s≤1) (σ:Bool):Law Bool :=
  bern (perturbProb D s σ) (perturbProb_bounds D s hs ht σ).1 (perturbProb_bounds D s hs ht σ).2

theorem perturbBern_mean (D:Perturbation) (s:ℝ) (hs:0≤s) (ht:s≤1):
    equalMixture (perturbBern D s hs ht)=bern s hs ht := by
  apply Law.ext_mass
  funext b
  cases b <;> rw [equalMixture_mass] <;> simp [perturbBern,perturbProb]; ring

def perturbKernel {n:ℕ} (P:Law (Fin (n+1)→Bool)) (D:Perturbation)
    (σ:Bool) (u:Fin n→Bool):Law Bool :=
  perturbBern D (native P id (Fin.last n) u) (native_nonneg _ _ _ _) (native_le_one _ _ _ _) σ

theorem perturbKernel_mean {n:ℕ} (P:Law (Fin (n+1)→Bool)) (D:Perturbation) (u:Fin n→Bool):
    equalMixture (fun σ=>perturbKernel P D σ u)=
      nativeBern P (bit id (Fin.last n)) (history id (Fin.last n)) u :=
  perturbBern_mean _ _ _ _

/-- Independent fresh signs, with an arbitrary predetermined displacement
function at each distinct coordinate. -/
def adaptivePair : (n:ℕ)→(Fin n→Perturbation)→Law (Fin n→Bool)→
    Law ((Fin n→Bool)×(Fin n→Bool))
  | 0,_,P=>independent P P
  | n+1,D,P=>push
      (extendPair (adaptivePair n (fun i=>D i.castSucc) (truncate P))
        (perturbKernel P (D (Fin.last n))))
      (fun uv=>((splitLast n).symm uv.1,(splitLast n).symm uv.2))

theorem adaptivePair_CID (n:ℕ) (D:Fin n→Perturbation) (P:Law (Fin n→Bool)):
    CID (adaptivePair n D P) := by
  induction n with
  | zero => exact CID_independent P
  | succ n ih =>
    rw [adaptivePair]
    exact CID_push _ _ (CID_extend _ _ (ih _ (truncate P)))

theorem adaptivePair_left (n:ℕ) (D:Fin n→Perturbation) (P:Law (Fin n→Bool)):
    leftMarg (adaptivePair n D P)=P := by
  induction n with
  | zero =>
    apply Law.ext_mass
    funext a
    change (∑ b,P.mass a*P.mass b)=P.mass a
    rw [←Finset.mul_sum,P.total,mul_one]
  | succ n ih =>
    rw [adaptivePair,pairMap_left,extendPair_left,ih]
    simp_rw [perturbKernel_mean]
    exact native_append P

theorem adaptivePair_right (n:ℕ) (D:Fin n→Perturbation) (P:Law (Fin n→Bool)):
    rightMarg (adaptivePair n D P)=P := by
  rw [CID_marginal_eq _ (adaptivePair_CID n D P),adaptivePair_left]

theorem adaptivePair_prefix (n:ℕ) (D:Fin (n+1)→Perturbation) (P:Law (Fin (n+1)→Bool)):
    push (adaptivePair (n+1) D P) truncatePairMap=
      adaptivePair n (fun i=>D i.castSucc) (truncate P) := by
  rw [adaptivePair,push_comp]
  have he:truncatePairMap ∘ (fun uv:((Fin n→Bool)×Bool)×((Fin n→Bool)×Bool)=>
      ((splitLast n).symm uv.1,(splitLast n).symm uv.2)) =
      (fun uv=> (uv.1.1,uv.2.1)) := by
    funext uv
    apply Prod.ext
    · funext j
      simp [truncatePairMap,truncateMap,splitLast]
    · funext j
      simp [truncatePairMap,truncateMap,splitLast]
  rw [he,extendPair_prefix]

/-- The clipped quadratic perturbation used by the rational certificates.
The arbitrary nonnegative amplitude may be greater than one. -/
def clippedPerturbation (amp:ℝ) (ha:0≤amp):Perturbation where
  f s:=min (min s (1-s)) (amp*s*(1-s))
  nonneg s hs ht:=le_min (le_min hs (by linarith)) (mul_nonneg (mul_nonneg ha hs) (by linarith))
  le_self s _ _:= (min_le_left _ _).trans (min_le_left _ _)
  le_compl s _ _:= (min_le_left _ _).trans (min_le_right _ _)

#print axioms adaptivePair_CID
#print axioms adaptivePair_left
#print axioms adaptivePair_right
#print axioms adaptivePair_prefix
end FranklEntropy
