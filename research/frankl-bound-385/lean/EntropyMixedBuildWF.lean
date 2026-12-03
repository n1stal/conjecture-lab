import EntropyCouplingCIDWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {A B Ω:Type*} [Fintype A] [Fintype B] [Fintype Ω]

def nativeBern (P:Law Ω) (x:Ω→Bool) (y:Ω→A) (a:A):Law Bool :=
  bern (condMass (joint P x y) a false) (cond_nonneg _ _ _) (cond_le_one _ _ _)

theorem attach_native_joint (P:Law Ω) (x:Ω→Bool) (y:Ω→A) :
    attachLaw (push P y) (nativeBern P x y)=joint P x y := by
  let Q:=joint P x y
  have hL:leftMarg Q=push P y := joint_left _ _ _
  apply Law.ext_mass
  funext ab
  obtain ⟨a,b⟩:=ab
  change (push P y).mass a*(nativeBern P x y a).mass b=Q.mass (a,b)
  rw [←hL]
  cases b
  · simp only [nativeBern,bern_false]
    exact (cond_factor Q a false).symm
  · simp only [nativeBern,bern_true]
    by_cases hz:(leftMarg Q).mass a=0
    · have h:=entry_le_left Q a true
      have he:Q.mass (a,true)=0:=le_antisymm (h.trans hz.le) (Q.nonneg _)
      simp [hz,he]
    · have ht:=cond_total Q a hz
      simp only [Fintype.sum_bool] at ht
      have he:1-condMass Q a false=condMass Q a true:=by linarith
      change (leftMarg Q).mass a*(1-condMass Q a false)=Q.mass (a,true)
      rw [he,←cond_factor]

def splitLast (n:ℕ) : (Fin (n+1)→Bool) ≃ ((Fin n→Bool)×Bool) where
  toFun x := (fun j=>x j.castSucc,x (Fin.last n))
  invFun ab := fun j=>Fin.lastCases ab.2 ab.1 j
  left_inv x := by
    funext j
    refine Fin.lastCases ?_ (fun k=>?_) j <;> simp
  right_inv ab := by
    apply Prod.ext
    · funext j; simp
    · simp

def truncate {n:ℕ} (P:Law (Fin (n+1)→Bool)):Law (Fin n→Bool) :=
  push P (fun x j=>x j.castSucc)

theorem truncate_eq_hist {n:ℕ} (P:Law (Fin (n+1)→Bool)):
    truncate P=histLaw P id (Fin.last n) := rfl

theorem native_append {n:ℕ} (P:Law (Fin (n+1)→Bool)):
    push (attachLaw (truncate P) (nativeBern P (bit id (Fin.last n)) (history id (Fin.last n))))
      (splitLast n).symm =P := by
  rw [truncate_eq_hist]
  change push (attachLaw (push P (history id (Fin.last n))) _) (splitLast n).symm=P
  rw [attach_native_joint]
  unfold joint
  rw [push_comp]
  have he:((splitLast n).symm ∘ (fun z=>(history id (Fin.last n) z,bit id (Fin.last n) z)))=id := by
    funext z
    exact (splitLast n).left_inv z
  rw [he,push_id]

def modProb (amp s:ℝ) (σ:Bool):ℝ :=
  if σ then s+amp*s*(1-s) else s-amp*s*(1-s)

theorem modProb_bounds (amp s:ℝ) (ha:0≤amp) (ha':amp≤1) (hs:0≤s) (hs':s≤1) (σ:Bool):
    0≤modProb amp s σ ∧ modProb amp s σ≤1 := by
  have hs1:0≤1-s:=by linarith
  have hprod:0≤s*(1-s):=mul_nonneg hs hs1
  have hnon:0≤amp*s*(1-s):=mul_nonneg (mul_nonneg ha hs) hs1
  have hle:amp*s*(1-s)≤s*(1-s):=by
    have h:=mul_le_mul_of_nonneg_right ha' hprod
    nlinarith
  have hlow:0≤s-s*(1-s):=by nlinarith [sq_nonneg s]
  have hhi:s+s*(1-s)≤1:=by nlinarith [sq_nonneg (1-s)]
  cases σ <;> simp only [modProb,Bool.false_eq_true,ite_false,ite_true] <;> constructor <;> linarith

def modBern (amp s:ℝ) (ha:0≤amp) (ha':amp≤1) (hs:0≤s) (hs':s≤1) (σ:Bool):Law Bool :=
  bern (modProb amp s σ) (modProb_bounds amp s ha ha' hs hs' σ).1
    (modProb_bounds amp s ha ha' hs hs' σ).2

theorem modBern_mean (amp s:ℝ) (ha:0≤amp) (ha':amp≤1) (hs:0≤s) (hs':s≤1):
    equalMixture (modBern amp s ha ha' hs hs')=bern s hs hs' := by
  apply Law.ext_mass
  funext b
  cases b <;> rw [equalMixture_mass] <;> simp [modBern,modProb]; ring

theorem pairMap_left (R:Law (A×A)) (f:A→B) :
    leftMarg (push R (fun aa=>(f aa.1,f aa.2)))=push (leftMarg R) f := by
  rw [leftMarg_eq_push, push_comp, leftMarg_eq_push R, push_comp]
  rfl

def finalKernel {n:ℕ} (P:Law (Fin (n+1)→Bool)) (amp:ℝ) (ha:0≤amp) (ha':amp≤1)
    (σ:Bool) (u:Fin n→Bool):Law Bool :=
  modBern amp (native P id (Fin.last n) u) ha ha'
    (native_nonneg _ _ _ _) (native_le_one _ _ _ _) σ

theorem finalKernel_mean {n:ℕ} (P:Law (Fin (n+1)→Bool)) (amp:ℝ)
    (ha:0≤amp) (ha':amp≤1) (u:Fin n→Bool):
    equalMixture (fun σ=>finalKernel P amp ha ha' σ u)=
      nativeBern P (bit id (Fin.last n)) (history id (Fin.last n)) u := by
  exact modBern_mean _ _ _ _ _ _

/-- Recursively defined actual finite coupling, not an abstract entropy
assumption. Each stage uses an independent fresh shared sign. -/
def mixedPair (amp:ℝ) (ha:0≤amp) (ha':amp≤1) :
    (n:ℕ)→Law (Fin n→Bool)→Law ((Fin n→Bool)×(Fin n→Bool))
  | 0,P => independent P P
  | n+1,P => push
       (extendPair (mixedPair amp ha ha' n (truncate P)) (finalKernel P amp ha ha'))
       (fun uv=>((splitLast n).symm uv.1,(splitLast n).symm uv.2))

theorem mixedPair_CID (amp:ℝ) (ha:0≤amp) (ha':amp≤1) (n:ℕ) (P:Law (Fin n→Bool)):
    CID (mixedPair amp ha ha' n P) := by
  induction n with
  | zero => exact CID_independent P
  | succ n ih =>
    rw [mixedPair]
    exact CID_push _ _ (CID_extend _ _ (ih (truncate P)))

theorem mixedPair_left (amp:ℝ) (ha:0≤amp) (ha':amp≤1) (n:ℕ) (P:Law (Fin n→Bool)):
    leftMarg (mixedPair amp ha ha' n P)=P := by
  induction n with
  | zero =>
    apply Law.ext_mass
    funext a
    change (∑ b,P.mass a*P.mass b)=P.mass a
    rw [←Finset.mul_sum,P.total,mul_one]
  | succ n ih =>
    rw [mixedPair,pairMap_left,extendPair_left,ih]
    simp_rw [finalKernel_mean]
    exact native_append P

theorem mixedPair_right (amp:ℝ) (ha:0≤amp) (ha':amp≤1) (n:ℕ) (P:Law (Fin n→Bool)):
    rightMarg (mixedPair amp ha ha' n P)=P := by
  rw [CID_marginal_eq _ (mixedPair_CID amp ha ha' n P),mixedPair_left]

def truncateMap {n:ℕ} (x:Fin (n+1)→Bool):Fin n→Bool:=fun j=>x j.castSucc

def truncatePairMap {n:ℕ} (uv:(Fin (n+1)→Bool)×(Fin (n+1)→Bool)):
    (Fin n→Bool)×(Fin n→Bool):=(truncateMap uv.1,truncateMap uv.2)

theorem mixedPair_prefix (amp:ℝ) (ha:0≤amp) (ha':amp≤1) (n:ℕ)
    (P:Law (Fin (n+1)→Bool)):
    push (mixedPair amp ha ha' (n+1) P) truncatePairMap=
      mixedPair amp ha ha' n (truncate P) := by
  rw [mixedPair,push_comp]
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

#print axioms mixedPair_CID
#print axioms mixedPair_left
#print axioms mixedPair_right
#print axioms mixedPair_prefix
end FranklEntropy
