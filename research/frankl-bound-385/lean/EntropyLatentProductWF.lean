import EntropySharedSideWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklEntropy
attribute [local instance] Classical.propDecidable
variable {Ω:Type*} [Fintype Ω]

/-- Actual finite independent bit product, with a possibly distinct law
at each bit. -/
def bitProduct : (n:ℕ)→(Fin n→Law Bool)→Law (Fin n→Bool)
  | 0,_ => uniformLaw (Fin 0→Bool)
  | n+1,Q => push (independent (bitProduct n (fun i=>Q i.castSucc)) (Q (Fin.last n))) (splitLast n).symm

theorem independent_left_marg {A B:Type*} [Fintype A] [Fintype B] (P:Law A) (Q:Law B):
    leftMarg (independent P Q)=P := by
  apply Law.ext_mass
  funext a
  change (∑ b,P.mass a*Q.mass b)=P.mass a
  rw [←Finset.mul_sum,Q.total,mul_one]

theorem independent_right_marg {A B:Type*} [Fintype A] [Fintype B] (P:Law A) (Q:Law B):
    rightMarg (independent P Q)=Q := by
  apply Law.ext_mass
  funext b
  change (∑ a,P.mass a*Q.mass b)=Q.mass b
  rw [←Finset.sum_mul,P.total,one_mul]

theorem rightMarg_eq_push {A B:Type*} [Fintype A] [Fintype B] (P:Law (A×B)):
    rightMarg P=push P Prod.snd := by
  classical
  apply Law.ext_mass
  funext b
  simp only [rightMarg,push_mass,pushMass,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp

theorem bitProduct_entropy (n:ℕ) (Q:Fin n→Law Bool):
    H (bitProduct n Q)=∑ i:Fin n,H (Q i) := by
  induction n with
  | zero =>
    rw [bitProduct,H_uniformLaw]
    simp
  | succ n ih =>
    rw [bitProduct,H_push_inj _ (splitLast n).symm.injective,H_independent,ih,Fin.sum_univ_castSucc]

theorem bitProduct_coordinate (n:ℕ) (Q:Fin n→Law Bool) (i:Fin n):
    push (bitProduct n Q) (fun x=>x i)=Q i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun k=>?_) i
    · rw [bitProduct,push_comp]
      have he:((fun x:Fin (n+1)→Bool=>x (Fin.last n))∘(splitLast n).symm)=Prod.snd := by
        funext x; simp [splitLast]
      rw [he,←rightMarg_eq_push,independent_right_marg]
    · rw [bitProduct,push_comp]
      have he:((fun x:Fin (n+1)→Bool=>x k.castSucc)∘(splitLast n).symm)=
          (fun x:Fin n→Bool=>x k)∘Prod.fst := by
        funext x; simp [splitLast]
      rw [he,←push_comp,←leftMarg_eq_push,independent_left_marg]
      exact ih _ k

theorem CE_attach {A B:Type*} [Fintype A] [Fintype B] (P:Law A) (K:A→Law B):
    CE (attachLaw P K)=∑ a,P.mass a*H (K a) := by
  unfold CE
  rw [attach_left]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha:P.mass a=0
  · simp [ha]
  · have hc:condMass (attachLaw P K) a=(K a).mass := by
      funext b
      unfold condMass
      rw [attach_left]
      change P.mass a*(K a).mass b/P.mass a=_
      field_simp
    rw [hc]
    rfl

theorem condH_attach {A B:Type*} [Fintype A] [Fintype B] (P:Law A) (K:A→Law B):
    condH (attachLaw P K) Prod.snd Prod.fst =∑ a,P.mass a*H (K a) := by
  unfold condH joint
  change CE (push (attachLaw P K) (fun ab=>(ab.1,ab.2)))=_
  rw [show (fun ab:A×B=>(ab.1,ab.2))=id by funext ab; cases ab; rfl,push_id]
  exact CE_attach _ _

/-- Allowed latent status probability pi(s), which is at least the original
zero-bit probability. -/
structure StatusMap where
  pi:ℝ→ℝ
  ge_self:∀s:ℝ,0≤s→s≤1→s≤pi s
  le_one:∀s:ℝ,0≤s→s≤1→pi s≤1

/-- Conditional probability of a zero status label after seeing the true
current bit. A zero actual bit always has zero label. -/
def latentPosterior (M:StatusMap) (s:ℝ) (x:Bool):ℝ :=
  if x=false then 1 else if s=1 then 1 else (M.pi s-s)/(1-s)

theorem latentPosterior_bounds (M:StatusMap) (s:ℝ) (hs:0≤s) (ht:s≤1) (x:Bool):
    0≤latentPosterior M s x ∧ latentPosterior M s x≤1 := by
  unfold latentPosterior
  split
  · norm_num
  · split
    · norm_num
    · rename_i hne
      have hd:0<1-s:=sub_pos.mpr (lt_of_le_of_ne ht hne)
      constructor
      · exact div_nonneg (sub_nonneg.mpr (M.ge_self s hs ht)) hd.le
      · apply (div_le_iff₀ hd).mpr
        linarith [M.le_one s hs ht]

def latentBitLaw (M:StatusMap) (s:ℝ) (hs:0≤s) (ht:s≤1) (x:Bool):Law Bool :=
  bern (latentPosterior M s x) (latentPosterior_bounds M s hs ht x).1
    (latentPosterior_bounds M s hs ht x).2

theorem latentPosterior_mean (M:StatusMap) (s:ℝ) (hs:0≤s) (ht:s≤1):
    s*latentPosterior M s false+(1-s)*latentPosterior M s true=M.pi s := by
  by_cases h:s=1
  · subst s
    have hp:M.pi 1=1:=le_antisymm (M.le_one 1 (by norm_num) (by norm_num))
      (M.ge_self 1 (by norm_num) (by norm_num))
    simp [latentPosterior,hp]
  · simp only [latentPosterior,Bool.true_eq_false,ite_true,ite_false,h]
    have hn:1-s≠0:=by intro he;apply h;linarith
    field_simp
    ring

def latentLabelLaw {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap) (x:Fin n→Bool):
    Law (Fin n→Bool) :=
  bitProduct n (fun i=>latentBitLaw (M i) (native P id i (history id i x))
    (native_nonneg _ _ _ _) (native_le_one _ _ _ _) (x i))

def latentJoint {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap):
    Law ((Fin n→Bool)×(Fin n→Bool)) := attachLaw P (latentLabelLaw P M)

theorem latentJoint_left {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap):
    leftMarg (latentJoint P M)=P := attach_left _ _

theorem latentLabel_coordinate {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap) (x:Fin n→Bool) (i:Fin n):
    push (latentLabelLaw P M x) (fun d=>d i)=
      latentBitLaw (M i) (native P id i (history id i x))
        (native_nonneg _ _ _ _) (native_le_one _ _ _ _) (x i) := bitProduct_coordinate _ _ _

/-- Exact intrinsic conditional label entropy, with no assumption labels
are deterministic from the original sample. -/
theorem latent_intrinsic_entropy {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap):
    condH (latentJoint P M) Prod.snd Prod.fst =
      ∑ i:Fin n,∑ x,P.mass x*
        Real.binEntropy (latentPosterior (M i) (native P id i (history id i x)) (x i)) := by
  rw [latentJoint,condH_attach]
  unfold latentLabelLaw
  simp_rw [bitProduct_entropy,H_bool,latentBitLaw,bern_false,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem mass_le_push {A B:Type*} [Fintype A] [Fintype B] (P:Law A) (f:A→B) (a:A):
    P.mass a≤(push P f).mass (f a) := by
  classical
  change P.mass a≤∑ x,if f x=f a then P.mass x else 0
  have hh:=Finset.single_le_sum (fun x _=>show (0:ℝ)≤(if f x=f a then P.mass x else 0) by
    split <;> simp [P.nonneg]) (Finset.mem_univ a)
  simpa using hh

/-- Support safety: a true zero bit cannot carry a one status label. -/
theorem latent_zero_label_support {n:ℕ} (P:Law (Fin n→Bool)) (M:Fin n→StatusMap)
    (x d:Fin n→Bool) (i:Fin n) (hx:x i=false)
    (hpos:0<(latentJoint P M).mass (x,d)):
    d i=false := by
  by_contra hd
  have hdt:d i=true:=Bool.eq_true_of_ne_false hd
  have hl:=mass_le_push (latentLabelLaw P M x) (fun d=>d i) d
  rw [latentLabel_coordinate,hdt] at hl
  simp [latentBitLaw,latentPosterior,hx] at hl
  have hz:(latentLabelLaw P M x).mass d=0:=le_antisymm hl ((latentLabelLaw _ _ _).nonneg _)
  change 0<P.mass x*(latentLabelLaw P M x).mass d at hpos
  rw [hz,mul_zero] at hpos
  exact lt_irrefl _ hpos

#print axioms bitProduct_coordinate
#print axioms latent_intrinsic_entropy
#print axioms latent_zero_label_support
end FranklEntropy
