import RelEntropy
open Matrix Finset Filter Set
open scoped BigOperators ComplexConjugate ComplexOrder Topology
namespace SpinEntropy
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {n : Type*} [Fintype n] [DecidableEq n]

def QSpec.cast {A B : Sq n} (h : A=B) (s : QSpec A) : QSpec B := h ▸ s

@[simp] lemma QSpec.cast_val {A B : Sq n} (h : A=B) (s : QSpec A) :
    (s.cast h).val = s.val := by cases h; rfl

@[simp] lemma QSpec.cast_map {A B : Sq n} (h : A=B) (s : QSpec A) (f : ℝ→ℝ) :
    (s.cast h).map f = s.map f := by cases h; rfl

@[simp] lemma relQ_cast {A A' B B' : Sq n} (s : QSpec A) (t : QSpec B)
    (h : A=A') (he : B=B') :
    relQ (s.cast h) (t.cast he) = relQ s t := by cases h; cases he; rfl

lemma QSpec.self_log {A : Sq n} (s : QSpec A) :
    rt (A*s.map Real.log) = -entropyQ s := by
  have h1 : s.Uᴴ*s.map Real.log*s.U = rd (Real.log ∘ s.val) := by
    unfold QSpec.map
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,s.left,one_mul,Matrix.mul_assoc,s.left,mul_one]
  rw [s.rt_mul,h1,rt_rd_mul,entropyQ,← Finset.sum_neg_distrib]
  simp [Real.negMulLog]

lemma QSpec.conj_map {A : Sq n} (s : QSpec A) (T : Sq n)
    (hL : Tᴴ*T=1) (hR : T*Tᴴ=1) (f : ℝ→ℝ) :
    (s.unitConj T hL hR).map f = T*s.map f*Tᴴ := by
  simp only [QSpec.unitConj,QSpec.map,Matrix.conjTranspose_mul,Matrix.mul_assoc]

lemma QSpec.map_fixed {A : Sq n} (s : QSpec A) (T : Sq n)
    (hL : Tᴴ*T=1) (hR : T*Tᴴ=1) (he : T*A*Tᴴ=A) (f : ℝ→ℝ) :
    T*s.map f*Tᴴ = s.map f := by
  have h := ((s.unitConj T hL hR).cast he).map_eq s f
  simpa only [QSpec.cast_map,QSpec.conj_map] using h

lemma sum_shift {k : Type*} [Fintype k] (p : k→ℝ) (hp : ∑ i,p i=1)
    (F : k→Sq n) (r : ℝ) :
    (∑ i,p i•(F i+r•(1:Sq n))) = (∑ i,p i•F i)+r•1 := by
  simp only [smul_add,Finset.sum_add_distrib,smul_smul,← Finset.sum_smul,
    ← Finset.sum_mul,hp,one_mul]

lemma conj_shift (T A : Sq n) (hR : T*Tᴴ=1) (r : ℝ) :
    T*(A+r•(1:Sq n))*Tᴴ = T*A*Tᴴ+r•1 := by
  simp [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,hR]

lemma rt_sum_mul {k : Type*} [Fintype k] (p : k→ℝ) (F:k→Sq n) (B:Sq n) :
    rt ((∑ i,p i•F i)*B) = ∑ i,p i*rt (F i*B) := by
  simp only [Matrix.sum_mul,Matrix.smul_mul,rt_sum,rt_smul]

lemma rt_fixed_conjugation (T G L : Sq n)
    (hL : Tᴴ*T=1) (_hR : T*Tᴴ=1) (hFix : T*L*Tᴴ=L) :
    rt (T*G*Tᴴ*L) = rt (G*L) := by
  have hh : Tᴴ*L*T=L := by
    nth_rewrite 1 [← hFix]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hL,one_mul,Matrix.mul_assoc,hL,mul_one]
  calc
    rt (T*G*Tᴴ*L) = rt (T*(G*Tᴴ*L)) := by simp only [Matrix.mul_assoc]
    _ = rt ((G*Tᴴ*L)*T) := rt_mul_comm _ _
    _ = rt (G*(Tᴴ*L*T)) := by simp only [Matrix.mul_assoc]
    _ = rt (G*L) := by rw [hh]

lemma shifted_continuous {A : Sq n} (s : QSpec A) :
    Continuous (fun r : ℝ => entropyQ (s.shift r)) := by
  unfold entropyQ
  apply continuous_finsetSum
  intro i _
  exact Real.continuous_negMulLog.comp (continuous_const.add continuous_id)

@[simp] lemma entropy_shift_zero {A : Sq n} (s : QSpec A) :
    entropyQ (s.shift 0) = entropyQ s := by
  simp [entropyQ,QSpec.shift,Pi.add_apply]

theorem twirl_entropy {k : Type*} [Fintype k] (p : k→ℝ) (hp : ∀ i,0≤p i)
    (hp1 : ∑ i,p i=1)
    (F T : k→Sq n) (G D : Sq n)
    (sF : ∀ i,QSpec (F i)) (sG : QSpec G) (sD : QSpec D)
    (hFpos : ∀ i j,0≤(sF i).val j) (hGpos : ∀ j,0≤sG.val j) (hDpos : ∀ j,0≤sD.val j)
    (hL : ∀ i,(T i)ᴴ*T i=1) (hR : ∀ i,T i*(T i)ᴴ=1)
    (hF : ∑ i,p i•F i=G) (hMean : ∑ i,p i•(T i*G*(T i)ᴴ)=D)
    (hFixF : ∀ i,T i*F i*(T i)ᴴ=F i)
    (hFixD : ∀ i,T i*D*(T i)ᴴ=D) :
    entropyQ sD + (∑ i,p i*entropyQ (sF i)) ≤ 2*entropyQ sG := by
  have shifted (r : ℝ) (hr : 0<r) :
      entropyQ (sD.shift r) + (∑ i,p i*entropyQ ((sF i).shift r)) ≤
      2*entropyQ (sG.shift r) := by
    let fr i := F i+r•(1:Sq n)
    let gr := G+r•(1:Sq n)
    let dr := D+r•(1:Sq n)
    let f₁ i := T i*fr i*(T i)ᴴ
    let g₁ i := T i*gr*(T i)ᴴ
    let sf₁ i := ((sF i).shift r).unitConj (T i) (hL i) (hR i)
    let sg₁ i := (sG.shift r).unitConj (T i) (hL i) (hR i)
    have hff i : f₁ i = fr i := by
      unfold f₁ fr
      rw [conj_shift _ _ (hR i),hFixF i]
    have hfixDr i : T i*dr*(T i)ᴴ=dr := by
      unfold dr
      rw [conj_shift _ _ (hR i),hFixD i]
    have hmf : (∑ i,p i•fr i)=gr := by
      unfold fr gr
      rw [sum_shift _ hp1,hF]
    have hmf₁ : (∑ i,p i•f₁ i)=gr := by simp_rw [hff,hmf]
    have hmg₁ : (∑ i,p i•g₁ i)=dr := by
      unfold g₁ gr dr
      simp_rw [conj_shift _ _ (hR _)]
      rw [sum_shift _ hp1,hMean]
    have hv : relQ (sG.shift r) (sD.shift r) ≤
      ∑ i,p i * relQ ((sF i).shift r) (sG.shift r) := by
      have hh := relQ_joint_convex p hp f₁ g₁ sf₁ sg₁
        (fun i j => add_pos_of_nonneg_of_pos (hFpos i j) hr)
        (fun i j => add_pos_of_nonneg_of_pos (hGpos j) hr)
        ((sG.shift r).cast hmf₁.symm) ((sD.shift r).cast hmg₁.symm)
        (fun j => by simp [QSpec.shift]; exact add_pos_of_nonneg_of_pos (hGpos j) hr)
        (fun j => by simp [QSpec.shift]; exact add_pos_of_nonneg_of_pos (hDpos j) hr)
      simpa only [relQ_cast,sf₁,sg₁,relQ_unitConj] using hh
    have hrhs : (∑ i,p i * relQ ((sF i).shift r) (sG.shift r)) =
      entropyQ (sG.shift r) - ∑ i,p i*entropyQ ((sF i).shift r) := by
      simp only [relQ_trace,mul_sub,Finset.sum_sub_distrib,mul_neg,Finset.sum_neg_distrib]
      change -(∑ i,p i*entropyQ ((sF i).shift r))
        - (∑ i,p i*rt (fr i*(sG.shift r).map Real.log)) = _
      rw [← rt_sum_mul,hmf,(sG.shift r).self_log]
      ring
    have hleft : relQ (sG.shift r) (sD.shift r) =
      entropyQ (sD.shift r) - entropyQ (sG.shift r) := by
      rw [relQ_trace]
      have hm : rt (dr*(sD.shift r).map Real.log) = rt (gr*(sD.shift r).map Real.log) := by
        calc
          rt (dr*(sD.shift r).map Real.log)
            = ∑ i,p i*rt (g₁ i*(sD.shift r).map Real.log) := by rw [← rt_sum_mul,hmg₁]
          _ = ∑ i,p i*rt (gr*(sD.shift r).map Real.log) := by
            congr 1; ext i; congr 1
            exact rt_fixed_conjugation (T i) gr _ (hL i) (hR i)
              ((sD.shift r).map_fixed (T i) (hL i) (hR i) (hfixDr i) Real.log)
          _ = _ := by rw [← Finset.sum_mul,hp1,one_mul]
      change -entropyQ (sG.shift r) - rt (gr*(sD.shift r).map Real.log) = _
      rw [← hm,(sD.shift r).self_log]
      ring
    rw [hrhs,hleft] at hv
    linarith
  let g (r : ℝ) := 2*entropyQ (sG.shift r) - entropyQ (sD.shift r)
    - ∑ i,p i*entropyQ ((sF i).shift r)
  have hcont : Continuous g := by
    apply Continuous.sub
    · exact (continuous_const.mul (shifted_continuous sG)).sub (shifted_continuous sD)
    · apply continuous_finsetSum
      intro i _
      exact continuous_const.mul (shifted_continuous (sF i))
  have hclosed : IsClosed {r | 0≤g r} := isClosed_le continuous_const hcont
  have hsub : Set.Ioi (0:ℝ) ⊆ {r | 0≤g r} := by
    intro r hr
    change 0≤g r
    unfold g
    linarith [shifted r hr]
  have hz : (0:ℝ) ∈ closure (Set.Ioi (0:ℝ)) := by rw [closure_Ioi]; simp
  have hh := closure_minimal hsub hclosed hz
  change 0≤g 0 at hh
  simp only [g,entropy_shift_zero] at hh
  linarith

#print axioms twirl_entropy
end
end SpinEntropy
