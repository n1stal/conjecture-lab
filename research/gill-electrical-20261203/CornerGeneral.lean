module
public import CornerBell

@[expose] public section
namespace GillBell
open scoped BigOperators
noncomputable section
variable {A B OA OB : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def payoff (W : A → B → OA → OB → ℝ) (a : A → OA) (b : B → OB) : ℝ :=
  ∑ i, ∑ j, W i j (a i) (b j)

def pick {T : Type} (x y : T) (a : Bit) : T := if a=0 then x else y

def restricted (W : A → B → OA → OB → ℝ) (a₀ a₁ : A → OA) (b₀ b₁ : B → OB)
    (i : A) (j : B) (a b : Bit) : ℝ := W i j (pick (a₀ i) (a₁ i) a) (pick (b₀ j) (b₁ j) b)

def fConst (W : Bit → Bit → ℝ) : ℝ := (W 0 0+W 0 1+W 1 0+W 1 1)/4
def fA (W : Bit → Bit → ℝ) : ℝ := (W 0 0+W 0 1-W 1 0-W 1 1)/4
def fB (W : Bit → Bit → ℝ) : ℝ := (W 0 0-W 0 1+W 1 0-W 1 1)/4
def fCross (W : Bit → Bit → ℝ) : ℝ := (W 0 0-W 0 1-W 1 0+W 1 1)/4

theorem fourier (W : Bit → Bit → ℝ) (a b : Bit) :
    W a b = fConst W+fA W*bitSign a+fB W*bitSign b+fCross W*bitSign a*bitSign b := by
  fin_cases a <;> fin_cases b <;> simp [fConst,fA,fB,fCross,bitSign] <;> ring

def rConst (W : A → B → Bit → Bit → ℝ) : ℝ := ∑ i, ∑ j, fConst (W i j)
def rA (W : A → B → Bit → Bit → ℝ) (i:A) : ℝ := ∑ j, fA (W i j)
def rB (W : A → B → Bit → Bit → ℝ) (j:B) : ℝ := ∑ i, fB (W i j)
def rCross (W : A → B → Bit → Bit → ℝ) (i:A) (j:B) : ℝ := fCross (W i j)

omit [DecidableEq A] [DecidableEq B] in theorem binary_fourier_sum (W : A → B → Bit → Bit → ℝ)
    (a : A → Bit) (b : B → Bit) :
    (∑ i, ∑ j, W i j (a i) (b j)) = rConst W +
      classicalScore (rA W) (rB W) (rCross W) (fun i=>bitSign (a i)) (fun j=>bitSign (b j)) := by
  have hid (i:A) (j:B) := fourier (W i j) (a i) (b j)
  simp_rw [hid]
  simp_rw [Finset.sum_add_distrib]
  unfold rConst classicalScore rA rB rCross
  rw [show (∑ i, ∑ j, fA (W i j)*bitSign (a i)) =
       ∑ i, (∑ j,fA (W i j))*bitSign (a i) by simp [Finset.sum_mul]]
  rw [show (∑ i, ∑ j, fB (W i j)*bitSign (b j)) =
       ∑ j, (∑ i,fB (W i j))*bitSign (b j) by rw [Finset.sum_comm]; simp [Finset.sum_mul]]
  ring

omit [DecidableEq A] [DecidableEq B] in theorem weighted_fourier (W : A → B → Bit → Bit → ℝ)
    (ε:ℝ) (u:A→ℝ) (v:B→ℝ) :
    (∑ i, ∑ j, ∑ a:Bit, ∑ b:Bit, W i j a b * prob ε (u i) (v j) a b) = rConst W +
      bornScore (rA W) (rB W) (rCross W) ε u v := by
  rw [bornScore_eq]
  have hcell (i:A) (j:B) : (∑ a:Bit, ∑ b:Bit, W i j a b*prob ε (u i) (v j) a b) =
      fConst (W i j)+ fA (W i j)*(stateZ ε*cosParam (u i)) +
      fB (W i j)*(stateZ ε*cosParam (v j)) +
      fCross (W i j)*(cosParam (u i)*cosParam (v j)+stateX ε*sinParam (u i)*sinParam (v j)) := by
    have hterm (a b:Bit) : W i j a b*prob ε (u i) (v j) a b =
      fConst (W i j)*prob ε (u i) (v j) a b +
      fA (W i j)*(bitSign a*prob ε (u i) (v j) a b) +
      fB (W i j)*(bitSign b*prob ε (u i) (v j) a b) +
      fCross (W i j)*(bitSign a*bitSign b*prob ε (u i) (v j) a b) := by
      conv_lhs => rw [fourier (W i j) a b]
      ring
    simp_rw [hterm,Finset.sum_add_distrib,←Finset.mul_sum]
    rw [prob_unit]
    have ha : (∑ a:Bit, bitSign a * ∑ b:Bit,prob ε (u i) (v j) a b) = stateZ ε*cosParam (u i) := by
      simpa only [Finset.mul_sum] using prob_A ε (u i) (v j)
    rw [ha,prob_B,prob_AB]
    ring
  simp_rw [hcell,Finset.sum_add_distrib]
  unfold quantumScore rConst rA rB rCross
  rw [show (∑ i,∑ j,fA (W i j)*(stateZ ε*cosParam (u i))) =
       ∑ i,(∑ j,fA (W i j))*(stateZ ε*cosParam (u i)) by simp [Finset.sum_mul]]
  rw [show (∑ i,∑ j,fB (W i j)*(stateZ ε*cosParam (v j))) =
       ∑ j,(∑ i,fB (W i j))*(stateZ ε*cosParam (v j)) by rw [Finset.sum_comm]; simp [Finset.sum_mul]]
  ring


omit [DecidableEq B] in theorem row_optimal (W : A → B → OA → OB → ℝ) (L:ℝ)
    (hvalid:∀ a b,payoff W a b≤L) (a:A→OA) (b:B→OB) (h:payoff W a b=L)
    (x:A) (o:OA) : (∑ j,W x j o (b j))≤∑ j,W x j (a x) (b j) := by
  let a' : A→OA := fun i=>if i=x then o else a i
  have hv := hvalid a' b
  have hid : payoff W a' b = payoff W a b + (∑ j,W x j o (b j))-(∑ j,W x j (a x) (b j)) := by
    have hterm (i:A) : (∑ j,W i j (a' i) (b j)) = (∑ j,W i j (a i) (b j)) +
        if i=x then (∑ j,W i j o (b j))-(∑ j,W i j (a i) (b j)) else 0 := by
      by_cases hi:i=x <;> simp [a',hi]
    unfold payoff
    simp_rw [hterm,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    ring
  linarith

omit [DecidableEq A] in theorem column_optimal (W : A → B → OA → OB → ℝ) (L:ℝ)
    (hvalid:∀ a b,payoff W a b≤L) (a:A→OA) (b:B→OB) (h:payoff W a b=L)
    (y:B) (o:OB) : (∑ i,W i y (a i) o)≤∑ i,W i y (a i) (b y) := by
  apply row_optimal (fun j i y x=>W i j x y) L _ b a _ y o
  · intro b' a'; unfold payoff; rw [Finset.sum_comm]; exact hvalid a' b'
  · unfold payoff at h ⊢; rw [Finset.sum_comm]; exact h

omit [DecidableEq B] in theorem row_tight (W : A → B → OA → OB → ℝ) (L:ℝ)
    (hvalid:∀ a b,payoff W a b≤L) (a a':A→OA) (b:B→OB)
    (h:payoff W a b=L) (h':payoff W a' b=L) (x:A) :
    (∑ j,W x j (a' x) (b j))=∑ j,W x j (a x) (b j) :=
  le_antisymm (row_optimal W L hvalid a b h x (a' x)) (row_optimal W L hvalid a' b h' x (a x))

omit [DecidableEq A] in theorem column_tight (W : A → B → OA → OB → ℝ) (L:ℝ)
    (hvalid:∀ a b,payoff W a b≤L) (a:A→OA) (b b':B→OB)
    (h:payoff W a b=L) (h':payoff W a b'=L) (y:B) :
    (∑ i,W i y (a i) (b' y))=∑ i,W i y (a i) (b y) :=
  le_antisymm (column_optimal W L hvalid a b h y (b' y)) (column_optimal W L hvalid a b' h' y (b y))

def restrictedBornScore (W : A → B → OA → OB → ℝ) (a₀ a₁:A→OA) (b₀ b₁:B→OB)
    (ε:ℝ) (u:A→ℝ) (v:B→ℝ) : ℝ :=
  ∑ i,∑ j,∑ a:Bit,∑ b:Bit,restricted W a₀ a₁ b₀ b₁ i j a b *prob ε (u i) (v j) a b

/-- Every three-corner obstruction with full event coverage gives an actual
strict violation by some two-qubit state and outcome-coarsened projective
measurements. No bound on the number or type of outcomes is imposed. -/
theorem full_corner_violation (W : A → B → OA → OB → ℝ) (L:ℝ)
    (hvalid:∀ a b,payoff W a b≤L)
    (hevents:∀ x y (o:OA) (p:OB),∃ a b,payoff W a b=L ∧ a x=o ∧ b y=p)
    (a₀ a₁:A→OA) (b₀ b₁:B→OB)
    (h00:payoff W a₀ b₀=L) (h10:payoff W a₁ b₀=L)
    (h01:payoff W a₀ b₁=L) (h11:payoff W a₁ b₁<L) :
    ∃ a₂ b₂ ε u v, 0<ε ∧ L<restrictedBornScore W a₀ a₂ b₀ b₂ ε u v := by
  have hxy : ∃ x y, W x y (a₀ x) (b₀ y)-W x y (a₀ x) (b₁ y)-
      W x y (a₁ x) (b₀ y)+W x y (a₁ x) (b₁ y)≠0 := by
    by_contra! hn
    have hz : (∑ i,∑ j,(W i j (a₀ i) (b₀ j)-W i j (a₀ i) (b₁ j)-
        W i j (a₁ i) (b₀ j)+W i j (a₁ i) (b₁ j)))=0 := by simp [hn]
    simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at hz
    unfold payoff at h00 h10 h01 h11
    linarith
  obtain ⟨x,y,hxy⟩ := hxy
  obtain ⟨a₂,b₂,h22,ha,hb⟩ := hevents x y (a₁ x) (b₁ y)
  let T := restricted W a₀ a₂ b₀ b₂
  let K := L-rConst T
  have hplus : classicalScore (rA T) (rB T) (rCross T) (fun _=>1) (fun _=>1)=K := by
    have h := binary_fourier_sum T (fun _=>0) (fun _=>0)
    change payoff W a₀ b₀ = _ at h
    simp [bitSign] at h
    dsimp [K]; linarith
  have hminus : classicalScore (rA T) (rB T) (rCross T) (fun _=>-1) (fun _=>-1)=K := by
    have h := binary_fourier_sum T (fun _=>1) (fun _=>1)
    have hn : (∑ i,∑ j,T i j 1 1)=payoff W a₂ b₂ := by simp [T,restricted,pick,payoff]
    rw [hn] at h
    simp [bitSign] at h
    dsimp [K]; linarith
  have htA : rA T x+∑ j,rCross T x j=0 := by
    have ht := row_tight W L hvalid a₀ a₁ b₀ h00 h10 x
    have hs : (∑ j,T x j 1 0)=(∑ j,T x j 0 0) := by
      simpa [T,restricted,pick,ha] using ht
    unfold rA rCross fA fCross
    rw [←Finset.sum_add_distrib]
    have hid (j:B) : (T x j 0 0+T x j 0 1-T x j 1 0-T x j 1 1)/4+
      (T x j 0 0-T x j 0 1-T x j 1 0+T x j 1 1)/4 = (T x j 0 0-T x j 1 0)/2 := by ring
    simp_rw [hid,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_sub_distrib,hs,sub_self,zero_mul]
  have htB : rB T y+∑ i,rCross T i y=0 := by
    have ht := column_tight W L hvalid a₀ b₀ b₁ h00 h01 y
    have hs : (∑ i,T i y 0 1)=(∑ i,T i y 0 0) := by
      simpa [T,restricted,pick,hb] using ht
    unfold rB rCross fB fCross
    rw [←Finset.sum_add_distrib]
    have hid (i:A) : (T i y 0 0-T i y 0 1+T i y 1 0-T i y 1 1)/4+
      (T i y 0 0-T i y 0 1-T i y 1 0+T i y 1 1)/4 = (T i y 0 0-T i y 0 1)/2 := by ring
    simp_rw [hid,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_sub_distrib,hs,sub_self,zero_mul]
  have hr : rA T x≤0 := by
    have ht := row_optimal W L hvalid a₂ b₂ h22 x (a₀ x)
    have hs : (∑ j,T x j 0 1)≤(∑ j,T x j 1 1) := by
      simpa [T,restricted,pick] using ht
    have hz : -rA T x+∑ j,rCross T x j ≥0 := by
      unfold rA rCross fA fCross
      rw [←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
      have hid (j:B) : -((T x j 0 0+T x j 0 1-T x j 1 0-T x j 1 1)/4)+
        (T x j 0 0-T x j 0 1-T x j 1 0+T x j 1 1)/4 = (T x j 1 1-T x j 0 1)/2 := by ring
      simp_rw [hid,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_sub_distrib]
      linarith
    linarith
  have hs : rB T y≤0 := by
    have ht := column_optimal W L hvalid a₂ b₂ h22 y (b₀ y)
    have hs : (∑ i,T i y 1 0)≤(∑ i,T i y 1 1) := by
      simpa [T,restricted,pick] using ht
    have hz : -rB T y+∑ i,rCross T i y ≥0 := by
      unfold rB rCross fB fCross
      rw [←Finset.sum_neg_distrib,←Finset.sum_add_distrib]
      have hid (i:A) : -((T i y 0 0-T i y 0 1+T i y 1 0-T i y 1 1)/4)+
        (T i y 0 0-T i y 0 1-T i y 1 0+T i y 1 1)/4 = (T i y 1 1-T i y 1 0)/2 := by ring
      simp_rw [hid,div_eq_mul_inv,←Finset.sum_mul,Finset.sum_sub_distrib]
      linarith
    linarith
  have hc : rCross T x y≠0 := by
    unfold rCross fCross
    simp [T,restricted,pick,ha,hb,hxy]
  obtain ⟨ε,hε,u,v,hv⟩ := corner_violation_born (rA T) (rB T) (rCross T) K x y hplus hminus htA htB hr hs hc
  refine ⟨a₂,b₂,ε,u,v,hε,?_⟩
  change L<(∑ i,∑ j,∑ a:Bit,∑ b:Bit,T i j a b*prob ε (u i) (v j) a b)
  rw [weighted_fourier]
  dsimp [K] at hv
  linarith

#print axioms full_corner_violation

end
end GillBell
