module
public import PairTangent

@[expose] public section
namespace GillBell
open scoped BigOperators
noncomputable section
variable {A B OA OB : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def lapQ (C:A→B→ℝ) (u:A→ℝ) (v:B→ℝ) : ℝ := ∑ i,∑ j,C i j*(u i-v j)^2

omit [DecidableEq A] [DecidableEq B] in theorem lapQ_eq (r:A→ℝ) (s:B→ℝ) (C:A→B→ℝ) (u:A→ℝ) (v:B→ℝ) :
    tangentQ r s C 1 u v=lapQ C u v := by
  unfold tangentQ lapQ
  norm_num [stateZ,stateX]
  have ht (i:A) (j:B) : C i j*(u i-v j)^2=C i j*(u i)^2+C i j*(v j)^2-2*(C i j*u i*v j) := by ring
  simp only [ht,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
  rw [show (∑ i,∑ j,C i j*(u i)^2)=∑ i,(∑ j,C i j)*(u i)^2 by simp [Finset.sum_mul]]
  rw [show (∑ i,∑ j,C i j*(v j)^2)=∑ j,(∑ i,C i j)*(v j)^2 by rw [Finset.sum_comm];simp [Finset.sum_mul]]

/-- A linear term in an everywhere nonnegative quadratic with zero
constant term must vanish. -/
theorem linear_coeff_zero (a b:ℝ) (h:∀ t:ℝ,0≤a*t^2+b*t) : b=0 := by
  by_contra hb
  let d:=|a|+1
  have hd:0<d := by dsimp [d];positivity
  let t:=-b/d
  have hbad:a*t^2+b*t=b^2/d^2*(a-d) := by
    dsimp [t]; field_simp [ne_of_gt hd];ring
  have hn:a-d<0 := by dsimp [d];linarith [le_abs_self a]
  have hneg := mul_neg_of_pos_of_neg (div_pos (sq_pos_of_ne_zero hb) (sq_pos_of_ne_zero (ne_of_gt hd))) hn
  linarith [h t]

omit [DecidableEq B] in theorem lapQ_zero_row (C:A→B→ℝ) (u:A→ℝ) (v:B→ℝ)
    (hpsd:∀ x y,0≤lapQ C x y) (hz:lapQ C u v=0) :
    ∀ i, (∑ j,C i j*(u i-v j))=0 := by
  intro i
  let U (t:ℝ):A→ℝ := fun k=>if k=i then u k+t else u k
  have hdiff (t:ℝ) : lapQ C (U t) v =
      lapQ C u v+t^2*(∑ j,C i j)+2*t*(∑ j,C i j*(u i-v j)) := by
    unfold lapQ
    have ht (k:A) (j:B) : C k j*(U t k-v j)^2 =
      C k j*(u k-v j)^2 + (if k=i then C i j*t^2+2*t*(C i j*(u i-v j)) else 0) := by
      by_cases hk:k=i
      · subst k
        simp [U];ring
      · simp [U,hk]
    simp_rw [ht,Finset.sum_add_distrib]
    rw [show (∑ k,∑ j,if k=i then C i j*t^2+2*t*(C i j*(u i-v j)) else 0)=
      ∑ j,(C i j*t^2+2*t*(C i j*(u i-v j))) by rw [Finset.sum_comm];simp]
    simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
    ring
  have hh : ∀ t:ℝ,0≤(∑ j,C i j)*t^2+(2*(∑ j,C i j*(u i-v j)))*t := by
    intro t
    have ht:=hpsd (U t) v
    rw [hdiff,hz] at ht
    linarith
  have := linear_coeff_zero _ _ hh
  linarith

def flipBit (b:Bit):Bit := if b=0 then 1 else 0
theorem sign_flipBit (b:Bit) : bitSign (flipBit b)=-bitSign b := by
  fin_cases b <;> norm_num [flipBit,bitSign]

omit [DecidableEq B] in
/-- Given any four tight deterministic strategies such that at each setting
the two outcome labels are permuted between the pairs, lack of actual
quantum violation forces equality of the four individual row scores, not
merely equality of their summed Bell scores. -/
theorem no_advantage_parallelogram_row
    (W:A→B→OA→OB→ℝ) (L:ℝ)
    (a₀ a₁:A→OA) (b₀ b₁:B→OB)
    (h0:payoff W a₀ b₀=L) (h1:payoff W a₁ b₁=L)
    (hno:∀ a₂ a₃ b₂ b₃ ε u v,0<ε → restrictedBornScore W a₂ a₃ b₂ b₃ ε u v≤L)
    (t:A→Bit) (q:B→Bit)
    (ht:payoff W (fun i=>pick (a₀ i) (a₁ i) (t i)) (fun j=>pick (b₀ j) (b₁ j) (q j))=L)
    (hf:payoff W (fun i=>pick (a₀ i) (a₁ i) (flipBit (t i)))
         (fun j=>pick (b₀ j) (b₁ j) (flipBit (q j)))=L) :
    ∀ i,(∑ j,W i j (a₀ i) (b₀ j))+(∑ j,W i j (a₁ i) (b₁ j)) =
       (∑ j,W i j (pick (a₀ i) (a₁ i) (t i)) (pick (b₀ j) (b₁ j) (q j)))+
       (∑ j,W i j (pick (a₀ i) (a₁ i) (flipBit (t i))) (pick (b₀ j) (b₁ j) (flipBit (q j)))) := by
  let T:=restricted W a₀ a₁ b₀ b₁
  let u:A→ℝ:=fun i=>bitSign (t i)
  let v:B→ℝ:=fun j=>bitSign (q j)
  have hsign (b:Bit):bitSign b*bitSign b=1 := by fin_cases b <;> norm_num [bitSign]
  have hu (i:A):u i*u i=1 := hsign (t i)
  have hv (j:B):v j*v j=1 := hsign (q j)
  obtain ⟨hp,hn⟩:=pair_reference W L a₀ a₁ b₀ b₁ h0 h1
  have ht' := binary_fourier_sum T t q
  have hf' := binary_fourier_sum T (fun i=>flipBit (t i)) (fun j=>flipBit (q j))
  change payoff W (fun i=>pick (a₀ i) (a₁ i) (t i)) (fun j=>pick (b₀ j) (b₁ j) (q j)) = _ at ht'
  change payoff W (fun i=>pick (a₀ i) (a₁ i) (flipBit (t i))) (fun j=>pick (b₀ j) (b₁ j) (flipBit (q j))) = _ at hf'
  rw [ht] at ht';rw [hf] at hf'
  change L = rConst T+classicalScore (rA T) (rB T) (rCross T) u v at ht'
  simp only [sign_flipBit] at hf'
  change L = rConst T+classicalScore (rA T) (rB T) (rCross T) (fun i=>-u i) (fun j=>-v j) at hf'
  have hcross : (∑ i,∑ j,rCross T i j*u i*v j)=∑ i,∑ j,rCross T i j := by
    simp [classicalScore,Finset.sum_neg_distrib] at hp hn ht' hf'
    linarith
  have hz:lapQ (rCross T) u v=0 := by
    unfold lapQ
    have hterm (i:A) (j:B) : rCross T i j*(u i-v j)^2 =
        2*rCross T i j-2*(rCross T i j*u i*v j) := by
      nlinarith [congrArg (fun a:ℝ=>rCross T i j*a) (hu i),
        congrArg (fun a:ℝ=>rCross T i j*a) (hv j)]
    simp_rw [hterm,Finset.sum_sub_distrib,←Finset.mul_sum,hcross];ring
  have hpsd : ∀ x y,0≤lapQ (rCross T) x y := by
    intro x y
    have h:=no_advantage_pair_tangent W L a₀ a₁ b₀ b₁ h0 h1 hno 1 (by norm_num) x y
    change 0≤tangentQ (rA T) (rB T) (rCross T) 1 x y at h
    rw [lapQ_eq] at h;exact h
  intro i
  have hrow:=lapQ_zero_row (rCross T) u v hpsd hz i
  have hrow2 : (∑ j,rCross T i j)=(∑ j,rCross T i j*u i*v j) := by
    have h := congrArg (fun z:ℝ=>u i*z) hrow
    rw [Finset.mul_sum] at h
    have hterm (j:B) : u i*(rCross T i j*(u i-v j)) =
        rCross T i j-rCross T i j*u i*v j := by
      have := congrArg (fun z:ℝ=>rCross T i j*z) (hu i)
      nlinarith
    simp_rw [hterm,Finset.sum_sub_distrib,mul_zero] at h
    linarith
  change (∑ j,T i j 0 0)+(∑ j,T i j 1 1)=
      (∑ j,T i j (t i) (q j))+(∑ j,T i j (flipBit (t i)) (flipBit (q j)))
  have hsum (j:B) : T i j 0 0+T i j 1 1-T i j (t i) (q j)-T i j (flipBit (t i)) (flipBit (q j)) =
    2*rCross T i j-2*(rCross T i j*u i*v j) := by
    dsimp [u,v]
    generalize t i = a
    generalize q j = b
    fin_cases a <;> fin_cases b <;> norm_num [rCross,fCross,flipBit,bitSign] <;> ring
  have hsum0 : (∑ j,(T i j 0 0+T i j 1 1-T i j (t i) (q j)-T i j (flipBit (t i)) (flipBit (q j))))=0 := by
    simp_rw [hsum,Finset.sum_sub_distrib,←Finset.mul_sum,hrow2];ring
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib] at hsum0
  linarith

#print axioms no_advantage_parallelogram_row
end
end GillBell
