module
public import StarWall

@[expose] public section
namespace DouaiStar
open DouaiRankTwo Finset
variable {I : Type*} [DecidableEq I] {k : Nat}

/-- Labelled unimodular coordinate frame obtained from a maximal cone. -/
structure Frame (F : Fan I k) where
  sigma : Finset I
  present : sigma∈F.maxCones
  label : Coord k→I
  label_inj : Function.Injective label
  image_eq : univ.image label=sigma

theorem Frame.label_mem {F : Fan I k} (B : Frame F) (j : Coord k) : B.label j∈B.sigma := by
  rw [← B.image_eq]
  exact mem_image.mpr ⟨j,mem_univ _,rfl⟩

theorem Frame.sum_label {F : Fan I k} (B : Frame F) (f : I→ℝ) :
    (∑ j,f (B.label j))=∑ r∈B.sigma,f r := by
  rw [← B.image_eq,sum_image (fun _ _ _ _ he=>B.label_inj he)]

def Frame.forwardZ {F : Fan I k} (B : Frame F) (z : ZVec k) : ZVec k :=
  fun j=>dotZ (F.dual B.sigma (B.label j)) z

def Frame.forwardR {F : Fan I k} (B : Frame F) (x : RVec k) : RVec k :=
  fun j=>dotR (F.dual B.sigma (B.label j)) x

def Frame.backR {F : Fan I k} (B : Frame F) (x : RVec k) : RVec k :=
  fun j=>∑ p,x p*(F.ray (B.label p) j:ℝ)

theorem Frame.forward_cast {F : Fan I k} (B : Frame F) (z : ZVec k) :
    castV (B.forwardZ z)=B.forwardR (castV z) := by
  ext j
  exact (dot_cast _ _).symm

theorem Frame.back_forward {F : Fan I k} (B : Frame F) (x : RVec k) :
    B.backR (B.forwardR x)=x := by
  ext j
  unfold Frame.backR Frame.forwardR
  calc
    _ = ∑ r∈B.sigma,dotR (F.dual B.sigma r) x*(F.ray r j:ℝ) :=
      B.sum_label (fun r=>dotR (F.dual B.sigma r) x*(F.ray r j:ℝ))
    _ = x j := congrFun (F.reconstruct B.sigma B.present x) j

theorem Frame.forward_back {F : Fan I k} (B : Frame F) (x : RVec k) :
    B.forwardR (B.backR x)=x := by
  classical
  ext j
  unfold Frame.forwardR Frame.backR
  have hlin : dotR (F.dual B.sigma (B.label j)) (fun j'=>∑ p,
      x p*(F.ray (B.label p) j':ℝ))=
      ∑ p,x p*dotR (F.dual B.sigma (B.label j)) (castV (F.ray (B.label p))) := by
    unfold dotR castV
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro i _
    ring
  rw [hlin]
  have he : ∀ p:Coord k,x p*dotR (F.dual B.sigma (B.label j)) (castV (F.ray (B.label p)))=
      if p=j then x j else 0 := by
    intro p
    rw [dot_cast,F.dual_pair B.sigma B.present (B.label j) (B.label_mem j) (B.label p) (B.label_mem p)]
    by_cases hp:p=j
    · subst p; simp
    · have hn : B.label j≠B.label p := fun h=>hp (B.label_inj h.symm)
      simp [hp,hn]
  rw [sum_congr rfl (fun p _=>he p)]
  simp

theorem Frame.forward_injective {F : Fan I k} (B : Frame F) : Function.Injective B.forwardR := by
  intro x y he
  have h := congrArg B.backR he
  simpa only [B.back_forward] using h

def Frame.newRay {F : Fan I k} (B : Frame F) (r : I) : ZVec k := B.forwardZ (F.ray r)
def Frame.newDual {F : Fan I k} (B : Frame F) (σ:Finset I) (r:I) : ZVec k :=
  fun j=>dotZ (F.dual σ r) (F.ray (B.label j))

theorem Frame.combo_forward {F : Fan I k} (B : Frame F) (σ:Finset I) (c:I→ℝ) :
    combo B.newRay σ c=B.forwardR (combo F.ray σ c) := by
  ext j
  unfold Frame.forwardR
  rw [dot_combo]
  unfold combo Frame.newRay Frame.forwardZ
  apply sum_congr rfl
  intro r _
  rw [dot_cast]

theorem Frame.dual_eval {F : Fan I k} (B : Frame F) (σ:Finset I) (r:I) (x:RVec k) :
    dotR (B.newDual σ r) x=dotR (F.dual σ r) (B.backR x) := by
  unfold dotR Frame.newDual Frame.backR
  simp only [dotZ,Int.cast_sum,Int.cast_mul,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro p _
  ring

/-- Change lattice coordinates by an actual maximal cone's integral
basis. All finite fan properties are preserved. -/
noncomputable def Frame.rebase {F : Fan I k} (B : Frame F) : Fan I k where
  ray := B.newRay
  maxCones := F.maxCones
  dual := B.newDual
  card := F.card
  dual_pair := by
    intro σ hσ a ha b hb
    have he := B.dual_eval σ a (castV (B.newRay b))
    rw [dot_cast] at he
    have hc : castV (B.newRay b)=B.forwardR (castV (F.ray b)) := B.forward_cast _
    rw [hc,B.back_forward,dot_cast,F.dual_pair σ hσ a ha b hb] at he
    split at he <;> simp_all
  reconstruct := by
    intro σ hσ x
    have he := B.combo_forward σ (fun a=>dotR (B.newDual σ a) x)
    simp only [B.dual_eval] at he
    rw [F.reconstruct σ hσ,B.forward_back] at he
    simpa only [B.dual_eval] using he
  complete := by
    intro x
    obtain ⟨σ,hσ,c,hc,he⟩ := F.complete (B.backR x)
    refine ⟨σ,hσ,c,hc,?_⟩
    rw [B.combo_forward,he,B.forward_back]
  intersection := by
    intro σ hσ τ hτ c d hc hd he a ha hap
    rw [B.combo_forward,B.combo_forward] at he
    exact F.intersection σ hσ τ hτ c d hc hd (B.forward_injective he) a ha hap

/-- The new lattice coordinates send a frame generator to its unit vector. -/
theorem Frame.label_newRay {F : Fan I k} (B : Frame F) (i:Coord k) :
    B.newRay (B.label i)=fun j=>if j=i then 1 else 0 := by
  ext j
  unfold Frame.newRay Frame.forwardZ
  rw [F.dual_pair B.sigma B.present (B.label j) (B.label_mem j) (B.label i) (B.label_mem i)]
  by_cases h:j=i
  · simp [h]
  · have hn:B.label j≠B.label i:=fun he=>h (B.label_inj he)
    simp [h,hn]

#print axioms Frame.rebase
#print axioms Frame.label_newRay
end DouaiStar


