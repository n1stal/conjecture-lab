module
public import ContactShapes
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
open Matrix Finset Complex Polynomial
open scoped Topology ComplexOrder ComplexConjugate BigOperators
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def PolyLine (f:ℂ→ℂ) : Prop := ∃p:Polynomial ℂ, ∀z,p.eval z=f z
theorem pl_id : PolyLine id := ⟨X,by simp⟩
theorem pl_const (c:ℂ) : PolyLine (fun _ => c) := ⟨C c,by simp⟩
theorem pl_add {f g:ℂ→ℂ} (hf:PolyLine f) (hg:PolyLine g) :
    PolyLine (fun z=>f z+g z) := by
  obtain ⟨p,hp⟩:=hf; obtain ⟨q,hq⟩:=hg; exact ⟨p+q,by simp [hp,hq]⟩
theorem pl_sub {f g:ℂ→ℂ} (hf:PolyLine f) (hg:PolyLine g) :
    PolyLine (fun z=>f z-g z) := by
  obtain ⟨p,hp⟩:=hf; obtain ⟨q,hq⟩:=hg; exact ⟨p-q,by simp [hp,hq]⟩
theorem pl_mul {f g:ℂ→ℂ} (hf:PolyLine f) (hg:PolyLine g) :
    PolyLine (fun z=>f z*g z) := by
  obtain ⟨p,hp⟩:=hf; obtain ⟨q,hq⟩:=hg; exact ⟨p*q,by simp [hp,hq]⟩
theorem pl_comp {f g:ℂ→ℂ} (hf:PolyLine f) (hg:PolyLine g) :
    PolyLine (fun z=>f (g z)) := by
  obtain ⟨p,hp⟩:=hf; obtain ⟨q,hq⟩:=hg; exact ⟨p.comp q,by simp [Polynomial.eval_comp,hp,hq]⟩
theorem pl_conj {f:ℂ→ℂ} (hf:PolyLine f) : PolyLine (fun z=>conj (f (conj z))) := by
  obtain ⟨p,hp⟩:=hf
  refine ⟨p.map (starRingEnd ℂ),?_⟩; intro z
  have h:=Polynomial.hom_eval₂ p (RingHom.id ℂ) (starRingEnd ℂ) (conj z)
  simpa [Polynomial.eval₂_at_apply,Polynomial.eval_map,← hp] using h.symm
theorem pl_sum {ι:Type*} [Fintype ι] {f:ℂ→ι→ℂ} (hf:∀i,PolyLine (fun z=>f z i)) :
    PolyLine (fun z=>∑ i,f z i) := by
  choose p hp using hf
  exact ⟨∑ i,p i,by intro z; rw [Polynomial.eval_finsetSum]; simp [hp]⟩

theorem pl_zero {f:ℂ→ℂ} (hf:PolyLine f) (h:∀x:ℝ,f x=0) : ∀z,f z=0 := by
  obtain ⟨p,hp⟩:=hf
  have hp0 : p=0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro z ⟨x,rfl⟩; exact (hp _).trans (h x)
  intro z; rw [←hp,hp0,Polynomial.eval_zero]

theorem mixed_polarization {K:Type*} [Fintype K] (H:Matrix K K ℂ)
    (v:ℂ→K→ℂ) (pv:∀i,PolyLine (fun z=>v z i)) (h:∀z,ses H (v z) (v z)=0) :
    ∀s t,ses H (v s) (v t)=0 := by
  let T : ℂ→ℂ→ℂ := fun a b => ses H (v (conj (a-Complex.I*b))) (v (a+Complex.I*b))
  have line {a b:ℂ→ℂ} (ha:PolyLine a) (hb:PolyLine b) : PolyLine (fun z => T (a z) (b z)) := by
    apply pl_sum
    intro i
    let u := pl_mul (pl_const Complex.I) hb
    apply pl_mul
    · exact pl_comp (pl_conj (pv i)) (pl_sub ha u)
    · apply pl_sum; intro j
      exact pl_mul (pl_const (H i j)) (pl_comp (pv j) (pl_add ha u))
  have hr (a b:ℝ) : T a b=0 := by
    dsimp [T]; simpa using h ((a:ℂ)+Complex.I*b)
  have hr' (b:ℝ) (a:ℂ) : T a b=0 := pl_zero (line pl_id (pl_const b)) (fun a => hr a b) a
  have hall (a b:ℂ) : T a b=0 := pl_zero (line (pl_const a) pl_id) (fun b => hr' b a) b
  intro s t
  have hh:=hall ((conj s+t)/2) ((t-conj s)/(2*Complex.I))
  have he : Complex.I*((t-conj s)/(2*Complex.I))=(t-conj s)/2 := by
    field_simp
  dsimp [T] at hh; rw [he] at hh
  have h1 : (conj s+t)/2-(t-conj s)/2=conj s := by ring
  have h2 : (conj s+t)/2+(t-conj s)/2=t := by ring
  simpa [h1,h2] using hh
end
end PPTBoundary
