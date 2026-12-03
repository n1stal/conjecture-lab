module
public import TileCoordinates

@[expose] public section
open Matrix Finset Complex
open scoped ComplexOrder ComplexConjugate BigOperators
namespace PPTBoundary
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
def phaseGram (P:I→Prop) (c:I→I→ℂ) (b:I→I→Bool) := ∀ t : I→ℂ,
  ∃ z : I→ℂ, ∀ i j, P i → P j → c i j*flin (b i j) (t i) (t j)=z i*conj (z j)

theorem phaseGram_of_tiles {H:Matrix (I×J) (I×J) ℂ} {u:I→J→ℂ} {c:I→I→ℂ} {b:I→I→Bool}
    (hH : H.IsHermitian) (hb : SongChen.BP H) (he : (H*H).trace.re=H.trace.re^2)
    (ho : ∀ i j, i≠j → linf (u i) (u j)=0)
    (ht : ∀ i j, tile H i j=c i j • oriented (b i j) (u i) (u j)) :
    phaseGram (fun i=>u i≠0) c b := by
  intro t
  obtain ⟨z,hz⟩:=flipped_all_compress hH hb he (dualVector u t)
  refine ⟨z,?_⟩
  intro i j hi hj; have hh:=hz i j
  rwa [ht,eval_oriented,dualVector_values ho _ i hi,dualVector_values ho _ j hj] at hh

@[simp] theorem flin_one (b:Bool) : flin b 1 1=1 := by cases b <;> simp [flin]
@[simp] theorem flin_self (b:Bool) (z:ℂ) : flin b z z=conj z*z := by cases b <;> rfl

theorem flin_inj (a b:Bool) (h:flin a Complex.I 1=flin b Complex.I 1) : a=b := by
  cases a <;> cases b <;> first | rfl | norm_num [flin,Complex.ext_iff] at h
theorem flin_rev (a b:Bool) (h:flin a Complex.I 1*flin b 1 Complex.I=1) : a=b := by
  cases a <;> cases b <;> first | rfl | norm_num [flin,Complex.ext_iff] at h

/-- Pair phases have one common orientation whenever these Hermitian Gram forms
all have rank at most one. The only probes needed are all ones and one phase i. -/
theorem phaseGram_global {P:I→Prop} {c:I→I→ℂ} {b:I→I→Bool}
    (hg:phaseGram P c b) (hc:∀i j, P i → P j → c i j≠0) (hd:∀i,P i → c i i=1) :
    ∃ (s:I→ℂ) (g:Bool), (∀i j,P i → P j → c i j=s i*conj (s j)) ∧
       (∀i j,P i → P j → i≠j → b i j=g) := by
  obtain ⟨s,hs'⟩:=hg (fun _=>1)
  have hs (i j:I) (hi:P i) (hj:P j) : c i j=s i*conj (s j) := by simpa using hs' i j hi hj
  have mult (t:I→ℂ) (i j k:I) (hi:P i) (hj:P j) (hk:P k) :
      (c i j*flin (b i j) (t i) (t j))*(c j k*flin (b j k) (t j) (t k))=
      (c i k*flin (b i k) (t i) (t k))*(c j j*flin (b j j) (t j) (t j)) := by
    obtain ⟨z,hz⟩:=hg t; rw [hz i j hi hj,hz j k hj hk,hz i k hi hk,hz j j hj hj]; ring
  have cmul (i j k:I) (hi:P i) (hj:P j) (hk:P k) : c i j*c j k=c i k := by
    simpa [hd _ hj] using mult (fun _=>1) i j k hi hj hk
  have row (i j k:I) (hi:P i) (hj:P j) (hk:P k) (hij:i≠j) (hik:i≠k) :
      b i j=b i k := by
    let t : I→ℂ := fun l=>if l=i then Complex.I else 1
    have hh:=mult t i j k hi hj hk
    simp [t,hij.symm,hik.symm,hd j hj] at hh
    have eqv : c i k*flin (b i j) Complex.I 1=c i k*flin (b i k) Complex.I 1 := by
      calc
        _ = (c i j*flin (b i j) Complex.I 1)*c j k := by rw [← cmul i j k hi hj hk]; ring
        _ = _ := hh
    have ee:=mul_left_cancel₀ (hc i k hi hk) eqv
    exact flin_inj _ _ ee
  have symm (i j:I) (hi:P i) (hj:P j) (hij:i≠j) : b i j=b j i := by
    let t : I→ℂ := fun l=>if l=i then Complex.I else 1
    have hh:=mult t i j i hi hj hi
    have hv : c i j*c j i=1 := by rw [cmul i j i hi hj hi,hd _ hi]
    simp [t,hij.symm,hd i hi,hd j hj] at hh
    have ev : flin (b i j) Complex.I 1*flin (b j i) 1 Complex.I=1 := by
      calc
        _ = (c i j*flin (b i j) Complex.I 1)*(c j i*flin (b j i) 1 Complex.I) := by
          calc
            _ = (c i j*c j i)*(flin (b i j) Complex.I 1*flin (b j i) 1 Complex.I) := by rw [hv,one_mul]
            _ = _ := by ring
        _ = _ := hh
    exact flin_rev _ _ ev
  by_cases hpair : ∃ a b:I, P a ∧ P b ∧ a≠b
  · obtain ⟨a,k,ha,hk,hak⟩:=hpair
    refine ⟨s,b a k,hs,?_⟩
    intro i j hi hj hij
    by_cases hia:i=a
    · subst i; exact row a j k ha hj hk hij hak
    exact (row i j a hi hj ha hij hia).trans ((symm i a hi ha hia).trans (row a i k ha hi hk (Ne.symm hia) hak))
  · exact ⟨s,true,hs,fun i j hi hj hij => (hpair ⟨i,j,hi,hj,hij⟩).elim⟩

#print axioms phaseGram_global
end
end PPTBoundary

