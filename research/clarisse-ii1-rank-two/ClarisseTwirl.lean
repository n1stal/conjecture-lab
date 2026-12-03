module
public import ClarisseConeOps
public import ClarisseBloch

@[expose] public section
open Finset Matrix Complex PPTBoundary QubitCollar SchmidtTwo SchmidtK SongChen
open scoped BigOperators ComplexConjugate ComplexOrder
namespace ClarisseK2
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1800000
variable {I:Type*}[Fintype I][DecidableEq I][Nonempty I]

def phaseTwist (θ:I→Fin 4)(z:I×I→ℂ):I×I→ℂ:=
  fun p=>conj (phase (θ p.1))*phase (θ p.2)*z p
theorem phaseTwist_rank {z:I×I→ℂ}(hz:rankK 2 z)(θ:I→Fin 4):
    rankK 2 (phaseTwist θ z):=by
  obtain ⟨a,b,e⟩:=hz
  refine ⟨fun k i=>conj (phase (θ i))*a k i,fun k j=>phase (θ j)*b k j,?_⟩
  ext p
  simp only [phaseTwist,e,Finset.sum_apply,prodVec,mul_sum]
  apply sum_congr rfl
  intro k _
  ring

/-- Exact conjugate local diagonal phase twirl of one physical ray. -/
def rayTwirl (z:I×I→ℂ):Mat I I:=
  (Fintype.card (I→Fin 4):ℝ)⁻¹ • ∑θ:I→Fin 4,dyad (phaseTwist θ z) (phaseTwist θ z)

theorem rayTwirl_SN2 {z:I×I→ℂ}(hz:rankK 2 z):
    schmidtK 2 (rayTwirl z):=by
  unfold rayTwirl
  apply SNk_smul
  · apply SN2_sum;intro θ
    exact SN2_ray _ (phaseTwist_rank hz θ)
  · positivity

theorem phaseMoment (i j k l:I):
    (Fintype.card (I→Fin 4):ℂ)⁻¹*(∑θ:I→Fin 4,phaseMonomial θ i j l k)=
      if (i=j∧k=l)∨(i=k∧j=l) then 1 else 0:=by
  classical
  have cn:(Fintype.card (I→Fin 4):ℂ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  by_cases h1:i=j∧k=l
  · obtain ⟨rfl,rfl⟩:=h1
    have hone(θ:I→Fin 4):phaseMonomial θ i i k k=1:=by
      unfold phaseMonomial
      rw [mul_comm (conj (phase (θ i))) (phase (θ i)),phase_mul_conj,one_mul,
        mul_comm (conj (phase (θ k))) (phase (θ k)),phase_mul_conj]
    simp [hone,cn]
  · by_cases h2:i=k∧j=l
    · obtain ⟨rfl,rfl⟩:=h2
      have hone(θ:I→Fin 4):phaseMonomial θ i j j i=1:=by
        unfold phaseMonomial
        calc
          _=(phase (θ i)*conj (phase (θ i)))*(phase (θ j)*conj (phase (θ j))):=by ring
          _=1:=by rw [phase_mul_conj,phase_mul_conj,mul_one]
      simp [hone,cn]
    · have hn1:¬(i=j∧l=k):=fun h=>h1 ⟨h.1,h.2.symm⟩
      have hn2:¬(i=k∧l=j):=fun h=>h2 ⟨h.1,h.2.symm⟩
      rw [monomial_sum_unbalanced i j l k hn1 hn2]
      simp [h1,h2]

theorem rayTwirl_entry (z:I×I→ℂ)(p q:I×I):
    rayTwirl z p q=if (p.1=p.2∧q.1=q.2)∨p=q then z p*conj (z q) else 0:=by
  classical
  rcases p with ⟨i,j⟩
  rcases q with ⟨k,l⟩
  unfold rayTwirl
  simp only [Matrix.smul_apply,Matrix.sum_apply,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  have e(θ:I→Fin 4):dyad (phaseTwist θ z) (phaseTwist θ z) (i,j) (k,l)=
      phaseMonomial θ i j l k*(z (i,j)*conj (z (k,l))):=by
    simp [dyad_apply,phaseTwist,phaseMonomial,map_mul]
    ring
  simp_rw [e]
  rw [←sum_mul,←mul_assoc,phaseMoment]
  simp only [Prod.mk.injEq]
  split_ifs <;> ring

#print axioms rayTwirl_SN2
#print axioms rayTwirl_entry
end
end ClarisseK2

