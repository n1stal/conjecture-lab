module
public import GerlingWitness
@[expose] public section
namespace Gerling

def UniversalVertex {n:ℕ}(G:Graph n)(v:Fin n):Prop:=∀ w,w≠v→G v w=true

theorem graphA_no_universal : ¬∃v,UniversalVertex graphA v := by unfold UniversalVertex;decide
theorem graphB_universal : ∃v,UniversalVertex graphB v := by unfold UniversalVertex;decide

theorem graph_noniso :
    ¬∃ e:Equiv.Perm (Fin 8),∀ i j,graphA i j=graphB (e i) (e j) := by
  rintro ⟨e,h⟩
  obtain ⟨v,hv⟩:=graphB_universal
  apply graphA_no_universal
  refine ⟨e.symm v,?_⟩
  intro w hw
  have he:e w≠v := by
    intro hh
    exact hw (e.symm_apply_eq.mpr hh.symm).symm
  rw [h,e.apply_symm_apply]
  exact hv (e w) he

end Gerling
