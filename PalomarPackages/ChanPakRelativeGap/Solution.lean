module
public import LERAsymptotic
@[expose] public section
open Finset
namespace LER
universe u
theorem chan_pak_sharp (c:ℕ) (hc:0<c) :
    (∀ (V:Type u) [_hF:Fintype V] [_hP:PartialOrder V] [_hE:DecidableEq V]
      [_hR:DecidableRel (fun a b:V=>a≤b)] (v:V),
      c * extensionCount (univ:Finset V) =
      (c+1) * extensionCount ((univ:Finset V).erase v) → c+1≤Fintype.card V) ∧
    (∃ (V:Type) (hF:Fintype V) (hP:PartialOrder V) (hE:DecidableEq V)
      (hR:DecidableRel (fun a b:V=>@LE.le V hP.toLE a b)) (v:V),
      @Fintype.card V hF=c+1 ∧
      @extensionCount V hP hE hR (@Finset.univ V hF)=c+1 ∧
      @extensionCount V hP hE hR (@Finset.erase V hE (@Finset.univ V hF) v)=c) := sharp_core c hc

theorem chan_pak_unrestricted_false (C:ℝ) (hC:0≤C) :
    ∃ c:ℕ, 0<c ∧
      ∀ (V:Type u) [_hF:Fintype V] [_hP:PartialOrder V] [_hE:DecidableEq V]
      [_hR:DecidableRel (fun a b:V=>a≤b)] (v:V),
      c*extensionCount (univ:Finset V)=(c+1)*extensionCount ((univ:Finset V).erase v) →
      ((c:ℝ)+1)/c+C*Real.log ((c:ℝ)+1)*Real.log (Real.log ((c:ℝ)+1)) < (Fintype.card V:ℝ) := unrestricted_core C hC

#print axioms chan_pak_sharp
#print axioms chan_pak_unrestricted_false
end LER
