module

public import OboudiShape
public import OboudiConnected
public import OboudiParity

@[expose] public section

namespace Oboudi
open Polynomial OboudiTrace Finset
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
universe u
variable {V:Type u} [hF:Fintype V] [hE:DecidableEq V] (G:SimpleGraph V) [hA:DecidableRel G.Adj]

theorem global_from_connected
 (hClass:∀ (W:Type u) [hF:Fintype W] [hE:DecidableEq W] (H:SimpleGraph W) [hA:DecidableRel H.Adj],
   H.Connected → 3≤Fintype.card W → (overR (D H)).Splits →
   ∀ w∈nonleafSet H,(pendants H w).card=1 ∨ (pendants H w).card=2)
 (hs:(overR (D G)).Splits) : Sunlike G := by
 have hNZ : overR (D G)≠0 := by
   apply (Polynomial.map_ne_zero_iff Int.cast_injective).mpr
   intro he
   exact D_eval_neg_one_ne_zero G (he ▸ eval_zero)
 apply local_to_sunlike G
 apply component_local_to_global G
 intro C hF hD hn
 classical
 letI : Fintype ↑C.suppᶜ := Fintype.ofFinite _
 have hdiv := D_component_dvd G C
 obtain ⟨Q,hQ⟩ := hdiv
 have hRdiv : overR (D (G.induce C.supp)) ∣ overR (D G) := by
   refine ⟨overR Q,?_⟩
   rw [hQ]
   exact Polynomial.map_mul _
 have hSplit := hs.of_dvd hNZ hRdiv
 exact hClass _ (G.induce C.supp) C.connected_toSimpleGraph hn hSplit
/-- Oboudi (2016), Conjecture 1, repeated as Cosme–Álvarez–Zenteno Conjecture 5.2. -/
theorem conjecture (hs:(overR (D G)).Splits) : Sunlike G := by
 apply global_from_connected G _ hs
 intro W hF' hE' H hA' hConn hn hSplit
 exact connected_classification H hConn hn hSplit
#print axioms conjecture
end Oboudi
