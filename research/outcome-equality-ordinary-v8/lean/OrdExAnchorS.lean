module
public import OrdExAnchorSCheck00
public import OrdExAnchorSCheck01
public import OrdExAnchorSCheck02
public import OrdExAnchorSCheck03
public import OrdExAnchorSCheck04
public import OrdExAnchorSCheck05
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem span_s(P:Fin 180→Prop)(H:∀i:Fin 18,∀j:Fin 10,P (aidxs i j)):∀x,P x:=by
  intro x
  obtain ⟨⟨i,j⟩,h⟩:=(finProdFinEquiv (m:=18) (n:=10)).surjective x
  rw[←h]
  exact H i j
def anchor_s : AnchorCert gs where
  words:=wss
  rows:=rowss
  inv:=invs
  tight:=by
    apply span_s
    intro i
    fin_cases i
    · exact cks00_t
    · exact cks01_t
    · exact cks02_t
    · exact cks03_t
    · exact cks04_t
    · exact cks05_t
    · exact cks06_t
    · exact cks07_t
    · exact cks08_t
    · exact cks09_t
    · exact cks10_t
    · exact cks11_t
    · exact cks12_t
    · exact cks13_t
    · exact cks14_t
    · exact cks15_t
    · exact cks16_t
    · exact cks17_t
  matchRows:=by
    unfold squareMatches
    apply span_s
    intro i
    fin_cases i
    · exact cks00_m
    · exact cks01_m
    · exact cks02_m
    · exact cks03_m
    · exact cks04_m
    · exact cks05_m
    · exact cks06_m
    · exact cks07_m
    · exact cks08_m
    · exact cks09_m
    · exact cks10_m
    · exact cks11_m
    · exact cks12_m
    · exact cks13_m
    · exact cks14_m
    · exact cks15_m
    · exact cks16_m
    · exact cks17_m
  inverse:=by
    unfold squareInverse
    apply span_s
    intro i
    fin_cases i
    · exact cks00_i
    · exact cks01_i
    · exact cks02_i
    · exact cks03_i
    · exact cks04_i
    · exact cks05_i
    · exact cks06_i
    · exact cks07_i
    · exact cks08_i
    · exact cks09_i
    · exact cks10_i
    · exact cks11_i
    · exact cks12_i
    · exact cks13_i
    · exact cks14_i
    · exact cks15_i
    · exact cks16_i
    · exact cks17_i
end OrdinaryExcess
