module
public import OrdExAnchorACheck00
public import OrdExAnchorACheck01
public import OrdExAnchorACheck02
public import OrdExAnchorACheck03
public import OrdExAnchorACheck04
public import OrdExAnchorACheck05
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem span_a(P:Fin 180→Prop)(H:∀i:Fin 18,∀j:Fin 10,P (aidxa i j)):∀x,P x:=by
  intro x
  obtain ⟨⟨i,j⟩,h⟩:=(finProdFinEquiv (m:=18) (n:=10)).surjective x
  rw[←h]
  exact H i j
def anchor_a : AnchorCert ga where
  words:=wsa
  rows:=rowsa
  inv:=inva
  tight:=by
    apply span_a
    intro i
    fin_cases i
    · exact cka00_t
    · exact cka01_t
    · exact cka02_t
    · exact cka03_t
    · exact cka04_t
    · exact cka05_t
    · exact cka06_t
    · exact cka07_t
    · exact cka08_t
    · exact cka09_t
    · exact cka10_t
    · exact cka11_t
    · exact cka12_t
    · exact cka13_t
    · exact cka14_t
    · exact cka15_t
    · exact cka16_t
    · exact cka17_t
  matchRows:=by
    unfold squareMatches
    apply span_a
    intro i
    fin_cases i
    · exact cka00_m
    · exact cka01_m
    · exact cka02_m
    · exact cka03_m
    · exact cka04_m
    · exact cka05_m
    · exact cka06_m
    · exact cka07_m
    · exact cka08_m
    · exact cka09_m
    · exact cka10_m
    · exact cka11_m
    · exact cka12_m
    · exact cka13_m
    · exact cka14_m
    · exact cka15_m
    · exact cka16_m
    · exact cka17_m
  inverse:=by
    unfold squareInverse
    apply span_a
    intro i
    fin_cases i
    · exact cka00_i
    · exact cka01_i
    · exact cka02_i
    · exact cka03_i
    · exact cka04_i
    · exact cka05_i
    · exact cka06_i
    · exact cka07_i
    · exact cka08_i
    · exact cka09_i
    · exact cka10_i
    · exact cka11_i
    · exact cka12_i
    · exact cka13_i
    · exact cka14_i
    · exact cka15_i
    · exact cka16_i
    · exact cka17_i
end OrdinaryExcess
