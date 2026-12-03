module
public import OrdExAnchorHCheck00
public import OrdExAnchorHCheck01
public import OrdExAnchorHCheck02
public import OrdExAnchorHCheck03
public import OrdExAnchorHCheck04
public import OrdExAnchorHCheck05
public import OrdExAnchorHCheck06
public import OrdExAnchorHCheck07
@[expose] public section
namespace OrdinaryExcess
set_option maxRecDepth 30000
set_option maxHeartbeats 0
theorem span_h(P:Fin 207→Prop)(H:∀i:Fin 23,∀j:Fin 9,P (aidxh i j)):∀x,P x:=by
  intro x
  obtain ⟨⟨i,j⟩,h⟩:=(finProdFinEquiv (m:=23) (n:=9)).surjective x
  rw[←h]
  exact H i j
def anchor_h : AnchorCertH where
  words:=wsh
  rows:=rowsh
  inv:=invh
  tight:=by
    apply span_h
    intro i
    fin_cases i
    · exact ckh00_t
    · exact ckh01_t
    · exact ckh02_t
    · exact ckh03_t
    · exact ckh04_t
    · exact ckh05_t
    · exact ckh06_t
    · exact ckh07_t
    · exact ckh08_t
    · exact ckh09_t
    · exact ckh10_t
    · exact ckh11_t
    · exact ckh12_t
    · exact ckh13_t
    · exact ckh14_t
    · exact ckh15_t
    · exact ckh16_t
    · exact ckh17_t
    · exact ckh18_t
    · exact ckh19_t
    · exact ckh20_t
    · exact ckh21_t
    · exact ckh22_t
  matchRows:=by
    unfold squareMatches
    apply span_h
    intro i
    fin_cases i
    · exact ckh00_m
    · exact ckh01_m
    · exact ckh02_m
    · exact ckh03_m
    · exact ckh04_m
    · exact ckh05_m
    · exact ckh06_m
    · exact ckh07_m
    · exact ckh08_m
    · exact ckh09_m
    · exact ckh10_m
    · exact ckh11_m
    · exact ckh12_m
    · exact ckh13_m
    · exact ckh14_m
    · exact ckh15_m
    · exact ckh16_m
    · exact ckh17_m
    · exact ckh18_m
    · exact ckh19_m
    · exact ckh20_m
    · exact ckh21_m
    · exact ckh22_m
  inverse:=by
    unfold squareInverse
    apply span_h
    intro i
    fin_cases i
    · exact ckh00_i
    · exact ckh01_i
    · exact ckh02_i
    · exact ckh03_i
    · exact ckh04_i
    · exact ckh05_i
    · exact ckh06_i
    · exact ckh07_i
    · exact ckh08_i
    · exact ckh09_i
    · exact ckh10_i
    · exact ckh11_i
    · exact ckh12_i
    · exact ckh13_i
    · exact ckh14_i
    · exact ckh15_i
    · exact ckh16_i
    · exact ckh17_i
    · exact ckh18_i
    · exact ckh19_i
    · exact ckh20_i
    · exact ckh21_i
    · exact ckh22_i
end OrdinaryExcess
