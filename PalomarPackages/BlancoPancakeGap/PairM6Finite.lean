module

public import PositivePairDoubleSum

@[expose] public section

-- These seven options govern style-only diagnostics, not kernel or axiom checking.
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
namespace Pancake
open scoped BigOperators
open Finset
set_option maxHeartbeats 0
set_option maxRecDepth 1000000
def witnessLambda (n:ℕ):ℚ := match n with
  | 7 => 41/50
  | 8 => 846450/1000000
  | 9 => 865458/1000000
  | 10 => 880704/1000000
  | 11 => 893118/1000000
  | 12 => 903372/1000000
  | 13 => 911952/1000000
  | 14 => 919219/1000000
  | 15 => 925438/1000000
  | 16 => 930812/1000000
  | 17 => 935497/1000000
  | 18 => 939612/1000000
  | 19 => 943254/1000000
  | 20 => 946496/1000000
  | 21 => 949400/1000000
  | n => 1-1/(n:ℚ)

def witnessU (n:ℕ):List ℤ := match n with
  | 7 => [965772712, 165624239, 83617561, 43612256, 13176857, -21338572, -174151628]
  | 8 => [971612564, 151056360, 79172987, 46468766, 24119298, 4095118, -21098444, -153881896]
  | 9 => [976373655, 137698268, 73638345, 45847251, 28009958, 13642547, -571177, -19775021, -137284524]
  | 10 => [980211770, 125802593, 68044087, 43842582, 28939444, 17648281, 7610652, -3006015, -18117515, -123540550]
  | 11 => [983299409, 115335050, 62786893, 41346611, 28527611, 19195621, 11389977, 3976842, -4251433, -16439754, -112036496]
  | 12 => [985790723, 106159415, 57998998, 38758478, 27506431, 19542613, 13139170, 7417487, 1719412, -4840322, -14868159, -102308856]
  | 13 => [987812395, 98113741, 53699795, 36256932, 26230431, 19281177, 13846158, 9177156, 4803238, 288732, -5059226, -13446170, -94004499]
  | 14 => [989464655, 91041242, 49861970, 33917079, 24877332, 18712765, 13989414, 10041938, 6486610, 3035387, -627705, -5068115, -12180516, -86852033]
  | 15 => [990825459, 84801545, 46441223, 31764132, 23536801, 17998315, 13821334, 10400799, 7403525, 4606393, 1814793, -1215415, -4958843, -11062378, -80640967]
  | 16 => [991955066, 79273446, 43389636, 29799349, 22252881, 17226057, 13482381, 10464328, 7872806, 5519829, 3262356, 958667, -1588408, -4785243, -10077171, -75206505]
  | 17 => [992900047, 74354119, 40661473, 28012930, 21045426, 16444813, 13053496, 10353288, 8070546, 6039459, 4143609, 2283924, 351234, -1818785, -4579279, -9209045, -70418414]
  | 18 => [993696512, 69957053, 38215424, 26390514, 19921344, 15681339, 12582329, 10139684, 8100045, 6313255, 4678845, 3119090, 1561034, -83034, -1953244, -4360038, -8442858, -66172815]
  | 19 => [994372611, 66009672, 36015190, 24916449, 18880673, 14949762, 12097223, 9867622, 8024475, 6429586, 4993191, 3649870, 2344437, 1020504, -394666, -2022643, -4138879, -7764955, -62386109]
  | 20 => [994950423, 62451091, 34029333, 23575399, 17919926, 14256890, 11615009, 9564604, 7883637, 6443559, 5162443, 3982794, 2859395, 1751034, 612433, -618193, -2047721, -3922454, -7163370, -58990435]
  | 21 => [995447390, 59230130, 32230818, 22353082, 17033941, 13605271, 11145516, 9247954, 7703155, 6390648, 5234617, 4183145, 3197236, 2244034, 1291460, 302051, -777656, -2042618, -3714522, -6627781, -55930256]
  | n => List.replicate n 0

def e6Rat (n:ℕ):ℚ:=1-witnessLambda n
def p6Rat (e:ℚ)(d:ℕ):ℚ:=gapTRat (1/2) e d/(gapTRat (1/2) e d+ 3/2)
def w6Rat (e:ℚ):ℚ:=(1/2:ℚ)/(gapTRat (1/2) e 2+ 3/2)
def D6Rat (n:ℕ)(e:ℚ)(d:ℕ):ℚ:=
  if d=2 then gapTRat (1/2) e d+ 1/2+((n-3:ℕ):ℚ)*(p6Rat e d+ w6Rat e/2)
  else gapTRat (1/2) e d+ 1/2+((n-d-1:ℕ):ℚ)*p6Rat e d+
    (1/2:ℚ)*(∑j∈Ico 2 d,p6Rat e j)-w6Rat e
def q6Rat (n:ℕ)(e:ℚ)(d:ℕ):ℚ:=(1/4:ℚ)/D6Rat n e d
def center6Rat (n:ℕ):ℚ:=e6Rat n-1/2+∑d∈Ico 2 n,(e6Rat n-q6Rat n (e6Rat n) d)/(1+ e6Rat n-q6Rat n (e6Rat n) d)

def witnessVal (n:ℕ)(i:Fin n):ℚ:=(witnessU n)[i.val]!
def witnessNorm (n:ℕ):ℚ:=∑i:Fin n,witnessVal n i^2
def witnessEnergy (n:ℕ):ℚ:=∑i:Fin n,((i.val+ 1:ℚ)*witnessVal n i^2+ witnessVal n i*∑j:Fin n,if n-1≤ i.val+ j.val then witnessVal n j else 0)

theorem finite6_rayleigh : ∀ n:Fin 22, 7≤ n.val→0< witnessNorm n.val ∧ witnessEnergy n.val < witnessLambda n.val*witnessNorm n.val := by
  decide +kernel


def rd6 (x:ℚ):ℚ:=((⌊1000000*x⌋:ℤ):ℚ)/1000000

def D6Lower (n:ℕ)(e:ℚ)(d:ℕ):ℚ:=
  if d=2 then gapTRat (1/2) e d+1/2+((n-3:ℕ):ℚ)*(rd6 (p6Rat e d)+rd6 (w6Rat e)/2)
  else gapTRat (1/2) e d+1/2+((n-d-1:ℕ):ℚ)*rd6 (p6Rat e d)+
    (1/2:ℚ)*(∑j∈Ico 2 d,rd6 (p6Rat e j))-(rd6 (w6Rat e)+1/1000000)

def q6Upper (n:ℕ)(e:ℚ)(d:ℕ):ℚ:=(1/4:ℚ)/D6Lower n e d
def center6Lower (n:ℕ):ℚ:=e6Rat n-1/2+∑d∈Ico 2 n,rd6 ((e6Rat n-q6Upper n (e6Rat n) d)/(1+e6Rat n-q6Upper n (e6Rat n) d))

def Check6 (n:ℕ):Prop :=
  7≤ n→(∀d∈ Ico 2 n,0≤ gapTRat (1/2) (e6Rat n) d ∧ 0<D6Lower n (e6Rat n) d ∧ 0<1+ e6Rat n-q6Upper n (e6Rat n) d) ∧ 0≤ center6Lower n
instance (n:ℕ):Decidable (Check6 n):=by unfold Check6;infer_instance

#print axioms finite6_rayleigh
end Pancake
