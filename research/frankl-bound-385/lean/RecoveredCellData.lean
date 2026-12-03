import RecoveredCutInterpolation
import RecoveredPlaneData
open Real
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace FranklRecovery.Features
open Scalar
structure RCell where
  a:ℚ
  b:ℚ
  f:ℚ
  bu:ℚ
  bv:ℚ
  F0:ℚ
  G0:ℚ
  cv:ℚ
  flow:Fin 14→ℚ
def RCell.toReal (c:RCell):CutCell:=⟨c.a,c.b,c.f,c.bu,c.bv,c.F0,c.G0,c.cv,fun i=>c.flow i⟩
def RCell.cdf (c:RCell)(t:ℚ):ℚ:=c.F0+c.f*(t-c.a)
def RCell.g (c:RCell)(t:ℚ):ℚ:=c.G0+c.f*c.bv*(t^2-c.a^2)/2
def RCell.corrected (c:RCell)(t:ℚ):REndpoint :=
  ⟨c.f*(1-t),c.cdf t,2*c.f*c.bu*t*(1-t),
    2*(23423/100000)*(c.g t-c.f*c.bv*(c.b-c.a)^2/8),
    c.f*c.bu^2*(t*(1-t)+(c.b-c.a)^2/4),(23423/100000)*c.cv,c.flow⟩
def REndpoint.eqCheck (a b:REndpoint):Bool :=
  decide (a.ew=b.ew ∧ a.lw=b.lw ∧ a.uw=b.uw ∧ a.vw=b.vw ∧ a.uc=b.uc ∧ a.vc=b.vc ∧ ∀i,a.flow i=b.flow i)
theorem REndpoint.eqCheck_sound {a b:REndpoint}(h:a.eqCheck b=true):a=b:=by
  have H:=of_decide_eq_true h
  cases a;cases b
  simp_all [eqCheck,funext_iff]
theorem RCell.corrected_cast (c:RCell)(t:ℚ):
    (c.corrected t).toReal=c.toReal.corrected (t:ℝ):=by
  unfold RCell.corrected REndpoint.toReal RCell.toReal CutCell.corrected CutCell.cdf CutCell.primitive RCell.cdf RCell.g
  push_cast
  norm_num [q]
def flowPrices:Fin 11→Fin 14→ℚ:=![![(263308959/200000000), (248184097/1000000000), 0, 0, 0, 0, (118305739/1000000000), (68715513/1000000000), 0, (32858317/500000000), 0, (377651299/500000000), 0, 0], ![(3202244111/1000000000), (248184097/1000000000), 0, 0, 0, 0, (118305739/1000000000), (4693539/1000000000), 0, 0, 0, 0, (4604027/62500000), 0], ![(28523243/6250000), (248184097/1000000000), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![(1985865739/500000000), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![(2806710627/1000000000), 0, 0, 0, 0, 0, (18341793/1000000000), 0, 0, 0, 0, (69223539/200000000), 0, 0], ![(308323139/250000000), 0, 0, 0, 0, 0, 0, 0, (25337691/500000000), 0, 0, (1743441371/1000000000), 0, 0], ![(469757823/1000000000), 0, 0, 0, 0, 0, 0, 0, (18524401/500000000), 0, 0, (1151857621/500000000), 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (696448383/250000000), 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (1137353731/500000000), 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (189746257/125000000), 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (150843853/200000000), 0, 0]]
def rCells:Fin 12→RCell:=![⟨0, (1/12), 0, (1/5), (4/25), 0, 0, (24633965119/4218750000000), ![(263308959/200000000), (248184097/1000000000), 0, 0, 0, 0, (118305739/1000000000), (68715513/1000000000), 0, (32858317/500000000), 0, (377651299/500000000), 0, 0]⟩, ⟨(1/12), (1/6), 0, (1/5), (4/25), 0, 0, (24633965119/4218750000000), ![(471424829/250000000), 0, 0, 0, 0, 0, 0, (-32010987/500000000), 0, (-32858317/500000000), 0, (-377651299/500000000), (4604027/62500000), 0]⟩, ⟨(1/6), (1/4), (480747829/500000000), (1/5), (4/25), 0, 0, (24633965119/4218750000000), ![(1361474769/1000000000), 0, 0, 0, 0, 0, (-118305739/1000000000), (-4693539/1000000000), 0, 0, 0, 0, (-4604027/62500000), 0]⟩, ⟨(1/4), (1/3), (1624166973/1000000000), (23/100), (4/25), (480747829/6000000000), (480747829/180000000000), (24633965119/4218750000000), ![(-295993701/500000000), (-248184097/1000000000), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩, ⟨(1/3), (5/12), (195649997/100000000), (23/100), (4/25), (2585662631/12000000000), (16176647101/1800000000000), (24633965119/4218750000000), ![(-1165020851/1000000000), 0, 0, 0, 0, 0, (18341793/1000000000), 0, 0, 0, 0, (69223539/200000000), 0, 0]⟩, ⟨(5/12), (1/2), (2772314989/1000000000), (23/100), (4/25), (4542162601/12000000000), (33785146831/1800000000000), (24633965119/4218750000000), ![(-1573418071/1000000000), 0, 0, 0, 0, 0, (-18341793/1000000000), 0, (25337691/500000000), 0, 0, (349330919/250000000), 0, 0]⟩, ⟨(1/2), (7/12), (390044677/200000000), (23/100), (4/25), (731447759/1200000000), (714229019/20000000000), (24633965119/4218750000000), ![(-763534733/1000000000), 0, 0, 0, 0, 0, 0, 0, (-681329/50000000), 0, 0, (560273871/1000000000), 0, 0]⟩, ⟨(7/12), (2/3), (121112277/62500000), (1/5), (4/25), (370588039/480000000), (17926703143/360000000000), (24633965119/4218750000000), ![(-469757823/1000000000), 0, 0, 0, 0, 0, 0, 0, (-18524401/500000000), 0, 0, (48207829/100000000), 0, 0]⟩, ⟨(2/3), (3/4), (797502593/1000000000), (1/5), (4/25), (11202497407/12000000000), (23740092439/360000000000), (24633965119/4218750000000), ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-51108607/100000000), 0, 0]⟩, ⟨(3/4), (5/6), 0, (1/5), (4/25), 1, (11021500523/150000000000), (24633965119/4218750000000), ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-378368703/500000000), 0, 0]⟩, ⟨(5/6), (11/12), 0, (1/5), (4/25), 1, (11021500523/150000000000), (24633965119/4218750000000), ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-763750791/1000000000), 0, 0]⟩, ⟨(11/12), 1, 0, (1/5), (4/25), 1, (11021500523/150000000000), (24633965119/4218750000000), ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-150843853/200000000), 0, 0]⟩]
def cells (j:Fin 12):CutCell:=(rCells j).toReal
def leftEnd (j:Fin 12):Fin 24 :=⟨2*j.val,by omega⟩
def rightEnd (j:Fin 12):Fin 24 :=⟨2*j.val+1,by omega⟩
theorem cells_left_check:∀j:Fin 12,((rCells j).corrected (rCells j).a).eqCheck (epData (leftEnd j))=true:=by decide +kernel
theorem cells_right_check:∀j:Fin 12,((rCells j).corrected (rCells j).b).eqCheck (epData (rightEnd j))=true:=by decide +kernel
theorem cells_left (j:Fin 12):(cells j).corrected (cells j).a=(epData (leftEnd j)).toReal:=by
  rw [←REndpoint.eqCheck_sound (cells_left_check j),RCell.corrected_cast]
  rfl
theorem cells_right (j:Fin 12):(cells j).corrected (cells j).b=(epData (rightEnd j)).toReal:=by
  rw [←REndpoint.eqCheck_sound (cells_right_check j),RCell.corrected_cast]
  rfl
theorem cells_basic_check:∀j:Fin 12,0≤(rCells j).f ∧ 0≤(rCells j).bu ∧ 0≤(rCells j).bv ∧
    (rCells j).a=(j.val:ℚ)/12 ∧ (rCells j).b=((j.val:ℚ)+1)/12 ∧
    ((rCells j).f=0 ∨ 0<(rCells j).a) :=by decide +kernel
theorem cells_basic (j:Fin 12):0≤(cells j).f ∧ 0≤(cells j).bu ∧ 0≤(cells j).bv ∧
    (cells j).a=(j.val:ℝ)/12 ∧ (cells j).b=((j.val:ℝ)+1)/12 ∧
    ((cells j).f=0 ∨ 0<(cells j).a) :=by
  obtain ⟨hf,hu,hv,ha,hb,hh⟩:=cells_basic_check j
  unfold cells RCell.toReal
  simp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast hf
  · exact_mod_cast hu
  · exact_mod_cast hv
  · simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using congrArg (fun x:ℚ=>(x:ℝ)) ha
  · simpa only [Rat.cast_div,Rat.cast_add,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_one] using congrArg (fun x:ℚ=>(x:ℝ)) hb
  · rcases hh with h|h
    · left;exact_mod_cast h
    · right;exact_mod_cast h
theorem cells_cdf_adj_check:∀j:Fin 11,(rCells j.castSucc).cdf (rCells j.castSucc).b=
    (rCells j.succ).cdf (rCells j.succ).a:=by decide +kernel
theorem cells_g_adj_check:∀j:Fin 11,(rCells j.castSucc).g (rCells j.castSucc).b=
    (rCells j.succ).g (rCells j.succ).a:=by decide +kernel
theorem cells_endpoint_check:(rCells 0).F0=0 ∧ (rCells 0).G0=0 ∧
    (rCells (Fin.last 11)).cdf (rCells (Fin.last 11)).b=1:=by decide +kernel
theorem cells_density_check:(List.ofFn (fun j:Fin 12=>(rCells j).f*((rCells j).b-(rCells j).a))).sum=1:=by decide +kernel
theorem cv_check:∀j:Fin 12,(rCells j).cv=(List.ofFn (fun k:Fin 12=>
    (rCells k).f*(rCells k).bv^2*
      (((rCells k).b^2/2-(rCells k).b^3/3)-((rCells k).a^2/2-(rCells k).a^3/3)))).sum:=by decide +kernel
def price (k:ℕ)(i:Fin 14):ℚ := if h:k<11 then flowPrices ⟨k,h⟩ i else 0
theorem price_nonneg_raw:∀k:Fin 11,∀i:Fin 14,0≤flowPrices k i:=by decide +kernel
theorem flow_eq_check:∀k:Fin 12,∀i:Fin 14,(rCells k).flow i=
    price k.val i-(if k.val=0 then 0 else price (k.val-1) i):=by decide +kernel
#print axioms cells_left
#print axioms cells_right
#print axioms cells_basic
#print axioms cells_density_check
#print axioms cv_check
#print axioms flow_eq_check
end FranklRecovery.Features
