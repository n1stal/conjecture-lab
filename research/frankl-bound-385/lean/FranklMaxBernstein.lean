import EntropyGramWF
namespace FranklMaxCert
noncomputable section
set_option maxHeartbeats 1000000

def cubicB (x a b c d:ℝ):ℝ := a*(1-x)^3+3*b*x*(1-x)^2+3*c*x^2*(1-x)+d*x^3

theorem cubicB_lower {x a b c d m:ℝ} (hx:0≤x) (hx':x≤1) (ha:m≤a) (hb:m≤b) (hc:m≤c) (hd:m≤d):
    m≤cubicB x a b c d := by
  have hz:0≤1-x:=sub_nonneg.mpr hx'
  have h1:=mul_nonneg (sub_nonneg.mpr ha) (pow_nonneg hz 3)
  have h2:=mul_nonneg (sub_nonneg.mpr hb) (mul_nonneg hx (sq_nonneg (1-x)))
  have h3:=mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg (sq_nonneg x) hz)
  have h4:=mul_nonneg (sub_nonneg.mpr hd) (pow_nonneg hx 3)
  unfold cubicB
  nlinarith only [h1,h2,h3,h4]

/-- The exact polynomial required in the low-g part of the Costa--Sadhu product kernel check. -/
def kernelPoly (tau s t:ℝ):ℝ :=
  let W:=1+tau*(1-s)*(1-t)
  let U:=1+tau*(1-2*s)*(1-t)
  let V:=1+tau*(1-s)*(1-2*t)
  W*U*V - tau*(1-s*t*W)

theorem tauBox0 {s t:ℝ} (hs:0≤s) (hs':s≤(177/250:ℝ)) (ht:0≤t) (ht':t≤(177/250:ℝ)):
    1 ≤ kernelPoly 0 s t ∧ (1/2:ℝ) < (177/250:ℝ)^2*(1+0*(1-(177/250:ℝ))^2) := by
  let x:=s/(177/250:ℝ)
  let y:=t/(177/250:ℝ)
  have hL:0<(177/250:ℝ):=by norm_num
  have hX:0≤x:=div_nonneg hs hL.le
  have hY:0≤y:=div_nonneg ht hL.le
  have hX':x≤1:=(div_le_one hL).2 hs'
  have hY':y≤1:=(div_le_one hL).2 ht'
  let b0 := cubicB y 1 1 1 1
  have hb0 : 1 ≤ b0 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b1 := cubicB y 1 1 1 1
  have hb1 : 1 ≤ b1 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b2 := cubicB y 1 1 1 1
  have hb2 : 1 ≤ b2 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b3 := cubicB y 1 1 1 1
  have hb3 : 1 ≤ b3 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have E:kernelPoly 0 s t=cubicB x b0 b1 b2 b3:=by
    dsimp [kernelPoly,x,y,b0,b1,b2,b3,cubicB]
    ring
  exact ⟨E ▸ cubicB_lower hX hX' hb0 hb1 hb2 hb3,by norm_num⟩

theorem tauBox1 {s t:ℝ} (hs:0≤s) (hs':s≤(173/250:ℝ)) (ht:0≤t) (ht':t≤(173/250:ℝ)):
    (18101052246177104367154758027959/31250000000000000000000000000000:ℝ) ≤ kernelPoly (198629907/400000000:ℝ) s t ∧ (1/2:ℝ) < (173/250:ℝ)^2*(1+(198629907/400000000:ℝ)*(1-(173/250:ℝ))^2) := by
  let x:=s/(173/250:ℝ)
  let y:=t/(173/250:ℝ)
  have hL:0<(173/250:ℝ):=by norm_num
  have hX:0≤x:=div_nonneg hs hL.le
  have hY:0≤y:=div_nonneg ht hL.le
  have hX':x≤1:=(div_le_one hL).2 hs'
  have hY':y≤1:=(div_le_one hL).2 ht'
  let b0 := cubicB y (182742890746814877551805643/64000000000000000000000000:ℝ) (14633368977641972156867454549/8000000000000000000000000000:ℝ) (878011181407211515812984068749/800000000000000000000000000000:ℝ) (18101052246177104367154758027959/31250000000000000000000000000000:ℝ)
  have hb0 : (18101052246177104367154758027959/31250000000000000000000000000000:ℝ) ≤ b0 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b1 := cubicB y (14633368977641972156867454549/8000000000000000000000000000:ℝ) (1354398054820132424980718727307/1000000000000000000000000000000:ℝ) (95687681248221076636107725997907/100000000000000000000000000000000:ℝ) (2462232801723225366972859535936937/3906250000000000000000000000000000:ℝ)
  have hb1 : (18101052246177104367154758027959/31250000000000000000000000000000:ℝ) ≤ b1 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b2 := cubicB y (878011181407211515812984068749/800000000000000000000000000000:ℝ) (95687681248221076636107725997907/100000000000000000000000000000000:ℝ) (8107554552382955598998453748748507/10000000000000000000000000000000000:ℝ) (258977527309957467485592715344161537/390625000000000000000000000000000000:ℝ)
  have hb2 : (18101052246177104367154758027959/31250000000000000000000000000000:ℝ) ≤ b2 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b3 := cubicB y (18101052246177104367154758027959/31250000000000000000000000000000:ℝ) (2462232801723225366972859535936937/3906250000000000000000000000000000:ℝ) (258977527309957467485592715344161537/390625000000000000000000000000000000:ℝ) (10378150896627460182944292007433255767/15258789062500000000000000000000000000:ℝ)
  have hb3 : (18101052246177104367154758027959/31250000000000000000000000000000:ℝ) ≤ b3 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have E:kernelPoly (198629907/400000000:ℝ) s t=cubicB x b0 b1 b2 b3:=by
    dsimp [kernelPoly,x,y,b0,b1,b2,b3,cubicB]
    ring
  exact ⟨E ▸ cubicB_lower hX hX' hb0 hb1 hb2 hb3,by norm_num⟩

theorem tauBox2 {s t:ℝ} (hs:0≤s) (hs':s≤(7/10:ℝ)) (ht:0≤t) (ht':t≤(7/10:ℝ)):
    (12641/16000:ℝ) ≤ kernelPoly (1/4:ℝ) s t ∧ (1/2:ℝ) < (7/10:ℝ)^2*(1+(1/4:ℝ)*(1-(7/10:ℝ))^2) := by
  let x:=s/(7/10:ℝ)
  let y:=t/(7/10:ℝ)
  have hL:0<(7/10:ℝ):=by norm_num
  have hX:0≤x:=div_nonneg hs hL.le
  have hY:0≤y:=div_nonneg ht hL.le
  have hX':x≤1:=(div_le_one hL).2 hs'
  have hY':y≤1:=(div_le_one hL).2 ht'
  let b0 := cubicB y (109/64:ℝ) (257/192:ℝ) (797/768:ℝ) (12641/16000:ℝ)
  have hb0 : (12641/16000:ℝ) ≤ b0 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b1 := cubicB y (257/192:ℝ) (659/576:ℝ) (92947/96000:ℝ) (194431/240000:ℝ)
  have hb1 : (12641/16000:ℝ) ≤ b1 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b2 := cubicB y (797/768:ℝ) (92947/96000:ℝ) (5168741/5760000:ℝ) (31709/38400:ℝ)
  have hb2 : (12641/16000:ℝ) ≤ b2 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b3 := cubicB y (12641/16000:ℝ) (194431/240000:ℝ) (31709/38400:ℝ) (1674653/2000000:ℝ)
  have hb3 : (12641/16000:ℝ) ≤ b3 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have E:kernelPoly (1/4:ℝ) s t=cubicB x b0 b1 b2 b3:=by
    dsimp [kernelPoly,x,y,b0,b1,b2,b3,cubicB]
    ring
  exact ⟨E ▸ cubicB_lower hX hX' hb0 hb1 hb2 hb3,by norm_num⟩

theorem tauBox3 {s t:ℝ} (hs:0≤s) (hs':s≤(173/250:ℝ)) (ht:0≤t) (ht':t≤(173/250:ℝ)):
    (18000829/31250000:ℝ) ≤ kernelPoly (1/2:ℝ) s t ∧ (1/2:ℝ) < (173/250:ℝ)^2*(1+(1/2:ℝ)*(1-(173/250:ℝ))^2) := by
  let x:=s/(173/250:ℝ)
  let y:=t/(173/250:ℝ)
  have hL:0<(173/250:ℝ):=by norm_num
  have hX:0≤x:=div_nonneg hs hL.le
  have hY:0≤y:=div_nonneg ht hL.le
  have hX':x≤1:=(div_le_one hL).2 hs'
  have hY':y≤1:=(div_le_one hL).2 ht'
  let b0 := cubicB y (23/8:ℝ) (1837/1000:ℝ) (109829/100000:ℝ) (18000829/31250000:ℝ)
  have hb0 : (18000829/31250000:ℝ) ≤ b0 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b1 := cubicB y (1837/1000:ℝ) (63641/46875:ℝ) (59795213/62500000:ℝ) (3678162083/5859375000:ℝ)
  have hb1 : (18000829/31250000:ℝ) ≤ b1 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b2 := cubicB y (109829/100000:ℝ) (59795213/62500000:ℝ) (227689995763/281250000000:ℝ) (258095892647/390625000000:ℝ)
  have hb2 : (18000829/31250000:ℝ) ≤ b2 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b3 := cubicB y (18000829/31250000:ℝ) (3678162083/5859375000:ℝ) (258095892647/390625000000:ℝ) (165527783318857/244140625000000:ℝ)
  have hb3 : (18000829/31250000:ℝ) ≤ b3 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have E:kernelPoly (1/2:ℝ) s t=cubicB x b0 b1 b2 b3:=by
    dsimp [kernelPoly,x,y,b0,b1,b2,b3,cubicB]
    ring
  exact ⟨E ▸ cubicB_lower hX hX' hb0 hb1 hb2 hb3,by norm_num⟩

theorem tauBox4 {s t:ℝ} (hs:0≤s) (hs':s≤(343/500:ℝ)) (ht:0≤t) (ht':t≤(343/500:ℝ)):
    (224640716671/500000000000:ℝ) ≤ kernelPoly (13/20:ℝ) s t ∧ (1/2:ℝ) < (343/500:ℝ)^2*(1+(13/20:ℝ)*(1-(343/500:ℝ))^2) := by
  let x:=s/(343/500:ℝ)
  let y:=t/(343/500:ℝ)
  have hL:0<(343/500:ℝ):=by norm_num
  have hX:0≤x:=div_nonneg hs hL.le
  have hY:0≤y:=div_nonneg ht hL.le
  have hX':x≤1:=(div_le_one hL).2 hs'
  have hY':y≤1:=(div_le_one hL).2 ht'
  let b0 := cubicB y (30737/8000:ℝ) (555877/250000:ℝ) (460665891/400000000:ℝ) (224640716671/500000000000:ℝ)
  have hb0 : (224640716671/500000000000:ℝ) ≤ b0 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b1 := cubicB y (555877/250000:ℝ) (1143444337/750000000:ℝ) (72244878839/75000000000:ℝ) (24581017138993/46875000000000:ℝ)
  have hb1 : (224640716671/500000000000:ℝ) ≤ b1 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b2 := cubicB y (460665891/400000000:ℝ) (72244878839/75000000000:ℝ) (689198088405869/900000000000000:ℝ) (14179420902416693/25000000000000000:ℝ)
  have hb2 : (224640716671/500000000000:ℝ) ≤ b2 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b3 := cubicB y (224640716671/500000000000:ℝ) (24581017138993/46875000000000:ℝ) (14179420902416693/25000000000000000:ℝ) (18254072105053391453/31250000000000000000:ℝ)
  have hb3 : (224640716671/500000000000:ℝ) ≤ b3 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have E:kernelPoly (13/20:ℝ) s t=cubicB x b0 b1 b2 b3:=by
    dsimp [kernelPoly,x,y,b0,b1,b2,b3,cubicB]
    ring
  exact ⟨E ▸ cubicB_lower hX hX' hb0 hb1 hb2 hb3,by norm_num⟩

theorem tauBox5 {s t:ℝ} (hs:0≤s) (hs':s≤(681/1000:ℝ)) (ht:0≤t) (ht':t≤(681/1000:ℝ)):
    (77942971/244140625:ℝ) ≤ kernelPoly (4/5:ℝ) s t ∧ (1/2:ℝ) < (681/1000:ℝ)^2*(1+(4/5:ℝ)*(1-(681/1000:ℝ))^2) := by
  let x:=s/(681/1000:ℝ)
  let y:=t/(681/1000:ℝ)
  have hL:0<(681/1000:ℝ):=by norm_num
  have hX:0≤x:=div_nonneg hs hL.le
  have hY:0≤y:=div_nonneg ht hL.le
  have hX':x≤1:=(div_le_one hL).2 hs'
  have hY':y≤1:=(div_le_one hL).2 ht'
  let b0 := cubicB y (629/125:ℝ) (41851/15625:ℝ) (1898983/1562500:ℝ) (77942971/244140625:ℝ)
  have hb0 : (77942971/244140625:ℝ) ≤ b0 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b1 := cubicB y (41851/15625:ℝ) (26873767/15625000:ℝ) (152819893/156250000:ℝ) (206586813539/488281250000:ℝ)
  have hb1 : (77942971/244140625:ℝ) ≤ b1 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b2 := cubicB y (1898983/1562500:ℝ) (152819893/156250000:ℝ) (1136239996501/1562500000000:ℝ) (5819277705413/12207031250000:ℝ)
  have hb2 : (77942971/244140625:ℝ) ≤ b2 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b3 := cubicB y (77942971/244140625:ℝ) (206586813539/488281250000:ℝ) (5819277705413/12207031250000:ℝ) (240255855672837581/488281250000000000:ℝ)
  have hb3 : (77942971/244140625:ℝ) ≤ b3 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have E:kernelPoly (4/5:ℝ) s t=cubicB x b0 b1 b2 b3:=by
    dsimp [kernelPoly,x,y,b0,b1,b2,b3,cubicB]
    ring
  exact ⟨E ▸ cubicB_lower hX hX' hb0 hb1 hb2 hb3,by norm_num⟩

theorem tauBox6 {s t:ℝ} (hs:0≤s) (hs':s≤(673/1000:ℝ)) (ht:0≤t) (ht':t≤(673/1000:ℝ)):
    (75823783/500000000:ℝ) ≤ kernelPoly 1 s t ∧ (1/2:ℝ) < (673/1000:ℝ)^2*(1+1*(1-(673/1000:ℝ))^2) := by
  let x:=s/(673/1000:ℝ)
  let y:=t/(673/1000:ℝ)
  have hL:0<(673/1000:ℝ):=by norm_num
  have hX:0≤x:=div_nonneg hs hL.le
  have hY:0≤y:=div_nonneg ht hL.le
  have hX':x≤1:=(div_le_one hL).2 hs'
  have hY':y≤1:=(div_le_one hL).2 ht'
  let b0 := cubicB y 7 (1279/375:ℝ) (399329/300000:ℝ) (75823783/500000000:ℝ)
  have hb0 : (75823783/500000000:ℝ) ≤ b0 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b1 := cubicB y (1279/375:ℝ) (4580219/2250000:ℝ) (1528283437/1500000000:ℝ) (111631844041/375000000000:ℝ)
  have hb1 : (75823783/500000000:ℝ) ≤ b1 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b2 := cubicB y (399329/300000:ℝ) (1528283437/1500000000:ℝ) (3097238787697/4500000000000:ℝ) (109083082610407/300000000000000:ℝ)
  have hb2 : (75823783/500000000:ℝ) ≤ b2 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let b3 := cubicB y (75823783/500000000:ℝ) (111631844041/375000000000:ℝ) (109083082610407/300000000000000:ℝ) (92994711372896089/250000000000000000:ℝ)
  have hb3 : (75823783/500000000:ℝ) ≤ b3 := cubicB_lower hY hY' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have E:kernelPoly 1 s t=cubicB x b0 b1 b2 b3:=by
    dsimp [kernelPoly,x,y,b0,b1,b2,b3,cubicB]
    ring
  exact ⟨E ▸ cubicB_lower hX hX' hb0 hb1 hb2 hb3,by norm_num⟩

#print axioms tauBox0
#print axioms tauBox1
#print axioms tauBox2
#print axioms tauBox3
#print axioms tauBox4
#print axioms tauBox5
#print axioms tauBox6
end
end FranklMaxCert
