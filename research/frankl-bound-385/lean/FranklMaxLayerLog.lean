import FranklMaxLayerLogTable
namespace FranklMaxCert.LayerLog
open Fast
set_option maxHeartbeats 1200000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

abbrev Seg:=ℚ→ℚ × QBox
def Good(S:Seg):Prop:=∀x:ℚ,0<x→0<(S x).1 ∧ (S x).2.Mem (Real.log (x:ℝ)-Real.log ((S x).1:ℝ))
def product (A B:Seg):Seg:=fun x=>let s:=A x;let t:=B s.1;(t.1,s.2.plus t.2)
theorem productGood {A B:Seg}(hA:Good A)(hB:Good B):Good (product A B):=by
  intro x hx
  have a:=hA x hx
  have b:=hB _ a.1
  refine ⟨b.1,?_⟩
  dsimp only [product]
  have z:=QBox.mem_plus a.2 b.2
  convert z using 1
  ring

def first:Seg:=fun x=>let e:=expGuess x;(x/((2:ℚ)^e),scaleQ (e:ℚ) (anchorBox anchor64))
theorem firstGood:Good first:=by
  intro x hx
  let e:=expGuess x
  have t:(0:ℚ)<(2:ℚ)^e:=by positivity
  refine ⟨div_pos hx t,?_⟩
  have z:=scaleQ_sound (q:=(e:ℚ)) (aValid anchor64)
  have xR:(0:ℝ)<x:=by exact_mod_cast hx
  have tR:(0:ℝ)<(2:ℝ)^e:=by positivity
  change (scaleQ (e:ℚ) (anchorBox anchor64)).Mem (Real.log (x:ℝ)-Real.log ((x/((2:ℚ)^e):ℚ):ℝ))
  rw [Rat.cast_div,Rat.cast_zpow,Rat.cast_ofNat,Real.log_div xR.ne' tR.ne',Real.log_zpow,sub_sub_cancel]
  simpa only [show (anchor anchor64:ℚ)=2 by decide +kernel,Rat.cast_ofNat,Rat.cast_intCast] using z

def term (A:ℚ→ℚ)(B:ℚ→QBox):Seg:=fun x=>(x/A x,B x)
theorem termGood (A:ℚ→ℚ)(B:ℚ→QBox)(hp:∀x,0<A x)(hv:∀x,(B x).Mem (Real.log (A x:ℝ))):Good (term A B):=by
  intro x hx
  refine ⟨div_pos hx (hp x),?_⟩
  have h:0<(A x:ℝ):=by exact_mod_cast hp x
  have h':0<(x:ℝ):=by exact_mod_cast hx
  dsimp only [term]
  rw [Rat.cast_div,Real.log_div h'.ne' h.ne',sub_sub_cancel]
  exact hv x

def primary:Seg:=term (fun x=>anchor (pickAnchor x)) (fun x=>anchorBox (pickAnchor x))
theorem primaryGood:Good primary:=termGood _ _ (fun x=>by unfold anchor;positivity) (fun x=>aValid _)
def pick(k:Fin 3)(x:ℚ):Fin 65:=⟨min 63 (Int.floor ((x-1)*(Ns k))).toNat,by omega⟩
def level(k:Fin 3):Seg:=term (fun x=>a k (pick k x)) (fun x=>box k (pick k x))
theorem levelGood (k:Fin 3):Good (level k):=termGood _ _ (fun x=>zero_lt_one.trans_le (a1 _ _)) (fun x=>valid _ _)
def chain:Seg:=product (product (product (product first primary) (level 0)) (level 1)) (level 2)
theorem chainGood:Good chain:=productGood (productGood (productGood (productGood firstGood primaryGood) (levelGood 0)) (levelGood 1)) (levelGood 2)

def lastBox (A:QBox):QBox:=⟨mantLogLo 3 A.lo,mantLogHi 3 A.hi⟩
def logX(x:ℚ):Option QBox:=if x=0 ∨ x=1 then some (QBox.exactQ 0) else
  let s:=chain x
  let z:=snapRat s.1
  if 0<x ∧ 1≤z.lo then some (QBox.snap scale (s.2.plus (lastBox z))) else none
theorem logX_sound {x:ℚ}{Y:QBox}(h:logX x=some Y):Y.Mem (Real.log (x:ℝ)):=by
  unfold logX at h
  split at h
  next hx=>
    cases h
    rcases hx with rfl|rfl <;> simpa using QBox.mem_exactQ 0
  next _ =>
    let s:=chain x
    let z:=snapRat s.1
    change (if 0<x ∧ 1≤z.lo then some (QBox.snap scale (s.2.plus (lastBox z))) else none)=some Y at h
    split at h
    next htest=>
      cases h
      have hD:0<scale:=by decide
      have g:=chainGood x htest.1
      have zz:z.Mem (s.1:ℝ):=QBox.mem_snap (QBox.mem_exactQ s.1) hD
      have zl:0<(z.lo:ℝ):=by exact_mod_cast (zero_lt_one.trans_le htest.2)
      have zu:1≤z.hi:=by
        have hh:(1:ℝ)≤(z.hi:ℝ):=((by exact_mod_cast htest.2):(1:ℝ)≤(z.lo:ℝ)).trans (zz.1.trans zz.2)
        exact_mod_cast hh
      have L:(lastBox z).Mem (Real.log (s.1:ℝ)):=⟨(log_mant_bounds 3 htest.2).1.trans (Real.log_le_log zl zz.1),
        (Real.log_le_log (zl.trans_le zz.1) zz.2).trans (log_mant_bounds 3 zu).2⟩
      have zzz:=QBox.mem_snap (QBox.mem_plus g.2 L) hD
      change (QBox.snap scale ((chain x).2.plus (lastBox z))).Mem (Real.log (x:ℝ))
      simpa only [s,sub_add_cancel] using zzz
    next=>contradiction
def hX (x:ℚ):Option QBox:=do
  let a←logX x;let b←logX (1-x)
  pure (QBox.snap scale (QBox.negQ ((scaleQ x a).plus (scaleQ (1-x) b))))
theorem hX_sound {x:ℚ}{Y:QBox}(hy:hX x=some Y):Y.Mem (Real.binEntropy (x:ℝ)):=by
  unfold hX at hy
  cases ea:logX x with
  | none=>simp [ea] at hy
  | some a=>
    cases eb:logX (1-x) with
    | none=>simp [ea,eb] at hy
    | some b=>
      simp [ea,eb] at hy;subst Y
      have h:=QBox.mem_snap (QBox.mem_negQ (QBox.mem_plus (scaleQ_sound (q:=x) (logX_sound ea)) (scaleQ_sound (q:=1-x) (logX_sound eb)))) (show 0<scale by decide)
      convert h using 1
      simp [Real.binEntropy,Real.log_inv];ring
#print axioms hX_sound
end FranklMaxCert.LayerLog
