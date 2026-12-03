import RecoveredIntervalDiagonal
noncomputable section
open Real Set FranklMaxCert
namespace FranklRecovery.IBox
open QBox Scalar
set_option linter.unusedSimpArgs false
def minBox (A B:OB):OB:=binary (fun a b=>⟨min a.lo b.lo,min a.hi b.hi⟩) A B
theorem smin {A B:OB}{x y:ℝ}(a:Sound A x)(b:Sound B y):Sound (minBox A B) (min x y):=
  s_bin a b _ (fun _ _ h j=>by simpa [Mem] using And.intro (min_le_min h.1 j.1) (min_le_min h.2 j.2))
def clipB(X:QBox):OB:=
  let H:=ent (v X)
  minBox (root (mul (v X) H)) (scale (3/2) H)
theorem sclip {X:QBox}{x:ℝ}(hx:X.Mem x):Sound (clipB X) (clipped x):=by
  let E:=sent (sv hx)
  simpa [clipB,clipped] using smin (sroot (smul (sv hx) E)) (sscale (3/2) E)
def hdBox(X:QBox):OB:=
  let H:=ent (v X)
  sub (mul (add (scale (1/4) (v X)) (scale (7/25) H)) H) (dx X)
def tailBox(X:QBox):OB:=
  let e:=root (scale (13/2) (dx X))
  let h:=ent (v (ur X))
  let a:=mul (clipB X) (inv (scale 2 (root (k (167/200)))))
  let b:=root (scale ((111/40)*qi) h)
  sub (add a b) e
theorem shd {X:QBox}{x:ℝ}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x):
  Sound (hdBox X) ((x/4+7/25*binEntropy x)*binEntropy x-DX x):=by
  let E:=sent (sv hx)
  convert ssub (smul (sadd (sscale (1/4) (sv hx)) (sscale (7/25) E)) E) (sdx h0 h1 hx) using 1 <;>
    first | rfl | push_cast;ring
theorem stail {X:QBox}{x:ℝ}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x):
  Sound (tailBox X) (clipped x/(2*sqrt (167/200))+
     sqrt (111/40*q*binEntropy (u x))-sqrt (13/2*DX x)):=by
  let a:=smul (sclip hx) (sinv (sscale 2 (sroot (sk (167/200)))))
  let b:=sroot (sscale ((111/40)*qi) (sent (sur hx h0 h1)))
  let c:=sroot (sscale (13/2) (sdx h0 h1 hx))
  simpa only [tailBox,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_inv,qi_cast,div_eq_mul_inv] using ssub (sadd a b) c
def posTest (A:OB):Bool:=match A with | none=>false | some X=>decide (0≤X.lo)
theorem positive {A:OB}{x:ℝ}(h:Sound A x)(z:posTest A=true):0≤x:=by
  cases e:A with
  | none=>simp [posTest,e] at z
  | some X=>
    have a:0≤X.lo:=by simpa [posTest,e] using z
    exact le_trans (by exact_mod_cast a) (h X e).1
def middleTest (X:QBox):Bool:=posTest (wDraw X) && posTest (hdBox X) && posTest (tailBox X)
theorem middleTest_sound {X:QBox}{x:ℝ}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x)(e:middleTest X=true):Gate x:=by
  simp only [middleTest,Bool.and_eq_true] at e
  exact ⟨positive (wdirect h0 h1 hx) e.1.1,sub_nonneg.mp (positive (shd h0 h1 hx) e.1.2),
    sub_nonneg.mp (positive (stail h0 h1 hx) e.2)⟩
def broadBox (X:QBox):OB:=sub (add (scale (4/5) (phi X)) (k (27/400))) (ent (v X))
def broadTest (X:QBox):Bool:=posTest (broadBox X)
theorem broadTest_sound {X:QBox}{x:ℝ}(h0:0≤X.lo)(h1:X.hi≤1)(hx:X.Mem x)(e:broadTest X=true):
    binEntropy x≤4/5*ph x+27/400:=by
  apply sub_nonneg.mp (positive (A:=broadBox X) _ e)
  simpa only [broadBox,Rat.cast_div,Rat.cast_ofNat] using ssub (sadd (sscale (4/5) (sphi hx h0 h1)) (sk (27/400))) (sent (sv hx))

/-- Coverage glue independent of how interval witnesses were generated. -/
theorem interval_join {P:ℝ→Prop}{a m b:ℚ}(l:∀x:ℝ,(a:ℝ)≤x→x≤m→P x)
    (r:∀x:ℝ,(m:ℝ)≤x→x≤b→P x):∀x:ℝ,(a:ℝ)≤x→x≤b→P x:=by
  intro x xa xb
  rcases le_total x (m:ℝ) with xm|mx
  · exact l x xa xm
  · exact r x mx xb

#print axioms middleTest_sound
#print axioms broadTest_sound
end FranklRecovery.IBox
