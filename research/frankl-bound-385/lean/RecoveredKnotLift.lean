import RecoveredFeatureDefs
import RecoveredIntervalBasic
noncomputable section
open Real Set FranklMaxCert
namespace FranklRecovery.Knot
open Features IBox
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
def mix (u x y:ℝ):ℝ:=(1-u)*x+u*y
def joint (x f y g:ℝ):ℝ:=x*y+f*g
structure Good (x f t:ℝ):Prop where
  x0:0≤x
  x1:x≤1
  f0:0≤f
  fx:f≤x
  fy:f≤1-x
  t0:0≤t
  t1:t≤1
theorem raw_good :∀i:Fin 59,0≤knotXRaw i ∧ knotXRaw i≤200 ∧
    0≤knotFRaw i ∧ knotFRaw i≤50000*knotXRaw i ∧
    knotFRaw i≤50000*(200-knotXRaw i) ∧ 0≤knotTRaw i ∧ knotTRaw i≤10000000:=by decide +kernel
theorem good_knot (i:Fin 59):Good (knotX i) (knotF i) (knotT i):=by
  obtain ⟨a,b,c,d,e,f,g⟩:=raw_good i
  have A:(0:ℝ)≤knotXRaw i:=by exact_mod_cast a
  have B:(knotXRaw i:ℝ)≤200:=by exact_mod_cast b
  have C:(0:ℝ)≤knotFRaw i:=by exact_mod_cast c
  have D:(knotFRaw i:ℝ)≤50000*(knotXRaw i:ℝ):=by exact_mod_cast d
  have E:(knotFRaw i:ℝ)≤50000*(200-(knotXRaw i:ℝ)):=by exact_mod_cast e
  have F:(0:ℝ)≤knotTRaw i:=by exact_mod_cast f
  have G:(knotTRaw i:ℝ)≤10000000:=by exact_mod_cast g
  unfold knotX knotF knotT
  constructor <;> linarith only [A,B,C,D,E,F,G]
theorem mix_mono {u a b c d:ℝ}(u0:0≤u)(u1:u≤1)(ab:a≤b)(cd:c≤d):
    mix u a c≤mix u b d:=add_le_add
      (mul_le_mul_of_nonneg_left ab (sub_nonneg.mpr u1)) (mul_le_mul_of_nonneg_left cd u0)
theorem mix_const (u a:ℝ):mix u a a=a:=by unfold mix;ring
theorem good_mix {u x y f g a b:ℝ}(u0:0≤u)(u1:u≤1)(h:Good x f a)(j:Good y g b):
    Good (mix u x y) (mix u f g) (mix u a b):=by
  constructor
  · simpa only [mix_const] using mix_mono u0 u1 h.x0 j.x0
  · simpa only [mix_const] using mix_mono u0 u1 h.x1 j.x1
  · simpa only [mix_const] using mix_mono u0 u1 h.f0 j.f0
  · exact mix_mono u0 u1 h.fx j.fx
  · have h:=mix_mono u0 u1 h.fy j.fy
    unfold mix at *;linarith
  · simpa only [mix_const] using mix_mono u0 u1 h.t0 j.t0
  · simpa only [mix_const] using mix_mono u0 u1 h.t1 j.t1
theorem joint_unit {x f a y g b:ℝ}(h:Good x f a)(j:Good y g b):
    0≤joint x f y g ∧ joint x f y g≤1:=by
  unfold joint
  constructor
  · exact add_nonneg (mul_nonneg h.x0 j.x0) (mul_nonneg h.f0 j.f0)
  · have q:=mul_le_mul h.fy j.fx j.f0 (sub_nonneg.mpr h.x1)
    linarith only [q,j.x1]
def offer(x f a y g b:ℝ):Prop:=
    log 2*a*b≤binEntropy (joint x f y g)
theorem offer_swap {x f a y g b:ℝ}(h:offer x f a y g b):offer y g b x f a:=by
  simpa only [offer,joint,mul_comm,mul_left_comm,mul_assoc] using h
theorem offer_mix_left {u x y f g a b z r d:ℝ}(u0:0≤u)(u1:u≤1)
    (hx:Good x f a)(hy:Good y g b)(hz:Good z r d)
    (H:offer x f a z r d)(J:offer y g b z r d):
    offer (mix u x y) (mix u f g) (mix u a b) z r d:=by
  have U:=joint_unit hx hz
  have V:=joint_unit hy hz
  have E:=Real.strictConcave_binEntropy.concaveOn.2
    (show joint x f z r∈Icc (0:ℝ) 1 from U) (show joint y g z r∈Icc (0:ℝ) 1 from V)
    (sub_nonneg.mpr u1) u0 (show 1-u+u=1 by ring)
  have G:=mix_mono u0 u1 H J
  change mix u (log 2*a*d) (log 2*b*d) ≤_ at G
  change (1-u)*binEntropy (joint x f z r)+u*binEntropy (joint y g z r)≤binEntropy _ at E
  unfold offer
  calc
    log 2*mix u a b*d=mix u (log 2*a*d) (log 2*b*d):=by unfold mix;ring
    _≤_:=G
    _≤binEntropy ((1-u)*joint x f z r+u*joint y g z r):=E
    _=binEntropy (joint (mix u x y) (mix u f g) z r):=by congr 1;unfold joint mix;ring

theorem bracket {x:ℝ}(hx0:0≤x)(hx1:x≤1):
    let i:=knotSlot (cell x);knotX i.castSucc≤x ∧ x≤knotX i.succ ∧ knotX i.castSucc<knotX i.succ:=by
  dsimp only
  have h:=knotSlotCheck (cell x)
  have B:=cell_bounds hx0 hx1
  unfold knotX
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast h.1) (by norm_num)).trans B.1,
    B.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast h.2.1) (by norm_num)),
    div_lt_div_of_pos_right (by exact_mod_cast h.2.2) (by norm_num)⟩
theorem actual_is_mix {x:ℝ}(hx0:0≤x)(hx1:x≤1):
    ∃(i:Fin 58)(u:ℝ),0≤u ∧ u≤1 ∧
    x=mix u (knotX i.castSucc) (knotX i.succ) ∧
    fT x=mix u (knotF i.castSucc) (knotF i.succ) ∧ T x=mix u (knotT i.castSucc) (knotT i.succ):=by
  let i:=knotSlot (cell x)
  let a:=knotX i.castSucc
  let b:=knotX i.succ
  let t:=(x-a)/(b-a)
  obtain ⟨h0,h1,hpos⟩:=bracket hx0 hx1
  change a≤x at h0
  change x≤b at h1
  change a<b at hpos
  refine ⟨i,t,div_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hpos.le),
    (div_le_one (sub_pos.mpr hpos)).mpr (sub_le_sub_right h1 a),?_,rfl,rfl⟩
  change x=mix t a b
  dsimp [mix,t]
  field_simp
  ring
theorem actual_good {x:ℝ}(x0:0≤x)(x1:x≤1):Good x (fT x) (T x):=by
  obtain ⟨i,u,u0,u1,X,F,A⟩:=actual_is_mix x0 x1
  rw [F,A,X]
  exact good_mix u0 u1 (good_knot _) (good_knot _)
theorem grid_lift
    (ht:∀i j:Fin 59,offer (knotX i) (knotF i) (knotT i) (knotX j) (knotF j) (knotT j))
    {x y:ℝ}(x0:0≤x)(x1:x≤1)(y0:0≤y)(y1:y≤1):
    log 2*T x*T y≤binEntropy (x*y+fT x*fT y):=by
  obtain ⟨i,u,u0,u1,X,F,A⟩:=actual_is_mix x0 x1
  obtain ⟨j,v,v0,v1,Y,G,B⟩:=actual_is_mix y0 y1
  have each (k:Fin 59):offer (knotX k) (knotF k) (knotT k) y (fT y) (T y):=by
    rw [G,B,Y]
    apply offer_swap
    exact offer_mix_left v0 v1 (good_knot _) (good_knot _) (good_knot _) (ht _ _) (ht _ _)
  change offer x (fT x) (T x) y (fT y) (T y)
  rw [F,A,X]
  exact offer_mix_left u0 u1 (good_knot _) (good_knot _) (actual_good y0 y1) (each _) (each _)
#print axioms actual_good
#print axioms grid_lift
end FranklRecovery.Knot
