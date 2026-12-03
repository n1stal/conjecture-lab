module
public import OneVertexFrustration
@[expose] public section
namespace GillBell.Forcing
open scoped BigOperators
open GillBell.Packing GillBell.Frustration
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
abbrev NoQ (W:X→Y→Bool→Bool→ℝ) (L:ℝ) :=
  ∀a₀ a₁ b₀ b₁ ε u v,0<ε→ restrictedBornScore W a₀ a₁ b₀ b₁ ε u v≤L

def cap (W:X→Y→Bool→Bool→ℝ) (i:X) (j:Y) : ℝ := |cross W i j|/4
def forces (M:X→Y→ℝ) (e f:X×Y) : Prop := ∃u:X→ℝ,∃v:Y→ℝ,
  lapQ M u v < 2*M e.1 e.2*(u e.1-v e.2)^2+M f.1 f.2*(u f.1-v f.2)^2

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem cap_all (W:X→Y→Bool→Bool→ℝ) (x:X) (y:Y) (p p' q q':Bool) :
    localCross W x y p p' q q' ≤ cap W x y := by
  have hh : localCross W x y p p' q q' =0 ∨
      localCross W x y p p' q q'=cross W x y/4 ∨
      localCross W x y p p' q q'= -(cross W x y/4) := by
    cases p <;>cases p' <;>cases q <;>cases q' <;> simp [localCross,cross] <;>
      first | (left;ring;done) | (right;left;ring;done) | (right;right;ring)
  rcases hh with h|h|h <;>rw [h,cap] <;>
    linarith [le_abs_self (cross W x y),neg_le_abs (cross W x y),abs_nonneg (cross W x y)]

theorem forced_target (W:X→Y→Bool→Bool→ℝ) (L:ℝ) (hn:NoQ W L)
    (e f:X×Y) (hne:e≠f) (hforce:forces (cap W) e f)
    (a a':X→Bool) (b b':Y→Bool) (h:payoff W a b=L) (h':payoff W a' b'=L)
    (had:localCross W e.1 e.2 (a e.1) (a' e.1) (b e.2) (b' e.2)= -cap W e.1 e.2) :
    0<localCross W f.1 f.2 (a f.1) (a' f.1) (b f.2) (b' f.2) := by
  rcases hforce with ⟨u,v,hw⟩
  let T:=restricted W a a' b b'
  have hp:=no_advantage_pair_tangent W L a a' b b' h h' hn 1 (by norm_num) u v
  change 0≤tangentQ (rA T) (rB T) (rCross T) 1 u v at hp
  rw [lapQ_eq] at hp
  let D:=fun k:X×Y=>(cap W k.1 k.2-rCross T k.1 k.2)*(u k.1-v k.2)^2
  have hD (k:X×Y):0≤D k:=by
    apply mul_nonneg _ (sq_nonneg _)
    apply sub_nonneg.mpr
    change rCross (restricted W a a' b b') k.1 k.2≤_
    rw [restricted_cross_local];exact cap_all .. 
  have E:D e=2*cap W e.1 e.2*(u e.1-v e.2)^2:=by
    dsimp [D,T];rw [restricted_cross_local,had];ring
  by_contra! hneg
  have F:cap W f.1 f.2*(u f.1-v f.2)^2≤D f:=by
    dsimp [D,T];rw [restricted_cross_local]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hs : D e+D f≤∑k,D k:=by
    have hh:=Finset.sum_le_sum_of_subset_of_nonneg (f:=D)
      (Finset.subset_univ ({e,f}:Finset (X×Y))) (fun k _ _=>hD k)
    simpa [hne] using hh
  have ht : ∑k,D k=lapQ (cap W) u v-lapQ (rCross T) u v :=by
    simp [D,Fintype.sum_prod_type,sub_mul,Finset.sum_sub_distrib,lapQ]
  rw [ht,E] at hs;linarith

def sw (u t:Bool) : Bool := if u then !t else t
def sg (t:Bool) : ℝ := if t then -1 else 1

omit [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] in
theorem adverse_orient (W:X→Y→Bool→Bool→ℝ) (x:X) (y:Y) :
    ∃t:Bool,∀p:Bool,localCross W x y p (!p) (sw p t) (sw (!p) t)= -cap W x y :=by
  by_cases h:0≤cross W x y
  · refine ⟨true,?_⟩; intro p;rw [cap,abs_of_nonneg h];cases p <;>simp [localCross,cross,sw] <;>ring
  · refine ⟨false,?_⟩;intro p;rw [cap,abs_of_neg (lt_of_not_ge h)];cases p <;>simp [localCross,cross,sw] <;>ring

theorem lock_left (W:X→Y→Bool→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L) (hn:NoQ W L)
    (e f:X×Y) (hne:e≠f) (hforce:forces (cap W) e f) :
    ∃t q:Bool, ∀a b,payoff W a b=L→b e.2=sw (a e.1) t→a f.1=sw (a e.1) q :=by
  obtain ⟨t,ht⟩:=adverse_orient W e.1 e.2
  obtain ⟨a0,b0,h0,ha0,hb0⟩:=facet_event_coverage W L hf e.1 e.2 false t
  obtain ⟨a1,b1,h1,ha1,hb1⟩:=facet_event_coverage W L hf e.1 e.2 true (!t)
  have opposite (a a':X→Bool) (b b':Y→Bool) (h:payoff W a b=L) (h':payoff W a' b'=L)
      (ha:a e.1=false) (ha':a' e.1=true) (hb:b e.2=t) (hb':b' e.2= !t) :
      a f.1≠a' f.1 :=by
    have z:=forced_target W L hn e f hne hforce a a' b b' h h' (by simpa [ha,ha',hb,hb',sw] using ht false)
    intro eq;rw [eq] at z;simp [localCross] at z
  have base:=opposite a0 a1 b0 b1 h0 h1 ha0 ha1 hb0 hb1
  refine ⟨t,a0 f.1,?_⟩
  intro a b h hb
  cases he:a e.1
  · simp [he,sw] at hb ⊢
    have hh:=opposite a a1 b b1 h h1 he ha1 hb hb1
    cases i0:a f.1 <;>cases i1:a0 f.1 <;> cases i2:a1 f.1 <;>simp_all
  · simp [he,sw] at hb ⊢
    have hh:=opposite a0 a b0 b h0 h ha0 he hb0 hb
    cases i0:a f.1 <;>cases i1:a0 f.1 <;>simp_all

def pairRep (t q x z y:Bool):ℝ := sg q+(sg q*sg t)*(sg x*sg y)-sg t*(sg z*sg y)

theorem represent (t q x z y:Bool) (h:y=sw x t→z=sw x q) :
   sg x*sg z=pairRep t q x z y := by
  cases t <;>cases q <;>cases x <;>cases z <;>cases y <;>norm_num [sw,sg,pairRep] at *

def cell (i:X) (j:Y) (g:ℝ) (k:X) (l:Y) (p q:Bool) :ℝ :=
  if k=i then (if l=j then g*(sg p*sg q) else 0) else 0

theorem eval_cell (i:X) (j:Y) (g:ℝ) (a:X→Bool) (b:Y→Bool):
    payoff (cell i j g) a b=g*(sg (a i)*sg (b j)):=by simp [cell,payoff,Finset.sum_ite_eq']

def repTable (t q:Bool) (x z:X) (y:Y) (i:X) (j:Y) (p u:Bool):ℝ :=
  cell x y (sg q*sg t) i j p u - cell z y (sg t) i j p u

theorem eval_rep (t q:Bool) (x z:X) (y:Y) (a:X→Bool) (b:Y→Bool):
    sg q+payoff (repTable t q x z y) a b=pairRep t q (a x) (a z) (b y) :=by
  have hh : payoff (repTable t q x z y) a b=payoff (cell x y (sg q*sg t)) a b-payoff (cell z y (sg t)) a b:=by
    simp [payoff,repTable,Finset.sum_sub_distrib]
  rw [hh,eval_cell,eval_cell];unfold pairRep;ring

theorem spike_cross (W:X→Y→Bool→Bool→ℝ) (x:X) (y:Y) :
   payoff W (fun _=>false) (fun _=>false) - payoff W (fun _=>false) (spike y) -
     payoff W (spike x) (fun _=>false) + payoff W (spike x) (spike y)=cross W x y :=by
  classical
  have h (i:X) (j:Y) : W i j false false-W i j false (spike y j)-W i j (spike x i) false+
      W i j (spike x i) (spike y j) = if i=x then (if j=y then cross W x y else 0) else 0 :=by
    by_cases hi:i=x <;>by_cases hj:j=y <;>simp [spike,hi,hj,cross]
  unfold payoff
  simp only [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  simp [h,Finset.sum_ite_eq']

theorem cross_scalars (W H:X→Y→Bool→Bool→ℝ) (L c k:ℝ)
    (h:∀a b,c-payoff H a b=k*(L-payoff W a b)) (i:X) (j:Y):
    cross H i j=k*cross W i j :=by
  rw [←spike_cross H,←spike_cross W]
  linarith only [h (fun _=>false) (fun _=>false),h (fun _=>false) (spike j),
    h (spike i) (fun _=>false),h (spike i) (spike j)]

theorem mutual_forcing_violation (W:X→Y→Bool→Bool→ℝ) (L:ℝ) (hf:ProperFacet W L)
    (x z:X) (y w:Y) (hx:x≠z) (hy:y≠w)
    (h₁:forces (cap W) (x,y) (z,w)) (h₂:forces (cap W) (z,w) (x,y)) :
    ∃a₀ a₁ b₀ b₁ ε u v,0<ε ∧ L<restrictedBornScore W a₀ a₁ b₀ b₁ ε u v :=by
  by_contra! hn
  have ne:(x,y)≠(z,w):=by intro e; exact hx (congrArg Prod.fst e)
  obtain ⟨t,q,hq⟩:=lock_left W L hf hn _ _ ne h₁
  obtain ⟨t',q',hq'⟩:=lock_left W L hf hn _ _ ne.symm h₂
  let U:=repTable t q x z y
  let V:=repTable t' q' z x w
  let H:=fun i j p v=>U i j p v-V i j p v
  have hh (a:X→Bool) (b:Y→Bool):payoff H a b=payoff U a b-payoff V a b:=by simp [H,payoff,Finset.sum_sub_distrib]
  obtain ⟨k,hk⟩:=hf.1 H (sg q'-sg q) (by
    intro a b h
    have h₁:=represent t q (a x) (a z) (b y) (hq a b h)
    have h₂:=represent t' q' (a z) (a x) (b w) (hq' a b h)
    have hu:=eval_rep t q x z y a b
    have hv:=eval_rep t' q' z x w a b
    change sg q+payoff U a b=_ at hu
    change sg q'+payoff V a b=_ at hv
    rw [mul_comm (sg (a z)) (sg (a x))] at h₂
    rw [hh];linarith)
  have ck:=cross_scalars W H L (sg q'-sg q) k hk
  have c₀:cross H x y≠0:=by
    cases t <;>cases q <;>norm_num [H,U,V,repTable,cell,cross,sg,hx,hy]
  have kn:k≠0:=by intro h;exact c₀ (by simp [ck,h])
  have cw:cross W x y≠0:=by intro h;exact c₀ (by simp [ck,h])
  have deg:= (min_three_both W L hf hn).1 x ⟨y,cw⟩
  have sub:(Finset.univ.filter (fun j=>cross W x j≠0))⊆({y,w}:Finset Y):=by
    intro j hj
    by_contra h
    have hj':cross W x j≠0:=(Finset.mem_filter.mp hj).2
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    have zero:cross H x j=0:=by simp [H,U,V,cross,repTable,cell,h.1,h.2,hx]
    exact hj' ((mul_eq_zero.mp ((ck x j).symm.trans zero)).resolve_left kn)
  have small:=Finset.card_le_card sub
  have small' : (Finset.univ.filter (fun j=>cross W x j≠0)).card≤2 := small.trans (by simp [hy])
  exact (by omega : ¬ ((Finset.univ.filter (fun j=>cross W x j≠0)).card≤2)) small'

#print axioms mutual_forcing_violation

#print axioms forced_target
#print axioms lock_left
end
end GillBell.Forcing

