module
public import AffineCrossed
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
noncomputable section
namespace CrossedAffine
open CommonMonodromy
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false

local instance (p:Prop):Decidable p:=Classical.propDecidable p

variable (q:ℕ)[NeZero q](G:Type)[Group G][Fintype G]

/-- The affine torsor of total weight one is represented by its
difference from the weight concentrated at the group identity. -/
def total: (G → ZMod q) →+ ZMod q where
  toFun w:=∑ g:G,w g
  map_zero':=by simp
  map_add' a b:=by simp [Finset.sum_add_distrib]

abbrev ZeroSum := (total q G).ker

def oneWeight:G → ZMod q:=fun g => if g=1 then 1 else 0

lemma total_oneWeight:total q G (oneWeight q G)=1:=by
  classical
  simp [total,oneWeight]

def translate (g:G)(w:G → ZMod q):G → ZMod q:=fun h => w (g⁻¹*h)

lemma translate_total (g:G)(w:G → ZMod q):
    total q G (translate q G g w)=total q G w:=by
  unfold total
  exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun _ => rfl)

lemma translate_one (w:G → ZMod q):translate q G 1 w=w:=by
  funext h;simp [translate]

lemma translate_mul (g h:G)(w:G → ZMod q):
    translate q G (g*h) w=translate q G g (translate q G h w):=by
  funext v
  simp [translate,mul_assoc]

/-- Actual affine representation of the left regular permutation
action on total-weight-one vectors. -/
def linearPart (g:G):ZeroSum q G≃+ZeroSum q G where
  toFun v:=⟨translate q G g v.val,by
    change total q G (translate q G g v.val)=0
    rw [translate_total];exact v.property⟩
  invFun v:=⟨translate q G g⁻¹ v.val,by
    change total q G (translate q G g⁻¹ v.val)=0
    rw [translate_total];exact v.property⟩
  left_inv v:=by
    apply Subtype.ext
    change translate q G g⁻¹ (translate q G g v.val)=v.val
    rw [←translate_mul,inv_mul_cancel,translate_one]
  right_inv v:=by
    apply Subtype.ext
    change translate q G g (translate q G g⁻¹ v.val)=v.val
    rw [←translate_mul,mul_inv_cancel,translate_one]
  map_add' a b:=by
    apply Subtype.ext
    rfl

def affineOffset (g:G):ZeroSum q G :=
  ⟨translate q G g (oneWeight q G)-oneWeight q G,by
    change total q G (translate q G g (oneWeight q G)-oneWeight q G)=0
    rw [map_sub,translate_total,sub_self]⟩

def affine (g:G)(v:ZeroSum q G):ZeroSum q G :=
  linearPart q G g v+affineOffset q G g

def weight (v:ZeroSum q G):G → ZMod q:=v.val+oneWeight q G

lemma weight_total (v:ZeroSum q G):total q G (weight q G v)=1:=by
  unfold weight
  rw [map_add,total_oneWeight]
  change total q G v.val+1=1
  rw [show total q G v.val=0 from v.property,zero_add]

lemma weight_affine (g:G)(v:ZeroSum q G):
    weight q G (affine q G g v)=translate q G g (weight q G v):=by
  funext h
  change v.val (g⁻¹*h)+(oneWeight q G (g⁻¹*h)-oneWeight q G h)+oneWeight q G h=
    v.val (g⁻¹*h)+oneWeight q G (g⁻¹*h)
  abel

lemma weight_injective:Function.Injective (weight q G):=by
  intro v w h
  apply Subtype.ext
  funext g
  have he:=congrFun h g
  exact add_right_cancel he

lemma affine_one (v:ZeroSum q G):affine q G 1 v=v:=by
  apply weight_injective q G
  rw [weight_affine,translate_one]

lemma affine_mul (g h:G)(v:ZeroSum q G):
    affine q G (g*h) v=affine q G g (affine q G h v):=by
  apply weight_injective q G
  rw [weight_affine,weight_affine,weight_affine,translate_mul]

/-- The additive resource carrier is q-smooth, as a subgroup of the
finite function group (ZMod q)^G. -/
theorem zeroSum_card:∃ k:ℕ,Nat.card (ZeroSum q G)∣q^k:=by
  classical
  refine ⟨Fintype.card G,?_⟩
  calc
    Nat.card (ZeroSum q G)∣Nat.card (G → ZMod q):=
      by rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (total q G).ker];exact dvd_mul_left _ _
    _=q^Fintype.card G:=by rw [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card]

def stabilizer (v:ZeroSum q G):Subgroup G where
  carrier:={g | affine q G g v=v}
  one_mem':=affine_one q G v
  mul_mem':=by
    intro a b ha hb
    change affine q G (a*b) v=v
    rw [affine_mul,hb,ha]
  inv_mem':=by
    intro g hg
    change affine q G g⁻¹ v=v
    have he:=congrArg (affine q G g⁻¹) hg
    rw [←affine_mul,inv_mul_cancel,affine_one] at he
    exact he.symm

lemma weight_invariant (v:ZeroSum q G)(h:stabilizer q G v)(a:G):
    weight q G v (h.val⁻¹*a)=weight q G v a:=by
  have he:=congrArg (weight q G) h.property
  rw [weight_affine] at he
  exact congrFun he a

/-- A stabilizer acts regularly on the coordinate index set G.
The constant value on every right coset forces its order to be a
unit modulo q, since the total weight is one. -/
theorem stabilizer_coprime (v:ZeroSum q G):
    Nat.Coprime (Nat.card (stabilizer q G v)) q:=by
  classical
  let H:=stabilizer q G v
  letI:Fintype H:=Fintype.ofFinite _
  letI:Fintype (G⧸H):=Fintype.ofFinite _
  let E:((G⧸H)×H)≃G:={
    toFun:=fun u => Quotient.out u.1*u.2.val
    invFun:=fun g => ((g:G⧸H),⟨(Quotient.out (g:G⧸H))⁻¹*g,
      QuotientGroup.eq.mp (QuotientGroup.out_eq' (g:G⧸H))⟩)
    left_inv:=by
      rintro ⟨a,h⟩
      have he:((Quotient.out a*h.val:G):G⧸H)=a:=
        (QuotientGroup.mk_mul_of_mem (Quotient.out a) h.property).trans
          (QuotientGroup.out_eq' a)
      apply Prod.ext
      · exact he
      · apply Subtype.ext
        change (Quotient.out ((Quotient.out a*h.val:G):G⧸H))⁻¹*
          (Quotient.out a*h.val)=h.val
        rw [he]
        group
    right_inv:=by
      intro g
      change Quotient.out (g:G⧸H)*((Quotient.out (g:G⧸H))⁻¹*g)=g
      group }
  have hE (u:(G⧸H)×H):E u=Quotient.out u.1*u.2.val:=rfl
  have hsum:(∑ g:G,weight q G v g⁻¹)=1:=by
    calc
      _=∑ g:G,weight q G v g:=
        Fintype.sum_equiv (Equiv.inv G) _ _ (fun _ => rfl)
      _=1:=weight_total q G v
  have hfactor:(∑ g:G,weight q G v g⁻¹)=
      (Nat.card H:ZMod q)*(∑ c:G⧸H,weight q G v (Quotient.out c)⁻¹):=by
    calc
      _=∑ u:(G⧸H)×H,weight q G v (E u)⁻¹:=
        (Fintype.sum_equiv E _ _ (fun _ => rfl)).symm
      _=∑ c:G⧸H,∑ h:H,weight q G v (h.val⁻¹*(Quotient.out c)⁻¹):=by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro h _
        rw [hE]
        simp
      _=_:=by
        simp_rw [show ∀ (h:H)(c:G⧸H),
          weight q G v (h.val⁻¹*(Quotient.out c)⁻¹)=weight q G v (Quotient.out c)⁻¹
          from fun h c => weight_invariant q G v h _]
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.card_eq_fintype_card]
        rw [Finset.mul_sum]
  apply (ZMod.isUnit_iff_coprime _ _).mp
  apply isUnit_iff_exists_inv.mpr
  refine ⟨∑ c:G⧸H,weight q G v (Quotient.out c)⁻¹,?_⟩
  rw [←hfactor,hsum]

/-- If all group-order primes occur in q, the affine action is free,
without any solvability assumption on the finite group G. -/
theorem affine_free (hG:∃ k:ℕ,Nat.card G∣q^k)
    (v:ZeroSum q G)(g:G)(hg:affine q G g v=v):g=1:=by
  obtain ⟨k,hk⟩:=hG
  let H:=stabilizer q G v
  have hcop:Nat.Coprime (Nat.card H) q:=stabilizer_coprime q G v
  have hd:Nat.card H∣q^k:=H.card_subgroup_dvd_card.trans hk
  have hp:=hcop.pow_right k
  have hc:Nat.card H=1:=by
    change Nat.gcd (Nat.card H) (q^k)=1 at hp
    rwa [Nat.gcd_eq_left hd] at hp
  have hbot:H=⊥:=(Subgroup.eq_bot_iff_card H).2 hc
  have hm:g∈H:=hg
  rw [hbot] at hm
  exact Subgroup.mem_bot.mp hm

def orbitSetoid:Setoid (ZeroSum q G) where
  r v w:=∃ g:G,affine q G g v=w
  iseqv:=⟨fun v => ⟨1,affine_one q G v⟩,
    by
      rintro v w ⟨g,hg⟩
      refine ⟨g⁻¹,?_⟩
      rw [←hg,←affine_mul,inv_mul_cancel,affine_one],
    by
      rintro v w u ⟨g,hg⟩ ⟨h,hh⟩
      exact ⟨h*g,by rw [affine_mul,hg,hh]⟩⟩

def orbitRep (v:ZeroSum q G):ZeroSum q G:=
  Quotient.out (Quotient.mk (orbitSetoid q G) v)

lemma orbitRep_spec (v:ZeroSum q G):∃ g:G,affine q G g (orbitRep q G v)=v:=by
  change (orbitSetoid q G).r (orbitRep q G v) v
  exact Quotient.exact (Quotient.out_eq' (Quotient.mk (orbitSetoid q G) v))

lemma orbitRep_affine (g:G)(v:ZeroSum q G):
    orbitRep q G (affine q G g v)=orbitRep q G v:=by
  unfold orbitRep
  have he:Quotient.mk (orbitSetoid q G) v=
      Quotient.mk (orbitSetoid q G) (affine q G g v):=
    Quotient.sound ⟨g,rfl⟩
  rw [←he]

def chart (v:ZeroSum q G):G:=Classical.choose (orbitRep_spec q G v)

lemma chart_spec (v:ZeroSum q G):affine q G (chart q G v) (orbitRep q G v)=v:=
  Classical.choose_spec (orbitRep_spec q G v)

lemma affine_g_injective (hG:∃ k:ℕ,Nat.card G∣q^k)(v:ZeroSum q G):
    Function.Injective (fun g:G => affine q G g v):=by
  intro g h he
  have hh:=congrArg (affine q G h⁻¹) he
  change affine q G h⁻¹ (affine q G g v)=affine q G h⁻¹ (affine q G h v) at hh
  rw [←affine_mul,←affine_mul,inv_mul_cancel,affine_one] at hh
  have h1:=affine_free q G hG v (h⁻¹*g) hh
  exact (inv_mul_eq_one.mp h1).symm

theorem chart_equivariant (hG:∃ k:ℕ,Nat.card G∣q^k)(g:G)(v:ZeroSum q G):
    chart q G (affine q G g v)=g*chart q G v:=by
  apply affine_g_injective q G hG (orbitRep q G v)
  have h:=chart_spec q G (affine q G g v)
  rw [orbitRep_affine] at h
  change affine q G (chart q G (affine q G g v)) (orbitRep q G v)=
    affine q G (g*chart q G v) (orbitRep q G v)
  rw [h,affine_mul,chart_spec]

/-- More general fixed-point condition. On each weight orbit choose
a target label fixed by the representative's stabilizer. This
defines a genuine equivariant decoder on the whole affine space. -/
def FixedPointCondition {D:Type}(act:G →*Equiv.Perm D):Prop :=
  ∀ H:Subgroup G,Nat.Coprime (Nat.card H) q →
    ∃ a:D,∀ h:H,act h.val a=a

theorem equivariant_decoder {D:Type}(act:G →*Equiv.Perm D)
    (hfix:FixedPointCondition q G act):
    ∃ f:ZeroSum q G → D,∀ g v,f (affine q G g v)=act g (f v):=by
  classical
  let chooseLabel:ZeroSum q G → D:=fun v =>
    Classical.choose (hfix (stabilizer q G v) (stabilizer_coprime q G v))
  have hlabel (v:ZeroSum q G)(h:stabilizer q G v):
      act h.val (chooseLabel v)=chooseLabel v:=
    Classical.choose_spec (hfix (stabilizer q G v) (stabilizer_coprime q G v)) h
  let f:ZeroSum q G → D:=fun v => act (chart q G v) (chooseLabel (orbitRep q G v))
  refine ⟨f,?_⟩
  intro g v
  let r:=orbitRep q G v
  let c:=chart q G v
  let d:=chart q G (affine q G g v)
  have hc:affine q G c r=v:=chart_spec q G v
  have hd:affine q G d r=affine q G g v:=by
    have hh:=chart_spec q G (affine q G g v)
    rw [orbitRep_affine] at hh
    exact hh
  have he:affine q G ((g*c)⁻¹*d) r=r:=by
    rw [affine_mul,hd,←hc,←affine_mul,←affine_mul]
    have hh:(g*c)⁻¹*g*c=1:=by group
    rw [hh,affine_one]
  have hh:=hlabel r ⟨(g*c)⁻¹*d,he⟩
  have hdc:d=(g*c)*((g*c)⁻¹*d):=by group
  change act d (chooseLabel (orbitRep q G (affine q G g v)))=
    act g (act c (chooseLabel r))
  rw [orbitRep_affine,hdc,map_mul,map_mul]
  change act g (act c (act ((g*c)⁻¹*d) (chooseLabel r)))=_
  rw [hh]

#print axioms stabilizer_coprime
#print axioms affine_free
#print axioms chart_equivariant
#print axioms equivariant_decoder
end CrossedAffine
