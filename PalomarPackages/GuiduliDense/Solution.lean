module
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace Guiduli
noncomputable section
open Finset
universe u
variable {V : Type u} [fV : Fintype V] [dV : DecidableEq V]
variable (G : SimpleGraph V) [aG : DecidableRel G.Adj]
set_option linter.unusedSectionVars false

def adjAction (x : V → ℝ) (v : V) : ℝ :=
  ∑ w, if G.Adj v w then x w else 0

def qform (x : V → ℝ) : ℝ := ∑ v, x v * adjAction G x v

def Largest (r : ℝ) : Prop :=
  (∃ x : V → ℝ, x ≠ 0 ∧ ∀ v, adjAction G x v = r * x v) ∧
    ∀ x : V → ℝ, qform G x ≤ r * ∑ v, (x v)^2

def TwoColorable (G : SimpleGraph V) : Prop :=
  ∃ c : V → Fin 2, ∀ v w, G.Adj v w → c v ≠ c w

theorem adj_one (v : V) : adjAction G (fun _ => 1) v = G.degree v := by
  unfold adjAction
  rw [← Finset.sum_filter]
  simp [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]

theorem adj_symmetric (x y : V → ℝ) :
    (∑ v, x v * adjAction G y v) = ∑ v, adjAction G x v * y v := by
  simp only [adjAction, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  apply sum_congr rfl
  intro w _
  by_cases h:G.Adj v w
  · simp [h,h.symm]
  · have h':¬G.Adj w v:=fun h'=>h h'.symm
    simp [h,h']

theorem degree_sum : (∑ v,(G.degree v:ℝ)) = 2*(G.edgeFinset.card:ℝ) := by
  exact_mod_cast G.sum_degrees_eq_twice_card_edges

theorem qform_one : qform G (fun _ => 1) = 2*(G.edgeFinset.card:ℝ) := by
  simp only [qform, adj_one, one_mul, degree_sum]

theorem qform_regular {d : ℕ} (hd : ∀ v, G.degree v = d) (x : V → ℝ) :
    qform G x ≤ d * ∑ v, (x v)^2 := by
  have hleft : 2*qform G x ≤
      ∑ v, ∑ w, if G.Adj v w then (x v)^2+(x w)^2 else 0 := by
    simp only [qform,adjAction, mul_sum]
    apply sum_le_sum
    intro v _
    apply sum_le_sum
    intro w _
    by_cases h:G.Adj v w
    · simp [h]
      nlinarith [sq_nonneg (x v-x w)]
    · simp [h]
  have hsplit : (∑ v, ∑ w, if G.Adj v w then (x v)^2+(x w)^2 else 0) =
      (∑ v, ∑ w, if G.Adj v w then (x v)^2 else 0) +
      (∑ v, ∑ w, if G.Adj v w then (x w)^2 else 0) := by
    simp only [ite_add_zero, sum_add_distrib]
  have hone : (∑ v, ∑ w, if G.Adj v w then (x v)^2 else 0) =
      d * ∑ v, (x v)^2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro v _
    rw [← sum_filter]
    simp [SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter,← hd v,mul_comm]
  have htwo : (∑ v, ∑ w, if G.Adj v w then (x w)^2 else 0) =
      d * ∑ v, (x v)^2 := by
    rw [sum_comm, ← hone]
    apply sum_congr rfl
    intro v _
    apply sum_congr rfl
    intro w _
    by_cases h:G.Adj v w
    · simp [h,h.symm]
    · have h':¬G.Adj w v:=fun h'=>h h'.symm
      simp [h,h']
  rw [hsplit,hone,htwo] at hleft
  linarith

theorem largest_regular [Nonempty V] {d : ℕ} (hd : ∀ v, G.degree v = d) :
    Largest G d := by
  refine ⟨⟨fun _=>1,?_,?_⟩,qform_regular G hd⟩
  · intro h
    have h' := congrFun h (Classical.choice (inferInstance : Nonempty V))
    norm_num at h'
  · intro v
    simp [adj_one,hd]

theorem lower_mean [Nonempty V] {r : ℝ} (hr : Largest G r) :
    2*(G.edgeFinset.card:ℝ) ≤ r * Fintype.card V := by
  simpa [qform_one] using hr.2 (fun _=>1)

theorem adj_add (x y : V → ℝ) (v:V) :
    adjAction G (x+y) v = adjAction G x v + adjAction G y v := by
  unfold adjAction
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  by_cases h:G.Adj v w <;> simp [h]

theorem qform_add (x y : V→ℝ) :
    qform G (x+y) = qform G x + 2*(∑ v, adjAction G x v * y v) + qform G y := by
  simp only [qform, adj_add, Pi.add_apply, add_mul, mul_add, sum_add_distrib]
  rw [adj_symmetric G x y]
  rw [Finset.sum_congr rfl (fun v _ => mul_comm (y v) (adjAction G x v))]
  ring

theorem exact_mean_regular {d : ℕ} (hd:0<d)
    (hm : 2*G.edgeFinset.card = Fintype.card V*d) (hr : Largest G d) :
    ∀ v, G.degree v = d := by
  intro v
  let t : ℝ := ((G.degree v:ℝ)-d)/(d:ℝ)
  let z : V→ℝ := fun w=>if w=v then t else 0
  have hz : qform G z = 0 := by
    unfold qform
    rw [sum_eq_single v]
    · have haz : adjAction G z v = 0 := by
        unfold adjAction
        apply sum_eq_zero
        intro w _
        by_cases h:w=v
        · subst w
          simp
        · simp [z,h]
      rw [haz,mul_zero]
    · intro w _ h
      simp [z,h]
    · simp
  have hcross : (∑ w, adjAction G (fun _=>1) w * z w) = (G.degree v:ℝ)*t := by
    simp only [adj_one,z,mul_ite,mul_zero]
    simp
  have hnorm : (∑ w, (((fun _=>1 : V→ℝ)+z) w)^2) = (Fintype.card V:ℝ)+2*t+t^2 := by
    simp only [Pi.add_apply]
    calc
      _ = ∑ w, (1+2*z w+(z w)^2) := by
        apply sum_congr rfl
        intro w _
        ring
      _ = _ := by simp [z,sum_add_distrib,ite_pow]
  have h:=hr.2 ((fun _=>1)+z)
  rw [qform_add,qform_one,hcross,hz,hnorm] at h
  have hm' : 2*(G.edgeFinset.card:ℝ) = Fintype.card V*(d:ℝ) := by exact_mod_cast hm
  rw [hm'] at h
  have hdp : 0<(d:ℝ):=by exact_mod_cast hd
  have ht : (d:ℝ)*t=(G.degree v:ℝ)-d := by
    dsimp [t]
    rw [mul_div_cancel₀ _ hdp.ne']
  have ht2 : (d:ℝ)*t^2≤0 := by nlinarith [congrArg (fun x:ℝ=>t*x) ht]
  have htzero : t=0 := by
    by_contra hn
    have hp := mul_pos hdp (sq_pos_of_ne_zero hn)
    linarith
  have hdeg : (G.degree v:ℝ)=(d:ℝ):=by rw [htzero,mul_zero] at ht; linarith
  exact_mod_cast hdeg

theorem regular_bipartite_even {d:ℕ} (hd:0<d) (hreg:∀ v,G.degree v=d)
    (hc:TwoColorable G) : Even (Fintype.card V) := by
  obtain ⟨c,hc⟩:=hc
  let x : V→ℝ := fun v=>if c v=0 then 1 else -1
  have hneg : ∀ v w,G.Adj v w → x w= -x v := by
    intro v w h
    have hvw:=hc v w h
    dsimp [x]
    have hv : c v=0 ∨ c v=1 := by omega
    have hw : c w=0 ∨ c w=1 := by omega
    rcases hv with hv|hv <;> rcases hw with hw|hw <;> simp_all
  have hax : ∀ v, adjAction G x v = -(d:ℝ)*x v := by
    intro v
    unfold adjAction
    calc
      _ = ∑ w, if G.Adj v w then -x v else 0 := by
        apply sum_congr rfl
        intro w _
        by_cases h:G.Adj v w
        · simp [h,hneg v w h]
        · simp [h]
      _ = _ := by
        rw [←sum_filter]
        simp [SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter,←hreg v,mul_comm]
  have hs := adj_symmetric G (fun _=>1) x
  simp only [hax,one_mul,adj_one,hreg,←mul_sum] at hs
  have hdp : 0<(d:ℝ):=by exact_mod_cast hd
  have hx : ∑ v,x v=0 := by
    by_contra hn
    have he : (d:ℝ)*(∑ v,x v)=0 := by linarith
    exact hn ((mul_eq_zero.mp he).resolve_left hdp.ne')
  let S := univ.filter (fun v=>c v=0)
  let T := univ.filter (fun v=>c v≠0)
  have hST : Disjoint S T := by
    simp only [S,T,disjoint_left,mem_filter,mem_univ,true_and]
    exact fun _ h hn=>hn h
  have hUnion : S∪T=univ := by
    ext v
    simp [S,T,em]
  have hcard : S.card+T.card=Fintype.card V := by
    rw [←card_union_of_disjoint hST,hUnion,card_univ]
  have hx' : (∑ v,x v)=(S.card:ℝ)-(T.card:ℝ) := by
    rw [←hUnion,sum_union hST]
    have hS : (∑ v∈S,x v)=(S.card:ℝ) := by
      calc
        _ = ∑ v∈S,(1:ℝ) := by
          apply sum_congr rfl
          intro v hv
          simp [x, (mem_filter.mp hv).2]
        _ = _ := by simp
    have hT : (∑ v∈T,x v)= -(T.card:ℝ) := by
      calc
        _ = ∑ v∈T,(-1:ℝ) := by
          apply sum_congr rfl
          intro v hv
          simp [x, (mem_filter.mp hv).2]
        _ = _ := by simp
    rw [hS,hT]
    ring
  have hEq : S.card=T.card := by
    have hh : (S.card:ℝ)=(T.card:ℝ):=by linarith
    exact_mod_cast hh
  exact ⟨S.card,by omega⟩

abbrev Vertex (q:ℕ) := ZMod 5 × Fin q

def family (q:ℕ) : SimpleGraph (Vertex q) where
  Adj u v := v.1=u.1+1 ∨ v.1=u.1-1
  symm := ⟨by
    intro u v h
    rcases h with h|h
    · exact Or.inr (by rw [h]; ring)
    · exact Or.inl (by rw [h]; ring)⟩
  loopless := ⟨by
    intro u h
    rcases h with h|h
    · have hh := congrArg (fun x:ZMod 5=>x-u.1) h
      simp at hh
      exact (by decide : (0:ZMod 5)≠1) hh
    · have hh := congrArg (fun x:ZMod 5=>x-u.1) h
      have bad : (0:ZMod 5) = -1 := by
        calc
          _ = u.1-u.1 := by ring
          _ = (u.1-1)-u.1 := hh
          _ = _ := by ring
      exact (by decide : (0:ZMod 5) ≠ -1) bad⟩

instance familyDec (q:ℕ) : DecidableRel (family q).Adj :=
  fun u v => inferInstanceAs (Decidable (v.1=u.1+1 ∨ v.1=u.1-1))

theorem family_degree (q:ℕ) (v:Vertex q) : (family q).degree v=2*q := by
  have hN : (family q).neighborFinset v =
      ({v.1+1,v.1-1}:Finset (ZMod 5)) ×ˢ (univ:Finset (Fin q)) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp [family]
  have hneq : v.1+1 ≠ v.1-1 := by
    intro h
    have hh : (1:ZMod 5)=-1 := by
      calc
        _ = (v.1+1)-v.1 := by ring
        _ = (v.1-1)-v.1 := congrArg (fun x:ZMod 5=>x-v.1) h
        _ = _ := by ring
    exact (by decide : (1:ZMod 5) ≠ -1) hh
  rw [←SimpleGraph.card_neighborFinset_eq_degree,hN,card_product,card_pair hneq]
  simp

theorem family_card (q:ℕ) : Fintype.card (Vertex q)=5*q := by simp [Vertex]

theorem family_edges (q:ℕ) : (family q).edgeFinset.card=5*q*q := by
  have h := (family q).sum_degrees_eq_twice_card_edges
  simp only [family_degree,sum_const,nsmul_eq_mul,card_univ,family_card] at h
  nlinarith

theorem family_connected (q:ℕ) (hq:0<q) : (family q).Connected := by
  let j : Fin q:=⟨0,hq⟩
  refine (SimpleGraph.connected_iff_exists_forall_reachable (family q)).mpr ⟨(0,j),?_⟩
  intro w
  have a1 : (family q).Reachable (0,j) (1,j) := SimpleGraph.Adj.reachable (Or.inl (by rfl))
  have a2 : (family q).Reachable (0,j) (2,j) := a1.trans (SimpleGraph.Adj.reachable (Or.inl (by rfl)))
  have a3 : (family q).Reachable (0,j) (3,j) := a2.trans (SimpleGraph.Adj.reachable (Or.inl (by rfl)))
  have a4 : (family q).Reachable (0,j) (4,j) := a3.trans (SimpleGraph.Adj.reachable (Or.inl (by rfl)))
  have hw0 : ∀ a:ZMod 5,a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by decide
  have hw:=hw0 w.1
  rcases hw with h|h|h|h|h
  · exact a4.trans (SimpleGraph.Adj.reachable (Or.inl (h.trans (by rfl))))
  · exact SimpleGraph.Adj.reachable (Or.inl (h.trans (by rfl)))
  · exact a1.trans (SimpleGraph.Adj.reachable (Or.inl (h.trans (by rfl))))
  · exact a2.trans (SimpleGraph.Adj.reachable (Or.inl (h.trans (by rfl))))
  · exact a3.trans (SimpleGraph.Adj.reachable (Or.inl (h.trans (by rfl))))

/-- For every positive odd q, a graph of order 5q and size 5q² attains
the minimum possible adjacency spectral radius 2q. Every 2-colorable
graph of the same order and size has strictly larger radius. -/
theorem dense_family (q:ℕ) (hq:0<q) (hodd:Odd q) :
    (family q).Connected ∧
    (family q).edgeFinset.card=5*q*q ∧
    0<(family q).edgeFinset.card ∧
    5*(family q).edgeFinset.card=(Fintype.card (Vertex q))^2 ∧
    4*(family q).edgeFinset.card≤(Fintype.card (Vertex q))^2 ∧
    Largest (family q) (2*(q:ℝ)) ∧
    ∀ (H:SimpleGraph (Vertex q)) [_aH:DecidableRel H.Adj],
      H.edgeFinset.card=(family q).edgeFinset.card →
      ∀ r:ℝ, Largest H r →
        2*(q:ℝ)≤r ∧ (TwoColorable H → 2*(q:ℝ)<r) := by
  have : Nonempty (Vertex q) := ⟨(0,⟨0,hq⟩)⟩
  refine ⟨family_connected q hq,family_edges q,?_,?_,?_,?_,?_⟩
  · rw [family_edges]
    positivity
  · rw [family_edges,family_card]
    ring
  · rw [family_edges,family_card]
    nlinarith
  · exact_mod_cast largest_regular (family q) (family_degree q)
  · intro H aH hm r hr
    have hmean:=lower_mean H hr
    rw [hm,family_edges,family_card] at hmean
    push_cast at hmean
    have hqp:0<(q:ℝ):=by exact_mod_cast hq
    have hrge:2*(q:ℝ)≤r := by
      apply le_of_not_gt
      intro hh
      nlinarith [mul_pos hqp (sub_pos.mpr hh)]
    refine ⟨hrge,?_⟩
    intro hc
    apply lt_of_le_of_ne hrge
    intro he
    have hr' : Largest H ((2*q:ℕ):ℝ) := by
      push_cast
      rw [he]
      exact hr
    have hm' : 2*H.edgeFinset.card=Fintype.card (Vertex q)*(2*q) := by
      rw [hm,family_edges,family_card]
      ring
    have hreg:=exact_mean_regular H (by omega : 0<2*q) hm' hr'
    have hev:=regular_bipartite_even H (by omega : 0<2*q) hreg hc
    rw [family_card] at hev
    obtain ⟨a,ha⟩:=hodd
    obtain ⟨b,hb⟩:=hev
    omega

/-- Arbitrarily large quadratic-density instances whose optimum cannot
be attained by any bipartite graph. The Turán interval is r=2. -/
theorem unbounded_counterexamples (N:ℕ) :
    ∃ q:ℕ, N≤Fintype.card (Vertex q) ∧
      (family q).Connected ∧
      0<(family q).edgeFinset.card ∧
      5*(family q).edgeFinset.card=(Fintype.card (Vertex q))^2 ∧
      (family q).edgeFinset.card≤(Fintype.card (Vertex q))^2/4 ∧
      ∃ r:ℝ, Largest (family q) r ∧
        ∀ (H:SimpleGraph (Vertex q)) [_aH:DecidableRel H.Adj],
          H.edgeFinset.card=(family q).edgeFinset.card →
          ∀ s:ℝ, Largest H s → r≤s ∧ (TwoColorable H → r<s) := by
  let q:=2*N+1
  have hq:0<q:=by omega
  have ho : Odd q := ⟨N,rfl⟩
  obtain ⟨hc,_,hp,hd,ht,hr,hall⟩:=dense_family q hq ho
  refine ⟨q,?_,hc,hp,hd,?_,2*(q:ℝ),hr,hall⟩
  · rw [family_card]
    dsimp [q]
    omega
  · omega

#print axioms dense_family
#print axioms unbounded_counterexamples

end
end Guiduli
