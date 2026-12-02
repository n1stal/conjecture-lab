module
public import MizziPerm
@[expose] public section
namespace Mizzi
open Equiv Equiv.Perm SimpleGraph

def TFIso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ a b : V≃W, ∀ u v, G.Adj u v ↔ H.Adj (a u) (b v)

def OrdinaryIso {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ e : V≃W, ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)

def Asymmetric {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ e : V≃V, (∀ u v, G.Adj u v ↔ G.Adj (e u) (e v)) ∧ ∃ v, e v ≠ v

def UnstableTF {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b : V≃V, a≠b ∧ ∀ u v, G.Adj u v ↔ G.Adj (a u) (b v)

theorem cycle_map {V W : Type*} {A : V→V→Prop} {B : W→W→Prop}
    (e : V≃W) (h : ∀ u v, A u v ↔ B (e u) (e v)) {k : ℕ} :
    HasCycle A k → HasCycle B k := by
  rintro ⟨hk,f,hf,he⟩
  exact ⟨hk,e∘f,e.injective.comp hf,fun i=>(h _ _).1 (he i)⟩

theorem two_map {V W : Type*} {A : V→V→Prop} {B : W→W→Prop}
    (e : V≃W) (h : ∀ u v, A u v ↔ B (e u) (e v)) {k : ℕ} :
    HasTwo A k → HasTwo B k := by
  rintro ⟨hk,f,g,⟨hf,hfe⟩,⟨hg,hge⟩,hfg⟩
  exact ⟨hk,e∘f,e∘g,⟨e.injective.comp hf,fun i=>(h _ _).1 (hfe i)⟩,
    ⟨e.injective.comp hg,fun i=>(h _ _).1 (hge i)⟩,fun i j he=>hfg i j (e.injective he)⟩

theorem tf_cousins {V W : Type*} [Finite V] (G : SimpleGraph V) (H : SimpleGraph W)
    (h : TFIso G H) (hno : ¬ OrdinaryIso G H) :
    ∃ k : ℕ,3≤k ∧ k%2=1 ∧
      ((HasTwo G.Adj k ∧ HasCycle H.Adj (2*k)) ∨
      (HasTwo H.Adj k ∧ HasCycle G.Adj (2*k))) := by
  classical
  obtain ⟨a,b,hab⟩ := h
  let p : Perm V := a.trans b.symm
  let B := fun u v=>H.Adj (a u) (a v)
  have hB (u v : V) : B u v ↔ G.Adj u (p v) := by
    symm
    simpa [p,B] using hab u (p v)
  have hanti : Anti G.Adj p := by
    intro u v
    calc G.Adj (p u) (p⁻¹ v) ↔ G.Adj (p⁻¹ v) (p u) := G.adj_comm _ _
    _ ↔ B (p⁻¹ v) u := (hB _ _).symm
    _ ↔ B u (p⁻¹ v) := H.adj_comm _ _
    _ ↔ G.Adj u (p (p⁻¹ v)) := hB _ _
    _ ↔ G.Adj u v := by simp
  have hno' : ¬ ∃ e : V≃V, ∀ u v, B u v ↔ G.Adj (e u) (e v) := by
    rintro ⟨e,he⟩
    apply hno
    refine ⟨e.symm.trans a,?_⟩
    intro u v
    simpa [B] using (he (e.symm u) (e.symm v)).symm
  letI : Fintype (OrbitIndex p) := Fintype.ofFinite _
  obtain ⟨k,hk,hodd,hk'⟩ := (permModel p).abstract_tf_pair (permR G.Adj p) (permFits hanti)
    (permFitsTwist hanti hB) (G.adj_comm) (fun v=>G.loopless.irrefl v)
    (fun v=>H.loopless.irrefl (a v)) hno'
  refine ⟨k,hk,hodd,?_⟩
  rcases hk' with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact Or.inl ⟨ha,cycle_map a (fun _ _=>Iff.rfl) hb⟩
  · exact Or.inr ⟨two_map a (fun _ _=>Iff.rfl) hb,ha⟩

theorem anti_nontrivial {V : Type*} {G : SimpleGraph V}
    (h : UnstableTF G) : ∃ p : Perm V, p≠1 ∧ Anti G.Adj p := by
  obtain ⟨a,b,hn,hab⟩ := h
  let p : Perm V := b.symm.trans a
  have hinv (v : V) : (p⁻¹) v = b (a.symm v) := rfl
  refine ⟨p,?_,?_⟩
  · intro he
    apply hn
    ext v
    have hh := DFunLike.congr_fun he (b v)
    simpa [p] using hh
  · intro u v
    calc G.Adj (p u) (p⁻¹ v) ↔ G.Adj (b.symm u) (a.symm v) :=
      (hab _ _).symm
    _ ↔ G.Adj (a.symm v) (b.symm u) := G.adj_comm _ _
    _ ↔ G.Adj v u := by simpa using hab (a.symm v) (b.symm u)
    _ ↔ G.Adj u v := G.adj_comm _ _

theorem anti_order_odd {V : Type*} [Finite V] {G : SimpleGraph V}
    (ha : Asymmetric G) {p : Perm V} (h : Anti G.Adj p) :
    orderOf p%2=1 := by
  by_contra hn
  have he : orderOf p%2=0 := by omega
  let t := orderOf p/2
  have hpos := orderOf_pos p
  have ht : 0<t := by omega
  have hlt : t<orderOf p := by omega
  have h2t : t+t=orderOf p := by omega
  have h2 : p^t * p^t = 1 := by rw [←pow_add,h2t,pow_orderOf_eq_one]
  have hinv : (p^t)⁻¹=p^t := inv_eq_of_mul_eq_one_left h2
  have hne : p^t≠1 := pow_ne_one_of_lt_orderOf (by omega) hlt
  apply ha
  refine ⟨p^t,?_,?_⟩
  · intro u v
    have h' := anti_pow h (t:ℤ) u v
    rw [zpow_neg,zpow_natCast,hinv] at h'
    exact h'.symm
  · by_contra h
    push_neg at h
    apply hne
    ext v
    simpa using h v

theorem permModel_moved {V : Type*} [Finite V] {p : Perm V} (hn : p≠1) :
    ∃ i, 1<(permModel p).m i := by
  by_contra h
  push_neg at h
  apply hn
  ext v
  obtain ⟨i,x,hv⟩ := (permModel p).cover v
  have hm : permM p i=1 := by
    have h' := h i
    have hp := permM_pos p i
    change permM p i ≤ 1 at h'
    omega
  have hfixed : p i.out=i.out := Function.minimalPeriod_eq_one_iff_isFixedPt.mp hm
  rw [←hv]
  change p ((p^x) i.out) = (p^x) i.out
  rw [←mul_apply,(Commute.self_zpow p x).eq,mul_apply,hfixed]

theorem unstable_asymmetric {V : Type*} [Finite V] (G : SimpleGraph V)
    (ha : Asymmetric G) (hu : UnstableTF G) :
    ∃ k : ℕ,3≤k ∧ k%2=1 ∧ HasCycle G.Adj k ∧ HasCycle G.Adj (2*k) := by
  obtain ⟨p,hp,hanti⟩ := anti_nontrivial hu
  have ho := anti_order_odd ha hanti
  have hm (i : OrbitIndex p) : (permModel p).m i%2=1 := by
    change permM p i%2=1
    exact Nat.odd_iff.mp (Odd.of_dvd_nat (Nat.odd_iff.mpr ho) (permM_dvd_order p i))
  exact (permModel p).abstract_asymm (permR G.Adj p) (permFits hanti)
    (G.adj_comm) (fun v=>G.loopless.irrefl v) hm (permModel_moved hp) ha

end Mizzi
