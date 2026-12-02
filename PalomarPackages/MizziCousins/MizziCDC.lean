module
public import MizziTF
@[expose] public section
namespace Mizzi
open SimpleGraph Equiv

def CDC {V : Type*} (G : SimpleGraph V) : SimpleGraph (V×Bool) where
  Adj x y := G.Adj x.1 y.1 ∧ x.2≠y.2
  symm := ⟨by intro x y h; exact ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun x h=>h.2 rfl⟩

def NonBipartite {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ c : V→Bool, ∀ u v, G.Adj u v → c u≠c v

def ProductAuto {V : Type*} (G : SimpleGraph V) (e : (V×Bool)≃(V×Bool)) : Prop :=
  ∃ a : V≃V, (∀ u v, G.Adj u v ↔ G.Adj (a u) (a v)) ∧
    ∃ flip : Bool, ∀ u b, e (u,b)=(a u, Bool.xor b flip)

def CDCUnstable {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ e : (V×Bool)≃(V×Bool), (∀ u v,(CDC G).Adj u v ↔ (CDC G).Adj (e u) (e v)) ∧
    ¬ ProductAuto G e

theorem constant_of_adj {V T : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (f : V→T) (h : ∀ u v, G.Adj u v → f u=f v) (u v : V) : f u=f v := by
  obtain ⟨p⟩ := hconn.preconnected u v
  induction p with
  | nil => rfl
  | cons hu p ih => exact (h _ _ hu).trans ih

theorem cover_color {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (hnb : NonBipartite G) (c : V×Bool→Bool)
    (hc : ∀ x y,(CDC G).Adj x y → c x≠c y) :
    ∃ d : Bool, ∀ u, c (u,false)=d ∧ c (u,true)=!d := by
  let flag := fun u => decide (c (u,false)=c (u,true))
  have hflag (u v : V) (h : G.Adj u v) : flag u=flag v := by
    have h1 := hc (u,false) (v,true) ⟨h,by simp⟩
    have h2 := hc (u,true) (v,false) ⟨h,by simp⟩
    cases huf : c (u,false) <;> cases hut : c (u,true) <;>
      cases hvf : c (v,false) <;> cases hvt : c (v,true) <;>
      simp_all [flag]
  have hopp (u : V) : c (u,false)≠c (u,true) := by
    intro he
    have hall (v : V) : c (v,false)=c (v,true) := by
      have h := constant_of_adj hconn flag hflag u v
      simpa [flag,he] using h.symm
    apply hnb
    refine ⟨fun v=>c (v,false),?_⟩
    intro v w hadj
    have h := hc (v,false) (w,true) ⟨hadj,by simp⟩
    rwa [←hall w] at h
  have hf (u v : V) (h : G.Adj u v) : c (u,false)=c (v,false) := by
    have h1 := hc (u,false) (v,true) ⟨h,by simp⟩
    have h2 := hopp v
    cases huf : c (u,false) <;> cases hvf : c (v,false) <;>
      cases hvt : c (v,true) <;> simp_all
  obtain ⟨u⟩ := hconn.nonempty
  refine ⟨c (u,false),?_⟩
  intro v
  have h := constant_of_adj hconn (fun x=>c (x,false)) hf v u
  refine ⟨h,?_⟩
  have he := hopp v
  rw [h] at he
  cases huf : c (u,false) <;> cases hvt : c (v,true) <;> simp_all

theorem sheet_bijective {V W : Type*} (e : (V×Bool)≃(W×Bool))
    (d : Bool) (h : ∀ u, (e (u,false)).2=d ∧ (e (u,true)).2= !d)
    (b : Bool) :
    Function.Bijective (fun u => (e (u,b)).1) := by
  constructor
  · intro u v he
    have hh : e (u,b)=e (v,b) := by
      apply Prod.ext he
      cases b
      · exact (h u).1.trans (h v).1.symm
      · exact (h u).2.trans (h v).2.symm
    exact congrArg Prod.fst (e.injective hh)
  · intro w
    let c := if b then !d else d
    obtain ⟨⟨u,b'⟩,he⟩ := e.surjective (w,c)
    have hsec := congrArg Prod.snd he
    have hdu := h u
    have hb : b'=b := by
      cases b' <;> cases b <;> cases d <;> simp_all [c]
    subst b'
    exact ⟨u, congrArg Prod.fst he⟩

theorem cdc_extract {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hconn : G.Connected) (hnb : NonBipartite G)
    (e : (V×Bool)≃(W×Bool))
    (he : ∀ x y,(CDC G).Adj x y ↔ (CDC H).Adj (e x) (e y)) :
    ∃ a b : V≃W, (∀ u v,G.Adj u v ↔ H.Adj (a u) (b v)) ∧
      ∃ d : Bool, ∀ u, e (u,false)=(a u,d) ∧ e (u,true)=(b u,!d) := by
  have hcol (x y : V×Bool) (h : (CDC G).Adj x y) : (e x).2≠(e y).2 :=
    ((he x y).1 h).2
  obtain ⟨d,hd⟩ := cover_color hconn hnb (fun x=>(e x).2) hcol
  let a := Equiv.ofBijective (fun u=>(e (u,false)).1) (sheet_bijective e d hd false)
  let b := Equiv.ofBijective (fun u=>(e (u,true)).1) (sheet_bijective e d hd true)
  have hh (u : V) : e (u,false)=(a u,d) ∧ e (u,true)=(b u,!d) :=
    ⟨Prod.ext rfl (hd u).1,Prod.ext rfl (hd u).2⟩
  refine ⟨a,b,?_,d,hh⟩
  intro u v
  have h := he (u,false) (v,true)
  rw [(hh u).1,(hh v).2] at h
  cases d <;> simpa [CDC] using h

theorem cdc_to_tf {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hconn : G.Connected) (hnb : NonBipartite G)
    (h : OrdinaryIso (CDC G) (CDC H)) : TFIso G H := by
  obtain ⟨e,he⟩ := h
  obtain ⟨a,b,hab,d,hd⟩ := cdc_extract hconn hnb e he
  exact ⟨a,b,hab⟩

theorem cdc_unstable_to_tf {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hnb : NonBipartite G) (h : CDCUnstable G) : UnstableTF G := by
  obtain ⟨e,he,hno⟩ := h
  obtain ⟨a,b,hab,d,hd⟩ := cdc_extract hconn hnb e he
  refine ⟨a,b,?_,hab⟩
  intro h
  subst b
  apply hno
  refine ⟨a,hab,d,?_⟩
  intro u i
  cases i <;> cases d <;> simp_all [Bool.xor]
  all_goals first | exact (hd u).1 | exact (hd u).2

theorem mizzi_cousins_core {V W : Type*} [Finite V] (G : SimpleGraph V) (H : SimpleGraph W)
    (hconn : G.Connected) (hnb : NonBipartite G)
    (h : OrdinaryIso (CDC G) (CDC H)) (hno : ¬ OrdinaryIso G H) :
    ∃ k : ℕ,3≤k ∧ k%2=1 ∧
      ((HasTwo G.Adj k ∧ HasCycle H.Adj (2*k)) ∨
      (HasTwo H.Adj k ∧ HasCycle G.Adj (2*k))) :=
  tf_cousins G H (cdc_to_tf hconn hnb h) hno

theorem mizzi_unstable_core {V : Type*} [Finite V] (G : SimpleGraph V)
    (hconn : G.Connected) (hnb : NonBipartite G) (ha : Asymmetric G)
    (hu : CDCUnstable G) :
    ∃ k : ℕ,3≤k ∧ k%2=1 ∧ HasCycle G.Adj k ∧ HasCycle G.Adj (2*k) :=
  unstable_asymmetric G ha (cdc_unstable_to_tf hconn hnb hu)

end Mizzi
