module
public import SSGraphBase
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section
namespace SSGraphIntersections
namespace UnionCounterexample
open Finset
open scoped Classical

private abbrev Position (H:ℕ) := Sum (Fin H) (Fin H)
private abbrev Layout (H N:ℕ) := Position H ↪ Fin N

private def crossMap {H N:ℕ} (f:Layout H N) (p:Fin H×Fin H) : Edge N :=
  edge (f (.inl p.1)) (f (.inr p.2))

private lemma cross_inj {H N:ℕ} (f:Layout H N) : Function.Injective (crossMap f) := by
  intro a b he
  rcases edge_eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have h₁':Sum.inl (β:=Fin H) a.1 = Sum.inl b.1:=f.injective h₁
    have h₂':Sum.inr (α:=Fin H) a.2 = Sum.inr b.2:=f.injective h₂
    exact Prod.ext (Sum.inl.inj h₁') (Sum.inr.inj h₂')
  · have h':Sum.inl (β:=Fin H) a.1 = Sum.inr b.2:=f.injective h₁
    cases h'

private def rect {H N:ℕ} (f:Layout H N) : Finset (Edge N) := univ.image (crossMap f)

private lemma rect_card {H N:ℕ} (f:Layout H N) : (rect f).card=H*H := by
  rw [rect,card_image_of_injective _ (cross_inj f)]
  simp

private def bad {H N:ℕ} (f:Layout H N) (b:Bool) : Finset (Edge N→Bool) :=
  univ.filter (fun c=>∀ e∈rect f,c e=b)

private lemma bad_bound {H N:ℕ} (f:Layout H N) (b:Bool) :
    (bad f b).card≤2^(N*N-H*H) := by
  classical
  let A:=bad f b
  let R:=rect f
  let restrict : A→({e:Edge N // e∉R}→Bool) := fun c e=>c.val e.val
  have hinj:Function.Injective restrict:=by
    intro c d he
    apply Subtype.ext
    funext e
    by_cases hr:e∈R
    · exact ((mem_filter.mp c.property).2 e hr).trans ((mem_filter.mp d.property).2 e hr).symm
    · exact congrFun he ⟨e,hr⟩
  have h:=Fintype.card_le_of_injective restrict hinj
  have hc:Fintype.card {e:Edge N // e∉R}=N*N-H*H :=by
    rw [Fintype.card_subtype_compl,Fintype.card_coe,rect_card]
    simp [Edge,Vtx]
  simpa only [Fintype.card_coe,Fintype.card_fun,Fintype.card_bool,hc] using h

private lemma layouts_bound (H N:ℕ) : Fintype.card (Layout H N)≤N^(2*H) := by
  classical
  have h := Fintype.card_le_of_injective (fun e:Layout H N=>(e:Position H→Fin N))
    Function.Embedding.coe_injective
  simpa [Position,Fintype.card_fun,two_mul] using h

private lemma pow2_linear {p:ℕ} (hp:6≤p) : 8*p≤2^p := by
  have lift : ∀ q:ℕ,8*(q+6)≤2^(q+6) := by
    intro q
    induction q with
    | zero => decide
    | succ q ih =>
      change 8*(q+6+1)≤2^(q+6+1)
      rw [pow_succ]
      omega
  simpa [Nat.sub_add_cancel hp] using lift (p-6)

/-- A finite explicit Ramsey-avoidance bound. The colouring is on actual
canonical unordered edges, although unused oriented coordinates are harmless.
A monochromatic clique larger than s contains two ordered disjoint sets of
size H=4p² whose H² crossing edges all share the colour. -/
theorem finite_ramsey {N s p:ℕ} (hN:N≤2^(p*p)) (hp:100000≤p) (hs:s=p*2^p) :
    ∃ col:Edge N→Bool,∀ (b:Bool) (C:Finset (Fin N)),
      (∀ i∈C,∀ j∈C,i≠j→col (edge i j)=b) → C.card≤s := by
  classical
  by_cases hz:N≤s
  · refine ⟨fun _=>false,fun b C hC=>?_⟩
    exact (show C.card≤N by simpa using Finset.card_le_univ C).trans hz
  let H:=4*(p*p)
  have hsmall : 2*H≤s:=by
    have h:=Nat.mul_le_mul_left p (pow2_linear (p:=p) (by omega))
    rw [hs]
    dsimp [H]
    nlinarith only [h]
  have hHN:H≤N:=by omega
  have harea:H*H≤N*N:=Nat.mul_le_mul hHN hHN
  have gap : 1+2*H*(p*p)<H*H:=by
    have hp2 : 1≤p*p:=Nat.mul_pos (by omega) (by omega)
    have hh : 1≤(p*p)*(p*p):=Nat.mul_pos hp2 hp2
    dsimp [H]
    nlinarith only [hh]
  let Q:=Layout H N × Bool
  let B:Finset (Edge N→Bool):=univ.biUnion (fun x:Q=>bad x.1 x.2)
  have hq:Fintype.card Q≤2^(1+2*H*(p*p)):=by
    have he:=layouts_bound H N
    have hf:=Nat.pow_le_pow_left hN (2*H)
    calc
      Fintype.card Q=(Fintype.card (Layout H N))*2 := by simp [Q]
      _ ≤ ((2^(p*p))^(2*H))*2 := Nat.mul_le_mul_right _ (he.trans hf)
      _ = _ := by rw [←pow_mul, Nat.add_comm 1, pow_add, Nat.mul_comm (p*p)];simp
  have hB : B.card<2^(N*N) :=by
    have hh:=card_biUnion_le_card_mul (univ:Finset Q) (fun x=>bad x.1 x.2)
      (2^(N*N-H*H)) (fun x _=>bad_bound x.1 x.2)
    rw [card_univ] at hh
    calc
      B.card≤Fintype.card Q*2^(N*N-H*H):=hh
      _ ≤ 2^(1+2*H*(p*p))*2^(N*N-H*H):=Nat.mul_le_mul_right _ hq
      _ = 2^((1+2*H*(p*p))+(N*N-H*H)):= (pow_add ..).symm
      _ < 2^(N*N):=Nat.pow_lt_pow_right (by decide) (by omega)
  have hh : B.card<(univ:Finset (Edge N→Bool)).card :=by
    simpa [Edge,Vtx,Fintype.card_fun] using hB
  obtain ⟨col,_,hc⟩:=exists_mem_notMem_of_card_lt_card hh
  refine ⟨col,?_⟩
  intro b C hmono
  by_contra hbad
  have hp' : Fintype.card (Position H)≤Fintype.card C :=by
    simp [Position]
    omega
  obtain ⟨f⟩:=Function.Embedding.nonempty_iff_card_le.mpr hp'
  let g : Layout H N := f.trans (Function.Embedding.subtype (fun i=>i∈C))
  apply hc
  refine mem_biUnion.mpr ⟨(g,b),mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro e he
  obtain ⟨⟨i,j⟩,_,rfl⟩:= mem_image.mp he
  apply hmono _ (f (.inl i)).property _ (f (.inr j)).property
  intro heq
  have hn:Sum.inl (β:=Fin H) i=Sum.inr j:=g.injective heq
  cases hn

#print axioms finite_ramsey
end UnionCounterexample
end SSGraphIntersections
