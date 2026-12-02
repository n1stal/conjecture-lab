module
public import TDTools
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Data.Nat.Find

@[expose] public section
namespace TotalAnnihilation
open Finset
set_option linter.unusedSectionVars false
variable {V : Type*} [LinearOrder V]

inductive PathLen (E:Finset (V×V)) (r:V):ℕ→V→Prop where
  | refl : PathLen E r 0 r
  | tail {k:ℕ}{u v:V}:PathLen E r k u→Adj E u v→PathLen E r (k+1) v

theorem pathLen_exists {E:Finset (V×V)}{r v:V}
    (h:Relation.ReflTransGen (Adj E) r v):∃n,PathLen E r n v :=by
  induction h with
  | refl=>exact ⟨0,.refl⟩
  | tail h ha ih =>
    obtain ⟨n,hn⟩:=ih
    exact ⟨n+1,.tail hn ha⟩

noncomputable def depth (E:Finset (V×V))(r v:V):ℕ:=sInf {n|PathLen E r n v}

theorem depth_path {S:Finset V}{E:Finset (V×V)}(hc:Connected S E){r v:V}(hr:r∈S)(hv:v∈S):
    PathLen E r (depth E r v) v :=by
  obtain ⟨n,hn⟩:=pathLen_exists (hc _ hr _ hv)
  exact Nat.sInf_mem (s:={n | PathLen E r n v}) ⟨n,hn⟩

theorem depth_le {E:Finset (V×V)}{r v:V}{n:ℕ}(h:PathLen E r n v):depth E r v≤n :=
  Nat.sInf_le h

theorem depth_root (E:Finset (V×V))(r:V):depth E r r=0 :=
  Nat.eq_zero_of_le_zero (depth_le (.refl : PathLen E r 0 r))

theorem depth_pos {S:Finset V}{E:Finset (V×V)}(hc:Connected S E){r v:V}(hr:r∈S)(hv:v∈S)(hne:v≠r):
    0<depth E r v :=by
  by_contra! hh
  have hd:=depth_path hc hr hv
  rw[Nat.eq_zero_of_le_zero hh] at hd
  cases hd
  contradiction

theorem depth_adj {S:Finset V}{E:Finset (V×V)}(h:GraphValid S E)(hc:Connected S E)
    {r u v:V}(hr:r∈S)(ha:Adj E u v):
    depth E r u≤depth E r v+1 ∧ depth E r v≤depth E r u+1 :=by
  have hm:=adj_mem h ha
  exact ⟨depth_le (.tail (depth_path hc hr hm.2.1) (adj_symm ha)),
    depth_le (.tail (depth_path hc hr hm.1) ha)⟩

theorem exists_parent {S:Finset V}{E:Finset (V×V)}(h:GraphValid S E)(hc:Connected S E)
    {r v:V}(hr:r∈S)(hv:v∈S)(hne:v≠r):
    ∃u∈S, Adj E u v ∧ depth E r u+1=depth E r v :=by
  have hd:=depth_path hc hr hv
  have hpos:=depth_pos hc hr hv hne
  generalize hn:depth E r v=n at hd hpos
  cases hd with
  | refl=>omega
  | @tail k u _ hlen ha =>
    have hm:=adj_mem h ha
    have hk:=depth_le hlen
    have hl:depth E r v≤depth E r u+1:= (depth_adj h hc hr ha).2
    exact ⟨u,hm.1,ha,by omega⟩

noncomputable def parent {S:Finset V}{E:Finset (V×V)}(h:GraphValid S E)(hc:Connected S E)
    (r:V)(hr:r∈S)(v:↥(S.erase r)):V:=
  Classical.choose (exists_parent h hc hr (mem_of_mem_erase v.property) (mem_erase.mp v.property).1)

theorem parent_mem {S:Finset V}{E:Finset (V×V)}(h:GraphValid S E)(hc:Connected S E)
    (r:V)(hr:r∈S)(v:↥(S.erase r)):
    parent h hc r hr v∈S∧Adj E (parent h hc r hr v) v.val∧
      depth E r (parent h hc r hr v)+1=depth E r v.val :=
  Classical.choose_spec (exists_parent h hc hr (mem_of_mem_erase v.property) (mem_erase.mp v.property).1)

noncomputable def parents {S:Finset V}{E:Finset (V×V)}(h:GraphValid S E)(hc:Connected S E)
    (r:V)(hr:r∈S):Finset (V×V):=(S.erase r).attach.image (fun v=>edgeOf v.val (parent h hc r hr v))

theorem edgeOf_endpoints {u v:V}: (edgeOf u v).1=u∧(edgeOf u v).2=v ∨
    (edgeOf u v).1=v∧(edgeOf u v).2=u :=by
  rcases le_total u v with h|h
  · exact Or.inl ⟨by simp[edgeOf,min_eq_left h],by simp[edgeOf,max_eq_right h]⟩
  · exact Or.inr ⟨by simp[edgeOf,min_eq_right h],by simp[edgeOf,max_eq_left h]⟩

theorem edgeOf_same {u v x y:V}(h:edgeOf u v=edgeOf x y): (u=x∧v=y)∨(u=y∧v=x):=by
  rcases (edgeOf_endpoints (u:=u) (v:=v)) with h1|h1
  · rcases (edgeOf_endpoints (u:=x) (v:=y)) with h2|h2
    · exact Or.inl ⟨h1.1.symm.trans ((congrArg Prod.fst h).trans h2.1),
        h1.2.symm.trans ((congrArg Prod.snd h).trans h2.2)⟩
    · exact Or.inr ⟨h1.1.symm.trans ((congrArg Prod.fst h).trans h2.1),
        h1.2.symm.trans ((congrArg Prod.snd h).trans h2.2)⟩
  · rcases (edgeOf_endpoints (u:=x) (v:=y)) with h2|h2
    · exact Or.inr ⟨h1.2.symm.trans ((congrArg Prod.snd h).trans h2.2),
        h1.1.symm.trans ((congrArg Prod.fst h).trans h2.1)⟩
    · exact Or.inl ⟨h1.2.symm.trans ((congrArg Prod.snd h).trans h2.2),
        h1.1.symm.trans ((congrArg Prod.fst h).trans h2.1)⟩

theorem parents_subset {S:Finset V}{E:Finset (V×V)}(h:GraphValid S E)(hc:Connected S E)
    (r:V)(hr:r∈S):parents h hc r hr⊆E :=by
  intro e he
  obtain ⟨v,hv,rfl⟩:=mem_image.mp he
  exact (adj_iff_edge h _ _).1 (adj_symm (parent_mem h hc r hr v).2.1)

theorem parents_card {S:Finset V}{E:Finset (V×V)}(h:GraphValid S E)(hc:Connected S E)
    (r:V)(hr:r∈S):(parents h hc r hr).card=S.card-1 :=by
  unfold parents
  rw[card_image_of_injOn]
  · simp[card_erase_of_mem hr]
  · intro v hv w hw he
    apply Subtype.ext
    rcases edgeOf_same he with hh|hh
    · exact hh.1
    · have hV:depth E r (parent h hc r hr v)+1=depth E r v.val:=(parent_mem h hc r hr v).2.2
      have hW:depth E r (parent h hc r hr w)+1=depth E r w.val:=(parent_mem h hc r hr w).2.2
      rw[←hh.1,←hh.2] at hW
      omega

theorem parent_edge_no_other {S:Finset V}{E:Finset (V×V)}(h:GraphValid S E)(hc:Connected S E)
    (r:V)(hr:r∈S)(v:↥(S.erase r)){u:V}(hu:depth E r u≤depth E r v.val)
    (hne:u≠parent h hc r hr v):edgeOf v.val u∉parents h hc r hr :=by
  intro he
  obtain ⟨w,hw,hEq⟩:=mem_image.mp he
  rcases edgeOf_same hEq with hh|hh
  · have hwv:w=v:=Subtype.ext hh.1
    subst w
    exact hne hh.2.symm
  · have hW:depth E r (parent h hc r hr w)+1=depth E r w.val:=(parent_mem h hc r hr w).2.2
    rw[hh.2,hh.1] at hW
    omega

end TotalAnnihilation
