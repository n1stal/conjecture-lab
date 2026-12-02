module

public import KConnectBase
public import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

@[expose] public section

set_option autoImplicit false
namespace VerkamaOptimal
open SimpleGraph
open D5.S3.Combinatorics.Graph.Walks.MengerCertificates
noncomputable section

theorem walk_spanning_neighbor {n : ℕ} (π : Equiv.Perm (Fin n))
    {a b v : Fin n} (p : (valueGraph π).Walk a b)
    (ha : a < v) (hb : v < b) (hv : v∉p.support) :
    ∃ w∈p.support, (valueGraph π).Adj v w := by
  induction p with
  | nil => omega
  | @cons a c b hac p ih =>
    by_cases hav : (valueGraph π).Adj v a
    · exact ⟨a,by simp,hav⟩
    by_cases hcv : (valueGraph π).Adj v c
    · exact ⟨c,by simp,hcv⟩
    have hne : c≠v := by intro he;apply hv; rw [← he];simp
    have hv' : v∉p.support := fun hh => hv (by simp [hh])
    have hcl : c < v := by
      by_contra! h
      have hl : v < c := lt_of_le_of_ne h (Ne.symm hne)
      change ¬ ((v<a ∧ π.symm a<π.symm v) ∨ (a<v ∧ π.symm v<π.symm a)) at hav
      change ¬ ((v<c ∧ π.symm c<π.symm v) ∨ (c<v ∧ π.symm v<π.symm c)) at hcv
      change (a<c ∧ π.symm c<π.symm a) ∨ (c<a ∧ π.symm a<π.symm c) at hac
      omega
    obtain ⟨w,hw,hvw⟩ := ih hcl hb hv'
    exact ⟨w,by simp [hw],hvw⟩

theorem path_has_neighbor {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {a b v : Fin n} (p : G.Walk a b) (hab : a≠b) (hv : v∈p.support) :
    1 ≤ (nbr G p.support.toFinset v).card := by
  obtain ⟨i,hi,hil⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have hlen : 0 < p.length := by
    by_contra! h
    have hx := p.getVert_of_length_le (i:=0) (by omega)
    simp at hx
    exact hab hx
  have haux : ∃ j : ℕ, G.Adj v (p.getVert j) := by
    by_cases h : i=0
    · subst i
      exact ⟨1,hi ▸ p.adj_getVert_succ hlen⟩
    · have hh := p.adj_getVert_succ (i:=i-1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i),hi] at hh
      exact ⟨i-1,hh.symm⟩
  obtain ⟨j,hj⟩ := haux
  exact Finset.one_le_card.mpr ⟨p.getVert j,mem_nbr.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support _),hj⟩⟩

theorem path_internal_two {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {a b v : Fin n} (p : G.Walk a b) (hp : p.IsPath) (hv : v∈p.support)
    (hva : v≠a) (hvb : v≠b) :
    2 ≤ (nbr G p.support.toFinset v).card := by
  obtain ⟨i,hi,hil⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  have hinz : 0 < i := by
    by_contra! h
    have h' : i=0 := by omega
    rw [h',Walk.getVert_zero] at hi
    exact hva hi.symm
  have hil' : i < p.length := by
    by_contra! h
    exact hvb (hi.symm.trans (p.getVert_of_length_le h))
  let x := p.getVert (i-1)
  let y := p.getVert (i+1)
  have hx : G.Adj v x := by
    have hh := p.adj_getVert_succ (i:=i-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i),hi] at hh
    exact hh.symm
  have hy : G.Adj v y := by
    have hh := p.adj_getVert_succ hil'
    rwa [hi] at hh
  have hne : x≠y := by
    intro h
    have hxlt : i-1 < p.support.length := by rw [p.length_support];omega
    have hylt : i+1 < p.support.length := by rw [p.length_support];omega
    have hh : p.support.get ⟨i-1,hxlt⟩ = p.support.get ⟨i+1,hylt⟩ := by
      simp only [List.get_eq_getElem, p.support_getElem_eq_getVert]
      exact h
    have he : (⟨i-1,hxlt⟩ : Fin p.support.length)=⟨i+1,hylt⟩ := (p.isPath_iff_injective_get_support.mp hp) hh
    have he' : i-1=i+1 := congrArg Fin.val he
    omega
  have hsub : ({x,y} : Finset _) ⊆ nbr G p.support.toFinset v := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact mem_nbr.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support _),hx⟩
    · exact mem_nbr.mpr ⟨List.mem_toFinset.mpr (p.getVert_mem_support _),hy⟩
  have hh := Finset.card_le_card hsub
  simpa [hne] using hh

def low {n : ℕ} (k : ℕ) : Finset (Fin n) := Finset.univ.filter (fun v => v.val < k)
def high {n : ℕ} (k : ℕ) : Finset (Fin n) := Finset.univ.filter (fun v => n-k ≤ v.val)

@[simp] theorem mem_low {n k : ℕ} (v : Fin n) : v∈(low k : Finset (Fin n)) ↔ v.val < k := by simp [low]
@[simp] theorem mem_high {n k : ℕ} (v : Fin n) : v∈(high k : Finset (Fin n)) ↔ n-k ≤ v.val := by simp [high]

theorem low_card {n k : ℕ} (hk : k ≤ n) : (low k : Finset (Fin n)).card=k := by
  let e : Fin k ↪ Fin n := (Fin.castLEEmb hk)
  have he : (low k : Finset (Fin n)) = Finset.univ.map e := by
    ext v
    rw [mem_low,Finset.mem_map]
    constructor
    · intro h; exact ⟨⟨v.val,h⟩,Finset.mem_univ _,rfl⟩
    · rintro ⟨i,_,rfl⟩; exact i.isLt
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem high_card {n k : ℕ} (hk : k ≤ n) : (high k : Finset (Fin n)).card=k := by
  let e : Fin k ↪ Fin n := {
    toFun := fun v => ⟨n-k+v.val,by have := v.isLt;omega⟩
    inj' := by intro a b he; apply Fin.ext; have h := congrArg Fin.val he; change n-k+a.val=n-k+b.val at h;omega}
  have he : (high k : Finset (Fin n)) = Finset.univ.map e := by
    ext v
    rw [mem_high,Finset.mem_map]
    constructor
    · intro h; exact ⟨⟨v.val-(n-k),by have := v.isLt;omega⟩,Finset.mem_univ _,Fin.ext (by change n-k+(v.val-(n-k))=v.val;omega)⟩
    · rintro ⟨i,_,rfl⟩; change n-k ≤ n-k+i.val; omega
  rw [he,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem low_high_disjoint {n k : ℕ} (hk : 2*k ≤ n) : Disjoint (low k : Finset (Fin n)) (high k) := by
  rw [Finset.disjoint_left]
  intro v hv hw
  rw [mem_low] at hv
  rw [mem_high] at hw
  omega

end
end VerkamaOptimal
