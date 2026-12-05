/- Actual near-full avoiding family
   structure and private outlier bound. -/
module
public import NearMaxAdapters
public import CenteredAPModels

@[expose] public section
namespace Erdos272Eventual
open scoped Classical
open Finset Erdos272Prior

/-- Pair intersections of two sufficiently full avoiders are actual intervals. -/
theorem dense_pair_inter_isInterval {n s : ℕ} {F : Finset (Finset ℕ)} {B T : Finset ℕ}
    (hF : Erdos272.IsArithInterSet n F) (hB : B∈F) (hT : T∈F) (hne : B≠T)
    (hBsize : n≤B.card+s) (hTsize : n≤T.card+s) (hsmall : 4*s+2<n) :
    IsInterval (B∩T) := by
  have hBsub := Finset.mem_powerset.mp (hF.1 hB)
  have hTsub := Finset.mem_powerset.mp (hF.1 hT)
  have hunion := Finset.card_le_card (Finset.union_subset hBsub hTsub)
  have hn : (Icc 1 n).card=n := by simp
  rw [hn] at hunion
  have hsum := Finset.card_union_add_card_inter B T
  have hI : n≤(B∩T).card+2*s := by omega
  obtain ⟨k,hk,hAP⟩ := hF.2 hB hT hne
  by_contra hno
  have hhalf := noninterval_progression_card_le_half
    (Finset.inter_subset_left.trans hBsub) ⟨k,hAP⟩ hno
  have hIR : (n:ℝ)≤((B∩T).card:ℝ)+2*(s:ℝ) := by exact_mod_cast hI
  have hsmallR : 4*(s:ℝ)+2<n := by exact_mod_cast hsmall
  linarith only [hhalf,hIR,hsmallR]

/-- A large interval contained in [n] contains the whole central block. -/
lemma central_block_of_large_interval {n t : ℕ} {S : Finset ℕ}
    (hsub : S⊆Icc 1 n) (hinterval : IsInterval S)
    (hsize : n≤S.card+t) (ht : 2*t<n) : Icc (t+1) (n-t)⊆S := by
  obtain ⟨a,b,rfl⟩ := hinterval
  have hab : a≤b := by
    by_contra hn
    have hnil : Icc a b=∅ := Finset.Icc_eq_empty (by omega)
    rw [hnil,Finset.card_empty] at hsize
    omega
  have haI := Finset.mem_Icc.mp (hsub (Finset.mem_Icc.mpr ⟨le_rfl,hab⟩))
  have hbI := Finset.mem_Icc.mp (hsub (Finset.mem_Icc.mpr ⟨hab,le_rfl⟩))
  have hcard : (Icc a b).card=b+1-a := Nat.card_Icc a b
  rw [hcard] at hsize
  intro x hx
  have hxI := Finset.mem_Icc.mp hx
  exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

/-- Discrete convexity of a finite nonempty set implies it is an interval. -/
lemma isInterval_of_order_convex {S : Finset ℕ} (hne : S.Nonempty)
    (hconv : ∀ a∈S,∀ b∈S,∀ x : ℕ,a≤x → x≤b → x∈S) : IsInterval S := by
  refine ⟨S.min' hne,S.max' hne,?_⟩
  ext x
  constructor
  · intro hx
    exact Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx,Finset.le_max' S x hx⟩
  · intro hx
    exact hconv _ (Finset.min'_mem S hne) _ (Finset.max'_mem S hne) x
      (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2

/-- Exact actual common core of a dense avoiding subfamily. -/
noncomputable def commonCore (n : ℕ) (A : Finset (Finset ℕ)) : Finset ℕ := by
  classical
  exact (Icc 1 n).filter (fun x=>∀ S∈A,x∈S)

lemma commonCore_mem {n : ℕ} {A : Finset (Finset ℕ)} {x : ℕ} :
    x∈commonCore n A ↔ x∈Icc 1 n ∧ ∀ S∈A,x∈S := by
  classical
  unfold commonCore
  exact Finset.mem_filter

lemma commonCore_sub_member {n : ℕ} {A : Finset (Finset ℕ)} {S : Finset ℕ}
    (hS : S∈A) : commonCore n A⊆S := by
  intro x hx
  exact (commonCore_mem.mp hx).2 S hS

lemma another_member_of_two {α : Type*} [DecidableEq α] {A : Finset α} {S : α}
    (hA : 2≤A.card) (hS : S∈A) : ∃ T∈A,T≠S := by
  have hpos : 0<(A.erase S).card := by rw [Finset.card_erase_of_mem hS]; omega
  obtain ⟨T,hT⟩ := Finset.card_pos.mp hpos
  exact ⟨T,(Finset.mem_erase.mp hT).2,(Finset.mem_erase.mp hT).1⟩

theorem dense_commonCore_interval {n s : ℕ} {A : Finset (Finset ℕ)}
    (hA : Erdos272.IsArithInterSet n A) (hcard : 2≤A.card)
    (hdense : ∀ S∈A,n≤S.card+s) (hsmall : 4*s+2<n) :
    Icc (2*s+1) (n-2*s)⊆commonCore n A ∧ IsInterval (commonCore n A) := by
  classical
  have hpair : ∀ S∈A,∀ T∈A,S≠T → IsInterval (S∩T) := by
    intro S hS T hT hne
    exact dense_pair_inter_isInterval hA hS hT hne (hdense S hS) (hdense T hT) hsmall
  have hcentral : Icc (2*s+1) (n-2*s)⊆commonCore n A := by
    intro x hx
    apply commonCore_mem.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hx; omega,
      by have := Finset.mem_Icc.mp hx; omega⟩,?_⟩
    intro S hS
    obtain ⟨T,hT,hne⟩ := another_member_of_two hcard hS
    have hSsub := Finset.mem_powerset.mp (hA.1 hS)
    have hTsub := Finset.mem_powerset.mp (hA.1 hT)
    have hunion := Finset.card_le_card (Finset.union_subset hSsub hTsub)
    have hn : (Icc 1 n).card=n := by simp
    rw [hn] at hunion
    have hparts := Finset.card_union_add_card_inter S T
    have hsize : n≤(S∩T).card+2*s := by
      have h1 := hdense S hS;have h2 := hdense T hT;omega
    have hsub := central_block_of_large_interval (Finset.inter_subset_left.trans hSsub)
      (hpair S hS T hT hne.symm) hsize (by omega)
    exact (Finset.mem_inter.mp (hsub hx)).1
  have hne : (commonCore n A).Nonempty := by
    exact ⟨2*s+1,hcentral (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)⟩
  refine ⟨hcentral,isInterval_of_order_convex hne ?_⟩
  intro a ha b hb x hax hxb
  obtain ⟨haI,haAll⟩ := commonCore_mem.mp ha
  obtain ⟨hbI,hbAll⟩ := commonCore_mem.mp hb
  apply commonCore_mem.mpr
  refine ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp haI).1.trans hax,
    hxb.trans (Finset.mem_Icc.mp hbI).2⟩,?_⟩
  intro S hS
  obtain ⟨T,hT,hneST⟩ := another_member_of_two hcard hS
  obtain ⟨u,v,hrep⟩ := hpair S hS T hT hneST.symm
  have haST : a∈S∩T := Finset.mem_inter.mpr ⟨haAll S hS,haAll T hT⟩
  have hbST : b∈S∩T := Finset.mem_inter.mpr ⟨hbAll S hS,hbAll T hT⟩
  rw [hrep] at haST hbST
  have hxST : x∈S∩T := by
    rw [hrep]
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp haST).1.trans hax,
      hxb.trans (Finset.mem_Icc.mp hbST).2⟩
  exact (Finset.mem_inter.mp hxST).1

/-- If every pair intersection is an interval and there is a common point,
    each noninterval member has a point private among the family. -/
theorem noninterval_has_private_point {A : Finset (Finset ℕ)} {B : Finset ℕ} {p : ℕ}
    (hB : B∈A) (hp : ∀ S∈A,p∈S)
    (hpair : ∀ S∈A,∀ T∈A,S≠T → IsInterval (S∩T))
    (hno : ¬IsInterval B) : ∃ x∈B,∀ T∈A,T≠B → x∉T := by
  classical
  by_contra hnone
  push_neg at hnone
  apply hno
  apply isInterval_of_order_convex ⟨p,hp B hB⟩
  intro a ha b hb x hax hxb
  by_cases hx : x≤p
  · obtain ⟨T,hT,hne,hshared⟩ := hnone a ha
    obtain ⟨u,v,hrep⟩ := hpair B hB T hT hne.symm
    have haI : a∈B∩T := Finset.mem_inter.mpr ⟨ha,hshared⟩
    have hpI : p∈B∩T := Finset.mem_inter.mpr ⟨hp B hB,hp T hT⟩
    rw [hrep] at haI hpI
    have hxI : x∈B∩T := by
      rw [hrep]
      exact Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp haI).1.trans hax,hx.trans (Finset.mem_Icc.mp hpI).2⟩
    exact (Finset.mem_inter.mp hxI).1
  · obtain ⟨T,hT,hne,hshared⟩ := hnone b hb
    obtain ⟨u,v,hrep⟩ := hpair B hB T hT hne.symm
    have hbI : b∈B∩T := Finset.mem_inter.mpr ⟨hb,hshared⟩
    have hpI : p∈B∩T := Finset.mem_inter.mpr ⟨hp B hB,hp T hT⟩
    rw [hrep] at hbI hpI
    have hxI : x∈B∩T := by
      rw [hrep]
      exact Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hpI).1.trans (by omega),hxb.trans (Finset.mem_Icc.mp hbI).2⟩
    exact (Finset.mem_inter.mp hxI).1

/-- Noninterval dense avoiders consume distinct points outside their common core. -/
theorem noninterval_avoiders_card_le_outside {n : ℕ} {A : Finset (Finset ℕ)}
    (hA : Erdos272.IsArithInterSet n A) (hcard : 2≤A.card)
    (hcore : (commonCore n A).Nonempty)
    (hpair : ∀ S∈A,∀ T∈A,S≠T → IsInterval (S∩T)) :
    (A.filter (fun S=>¬IsInterval S)).card≤n-(commonCore n A).card := by
  classical
  obtain ⟨p,hp⟩ := hcore
  let D := A.filter (fun S=>¬IsInterval S)
  have hex : ∀ S : {S // S∈D},∃ x∈S.val,∀ T∈A,T≠S.val → x∉T := by
    intro S
    exact noninterval_has_private_point (Finset.mem_filter.mp S.property).1
      (commonCore_mem.mp hp).2 hpair (Finset.mem_filter.mp S.property).2
  choose w hwMem hwPrivate using hex
  have hmaps : Set.MapsTo w (↑(Finset.univ : Finset {S // S∈D}) : Set _)
      (↑(Icc 1 n\commonCore n A) : Set ℕ) := by
    intro S hS
    have hSA := (Finset.mem_filter.mp S.property).1
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_powerset.mp (hA.1 hSA) (hwMem S),?_⟩
    intro hcore'
    obtain ⟨T,hT,hne⟩ := another_member_of_two hcard hSA
    exact hwPrivate S T hT hne ((commonCore_mem.mp hcore').2 T hT)
  have hinj : Function.Injective w := by
    intro S T heq
    apply Subtype.ext
    by_contra hne
    exact hwPrivate S T.val (Finset.mem_filter.mp T.property).1 (fun h=>hne h.symm)
      (heq.symm ▸ hwMem T)
  have hbound := Finset.card_le_card_of_injOn w hmaps hinj.injOn
  have hsub : commonCore n A⊆Icc 1 n := by intro x hx; exact (commonCore_mem.mp hx).1
  rw [Finset.card_sdiff_of_subset hsub] at hbound
  simpa only [D,Finset.card_univ,Fintype.card_coe,Nat.card_Icc,Nat.add_sub_cancel] using hbound

end Erdos272Eventual
