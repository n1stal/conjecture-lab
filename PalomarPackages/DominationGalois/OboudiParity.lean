module

public import OboudiGraph
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace Oboudi
open Finset Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem card_even_of_pairing {A:Type*} [DecidableEq A] (s:Finset A) (g:A→A) :
 (∀ x∈s,g x∈s) → (∀ x∈s,g (g x)=x) → (∀ x∈s,g x≠x) → s.card%2=0 := by
 induction s using Finset.strongInductionOn with
 | _ s ih =>
   intro hm hi hn
   by_cases h0:s=∅
   · simp [h0]
   obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr h0
   let y:=g x
   have hy:y∈s:=hm x hx
   have hyx:y≠x:=hn x hx
   have hy' : y∈s.erase x := mem_erase.mpr ⟨hyx,hy⟩
   let t:=(s.erase x).erase y
   have hts : t⊂s := (erase_ssubset hy').trans (erase_ssubset hx)
   have hc : t.card=s.card-2 := by
     dsimp [t]
     rw [card_erase_of_mem hy',card_erase_of_mem hx]
     omega
   have hsz : 2≤s.card := Finset.one_lt_card.mpr ⟨x,hx,y,hy,hyx.symm⟩
   have hs : t⊆s := hts.subset
   have htm : ∀ z∈t,g z∈t := by
     intro z hz
     have hzs := hs hz
     have hnzy : z≠y := (mem_erase.mp hz).1
     have hnzx : z≠x := (mem_erase.mp (mem_erase.mp hz).2).1
     refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,hm z hzs⟩⟩
     · intro he
       have hh := congrArg g he
       rw [hi z hzs,show g y=x from hi x hx] at hh
       contradiction
     · intro he
       have hh := congrArg g he
       rw [hi z hzs] at hh
       exact hnzy hh
   have hh := ih t hts htm (fun z hz=>hi z (hs hz)) (fun z hz=>hn z (hs hz))
   omega

def undominated (S:Finset V) : Finset V :=
 Finset.univ.filter (fun v=>v∉S ∧ ∀ w∈S, ¬G.Adj v w)

theorem undominated_empty {S:Finset V} : undominated G S=∅ ↔ Dom G S := by
 constructor
 · intro he v
   by_cases hv:v∈S
   · exact Or.inl hv
   · right
     by_contra hh
     push Not at hh
     have h : v∈undominated G S := mem_filter.mpr ⟨mem_univ v,hv,hh⟩
     rw [he] at h
     exact Finset.notMem_empty _ h
 · intro h
   apply Finset.eq_empty_iff_forall_notMem.mpr
   intro v hv
   have H := (mem_filter.mp hv).2
   rcases h v with hv|⟨w,hw,ha⟩
   · exact H.1 hv
   · exact H.2 w hw ha

def pairs : Finset (Finset V×Finset V) :=
 (Finset.univ.powerset.product (Finset.univ.powerset)).filter
   (fun p=>p.2⊆undominated G p.1)

theorem mem_pairs {p:Finset V×Finset V} : p∈pairs G ↔ p.2⊆undominated G p.1 := by
 simp [pairs]

theorem pair_swap {p:Finset V×Finset V} (hp:p∈pairs G) : (p.2,p.1)∈pairs G := by
 rw [mem_pairs] at hp ⊢
 intro v hv
 apply mem_filter.mpr
 refine ⟨mem_univ v,?_,?_⟩
 · intro h
   exact (mem_filter.mp (hp h)).2.1 hv
 · intro w hw h
   exact (mem_filter.mp (hp hw)).2.2 v hv (G.adj_symm h)

theorem pairs_diagonal {p:Finset V×Finset V} (hp:p∈pairs G) (he:p.1=p.2) :
 p=(∅,∅) := by
 have h:=(mem_pairs G).mp hp
 have hb : p.2=∅ := by
   apply Finset.eq_empty_iff_forall_notMem.mpr
   intro x hx
   exact (mem_filter.mp (h hx)).2.1 (he.symm ▸ hx)
 exact Prod.ext (he.trans hb) hb

theorem pairs_odd : (pairs G).card%2=1 := by
 let p0 : Finset V×Finset V := (∅,∅)
 have h0:p0∈pairs G := (mem_pairs G).mpr (by simp [p0])
 let t := (pairs G).erase p0
 let swap : Finset V×Finset V → Finset V×Finset V := fun p=>(p.2,p.1)
 have hm:∀ p∈t,swap p∈t := by
   intro p hp
   have h := mem_erase.mp hp
   apply mem_erase.mpr
   refine ⟨?_,pair_swap G h.2⟩
   intro he
   have h' := congrArg swap he
   exact h.1 (by simpa [swap,p0] using h')
 have hi:∀ p∈t,swap (swap p)=p := by intro p hp; cases p; rfl
 have hf:∀ p∈t,swap p≠p := by
   intro p hp he
   have h := mem_erase.mp hp
   have hh : p.1=p.2 := (congrArg Prod.fst he).symm
   exact h.1 (pairs_diagonal G h.2 hh)
 have h := card_even_of_pairing t swap hm hi hf
 have hh : t.card=(pairs G).card-1 := card_erase_of_mem h0
 have hpos := Finset.card_pos.mpr ⟨p0,h0⟩
 omega

theorem pair_fiber (S:Finset V) :
 ((pairs G).filter (fun p=>p.1=S)).card=2^(undominated G S).card := by
 have h : (undominated G S).powerset.image (fun T=>(S,T))=
   (pairs G).filter (fun p=>p.1=S) := by
   ext p
   obtain ⟨A,B⟩:=p
   simp only [mem_image,mem_powerset,mem_filter,mem_pairs,Prod.mk.injEq,Prod.fst,Prod.snd]
   constructor
   · rintro ⟨T,hT,rfl,rfl⟩
     exact ⟨hT,rfl⟩
   · rintro ⟨h,rfl⟩
     exact ⟨B,h,rfl,rfl⟩
 rw [←h,Finset.card_image_of_injective _ (by intro a b h; exact congrArg Prod.snd h),card_powerset]

theorem domSets_cast_odd : ((domSets G).card:ZMod 2)=1 := by
 have hcount := Finset.card_eq_sum_card_fiberwise (s:=pairs G)
   (t:=Finset.univ.powerset) (f:=Prod.fst) (by intro p hp; simp)
 have h : ((pairs G).card:ZMod 2)=∑ S∈(Finset.univ:Finset V).powerset,
   ((2:ZMod 2)^((undominated G S).card)) := by
   rw [hcount,Nat.cast_sum]
   apply Finset.sum_congr rfl
   intro S hS
   rw [pair_fiber,Nat.cast_pow]
   norm_num
 have hpow : ∀ S:Finset V, (2:ZMod 2)^((undominated G S).card)=(if Dom G S then 1 else 0) := by
   intro S
   have h2 : (2:ZMod 2)=0 := by decide
   by_cases hD:Dom G S
   · rw [(undominated_empty G).mpr hD]
     simp [hD]
   · have hne : undominated G S≠∅ := by intro he; exact hD ((undominated_empty G).mp he)
     have hpos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
     simp [hD,h2,zero_pow (by omega : (undominated G S).card≠0)]
 have hsum : ((pairs G).card:ZMod 2)=((domSets G).card:ZMod 2) := by
   rw [h]
   simp_rw [hpow]
   simp [domSets,Finset.sum_boole]
 rw [←hsum]
 change ((pairs G).card:ZMod 2)=((1:ℕ):ZMod 2)
 rw [ZMod.natCast_eq_natCast_iff]
 exact pairs_odd G

theorem D_eval_neg_one_cast : (((D G).eval (-1:ℤ):ℤ):ZMod 2)=1 := by
 have hneg : ((-1:ℤ):ZMod 2)=1 := by decide
 calc
   _ = ∑ S∈domSets G, (1:ZMod 2) := by
     simp [D,Polynomial.eval_finsetSum,Int.cast_sum,hneg]
   _ = ((domSets G).card:ZMod 2) := by simp
   _ = 1 := domSets_cast_odd G

theorem D_eval_neg_one_ne_zero : (D G).eval (-1)≠0 := by
 intro he
 have h := D_eval_neg_one_cast G
 rw [he,Int.cast_zero] at h
 exact zero_ne_one h
end Oboudi
#print axioms Oboudi.D_eval_neg_one_ne_zero
