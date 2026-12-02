module

public import GridCyclic
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Nat.Basic

@[expose] public section
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
namespace GridCayley.Check
abbrev P := ℕ×ℕ
abbrev Lab := P×ℕ
def order : List P := [(2,2),(1,2),(2,1),(2,3),(3,2),(0,2),(1,1),(1,3),(2,0),(2,4),(3,1),(3,3),(4,2),(0,1),(0,3),(1,0),(1,4),(3,0),(3,4),(4,1),(4,3),(0,0),(0,4),(4,0),(4,4)]
def adj (p q:P) : Bool := decide ((p.1+1=q.1 ∧ p.2=q.2) ∨ (q.1+1=p.1 ∧ p.2=q.2) ∨ (p.1=q.1 ∧ p.2+1=q.2) ∨ (p.1=q.1 ∧ q.2+1=p.2))
def allowed (a b d:ℕ) : Bool := decide (d=17 ∨ d=a ∨ d=34-a ∨ d=b ∨ d=34-b)
def ok (a b:ℕ) (p q:Lab) : Bool :=
 (p.2 != q.2) && (adj p.1 q.1 == allowed a b ((p.2+34-q.2)%34))
def candidates (a b:ℕ) (xs:List Lab) (p:P) : List ℕ :=
 match xs.find? (fun z=>adj p z.1) with
 | none => List.range 34
 | some z => [17,a,34-a,b,34-b].map (fun d=>(z.2+d)%34)

theorem candidates_complete (a b:ℕ) (xs:List Lab) (p:P) (l:ℕ)
 (hl:l<34) (hxs:∀z∈xs,z.2<34) (hok:∀z∈xs,ok a b (p,l) z=true) :
 l∈candidates a b xs p := by
 unfold candidates
 split
 · exact List.mem_range.mpr hl
 · rename_i z hz
   have hm := List.mem_of_find?_eq_some hz
   have hAdj := List.find?_some hz
   have ha := hok z hm
   have hB := hxs z hm
   unfold ok at ha
   simp only [Bool.and_eq_true,Prod.fst,Prod.snd] at ha
   have H : allowed a b ((l+34-z.2)%34)=true := by
     have H' := ha.2
     rw [hAdj] at H'
     simpa using H'
   have hD : ((l+34-z.2)%34)∈[17,a,34-a,b,34-b] := by
     simpa [allowed] using H
   apply List.mem_map.mpr
   exact ⟨(l+34-z.2)%34,hD,by omega⟩
def search (a b:ℕ) (xs:List Lab) : List P → Bool
 | [] => true
 | p::ps => (candidates a b xs p).any (fun l => xs.all (fun z=>ok a b (p,l) z) && search a b ((p,l)::xs) ps)

theorem search_complete (a b:ℕ) (xs:List Lab) (ps:List P) (f:P→ℕ)
 (hval:∀ p∈ps, f p<34)
 (hxs:∀z∈xs,z.2<34)
 (hcross:∀ p∈ps,∀ z∈xs,ok a b (p,f p) z=true)
 (hpair:(ps.map (fun p=>(p,f p))).Pairwise (fun p q => ok a b q p=true)) :
 search a b xs ps=true := by
 induction ps generalizing xs with
 | nil => rfl
 | cons p ps ih =>
   simp only [search,List.any_eq_true]
   refine ⟨f p,candidates_complete a b xs p (f p) (hval p (by simp)) hxs (hcross p (by simp)),?_⟩
   rw [Bool.and_eq_true]
   constructor
   · exact List.all_eq_true.mpr (hcross p (by simp))
   · apply ih ((p,f p)::xs)
     · exact fun q hq => hval q (by simp [hq])
     · intro z hz
       simp only [List.mem_cons] at hz
       rcases hz with rfl|hz
       · exact hval p (by simp)
       · exact hxs z hz
     · intro q hq z hz
       simp only [List.mem_cons] at hz
       rcases hz with rfl|hz
       · have H := List.pairwise_cons.mp (show ((p,f p)::ps.map (fun q=>(q,f q))).Pairwise (fun p q=>ok a b q p=true) from hpair)
         exact H.1 _ (List.mem_map.mpr ⟨q,hq,rfl⟩)
       · exact hcross q (by simp [hq]) z hz
     · exact (List.pairwise_cons.mp (show ((p,f p)::ps.map (fun q=>(q,f q))).Pairwise _ from hpair)).2

def run (a b:ℕ) : Bool := search a b [((2,2),0)] order.tail

theorem order_good : ∀ p∈order.tail, p.1<5 ∧ p.2<5 ∧ p≠(2,2) := by
 intro p hp
 simp [order] at hp
 rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst p <;> decide

theorem order_nodup : order.tail.Nodup := by decide

def intPoint (p:P) : Point := (p.1,p.2)

theorem intPoint_mem {p:P} (hp:p.1<5 ∧ p.2<5) : intPoint p∈grid 5 := by
 rw [mem_grid]; unfold intPoint; simp; omega

theorem adj_equiv (p q:P) : adj p q=true ↔ Adj (intPoint p) (intPoint q) := by
 simp [adj,Adj,intPoint]
 omega

theorem val_diff (x y:ZMod 34) :
 (x-y).val=(x.val+34-y.val)%34 := by
 have hy := ZMod.val_lt y
 have h : ((x.val+34-y.val:ℕ):ZMod 34)=x-y := by
   rw [Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
   rw [ZMod.natCast_self,add_zero]
 rw [←ZMod.val_natCast 34, h]

section Bridge
attribute [local irreducible] search run

theorem no_embedding_from_all_runs (hRuns:∀ a b : Fin 17, 0<a.val → a.val<b.val → run a.val b.val=false)
 {S:Finset (ZMod 34)} {f:Point→ZMod 34} (E:Embeds 5 S f) (hd:S.card=5) : False := by
 obtain ⟨a,b,ha,hab,hb,hS⟩ := classify_S S hd E.zero E.sym
 let g : P→ZMod 34 := fun p=>f (intPoint p)-f (intPoint (2,2))
 let l : P→ℕ := fun p=>(g p).val
 have hval : ∀ p:P,l p<34 := fun p=>ZMod.val_lt (g p)
 have hcenter : l (2,2)=0 := by simp [l,g]
 have hok : ∀ p q:P, p.1<5 ∧ p.2<5 → q.1<5 ∧ q.2<5 → p≠q →
   ok a b (p,l p) (q,l q)=true := by
   intro p q hp hq hpq
   have hp' := intPoint_mem hp
   have hq' := intPoint_mem hq
   have hdif : g p-g q=f (intPoint p)-f (intPoint q) := by unfold g; abel
   have hneq : l p≠l q := by
     intro h
     have hg : g p=g q := ZMod.val_injective 34 h
     have hf : f (intPoint p)=f (intPoint q) := sub_left_inj.mp hg
     have he := E.inj hp' hq' hf
     apply hpq
     apply Prod.ext
     · have H : (p.1:ℤ)=(q.1:ℤ) := congrArg Prod.fst he
       exact_mod_cast H
     · have H : (p.2:ℤ)=(q.2:ℤ) := congrArg Prod.snd he
       exact_mod_cast H
   have hAdj : adj p q=true ↔ allowed a b ((l p+34-l q)%34)=true := by
     rw [adj_equiv]
     have hE := E.adj (intPoint q) hq' (intPoint p) hp'
     have hequiv := (hS (f (intPoint p)-f (intPoint q)))
     rw [←hdif,val_diff] at hequiv
     have hx : Adj (intPoint p) (intPoint q) ↔ Adj (intPoint q) (intPoint p) :=
       ⟨adj_symm,adj_symm⟩
     rw [hx,←hE,←hdif,hequiv]
     simp [allowed,l]
   have hBool : adj p q=allowed a b ((l p+34-l q)%34) := Bool.eq_iff_iff.mpr hAdj
   simp [ok,hneq,hBool]
 have hcross : ∀ p∈order.tail,∀ z∈[((2,2),0)],ok a b (p,l p) z=true := by
   intro p hp z hz
   simp at hz; subst z
   have hh := order_good p hp
   simpa only [hcenter] using hok p (2,2) ⟨hh.1,hh.2.1⟩ (by decide) hh.2.2
 have hpair : (order.tail.map (fun p=>(p,l p))).Pairwise (fun p q=>ok a b q p=true) := by
   rw [List.pairwise_map]
   apply List.Pairwise.imp_of_mem _ (List.nodup_iff_pairwise_ne.mp order_nodup)
   intro p q hp hq hne
   have hh := order_good p hp
   have hh' := order_good q hq
   exact hok q p ⟨hh'.1,hh'.2.1⟩ ⟨hh.1,hh.2.1⟩ hne.symm
 have hs : run a b=true := by
   unfold run
   exact search_complete a b [((2,2),0)] order.tail l (fun p _=>hval p) (by simp) hcross hpair
 have hn : run a b=false := hRuns ⟨a,by omega⟩ ⟨b,hb⟩ ha hab
 rw [hs] at hn
 contradiction

end Bridge
end GridCayley.Check

