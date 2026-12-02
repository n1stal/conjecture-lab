module

public import GridDegree
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
open Finset
namespace GridCayley
variable {Γ:Type*} [AddCommGroup Γ] [DecidableEq Γ] [Fintype Γ]
theorem cyclic34 (h : Fintype.card Γ=34) : Nonempty (Γ ≃+ ZMod 34) := by
 letI : Fact (Nat.Prime 2) := ⟨by decide⟩
 letI : Fact (Nat.Prime 17) := ⟨by decide⟩
 obtain ⟨x,hx⟩ := exists_prime_addOrderOf_dvd_card (G:=Γ) 2 (by rw [h]; decide)
 obtain ⟨y,hy⟩ := exists_prime_addOrderOf_dvd_card (G:=Γ) 17 (by rw [h]; decide)
 have hc : (addOrderOf x).Coprime (addOrderOf y) := by rw [hx,hy]; decide
 have hz := (AddCommute.all x y).addOrderOf_add_eq_mul_addOrderOf_of_coprime hc
 have hcyc : IsAddCyclic Γ := isAddCyclic_iff_exists_addOrderOf_eq_natCard.mpr
   ⟨x+y,by rw [hz,hx,hy,Nat.card_eq_fintype_card,h]⟩
 have he := (zmodAddCyclicAddEquiv hcyc).symm
 rw [Nat.card_eq_fintype_card,h] at he
 exact ⟨he⟩

theorem map_embedding {r:ℕ} {S:Finset Γ} {f:Point→Γ}
 {Δ:Type*} [AddCommGroup Δ] [DecidableEq Δ]
 (E:Embeds r S f) (e:Γ≃+Δ) : Embeds r (S.image e) (e∘f) := by
 constructor
 · intro x hx y hy he
   exact E.inj hx hy (e.injective he)
 · intro u hu v hv
   simp only [Function.comp_apply,←map_sub]
   rw [Finset.mem_image]
   exact ⟨fun ⟨w,hw,he⟩ => (E.adj _ hu _ hv).mp (e.injective he ▸ hw),
      fun ha => ⟨f v-f u,(E.adj _ hu _ hv).mpr ha,rfl⟩⟩
 · intro d hd
   obtain ⟨s,hs,rfl⟩ := mem_image.mp hd
   exact mem_image.mpr ⟨-s,E.sym _ hs,by simp⟩
 · intro h
   obtain ⟨s,hs,he⟩ := mem_image.mp h
   have hzero : s=0 := e.injective (by simpa using he)
   exact E.zero (hzero ▸ hs)

theorem negval34 (x:ZMod 34) (hx:x≠0) : (-x).val=34-x.val := by
 letI : NeZero x := ⟨hx⟩
 exact ZMod.val_neg_of_ne_zero x
theorem valpos34 (x:ZMod 34) (hx:x≠0) : 0<x.val := by
 by_contra h
 have he : x.val=0 := by omega
 have hh := ZMod.natCast_zmod_val x
 rw [he] at hh
 exact hx (by simpa using hh.symm)

def low (S:Finset (ZMod 34)) := S.filter (fun x=>x.val<17)
def high (S:Finset (ZMod 34)) := S.filter (fun x=>17<x.val)
def mid (S:Finset (ZMod 34)) := S.filter (fun x=>x.val=17)

theorem classify_S (S:Finset (ZMod 34)) (hS:S.card=5)
 (h0:0∉S) (hsym:∀ x∈S, -x∈S) :
 ∃ a b:ℕ, 0<a ∧ a<b ∧ b<17 ∧ ∀ x:ZMod 34,
   x∈S ↔ x.val=17 ∨ x.val=a ∨ x.val=34-a ∨ x.val=b ∨ x.val=34-b := by
 have hn : ∀ x∈S,x≠0 := fun x hx he => h0 (he ▸ hx)
 have hhigh : high S = (low S).image Neg.neg := by
   ext x
   constructor
   · intro hx
     have ⟨hxS,hxv⟩ := mem_filter.mp hx
     refine mem_image.mpr ⟨-x,mem_filter.mpr ⟨hsym _ hxS,?_⟩,neg_neg _⟩
     rw [negval34 x (hn _ hxS)]
     omega
   · intro hx
     obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
     have ⟨hyS,hyv⟩ := mem_filter.mp hy
     apply mem_filter.mpr
     refine ⟨hsym _ hyS,?_⟩
     rw [negval34 y (hn _ hyS)]
     omega
 have hcHigh : (high S).card=(low S).card := by
   rw [hhigh,Finset.card_image_of_injective _ neg_injective]
 have hmid : (mid S).card≤1 := by
   apply Finset.card_le_one.mpr
   intro x hx y hy
   have hxv := (mem_filter.mp hx).2
   have hyv := (mem_filter.mp hy).2
   have he : x.val=y.val := hxv.trans hyv.symm
   simpa only [ZMod.natCast_zmod_val] using congrArg (fun n:ℕ=>(n:ZMod 34)) he
 have hdis₁ : Disjoint (low S) (high S) := by
   rw [Finset.disjoint_left]
   intro x hx hy
   have ha := (mem_filter.mp hx).2
   have hb := (mem_filter.mp hy).2
   omega
 have hdis₂ : Disjoint (low S∪high S) (mid S) := by
   rw [Finset.disjoint_left]
   intro x hx hy
   have hm := (mem_filter.mp hy).2
   rcases mem_union.mp hx with hx|hx
   · have ha := (mem_filter.mp hx).2; omega
   · have ha := (mem_filter.mp hx).2; omega
 have hun : low S∪high S∪mid S=S := by
   ext x
   by_cases hx:x∈S <;> simp [low,high,mid,hx] <;> omega
 have hsum := congrArg Finset.card hun
 rw [Finset.card_union_of_disjoint hdis₂,Finset.card_union_of_disjoint hdis₁,hcHigh,hS] at hsum
 have hcLow : (low S).card=2 := by omega
 have hcMid : (mid S).card=1 := by omega
 obtain ⟨u,v,huv,hUV⟩ := Finset.card_eq_two.mp hcLow
 have hu : u∈low S := by rw [hUV]; simp
 have hv : v∈low S := by rw [hUV]; simp
 have huP := valpos34 u (hn _ (mem_filter.mp hu).1)
 have hvP := valpos34 v (hn _ (mem_filter.mp hv).1)
 have huB := (mem_filter.mp hu).2
 have hvB := (mem_filter.mp hv).2
 have huvV : u.val≠v.val := by
   intro he; apply huv
   simpa only [ZMod.natCast_zmod_val] using congrArg (fun n:ℕ=>(n:ZMod 34)) he
 have hm : ∀ x:ZMod 34, x∈mid S↔x.val=17 := by
   have hmNE : (mid S).Nonempty := Finset.card_pos.mp (by omega)
   obtain ⟨y,hy⟩ := hmNE
   intro x
   constructor
   · exact fun hx=>(mem_filter.mp hx).2
   · intro hx
     have he : x=y := by
       have he' : x.val=y.val := hx.trans (mem_filter.mp hy).2.symm
       simpa only [ZMod.natCast_zmod_val] using congrArg (fun n:ℕ=>(n:ZMod 34)) he'
     rwa [he]
 have huvAll : ∀ x:ZMod 34, x∈S ↔ x.val=17 ∨ x.val=u.val ∨ x.val=34-u.val ∨ x.val=v.val ∨ x.val=34-v.val := by
   intro x
   have hval_inj : Function.Injective (fun x:ZMod 34=>x.val) := by
     intro a b he
     simpa only [ZMod.natCast_zmod_val] using congrArg (fun n:ℕ=>(n:ZMod 34)) he
   have huneg := negval34 u (hn _ (mem_filter.mp hu).1)
   have hvneg := negval34 v (hn _ (mem_filter.mp hv).1)
   rw [←hun,hhigh,hUV]
   simp only [mem_union,Finset.image_insert,image_singleton,mem_insert,mem_singleton,hm]
   rw [←huneg,←hvneg]
   simp only [hval_inj.eq_iff]
   constructor <;> intro h <;> tauto
 by_cases h:u.val<v.val
 · exact ⟨u.val,v.val,huP,h,hvB,huvAll⟩
 · refine ⟨v.val,u.val,hvP,by omega,huB,?_⟩
   intro x; rw [huvAll]; tauto
end GridCayley
