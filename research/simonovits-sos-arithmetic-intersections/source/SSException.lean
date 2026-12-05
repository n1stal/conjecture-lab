module
public import SSRegular

@[expose] public section
namespace SimonovitsSos
open Finset Erdos272Prior
open scoped Classical

abbrev Ticket := (ℕ × ℕ) × (Bool × Bool × Bool)

def ticketPool (g : ℕ) : Finset Ticket :=
  (g.divisors.product g.divisors).product (univ : Finset (Bool × Bool × Bool))

def Codes (S : Finset ℕ) (a b : ℕ) (t : Ticket) : Prop :=
  if t.2.1 then Reg S a b t.1.1 t.1.2 t.2.2.1 t.2.2.2 else
    IncompatibleTraceCode S a b t.1.1 t.1.2

theorem has_code {S : Finset ℕ} {a b : ℕ} (hC : ¬ IsProg S)
    (ha : a∈S) (hb : b∈S) (hab : a≠b) (hcov : AllTriplesCovered S a b) :
    ∃ t∈ticketPool (anchorDistance a b), Codes S a b t := by
  by_cases hT : IsProg (traceAt S a b)
  · obtain ⟨d,hd,e,he,u,v,hr⟩:=reg_exists hC ha hb hab hcov hT
    exact ⟨((d,e),true,u,v),mem_product.mpr ⟨mem_product.mpr ⟨hd,he⟩,mem_univ _⟩,by simpa [Codes] using hr⟩
  · obtain ⟨d,e,_,_,hd,he,hr⟩:=exists_incompatible_trace_code ha hab hcov hT
    have hg := (anchorDistance_pos hab).ne'
    exact ⟨((d,e),false,false,false),mem_product.mpr ⟨mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd,hg⟩,Nat.mem_divisors.mpr ⟨he,hg⟩⟩,mem_univ _⟩,
      by simpa [Codes] using hr⟩

theorem code_unique {n a b : ℕ} {G : Finset (Finset ℕ)} {S T : Finset ℕ}
    (hG : Erdos272.IsArithInterSet n G) (hS : S∈G) (hT : T∈G) (haS : a∈S) (haT : a∈T)
    {t : Ticket} (ht : t∈ticketPool (anchorDistance a b)) (hs : Codes S a b t) (ht' : Codes T a b t) :
    S=T := by
  obtain ⟨⟨d,e⟩,i,u,v⟩:=t
  cases i
  · simp [Codes] at hs ht'
    exact (trace_code_private hG hS hT hs ht'.1 ht'.2.1).symm
  · simp [Codes] at hs ht'
    have hmem := (mem_product.mp (mem_product.mp ht).1).2
    exact reg_unique hG hS hT haS haT (Nat.pos_of_mem_divisors hmem) hs ht'

theorem crooked_core_count {n a b : ℕ} {G : Finset (Finset ℕ)}
    (hG : Erdos272.IsArithInterSet n G) (hab : a≠b)
    (hroots : ∀ S∈G,a∈S ∧ b∈S) :
    (G.filter (fun S=> ¬IsProg (core G a b S))).card ≤
      8*(anchorDistance a b).divisors.card^2 := by
  classical
  let B:=G.filter (fun S=> ¬IsProg (core G a b S))
  have hex : ∀ S∈B, ∃ t∈ticketPool (anchorDistance a b), Codes (core G a b S) a b t := by
    intro S hS
    obtain ⟨hSG,hC⟩:=mem_filter.mp hS
    exact has_code hC (mem_core_self_left (hroots S hSG).1) (mem_core_self_right (hroots S hSG).2)
      hab (core_triples hG hSG hroots)
  choose f hm hf using hex
  let f' (S : {S // S∈B}) := f S.1 S.2
  have hinj : Function.Injective f' := by
    intro S T he
    have hS := (mem_filter.mp S.property).1
    have hT := (mem_filter.mp T.property).1
    have hs := hf S.1 S.2
    have ht := hf T.1 T.2
    change f S.1 S.2=f T.1 T.2 at he
    rw [←he] at ht
    have heq:=code_unique (coreFamily_arith (a:=a) (b:=b) hG) (mem_image_of_mem _ hS)
      (mem_image_of_mem _ hT) (mem_core_self_left (hroots _ hS).1)
      (mem_core_self_left (hroots _ hT).1) (hm S.1 S.2) hs ht
    exact Subtype.ext (core_eq_of_crooked hG hS hT (mem_filter.mp S.2).2 heq)
  have hc:=Finset.card_le_card_of_injOn f'
    (fun S _ => hm S.1 S.2 : Set.MapsTo f' (univ : Finset {S // S∈B}) (ticketPool (anchorDistance a b)))
    hinj.injOn
  simpa [B,ticketPool,card_product,pow_two,Nat.mul_comm,Nat.mul_assoc] using hc

end SimonovitsSos
