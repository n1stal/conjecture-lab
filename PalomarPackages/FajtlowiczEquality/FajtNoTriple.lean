module
public import FajtSwapCount
@[expose] public section
namespace Fajtlowicz
open scoped BigOperators
variable {V:Type*} [Fintype V] [DecidableEq V]
variable {G:SimpleGraph V} [DecidableRel G.Adj] {U:Finset V}

theorem uniform_anchor_subset_false (hT:Tight G) (hU:MaxInd G U)
    (R:Finset V) (hR:R⊆U) (hcard:3≤R.card) (s:ℕ)
    (hs:0<s) (hlow:omega G≤2*s)
    (hsize:∀u∈R,∀v∈R,u≠v→(sharedClass G U u v).card=s) :
    False := by
  classical
  let X : R→R→Finset V := fun i j=>sharedClass G U i.val j.val
  let T : R→V→Finset V := fun i a=>sharedType G U i.val a
  let C : R→Finset V := fun i=>privateClass G U i.val
  let e : R ↪ U := ⟨fun i=>⟨i.val,hR i.property⟩,fun i j h=>Subtype.ext (congrArg (fun x:U=>x.val) h)⟩
  have H := tight_anchor_facts hT hU
  have h : TypeConditions X T C Subtype.val s (omega G) := by
    constructor
    · intro i j
      exact shared_symm (G:=G) (U:=U) _ _
    · intro i j hij
      exact hsize i.val i.property j.val j.property (fun e=>hij (Subtype.ext e))
    · exact hs
    · exact hlow
    · intro i
      exact private_anchor hU.1 (hR i.property)
    · intro i
      exact H.private_size i.val (hR i.property)
    · intro i j a hij ha
      exact type_fits hU (fun e=>hij (Subtype.ext e)) ha
    · intro i j a hij ha
      have h := pair_non_split_card hT hU (hR i.property) (hR j.property) (fun e=>hij (Subtype.ext e)) ha
      change (sharedType G U i.val a).card+(sharedType G U j.val a).card≤omega G
      omega
    · intro i A
      have hsub : ((Finset.univ.erase i).map e)⊆Finset.univ.erase (e i) := by
        intro j hj
        obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp hj
        exact Finset.mem_erase.mpr ⟨fun he=>(Finset.mem_erase.mp hk).1 (e.injective he),
          Finset.mem_univ _⟩
      have hcap := actual_type_capacity hT hU (e i) A
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f:=fun j=>typeCount (anchorShared G U) (anchorType G U) (e i) j A)
        hsub (fun _ _ _=>Nat.zero_le _)
      rw [Finset.sum_map] at hle
      exact hle.trans hcap
    · intro i j k a hij hik hjk ha
      have hij':i.val≠j.val := fun h=>hij (Subtype.ext h)
      have hik':i.val≠k.val := fun h=>hik (Subtype.ext h)
      have hjk':j.val≠k.val := fun h=>hjk (Subtype.ext h)
      have hc := swap_count hT hU (hR i.property) (hR j.property) (hR k.property) hij' hik' hjk' ha
      have hA : adjCount G a (sharedClass G U i.val k.val)=typeCount X T i k (T i a) := by
        unfold adjCount typeCount
        congr 1
        ext b
        simp only [X,T,Finset.mem_filter]
        constructor
        · rintro ⟨hb,hab⟩
          exact ⟨hb,(type_cross_iff hT hU (hR i.property) (hR j.property) (hR k.property)
            hij' hik' hjk' ha hb).mp hab |>.symm⟩
        · rintro ⟨hb,he⟩
          exact ⟨hb,(type_cross_iff hT hU (hR i.property) (hR j.property) (hR k.property)
            hij' hik' hjk' ha hb).mpr he.symm⟩
      have ha' : a∈sharedClass G U j.val i.val := shared_symm (G:=G) (U:=U) _ _ ▸ ha
      have hB : adjCount G a (sharedClass G U j.val k.val)=typeCount X T j k (T j a) := by
        unfold adjCount typeCount
        congr 1
        ext b
        simp only [X,T,Finset.mem_filter]
        constructor
        · rintro ⟨hb,hab⟩
          exact ⟨hb,(type_cross_iff hT hU (hR j.property) (hR i.property) (hR k.property)
            hij'.symm hjk' hik' ha' hb).mp hab |>.symm⟩
        · rintro ⟨hb,he⟩
          exact ⟨hb,(type_cross_iff hT hU (hR j.property) (hR i.property) (hR k.property)
            hij'.symm hjk' hik' ha' hb).mpr he.symm⟩
      rw [hA,hB,hsize j.val j.property k.val k.property hjk'] at hc
      exact hc
    · intro i j k a b hij hik hjk ha hb he
      exact type_cross_disjoint hT hU (hR i.property) (hR j.property) (hR k.property)
        (fun h=>hij (Subtype.ext h)) (fun h=>hik (Subtype.ext h)) (fun h=>hjk (Subtype.ext h)) ha hb he
  exact type_conditions_impossible h (by simpa using hcard)

theorem no_two_positive_incident (hT:Tight G) (hU:MaxInd G U)
    {u v w:V} (hu:u∈U) (hv:v∈U) (hw:w∈U)
    (huv:u≠v) (huw:u≠w) (hvw:v≠w)
    (h1:(sharedClass G U u v).Nonempty) (h2:(sharedClass G U u w).Nonempty) :
    False := by
  let R:Finset V:={u,v,w}
  let s:ℕ:=(sharedClass G U u v).card
  have hs : 0<s := Finset.card_pos.mpr h1
  have h1b := balanced_pair_size hT hU hu hv hw huv huw hvw h1
  have h2b := balanced_pair_size hT hU hu hw hv huw huv hvw.symm h2
  rw [shared_symm (G:=G) (U:=U) w v] at h2b
  have hb : (sharedClass G U u w).card=s := h1b.trans h2b.symm
  have hc : (sharedClass G U v w).card=s := h2b.symm
  have hR : R⊆U := by
    intro a ha
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  have hcard : 3≤R.card := by simp [R,huv,huw,hvw]
  apply uniform_anchor_subset_false hT hU R hR hcard s hs
    (positive_pair_large hT hU hu hv huv h1)
  intro i hi j hj hij
  simp only [R,Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl
  all_goals first | exact False.elim (hij rfl) | exact rfl | exact hb | exact hc |
    rw [shared_symm (G:=G) (U:=U)]
  all_goals first | exact hb | exact hc

#print axioms no_two_positive_incident
end Fajtlowicz
