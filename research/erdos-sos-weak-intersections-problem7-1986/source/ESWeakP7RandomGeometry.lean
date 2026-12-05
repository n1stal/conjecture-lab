module
public import ESWeakP7ProductsBounds

@[expose] public section
noncomputable section
namespace ErdosSos1986.P7
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

def localEdge {m:ℕ} (E:Finset (Vertex m)) : Prop :=
  ∀ u∈E,∀v∈E,level u≤level v→level v≤2*level u

/-- All actual unordered pairs eligible for this multiscale graph. -/
def edgeUniverse (m:ℕ) : Finset (Finset (Vertex m)) :=
  ((univ:Finset (Vertex m)).powersetCard 2).filter localEdge

/-- The sum rather than the maximum of the two endpoint probabilities:
both are within a factor of two, which is absorbed in our generous
finite constants. This simplifies exact weighted double counting. -/
def edgeProb {m:ℕ} (E:Finset (Vertex m)) : ℚ :=
  ∑ v∈E,slabProb (level v)

lemma slabProb_anti {a b:ℕ} (ha:firstLevel≤a) (hab:a≤b) : slabProb b≤slabProb a := by
  induction b,hab using Nat.le_induction with
  | base => rfl
  | succ b hle ih =>
    apply le_trans _ ih
    unfold slabProb
    rw [show 8*(b+1)=8*b+8 by ring,pow_add]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hb:1≤b:=by unfold firstLevel at ha;omega
    have hbn: (b:ℚ)+1≤256*b := by exact_mod_cast (show b+1≤256*b by omega)
    push_cast
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right hbn (show (0:ℚ)≤2^(8*b) by positivity)]

lemma slabProb_eighth {L:ℕ} (hL:firstLevel≤L) : slabProb L≤1/8 := by
  unfold slabProb
  apply (div_le_iff₀ (by positivity)).mpr
  have h1:L≤2^L := by
    have hpos:1≤L:=by unfold firstLevel at hL;omega
    calc
      L=L^1:=by simp
      _≤L^5:=Nat.pow_le_pow_right hpos (by decide)
      _≤_:=fifth_le_pow hL
  have hpow:8*2^L≤2^(8*L) := by
    calc
      _=2^(L+3):=by rw [pow_add];norm_num;ring
      _≤_:=Nat.pow_le_pow_right (by decide) (by unfold firstLevel at hL;omega)
  have hh:8*L≤2^(8*L):=(Nat.mul_le_mul_left 8 h1).trans hpow
  have hhq:(8:ℚ)*(L:ℚ)≤(2:ℚ)^(8*L):=by exact_mod_cast hh
  linarith

lemma edgeProb_range {m:ℕ} {E:Finset (Vertex m)} (hE:E∈edgeUniverse m) :
    0≤edgeProb E ∧ edgeProb E≤1/4 := by
  have hcard:E.card=2:=(mem_powersetCard.mp (mem_filter.mp hE).1).2
  unfold edgeProb
  constructor
  · exact sum_nonneg fun v hv=>(slabProb_pos (level_ge v)).le
  · calc
      _≤∑ v∈E,(1/8:ℚ):=sum_le_sum fun v hv=>slabProb_eighth (level_ge v)
      _=_:=by simp [hcard];norm_num

lemma slab_pairs_eligible {m L:ℕ} {U:Finset (Vertex m)} (hU:U⊆slab m L) :
    U.powersetCard 2⊆edgeUniverse m := by
  intro E hE
  have hEU:E⊆U:=(mem_powersetCard.mp hE).1
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,(mem_powersetCard.mp hE).2⟩,?_⟩
  intro u hu v hv _
  have h₁:=(mem_slab.mp (hU (hEU hu))).1
  have h₂:=(mem_slab.mp (hU (hEU hv))).2
  omega

lemma edgeProb_slab_le {m L:ℕ} (hL:firstLevel≤L) {U E:Finset (Vertex m)}
    (hU:U⊆slab m L) (hE:E∈U.powersetCard 2) : edgeProb E≤2*slabProb L := by
  have hEU:E⊆U:=(mem_powersetCard.mp hE).1
  have hc:E.card=2:=(mem_powersetCard.mp hE).2
  unfold edgeProb
  calc
    _≤∑ v∈E,slabProb L:=sum_le_sum fun v hv=>slabProb_anti hL (mem_slab.mp (hU (hEU hv))).1
    _=_:=by simp [hc,two_mul]

lemma graph_uniform_local {m:ℕ} {G:Finset (Finset (Vertex m))}
    (hG:G⊆edgeUniverse m) :
    Uniform 2 G ∧
    (∀ u v:Vertex m,level u≤level v→2*level u<level v→({u,v}:Finset (Vertex m))∉G) := by
  constructor
  · intro E hE
    exact (mem_powersetCard.mp (mem_filter.mp (hG hE)).1).2
  · intro u v huv hlt hE
    have hlocal:localEdge ({u,v}:Finset (Vertex m)):=(mem_filter.mp (hG hE)).2
    have hh:=hlocal u (by simp) v (by simp) huv
    omega

lemma slab_count_eq {m:ℕ} {G:Finset (Finset (Vertex m))} 
    (hG:G⊆edgeUniverse m) {U:Finset (Vertex m)} :
    edgeCount G U=(G∩U.powersetCard 2).card := by
  unfold edgeCount
  congr 1
  ext E
  simp only [mem_filter,mem_inter,mem_powersetCard]
  constructor
  · intro h
    exact ⟨h.1,h.2,(graph_uniform_local hG).1 E h.1⟩
  · intro h; exact ⟨h.1,h.2.1⟩

lemma slab_indep_iff {m:ℕ} {G:Finset (Finset (Vertex m))}
    (hG:G⊆edgeUniverse m) (U:Finset (Vertex m)) :
    Independent G U↔Disjoint G (U.powersetCard 2) := by
  rw [disjoint_left]
  constructor
  · intro h E hE hU
    exact h E hE (mem_powersetCard.mp hU).1
  · intro h E hE he
    exact h hE (mem_powersetCard.mpr ⟨he,(graph_uniform_local hG).1 E hE⟩)

lemma pairs_with_vertex_card {α:Type*} [DecidableEq α]
    (U:Finset α) (v:α) (hv:v∈U) :
    ((U.powersetCard 2).filter (v∈·)).card=U.card-1 := by
  classical
  have he: (U.powersetCard 2).filter (v∈·)=(U.erase v).image (fun u=>({u,v}:Finset α)):=by
    ext E
    constructor
    · intro h
      obtain ⟨hu,hc⟩:=mem_powersetCard.mp (mem_filter.mp h).1
      obtain ⟨a,b,hab,rfl⟩:=card_eq_two.mp hc
      have hh:v=a∨v=b:=by simpa using (mem_filter.mp h).2
      rcases hh with rfl|rfl
      · refine mem_image.mpr ⟨b,mem_erase.mpr ⟨hab.symm,hu (by simp)⟩,?_⟩
        exact pair_comm _ _
      · exact mem_image.mpr ⟨a,mem_erase.mpr ⟨hab,hu (by simp)⟩,rfl⟩
    · intro h
      obtain ⟨u,hu,rfl⟩:=mem_image.mp h
      obtain ⟨hne,hum⟩:=mem_erase.mp hu
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hum (singleton_subset_iff.mpr hv),card_pair_eq_two_iff.mpr hne⟩,by simp⟩
  rw [he,card_image_of_injOn,card_erase_of_mem hv]
  intro a ha b hb he
  change ({a,v}:Finset α)={b,v} at he
  have hmem:a∈({b,v}:Finset α):=by rw [←he];simp
  rcases mem_insert.mp hmem with h|h
  · exact h
  · exact ((mem_erase.mp ha).1 (mem_singleton.mp h)).elim

lemma sum_pairs_endpoint {α:Type*} [DecidableEq α] (U:Finset α) (p:α→ℚ) :
    (∑ E∈U.powersetCard 2,∑ v∈E,p v)=((U.card-1:ℕ):ℚ)*(∑v∈U,p v) := by
  classical
  have hinner (E:Finset α)(hE:E∈U.powersetCard 2):
      (∑ v∈E,p v)=∑ v∈U,if v∈E then p v else 0 := by
    rw [←sum_filter]
    congr 1
    ext v
    have hsub:E⊆U:=(mem_powersetCard.mp hE).1
    simp only [mem_filter]
    exact ⟨fun h=>⟨hsub h,h⟩,fun h=>h.2⟩
  calc
    _=∑ E∈U.powersetCard 2,∑ v∈U,if v∈E then p v else 0 := by
      apply sum_congr rfl
      exact hinner
    _=∑ v∈U,∑ E∈U.powersetCard 2,if v∈E then p v else 0:=sum_comm
    _=∑ v∈U,((U.card-1:ℕ):ℚ)*p v:=by
      apply sum_congr rfl
      intro v hv
      rw [←sum_filter,sum_const,pairs_with_vertex_card U v hv,nsmul_eq_mul]
    _=_:=by rw [mul_sum]

lemma slab_prob_total_lower {m L:ℕ} {U:Finset (Vertex m)}
    (hU:U⊆slab m L) :
    ((L:ℚ)*((U.card-1:ℕ):ℚ))*weightSum U≤∑ E∈U.powersetCard 2,edgeProb E := by
  unfold edgeProb weightSum
  rw [sum_pairs_endpoint]
  have h : (L:ℚ)*(∑ v∈U,weight v)≤∑ v∈U,slabProb (level v) := by
    rw [mul_sum]
    apply sum_le_sum
    intro v hv
    unfold weight slabProb
    have ht:L≤level v:=(mem_slab.mp (hU hv)).1
    have htq:(L:ℚ)≤level v:=by exact_mod_cast ht
    simp only [mul_one_div]
    exact div_le_div_of_nonneg_right htq (by positivity)
  have hh:=mul_le_mul_of_nonneg_left h (show (0:ℚ)≤((U.card-1:ℕ):ℚ) by positivity)
  simpa [mul_assoc,mul_left_comm,mul_comm] using hh

end ErdosSos1986.P7
