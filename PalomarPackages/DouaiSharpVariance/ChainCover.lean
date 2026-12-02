module
public import Independent

@[expose] public section
namespace DouaiBarycentric
open DouaiStellar DouaiStar Finset
variable {D:Type*}

theorem FlagRep.faces_coeff {s:Finset (LV D)} {x:RV D}
    {l:List (Finset (LV D)×ℝ)} (h:FlagRep s x l) :
    ∃ (T:Finset (Finset (LV D))) (c:Finset (LV D)→ℝ),
      (∀ f,f∈T↔∃ t,(f,t)∈l) ∧ (∀ f∈T,0≤c f) ∧
      ∑ f∈T,c f • castVec (bary f)=x := by
  classical
  induction h with
  | nil =>
    exact ⟨∅,fun _=>0,by simp,by simp,by simp⟩
  | @cons f t y l hf hne ht hrest hnest ih =>
    obtain ⟨T,c,hT,hc,he⟩ := ih
    have hfn:f∉T := by
      intro hm
      obtain ⟨a,ha⟩ := (hT f).mp hm
      exact (ssubset_irrefl _ (hnest (f,a) ha))
    let d:Finset (LV D)→ℝ := fun g=>if g=f then t else c g
    refine ⟨insert f T,d,?_,?_,?_⟩
    · intro g
      rw [mem_insert,hT]
      constructor
      · rintro (rfl|⟨a,ha⟩)
        · exact ⟨t,by simp⟩
        · exact ⟨a,by simp [ha]⟩
      · rintro ⟨a,ha⟩
        rcases List.mem_cons.mp ha with ha|ha
        · exact Or.inl (congrArg Prod.fst ha)
        · exact Or.inr ⟨a,ha⟩
    · intro g hg
      by_cases he:g=f
      · simp [d,he,ht.le]
      · simp [d,he,hc g ((mem_insert.mp hg).resolve_left he)]
    · rw [sum_insert hfn]
      have heq:∑ g∈T,d g • castVec (bary g)=y := by
        rw [←he]
        apply sum_congr rfl
        intro g hg
        have hn:g≠f := fun h=>hfn (h ▸ hg)
        simp [d,hn]
      rw [heq]
      simp [d]

variable [Fintype D] [DecidableEq D]

noncomputable def GeneralFan.allFaces (F:GeneralFan D) : Finset (Finset (LV D)) := by
  classical
  exact F.cones.biUnion (fun s=>s.powerset)

noncomputable def GeneralFan.allChains (F:GeneralFan D) : Finset (Finset (Finset (LV D))) := by
  classical
  exact F.allFaces.powerset.filter (fun T=>∃ s∈F.cones,FaceChain T s)

theorem GeneralFan.mem_chains (F:GeneralFan D) {T:Finset (Finset (LV D))} :
    T∈F.allChains ↔ ∃ s∈F.cones,FaceChain T s := by
  classical
  unfold allChains allFaces
  rw [mem_filter,mem_powerset]
  constructor
  · exact And.right
  · rintro ⟨s,hs,hT⟩
    refine ⟨?_,s,hs,hT⟩
    intro f hf
    exact mem_biUnion.mpr ⟨s,hs,mem_powerset.mpr (hT.1 f hf).1.1⟩

noncomputable def chainCone (T:Finset (Finset (LV D))) : Set (RV D) :=
  {x| ∃ c:Finset (LV D)→ℝ,(∀ f∈T,0≤c f) ∧ ∑ f∈T,c f • castVec (bary f)=x}

theorem GeneralFan.chain_cover (F:GeneralFan D) (x:RV D) :
    ∃ T∈F.allChains,x∈chainCone T := by
  obtain ⟨s,hs,hxs⟩ := F.complete x
  obtain ⟨l,hl,_⟩ := F.flag_exists hs x hxs
  obtain ⟨T,c,hT,hc,he⟩ := hl.faces_coeff
  exact ⟨T,(F.mem_chains).mpr ⟨s,hs,hl.faceChain T hT⟩,c,hc,he⟩

theorem GeneralFan.chain_independent_of_mem (F:GeneralFan D)
    {T:Finset (Finset (LV D))} (hT:T∈F.allChains) :
    LinearIndependent ℝ (fun f:↥T=>castVec (bary f.val)) := by
  obtain ⟨s,hs,h⟩:=F.mem_chains.mp hT
  exact F.chain_independent hs h

#print axioms GeneralFan.chain_cover
end DouaiBarycentric


