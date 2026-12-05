module
public import SSUnionUpper

@[expose] public section
namespace SSGraphIntersections.UnionCounterexample
open Finset
open scoped Classical

/-- Representatives of genuine finite labelled simple graphs; the
class membership below forgets labels and ignores host isolated vertices. -/
abbrev GraphRepresentative := Σ n : ℕ,Graph n

def OfGraphClass (L : Set GraphRepresentative) {n : ℕ} (G : Graph n) : Prop :=
  ∃ P∈L,∃ e : Vtx P.1 ↪ Vtx n,Embedded G e (adj P.2)

def PolynomialClass (L : Set GraphRepresentative) : Prop :=
  ∃ C k : ℕ,∀ n (F:Finset (Graph n)),FamilyOK (OfGraphClass L) F→F.card≤C*(n+1)^k

noncomputable def canonical (q:ℕ) : Node q≃Vtx (14*q+22) :=
  Fintype.equivFinOfCardEq (native_node_card q)

noncomputable def representative (q:ℕ) (T:Finset (Slot q)) : GraphRepresentative :=
  ⟨14*q+22,realize (canonical q).toEmbedding T⟩

/-- Fixed isomorphism classes supplied by the two colors of the chosen
levels, expressed as actual finite graph edge sets. -/
def nativeClass (levels : Levels) (b:Bool) : Set GraphRepresentative :=
   {P | ∃q : ℕ, ∃ D:LevelData q,levels q=some D ∧ ∃i j : Fin D.N,
      i≠j∧D.col (edge i j)=b∧P=representative q (label D.A i j)}

lemma representative_valid (q:ℕ) (T:Finset (Slot q)) : Valid (representative q T).2 :=
  realize_valid _ _

lemma native_has_neighbor {q:ℕ} (T:Finset (Slot q)) (a:Node q) : ∃ b,NativeRel T a b := by
  cases a with
  | inl c =>
    cases h : external c with
    | inl d => exact ⟨Sum.inl d,Or.inr h⟩
    | inr p => exact ⟨Sum.inr p,h⟩
  | inr p => exact ⟨Sum.inl (leftCore p),external_port.mpr (Or.inl rfl)⟩

lemma representative_no_isolates (q:ℕ) (T:Finset (Slot q)) :
    ∀ v,∃ w,adj (representative q T).2 v w := by
  intro v
  let a:Node q := (canonical q).symm v
  obtain ⟨b,hb⟩:=native_has_neighbor T a
  refine ⟨canonical q b,?_⟩
  change adj (realize (canonical q).toEmbedding T) v (canonical q b)
  have hv:canonical q a=v := (canonical q).apply_symm_apply v
  rw [←hv]
  exact (embedded_adj (realize_embedded (canonical q).toEmbedding T) _ _).mpr hb

/-- Exact correspondence of the explicit isomorphism class description
with the native-placement predicate used in the uniform upper proof. -/
lemma class_iff_allowed {levels:Levels} {b:Bool} {n:ℕ} {G:Graph n} :
    OfGraphClass (nativeClass levels b) G ↔ Allowed levels b G := by
  constructor
  · rintro ⟨P,hP,f,hf⟩
    obtain ⟨q,D,hD,i,j,hij,hcol,rfl⟩:=hP
    let T:=label D.A i j
    let e : Node q↪Vtx n := (canonical q).toEmbedding.trans f
    refine ⟨q,D,hD,i,j,hij,hcol,e,?_⟩
    intro u v
    constructor
    · intro hadj
      obtain ⟨a,c,ha,hc,hr⟩:=(hf _ _).mp hadj
      let aa:Node q := (canonical q).symm a
      let cc:Node q := (canonical q).symm c
      have ha' : canonical q aa=a := (canonical q).apply_symm_apply _
      have hc' : canonical q cc=c := (canonical q).apply_symm_apply _
      refine ⟨aa,cc,?_,?_,?_⟩
      · change f (canonical q aa)=u; rwa [ha']
      · change f (canonical q cc)=v; rwa [hc']
      · change NativeRel T aa cc
        apply (embedded_adj (realize_embedded (canonical q).toEmbedding T) _ _).mp
        change adj (realize (canonical q).toEmbedding T) (canonical q aa) (canonical q cc)
        rwa [ha',hc']
    · rintro ⟨a,c,ha,hc,hr⟩
      refine (hf _ _).mpr ⟨canonical q a,canonical q c,ha,hc,?_⟩
      exact (embedded_adj (realize_embedded (canonical q).toEmbedding T) a c).mpr hr
  · rintro ⟨q,D,hD,i,j,hij,hcol,e,he⟩
    let T:=label D.A i j
    let P:=representative q T
    let f : Vtx (14*q+22)↪Vtx n := (canonical q).symm.toEmbedding.trans e
    refine ⟨P,⟨q,D,hD,i,j,hij,hcol,rfl⟩,f,?_⟩
    intro u v
    constructor
    · intro hadj
      obtain ⟨a,c,ha,hc,hr⟩:=(he _ _).mp hadj
      refine ⟨canonical q a,canonical q c,?_,?_,?_⟩
      · change e ((canonical q).symm (canonical q a))=u; simpa using ha
      · change e ((canonical q).symm (canonical q c))=v; simpa using hc
      · exact (embedded_adj (realize_embedded (canonical q).toEmbedding T) a c).mpr hr
    · rintro ⟨a,c,ha,hc,hr⟩
      let aa:Node q := (canonical q).symm a
      let cc:Node q := (canonical q).symm c
      refine (he _ _).mpr ⟨aa,cc,ha,hc,?_⟩
      apply (embedded_adj (realize_embedded (canonical q).toEmbedding T) _ _).mp
      change adj (realize (canonical q).toEmbedding T) (canonical q aa) (canonical q cc)
      have ha' : canonical q aa=a := (canonical q).apply_symm_apply _
      have hc' : canonical q cc=c := (canonical q).apply_symm_apply _
      change adj (realize (canonical q).toEmbedding T) a c at hr
      rwa [ha',hc']

lemma nativeClass_poly (levels:Levels) (b:Bool) : PolynomialClass (nativeClass levels b) := by
  refine ⟨103,5,?_⟩
  intro n F hF
  apply color_family_bound levels b F
  exact ⟨hF.1,fun G hG H hH hne=>class_iff_allowed.mp (hF.2 G hG H hH hne)⟩

lemma ofClass_union {L M:Set GraphRepresentative} {n:ℕ} {G:Graph n} :
    OfGraphClass (L∪M) G ↔ OfGraphClass L G ∨ OfGraphClass M G := by
  constructor
  · rintro ⟨P,hm,e,he⟩
    rcases hm with hm|hm
    · exact Or.inl ⟨P,hm,e,he⟩
    · exact Or.inr ⟨P,hm,e,he⟩
  · rintro (⟨P,hm,e,he⟩|⟨P,hm,e,he⟩)
    · exact ⟨P,Or.inl hm,e,he⟩
    · exact ⟨P,Or.inr hm,e,he⟩

end SSGraphIntersections.UnionCounterexample
