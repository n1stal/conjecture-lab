module
public import ExcessNormalFinal
public import ExcessPhysical
@[expose] public section
namespace ExcessSharp
open InfiniteEquality
open scoped BigOperators
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
theorem card_C(n:ℕ):Fintype.card (C n)=12+n:=by simp
theorem card_X(n:ℕ):Fintype.card (X n)=15+n:=by
  simp[X,C,P];omega
theorem card_T:Fintype.card T=64:=by
  simp[T,P,D,Fintype.card_fun]
theorem card_Y(n:ℕ):Fintype.card (Y n)=76+n:=by
  simp[Y,card_T,C];omega
theorem dim_sharp(n:ℕ):
    Module.finrank ℝ (vectorSpan ℝ (localBody (X n) (Y n) (C n)))=(15+n)*(76+n) ∧
    Module.finrank ℝ (vectorSpan ℝ (exposed (w n) (C n)))+1=(15+n)*(76+n):=by
  have pal:∃a b c:C n,a≠b∧a≠c∧b≠c:=⟨ExcessSharp.pal 0 0,ExcessSharp.pal 0 1,ExcessSharp.pal 0 2,
    pal_ne (Or.inr (by decide)),pal_ne (Or.inr (by decide)),pal_ne (Or.inr (by decide))⟩
  have nz:∃p:X n×Y n,(shape n).w p≠0:=by
    refine ⟨(Sum.inl (ExcessSharp.pal 0 0),Sum.inl (ExcessSharp.pal 0 0)),?_⟩
    simp[shape,w_aa]
  have h:=facet_dims (shape n) (tight_exists n) (full_normal n) pal nz
  rw[card_X,card_Y] at h
  exact h
theorem sharp_local(n:ℕ):
    IsGreatest (scoreMap (realW (w n)) '' localBody (X n) (Y n) (C n)) (11+n:ℝ):=by
  have h:=local_max (shape n) (impossible_anchor n) (tight_exists n)
  change IsGreatest (scoreMap (realW (w n)) '' localBody (X n) (Y n) (C n)) (bound (w n)) at h
  rw[bound,pos_count] at h
  push_cast at h
  convert h using 1;ring
theorem sharp_model(n:ℕ)(P:Set (Beh (X n) (Y n) (C n)))
    (h:phys n∈P)(N:∀p∈P,normalised p):
    IsGreatest ((fun p=>scoreMap (realW (w n)) (diagZ p)) '' P) (12+n:ℝ):=by
  refine ⟨⟨phys n,h,phys_score n⟩,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  have u:=probability_upper (shape n) p (N p hp)
  change scoreMap (realW (w n)) (diagZ p)≤(posCount (w n):ℝ) at u
  rw[pos_count] at u
  push_cast at u
  exact u
/-- Sharp rectangular family: for every common alphabet size k=12+n,
min setting count k+3 permits algebraically saturated proper projected facets.
The witness is an actual normalized ququart state with grouped PVMs. -/
theorem excess_three_facets(n:ℕ):
    Fintype.card (C n)=12+n ∧ Fintype.card (X n)=15+n ∧ Fintype.card (Y n)=76+n ∧
    min (Fintype.card (X n)) (Fintype.card (Y n))=Fintype.card (C n)+3 ∧
    Module.finrank ℝ (vectorSpan ℝ (localBody (X n) (Y n) (C n)))=(15+n)*(76+n) ∧
    Module.finrank ℝ (vectorSpan ℝ (exposed (w n) (C n)))+1=(15+n)*(76+n) ∧
    IsGreatest (scoreMap (realW (w n)) '' localBody (X n) (Y n) (C n)) (11+n:ℝ) ∧
    ququart (phys n) ∧ noSignal (phys n) ∧
    scoreMap (realW (w n)) (diagZ (phys n))=12+n ∧
    IsGreatest ((fun p=>scoreMap (realW (w n)) (diagZ p)) '' {p:Beh (X n) (Y n) (C n)|finiteQuantum p}) (12+n:ℝ) ∧
    IsGreatest ((fun p=>scoreMap (realW (w n)) (diagZ p)) '' {p:Beh (X n) (Y n) (C n)|noSignal p}) (12+n:ℝ) ∧
    IsGreatest ((fun p=>scoreMap (realW (w n)) (diagZ p)) '' {p:Beh (X n) (Y n) (C n)|normalised p}) (12+n:ℝ) ∧
    (∀M:Set (Beh (X n) (Y n) (C n)),phys n∈M→(∀p∈M,normalised p)→
       IsGreatest ((fun p=>scoreMap (realW (w n)) (diagZ p)) '' M) (12+n:ℝ)):=by
  refine ⟨card_C n,card_X n,card_Y n,?_,(dim_sharp n).1,(dim_sharp n).2,sharp_local n,
    phys_ququart n,phys_ns n,phys_score n,?_,?_,?_,sharp_model n⟩
  · rw[card_X,card_Y,card_C];omega
  · exact sharp_model _ _ ⟨(phys_ququart n).1,4,4,(phys_ququart n).2⟩ (fun _ h=>h.1)
  · exact sharp_model _ _ (phys_ns n) (fun _ h=>h.1)
  · exact sharp_model _ _ (phys_ns n).1 (fun _ h=>h)
#print axioms excess_three_facets
end
end ExcessSharp
