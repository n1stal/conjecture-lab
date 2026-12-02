module
public import DKStars
@[expose] public section
namespace DK
open Finset BigOperators
def Lattice (N t:ℕ) := {x:Fin N→ℕ // feasible (t:ℝ) (natLift x)}
def Matching (N:ℕ) := {M:Finset (Fin N) // Match M}
noncomputable instance matchingFintype (N:ℕ) : Fintype (Matching N) := by
  classical
  unfold Matching
  exact Fintype.ofFinite _
def IntegerWitness (N t:ℕ) := Σ M:Matching N,Budget N t M.1.card
instance integerWitnessFinite (N t:ℕ) : Finite (IntegerWitness N t) := by
  unfold IntegerWitness
  infer_instance
def Witness (n t:ℕ) := IntegerWitness (n+1) t ⊕ Budget (n+1) t (n/2+1)
lemma natLift_injective {N:ℕ} : Function.Injective (natLift (n:=N)) := by
  intro a b h
  funext i
  have hi:=congrFun h i
  dsimp [natLift] at hi
  exact_mod_cast hi
lemma halfLift_injective {N:ℕ} : Function.Injective (halfLift (n:=N)) := by
  intro a b h
  funext i
  have hi:=congrFun h i
  dsimp [halfLift] at hi
  have he:(a i:ℝ)=b i:=by linarith
  exact_mod_cast he
lemma nat_budget_iff {N t k:ℕ} {s:Fin N→ℕ}
    (hs:∑ i,s i=k) : (∑ i,natLift s i)≤(t:ℝ) ↔ k≤t := by
  have h:(∑ i,natLift s i)=(k:ℝ):=by
    dsimp [natLift]
    exact_mod_cast hs
  rw [h]
  exact_mod_cast (show (k:ℝ)≤t ↔ k≤t by exact_mod_cast Iff.rfl)
lemma half_budget_iff {n t:ℕ} (hn:Even n) (s:Fin (n+1)→ℕ) :
    (∑ i,halfLift s i)≤(t:ℝ) ↔ n/2+1+(∑ i,s i)≤t := by
  rw [half_sum]
  have hc:(∑ i,(s i:ℝ))=((∑ i,s i:ℕ):ℝ):=by push_cast;rfl
  rw [hc]
  have h:(2*(∑ i,s i)+(n+1):ℕ)≤2*t ↔ n/2+1+(∑ i,s i)≤t:=by
    obtain ⟨m,hm⟩:=hn
    omega
  rw [←h]
  constructor
  · intro hh
    have h':(2:ℝ)*((∑ i,s i:ℕ):ℝ)+(n+1:ℕ)≤2*(t:ℝ):=by linarith
    exact_mod_cast h'
  · intro hh
    have h':(2:ℝ)*((∑ i,s i:ℕ):ℝ)+(n+1:ℕ)≤2*(t:ℝ):=by exact_mod_cast hh
    linarith
noncomputable def witnessX {n t:ℕ} : Witness n t→(Fin (n+1)→ℕ)
  | .inl w=>decodeX w.1.1 w.2.1
  | .inr w=>fun i=>w.1 i+w.1 (prv i)+1
noncomputable def witnessD {n t:ℕ} : Witness n t→(Fin (n+1)→ℝ)
  | .inl w=>natLift (decodeD w.1.1 w.2.1)
  | .inr w=>halfLift w.1
lemma witness_cyclic {n t:ℕ} (w:Witness n t) : cyclic (natLift (witnessX w)) (witnessD w) := by
  cases w with
  | inl w=>exact (recNat_cyclic _ _).mp (decode_rec w.1.2 w.2.1)
  | inr w=>exact half_cyclic w.1
lemma witness_budget {n t:ℕ} (hn:Even n) (w:Witness n t) : (∑ i,witnessD w i)≤(t:ℝ) := by
  cases w with
  | inl w=>
    change (∑ i,natLift (decodeD w.1.1 w.2.1) i)≤(t:ℝ)
    exact (nat_budget_iff (decode_sum w.1.2 w.2.1)).mpr w.2.2
  | inr w=>exact (half_budget_iff hn w.1).mpr w.2
noncomputable def witnessMap {n t:ℕ} (hn:Even n) (w:Witness n t) : Lattice (n+1) t :=
  ⟨witnessX w,cyc_feasible (fun _i=>Nat.cast_nonneg _) (witness_cyclic w) (witness_budget hn w)⟩
lemma witnessMap_injective {n t:ℕ} (hn:Even n) : Function.Injective (witnessMap (t:=t) hn) := by
  intro a b hab
  have hx:witnessX a=witnessX b:=congrArg Subtype.val hab
  have hd:witnessD a=witnessD b:=cyclic_unique hn (witness_cyclic a) (hx ▸ witness_cyclic b)
  cases a with
  | inl a=>
    cases b with
    | inl b=>
      change decodeX a.1.1 a.2.1=decodeX b.1.1 b.2.1 at hx
      change natLift (decodeD a.1.1 a.2.1)=natLift (decodeD b.1.1 b.2.1) at hd
      have hd':=natLift_injective hd
      have hm:a.1.1=b.1.1:=by
        rw [←decode_marks a.1.2 a.2.1,←decode_marks b.1.2 b.2.1,hx,hd']
      have hs:a.2.1=b.2.1:=by
        rw [←encode_decode a.1.2 a.2.1,←encode_decode b.1.2 b.2.1,hx,hd']
      congr 1
      rcases a with ⟨aM,as⟩
      rcases b with ⟨bM,bs⟩
      have he:aM=bM:=Subtype.ext hm
      subst bM
      have he:as=bs:=Subtype.ext hs
      subst bs
      rfl
    | inr b=>exact False.elim (nat_half_disjoint _ _ hd)
  | inr a=>
    cases b with
    | inl b=>exact False.elim (nat_half_disjoint _ _ hd.symm)
    | inr b=>
      have hs:a.1=b.1:=halfLift_injective hd
      congr 1
      exact Subtype.ext hs
lemma witnessMap_surjective {n t:ℕ} (hn:Even n) : Function.Surjective (witnessMap (t:=t) hn) := by
  intro x
  obtain ⟨d,hd⟩:=cyclic_exists (natLift x.1) (fun i=>Nat.cast_nonneg _)
  have hc:=cost_le_of_feasible hd x.2
  rcases cyclic_classify hn hd with ⟨a,ha⟩|⟨a,ha⟩
  · subst d
    have hr:recNat x.1 a:=(recNat_cyclic _ _).mpr hd
    let M:Matching (n+1):=⟨marks x.1 a,marks_match hr⟩
    have hdecode:=decode_encode_D hr
    have hsum:=decode_sum M.2 (encode x.1 a)
    change (∑ i,decodeD (marks x.1 a) (encode x.1 a) i)=(marks x.1 a).card+∑ i,encode x.1 a i at hsum
    rw [hdecode] at hsum
    have hb:M.1.card+(∑ i,encode x.1 a i)≤t:=(nat_budget_iff hsum).mp hc
    refine ⟨Sum.inl ⟨M,⟨encode x.1 a,hb⟩⟩,?_⟩
    apply Subtype.ext
    exact decode_encode_X hr
  · subst d
    have hb: n/2+1+(∑ i,a i)≤t:=(half_budget_iff hn a).mp hc
    refine ⟨Sum.inr ⟨a,hb⟩,?_⟩
    apply Subtype.ext
    funext i
    have he:=cyclic_linear hd (show 0<halfLift a i by dsimp [halfLift];positivity)
    dsimp [witnessMap,witnessX,natLift,halfLift] at he ⊢
    exact_mod_cast (show (a i:ℝ)+a (prv i)+1=x.1 i by linarith)
noncomputable def witnessEquiv {n t:ℕ} (hn:Even n) : Witness n t≃Lattice (n+1) t :=
  Equiv.ofBijective (witnessMap hn) ⟨witnessMap_injective hn,witnessMap_surjective hn⟩
noncomputable def latticeCount (N t:ℕ) := Nat.card (Lattice N t)
noncomputable def matchingCountFormula (N t:ℕ) :=
  ∑ M:Matching N,(t+N-M.1.card).choose N
theorem lattice_count_odd {n:ℕ} (hn:Even n) (t:ℕ) :
    latticeCount (n+1) t = matchingCountFormula (n+1) t+(t+(n+1)-(n/2+1)).choose (n+1) := by
  classical
  have h:=Nat.card_congr (witnessEquiv (t:=t) hn).symm
  change latticeCount (n+1) t=Nat.card (IntegerWitness (n+1) t ⊕ Budget (n+1) t (n/2+1)) at h
  rw [Nat.card_sum] at h
  unfold IntegerWitness at h
  rw [Nat.card_sigma,card_budget _ _ _ (Nat.succ_pos _)] at h
  rw [h]
  unfold matchingCountFormula
  congr 1
  apply sum_congr rfl
  intro M _
  exact card_budget _ _ _ (Nat.succ_pos _)
#print axioms lattice_count_odd
end DK
