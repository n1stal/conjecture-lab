module
public import ParityPairs
public import ParityCommon
public import GenusOne
@[expose] public section
namespace GenusTutteStep
open Classical Finset Matroid
noncomputable section

theorem one_case (K:ℕ) : ∃ n:ℕ,K≤n∧∃ M M':Matroid (Fin n),
    M.E=Set.univ∧M'.E=Set.univ∧genusTutte M 1=genusTutte M' 1∧genusTutte M 2≠genusTutte M' 2 := by
  let L:=max 2 K
  have hL:2≤L:=le_max_left _ _
  have hK:K≤L:=le_max_right _ _
  obtain ⟨M,M',hE,hE',_,_,_,_,he,hn⟩:=genus_one_pair L hL
  obtain ⟨N,N',hN,hN',he',hn'⟩:=pair_to_fin M M' hE hE' rfl 1 he hn
  refine ⟨Fintype.card (Fin 8×Fin L),?_,N,N',hN,hN',he',hn'⟩
  simp
  omega

theorem two_case (K:ℕ) : ∃ n:ℕ,K≤n∧∃ M M':Matroid (Fin n),
    M.E=Set.univ∧M'.E=Set.univ∧genusTutte M 2=genusTutte M' 2∧genusTutte M 3≠genusTutte M' 3 := by
  let L:=max 2 K
  have hL:2≤L:=le_max_left _ _
  have hK:K≤L:=le_max_right _ _
  have hN:Fintype.card (ParityGround 3 L false false)=4*L:=by
    simpa using (parityGround_card (h:=3) (L:=L) (by decide) false false)
  have hN':Fintype.card (ParityGround 3 L false true)=4*L:=by
    simpa using (parityGround_card (h:=3) (L:=L) (by decide) false true)
  have hc(p:Bool)(i:Fin 3):(parityH 3 L false p i).card=2*L:=by
    simpa using (parityH_card (h:=3) (L:=L) (by decide) false p i)
  have hm(p:Bool)(i j:Fin 3)(hij:i≠j):(parityH 3 L false p i∩parityH 3 L false p j).card=L:=by
    simpa using (parityH_inter_card (h:=3) (L:=L) (by decide) false p i j hij)
  have hmeet(x:ParityGround 3 L false false):¬∀i:Fin 3,x∈parityH 3 L false false i:=by
    intro h
    have hw:parityWord x=fun _:Fin 3=>true:=by
      funext i
      exact mem_parityH.mp (h i)
    have hp:=pure_parity x
    rw [hw,all_true_parity] at hp
    contradiction
  have hthird:∀(i j:Fin 3),i<j→∃ k:Fin 3,i≠k∧j≠k:=by decide
  have hI(i j:Fin 3)(hij:i<j):∃ t,oddA L i∩oddA L j=parityH 3 L false true t:=by
    obtain ⟨k,hik,hjk⟩:=hthird i j hij
    exact ⟨k,oddA_inter L i j k (ne_of_lt hij) hik hjk⟩
  obtain ⟨M,M',hE,hE',he,hn⟩:=pure_pair_to_fin hL hN hN' (hc false) (hc true) (hm false) (hm true)
    hmeet (oddA L) (oddA_card L) hI (fun i j hij=>oddA_union L i j (ne_of_lt hij))
  exact ⟨_,by omega,M,M',hE,hE',he,hn⟩

theorem large_case (g K:ℕ)(hg:3≤g) : ∃ n:ℕ,K≤n∧∃ M M':Matroid (Fin n),
    M.E=Set.univ∧M'.E=Set.univ∧genusTutte M g=genusTutte M' g∧genusTutte M (g+1)≠genusTutte M' (g+1) := by
  let L:=max 2 K
  let p:=3*2^(g-3)*L
  let r:=3*2^(g-2)*L
  have hL:2≤L:=le_max_left _ _
  have hK:K≤L:=le_max_right _ _
  have hpL:L≤p:=by
    change L≤(3*2^(g-3))*L
    have hpos:0<(2:ℕ)^(g-3):=by positivity
    calc
      L=1*L:=by simp
      _≤(3*2^(g-3))*L:=Nat.mul_le_mul_right _ (by omega)
  have hrp:r=2*p:=by
    dsimp [r,p]
    rw [show g-2=g-3+1 by omega,pow_succ]
    ring
  have hN(b:Bool):Fintype.card (ParityGround g L true b)=4*p:=by
    rw [parityGround_card (by omega : 0<g) true b]
    change 3*2^(g-1)*L=4*(3*2^(g-3)*L)
    rw [show g-1=g-3+2 by omega,pow_add]
    ring
  have hc(b:Bool)(i:Fin g):(parityH g L true b i).card=r:=by
    simpa [r] using (parityH_card (by omega : 2≤g) true b i)
  have hm(b:Bool)(i j:Fin g)(hij:i≠j):(parityH g L true b i∩parityH g L true b j).card=p:=by
    simpa [p] using (parityH_inter_card hg true b i j hij)
  obtain ⟨M,M',hE,hE',he,hn⟩:=aug_pair_to_fin hg hL (r:=r) (p:=p) (by omega)
    (by rw [hN]; omega) (by rw [hN]; omega) (hc false) (hc true) (hm false) (hm true)
    (parity_common_ne (h:=g) (L:=L) (by omega))
  exact ⟨_,by rw [hN];omega,M,M',hE,hE',he,hn⟩

/-- Miezaki–Oura–Sakuma–Shinohara Conjecture 5.12: the genus Tutte hierarchy is
strict at every successive positive integer genus, on arbitrarily large matroids. -/
theorem miezaki_conjecture_5_12 (g K:ℕ)(hg:0<g) :
    ∃ n:ℕ,K≤n∧∃ M M':Matroid (Fin n),
      M.E=Set.univ∧M'.E=Set.univ∧
      genusTutte M g=genusTutte M' g∧
      genusTutte M (g+1)≠genusTutte M' (g+1) := by
  by_cases h1:g=1
  · subst g
    exact one_case K
  by_cases h2:g=2
  · subst g
    exact two_case K
  exact large_case g K (by omega)

#print axioms miezaki_conjecture_5_12
end
end GenusTutteStep
