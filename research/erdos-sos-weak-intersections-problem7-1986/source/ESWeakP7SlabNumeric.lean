module
public import ESWeakP7Degree
public import ESWeakP7Geometry

@[expose] public section
noncomputable section
namespace ErdosSos1986.P7
open Finset
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

def slabConstant : ℕ := 2^30

lemma small_slab_independent {m L:ℕ} {G:Finset (Finset (Vertex m))}
    (hG:Good m G) (hL:firstLevel≤L) {S:Finset (Vertex m)}
    (hS:S⊆slab m L) (hsmall:L^2*S.card≤slabUnit L):
    ∃ I⊆S,Independent G I∧S.card≤slabConstant^2*I.card^2 := by
  classical
  by_cases hs:S.Nonempty
  · let D:=512*(S.card.sqrt+1)
    have hD:0<D:=by dsimp [D];positivity
    have he:=hG.2.2.2.1 L hL S hS hsmall
    have hbudget:4*edgeCount G S≤D*S.card:=by
      dsimp [D]
      nlinarith
    obtain ⟨T,hT,hhalf,hdeg⟩:=degree_prune hG.1 S D hD hbudget
    obtain ⟨I,hI,hInd,hIc⟩:=greedy_maxdeg hG.1 T D hdeg
    refine ⟨I,hI.trans hT,hInd,?_⟩
    let a:=S.card.sqrt
    have hpos:0<S.card:=card_pos.mpr hs
    have ha:0<a:=Nat.sqrt_pos.mpr hpos
    have hsq:a^2≤S.card:=by simpa [a,pow_two] using Nat.sqrt_le S.card
    have htop:S.card<(a+1)^2:=Nat.lt_succ_sqrt' _
    have hIpos:0<I.card:=by
      by_contra! h
      have hz:I.card=0:=by omega
      rw [hz,mul_zero] at hIc
      omega
    have hmul:S.card≤2050*a*I.card:=by
      calc
        _≤2*T.card:=hhalf
        _≤2*((D+1)*I.card):=Nat.mul_le_mul_left _ hIc
        _≤_:=by
          dsimp [D,a]
          have h1:1≤S.card.sqrt:=by exact ha
          nlinarith
    have hIC:a≤2050*I.card:=by
      have hm:a*a≤(2050*I.card)*a:=by nlinarith [hsq,hmul]
      exact Nat.le_of_mul_le_mul_right hm ha
    have hIC':a+1≤2051*I.card:=by omega
    have hconst:2051≤slabConstant:=by unfold slabConstant;decide
    have hle:a+1≤slabConstant*I.card:=hIC'.trans (Nat.mul_le_mul_right _ hconst)
    exact htop.le.trans (by simpa [mul_pow] using Nat.pow_le_pow_left hle 2)
  · have he:S=∅:=not_nonempty_iff_eq_empty.mp hs
    subst S
    refine ⟨∅,empty_subset _,?_,by simp⟩
    intro E hE hE'
    have hh:=card_le_card hE'
    rw [hG.1 E hE,card_empty] at hh
    omega

lemma large_slab_numeric {L s:ℕ} (hL:firstLevel≤L)
    (hs:slabUnit L<L^2*s):
    let Q:=2^(8*L)
    let p:=slabProb L
    let D:=512*L*s/Q+1
    let d:=2^(2*L)
    let K:=4*D/d+1
    (L:ℚ)≤p*s ∧ (512:ℚ)*p*s≤D ∧ (D:ℚ)≤513*p*s ∧
      0<D ∧ d≤D ∧ 0<d ∧ 0<K ∧ 4*D≤d*K ∧ K*d≤5*D ∧
      64*(p+(L:ℚ)/D)≤1/((d:ℚ)^2) := by
  classical
  dsimp
  let Q:=2^(8*L)
  let p:=slabProb L
  let D:=512*L*s/Q+1
  let d:=2^(2*L)
  let K:=4*D/d+1
  have hQ:0<Q:=by positivity
  have hQq:(0:ℚ)<Q:=by exact_mod_cast hQ
  have hLpos:0<L:=by unfold firstLevel at hL;omega
  have hLq:(0:ℚ)<L:=by exact_mod_cast hLpos
  have hp:p=(L:ℚ)/Q:=by simp [p,slabProb,Q]
  have hq2:Q^2=slabUnit L:=by
    dsimp [Q,slabUnit];rw [←pow_mul];ring
  have hd2:d^2=2^(4*L):=by dsimp [d];rw [←pow_mul];ring
  have hL2:L^2≤Q:=by
    calc
      _≤L^5:=Nat.pow_le_pow_right hLpos (by decide)
      _≤2^L:=fifth_le_pow hL
      _≤_:=by dsimp [Q];exact Nat.pow_le_pow_right (by decide) (by omega)
  have hLsmall:L≤Q:=by
    exact (show L≤L^2 by nlinarith).trans hL2
  have hs0:Q^2<L^2*s:=by rw [hq2];exact hs
  have hpsQ:(Q:ℚ)<(L:ℚ)*(p*s):=by
    rw [hp]
    have hh:(Q:ℚ)^2<(L:ℚ)^2*s:=by exact_mod_cast hs0
    field_simp [hQq.ne']
    nlinarith
  have hpsL:(L:ℚ)≤p*s:=by
    have hh:(L:ℚ)^2≤Q:=by exact_mod_cast hL2
    have hmul:(L:ℚ)*L≤(L:ℚ)*(p*s):=by nlinarith
    exact le_of_mul_le_mul_left hmul hLq
  have hp1:(1:ℚ)≤p*s:=by
    have hh:(1:ℚ)≤L:=by exact_mod_cast hLpos
    exact hh.trans hpsL
  have hdivlow:512*L*s≤Q*D:=(Nat.lt_mul_div_succ _ hQ).le
  have hdivhigh:Q*(D-1)≤512*L*s:=by
    change Q*(512*L*s/Q)≤512*L*s
    exact Nat.mul_div_le _ _
  have hDpos:0<D:=Nat.zero_lt_succ _
  have hDlo:(512:ℚ)*p*s≤D:=by
    rw [hp]
    have hh:(512:ℚ)*L*s≤(Q:ℚ)*D:=by exact_mod_cast hdivlow
    field_simp [hQq.ne']
    nlinarith
  have hDhi:(D:ℚ)≤513*p*s:=by
    have hh:(Q:ℚ)*((D:ℚ)-1)≤512*(L:ℚ)*s:=by
      have ht:((D-1:ℕ):ℚ)=(D:ℚ)-1:=by rw [Nat.cast_sub (by omega)];norm_num
      have hc:(Q:ℚ)*((D-1:ℕ):ℚ)≤512*(L:ℚ)*s:=by exact_mod_cast hdivhigh
      rwa [ht] at hc
    have h1:(D:ℚ)-1≤512*p*s:=by
      rw [hp]
      field_simp [hQq.ne']
      nlinarith
    linarith
  have hdpos:0<d:=by positivity
  have hdL:d*L≤Q:=by
    have h1:L≤2^L:=by
      exact (show L≤L^5 by simpa only [pow_one] using (Nat.pow_le_pow_right hLpos (by decide:1≤5))).trans (fifth_le_pow hL)
    calc
      _≤d*2^L:=Nat.mul_le_mul_left _ h1
      _≤_:=by dsimp [d,Q];rw [←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  have hdD:d≤D:=by
    have hh:(d:ℚ)*L≤Q:=by exact_mod_cast hdL
    have h1:(d:ℚ)*L≤(p*s)*L:=by nlinarith
    have h2:(d:ℚ)≤p*s:=le_of_mul_le_mul_right h1 hLq
    have h3:(d:ℚ)≤D:=by linarith
    exact_mod_cast h3
  have hKpos:0<K:=Nat.zero_lt_succ _
  have hDK:4*D≤d*K:=(Nat.lt_mul_div_succ _ hdpos).le
  have hKD:K*d≤5*D:=by
    change (4*D/d+1)*d≤5*D
    rw [add_mul,one_mul,Nat.mul_comm (4*D/d)]
    have hh:=Nat.mul_div_le (4*D) d
    omega
  have hloc:(64:ℚ)*(p+(L:ℚ)/D)≤1/((d:ℚ)^2):=by
    have hDL:(512:ℚ)*Q≤(D:ℚ)*L:=by
      have h:=mul_le_mul_of_nonneg_right hDlo hLq.le
      nlinarith [mul_le_mul_of_nonneg_left hpsQ.le (show (0:ℚ)≤512 by norm_num)]
    have hdiv:(L:ℚ)/D≤(L:ℚ)^2/(512*Q):=by
      have hDq:(0:ℚ)<D:=by exact_mod_cast hDpos
      apply (div_le_div_iff₀ hDq (by positivity)).mpr
      have hh:=mul_le_mul_of_nonneg_right hDL hLq.le
      nlinarith
    have hpoly:64*L+L^2≤2^(4*L):=by
      have h1:64*L+L^2≤L^5:=by
        have hL64:128≤L:=hL
        have hA:64*L≤L^2:=by nlinarith
        have hB:2*L^2≤L^3:=by nlinarith
        exact (by omega:64*L+L^2≤2*L^2).trans (hB.trans (Nat.pow_le_pow_right hLpos (by decide)))
      exact h1.trans ((fifth_le_pow hL).trans (Nat.pow_le_pow_right (by decide) (by omega)))
    have hpolyq:(64:ℚ)*L+(L:ℚ)^2≤(d:ℚ)^2:=by exact_mod_cast (show 64*L+L^2≤d^2 by rw [hd2];exact hpoly)
    have hQd:Q=d^4:=by dsimp [Q,d];rw [←pow_mul];ring
    have hQdq:(Q:ℚ)=(d:ℚ)^4:=by exact_mod_cast hQd
    calc
      _≤64*(p+(L:ℚ)^2/(512*Q)):=by linarith
      _≤1/(d:ℚ)^2:=by
        rw [hp,hQdq]
        have hdq:(0:ℚ)<d:=by exact_mod_cast hdpos
        field_simp [hdq.ne']
        nlinarith
  exact ⟨hpsL,hDlo,hDhi,hDpos,hdD,hdpos,hKpos,hDK,hKD,hloc⟩

end ErdosSos1986.P7
