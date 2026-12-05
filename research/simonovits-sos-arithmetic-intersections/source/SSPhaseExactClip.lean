module
public import SSPhaseExactClipCount

@[expose] public section
namespace SimonovitsSos
open Finset
open scoped Classical

/-- Inward rounding to the chosen parity lattice, in lattice units. -/
def marginRound (e l:ℕ) : ℕ := (l+1-e)/2

def exactRoundClip (lam rho L R T:ℕ) : Finset (ℕ×ℕ) :=
  (phaseBox L R).filter (fun p=>marginRound lam p.1+marginRound rho p.2≤T)

def exactRoundBad (lam rho L R T:ℕ) : Finset (ℕ×ℕ) :=
  (phaseBox L R).filter (fun p=>T<marginRound lam p.1+marginRound rho p.2)

lemma mem_exactRoundClip {lam rho L R T:ℕ} {p:ℕ×ℕ} :
    p∈exactRoundClip lam rho L R T ↔ p.1≤L ∧ p.2≤R ∧
      marginRound lam p.1+marginRound rho p.2≤T := by
  simp [exactRoundClip,phaseBox,and_assoc]

lemma mem_exactRoundBad {lam rho L R T:ℕ} {p:ℕ×ℕ} :
    p∈exactRoundBad lam rho L R T ↔ p.1≤L ∧ p.2≤R ∧
      T<marginRound lam p.1+marginRound rho p.2 := by
  simp [exactRoundBad,phaseBox,and_assoc]

lemma marginRound_zero (lam:ℕ) (hlam:lam≤1) : marginRound lam 0=0 := by
  unfold marginRound
  omega

lemma marginRound_monotone (lam:ℕ) : Monotone (marginRound lam) := by
  intro a b h
  unfold marginRound
  exact Nat.div_le_div_right (Nat.sub_le_sub_right (by omega) _)

lemma marginRound_top {lam u e:ℕ} (hlam:lam≤1) (he:e≤1)
    (hpos:e≤lam+2*u) : marginRound lam (lam+2*u-e)=u := by
  unfold marginRound
  omega

lemma marginRound_fiber {lam l idx : ℕ} (hlam : lam ≤ 1) (hi : 0 < idx) :
    marginRound lam l = idx ↔ l = lam + 2 * idx - 1 ∨ l = lam + 2 * idx := by
  unfold marginRound
  omega

lemma marginRound_top_represent {lam L:ℕ} (hlam:lam≤1) :
    ∃ e≤1,e≤lam+2*marginRound lam L ∧ L=lam+2*marginRound lam L-e := by
  let u:=marginRound lam L
  have hu : 2*u≤L+1-lam ∧ L+1-lam<2*u+2 := by
    dsimp [u,marginRound];omega
  refine ⟨lam+2*u-L,?_,?_,?_⟩ <;> omega

private def exactBadMap (lam rho u v:ℕ) (p:ExactCode) : ℕ×ℕ :=
  (lam+2*(u-p.1.1)-1+p.2.1,rho+2*(v-p.1.2)-1+p.2.2)

private lemma exactBadMap_round {lam rho u v m e h:ℕ} {p:ExactCode}
    (hlam:lam≤1) (hrho:rho≤1) (hmu:m≤u) (hmv:m≤v)
    (hp:p∈exactCodes m e h) :
    marginRound lam (exactBadMap lam rho u v p).1=u-p.1.1 ∧
    marginRound rho (exactBadMap lam rho u v p).2=v-p.1.2 := by
  obtain ⟨hpq,hi,hj,_,_⟩:=mem_exactCodes.mp hp
  unfold exactBadMap marginRound
  dsimp
  omega

/-- Exact bijection between excluded pairs of endpoint margins and the
weighted strict triangular deficit codes. -/
lemma exact_bad_card {lam rho u v T e h:ℕ}
    (hlam:lam≤1) (hrho:rho≤1) (he:e≤1) (hh:h≤1)
    (hu:u≤T) (hv:v≤T) (hz:T<u+v) :
    (exactRoundBad lam rho (lam+2*u-e) (rho+2*v-h) T).card=
      (exactCodes (u+v-T) e h).card := by
  classical
  let m:=u+v-T
  let C:=exactCodes m e h
  let B:=exactRoundBad lam rho (lam+2*u-e) (rho+2*v-h) T
  have hm : 0<m := by dsimp [m];omega
  have hmu : m≤u := by dsimp [m];omega
  have hmv : m≤v := by dsimp [m];omega
  let f:=exactBadMap lam rho u v
  symm
  change C.card=B.card
  apply card_nbij f
  · intro p hp
    have hp':p∈C := hp
    obtain ⟨hpq,hi,hj,hcut1,hcut2⟩:=mem_exactCodes.mp hp'
    obtain ⟨hr1,hr2⟩:=exactBadMap_round hlam hrho hmu hmv hp'
    apply mem_exactRoundBad.mpr
    refine ⟨?_,?_,?_⟩
    · dsimp [f,exactBadMap]
      rcases hcut1 with h1|h1|h1 <;> omega
    · dsimp [f,exactBadMap]
      rcases hcut2 with h2|h2|h2 <;> omega
    · change T<marginRound lam (exactBadMap lam rho u v p).1+
        marginRound rho (exactBadMap lam rho u v p).2
      rw [hr1,hr2]
      dsimp [m] at hpq
      omega
  · intro p hp q hq heq
    have hp':p∈C := hp
    have hq':q∈C := hq
    obtain ⟨hpq,hpi,hpj,_,_⟩:=mem_exactCodes.mp hp'
    obtain ⟨hqp,hqi,hqj,_,_⟩:=mem_exactCodes.mp hq'
    obtain ⟨hp1,hp2⟩:=exactBadMap_round hlam hrho hmu hmv hp'
    obtain ⟨hq1,hq2⟩:=exactBadMap_round hlam hrho hmu hmv hq'
    have he1 : (exactBadMap lam rho u v p).1=(exactBadMap lam rho u v q).1 :=
      congrArg Prod.fst heq
    have he2 : (exactBadMap lam rho u v p).2=(exactBadMap lam rho u v q).2 :=
      congrArg Prod.snd heq
    have he1' := congrArg (marginRound lam) he1
    have he2' := congrArg (marginRound rho) he2
    rw [hp1,hq1] at he1'
    rw [hp2,hq2] at he2'
    have ha:p.1.1=q.1.1 := by omega
    have hb:p.1.2=q.1.2 := by omega
    simp only [exactBadMap,ha,hb] at he1 he2
    apply Prod.ext
    · exact Prod.ext ha hb
    · exact Prod.ext (by omega) (by omega)
  · intro x hx
    have hx':x∈B:=hx
    obtain ⟨hxl,hxr,hbad⟩:=mem_exactRoundBad.mp hx'
    let a:=marginRound lam x.1
    let b:=marginRound rho x.2
    have hat : a≤u := (marginRound_monotone lam hxl).trans_eq
      (marginRound_top hlam he (by omega))
    have hbt : b≤v := (marginRound_monotone rho hxr).trans_eq
      (marginRound_top hrho hh (by omega))
    have hab : T<a+b := hbad
    have ha0 : 0<a := by omega
    have hb0 : 0<b := by omega
    have hxa := (marginRound_fiber (l:=x.1) hlam ha0).mp (show marginRound lam x.1=a by rfl)
    have hxb := (marginRound_fiber (l:=x.2) hrho hb0).mp (show marginRound rho x.2=b by rfl)
    let i:=x.1-(lam+2*a-1)
    let j:=x.2-(rho+2*b-1)
    let p:ExactCode:=((u-a,v-b),(i,j))
    refine ⟨p,?_,?_⟩
    · apply mem_exactCodes.mpr
      change (u-a)+(v-b)<m ∧ i<2 ∧ j<2 ∧
        (u-a≠0 ∨ i≠1 ∨ e≠1) ∧ (v-b≠0 ∨ j≠1 ∨ h≠1)
      refine ⟨by dsimp [m];omega,?_,?_,?_,?_⟩
      · dsimp [i];rcases hxa with hx|hx <;> omega
      · dsimp [j];rcases hxb with hx|hx <;> omega
      · by_contra! hc
        dsimp [i] at hc
        rcases hxa with hx|hx <;> omega
      · by_contra! hc
        dsimp [j] at hc
        rcases hxb with hx|hx <;> omega
    · apply Prod.ext
      · change lam+2*(u-(u-a))-1+(x.1-(lam+2*a-1))=x.1
        rcases hxa with hx|hx <;> omega
      · change rho+2*(v-(v-b))-1+(x.2-(rho+2*b-1))=x.2
        rcases hxb with hx|hx <;> omega

theorem exact_round_clip_card {lam rho u v T e h:ℕ}
    (hlam:lam≤1) (hrho:rho≤1) (he:e≤1) (hh:h≤1)
    (hu:u≤T) (hv:v≤T) (hz:T<u+v) :
    let m:=u+v-T
    (exactRoundClip lam rho (lam+2*u-e) (rho+2*v-h) T).card+
        2*m*(m+1)+e*h =
      (lam+2*u-e+1)*(rho+2*v-h+1)+2*m*(e+h) := by
  classical
  dsimp only
  let L:=lam+2*u-e
  let R:=rho+2*v-h
  have hsplit : (exactRoundClip lam rho L R T).card+
      (exactRoundBad lam rho L R T).card=(phaseBox L R).card := by
    have h:=card_filter_add_card_filter_not (s:=phaseBox L R)
      (fun p=>marginRound lam p.1+marginRound rho p.2≤T)
    have heq : (phaseBox L R).filter (fun p=>¬ marginRound lam p.1+
        marginRound rho p.2≤T)=exactRoundBad lam rho L R T := by
      ext p
      simp [exactRoundBad,not_le]
    rw [heq] at h
    exact h
  rw [exact_bad_card hlam hrho he hh hu hv hz] at hsplit
  have hc := exactCodes_card (m:=u+v-T) (by omega) he hh
  have hbox : (phaseBox L R).card=(L+1)*(R+1) := by simp [phaseBox,card_product]
  rw [hbox] at hsplit
  change (exactRoundClip lam rho L R T).card+2*(u+v-T)*(u+v-T+1)+e*h=
      (L+1)*(R+1)+2*(u+v-T)*(e+h)
  omega

end SimonovitsSos
#print axioms SimonovitsSos.exact_round_clip_card
