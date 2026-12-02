module
public import UnboundedBasics
public import UnboundedSmallGram
@[expose] public section
namespace QuantumCover
noncomputable section
open Finset
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2000000
def radicalExp (d e:ℕ):ℕ:=2*d*d+d+imgFiberExp d-40*d*e
theorem radical_exponent_bound (d e l a:ℕ)
    (he:1≤e) (hed:100*e≤d) (ha:a≤d+e) (hla:l≤a)
    (hl2:2*l≤d) (hel:3*e≤l) (hls:100*d*e≤l*l) :
    2*d*d+d+l*(a-l)+l+2*l+2*gramExp d l+
      (gramExp (2*d-(l-3*e)) a-gramExp (2*d-(l-3*e)) l)+
      frameFiberExp d a ≤ radicalExp d e := by
  let q:=l-3*e
  let n:=2*d-q
  have hq:q+3*e=l:=by dsimp [q];omega
  have hn:n+q=2*d:=by dsimp [n];omega
  have hal:a≤n:=by omega
  have hll:l≤n:=by omega
  have had:a≤2*d:=by omega
  have hld:l≤d:=by omega
  have hE1:=gramExp_double d l hld
  have hE2:=gramExp_double n a hal
  have hE3:=gramExp_double n l hll
  have hE4:=gramExp_double (2*d) a had
  have hE5:=gramExp_double d d (le_refl _)
  have hE6:=gramExp_double (2*d) (2*d) (le_refl _)
  have hM1:=gramExp_mono n hla
  have hM2:=gramExp_mono (2*d) had
  have hsub1:gramExp n a-gramExp n l+gramExp n l=gramExp n a:=by omega
  have hsub2:gramExp (2*d) (2*d)-gramExp (2*d) a+gramExp (2*d) a=gramExp (2*d) (2*d):=by omega
  have hLA:a-l+l=a:=by omega
  have hLpred:l*(l-1)+l=l*l:=by
    by_cases h:l=0
    · simp [h]
    · have hh:l-1+1=l:=by omega
      calc
        _=l*(l-1)+l*1:=by simp
        _=l*(l-1+1):=by rw [Nat.mul_add]
        _=_:=by rw [hh]
  have hApred:a*(a-1)+a=a*a:=by
    by_cases h:a=0
    · simp [h]
    · have hh:a-1+1=a:=by omega
      calc
        _=a*(a-1)+a*1:=by simp
        _=a*(a-1+1):=by rw [Nat.mul_add]
        _=_:=by rw [hh]
  have hidentity:
      2*(2*d*d+d+l*(a-l)+l+2*l+2*gramExp d l+
        (gramExp n a-gramExp n l)+frameFiberExp d a)+l*l =
      2*(2*d*d+d+imgFiberExp d)+6*e*(a-l)+7*l:=by
    unfold frameFiberExp imgFiberExp
    nlinarith only [hE1,hE2,hE3,hE4,hE5,hE6,hsub1,hsub2,hLpred,hApred,congrArg (fun v:ℕ=>v*a) hn,congrArg (fun v:ℕ=>v*l) hn,
      congrArg (fun v:ℕ=>v*(a-l)) hq,congrArg (fun v:ℕ=>q*v) hLA,
      congrArg (fun v:ℕ=>l*v) hLA]
  have hpos1:6*e*(a-l)≤7*d*e:=by
    have h1:100*a≤101*d:=by omega
    have hp:=Nat.mul_le_mul_left e h1
    have hs:6*e*(a-l)≤6*e*a:=Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    nlinarith only [hp,hs]
  have hpos2:7*l≤4*d*e:=by
    have hp:=Nat.mul_le_mul_left d he
    nlinarith only [hp,hl2]
  have hmain:
      2*(2*d*d+d+l*(a-l)+l+2*l+2*gramExp d l+
        (gramExp n a-gramExp n l)+frameFiberExp d a)+80*d*e≤
      2*(2*d*d+d+imgFiberExp d):=by
    nlinarith only [hidentity,hpos1,hpos2,hls]
  unfold radicalExp
  change 2*d*d+d+l*(a-l)+l+2*l+2*gramExp d l+
      (gramExp n a-gramExp n l)+frameFiberExp d a≤_
  exact Nat.le_sub_of_add_le (by nlinarith only [hmain])
theorem slack_projection_margin (d e:ℕ) (hd:1≤d) (hed:100*e≤d)
    (he2:20*d≤e*e) : slackProjectionExp d e+3*d+2≤groupExp d-2 := by
  have he:e≤d:=by omega
  have hs:e*e≤d*d:=Nat.mul_le_mul he he
  have hsub:2*d*d+d-e^2+e*e=2*d*d+d:=by rw [pow_two];exact Nat.sub_add_cancel (by nlinarith)
  have hi:=imgFiberExp_double d
  have hg:=groupExp_lower_double d hd
  have hh:2*(slackProjectionExp d e+3*d+2+2)≤2*groupExp d:=by
    unfold slackProjectionExp
    nlinarith
  omega
theorem radical_margin (d e:ℕ) (hd:1≤d) (he:1≤e) (hed:100*e≤d) :
    radicalExp d e+6*d+4≤groupExp d-2 := by
  have hp:=Nat.mul_le_mul_left d hed
  have hsub:2*d*d+d+imgFiberExp d-40*d*e+40*d*e=2*d*d+d+imgFiberExp d:=by
    apply Nat.sub_add_cancel
    nlinarith
  have hi:=imgFiberExp_double d
  have hg:=groupExp_lower_double d hd
  have he':d≤d*e:=by simpa using Nat.mul_le_mul_left d he
  have hh:2*(radicalExp d e+6*d+4+2)≤2*groupExp d:=by
    unfold radicalExp
    nlinarith
  omega
variable {d:ℕ}
def SlackProjBadIndex (O:DotIso (Site d)) (e:ℕ) (i:ProjIndex d):Prop:=
  slackProjBad O e i.1 i.2
def RadicalBadIndex (O:DotIso (Site d)) (e l:ℕ) (i:BalIndex d):Prop:=
  RadicalBad O e l i.1 i.2.1 i.2.2
theorem slack_bad_total (e:ℕ) (hd:1≤d) (hed:100*e≤d) (he2:20*d≤e*e) :
    Nat.card {O:DotIso (Site d) // ∃i:ProjIndex d,SlackProjBadIndex O e i}≤2^(groupExp d-2) := by
  have h:=card_union_events (fun O i=>SlackProjBadIndex O e i) (2^(slackProjectionExp d e))
    (fun i=>slack_projection_event_count e i.1 i.2)
  rw [card_proj_index] at h
  have h2:(3*2^(3*d))*2^(slackProjectionExp d e)≤2^(slackProjectionExp d e+3*d+2):=by
    calc
      _≤(2^2*2^(3*d))*2^(slackProjectionExp d e):=by gcongr;decide
      _=_:=by rw [←pow_add,←pow_add];congr 1;omega
  exact h.trans (h2.trans (Nat.pow_le_pow_right (by decide) (slack_projection_margin d e hd hed he2)))
theorem radical_bad_total (e l:ℕ) (hd:1≤d) (he:1≤e) (hed:100*e≤d)
    (hR:∀ m i j,Nat.card {O:DotIso (Site d) // RadicalBad O e l m i j}≤2^(radicalExp d e)):
    Nat.card {O:DotIso (Site d) // ∃i:BalIndex d,RadicalBadIndex O e l i}≤2^(groupExp d-2) := by
  have h:=card_union_events (fun O i=>RadicalBadIndex O e l i) (2^(radicalExp d e))
    (fun i=>hR i.1 i.2.1 i.2.2)
  have h2:(9*2^(6*d))*2^(radicalExp d e)≤2^(radicalExp d e+6*d+4):=by
    calc
      _≤(2^4*2^(6*d))*2^(radicalExp d e):=by gcongr;decide
      _=_:=by rw [←pow_add,←pow_add];congr 1;omega
  exact h.trans ((Nat.mul_le_mul_right _ (card_bal_index d)).trans
    (h2.trans (Nat.pow_le_pow_right (by decide) (radical_margin d e hd he hed))))
theorem exists_slack_radical_good (e l:ℕ) (hd:1≤d) (he:1≤e) (hed:100*e≤d) (he2:20*d≤e*e)
    (hR:∀ m i j,Nat.card {O:DotIso (Site d) // RadicalBad O e l m i j}≤2^(radicalExp d e)):
    ∃ O:DotIso (Site d),SlackGood O e ∧ RadicalGood O e l := by
  classical
  have hgroup:2^(groupExp d)≤Nat.card (DotIso (Site d)):=by
    simpa [groupExp,Site] using card_dotIso_lower (V:=Site d) (by simp [Site];omega)
  have hp:=slack_bad_total (d:=d) e hd hed he2
  have hb:=radical_bad_total (d:=d) e l hd he hed hR
  let A:Type _:={O:DotIso (Site d) // ∃i:ProjIndex d,SlackProjBadIndex O e i}
  let B:Type _:={O:DotIso (Site d) // ∃i:BalIndex d,RadicalBadIndex O e l i}
  by_contra hn
  have bad:∀ O:DotIso (Site d),(∃i:ProjIndex d,SlackProjBadIndex O e i) ∨
      (∃i:BalIndex d,RadicalBadIndex O e l i):=by
    intro O
    have h:¬(SlackGood O e ∧ RadicalGood O e l):=fun h=>hn ⟨O,h⟩
    rcases not_and_or.mp h with hp'|hb'
    · left
      unfold SlackGood at hp'
      push Not at hp'
      obtain ⟨i,T,hh⟩:=hp'
      exact ⟨(i,T),not_le_of_gt hh⟩
    · right
      unfold RadicalGood at hb'
      push Not at hb'
      obtain ⟨m,i,j,hh⟩:=hb'
      exact ⟨(m,i,j),hh⟩
  let f:DotIso (Site d)→A⊕B:=fun O=>
    if h:∃ i:ProjIndex d,SlackProjBadIndex O e i then Sum.inl ⟨O,h⟩
    else Sum.inr ⟨O,(bad O).resolve_left h⟩
  have hi:Function.Injective f:=by
    let recov:A⊕B→DotIso (Site d):=Sum.elim Subtype.val Subtype.val
    have h:Function.LeftInverse recov f:=by intro O;simp [f,recov];split <;> rfl
    exact h.injective
  have hc:=Nat.card_le_card_of_injective f hi
  rw [Nat.card_sum] at hc
  change Nat.card A≤_ at hp
  change Nat.card B≤_ at hb
  have hh:=hc.trans (Nat.add_le_add hp hb)
  have hg2:2≤groupExp d:=by
    have h:=groupExp_lower_double d hd
    have hde:100≤d:=by omega
    nlinarith
  have hpow:2^(groupExp d)=4*2^(groupExp d-2):=by
    calc
      _=2^(groupExp d-2+2):=congrArg (fun n:ℕ=>2^n) (by omega)
      _=_:=by rw [pow_add];ring
  have hz:0<2^(groupExp d-2):=by positivity
  omega
def gapT (k:ℕ):ℕ:=2*k+4
def gapE (k:ℕ):ℕ:=3000*(gapT k)^2
def gapD (k:ℕ):ℕ:=100*(gapT k)^2*gapE k
def gapL (k:ℕ):ℕ:=100*(gapT k)*gapE k
theorem gap_parameters (k:ℕ) :
    1≤gapD k ∧ 1≤gapE k ∧ 100*gapE k≤gapD k ∧ 20*gapD k≤gapE k*gapE k ∧
    100*gapD k*gapE k≤gapL k*gapL k ∧ 3*gapE k≤gapL k ∧ 2*gapL k≤gapD k ∧
    gapE k+k*gapL k<gapD k := by
  let t:=gapT k
  let e:=gapE k
  have ht:4≤t:=by dsimp [t,gapT];omega
  have hkt:2*k+4=t:=rfl
  have he:e=3000*t^2:=rfl
  have h1:1≤e:=by nlinarith
  have ht2:1≤t*t:=by nlinarith
  have hte:1≤t*e:=by nlinarith
  have htke:t*t≥2*k*t+4*t:=by nlinarith
  refine ⟨?_,h1,?_,?_,?_,?_,?_,?_⟩
  · unfold gapD
    change 1≤100*t^2*e
    nlinarith
  · unfold gapD
    change 100*e≤100*t^2*e
    have hh:=Nat.mul_le_mul_right (100*e) ht2
    nlinarith
  · unfold gapD
    change 20*(100*t^2*e)≤e*e
    have hh:=congrArg (fun x:ℕ=>x*e) he
    nlinarith
  · unfold gapD gapL
    change 100*(100*t^2*e)*e≤(100*t*e)*(100*t*e)
    ring_nf
    exact le_rfl
  · unfold gapL
    change 3*e≤100*t*e
    have h:=Nat.mul_le_mul_right e ht
    nlinarith
  · unfold gapD gapL
    change 2*(100*t*e)≤100*t^2*e
    have h:=Nat.mul_le_mul_right (t*e) ht
    nlinarith
  · unfold gapD gapL
    change e+k*(100*t*e)<100*t^2*e
    have h:=Nat.mul_le_mul_right e htke
    have hh:=Nat.mul_le_mul_left e ht
    nlinarith
#print axioms radical_exponent_bound
#print axioms exists_slack_radical_good
#print axioms gap_parameters
end
end QuantumCover
