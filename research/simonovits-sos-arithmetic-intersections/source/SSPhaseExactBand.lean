module
public import SSPhaseExactParityGate

@[expose] public section
namespace SimonovitsSos
open Finset
open scoped Classical

/-- Rational closed band containing the irrational transition and
bounded a fixed distance away from all exceptional directions. -/
def ExactPhaseBand (X s:ℕ) : Prop :=
  1000≤X ∧ 17*X≤100*s ∧ 100*s≤18*X

lemma exactPhaseBand_room {X s:ℕ} (h:ExactPhaseBand X s) : 3*s+100≤X := by
  obtain ⟨_,_,_⟩:=h
  omega

lemma exactPhaseBand_params {X s lam rho e h:ℕ} (hb:ExactPhaseBand X s)
    (hl:lam≤1) (hr:rho≤1) (he:e≤1) (hh:h≤1) :
    phaseExactT X s lam rho < phaseExactZ X s lam rho e h ∧
    phaseExactZ X s lam rho e h+4≤2*phaseExactT X s lam rho := by
  obtain ⟨_,_,_⟩:=hb
  unfold phaseExactT phaseExactZ
  omega

lemma exactPhaseBand_best_gt_small {X s lam rho:ℕ} (hb:ExactPhaseBand X s)
    (hl:lam≤1) (hr:rho≤1) :
    20*((phaseExactT X s lam rho:ℤ)+2)^2 <
      phaseExactInterval16 X s+phaseExactR X s := by
  obtain ⟨hX,hlo,hhi⟩:=hb
  let T:=phaseExactT X s lam rho
  let U:ℤ:=(X:ℤ)-(s:ℤ)
  have hT : (T:ℤ)≥0 := by positivity
  have hu:0≤U := by dsimp [U];omega
  have h1 : 100*((T:ℤ)+2)≤34*(X:ℤ) := by dsimp [T,phaseExactT];omega
  have h2 : 82*(X:ℤ)≤100*U := by dsimp [U];omega
  have h3 : 100*((s:ℤ)+1)≤19*(X:ℤ) := by omega
  have hs1:=pow_le_pow_left₀ (show 0≤100*((T:ℤ)+2) by omega) h1 2
  have hs2:=pow_le_pow_left₀ (show 0≤82*(X:ℤ) by positivity) h2 2
  have hs3:=pow_le_pow_left₀ (show 0≤100*((s:ℤ)+1) by positivity) h3 2
  have hP : phaseExactP X s≤2 := by unfold phaseExactP;omega
  have hP' : 0≤4-(phaseExactP X s:ℤ) ∧ 4-(phaseExactP X s:ℤ)≤4 := by omega
  have hP2:=pow_le_pow_left₀ hP'.1 hP'.2 2
  have hC:= (phaseExactC_bounds X s).1
  have hmod:(((X-s)%2:ℕ):ℤ)≤1 := by omega
  have hN : 1000≤(X:ℤ) := by omega
  have hN2:=pow_le_pow_left₀ (show (0:ℤ)≤1000 by decide) hN 2
  have hSq:=sq_nonneg ((X:ℤ)-3*(s:ℤ)+4-(phaseExactP X s:ℤ))
  unfold phaseExactInterval16 phaseExactR phaseExactD
  change 20*((T:ℤ)+2)^2 <
    4*((U+2)^2-(((X-s)%2:ℕ):ℤ))+
      (((X:ℤ)-3*(s:ℤ)+4-(phaseExactP X s:ℤ))^2-8*((s:ℤ)+1)^2+
      (phaseExactC X s+8-(4-(phaseExactP X s:ℤ))^2))
  nlinarith only [hs1,hs2,hs3,hP2,hC,hmod,hN2,hSq,hu]

lemma phaseExact_raw_card {lam rho u v T e h:ℕ}
    (hl:lam≤1) (hr:rho≤1) (he:e≤1) (hh:h≤1)
    (hu:u≤T) (hv:v≤T) (hz:T<u+v) :
    16*(((exactRoundClip lam rho (lam+2*u-e) (rho+2*v-h) T).card+
      (T-v+1)*(T-u+1):ℕ):ℤ)=
    phaseExactRaw16 T u v (lam+1-e) (rho+1-h) e h := by
  have hclip := exact_round_clip_card hl hr he hh hu hv hz
  dsimp at hclip
  let m:=u+v-T
  let L:=lam+2*u-e
  let R:=rho+2*v-h
  let c:=lam+1-e
  let d:=rho+1-h
  have hm:(m:ℤ)=(u:ℤ)+(v:ℤ)-(T:ℤ) := by dsimp [m];omega
  have hL:(L:ℤ)+1=2*(u:ℤ)+(c:ℤ) := by dsimp [L,c];omega
  have hR:(R:ℤ)+1=2*(v:ℤ)+(d:ℤ) := by dsimp [R,d];omega
  have hTu:((T-u:ℕ):ℤ)=(T:ℤ)-(u:ℤ) := by omega
  have hTv:((T-v:ℕ):ℤ)=(T:ℤ)-(v:ℤ) := by omega
  change (exactRoundClip lam rho L R T).card+2*m*(m+1)+e*h=
    (L+1)*(R+1)+2*m*(e+h) at hclip
  have hclip' : ((exactRoundClip lam rho L R T).card:ℤ)+2*(m:ℤ)*((m:ℤ)+1)+(e:ℤ)*(h:ℤ)=
    ((L:ℤ)+1)*((R:ℤ)+1)+2*(m:ℤ)*((e:ℤ)+(h:ℤ)) := by exact_mod_cast hclip
  rw [hm,hL,hR] at hclip'
  unfold phaseExactRaw16
  change 16*((((exactRoundClip lam rho L R T).card:ℕ):ℤ)+
    (((T-v+1)*(T-u+1):ℕ):ℤ))=_
  push_cast
  rw [hTu,hTv]
  nlinarith only [hclip']

lemma phaseExact_arm_score_le {X s lam rho u v e h A B:ℕ}
    (hb:ExactPhaseBand X s) (hl:lam≤1) (hr:rho≤1) (he:e≤1) (hh:h≤1)
    (hpar:(lam+rho)%2=X%2)
    (hu:u≤phaseExactT X s lam rho) (hv:v≤phaseExactT X s lam rho)
    (hLR:(lam+2*u-e)+(rho+2*v-h)≤X-s)
    (hA:A≤(exactRoundClip lam rho (lam+2*u-e) (rho+2*v-h)
      (phaseExactT X s lam rho)).card)
    (hB:B≤(phaseExactT X s lam rho-v+1)*(phaseExactT X s lam rho-u+1))
    (hz:phaseExactT X s lam rho<u+v) :
    16*((A+B:ℕ):ℤ)≤phaseExactInterval16 X s+phaseExactR X s := by
  let T:=phaseExactT X s lam rho
  let z:=phaseExactZ X s lam rho e h
  let c:=lam+1-e
  let d:=rho+1-h
  have hZ:u+v≤z := by
    have hposU:0<u := by omega
    have hposV:0<v := by omega
    obtain ⟨_,_,_⟩:=hb
    dsimp [z,phaseExactZ]
    omega
  have hroom : z+4≤2*T := (exactPhaseBand_params hb hl hr he hh).2
  have hc:c≤2 := by dsimp [c];omega
  have hd:d≤2 := by dsimp [d];omega
  have hg:=phaseExact_raw_card hl hr he hh hu hv hz
  have hcount : 16*((A+B:ℕ):ℤ)≤
      16*(((exactRoundClip lam rho (lam+2*u-e) (rho+2*v-h) T).card+
      (T-v+1)*(T-u+1):ℕ):ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left 16 (Nat.add_le_add hA hB)
  have hbalance:=phaseExact_balance_upper T u v c d e h hc hd
  have hmono:=phaseExact_score_mono_to T (u+v) z c d e h hZ hroom
  have hgate:=phaseExact_parity_upper (exactPhaseBand_room hb) hl hr he hh hpar
  rw [hg] at hcount
  exact hcount.trans (hbalance.trans (hmono.trans hgate))

end SimonovitsSos
#print axioms SimonovitsSos.phaseExact_arm_score_le
