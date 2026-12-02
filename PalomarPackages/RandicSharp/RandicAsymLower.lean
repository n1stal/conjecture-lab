module
public import RandicGap
public import RandicAsymScalar
public import CoreSolution

@[expose] public section
namespace AkbariRandic
open Finset
noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G:SimpleGraph V) [DecidableRel G.Adj]

theorem asym_lower_quant (M:Finset (V×V)) (hM:IsMatching G M) (q T:ℝ) (N:ℕ)
    (hq:0<q) (hk:(M.card:ℝ)=q^3) (hT:10000≤T) (hN:0<N)
    (hlarge:T^(4*N+3)<q^2) (hR:randic G≤3*q^2) :
    (sharpConst-24*(36/T)-18*(6/Real.sqrt T+36/N+1296/T))*q^2≤randic G := by
  have hTpos : 0<T := by linarith
  have hT1 : 1≤T := by linarith
  have hNpos : 0<(N:ℝ) := by exact_mod_cast hN
  have hsqT : 100≤Real.sqrt T := by
    have h:=Real.sqrt_le_sqrt hT
    rw [show (10000:ℝ)=100^2 by norm_num,Real.sqrt_sq (by norm_num)] at h
    exact h
  have hsqTpos : 0<Real.sqrt T := by positivity
  have hm : ((edges G).card:ℝ)≤18*q^4 := by
    have h:=edge_count_bound G
    have hh := (sq_le_sq₀ (randic_nonneg G) (by positivity:0≤3*q^2)).mpr hR
    nlinarith
  obtain ⟨i,hi,hgap⟩:=gap_select G q T N hq hT1 hN
  let l:=q*T^(2*i+1)
  let b:=q*T^(2*i+3)
  let h:=q^3/T^(2*i+2)
  let L:=degreeLow G l
  let H:=high G h
  let a:ℝ:=(between G L H).card
  let j:ℝ:=(lowMatching M L).card
  let DL:=mass G L
  let DH:=mass G H
  let δ:ℝ:=36/T
  let e:ℝ:=6/Real.sqrt T+36/N+1296/T
  have hl : 0<l := by dsimp [l]; positivity
  have hb : 0<b := by dsimp [b]; positivity
  have hh : 0<h := by dsimp [h]; positivity
  have hlb : l≤b := by
    unfold l b
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT1 (by omega:2*i+1≤2*i+3)) hq.le
  have hlT : q*T≤l := by
    unfold l
    have hp:T^1≤T^(2*i+1) := pow_le_pow_right₀ hT1 (by omega)
    rw [pow_one] at hp
    exact mul_le_mul_of_nonneg_left hp hq.le
  have hlH : l<h := by
    have hp : T^(4*i+3)<q^2 :=
      (pow_le_pow_right₀ hT1 (by omega:4*i+3≤4*N+3)).trans_lt hlarge
    unfold l h
    apply (lt_div_iff₀ (pow_pos hTpos _)).2
    rw [mul_assoc,←pow_add,show 2*i+1+(2*i+2)=4*i+3 by omega]
    calc
      q*T^(4*i+3) < q*q^2 := mul_lt_mul_of_pos_left hp hq
      _ = _ := by ring
  have hlh : l*h=q^4/T := by
    dsimp [l,h]
    rw [show 2*i+2=(2*i+1)+1 by omega,pow_succ]
    field_simp
    ring
  have hbh : b*h=q^4*T := by
    dsimp [b,h]
    rw [show 2*i+3=(2*i+2)+1 by omega,pow_succ]
    field_simp
  have hdis : Disjoint L H := low_high_disjoint G hlH
  have hδ0 : 0≤δ := by dsimp [δ]; positivity
  have hδ : δ≤1/2 := by
    dsimp [δ]
    exact (div_le_iff₀ hTpos).2 (by linarith)
  have he0 : 0≤e := by dsimp [e]; positivity
  have ha0 : 0≤a := by positivity
  have hj0 : 0≤j := by positivity
  have hgap' : mass G (gap G l b)≤36*q^4/N := by
    have hg : mass G (gap G l b)≤2*((edges G).card:ℝ)/N := hgap
    exact hg.trans (div_le_div_of_nonneg_right (by linarith) hNpos.le)
  have hcount : ((above G l).card:ℝ)*l≤36*q^4 := (count_above G l).trans (by linarith)
  have hcount' : ((above G l).card:ℝ)≤δ*q^3 := by
    have ha : 0≤((above G l).card:ℝ) := by positivity
    have hp:= (mul_le_mul_of_nonneg_left hlT ha).trans hcount
    dsimp [δ]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hTpos).2
    apply le_of_mul_le_mul_right (a:=q) ?_ hq
    nlinarith only [hp]
  have hj : (1-δ)*q^3≤j := by
    have hc : (M.card:ℝ)≤j+((above G l).card:ℝ) := by
      have h0:=lowMatching_card G hM L
      rw [show L=degreeLow G l by rfl,low_compl G l] at h0
      change (M.card:ℝ)≤((lowMatching M (degreeLow G l)).card:ℝ)+((above G l).card:ℝ)
      exact_mod_cast h0
    rw [hk] at hc
    nlinarith only [hc,hcount']
  have hjhalf : q^3/2≤j := by
    have hh' : q^3/2≤(1-δ)*q^3 := by
      have hpos:0≤q^3 := by positivity
      nlinarith [mul_nonneg hpos (show 0≤1/2-δ by linarith)]
    exact hh'.trans hj
  have hsq : Real.sqrt (l*h)=q^2/Real.sqrt T := by
    rw [hlh,Real.sqrt_div (by positivity)]
    congr 1
    rw [show q^4=(q^2)^2 by ring,Real.sqrt_sq (by positivity)]
  have hDL : DL≤a+6*q^4/Real.sqrt T := by
    have hh':DL≤a+2*randic G*Real.sqrt (l*h) := mass_low_bound G l h hl hh
    rw [hsq] at hh'
    have hp:=mul_le_mul_of_nonneg_right (show 2*randic G≤6*q^2 by linarith)
      (show 0≤q^2/Real.sqrt T by positivity)
    exact hh'.trans (by linarith [show 6*q^2*(q^2/Real.sqrt T)=6*q^4/Real.sqrt T by ring])
  have hHcnt : ((high G h).card:ℝ)*h≤36*q^4 := (count_high G h).trans (by linarith)
  have hBcnt : ((above G b).card:ℝ)*b≤36*q^4 := (count_above G b).trans (by linarith)
  have hcountHB : ((high G h).card:ℝ)*(above G b).card≤1296*q^4/T := by
    have hnn : 0≤((above G b).card:ℝ)*b := by positivity
    have hh':((high G h).card:ℝ)*h*(((above G b).card:ℝ)*b)≤(36*q^4)*(36*q^4) :=
      mul_le_mul hHcnt hBcnt hnn (by positivity)
    have hprod : ((high G h).card:ℝ)*(above G b).card*(b*h)≤1296*q^8 := by
      nlinarith only [hh']
    rw [hbh] at hprod
    apply (le_div_iff₀ hTpos).2
    apply le_of_mul_le_mul_right (a:=q^4) ?_ (by positivity)
    nlinarith only [hprod]
  have hDH : DH≤a+(36/N+1296/T)*q^4 := by
    have h0:DH≤a+mass G (gap G l b)+((high G h).card:ℝ)*(above G b).card :=
      mass_high_bound G l b h hlb
    linarith [show (36/(N:ℝ)+1296/T)*q^4=36*q^4/N+1296*q^4/T by ring]
  have hLpos : 0<DL := by
    have hjpos:0<j := lt_of_lt_of_le (by positivity) hjhalf
    obtain ⟨p,hp⟩ : (lowMatching M L).Nonempty := by
      apply card_pos.mp
      change 0<((lowMatching M L).card:ℝ) at hjpos
      exact_mod_cast hjpos
    have hpL := (mem_filter.mp hp).2.1
    have hpa := ((mem_edges G p).mp ((lowMatching_match G hM L).1 hp)).1
    have hdeg : 0<(G.degree p.1:ℝ) := by exact_mod_cast hpa.degree_pos_left
    change 0<∑ v∈L,(G.degree v:ℝ)
    exact lt_of_lt_of_le hdeg (single_le_sum (f:=fun v=>(G.degree v:ℝ)) (fun _ _=>by positivity) hpL)
  have hloww : 2*j^2/DL≤∑ p∈lowMatching M L,weight G p :=
    low_matching_weight G (lowMatching_match G hM L) L
      (fun p hp=>(mem_filter.mp hp).2) hLpos
  have hlowtot : (∑ p∈lowMatching M L,weight G p)≤randic G :=
    sum_le_sum_of_subset_of_nonneg ((lowMatching_match G hM L).1) (fun p _ _=>weight_nonneg G p)
  have hDLlow : q^4/6≤DL := by
    have hp:= (div_le_iff₀ hLpos).mp (hloww.trans (hlowtot.trans hR))
    have hsqj := (sq_le_sq₀ (show 0≤q^3/2 by positivity) hj0).mpr hjhalf
    apply le_of_mul_le_mul_right (a:=q^2) ?_ (by positivity)
    nlinarith only [hp,hsqj]
  have hsmall : 6*q^4/Real.sqrt T<q^4/6 := by
    apply (div_lt_iff₀ hsqTpos).2
    have hp:0<q^4 := by positivity
    nlinarith [mul_nonneg hp.le (show 0≤Real.sqrt T-100 by linarith)]
  have hapos : 0<a := by linarith only [hDL,hDLlow,hsmall]
  have hHpos : 0<DH := by
    have h0:DH=a+((between G H (univ\L)).card:ℝ) := by
      change mass G H=((between G L H).card:ℝ)+((between G H (univ\L)).card:ℝ)
      rw [mass_split G H L,between_card_symm G H L]
    have hn:0≤((between G H (univ\L)).card:ℝ) := by positivity
    linarith
  have hcross : (Real.sqrt a)^3/Real.sqrt (DL*DH)≤∑ p∈between G L H,weight G p :=
    between_weight_lb G L H hLpos hHpos
  have hbound : 2*j^2/DL+(Real.sqrt a)^3/Real.sqrt (DL*DH)≤randic G :=
    (add_le_add hloww hcross).trans (combined_weight G hM L H hdis)
  have hLa : DL≤a+e*q^4 := by
    dsimp [e]
    have hEq : (6/Real.sqrt T+36/(N:ℝ)+1296/T)*q^4 =
        6*q^4/Real.sqrt T+36*q^4/N+1296*q^4/T := by ring
    rw [hEq]
    have h1 : 0≤36*q^4/(N:ℝ) := by positivity
    have h2 : 0≤1296*q^4/T := by positivity
    linarith
  have hHa : DH≤a+e*q^4 := by
    dsimp [e]
    have hEq : (6/Real.sqrt T+36/(N:ℝ)+1296/T)*q^4 =
        6*q^4/Real.sqrt T+(36/N+1296/T)*q^4 := by ring
    rw [hEq]
    have h1 : 0≤6*q^4/Real.sqrt T := by positivity
    linarith
  exact asym_scalar q (randic G) a e δ j DL DH hq hR ha0 he0 hδ0 hδ hj hLpos hHpos hLa hHa hbound

end
end AkbariRandic
