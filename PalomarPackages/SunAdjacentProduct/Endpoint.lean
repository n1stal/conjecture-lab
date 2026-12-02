module
public import Extremal
@[expose] public section
namespace SunAdjacent
open List
set_option linter.unusedSimpArgs false

def endpointMaximum (n:ℕ):ℤ := (n:ℤ)*((n:ℤ)^2-1)/3

theorem dist_via_member (l:List ℕ)(a b v:ℕ)(ha:l.head?=some a)(hb:l.getLast?=some b)(hv:v∈l):
    distance a v+distance v b≤edgeTotal distance l := by
  obtain ⟨p,q,rfl,_⟩:=List.eq_append_cons_of_mem hv
  rw [edgeTotal_split]
  have hhead:(p++[v]).head?=some a:=by
    cases p <;> simpa using ha
  have hlast:(v::q).getLast?=some b:=by
    rw [←show (p++v::q).getLast?=(v::q).getLast? from by cases q <;> simp [List.getLast?_append,List.getLast?_cons]]
    exact hb
  have h1:=distance_lower (p++[v]) a v hhead (by simp)
  have h2:=distance_lower (v::q) v b rfl hlast
  exact add_le_add h1 h2

theorem endpoint_upper (n:ℕ)(hn:2≤n)(l:List ℕ)(hp:l.Perm (List.range' 1 n))
    (hb:l.getLast?=some n):score l≤endpointMaximum n := by
  have hlen:l.length=n:=by simpa using hp.length_eq
  have hmem (x:ℕ):x∈l↔1≤x∧x≤n:=hp.mem_iff.trans mem_range_one
  have h1:1∈l:=(hmem _).mpr (by omega)
  have hne:l≠[]:=by intro he; rw [he] at h1; simp at h1
  have hex:∃ a:ℕ,l.head?=some a:=by cases l with | nil=>contradiction | cons a l=>exact ⟨a,rfl⟩
  obtain ⟨a,ha⟩:=hex
  have hA:a∈l:=List.mem_of_mem_head? ha
  have ha1:1≤a:=(hmem _).mp hA |>.1
  have hs:6*sumSq l=(n:ℤ)*(n+1)*(2*n+1):=by rw [perm_sumSq hp,sumSq_range]
  have hsq:=distance_total_sq l hne (hp.nodup_iff.mpr List.nodup_range').isChain
  have hdist:=dist_via_member l a n 1 ha hb h1
  have hdist':(a:ℤ)+(n:ℤ)-2≤edgeTotal distance l:=by
    unfold distance at hdist
    have hA':(1:ℤ)≤a:=by exact_mod_cast ha1
    have hN':(1:ℤ)≤n:=by exact_mod_cast (show 1≤n by omega)
    simp only [Nat.cast_one,abs_of_nonneg (sub_nonneg.mpr hA'),abs_of_nonpos (sub_nonpos.mpr hN')] at hdist
    change (a:ℤ)-1+-(1-(n:ℤ))≤edgeTotal distance l at hdist
    linarith
  have hId:=diff_sq_identity l a n ha hb
  rw [hlen] at hsq
  have hplus:0≤(a:ℤ)^2+3*a-4:=by
    have hA':(1:ℤ)≤a:=by exact_mod_cast ha1
    nlinarith [mul_nonneg (show (0:ℤ)≤(a:ℤ)-1 by omega) (show (0:ℤ)≤a+4 by omega)]
  have hu:3*score l≤(n:ℤ)*((n:ℤ)^2-1):=by nlinarith
  unfold endpointMaximum
  omega

theorem pow_two_le_distinct {i j:ℕ}(h:i<j):(2:ℤ)^(i+1)≤(2:ℤ)^j :=
  pow_le_pow_right₀ (by norm_num) (by omega)

theorem endpoint_power_unique (n:ℕ)(hn:2≤n)(i j:ℕ)
    (hi:∃ l:List ℕ,l.Perm (List.range' 1 n)∧l.getLast?=some n∧score l=(2:ℤ)^i)
    (hj:∃ l:List ℕ,l.Perm (List.range' 1 n)∧l.getLast?=some n∧score l=(2:ℤ)^j):i=j := by
  obtain ⟨l,hl,hL,hs⟩:=hi
  obtain ⟨r,hr,hR,ht⟩:=hj
  have hlowL:= (extremal_bounds n hn l hl).1
  have hlowR:= (extremal_bounds n hn r hr).1
  have hhiL:=endpoint_upper n hn l hl hL
  have hhiR:=endpoint_upper n hn r hr hR
  have hg: endpointMaximum n<2*minimumScore n:=by
    unfold endpointMaximum minimumScore
    have hN:(2:ℤ)≤n:=by exact_mod_cast hn
    have hcal: (n:ℤ)*((n:ℤ)^2-1)=(n:ℤ)^3-n:=by ring
    rw [hcal]
    omega
  rw [hs] at hlowL hhiL
  rw [ht] at hlowR hhiR
  rcases lt_trichotomy i j with h|h|h
  · have hh:=pow_two_le_distinct h
    rw [pow_succ] at hh
    omega
  · exact h
  · have hh:=pow_two_le_distinct h
    rw [pow_succ] at hh
    omega

#print axioms endpoint_power_unique
end SunAdjacent
