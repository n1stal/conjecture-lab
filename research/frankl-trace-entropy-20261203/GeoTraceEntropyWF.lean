import GeoTraceWF
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false
namespace FranklGeo
open FranklWeighted FranklJoinImage
variable {V:Type} [Fintype V] [DecidableEq V]

theorem trace_inverse_sum (F:Finset (Finset V)) (H:Finset V) :
    (∑ A:↥F,1/((traceRows F H (A.val∩H)).card:ℝ)) =
       ((F.image (fun A=>A∩H)).card:ℝ) := by
  classical
  let T := F.image (fun A=>A∩H)
  have hmaps (A:Finset V) (hA:A∈F):A∩H∈T := Finset.mem_image.mpr ⟨A,hA,rfl⟩
  rw [Finset.sum_coe_sort F (fun A=>1/((traceRows F H (A∩H)).card:ℝ))]
  rw [←Finset.sum_fiberwise_of_maps_to hmaps (fun A=>1/((traceRows F H (A∩H)).card:ℝ))]
  have h (t:Finset V) (ht:t∈T) :
      (∑ A∈traceRows F H t,1/((traceRows F H (A∩H)).card:ℝ))=1 := by
    have he:∀ A∈traceRows F H t, (1:ℝ)/(traceRows F H (A∩H)).card=1/(traceRows F H t).card := by
      intro A hA; rw [(Finset.mem_filter.mp hA).2]
    have hne:(traceRows F H t).Nonempty := by
      obtain ⟨A,hA,rfl⟩:=Finset.mem_image.mp ht
      exact ⟨A,Finset.mem_filter.mpr ⟨hA,rfl⟩⟩
    have hpos:0<((traceRows F H t).card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
    rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]
    field_simp
  simp only [traceRows] at h ⊢
  rw [Finset.sum_congr rfl h]
  simp [T]

/-- Exact finite entropy lower bound by counting trace cells and the
elementary inequality log x <= x-1 (no measure-theory machinery). -/
theorem conditional_log_lower (F:Finset (Finset V)) (hn:F.Nonempty) (H:Finset V) :
    Real.log (F.card:ℝ)-Real.log ((F.image (fun A=>A∩H)).card:ℝ) ≤
      (∑ A:↥F,Real.log ((traceRows F H (A.val∩H)).card:ℝ))/F.card := by
  classical
  let N:ℝ := F.card
  let K:ℝ := (F.image (fun A=>A∩H)).card
  let n (A:↥F):ℝ := (traceRows F H (A.val∩H)).card
  have hN:0<N := by dsimp [N]; exact_mod_cast Finset.card_pos.mpr hn
  have hK:0<K := by dsimp [K]; exact_mod_cast Finset.card_pos.mpr (hn.image _)
  have hpos (A:↥F):0<n A := by
    dsimp [n]
    rw [←private_card]
    exact_mod_cast Finset.card_pos.mpr (private_nonempty F H A)
  have h (A:↥F) : Real.log N-Real.log K-Real.log (n A) ≤ N/K*(1/n A)-1 := by
    have h' := Real.log_le_sub_one_of_pos (div_pos (div_pos hN hK) (hpos A))
    rw [Real.log_div (by positivity) (hpos A).ne',Real.log_div hN.ne' hK.ne'] at h'
    convert h' using 1; ring
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun A _=>h A)
  have hi : ∑ A:↥F,1/n A=K := trace_inverse_sum F H
  change Real.log N-Real.log K ≤ (∑ A:↥F,Real.log (n A))/N
  rw [le_div_iff₀ hN]
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,←Finset.mul_sum,hi] at hh
  have he : N/K*K=N := by field_simp
  change (N*Real.log N-N*Real.log K-∑ A:↥F,Real.log (n A))≤N/K*K-N*1 at hh
  rw [he] at hh
  nlinarith

theorem trace_count_cap (F:Finset (Finset V)) (H:Finset V) :
    (F.image (fun A=>A∩H)).card≤2^H.card := by
  rw [←Finset.card_powerset]
  apply Finset.card_le_card
  intro t ht
  obtain ⟨A,_,rfl⟩:=Finset.mem_image.mp ht
  exact Finset.mem_powerset.mpr Finset.inter_subset_right

/-- Improved frequency-count propagation: the high-coordinate trace
rank carries at least (c−p)/(1−p) of total binary log-cardinality. -/
theorem frequency_count_stronger (noEmpty:Bool) (c p:ℝ) (hc:0<c) (hc1:c<1)
    (hp:0≤p) (hpc:p<c) (hu:UniformBound noEmpty c)
    (F:Finset (Finset V)) (hF:UnionClosed F) (hn:F.Nonempty) (H:Finset V)
    (hrare:∀ x∉H,rate F x≤p) :
    ((c-p)/(1-p))*Real.log (F.card:ℝ) ≤ (H.card:ℝ)*Real.log 2 := by
  have hlog := trace_rank_constraint noEmpty c p hc hc1 hp hpc hu F hF hn H hrare F.card
    (fun _=>Finset.card_filter_le _ _)
  have hlo := conditional_log_lower F hn H
  have hK := Real.log_le_log
      (show 0<((F.image (fun A=>A∩H)).card:ℝ) by exact_mod_cast Finset.card_pos.mpr (hn.image _))
      (show ((F.image (fun A=>A∩H)).card:ℝ)≤((2^H.card:ℕ):ℝ) by exact_mod_cast trace_count_cap F H)
  rw [Nat.cast_pow,Real.log_pow] at hK
  norm_num at hK
  have hp1:0<1-p := by linarith
  have he: (c-p)/(1-p)=1-(1-c)/(1-p) := by field_simp; ring
  rw [he,sub_mul,one_mul]
  linarith

#print axioms conditional_log_lower
#print axioms frequency_count_stronger
end FranklGeo
