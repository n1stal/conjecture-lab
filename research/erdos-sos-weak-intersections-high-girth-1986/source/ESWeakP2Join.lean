module
public import ESWeakP2Booster
public import ESWeakP2Concentration
public import ESWeakP2GraphBridge

@[expose] public section
namespace ErdosSos1986.P2
open Finset
open scoped Pointwise BigOperators Classical

theorem sumPower_three {Γ:Type*} [DecidableEq Γ] [AddCommGroup Γ] (B:Finset Γ) :
    sumPower B 3=B+B+B := by
  change (0:Finset Γ)+B+B+B=B+B+B
  rw [zero_add]

theorem zero_mem_sumPower {Γ:Type*} [DecidableEq Γ] [AddCommGroup Γ]
    {B:Finset Γ}(h:0∈B):∀d,0∈sumPower B d := by
  intro d
  induction d with
  | zero => simp [sumPower]
  | succ d ih =>
    rw [sumPower_succ]
    exact mem_add.mpr ⟨0,ih,0,h,by simp⟩

theorem singles_generate {n:ℕ} {S:Finset (Bits n)}
    (hs:∀i:Fin n,Pi.single i (1:ZMod 2)∈S)
    (X:Finset (Bits n))(hX:X.Nonempty)(hInv:∀s∈S,X+{s}=X) : X=univ := by
  classical
  obtain ⟨x,hx⟩:=hX
  have hstep (z:Bits n)(hz:z∈X)(s:Bits n)(hs':s∈S) : z+s∈X:=by
    rw [←hInv s hs']
    exact mem_add.mpr ⟨z,hz,s,by simp,rfl⟩
  ext y
  simp only [mem_univ,iff_true]
  let a:=y-x
  have hsum:(∑i:Fin n,Pi.single i (a i))=a:=by
    funext j
    simp only [Finset.sum_apply]
    exact Fintype.sum_pi_single j a
  have hrec:∀T:Finset (Fin n),x+(∑i∈T,Pi.single i (a i))∈X:=by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using hx
    | @insert i T hi ih =>
      rw [sum_insert hi]
      rcases bit_cases (a i) with h|h
      · simpa [h,Pi.single_zero] using ih
      · rw [h]
        have he:x+(Pi.single i (1:ZMod 2)+∑j∈T,Pi.single j (a j)) =
            (x+∑j∈T,Pi.single j (a j))+Pi.single i (1:ZMod 2):=by abel
        rw [he]
        exact hstep _ ih _ (hs i)
  have h:=hrec univ
  rw [hsum] at h
  dsimp [a] at h
  have he:x+(y-x)=y:=by abel
  rwa [he] at h

theorem dense_expansion_from_noise {n:ℕ} (S:Finset (Bits n))
    (hnoise:∀p:Fin n→ℚ,(∀i,0≤p i∧p i≤1)→(∑i,(p i)^2)≤noiseK →
      probNoise p (fun y=>y∉S)<noiseH) :
    ∀ A:Finset (Bits n),1/2-bumpEta≤density A→1/2+bumpEta≤density (A+S) := by
  intro A hA
  obtain ⟨Good,hGood,hpoint⟩:=small_noise_concentration A hA
  refine hGood.trans (density_mono ?_)
  intro x hx
  obtain ⟨p,hp,hK,hhit⟩:=hpoint x hx
  have hbad:=hnoise p hp hK
  have he:∃y:Bits n,x+y∈A ∧ y∈S:=by
    by_contra hn
    have hsub:probNoise p (fun y=>x+y∈A)≤probNoise p (fun y=>y∉S):=by
      unfold probNoise
      apply Finset.sum_le_sum
      intro y _
      by_cases ha:x+y∈A
      · have hy:y∉S:=fun h=>hn ⟨y,ha,h⟩
        simp [ha,hy]
      · by_cases hy:y∈S
        · simp [ha,hy]
        · simpa [ha,hy] using noiseMass_nonneg hp y
    exact (not_lt_of_ge hsub) (lt_trans hbad hhit)
  obtain ⟨y,hy,hys⟩:=he
  refine mem_add.mpr ⟨x+y,hy,y,hys,?_⟩
  funext i
  change (x i+y i)+y i=x i
  rcases bit_cases (y i) with h|h
  · simp [h]
  · rw [h,add_assoc,bit_add_one_one,add_zero]

theorem finite_half_gap_from_noise {n:ℕ} (hn:2≤n) (B F:Finset (Bits n))
    (hB0:(0:Bits n)∈B)
    (hsing:∀i:Fin n,Pi.single i (1:ZMod 2)∈B)
    (hdis:Disjoint (F+B) (F+{oneMask n}))
    (hnoise:∀p:Fin n→ℚ,(∀i,0≤p i∧p i≤1)→(∑i,(p i)^2)≤noiseK →
      probNoise p (fun y=>y∉sumPower B 3)<noiseH) :
    density F≤1/2-(1/10^21:ℚ) := by
  classical
  let N:=2^n
  let α:=density F
  have hNposN:0<N:=by dsimp [N]; positivity
  have hNpos:(0:ℚ)<(N:ℚ):=by exact_mod_cast hNposN
  have hNC:(N:ℚ)=(2:ℚ)^n:=by simp [N]
  have hα:α=(F.card:ℚ)/(N:ℚ):=by
    change density F=(F.card:ℚ)/(N:ℚ)
    unfold density
    rw [hNC]
  have hFsub:F⊆F+B:=by
    intro x hx
    exact mem_add.mpr ⟨x,hx,0,hB0,by simp⟩
  have hsum:F.card+(F+B).card≤N:=by
    have hh:=card_le_univ (s:=(F+B)∪(F+{oneMask n}))
    rw [card_union_of_disjoint hdis,card_add_singleton,card_bits] at hh
    omega
  have hhalf:2*F.card≤N:=by
    have h:=card_le_card hFsub
    omega
  by_cases hcard:2≤F.card
  · have hFn:F.Nonempty:=card_pos.mp (by omega)
    have hFpos:(0:ℚ)<(F.card:ℚ):=by exact_mod_cast hFn.card_pos
    obtain ⟨X,hX,hXF,hP⟩:=pluennecke_finite F B hFn 3
    have hXZ:2*X.card≤N:=(Nat.mul_le_mul_left 2 (card_le_card hXF)).trans hhalf
    let S:=sumPower B 3
    have hS0:(0:Bits n)∈S:=zero_mem_sumPower hB0 3
    have hSs:∀i:Fin n,Pi.single i (1:ZMod 2)∈S:=by
      intro i
      dsimp [S]
      rw [sumPower_three]
      let w:Bits n := Pi.single i (1:ZMod 2)
      have hw : w∈B+B := mem_add.mpr ⟨w,hsing i,0,hB0,add_zero _⟩
      exact mem_add.mpr ⟨w,hw,0,hB0,add_zero _⟩
    have hgen:∀Y:Finset (Bits n),Y.Nonempty→(∀s∈S,Y+{s}=Y)→Y=univ:=
      singles_generate hSs
    have hExp (A:Finset (Bits n))
        (hA:(1/2-bumpEta)*(Fintype.card (Bits n):ℚ)≤(A.card:ℚ)) :
        (1/2+bumpEta)*(Fintype.card (Bits n):ℚ)≤((A+S).card:ℚ):=by
      rw [card_bits,Nat.cast_pow,Nat.cast_ofNat] at hA ⊢
      have ha:1/2-bumpEta≤density A:=(le_div_iff₀ (by positivity)).2 hA
      exact (le_div_iff₀ (by positivity)).mp (dense_expansion_from_noise S hnoise A ha)
    have hBst:=sumset_booster S hS0 hgen bumpEta
      (by norm_num [bumpEta]) (by norm_num [bumpEta]) hExp X hX
      (by rw [card_bits]; exact hXZ)
    have hXpos:(0:ℚ)<(X.card:ℚ):=by exact_mod_cast hX.card_pos
    let r:=((F+B).card:ℚ)/(F.card:ℚ)
    have hr:0≤r:=by unfold r; positivity
    have hgate:1+2*bumpEta≤r^3:=by
      change ((X+S).card:ℚ)≤r^3*(X.card:ℚ) at hP
      exact le_of_mul_le_mul_right (hBst.trans hP) hXpos
    have hαpos:0<α:=by rw [hα]; positivity
    have hαle:α≤1/2:=by
      rw [hα,div_le_iff₀ hNpos]
      have hh:(2:ℚ)*(F.card:ℚ)≤(N:ℚ):=by exact_mod_cast hhalf
      linarith
    have hR:r≤(1-α)/α:=by
      unfold r
      rw [hα]
      have hh:((F+B).card:ℚ)+(F.card:ℚ)≤(N:ℚ):=by
        exact_mod_cast (show (F+B).card+F.card≤N by omega)
      apply (div_le_iff₀ hFpos).2
      have he: (1-(F.card:ℚ)/(N:ℚ))/((F.card:ℚ)/(N:ℚ))*(F.card:ℚ)
          =(N:ℚ)-(F.card:ℚ):=by
        field_simp [ne_of_gt hFpos,ne_of_gt hNpos]
      rw [he]
      linarith
    by_contra hG
    have hδ:1/2-(1/10^21:ℚ)<α:=lt_of_not_ge hG
    let r0:ℚ:=(1/2+(1/10^21:ℚ))/(1/2-(1/10^21:ℚ))
    have hh0:0<(1/2-(1/10^21:ℚ)):=by norm_num
    have hlt:(1-α)/α<r0:=by
      unfold r0
      rw [div_lt_div_iff₀ hαpos hh0]
      nlinarith
    have hrlt:r<r0:=hR.trans_lt hlt
    have hp:r^3<r0^3:=pow_lt_pow_left₀ hrlt hr (by norm_num)
    have hh:r0^3<1+2*bumpEta:=by norm_num [r0,bumpEta]
    exact (not_lt_of_ge hgate) (hp.trans hh)
  · have hF:F.card≤1:=by omega
    have hN:4≤N:=by
      change (2:ℕ)^2≤2^n
      exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hn
    have hFq:(F.card:ℚ)≤1:=by exact_mod_cast hF
    have hNq:(4:ℚ)≤(N:ℚ):=by exact_mod_cast hN
    change α ≤ _
    rw [hα]
    apply (div_le_iff₀ hNpos).2
    norm_num
    linarith

end ErdosSos1986.P2
