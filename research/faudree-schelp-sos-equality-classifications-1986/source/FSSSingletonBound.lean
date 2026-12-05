module
public import FSSCoarseGeometry
public import FSSSmallOrbit
public import FSSFaceLocal
@[expose] public section
namespace FSS1986
open Finset
open scoped Classical BigOperators

theorem singleton_bound_explicit {k m r : ℕ} (hk:0<k) (hm:0<m) (hr:r<k)
    (A:Finset (Fin (m*k+r)→Bool)) (hA:CubeAgree k A) :
    A.card≤2^(m*k+r-k) := by
  classical
  let V:=CoarseV k m r hk
  let h:=coarseHead k m r hk hm
  let F:=coarseFamily hk A
  have hF : CyclicAgree k F := coarse_family_agree hm hA
  have hB : ∀x:Input V h,(slice h F x).card≤2^r := by
    intro x
    have hb:=(small_cube_face hk (by omega : k≤k+r) (by omega : k+r-k<k)
      (slice h F x) (slice_cubeAgree h hF x)).1
    simpa [show k+r-k=r by omega] using hb
  have hSum : F.card≤Fintype.card (Input V h)*2^r := by
    rw [card_slices h]
    have hh:=(Finset.sum_le_sum (s:=univ) (fun x _=>hB x))
    simpa [Finset.sum_const,nsmul_eq_mul] using hh
  have hmultip : F.card*2^k≤Fintype.card (Word V) := by
    calc
      F.card*2^k ≤ (Fintype.card (Input V h)*2^r)*2^k :=
        Nat.mul_le_mul_right _ hSum
      _ = Fintype.card (Input V h)*2^(k+r) := by rw [Nat.mul_assoc,←pow_add,Nat.add_comm r k]
      _ = Fintype.card (Word V) := (word_card_eq h).symm
  have hWord : Fintype.card (Word V)=2^(m*k+r) := by
    rw [←Fintype.card_congr (coarseEquiv k m r hk),Fintype.card_pi_const]
    simp
  have hcard : F.card=A.card := by simp [F,coarseFamily]
  rw [hWord,hcard] at hmultip
  have hpow : 2^(m*k+r)=2^(m*k+r-k)*2^k := by
    rw [←pow_add,Nat.sub_add_cancel (by have:=coarse_mul_ge (k:=k) hm; omega)]
  rw [hpow] at hmultip
  exact Nat.le_of_mul_le_mul_right hmultip (by positivity : 0<2^k)

theorem singleton_bound {l k : ℕ} (hk:0<k) (hkl:k≤l)
    (A:Finset (Fin l→Bool)) (hA:CubeAgree k A) :
    A.card≤2^(l-k) := by
  obtain ⟨m,r,hm,hr,hl⟩ : ∃m r:ℕ,0<m∧r<k∧l=m*k+r := by
    refine ⟨l/k,l%k,?_,Nat.mod_lt _ hk,?_⟩
    · exact Nat.div_pos hkl hk
    · simpa [Nat.mul_comm,Nat.add_comm] using (Nat.mod_add_div l k).symm
  subst l
  exact singleton_bound_explicit hk hm hr A hA

theorem coarse_eq_faces {k m r:ℕ} (hk:0<k) (hm:0<m) (hr:r<k)
    (A:Finset (Fin (m*k+r)→Bool)) (hA:CubeAgree k A)
    (hc:A.card=2^(m*k+r-k)) :
    ∃ L : Input (CoarseV k m r hk) (coarseHead k m r hk hm)→Fin (k+r),
      ∃ c : Input (CoarseV k m r hk) (coarseHead k m r hk hm)→(Fin (k+r)→Bool),
      FaceSystem (coarseHead k m r hk hm) k (coarseFamily hk A) L c := by
  classical
  let h:=coarseHead k m r hk hm
  let F:=coarseFamily hk A
  have hF : CyclicMax k F:=coarse_family_max hm hA hc
  have hB : ∀x:Input (CoarseV k m r hk) h,
      (slice h F x).card≤2^(k+r-k) ∧
      ((slice h F x).card=2^(k+r-k)→IntervalFace k (slice h F x)) :=
    fun x=>small_cube_face hk (by omega) (by omega) _ (slice_cubeAgree h hF.1 x)
  have hEq:=slice_card_eq_of_cyclicMax h (by omega : k≤k+r) hF (fun x=>(hB x).1)
  have hFace : ∀x:Input (CoarseV k m r hk) h,IntervalFace k (slice h F x) :=
    fun x=>(hB x).2 (hEq x)
  choose L c hLc using hFace
  exact ⟨L,c,hLc⟩

end FSS1986
