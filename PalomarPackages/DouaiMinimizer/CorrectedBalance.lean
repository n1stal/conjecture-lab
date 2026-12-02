module
public import TipCoordinates
public import TailStructure
@[expose] public section
namespace DouaiSharp
open Finset

theorem corrected_tail_balance {k n:ℕ}(u:ℕ→Fin n→ℤ)(b:ℕ→ℝ)(qa qb:ℕ→ℕ)
    (hb:∀i<k,b i≤term i)(ht:pref b (k+2)=1)
    (hbal:∀j,∑i∈range (k+2),b i*(u i j:ℝ)=0)
    (hq:∀i<k,b k*(qa i:ℝ)+b (k+1)*(qb i:ℝ)=(syl i:ℝ)*(term i-b i)):
    let D:=pref term k-pref b k
    let scale:ℝ:=1+(den k:ℝ)*D
    0<scale ∧
    (b k/scale+b (k+1)/scale=1/(den k:ℝ)) ∧
    ∀j:Fin n,(∑i∈range k,term i*(u i j:ℝ))+
      b k/scale*(correctedTail (k:=k) u qa k j:ℝ)+
      b (k+1)/scale*(correctedTail (k:=k) u qb (k+1) j:ℝ)=0:=by
  dsimp only
  let D:=pref term k-pref b k
  let H:ℝ:=den k
  let S:ℝ:=1+H*D
  have hp:0<H:=by dsimp [H];exact_mod_cast den_pos k
  have hD:0≤D:=sub_nonneg.mpr (sum_le_sum (fun i hi=>hb i (mem_range.mp hi)))
  have hS:0<S:=by dsimp [S];positivity
  have hsum:b k+b (k+1)=1/H+D:=by
    dsimp [D,H]
    rw [term_pref]
    rw [pref_succ,pref_succ] at ht
    linarith
  refine ⟨hS,?_,?_⟩
  · change b k/S+b (k+1)/S=1/H
    rw [←add_div,hsum]
    dsimp [S]
    field_simp
  · intro j
    change (∑i∈range k,term i*(u i j:ℝ))+b k/S*(correctedTail _ _ _ _ :ℝ)+
      b (k+1)/S*(correctedTail _ _ _ _ :ℝ)=0
    have main:=hbal j
    rw [sum_range_succ,sum_range_succ] at main
    have vstar:(verticalNormal k u j:ℝ)= -H*(∑i∈range k,term i*(u i j:ℝ)):=by
      unfold verticalNormal
      push_cast
      rw [mul_sum,←sum_neg_distrib]
      apply sum_congr rfl
      intro i hi
      rw [coef_eq k i (mem_range.mp hi)]
      ring
    have scaleeq:(∑i∈range k,(b k*(qa i:ℝ)+b (k+1)*(qb i:ℝ))*
          (tipCoord k u i j:ℝ))=
        D*(verticalNormal k u j:ℝ)-(∑i∈range k,(term i-b i)*(u i j:ℝ)):=by
      have hd:∑i∈range k,(term i-b i)=D:=by simp [D,pref,sum_sub_distrib]
      rw [←hd,sum_mul,←sum_sub_distrib]
      apply sum_congr rfl
      intro i hi
      rw [hq i (mem_range.mp hi)]
      have E:((syl i:ℝ)*(tipCoord k u i j:ℝ))=(verticalNormal k u j:ℝ)-(u i j:ℝ):=by
        exact_mod_cast tipCoord_mul (mem_range.mp hi) u j
      calc _=(term i-b i)*((syl i:ℝ)*(tipCoord k u i j:ℝ)):=by ring
           _=_:=by rw [E];ring
    have e1:(b k*(correctedTail (k:=k) u qa k j:ℝ)+
        b (k+1)*(correctedTail (k:=k) u qb (k+1) j:ℝ))=
      b k*(u k j:ℝ)+b (k+1)*(u (k+1) j:ℝ)+
      ∑i∈range k,(b k*(qa i:ℝ)+b (k+1)*(qb i:ℝ))*(tipCoord k u i j:ℝ):=by
      unfold correctedTail
      push_cast
      simp only [mul_add,mul_sum]
      have e:(∑i∈range k,b k*((qa i:ℝ)*(tipCoord k u i j:ℝ)))+
          (∑i∈range k,b (k+1)*((qb i:ℝ)*(tipCoord k u i j:ℝ)))=
          ∑i∈range k,(b k*(qa i:ℝ)+b (k+1)*(qb i:ℝ))*(tipCoord k u i j:ℝ):=by
        rw [←sum_add_distrib]
        apply sum_congr rfl;intro i hi;ring
      linarith only [e]
    rw [scaleeq,vstar] at e1
    rw [show (∑i∈range k,(term i-b i)*(u i j:ℝ))=
        (∑i∈range k,term i*(u i j:ℝ))-(∑i∈range k,b i*(u i j:ℝ)) by simp [sub_mul,sum_sub_distrib]] at e1
    have final:S*(∑i∈range k,term i*(u i j:ℝ))+
      b k*(correctedTail (k:=k) u qa k j:ℝ)+b (k+1)*(correctedTail (k:=k) u qb (k+1) j:ℝ)=0:=by
      dsimp [S]
      nlinarith only [e1,main]
    field_simp [hS.ne']
    simpa only [mul_comm S,mul_zero,zero_mul] using final

#print axioms corrected_tail_balance
end DouaiSharp
