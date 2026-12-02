module
public import MultiSolution
@[expose] public section
namespace CoordinateMulti
noncomputable section
open Set Module Submodule
set_option linter.unusedSectionVars false
variable {K V:Type*} [Field K] [AddCommGroup V] [Module K V]

theorem disjoint_eq_of_add {A B:Submodule K V}(hd:Disjoint A B)
    {a a' b b':V}(ha:a∈A)(ha':a'∈A)(hb:b∈B)(hb':b'∈B)(he:a+b=a'+b'):
    a=a'∧b=b' :=by
  have hA:a-a'∈A:=A.sub_mem ha ha'
  have hB:a-a'∈B:=by
    rw [show a-a'=b'-b from sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using he)]
    exact B.sub_mem hb' hb
  have hz:a-a'=0:=(Submodule.disjoint_def.mp hd) _ hA hB
  have haa:=sub_eq_zero.mp hz
  rw [haa,add_left_cancel_iff] at he
  exact ⟨haa,he⟩

theorem unique_three {A B C:Submodule K V}(hd:Disjoint A (B⊔C))(hdBC:Disjoint B C)
    {a a' b b' c c':V}(ha:a∈A)(ha':a'∈A)(hb:b∈B)(hb':b'∈B)(hc:c∈C)(hc':c'∈C)
    (he:a+b+c=a'+b'+c'):a=a'∧b=b'∧c=c':=by
  have hbC:b+c∈B⊔C:=Submodule.mem_sup.mpr ⟨b,hb,c,hc,rfl⟩
  have hbC':b'+c'∈B⊔C:=Submodule.mem_sup.mpr ⟨b',hb',c',hc',rfl⟩
  have h:=disjoint_eq_of_add hd ha ha' hbC hbC' (by simpa only [add_assoc] using he)
  exact ⟨h.1,disjoint_eq_of_add hdBC hb hb' hc hc' h.2⟩

structure FanoData (A B C D E F G:Submodule K V):Prop where
  base1 : Disjoint A (B⊔C)
  base2 : Disjoint B C
  dAB : D≤A⊔B
  eBC : E≤B⊔C
  fAC : F≤A⊔C
  gDC : G≤D⊔C
  gEA : G≤E⊔A
  gFB : G≤F⊔B
  dB : Disjoint D B
  eB : Disjoint E B
  gF : Disjoint G F
  gB : Disjoint G B
  gNonzero : G≠⊥

theorem fano_vectors {A B C D E F G:Submodule K V}(h:FanoData A B C D E F G):
    ∃ x y z:V,x∈A∧y∈B∧z∈C∧x+y∈D∧y+z∈E∧x+z∈F∧y≠0∧x+z≠0:=by
  have hne:=h.gNonzero
  rw [Submodule.ne_bot_iff] at hne
  obtain ⟨v,hv,hv0⟩:=hne
  obtain ⟨u,hu,z,hz,hvEq⟩:=Submodule.mem_sup.mp (h.gDC hv)
  obtain ⟨x,hx,y,hy,hxy⟩:=Submodule.mem_sup.mp (h.dAB hu)
  have heq:x+y+z=v:=by rw [hxy,hvEq]
  have hdxy:x+y∈D:=hxy.symm ▸ hu
  obtain ⟨uE,huE,x',hx',he⟩:=Submodule.mem_sup.mp (h.gEA hv)
  obtain ⟨y',hy',z',hz',he'⟩:=Submodule.mem_sup.mp (h.eBC huE)
  have heq':x'+y'+z'=v:=by rw [add_assoc,he',add_comm,he]
  have huniq:=unique_three h.base1 h.base2 hx hx' hy hy' hz hz' (heq.trans heq'.symm)
  rw [←huniq.2.1,←huniq.2.2] at he'
  have heyz:y+z∈E:=he'.symm ▸ huE
  obtain ⟨uF,huF,y'',hy'',hf⟩:=Submodule.mem_sup.mp (h.gFB hv)
  obtain ⟨x'',hx'',z'',hz'',hf'⟩:=Submodule.mem_sup.mp (h.fAC huF)
  have heq'':x''+y''+z''=v:=by
    rw [show x''+y''+z''=x''+z''+y'' from by abel,hf',hf]
  have huniq':=unique_three h.base1 h.base2 hx hx'' hy hy'' hz hz'' (heq.trans heq''.symm)
  rw [←huniq'.1,←huniq'.2.2] at hf'
  have hfxz:x+z∈F:=hf'.symm ▸ huF
  refine ⟨x,y,z,hx,hy,hz,hdxy,heyz,hfxz,?_,?_⟩
  · intro h0
    have hvf:v∈F:=by rw [←heq,h0,add_zero];exact hfxz
    exact hv0 ((Submodule.disjoint_def.mp h.gF) _ hv hvf)
  · intro h0
    have hvb:v∈B:=by rw [←heq,show x+y+z=(x+z)+y from by abel,h0,zero_add];exact hy
    exact hv0 ((Submodule.disjoint_def.mp h.gB) _ hv hvb)

theorem fano_forces_two_zero {A B C D E F G:Submodule K V}(h:FanoData A B C D E F G)
    (hDEF:F≤D⊔E):(2:K)=0:=by
  obtain ⟨x,y,z,hx,hy,hz,hD,hE,hF,hy0,_⟩:=fano_vectors h
  obtain ⟨d,hd,e,he,hde⟩:=Submodule.mem_sup.mp (hDEF hF)
  obtain ⟨x',hx',y',hy',hd'⟩:=Submodule.mem_sup.mp (h.dAB hd)
  obtain ⟨y'',hy'',z',hz',he'⟩:=Submodule.mem_sup.mp (h.eBC he)
  have hh:x'+(y'+y'')+z'=x+0+z:=by
    rw [show x'+(y'+y'')+z'=(x'+y')+(y''+z') from by abel,hd',he',hde,add_zero]
  have heq:=unique_three h.base1 h.base2 hx' hx (B.add_mem hy' hy'') B.zero_mem hz' hz hh
  have hdx:x+y'=d:=heq.1 ▸ hd'
  have hey:y''+z=e:=heq.2.2 ▸ he'
  have hDsub:d-(x+y)∈D:=D.sub_mem hd hD
  have hDsubB:d-(x+y)∈B:=by rw [←hdx,show x+y'-(x+y)=y'-y from by abel];exact B.sub_mem hy' hy
  have hDy: d=x+y:=sub_eq_zero.mp ((Submodule.disjoint_def.mp h.dB) _ hDsub hDsubB)
  have hEsub:e-(y+z)∈E:=E.sub_mem he hE
  have hEsubB:e-(y+z)∈B:=by rw [←hey,show y''+z-(y+z)=y''-y from by abel];exact B.sub_mem hy'' hy
  have hEy:e=y+z:=sub_eq_zero.mp ((Submodule.disjoint_def.mp h.eB) _ hEsub hEsubB)
  rw [hDy,hEy] at hde
  have h2:y+y=0:=by
    have heq:(x+z)+(y+y)=(x+z)+0:=by rw [show x+z+(y+y)=(x+y)+(y+z) from by abel,hde,add_zero]
    exact add_left_cancel heq
  have hsm:(2:K)•y=0:=by rw [two_smul,h2]
  exact (smul_eq_zero.mp hsm).resolve_right hy0

theorem nonfano_impossible_two_zero {A B C D E F G:Submodule K V}(h:FanoData A B C D E F G)
    (h2:(2:K)=0)(hDEF:Disjoint F (D⊔E)):False:=by
  obtain ⟨x,y,z,_,_,_,hD,hE,hF,_,hF0⟩:=fano_vectors h
  have hy:y+y=0:=by rw [←two_smul K y,h2,zero_smul]
  have heq:(x+y)+(y+z)=x+z:=by rw [show (x+y)+(y+z)=x+(y+y)+z from by abel,hy,add_zero]
  exact hF0 ((Submodule.disjoint_def.mp hDEF) _ hF (Submodule.mem_sup.mpr ⟨_,hD,_,hE,heq⟩))

#print axioms fano_forces_two_zero
#print axioms nonfano_impossible_two_zero
end
end CoordinateMulti
