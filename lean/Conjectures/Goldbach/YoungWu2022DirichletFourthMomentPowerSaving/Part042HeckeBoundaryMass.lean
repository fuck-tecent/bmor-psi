import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part037HeckeRealBump
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part039AnnularDistinctCross
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part038IndependentProfileProduct
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part035HaarAspectWindow
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part040RealAngularCut
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part003SwitchedDivisorRectangle
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part032RelativeMellinVariation
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay
import Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part034PhysicalOppositeSector

-- HeckeBoundaryMass
section
open Real Finset
open scoped Classical MatrixGroups YoungWu.HurwitzOrbit
namespace YoungWu

private theorem line_l1 (p:ℕ) [Fact p.Prime] (a:ZMod p) (z:ℕ×ℕ) (nz:(z.2:ZMod p)≠0):
    (∑i:HurwitzHeckeLine p,‖hurwitzHeckeLineWeight i (a*z.1) z.2‖)=1:=by
  have h:=hurwitz_hecke_packet_mean a {z} (fun _=>1) (by simpa only [Finset.mem_singleton,forall_eq] using nz)
  have e (i:HurwitzHeckeLine p):‖hurwitzHeckeLineWeight i (a*z.1) z.2‖=(hurwitzHeckeLineWeight i (a*z.1) z.2).re:=by
    cases i with
    | none=>simp [hurwitzHeckeLineWeight,nz]
    | some x=>by_cases q:a*z.1=x*z.2 <;> simp [hurwitzHeckeLineWeight,q]
  simp only [hurwitzHeckePacket,Finset.sum_singleton,mul_one] at h
  simp_rw [e];simpa only [Complex.re_sum,Complex.one_re] using congrArg Complex.re h

theorem hurwitz_hecke_packet_l1 (p:ℕ) [Fact p.Prime] (a:ZMod p) (S:Finset (ℕ×ℕ))
    (w:ℕ×ℕ→ℂ) (nz:∀z∈S,(z.2:ZMod p)≠0):
    (∑i:HurwitzHeckeLine p,‖hurwitzHeckePacket i a S w‖)≤∑z∈S,‖w z‖:=by
  unfold hurwitzHeckePacket
  calc
    _≤∑i:HurwitzHeckeLine p,∑z∈S,‖hurwitzHeckeLineWeight i (a*z.1) z.2*w z‖:=sum_le_sum (fun _ _=>norm_sum_le ..)
    _=∑z∈S,‖w z‖:=by
      rw [sum_comm];apply sum_congr rfl;intro z hz;simp_rw [norm_mul]
      rw [←sum_mul,line_l1 p a z (nz z hz),one_mul]

theorem hurwitz_hecke_boundary_mass (p:ℕ) [Fact p.Prime] (b:Bool) (L U J T:ℕ) (tp:T<p)
    (W:(ℝ×ℝ)→ℂ) (Ψ:HurwitzRealSL→ℂ) {M:ℝ} (bound:∀g,‖Ψ g‖≤M):
    let F:=hurwitzHeckeSignedBoxTest p b L U J T W
    ‖hurwitzHeckeComplexAverage p (fun g=>hurwitzPrimitiveSiegel F g*Ψ g) 1‖≤
      M*(∑z∈hurwitzHeckePrimitiveBox L U J T,‖W ((z.1:ℝ),(z.2:ℝ))‖)/((p:ℝ)+1):=by
  intro F
  let S:=hurwitzHeckePrimitiveBox L U J T
  let w:=fun z:ℕ×ℕ=>W ((z.1:ℝ),(z.2:ℝ))
  let a:ZMod p:=hurwitzHeckeSignedUnit p b
  have nz (z:ℕ×ℕ) (hz:z∈S):(z.2:ZMod p)≠0:=by
    obtain ⟨_,h⟩:=Finset.mem_product.mp (Finset.mem_filter.mp hz).1
    have t:=Finset.mem_Ioc.mp h
    exact fun e=>Nat.not_dvd_of_pos_of_lt (Nat.zero_le J|>.trans_lt t.1) (t.2.trans_lt tp) ((ZMod.natCast_eq_zero_iff ..).mp e)
  have eq (i:HurwitzHeckeLine p):hurwitzPrimitiveSiegel F (hurwitzHeckeRowRepresentative i)=hurwitzHeckePacket i a S w:=
    hurwitz_hecke_signed_box_sample i b L U J T tp W
  have m0:0≤M:=(norm_nonneg (Ψ 1)).trans (bound 1)
  simp only [hurwitzHeckeComplexAverage,mul_one,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤((p:ℝ)+1)⁻¹),eq]
  calc
    _≤((p:ℝ)+1)⁻¹*(∑i:HurwitzHeckeLine p,‖hurwitzHeckePacket i a S w‖*M):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (norm_sum_le ..).trans;apply sum_le_sum;intro i _;rw [norm_mul];exact mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _)
    _≤((p:ℝ)+1)⁻¹*((∑z∈S,‖w z‖)*M):=by
      rw [←sum_mul];exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hurwitz_hecke_packet_l1 p a S w nz) m0) (by positivity)
    _=_:=by dsimp only [S,w];ring

end YoungWu
end

-- HeckePhysicalCovariance
section
open Real Finset
open scoped Classical ComplexConjugate
namespace YoungWu
open private second_unit from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation

noncomputable def hurwitzHeckeUnitArea (p:ℕ) (s:Bool) (z:ℝ×ℝ):ℂ:=
  hurwitzNormalizedSignedProfile s (z.1*z.2/(p:ℝ))

theorem hurwitz_hecke_physical_covariance {p:ℕ} [Fact p.Prime] (b s t:Bool)
    (H B V E K M L U:ℕ) (mp:M<p) (ep:E<p):
    let F:=hurwitzPrimitiveSiegel (hurwitzHeckeSignedBoxTest p false H B K M (hurwitzHeckeUnitArea p s))
    let G:=hurwitzPrimitiveSiegel (hurwitzHeckeSignedBoxTest p b L U V E (fun z=>conj (hurwitzHeckeUnitArea p t z)))
    let P:=fun Φ=>hurwitzHeckeComplexAverage p Φ 1
    hurwitzFkmPrimitiveCell (hurwitzHeckeSignedUnit p b) s t H B V E K M L U=
      (((p:ℂ)+1)/p)*(P (fun g=>F g*G g)-(((p:ℂ)+1)/((p:ℂ)-1))*P F*P G):=by
  intro F G P
  let X:=hurwitzHeckePrimitiveBox H B K M
  let Y:=hurwitzHeckePrimitiveBox L U V E
  let f:=fun z:ℕ×ℕ=>hurwitzMellinAreaWeight p s (z.1*z.2)
  let g:=fun z:ℕ×ℕ=>conj (hurwitzMellinAreaWeight p t (z.2*z.1))
  let A:=fun i:HurwitzHeckeLine p=>hurwitzHeckePacket i 1 X f
  let B':=fun i:HurwitzHeckeLine p=>hurwitzHeckePacket i (hurwitzHeckeSignedUnit p b) Y g
  let r:ℂ:=sqrt (p:ℝ)
  let n:ℂ:=(p:ℂ)+1
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr (Fact.out:p.Prime).pos
  have r2:r*r=(p:ℂ):=by dsimp only [r];exact_mod_cast Real.mul_self_sqrt pr.le
  have n0:n≠0:=by dsimp only [n];exact_mod_cast (by omega : p+1≠0)
  have p0:(p:ℂ)≠0:=Nat.cast_ne_zero.mpr (Fact.out:p.Prime).ne_zero
  have obs (s:Bool) (z:ℕ×ℕ):hurwitzHeckeUnitArea p s ((z.1:ℝ),(z.2:ℝ))=r*hurwitzMellinAreaWeight p s (z.1*z.2):=
    (hurwitz_signed_profile_exact p (Fact.out:p.Prime).pos z.1 z.2 s).symm
  have fac {i:HurwitzHeckeLine p} {a:ZMod p} (S:Finset (ℕ×ℕ)) (w:ℕ×ℕ→ℂ):
      hurwitzHeckePacket i a S (fun z=>r*w z)=r*hurwitzHeckePacket i a S w:=by
    rw [hurwitzHeckePacket,hurwitzHeckePacket,mul_sum]
    apply sum_congr rfl;intro z _;ring
  have fi (i:HurwitzHeckeLine p):F (hurwitzHeckeRowRepresentative i)=r*A i:=by
    have h:=hurwitz_hecke_signed_box_sample i false H B K M mp (hurwitzHeckeUnitArea p s)
    change F _=_ at h
    simp_rw [obs] at h
    exact h.trans (fac X f)
  have gi (i:HurwitzHeckeLine p):G (hurwitzHeckeRowRepresentative i)=r*B' i:=by
    have h:=hurwitz_hecke_signed_box_sample i b L U V E ep (fun z=>conj (hurwitzHeckeUnitArea p t z))
    have test (z:ℕ×ℕ):conj (hurwitzHeckeUnitArea p t ((z.1:ℝ),(z.2:ℝ)))=r*g z:=by
      rw [obs,map_mul];simp only [r,Complex.conj_ofReal,Nat.mul_comm z.1 z.2,g]
    change G _=_ at h
    simp_rw [test] at h
    exact h.trans (fac Y g)
  have mA:(∑i,A i)=∑z∈X,f z:=hurwitz_hecke_packet_mean _ X f (second_unit mp)
  have mB:(∑i,B' i)=∑z∈Y,g z:=hurwitz_hecke_packet_mean _ Y g (second_unit ep)
  have eval (Φ:HurwitzRealSL→ℂ):P Φ=n⁻¹*(∑i:HurwitzHeckeLine p,Φ (hurwitzHeckeRowRepresentative i)):=by
    simp only [P,hurwitzHeckeComplexAverage,Complex.real_smul,n,mul_one,Complex.ofReal_inv,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_one]
  have prod (i:HurwitzHeckeLine p):F (hurwitzHeckeRowRepresentative i)*G (hurwitzHeckeRowRepresentative i)=
      (p:ℂ)*(A i*B' i):=by rw [fi,gi,←r2];ring
  rw [hurwitz_hecke_primitive_cell _ _ _ _ _ _ _ _ _ _ _ mp ep]
  change (∑i,A i*B' i)-((p:ℂ)-1)⁻¹*(∑z∈X,f z)*(∑z∈Y,g z)=_
  simp_rw [eval,prod,fi,gi,←mul_sum,mA,mB]
  change _=(n/p)*(n⁻¹*((p:ℂ)*_)-(n/((p:ℂ)-1))*(n⁻¹*(r*_))*(n⁻¹*(r*_)))
  have rr:r^2=(p:ℂ):=by rw [pow_two,r2]
  field_simp [n0,p0,show (p:ℂ)-1≠0 by exact sub_ne_zero.mpr (by exact_mod_cast (Fact.out:p.Prime).ne_one)]
  ring_nf
  rw [rr];ring

end YoungWu
end

-- CrossBand
section
open Real Finset
open scoped Classical
namespace YoungWu
open private upper_anti upper_iff from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part003SwitchedDivisorRectangle
open private residual_window from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part032RelativeMellinVariation

set_option maxHeartbeats 700000 in
private theorem cross_prefix (q:ℕ) (c:ℤ) (i u:ℕ):
    (∑v∈Ioc 0 u,hurwitzModularError q c i v)=
      hurwitzCriticalColumn q c i u-hurwitzCriticalColumnMean q i u:=by
  have a:Icc 1 u=Ioc 0 u:=by ext v;simp only [mem_Icc,mem_Ioc];omega
  by_cases unit:i.Coprime q
  · simp only [hurwitzModularError,ite_eq_left unit,and_iff_right unit,sum_sub_distrib,hurwitzCriticalColumn,
      hurwitzCriticalColumnMean,a,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero]
    ring
  · simp [hurwitzModularError,unit,hurwitzCriticalColumn,hurwitzCriticalColumnMean]

set_option maxHeartbeats 700000 in
theorem hurwitz_cross_clipped {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0<C ∧ ∀(q:ℕ) [NeZero q] (c t:ℤ) (a b r u J L:ℕ),
    r≤u → a≤b → b≤a+J*L → L≤q →
    |∑i∈Ioc a b,∑v∈Ioc r u,if (i:ℤ)*v≤t then hurwitzModularError q c i v else 0|≤
      2*(J*(C*(q:ℝ)^(1/2+ε:ℝ)*sqrt (q.gcd c.natAbs:ℝ)))+(L:ℝ)*(u-r:ℕ)/q:=by
  obtain ⟨C,c0,count⟩:=hurwitz_critical_curved_count ep
  refine ⟨C,c0,?_⟩
  intro q _ c t a b r u J L ru ab bj lq
  let A (j:ℕ):=min b (a+j*L)
  let F (i:ℕ):=max r (hurwitzCriticalUpper u t i)
  let G:=fun _:ℕ=>r
  have am:Monotone A:=fun _ _ h=>min_le_min_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  have fm:Antitone F:=fun _ _ h=>max_le_max_left _ (upper_anti u t h)
  have gm:Antitone G:=fun _ _ _=>le_rfl
  have a0:A 0=a:=by simp [A,ab]
  have aj:A J=b:=min_eq_left bj
  have lens (j:ℕ) (_:j∈range J):A (j+1)-A j≤L:=by
    dsimp only [A];rw [Nat.add_mul,one_mul];omega
  let H (f:ℕ→ℕ):=∑i∈Ioc a b,(hurwitzCriticalColumn q c i (f i)-hurwitzCriticalColumnMean q i (f i))
  have compare (i:ℕ) (hi:i∈Ioc a b):
      (∑v∈Ioc r u,if (i:ℤ)*v≤t then hurwitzModularError q c i v else 0)=
      (hurwitzCriticalColumn q c i (F i)-hurwitzCriticalColumnMean q i (F i))-
        (hurwitzCriticalColumn q c i (G i)-hurwitzCriticalColumnMean q i (G i)):=by
    have ip:=Nat.zero_lt_of_lt (mem_Ioc.mp hi).1
    have rl:r≤F i:=le_max_left ..
    have seteq:(Ioc r u).filter (fun v:ℕ=>(i:ℤ)*v≤t)=Ioc r (F i):=by
      ext v
      by_cases h:r<v
      · have vp:=Nat.zero_lt_of_lt h
        simp only [mem_filter,mem_Ioc,F,le_max_iff,not_le.mpr h,false_or,upper_iff ip vp,h,true_and]
      · simp [h]
    rw [←sum_filter,seteq,←cross_prefix,←cross_prefix]
    dsimp only [G]
    rw [←sum_Ioc_consecutive (hurwitzModularError q c i) (Nat.zero_le r) rl,add_sub_cancel_left]
  have ef:=count q c A F J L am fm lq lens
  have eg:=count q c A G J L am gm lq lens
  rw [a0,aj] at ef eg
  have fu:F a≤u:=max_le ru (min_le_left ..)
  have delta:(F a:ℝ)-F b≤((u-r:ℕ):ℝ):=by
    rw [Nat.cast_sub ru]
    exact sub_le_sub (Nat.cast_le.mpr fu) (Nat.cast_le.mpr (le_max_left ..))
  have extra:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left delta (Nat.cast_nonneg L)) (Nat.cast_nonneg q)
  have id:(∑i∈Ioc a b,∑v∈Ioc r u,if (i:ℤ)*v≤t then hurwitzModularError q c i v else 0)=H F-H G:=by
    unfold H;rw [←sum_sub_distrib];exact sum_congr rfl compare
  rw [id]
  apply (abs_sub ..).trans
  apply (add_le_add ef eg).trans
  dsimp only [G]
  rw [sub_self (r:ℝ),mul_zero,zero_div,add_zero]
  linarith only [extra]

end YoungWu
namespace YoungWu

set_option maxHeartbeats 600000 in
private theorem cross_move {q r u g:ℕ} (c:ℤ) (t:ℤ) (i:ℕ) (s:Bool) (ru:r≤u) (us:u<g*q):
    let h:=if s then g*q+r else g*q-u-1
    let H:=if s then g*q+u else g*q-r-1
    h≤H ∧ H-h=u-r ∧
    (∑v∈Ioc r u,if (i:ℤ)*((g:ℤ)*q+hurwitzDetSign s v)≤t then
      hurwitzModularError q (hurwitzDetSign s c) i v else 0)=
    ∑v∈Ioc h H,if (i:ℤ)*v≤t then hurwitzModularError q c i v else 0:=by
  intro h H
  let f:ℕ→ℕ:=fun v=>if s then g*q+v else g*q-v
  refine ⟨by cases s <;> simp [h,H] <;> omega,by cases s <;> simp [h,H] <;> omega,?_⟩
  have eq:(Ioc r u).image f=Ioc h H:=by
    ext v
    simp only [mem_image,mem_Ioc]
    cases s
    · simp only [f,h,H,ite_false,Bool.false_eq_true]
      constructor
      · rintro ⟨x,⟨l,b⟩,e⟩;omega
      · intro hv;exact ⟨g*q-v,by omega,by omega⟩
    · simp only [f,h,H,ite_true]
      constructor
      · rintro ⟨x,⟨l,b⟩,e⟩;omega
      · intro hv;exact ⟨v-g*q,by omega,by omega⟩
  have inj:Set.InjOn f (Ioc r u):=by
    intro v hv w hw e
    have a:=(mem_Ioc.mp hv).2;have b:=(mem_Ioc.mp hw).2
    cases s <;> simp [f] at e <;> omega
  rw [←eq,sum_image inj]
  apply sum_congr rfl;intro v hv
  have le:=((mem_Ioc.mp hv).2.trans us.le)
  have cast:(f v:ℤ)=(g:ℤ)*q+hurwitzDetSign s v:=by
    cases s <;> simp [f,hurwitzDetSign,le,sub_eq_add_neg]
  rw [cast]
  have rp:(q:ZMod q)=0:=ZMod.natCast_self q
  have mod:(i:ZMod q)*(f v)=(c:ZMod q) ↔ (i:ZMod q)*v=((hurwitzDetSign s c:ℤ):ZMod q):=by
    cases s
    · simp only [f,ite_false,Bool.false_eq_true,Nat.cast_sub le,Nat.cast_mul,rp,mul_zero,
        zero_sub,mul_neg,hurwitzDetSign,Int.cast_neg,neg_eq_iff_eq_neg]
    · simp [f,hurwitzDetSign,rp]
  simp only [hurwitzModularError,mod]

set_option maxHeartbeats 600000 in
private theorem cross_flat {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0<C ∧ ∀(q:ℕ) [NeZero q] (c:ℤ) (a b r u J L:ℕ),
    r≤u → a≤b → b≤a+J*L → L≤q →
    |∑i∈Ioc a b,∑v∈Ioc r u,hurwitzModularError q c i v|≤
      2*(J*(C*(q:ℝ)^(1/2+ε:ℝ)*sqrt (q.gcd c.natAbs:ℝ))):=by
  obtain ⟨C,c0,count⟩:=hurwitz_critical_curved_count ep
  refine ⟨C,c0,?_⟩
  intro q _ c a b r u J L ru ab bj lq
  let A (j:ℕ):=min b (a+j*L)
  have am:Monotone A:=fun _ _ h=>min_le_min_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)
  have a0:A 0=a:=by simp [A,ab]
  have aj:A J=b:=min_eq_left bj
  have lens (j:ℕ) (_:j∈range J):A (j+1)-A j≤L:=by
    dsimp only [A];rw [Nat.add_mul,one_mul];omega
  have flat (w:ℕ):|∑i∈Ioc a b,∑v∈Ioc 0 w,hurwitzModularError q c i v|≤
      J*(C*(q:ℝ)^(1/2+ε:ℝ)*sqrt (q.gcd c.natAbs:ℝ)):=by
    have cf:=count q c A (fun _=>w) J L am (fun _ _ _=>le_rfl) lq lens
    simpa only [a0,aj,sub_self,mul_zero,zero_div,add_zero,cross_prefix] using cf
  have row (i:ℕ):(∑v∈Ioc r u,hurwitzModularError q c i v)=
      (∑v∈Ioc 0 u,hurwitzModularError q c i v)-(∑v∈Ioc 0 r,hurwitzModularError q c i v):=by
    rw [←sum_Ioc_consecutive (hurwitzModularError q c i) (Nat.zero_le r) ru,add_sub_cancel_left]
  simp_rw [row,sum_sub_distrib]
  exact (abs_sub ..).trans ((add_le_add (flat u) (flat r)).trans_eq (two_mul _).symm)

end YoungWu

namespace YoungWu

private theorem cross_lower {ε:ℝ} (ep:0<ε):
    ∃C:ℝ,0<C ∧ ∀(q d g:ℕ) [NeZero q] (m:ℤ) (s t:Bool) (x a b r u J L:ℕ),
    0<d → r≤u → u<g*q → a≤b → b≤a+J*L → L≤q →
    |∑i∈Ioc a b,∑v∈Ioc r u,
      if (q:ℤ)*((if t then d*g*i else x:ℕ):ℤ)<(d:ℤ)*(m-(i:ℤ)*hurwitzDetSign s v) then
        hurwitzModularError q (hurwitzDetSign s m) i v else 0|≤
      2*(J*(C*(q:ℝ)^(1/2+ε:ℝ)*sqrt (q.gcd m.natAbs:ℝ)))+(L:ℝ)*(u-r:ℕ)/q:=by
  obtain ⟨C,c0,h⟩:=hurwitz_cross_clipped ep
  obtain ⟨D,d0,f⟩:=cross_flat ep
  refine ⟨C+D,by positivity,?_⟩
  intro q d g _ m s t x a b r u J L dp ru us ab bj lq
  have di:0<(d:ℤ):=by exact_mod_cast dp
  have extra:0≤2*(J*(D*(q:ℝ)^(1/2+ε:ℝ)*sqrt (q.gcd m.natAbs:ℝ))):=by positivity
  cases t
  · let A:ℤ:=(q:ℤ)*x/d
    have eq (i v:ℕ):((q:ℤ)*((if false then d*g*i else x:ℕ):ℤ)<(d:ℤ)*(m-(i:ℤ)*hurwitzDetSign s v))
        ↔ A < m-(i:ℤ)*hurwitzDetSign s v:=by
      simp only [Bool.false_eq_true,ite_false,A,Int.ediv_lt_iff_lt_mul di,mul_comm _ (d:ℤ)]
    simp_rw [eq]
    cases s
    · have cut:=h q (-m) (A-m) a b r u J L ru ab bj lq
      have flat:=f q (-m) a b r u J L ru ab bj lq
      rw [Int.natAbs_neg] at cut flat
      have row (i v:ℕ):
          (if A < m-(i:ℤ)*hurwitzDetSign false v then hurwitzModularError q (hurwitzDetSign false m) i v else 0)=
          hurwitzModularError q (-m) i v-
            (if (i:ℤ)*v≤A-m then hurwitzModularError q (-m) i v else 0):=by
        simp only [hurwitzDetSign,Bool.false_eq_true,ite_false,mul_neg]
        split_ifs <;> first | omega | simp
      simp_rw [row,sum_sub_distrib]
      apply (abs_sub ..).trans
      apply (add_le_add flat cut).trans
      exact le_of_eq (by ring)
    · have cut:=h q m (m-A-1) a b r u J L ru ab bj lq
      have cond (i v:ℕ):A < m-(i:ℤ)*hurwitzDetSign true v ↔ (i:ℤ)*v ≤ m-A-1:=by
        simp only [hurwitzDetSign,ite_true];omega
      simp_rw [cond]
      simpa only [hurwitzDetSign,ite_true] using (show
          |∑i∈Ioc a b,∑v∈Ioc r u,if (i:ℤ)*v ≤ m-A-1 then hurwitzModularError q m i v else 0|≤
          2*(J*((C+D)*(q:ℝ)^(1/2+ε:ℝ)*sqrt (q.gcd m.natAbs:ℝ)))+(L:ℝ)*(u-r:ℕ)/q by
        linarith only [cut,extra])
  · have eq (i v:ℕ):
        (q:ℤ)*((if true then d*g*i else x:ℕ):ℤ)<(d:ℤ)*(m-(i:ℤ)*hurwitzDetSign s v) ↔
        (i:ℤ)*((g:ℤ)*q+hurwitzDetSign s v) ≤ m-1:=by
      simp only [ite_true,Nat.cast_mul]
      rw [show (q:ℤ)*((d:ℤ)*g*i)=d*((g:ℤ)*q*i) by ring,mul_lt_mul_iff_right₀ di]
      rw [mul_add,mul_comm (i:ℤ) ((g:ℤ)*q)]
      omega
    simp only [ite_true,Nat.cast_mul] at eq ⊢
    simp_rw [eq]
    let l:=if s then g*q+r else g*q-u-1
    let H:=if s then g*q+u else g*q-r-1
    have move:=cross_move m (m-1) 0 s ru us
    have low:l≤H:=move.1
    have wd:H-l=u-r:=move.2.1
    have cut:=h q m (m-1) a b l H J L low ab bj lq
    rw [wd] at cut
    refine le_trans (le_of_eq (congrArg abs (sum_congr rfl (fun i _=>(cross_move m (m-1) i s ru us).2.2)))) ?_
    change |∑i∈Ioc a b,∑v∈Ioc l H,if (i:ℤ)*v ≤ m-1 then hurwitzModularError q m i v else 0|≤_
    linarith only [cut,extra]

end YoungWu

namespace YoungWu
open private residual_window from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part032RelativeMellinVariation

theorem hurwitz_cross_layer {ε:ℝ} (ee:0<ε):
    ∃C:ℝ,0<C ∧ ∀(q d e g:ℕ),0<q → 0<d → 0<e → 0<g → ∀(m:ℤ) (s t:Bool) (a b x X y Y J L:ℕ) (cut:Prop),
    (if t then d*g*b else x)≤X → y≤Y → Y/e<g*q → a≤b → b≤a+J*L → L≤q →
    (¬cut → ∃P:Prop,∀ i∈Ioc a b,∀ v∈Ioc (y/e) (Y/e),
      hurwitzModularWindow q d i m s (if t then d*g*i else x) X v ↔ P) →
    |∑i∈Ioc a b,hurwitzModularResidual q d e g i m s (if t then d*g*i else x) X y Y|≤
      4*(J*(C*(q:ℝ)^(1/2+ε:ℝ)*sqrt (q.gcd m.natAbs:ℝ)))+
      (if cut then 2*((L:ℝ)*(Y/e:ℕ)/q) else 0)+(b-a:ℕ)*(2/(q:ℝ)):=by
  obtain ⟨C,cp,h⟩:=cross_lower ee
  obtain ⟨D,dp,f⟩:=cross_flat ee
  refine ⟨C+D,by positivity,?_⟩
  intro q d e g qp dd ep gp m s t a b x X y Y J L cut xx yy us ab bj lq uniform
  have :NeZero q:=⟨qp.ne'⟩
  have ru:=Nat.div_le_div_right (c:=e) yy
  let A (i:ℕ):=if t then d*g*i else x
  let E:=hurwitzModularError q (hurwitzDetSign s m)
  let T (i v:ℕ) (u:ℕ):ℝ:=if (q:ℤ)*u<(d:ℤ)*(m-(i:ℤ)*hurwitzDetSign s v) then E i v else 0
  let F (i v:ℕ):ℝ:=if hurwitzModularWindow q d i m s (A i) X v then E i v else 0
  let V:=Ioc (y/e) (Y/e)
  let W:=∑i∈Ioc a b,∑v∈V,F i v
  let U:=(J:ℝ)*((C+D)*(q:ℝ)^(1/2+ε:ℝ)*sqrt (q.gcd m.natAbs:ℝ))
  have ub:|W|≤4*U+(if cut then 2*((L:ℝ)*(Y/e:ℕ)/q) else 0):=by
    by_cases flag:cut
    · rw [ite_eq_left flag]
      have low:=h q d g m s t x a b (y/e) (Y/e) J L dd ru us ab bj lq
      have high:=h q d g m s false X a b (y/e) (Y/e) J L dd ru us ab bj lq
      simp only [Bool.false_eq_true,ite_false] at high
      have dif:W=(∑i∈Ioc a b,∑v∈V,T i v (A i))-(∑i∈Ioc a b,∑v∈V,T i v X):=by
        unfold W;rw [←sum_sub_distrib];apply sum_congr rfl;intro i hi
        rw [←sum_sub_distrib];apply sum_congr rfl;intro v _
        have ih:=Nat.mul_le_mul_left (d*g) (mem_Ioc.mp hi).2
        have ax:A i≤X:=by cases t <;> simp [A] at xx ⊢ <;> omega
        have le: (q:ℤ)*A i≤(q:ℤ)*X:=by exact_mod_cast Nat.mul_le_mul_left q ax
        dsimp only [F,T]
        by_cases ha:hurwitzModularWindow q d i m s (A i) X v
        · rw [ite_eq_left ha,ite_eq_left ha.1,ite_eq_right (not_lt.mpr ha.2),sub_zero]
        · rw [ite_eq_right ha]
          unfold hurwitzModularWindow at ha
          split_ifs <;> first | omega | simp
      rw [dif]
      apply (abs_sub ..).trans
      apply (add_le_add low high).trans
      have z:0≤(J:ℝ)*(D*(q:ℝ)^(1/2+ε:ℝ)*sqrt (q.gcd m.natAbs:ℝ)):=by positivity
      have w:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le (Y/e) (y/e))) (Nat.cast_nonneg L)) (Nat.cast_nonneg q)
      unfold U;linarith only [w,z]
    · obtain ⟨P,ho⟩:=uniform flag
      have eq:W=if P then ∑i∈Ioc a b,∑v∈V,E i v else 0:=by
        unfold W;split
        · next hp =>
            apply sum_congr rfl;intro i hi
            apply sum_congr rfl;intro v hv
            exact ite_eq_left ((ho i hi v hv).mpr hp)
        · next hp =>
            apply sum_eq_zero;intro i hi
            apply sum_eq_zero;intro v hv
            exact ite_eq_right (fun h=>hp ((ho i hi v hv).mp h))
      rw [eq,ite_eq_right flag,add_zero]
      split
      · have flat:=f q (hurwitzDetSign s m) a b (y/e) (Y/e) J L ru ab bj lq
        rw [show (hurwitzDetSign s m).natAbs=m.natAbs by cases s <;> simp [hurwitzDetSign]] at flat
        apply flat.trans
        dsimp only [U];gcongr <;> linarith
      · dsimp only [U];rw [abs_zero];positivity
  have tri (a b:ℝ):|a|≤|b|+|a-b|:=by simpa using abs_add_le b (a-b)
  refine le_trans (tri _ W) (add_le_add ub ?_)
  unfold W;rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans _ (show (∑_i∈Ioc a b,2/(q:ℝ))=(b-a:ℕ)*(2/(q:ℝ)) by rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]).le
  apply sum_le_sum;intro i hi'
  exact residual_window qp dd ep gp (Nat.zero_lt_of_lt (mem_Ioc.mp hi').1) m s (A i) X y Y

end YoungWu

namespace YoungWu

noncomputable def hurwitzCrossGroup (p l:ℕ) (n:ℤ) (s t:Bool) (a b x X y Y d e g:ℕ):ℝ:=
  if e*g∣l then
    (ArithmeticFunction.moebius d:ℝ)*(ArithmeticFunction.moebius e:ℝ)*
      ∑i∈Ioc (a/(d*g)) (b/(d*g)),
        hurwitzModularResidual (l/(e*g)) d e g i (hurwitzModularIntercept p d e g n) s (if t then d*g*i else x) X y Y
  else 0

private theorem cross_axis_one (p l:ℕ) (n:ℤ) (s t:Bool) (a b x X y Y:ℕ)
    {z:HurwitzDeterminantIndex} (hz:z∈hurwitzDeterminantTriples n.natAbs):
    (∑k∈Ioc a b,if hurwitzDeterminantHit k l z then
      hurwitzModularTerm p k l n s (if t then k else x) X y Y z.2.1 z.2.2 (hurwitzDeterminantG z) else 0)=
      hurwitzCrossGroup p l n s t a b x X y Y z.2.1 z.2.2 (hurwitzDeterminantG z):=by
  let d:=z.2.1;let e:=z.2.2;let g:=hurwitzDeterminantG z
  obtain ⟨dp,_,gp,_,_⟩:=hurwitz_determinant_index_facts hz
  have dg:0<d*g:=Nat.mul_pos dp gp
  by_cases el:e*g∣l
  · let F (i:ℕ):=hurwitzModularResidual (l/(e*g)) d e g i (hurwitzModularIntercept p d e g n) s (if t then d*g*i else x) X y Y
    let c:ℝ:=(ArithmeticFunction.moebius d:ℝ)*(ArithmeticFunction.moebius e:ℝ)
    have point (k:ℕ):(if hurwitzDeterminantHit k l z then
        hurwitzModularTerm p k l n s (if t then k else x) X y Y d e g else 0)=
        if d*g∣k then c*F (k/(d*g)) else 0:=by
      have id:hurwitzDeterminantHit k l z ↔ d*g∣k ∧ e*g∣l ∧ (k/(d*g)).Coprime (l/(e*g)):=Iff.rfl
      by_cases co:(k/(d*g)).Coprime (l/(e*g))
      · simp only [id,el,and_true,and_iff_left co]
        by_cases dk:d*g∣k
        · simp only [ite_eq_left dk,hurwitzModularTerm,F,Nat.mul_div_cancel' dk];rfl
        · simp only [ite_eq_right dk]
      · simp only [id,co,and_false,ite_false,F,hurwitzModularResidual,ite_eq_right co,mul_zero,ite_self]
    trans ∑k∈Ioc a b,if d*g∣k then c*F (k/(d*g)) else 0
    · exact sum_congr rfl (fun k _=>point k)
    rw [←sum_filter,←mul_sum,hurwitz_divisor_window dg,hurwitzCrossGroup,ite_eq_left el]
    simp_rw [Nat.mul_div_cancel_left _ dg];rfl
  · rw [hurwitzCrossGroup,ite_eq_right el]
    exact sum_eq_zero (fun k _=>ite_eq_right (fun hk=>el hk.2.1))

theorem hurwitz_cross_axis {p l:ℕ} (hp:p.Prime) (ul:¬p∣l) (lp:0<l)
    {n:ℤ} (np:0<n.natAbs) (s t:Bool) (a b x X y Y:ℕ) (bp:b<p):
    (∑k∈Ioc a b,hurwitzModularPrimeError p k l n s (if t then k else x) X y Y)=
    ∑z∈hurwitzDeterminantTriples n.natAbs,
      hurwitzCrossGroup p l n s t a b x X y Y z.2.1 z.2.2 (hurwitzDeterminantG z):=by
  trans ∑z∈hurwitzDeterminantTriples n.natAbs,∑k∈Ioc a b,if hurwitzDeterminantHit k l z then
      hurwitzModularTerm p k l n s (if t then k else x) X y Y z.2.1 z.2.2 (hurwitzDeterminantG z) else 0
  · rw [sum_comm (s:=hurwitzDeterminantTriples n.natAbs)]
    apply sum_congr rfl;intro k hk
    have kp:=Nat.zero_lt_of_lt (mem_Ioc.mp hk).1
    rw [hurwitz_modular_primitive hp (Nat.not_dvd_of_pos_of_lt kp ((mem_Ioc.mp hk).2.trans_lt bp)) ul kp lp np,sum_filter]
  · exact sum_congr rfl (fun _ hz=>cross_axis_one p l n s t a b x X y Y hz)

end YoungWu

namespace YoungWu
open private card_budget from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part009WeightDecay

def HurwitzCrossCut (p l b Y x X:ℕ) (n:ℤ):Prop:=
  |(p:ℤ)*n-l*x|≤(b:ℤ)*Y ∨ |(p:ℤ)*n-l*X|≤(b:ℤ)*Y ∨ |(p:ℤ)*n|≤(b:ℤ)*l+b*Y

private theorem cross_free {p l b Y x X:ℕ} {n:ℤ} (s t:Bool) (h:¬HurwitzCrossCut p l b Y x X n):
    ∃P:Prop,∀k j:ℕ,k≤b → j≤Y →
    (((l:ℤ)*((if t then k else x:ℕ):ℤ)<(p:ℤ)*n-(k:ℤ)*hurwitzDetSign s j ∧
      (p:ℤ)*n-(k:ℤ)*hurwitzDetSign s j≤(l:ℤ)*X) ↔ P):=by
  refine ⟨(l:ℤ)*((if t then 0 else x:ℕ):ℤ)<(p:ℤ)*n ∧ (p:ℤ)*n≤(l:ℤ)*X,?_⟩
  intro k j kb jy
  have pk:0≤(l:ℤ)*k:=by positivity
  have bk:(l:ℤ)*k≤(b:ℤ)*l:=by rw [mul_comm];exact_mod_cast Nat.mul_le_mul_right l kb
  have kj:|(k:ℤ)*hurwitzDetSign s j|≤(b:ℤ)*Y:=by
    rw [abs_mul];cases s <;> simpa [hurwitzDetSign] using
      (show (k:ℤ)*j≤(b:ℤ)*Y by exact_mod_cast Nat.mul_le_mul kb jy)
  simp only [HurwitzCrossCut,abs_le] at h
  rw [abs_le] at kj
  cases t <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.cast_zero,mul_zero] <;> omega

private theorem cross_rescale {p q d e g l a b x X y Y:ℕ} {n:ℤ}
    (dp:0<d) (ep:0<e) (gp:0<g) (eq:e*g*q=l) (compat:d*e*g∣n.natAbs) (s t:Bool)
    (h:¬HurwitzCrossCut p l b Y x X n):
    ∃P:Prop,∀ i∈Ioc (a/(d*g)) (b/(d*g)),∀ v∈Ioc (y/e) (Y/e),
      hurwitzModularWindow q d i (hurwitzModularIntercept p d e g n) s (if t then d*g*i else x) X v ↔ P:=by
  obtain ⟨P,H⟩:=cross_free s t h
  refine ⟨P,?_⟩
  intro i hi v hv
  have kb:d*g*i≤b:=by
    rw [mul_comm];exact (Nat.le_div_iff_mul_le (Nat.mul_pos dp gp)).mp (mem_Ioc.mp hi).2
  have jy:e*v≤Y:=by rw [mul_comm];exact (Nat.le_div_iff_mul_le ep).mp (mem_Ioc.mp hv).2
  have eg:0<(e:ℤ)*g:=by positivity
  have c:((d*e*g:ℕ):ℤ)∣n:=Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using compat)
  let m:=hurwitzModularIntercept p d e g n
  have id:((d*e*g:ℕ):ℤ)*m=(p:ℤ)*n:=by
    dsimp only [m,hurwitzModularIntercept];rw [mul_left_comm,Int.mul_ediv_cancel' c]
  have mult (u:ℕ):(e:ℤ)*g*(q*u:ℤ)=(l:ℤ)*u:=by rw [←eq];push_cast;ring
  have num:(e:ℤ)*g*(d*(m-(i:ℤ)*hurwitzDetSign s v))=
      (p:ℤ)*n-((d*g*i:ℕ):ℤ)*hurwitzDetSign s (e*v:ℕ):=by
    rw [←id];cases s <;> simp [hurwitzDetSign] <;> ring
  rw [←H _ _ kb jy]
  dsimp only [hurwitzModularWindow]
  rw [←mul_lt_mul_iff_right₀ eg,←mul_le_mul_iff_right₀ eg,mult,mult,num]

noncomputable def hurwitzCrossCost (C ε:ℝ) (l b Y N J:ℕ) (cut:Prop):ℝ:=
  4*(J*(C*(l:ℝ)^(1/2+ε:ℝ)*sqrt N))+
    (if cut then 2*((b:ℝ)*Y/(J*l:ℕ)+(Y:ℝ)*N/l) else 0)+2*(b:ℝ)*N/l

theorem hurwitz_cross_estimate {ε:ℝ} (ee:0<ε):
    ∃C:ℝ,0<C ∧ ∀{p l:ℕ},p.Prime → 0<l → l<p → ∀{n:ℤ},0<n.natAbs →
    ∀(s t:Bool) (a b x X y Y J:ℕ),a≤b → b<p → (if t then b else x)≤X → y≤Y → Y<l → 0<J → b*n.natAbs≤J*l →
    |∑k∈Ioc a b,hurwitzModularPrimeError p k l n s (if t then k else x) X y Y|≤
      (n.natAbs.divisors.card:ℝ)^3*hurwitzCrossCost C ε l b Y n.natAbs J (HurwitzCrossCut p l b Y x X n):=by
  obtain ⟨C,cp,main⟩:=hurwitz_cross_layer ee
  refine ⟨C,cp,?_⟩
  intro p l hp lp ll n np s t a b x X y Y J ab bp xx yy ys jp width
  rw [hurwitz_cross_axis hp (Nat.not_dvd_of_pos_of_lt lp ll) lp np s t a b x X y Y bp]
  apply (abs_sum_le_sum_abs ..).trans
  let K:=hurwitzCrossCost C ε l b Y n.natAbs J (HurwitzCrossCut p l b Y x X n)
  have k0:0≤K:=by dsimp only [K,hurwitzCrossCost];split <;> positivity
  trans ∑_z∈hurwitzDeterminantTriples n.natAbs,K
  · apply sum_le_sum;intro z hz
    obtain ⟨dp,ep,gp,id,dn⟩:=hurwitz_determinant_index_facts hz
    let d:=z.2.1;let e:=z.2.2;let g:=hurwitzDeterminantG z
    have compat:d*e*g∣n.natAbs:=id.symm ▸ dn
    by_cases el:e*g∣l
    · let q:=l/(e*g)
      have qp:0<q:=Nat.div_pos (Nat.le_of_dvd lp el) (Nat.mul_pos ep gp)
      have eq:e*g*q=l:=Nat.mul_div_cancel' el
      have ql:q≤l:=Nat.div_le_self ..
      have eg:e*g≤n.natAbs:=by
        apply Nat.le_of_dvd np
        exact dvd_trans (show e*g∣d*e*g by rw [mul_assoc];exact dvd_mul_left ..) compat
      obtain ⟨L,bj,lq,area,edge⟩:=hurwitz_modular_stripes (a:=a) (Y:=Y) dp ep gp qp eq eg jp width
      have lim:(if t then d*g*(b/(d*g)) else x)≤X:=by
        have le:=Nat.mul_div_le b (d*g)
        cases t <;> simp at xx ⊢ <;> omega
      have us:Y/e<g*q:=by
        rw [Nat.div_lt_iff_lt_mul ep,mul_comm,←mul_assoc,eq];exact ys
      have M:=main q d e g qp dp ep gp (hurwitzModularIntercept p d e g n) s t
        (a/(d*g)) (b/(d*g)) x X y Y J L (HurwitzCrossCut p l b Y x X n) lim yy us (Nat.div_le_div_right ab) bj lq
        (cross_rescale dp ep gp eq compat s t)
      have gcd:=hurwitz_modular_gcd hp qp (ql.trans_lt ll) np compat
      have mu (t:ℕ):|(ArithmeticFunction.moebius t:ℝ)|≤1:=by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=t)
      have mg:|(ArithmeticFunction.moebius d:ℝ)*(ArithmeticFunction.moebius e:ℝ)|≤1:=by
        rw [abs_mul];simpa only [one_mul] using mul_le_mul (mu d) (mu e) (abs_nonneg _) zero_le_one
      rw [hurwitzCrossGroup,ite_eq_left el,abs_mul]
      apply (mul_le_of_le_one_left (abs_nonneg _) mg).trans
      apply M.trans
      apply add_le_add _ edge
      apply add_le_add
      · have u:0≤(1/2:ℝ)+ε:=by positivity
        gcongr
      · split
        · exact mul_le_mul_of_nonneg_left area (by norm_num)
        · exact le_rfl
    · rw [hurwitzCrossGroup,ite_eq_right el,abs_zero];exact k0
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_budget n.natAbs) k0

end YoungWu
end

-- CrossPower
section
open Real Finset
open scoped Classical
namespace YoungWu

set_option maxHeartbeats 650000 in
private theorem cross_height_card {p:ℕ} (pp:0<p) {R:ℝ} (r1:1≤R)
    {z L:ℤ} (le:(L:ℝ)≤2*R*p) (S:Finset ℤ) (bound:∀n∈S,|(p:ℤ)*n-z|≤L):
    (S.card:ℝ)≤5*R:=by
  rcases S.eq_empty_or_nonempty with se|h
  · rw [se,card_empty,Nat.cast_zero];linarith
  let a:=S.min' h
  let b:=S.max' h
  have ab:a≤b:=S.min'_le _ (S.max'_mem h)
  have ra:-(L:ℝ)≤(p:ℝ)*a-z:=by exact_mod_cast (abs_le.mp (bound _ (S.min'_mem h))).1
  have rb:(p:ℝ)*b-z≤L:=by exact_mod_cast (abs_le.mp (bound _ (S.max'_mem h))).2
  have m:S⊆Icc a b:=fun i hi=>mem_Icc.mpr ⟨S.min'_le _ hi,S.le_max' _ hi⟩
  have c:(#(Icc a b):ℝ)=b+1-(a:ℝ):=by
    exact_mod_cast Int.card_Icc_of_le _ _ (show a≤b+1 by omega)
  apply (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card m)).trans
  rw [c]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr pp)
  linarith only [le,ra,rb,mul_le_mul_of_nonneg_left r1 (Nat.cast_nonneg p : (0:ℝ)≤p)]

set_option maxHeartbeats 650000 in
theorem hurwitz_cross_cut_card {p:ℕ} (pp:0<p) {R:ℝ} (r1:1≤R)
    {b l x X Y:ℕ} (byr:(b:ℝ)*Y≤R*p) (blr:(b:ℝ)*l≤R*p) (S:Finset ℤ):
    ((S.filter (HurwitzCrossCut p l b Y x X)).card:ℝ)≤15*R:=by
  let D (z L:ℤ):=S.filter (fun n:ℤ=>|(p:ℤ)*n-z|≤L)
  let a:ℤ:=(b:ℤ)*Y
  let c:ℤ:=(b:ℤ)*l+a
  have bd (z L:ℤ) (le:(L:ℝ)≤2*R*p):((D z L).card:ℝ)≤5*R:=
    cross_height_card pp r1 le _ (fun _ h=>(mem_filter.mp h).2)
  have la:(a:ℝ)≤2*R*p:=by dsimp only [a];push_cast;linarith only [byr,show 0≤(b:ℝ)*Y by positivity]
  have lc:(c:ℝ)≤2*R*p:=by dsimp only [c,a];push_cast;linarith only [byr,blr]
  let A:=D ((l:ℤ)*x) a;let B:=D ((l:ℤ)*X) a;let C:=D 0 c
  have sub:S.filter (HurwitzCrossCut p l b Y x X)⊆A∪B∪C:=by
    intro n hn
    obtain ⟨h,u⟩:=mem_filter.mp hn
    simpa only [mem_union,A,B,C,D,mem_filter,h,true_and,a,c,sub_zero,or_assoc] using
      (show |(p:ℤ)*n-l*x|≤a ∨ |(p:ℤ)*n-l*X|≤a ∨ |(p:ℤ)*n|≤c from u)
  have lim:=((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have lim':((S.filter (HurwitzCrossCut p l b Y x X)).card:ℝ)≤(A.card:ℝ)+B.card+C.card:=by exact_mod_cast lim
  exact lim'.trans ((add_le_add (add_le_add (bd _ _ la) (bd _ _ la)) (bd _ _ lc)).trans_eq (by ring))

end YoungWu

namespace YoungWu

noncomputable def hurwitzCrossGeometry (B b Y D J G:ℝ):ℝ:=
  J*B*sqrt B*sqrt D + G*(b*Y/J+Y*D) + b*D

set_option maxHeartbeats 900000 in

theorem hurwitz_cross_family {ε:ℝ} (ee:0<ε):
    ∃K:ℝ,0≤K ∧ ∀{p:ℕ},p.Prime → ∀(s t:Bool) (a b A B x X y Y D J:ℕ),
    a≤b → b<p → B<p → B≤2*(A+1) → (if t then b else x)≤X → y≤Y →
    D≤p^3 → 0<J → b*D≤J*(A+1) →
    ∀(S:ℕ→Finset ℤ) (M G:ℝ),0≤M → 0≤G →
    (∀l∈Ioc (max A y) B,((S l).card:ℝ)≤M) →
    (∀l∈Ioc (max A y) B,∀n∈S l,0<n.natAbs ∧ n.natAbs≤D ∧
      (HurwitzCrossCut p l b (min Y (l-1)) x X n → 1≤G)) →
    (∑l∈Ioc (max A y) B,∑n∈S l,
      |∑k∈Ioc a b,hurwitzModularPrimeError p k l n s (if t then k else x) X y (min Y (l-1))|) ≤
       K*(p:ℝ)^ε*M*hurwitzCrossGeometry B b Y D J G:=by
  have he:0<ε/2:=by positivity
  obtain ⟨C,cp,h⟩:=hurwitz_cross_estimate he
  obtain ⟨L,lp,tau⟩:=hurwitz_modular_tau he
  refine ⟨L*(4*C+4),by positivity,?_⟩
  intro p hp s t a b A B x X y Y D J ab bp bp' dy xx yy dl jp width S M G m0 g0 card heights
  have pr:0<(p:ℝ):=Nat.cast_pos.mpr hp.pos
  have w:1≤(p:ℝ)^(ε/2):=one_le_rpow (by exact_mod_cast hp.one_le) he.le
  let U:ℝ:=(A:ℝ)+1
  have up:0<U:=by dsimp only [U];positivity
  let V:ℝ:=4*(J*(C*(sqrt B*(p:ℝ)^(ε/2))*sqrt D))+
    2*(G*((b:ℝ)*Y/J/U+(Y:ℝ)*D/U))+2*(b:ℝ)*D/U
  have v0:0≤V:=by dsimp only [V];positivity
  have col (l:ℕ) (hl:l∈Ioc (max A y) B):
      (∑n∈S l,|∑k∈Ioc a b,hurwitzModularPrimeError p k l n s
      (if t then k else x) X y (min Y (l-1))|)≤M*(L*(p:ℝ)^(ε/2)*V):=by
    obtain ⟨al,lB⟩:=mem_Ioc.mp hl
    obtain ⟨al',yl⟩:=max_lt_iff.mp al
    have l0:=Nat.zero_lt_of_lt al
    have lp':0<(l:ℝ):=Nat.cast_pos.mpr l0
    have ul:U≤(l:ℝ):=by dsimp only [U];exact_mod_cast al'
    let v:=min Y (l-1)
    have vy:v≤Y:=min_le_left ..
    have yv:y≤v:=le_min yy (by omega)
    have vl:v<l:=(min_le_right ..).trans_lt (by omega)
    have wl:=width.trans (Nat.mul_le_mul_left J al')
    have exp:(l:ℝ)^(1/2+ε/2:ℝ) ≤ sqrt B*(p:ℝ)^(ε/2):=by
      rw [rpow_add lp',sqrt_eq_rpow];gcongr;exact lB.trans bp'.le
    trans ∑_n∈S l,L*(p:ℝ)^(ε/2)*V
    · apply sum_le_sum;intro n hn
      obtain ⟨np,nd,flag⟩:=heights l hl n hn
      apply (h hp l0 (lB.trans_lt bp') np s t a b x X y v J ab bp xx yv vl jp
        ((Nat.mul_le_mul_left b nd).trans wl)).trans
      apply mul_le_mul (tau p _ np (nd.trans dl)) _ _ (by positivity)
      · unfold hurwitzCrossCost V
        apply add_le_add _ (by gcongr)
        apply add_le_add (by gcongr)
        split
        · next cut =>
            have f:=flag cut
            rw [Nat.cast_mul,←div_div]
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            apply le_trans (le_mul_of_one_le_left (by positivity) f)
            gcongr
        · positivity
      · unfold hurwitzCrossCost;split <;> positivity
    · rw [sum_const,nsmul_eq_mul];gcongr;exact card l hl
  apply (sum_le_sum col).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Ioc]
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le B (max A y))) (by positivity)).trans
  have bu:(B:ℝ)≤2*U:=by dsimp only [U];exact_mod_cast dy
  let P:ℝ:=(J:ℝ)*B*sqrt B*sqrt D
  let Q:ℝ:=G*((b:ℝ)*Y/J+(Y:ℝ)*D)+(b:ℝ)*D
  have q0:0≤Q:=by dsimp only [Q];positivity
  have p0:0≤P:=by dsimp only [P];positivity
  have cv:(B:ℝ)*V≤(4*C+4)*(p:ℝ)^(ε/2)*(P+Q):=by
    calc
      _ = 4*C*(p:ℝ)^(ε/2)*P+2*((B:ℝ)/U)*Q:=by dsimp only [P,Q,V];ring
      _ ≤ 4*C*(p:ℝ)^(ε/2)*P+2*2*Q:=by gcongr;exact (div_le_iff₀ up).mpr bu
      _ ≤ _:=by
        have t1:=mul_le_mul_of_nonneg_right w q0
        linarith only [t1,show 0≤C*(p:ℝ)^(ε/2)*Q by positivity,show 0≤(p:ℝ)^(ε/2)*P by positivity]
  calc
    _ = L*(p:ℝ)^(ε/2)*M*((B:ℝ)*V):=by ring
    _ ≤ L*(p:ℝ)^(ε/2)*M*((4*C+4)*(p:ℝ)^(ε/2)*(P+Q)):=by gcongr
    _ = _:=by
      rw [show (p:ℝ)^ε=(p:ℝ)^(ε/2)*(p:ℝ)^(ε/2) by rw [←rpow_add pr];congr 1;ring]
      dsimp only [P,Q,hurwitzCrossGeometry];ring

end YoungWu

namespace YoungWu

noncomputable def hurwitzCrossBudget (B b Y D J J' R:ℝ):ℝ:=
  3*D*hurwitzCrossGeometry B b Y D J 0 + 15*R*hurwitzCrossGeometry B b Y D J' 1

noncomputable def hurwitzCrossSum (p:ℕ) (s:Bool) (a b A B x X y Y D:ℕ):ℝ:=
  ∑l∈Ioc (max A y) B,∑n∈hurwitzCompactLevels D,∑k∈Ioc a b,
    hurwitzModularPrimeError p k l n s (max x k) X y (min Y (l-1))

private theorem cross_join {ε:ℝ} (ee:0<ε):
    ∃K:ℝ,0≤K ∧ ∀{p:ℕ},p.Prime → ∀(s t:Bool) (a b A B x X y Y D J J':ℕ) {R:ℝ},
    1≤R → a≤b → b<p → B<p → B≤2*(A+1) → (if t then b else x)≤X → y≤Y →
    0<D → D≤p^3 → 0<J → J≤J' → b*D≤J*(A+1) → (b:ℝ)*Y≤R*p → (b:ℝ)*B≤R*p →
    |∑l∈Ioc (max A y) B,∑n∈hurwitzCompactLevels D,∑k∈Ioc a b,
      hurwitzModularPrimeError p k l n s (if t then k else x) X y (min Y (l-1))| ≤
       K*(p:ℝ)^ε*hurwitzCrossBudget B b Y D J J' R:=by
  obtain ⟨K,k0,f⟩:=hurwitz_cross_family ee
  refine ⟨K,k0,?_⟩
  intro p hp s t a b A B x X y Y D J J' R r1 ab bp bp' dy xx yy dp dl jp jj wd yr br
  let S:=hurwitzCompactLevels D
  let C (l:ℕ):=HurwitzCrossCut p l b (min Y (l-1)) x X
  let E (l:ℕ) (n:ℤ):=|∑k∈Ioc a b,hurwitzModularPrimeError p k l n s (if t then k else x) X y (min Y (l-1))|
  have sm (n:ℤ) (hn:n∈S):0<n.natAbs ∧ n.natAbs≤D:=by
    simp only [S,hurwitzCompactLevels,mem_erase,mem_Icc] at hn;omega
  have sc:((S.card:ℝ))≤3*(D:ℝ):=hurwitz_modular_layer_card dp _ (fun n hn=>(sm n hn).2)
  have r0:0<R:=zero_lt_one.trans_le r1
  have f1:=f hp s t a b A B x X y Y D J ab bp bp' dy xx yy dl jp wd
    (fun l=>S.filter (fun n=>¬C l n)) (3*D) 0 (by positivity) le_rfl
    (fun _ _=>(Nat.cast_le.mpr (card_filter_le ..)).trans sc)
    (fun _ _ n hn=>⟨(sm n (mem_filter.mp hn).1).1,(sm n (mem_filter.mp hn).1).2,
       fun hh=>False.elim ((mem_filter.mp hn).2 hh)⟩)
  have f2:=f hp s t a b A B x X y Y D J' ab bp bp' dy xx yy dl (jp.trans_le jj)
    (wd.trans (Nat.mul_le_mul_right _ jj))
    (fun l=>S.filter (C l)) (15*R) 1 (by positivity) zero_le_one
    (fun l hl=>hurwitz_cross_cut_card hp.pos r1
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (min_le_left Y (l-1))) (Nat.cast_nonneg b)).trans yr)
      ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (mem_Ioc.mp hl).2) (Nat.cast_nonneg b)).trans br) S)
    (fun _ _ n hn=>⟨(sm n (mem_filter.mp hn).1).1,(sm n (mem_filter.mp hn).1).2,fun _=>le_rfl⟩)
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun _ _=>abs_sum_le_sum_abs ..)).trans
  have col (l:ℕ):(∑n∈S,E l n)=
      (∑n∈S.filter (fun n=>¬C l n),E l n)+(∑n∈S.filter (C l),E l n):=by
    rw [add_comm,sum_filter_add_sum_filter_not]
  change (∑l∈Ioc (max A y) B,∑n∈S,E l n)≤_
  simp_rw [col,sum_add_distrib]
  exact (add_le_add f1 f2).trans_eq (by unfold hurwitzCrossBudget;ring)

theorem hurwitz_cross_box {ε:ℝ} (ee:0<ε):
    ∃K:ℝ,0≤K ∧ ∀{p:ℕ},p.Prime → ∀(s:Bool) (a b A B x X y Y D J J':ℕ) {R:ℝ},
    1≤R → a≤b → b<p → B<p → B≤2*(A+1) → b≤X → x≤X → y≤Y →
    0<D → D≤p^3 → 0<J → J≤J' → b*D≤J*(A+1) → (b:ℝ)*Y≤R*p → (b:ℝ)*B≤R*p →
    |hurwitzCrossSum p s a b A B x X y Y D| ≤
       K*(p:ℝ)^ε*hurwitzCrossBudget B b Y D J J' R:=by
  obtain ⟨K,k0,f⟩:=cross_join ee
  refine ⟨K+K,by positivity,?_⟩
  intro p hp s a b A B x X y Y D J J' R r1 ab bp bp' dy bx xx yy dp dl jp jj wd yr br
  let v:=min b (max a x)
  have av:a≤v:=le_min ab (le_max_left ..)
  have vb:v≤b:=min_le_left ..
  have f1:=f hp s false a v A B x X y Y D J J' r1 av (vb.trans_lt bp) bp' dy
    (by simpa using xx) yy dp dl jp jj ((Nat.mul_le_mul_right _ vb).trans wd)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr vb) (Nat.cast_nonneg Y)).trans yr)
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr vb) (Nat.cast_nonneg B)).trans br)
  have f2:=f hp s true v b A B x X y Y D J J' r1 vb bp bp' dy bx yy dp dl jp jj wd yr br
  let F (l:ℕ) (n:ℤ) (k w:ℕ):=hurwitzModularPrimeError p k l n s w X y (min Y (l-1))
  have row (l:ℕ) (n:ℤ):
      (∑k∈Ioc a b,F l n k (max x k))=
      (∑k∈Ioc a v,F l n k (if false then k else x))+(∑k∈Ioc v b,F l n k (if true then k else x)):=by
    rw [←sum_Ioc_consecutive (fun k=>F l n k (max x k)) av vb]
    congr 1
    · apply sum_congr rfl;intro k hk;obtain ⟨ak,kv⟩:=mem_Ioc.mp hk
      dsimp only [v] at kv;rw [max_eq_left (by omega:k≤x)];rfl
    · apply sum_congr rfl;intro k hk;obtain ⟨vk,kb⟩:=mem_Ioc.mp hk
      dsimp only [v] at vk;rw [max_eq_right (by omega:x≤k)];rfl
  change |∑l∈Ioc (max A y) B,∑n∈hurwitzCompactLevels D,∑k∈Ioc a b,F l n k (max x k)|≤_
  simp_rw [row,sum_add_distrib]
  apply (abs_add_le ..).trans
  apply (add_le_add f1 f2).trans
  have r0:0<R:=zero_lt_one.trans_le r1
  rw [add_mul,add_mul (K*(p:ℝ)^ε)]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  dsimp only [hurwitzCrossBudget,hurwitzCrossGeometry];gcongr

end YoungWu

namespace YoungWu

structure HurwitzCrossScale (p R T Z b B X Y:ℝ):Prop where
  t1:1≤T
  p14:T^14=p
  r1:1≤R
  z0:0≤Z
  b0:0≤b
  y0:0≤Y
  bx:b≤X
  yB:Y≤B
  order:B≤X
  first:b*X≤R*p
  second:Y*B≤R*p
  product:Z^2=X*b*(Y*B)
  near:X*B≤Z*T

namespace HurwitzCrossScale
variable {p R T Z b B X Y:ℝ} (h:HurwitzCrossScale p R T Z b B X Y)
include h

theorem base :
    0<T ∧ 0<R ∧ 0<p ∧ Z≤R*p ∧ b*Y≤Z ∧ b*B≤R*p ∧ b≤R*T^7:=by
  have t:0<T:=zero_lt_one.trans_le h.t1
  have r:0<R:=zero_lt_one.trans_le h.r1
  have pp:0<p:=h.p14 ▸ by positivity
  have b0:=h.b0;have y0:=h.y0
  have B0:=y0.trans h.yB;have x0:=b0.trans h.bx
  have u:b*Y≤X*B:=mul_le_mul h.bx h.yB y0 x0
  have e:Z^2=b*Y*(X*B):=h.product.trans (by ring)
  refine ⟨t,r,pp,?_,?_,(mul_le_mul_of_nonneg_left h.order b0).trans h.first,?_⟩
  · apply le_of_sq_le_sq _ (by positivity)
    rw [h.product,mul_comm X b,sq (R*p)]
    exact mul_le_mul h.first h.second (by positivity) (by positivity)
  · apply le_of_sq_le_sq _ h.z0
    rw [e,sq (b*Y)]
    exact mul_le_mul_of_nonneg_left u (by positivity)
  · apply le_of_sq_le_sq _ (by positivity)
    calc
      b^2 ≤ b*X:=by rw [sq];exact mul_le_mul_of_nonneg_left h.bx b0
      _ ≤ R*p:=h.first
      _ ≤ R*(R*p):=le_mul_of_one_le_left (by positivity) h.r1
      _ = _:=by rw [←h.p14];ring

theorem geometry {D:ℝ} (d1:1≤D) (dn:D*p≤X*B+Y*b) (cap:X*B≤p*(D+1)):
    D≤2*R*T ∧ D*T^13≤2*Z ∧ B≤2*R*T^8 ∧ B*sqrt B*sqrt D≤4*R*T^11*D:=by
  obtain ⟨t,r,pp,zp,byz,_,_⟩:=h.base
  have b0:=h.b0;have y0:=h.y0;have z0:=h.z0
  have B0:=y0.trans h.yB;have x0:=b0.trans h.bx;have dp:0<D:=zero_lt_one.trans_le d1
  have r1:=h.r1;have t1:=h.t1
  have dt:D*p≤2*Z*T:=by
    have a:=le_mul_of_one_le_right z0 t1
    linarith only [a,h.near,dn,byz]
  have dt1:D≤2*R*T:=by
    apply le_of_mul_le_mul_right _ pp
    exact dt.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left zp
      (by norm_num: (0:ℝ)≤2)) t.le).trans_eq (by ring))
  have dz:D*T^13≤2*Z:=by
    apply le_of_mul_le_mul_right _ t
    simpa only [mul_assoc,←pow_succ,h.p14] using (show D*T^13*T≤2*Z*T by
      rw [mul_assoc,←pow_succ,h.p14];exact dt)
  have bb:B^2≤2*p*D:=by
    calc
      B^2 ≤ X*B:=by rw [sq];exact mul_le_mul_of_nonneg_right h.order B0
      _ ≤ p*(D+1):=cap
      _ ≤ p*(2*D):=mul_le_mul_of_nonneg_left (by linarith) pp.le
      _ = _:=by ring
  have B8:B≤2*R*T^8:=by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ 2*p*D:=bb
      _ ≤ 2*p*(2*R*T):=by gcongr
      _ ≤ 2*p*(2*R*T)*(R*T):=le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le r1 t1)
      _ = _:=by rw [←h.p14];ring
  have B4:sqrt B≤2*R*T^4:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt B0]
    exact B8.trans ((le_mul_of_one_le_left (by positivity) (show 1≤2*R by linarith)).trans_eq (by ring))
  have d7:B*sqrt D≤2*T^7*D:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt dp.le]
    exact (mul_le_mul_of_nonneg_right bb dp.le).trans ((le_mul_of_one_le_left (by positivity)
      (show (1:ℝ)≤2 by norm_num)).trans_eq (by rw [←h.p14];ring))
  refine ⟨dt1,dz,B8,?_⟩
  rw [mul_right_comm]
  exact (mul_le_mul d7 B4 (sqrt_nonneg _) (by positivity)).trans_eq (by ring)

end HurwitzCrossScale
end YoungWu

namespace YoungWu.HurwitzCrossScale
variable {p R T Z b B X Y:ℝ} (h:HurwitzCrossScale p R T Z b B X Y)
include h

set_option maxHeartbeats 900000 in
theorem budget {D J J':ℝ} (d1:1≤D) (dn:D*p≤X*B+Y*b) (cap:X*B≤p*(D+1))
    (j0:0≤J) (j5:J≤5*R) (jt:T≤J') (j5':J'≤5*R*T):
    hurwitzCrossBudget B b Y D J J' R≤1000*R^3*Z/T:=by
  obtain ⟨t,r,pp,zp,byz,_,b7⟩:=h.base
  obtain ⟨dt,dz,B8,BD⟩:=h.geometry d1 dn cap
  have dp:0<D:=zero_lt_one.trans_le d1
  have r1:=h.r1;have t1:=h.t1;have z0:=h.z0;have b0:=h.b0;have y0:=h.y0
  have B0:=y0.trans h.yB
  have b1:b*D*T*T≤2*R^2*Z:=by
    have lo:b*T*T≤R^2*T^13:=by
      calc
        _ ≤ R*T^7*T*T:=by gcongr
        _ = R*T^9:=by ring
        _ ≤ R^2*T^13:=by gcongr <;> first | exact le_self_pow₀ r1 (by decide) | norm_num
    rw [show b*D*T*T=(b*T*T)*D by ring]
    exact (mul_le_mul_of_nonneg_right lo dp.le).trans ((show R^2*T^13*D=R^2*(D*T^13) by ring).le.trans
      ((mul_le_mul_of_nonneg_left dz (by positivity:0≤R^2)).trans_eq (by ring)))
  have y1:Y*D*T≤4*R^2*Z:=by
    have lo:Y*T≤2*R^2*T^13:=by
      calc
        _ ≤ 2*R*T^8*T:=by gcongr;exact h.yB.trans B8
        _ = 2*R*T^9:=by ring
        _ ≤ 2*R^2*T^13:=by gcongr <;> first | exact le_self_pow₀ r1 (by decide) | norm_num
    rw [show Y*D*T=(Y*T)*D by ring]
    exact (mul_le_mul_of_nonneg_right lo dp.le).trans ((show 2*R^2*T^13*D=2*R^2*(D*T^13) by ring).le.trans
      ((mul_le_mul_of_nonneg_left dz (by positivity:0≤2*R^2)).trans_eq (by ring)))
  have main:5*R*T*(B*sqrt B*sqrt D)*T≤40*R^2*Z:=by
    calc
      _ ≤ 5*R*T*(4*R*T^11*D)*T:=by gcongr
      _ = 20*R^2*(D*T^13):=by ring
      _ ≤ 20*R^2*(2*Z):=by gcongr
      _ = _:=by ring
  have f:hurwitzCrossGeometry B b Y D J 0*T*T≤42*R^2*Z:=by
    have a:J*B*sqrt B*sqrt D*T*T≤40*R^2*Z:=by
      calc
        _ = J*T*(B*sqrt B*sqrt D)*T:=by ring
        _ ≤ 5*R*T*(B*sqrt B*sqrt D)*T:=by gcongr
        _ ≤ _:=main
    unfold hurwitzCrossGeometry
    linarith only [a,b1]
  have g:hurwitzCrossGeometry B b Y D J' 1*T≤47*R^2*Z:=by
    have a:J'*B*sqrt B*sqrt D*T≤40*R^2*Z:=by
      calc
        _ = J'*(B*sqrt B*sqrt D)*T:=by ring
        _ ≤ 5*R*T*(B*sqrt B*sqrt D)*T:=by gcongr
        _ ≤ _:=main
    have b2:=(le_mul_of_one_le_right (show 0≤b*D*T by positivity) t1).trans b1
    have w:b*Y/J'*T≤R^2*Z:=by
      apply (mul_le_mul_of_nonneg_left jt (div_nonneg (mul_nonneg b0 y0) (t.le.trans jt))).trans
      rw [div_mul_cancel₀ _ (t.trans_le jt).ne']
      exact byz.trans (le_mul_of_one_le_left z0 (one_le_pow₀ r1))
    unfold hurwitzCrossGeometry
    linarith only [a,y1,w,b2]
  rw [le_div_iff₀ t]
  let F:=hurwitzCrossGeometry B b Y D J 0
  have f0:0≤F:=by dsimp only [F,hurwitzCrossGeometry];positivity
  have cost:3*D*F*T≤252*R^3*Z:=by
    calc
      _ ≤ 3*(2*R*T)*F*T:=by gcongr
      _ = 6*R*(F*T*T):=by ring
      _ ≤ 6*R*(42*R^2*Z):=by gcongr
      _ = _:=by ring
  have more:=mul_le_mul_of_nonneg_left g (show 0≤15*R by positivity)
  dsimp only [F] at cost
  unfold hurwitzCrossBudget
  linarith only [cost,more,show 0≤R^3*Z by positivity]

end YoungWu.HurwitzCrossScale

namespace YoungWu
open private void_prime from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part039AnnularDistinctCross

private theorem cross_reduce {p a b A B x X y Y N D:ℕ} (s:Bool) (dn:D≤N) (cap:X*B+Y*b<p*(D+1)):
    hurwitzCrossSum p s a b A B x X y Y N=hurwitzCrossSum p s a b A B x X y Y D:=by
  unfold hurwitzCrossSum
  apply sum_congr rfl;intro l hl
  symm
  apply sum_subset
  · intro n hn;simp only [hurwitzCompactLevels,mem_erase,mem_Icc] at hn ⊢;omega
  · intro n hn h
    apply sum_eq_zero;intro k hk
    apply hurwitz_modular_vanish s (Nat.zero_lt_of_lt (mem_Ioc.mp hl).1)
    have e:D+1≤n.natAbs:=by simp only [hurwitzCompactLevels,mem_erase,mem_Icc] at hn h;omega
    exact (Nat.add_le_add (Nat.mul_le_mul_left X (mem_Ioc.mp hl).2)
      (Nat.mul_le_mul (min_le_left ..) (mem_Ioc.mp hk).2)).trans_lt (cap.trans_le (Nat.mul_le_mul_left p e))

theorem hurwitz_cross_trim (p:ℕ) (s:Bool) (a b A B x X y Y N:ℕ):
    hurwitzCrossSum p s a b A B x X y Y N=hurwitzCrossSum p s a (min b X) A B x X y Y N:=by
  unfold hurwitzCrossSum
  apply sum_congr rfl;intro l hl;apply sum_congr rfl;intro n _
  symm;apply sum_subset
  · intro k hk;exact mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1,(mem_Ioc.mp hk).2.trans (min_le_left ..)⟩
  · intro k hk no
    have xk:X≤k:=by simp only [mem_Ioc] at hk no;omega
    exact void_prime s (Nat.zero_lt_of_lt (mem_Ioc.mp hl).1) (Or.inl (xk.trans (le_max_right ..)))

private theorem empty_height (p:ℕ) (s:Bool) (a b A B x X y Y:ℕ):
    hurwitzCrossSum p s a b A B x X y Y 0=0:=by
  have e:hurwitzCompactLevels 0=∅:=by
    apply eq_empty_iff_forall_notMem.mpr;intro n hn
    simp only [hurwitzCompactLevels,mem_erase,mem_Icc] at hn;omega
  simp only [hurwitzCrossSum,e,sum_empty,sum_const_zero]

set_option maxHeartbeats 1100000 in

theorem hurwitz_cross_prefix {ε:ℝ} (ee:0<ε):
    ∃K:ℝ,0≤K ∧ ∀(p:ℕ) [Fact p.Prime] (s:Bool) (a b A B x X y Y U W V L:ℕ),
      b≤U → B≤W → X≤V → Y≤L → U<p → W<p → W≤2*(A+1) → V≤p^2 → L≤p^2 →
      x≤X → y≤Y → ∀{R Z:ℝ},
      HurwitzCrossScale p R ((p:ℝ)^(1/14:ℝ)) Z U W V L →
      |hurwitzCrossSum p s a b A B x X y Y (p^3)|≤K*R^3*Z*(p:ℝ)^(-(1/14)+ε:ℝ):=by
  obtain ⟨C,c0,h⟩:=hurwitz_cross_box ee
  refine ⟨1000*C,by positivity,?_⟩
  intro p _ s a b A B x X y Y U W V L bu bw xv yl up wp dy vp lp xx yy R Z sc
  let T:ℝ:=(p:ℝ)^(1/14:ℝ)
  have t1:1≤T:=sc.t1
  obtain ⟨tp,rp,pp,zp,uy,ub,_⟩:=sc.base
  have z0:=sc.z0
  have hp:= (Fact.out:p.Prime)
  have hp0:=hp.pos
  let D:ℕ:=(V*W+L*U)/p
  have D3:D≤p^3:=by
    exact (Nat.div_le_div_right (hurwitz_modular_compact_cap hp up wp vp lp)).trans_eq
      (Nat.mul_div_cancel_left _ hp0)
  have dn:D*p≤V*W+L*U:=Nat.div_mul_le_self ..
  have lim:V*W+L*U<p*(D+1):=by
    rw [mul_comm p,←Nat.div_lt_iff_lt_mul hp0];exact Nat.lt_succ_self _
  have ncap: X*B+Y*b<p*(D+1):=(Nat.add_le_add (Nat.mul_le_mul xv bw) (Nat.mul_le_mul yl bu)).trans_lt lim
  rw [cross_reduce s D3 ncap]
  by_cases pos:0<D
  case neg =>
    rw [Nat.eq_zero_of_not_pos pos,empty_height,abs_zero];positivity
  rw [hurwitz_cross_trim]
  by_cases ax:a ≤ min b X
  case neg =>
    simp only [hurwitzCrossSum,Ioc_eq_empty_of_le (le_of_not_ge ax),sum_empty,sum_const_zero,abs_zero]
    positivity
  let J:=⌈4*R⌉₊
  let J':=⌈4*R*T⌉₊
  have j4:4*R≤(J:ℝ):=Nat.le_ceil _
  have r1:=sc.r1
  have j5:(J:ℝ)≤5*R:=(Nat.ceil_lt_add_one (by positivity:0≤4*R)).le.trans (by linarith)
  have jt:T≤(J':ℝ):=(le_mul_of_one_le_left tp.le (show 1≤4*R by linarith)).trans (Nat.le_ceil _)
  have j5':(J':ℝ)≤5*R*T:=by
    apply (Nat.ceil_lt_add_one (by positivity:0≤4*R*T)).le.trans
    linarith only [one_le_mul_of_one_le_of_one_le r1 t1]
  have jp:0<J:=Nat.cast_pos (α:=ℝ) |>.mp ((show 0<4*R by positivity).trans_le j4)
  have jj:J≤J':=Nat.ceil_mono (le_mul_of_one_le_right (by positivity) t1)
  have dr:(D:ℝ)*p≤(V:ℝ)*W+L*U:=by exact_mod_cast dn
  have cpr:(V:ℝ)*W≤(p:ℝ)*((D:ℝ)+1):=by
    exact_mod_cast (Nat.le_add_right (V*W) (L*U)).trans lim.le
  have cost:=sc.budget (by exact_mod_cast pos:1≤(D:ℝ)) dr cpr (Nat.cast_nonneg J) j5 jt j5'
  have wu:(U:ℝ)*D≤(J:ℝ)*(A+1:ℕ):=by
    have l1:(L:ℝ)*U≤(V:ℝ)*W:=by rw [mul_comm];exact mul_le_mul sc.bx sc.yB sc.y0 (by positivity)
    have h0: (U:ℝ)*D≤2*R*W:=by
      apply le_of_mul_le_mul_right _ pp
      calc
        _ = (U:ℝ)*(D*p):=by ring
        _ ≤ (U:ℝ)*(2*(V:ℝ)*W):=mul_le_mul_of_nonneg_left (by linarith only [l1,dr]) (Nat.cast_nonneg _)
        _ = 2*((U:ℝ)*V)*W:=by ring
        _ ≤ 2*(R*p)*W:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sc.first (by norm_num)) (Nat.cast_nonneg _)
        _ = _:=by ring
    apply h0.trans
    have w:(W:ℝ)≤2*(A+1:ℕ):=by exact_mod_cast dy
    exact (mul_le_mul_of_nonneg_left w (by positivity:0≤2*R)).trans
      ((show 2*R*(2*(A+1:ℕ))=4*R*(A+1:ℕ) by ring).le.trans
        (mul_le_mul_of_nonneg_right j4 (Nat.cast_nonneg _)))
  have mu:min b X≤U:=(min_le_left ..).trans bu
  have wd:min b X*D≤J*(A+1):=by
    apply (Nat.mul_le_mul_right _ mu).trans;exact_mod_cast wu
  have c1:((min b X:ℕ):ℝ)*Y≤R*p:=by apply le_trans _ (uy.trans zp);gcongr
  have c2:((min b X:ℕ):ℝ)*B≤R*p:=by apply le_trans _ ub;gcongr
  apply (h hp s a (min b X) A B x X y Y D J J' r1 ax (mu.trans_lt up) (bw.trans_lt wp)
    (bw.trans dy) (min_le_right ..) xx yy pos D3 jp jj wd c1 c2).trans
  have monot:hurwitzCrossBudget B (min b X:ℕ) Y D J J' R≤1000*R^3*Z/T:=by
    apply le_trans _ cost;dsimp only [hurwitzCrossBudget,hurwitzCrossGeometry];gcongr
  apply (mul_le_mul_of_nonneg_left monot (by positivity:0≤C*(p:ℝ)^ε)).trans_eq
  dsimp only [T]
  rw [rpow_add pp,rpow_neg pp.le];ring

end YoungWu
end

-- FixedShortRadialLimit
section
open Finset MeasureTheory Real
open scoped ComplexConjugate
namespace YoungWu
open private domain_meas from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
open private affine_integral from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part038IndependentProfileProduct

noncomputable def hurwitzFixedShortMain (k l : ℕ) (n : ℤ) (s w z : Bool) (x X y Y : ℝ) : ℂ :=
  ((hurwitzDeterminantDensity n.natAbs k l:ℂ)/k)*
    ∫u in hurwitzChordDomain k l n s x X y Y,
      hurwitzNormalizedSignedProfile w (k*u)*conj (hurwitzNormalizedSignedProfile z (l*hurwitzChordPartner k l n s u))

theorem hurwitz_fixed_short_change_scale {q : ℝ} (qp : 0<q) (k l n : ℝ)
    (s : Bool) (x X y Y : ℝ) (F : ℝ→ℝ→ℂ) :
    (∫u in hurwitzChordDomain k l (q*n) s x X y Y,
      F (u/q) (hurwitzChordPartner k l (q*n) s u/q))=
    (q:ℂ)*∫v in hurwitzChordDomain k l n s (x/q) (X/q) (y/q) (Y/q), F v (hurwitzChordPartner k l n s v) := by
  have scale (v : ℝ) : hurwitzChordPartner k l (q*n) s (q*v)=q*hurwitzChordPartner k l n s v := by
    cases s <;> simp [hurwitzChordPartner] <;> ring
  apply affine_integral (domain_meas ..) (domain_meas ..) _ _ qp 0
  · intro v
    change ((x/q<v ∧ v≤X/q) ∧ y/q<hurwitzChordPartner k l n s v ∧ hurwitzChordPartner k l n s v≤Y/q) ↔ _
    simp only [hurwitzChordDomain,Set.mem_inter_iff,Set.mem_Ioc,Set.mem_preimage,add_zero,scale,div_lt_iff₀ qp,le_div_iff₀ qp]
    simp only [mul_comm q]
  · intro v _
    rw [add_zero,scale,mul_div_cancel_left₀ _ qp.ne',mul_div_cancel_left₀ _ qp.ne']

private theorem profile_variation {a C : ℝ} (H : ∀s : Bool,(∀t : ℝ,a≤t → ‖hurwitzNormalizedSignedProfile s t‖≤C) ∧
    ∀{v t : ℝ},a≤v → a≤t → ‖hurwitzNormalizedSignedProfile s v-hurwitzNormalizedSignedProfile s t‖≤C*|v-t|)
    (c0 : 0≤C) {p k x X : ℕ} (pp : 0<p) (ord : x≤X) (ax : a≤(k:ℝ)*x/p) (w : Bool) :
    hurwitzWindowVariation x X (fun i=>hurwitzFixedShortRadial p k w i)≤C*(1+(X:ℝ)*(k:ℝ)/p) := by
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have arg : Monotone (fun u:ℕ=>(k:ℝ)*(u:ℝ)/p) := fun i j h=>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) (Nat.cast_nonneg _)) pr.le
  have step (i : ℕ) (hi : i∈Ioc x (X-1)) :
      ‖hurwitzFixedShortRadial p k w (↑(i+1):ℝ)-hurwitzFixedShortRadial p k w i‖≤C*((k:ℝ)/p) := by
    have ai:=ax.trans (arg (mem_Ioc.mp hi).1.le)
    apply ((H w).2 (ai.trans (arg (Nat.le_succ _))) ai).trans_eq
    congr 1
    change |(k:ℝ)*((i+1:ℕ):ℝ)/p-k*i/p|=_
    rw [Nat.cast_add_one,←sub_div,show (k:ℝ)*(i+1)-k*i=k by ring,abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) pr.le)]
  unfold hurwitzWindowVariation
  apply (add_le_add ((H w).1 _ (ax.trans (arg ord))) (sum_le_sum step)).trans
  simp only [sum_const,nsmul_eq_mul]
  have card : ((Ioc x (X-1)).card:ℝ)≤(X:ℝ) := by exact_mod_cast (by rw [Nat.card_Ioc];omega : (Ioc x (X-1)).card≤X)
  nlinarith only [mul_le_mul_of_nonneg_right card (mul_nonneg c0 (div_nonneg (Nat.cast_nonneg k) pr.le)),show (X:ℝ)*(C*(k/p))=C*((X:ℝ)*k/p) by ring]

theorem hurwitz_short_mellin_layer_error {a : ℝ} (ap : 0<a) : ∃ A B : ℝ,0≤A ∧ 0≤B ∧
    ∀{p k l x X y Y : ℕ},p.Prime → ¬p∣k → ¬p∣l → 0<k → 0<l → x≤X → y≤Y →
    a≤(k:ℝ)*x/p → a≤(l:ℝ)*y/p → ∀ (n : ℤ) (s w z : Bool),
    let c:ℂ := (hurwitzDeterminantDensity n.natAbs k l:ℂ)/k
    let D:=hurwitzChordDomain k l (((p:ℤ)*n:ℤ):ℝ) s x X y Y
    let V (h j : ℕ):=A*(1+(h:ℝ)*j/p)
    ‖(∑i∈hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s x X y Y,
      hurwitzMellinSignedRayWeight p ((i.1,k),w)*conj (hurwitzMellinSignedRayWeight p ((i.2,l),z)))-
      hurwitzFixedShortMain k l n s w z ((x:ℝ)/p) (X/p) (y/p) (Y/p)‖ ≤
    (2*(k.divisors.card:ℝ)*l.divisors.card*V X k*V Y l+
      ‖c‖*(B*(((k:ℝ)+l)/p)*volume.real D))/p := by
  obtain ⟨A,a0,H⟩:=hurwitz_signed_profile_lipschitz ap
  obtain ⟨B,b0,smooth⟩:=hurwitz_fixed_short_smooth_chord ap
  refine ⟨A,B,a0,b0,?_⟩
  intro p k l x X y Y hp uk ul kp lp xo yo ax ay n s w z c D V
  let U : ℝ := 2*(k.divisors.card:ℝ)*l.divisors.card
  have u0 : 0≤U := by dsimp [U];positivity
  have v0 (h j:ℕ) : 0≤V h j := by dsimp [V];positivity
  have pr:=Nat.cast_pos (α:=ℝ).mpr hp.pos
  let m : ℤ := (p:ℤ)*n
  let f:=hurwitzFixedShortRadial p k w
  let g:=hurwitzFixedShortRadial p l z
  let N:=hurwitzPrimitiveDeterminantPoints k l m s x X y Y
  let W:=hurwitzWeightedChord k l m s x X y Y (fun i=>f i) (fun j=>conj (g j))
  let P:=hurwitzChordPartner k l m s
  let I:=∫u in D,f u*conj (g (P u))
  let T:=∑i∈N,f i.1*conj (g i.2)
  have first : ‖T-c*W‖≤U*V X k*V Y l := by
    apply (hurwitz_primitive_determinant_weighted hp uk ul kp lp n s x X y Y (fun i=>f i) (fun j=>conj (g j))).trans
    change U*_ * _ ≤ _
    rw [hurwitz_window_variation_conj]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (profile_variation H a0 hp.pos xo ax w) u0) (profile_variation H a0 hp.pos yo ay z)
      (hurwitz_window_variation_nonneg ..) (mul_nonneg u0 (v0 X k))
  have second : ‖W-I‖≤B*(((k:ℝ)+l)/p)*volume.real D := smooth hp.pos kp lp ax ay m s w z
  have rescale : c*I=(p:ℂ)*hurwitzFixedShortMain k l n s w z ((x:ℝ)/p) (X/p) (y/p) (Y/p) := by
    let F (u v : ℝ):=hurwitzNormalizedSignedProfile w (k*u)*conj (hurwitzNormalizedSignedProfile z (l*v))
    have sc:=hurwitz_fixed_short_change_scale pr k l n s x X y Y F
    have eq : I=∫u in hurwitzChordDomain k l ((p:ℝ)*n) s x X y Y,
        F (u/p) (hurwitzChordPartner k l ((p:ℝ)*n) s u/p) := by
      dsimp only [I,D,P,m,f,g,hurwitzFixedShortRadial,F]
      push_cast
      simp only [mul_div_assoc]
    rw [eq,sc];unfold hurwitzFixedShortMain;dsimp only [c,F];push_cast;ring
  let Z:=∑i∈N,hurwitzMellinSignedRayWeight p ((i.1,k),w)*conj (hurwitzMellinSignedRayWeight p ((i.2,l),z))
  have prod : T=(p:ℂ)*Z := by
    dsimp only [T,Z];rw [mul_sum];apply sum_congr rfl;intro i _
    have h:=hurwitz_layer_grid_weight hp.pos w z ((k,l),(i.1,i.2))
    exact h.symm
  have total := (norm_sub_le_norm_sub_add_norm_sub T (c*W) (c*I)).trans (add_le_add first
    (show ‖c*W-c*I‖≤‖c‖*(B*(((k:ℝ)+l)/p)*volume.real D) by rw [←mul_sub,norm_mul];exact mul_le_mul_of_nonneg_left second (norm_nonneg _)))
  rw [rescale,prod,←mul_sub,norm_mul,Complex.norm_natCast] at total
  apply (le_div_iff₀ pr).mpr
  simpa only [mul_comm (p:ℝ)] using total

theorem hurwitz_fixed_short_mellin_layer {a R : ℝ} (ap : 0<a) (r0 : 0≤R)
    {k l : ℕ} (kp : 0<k) (lp : 0<l) (n : ℤ) :
    ∃ C : ℝ,0≤C ∧ ∀{p x X y Y : ℕ},p.Prime → ¬p∣k → ¬p∣l →
    x≤X → y≤Y → (X:ℝ)≤R*p → (Y:ℝ)≤R*p → a≤(k:ℝ)*x/p → a≤(l:ℝ)*y/p →
    ∀(s w z : Bool),
    ‖(∑ i∈hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s x X y Y,
      hurwitzMellinSignedRayWeight p ((i.1,k),w)*conj (hurwitzMellinSignedRayWeight p ((i.2,l),z)))-
      hurwitzFixedShortMain k l n s w z ((x:ℝ)/p) (X/p) (y/p) (Y/p)‖ ≤ C/p := by
  obtain ⟨A,B,a0,b0,raw⟩:=hurwitz_short_mellin_layer_error ap
  let c : ℂ := (hurwitzDeterminantDensity n.natAbs k l:ℂ)/k
  let U : ℝ := 2*(k.divisors.card:ℝ)*l.divisors.card
  let V (j:ℕ) := A*(1+R*j)
  refine ⟨U*V k*V l+‖c‖*(B*((k:ℝ)+l)*R),by dsimp [U,V];positivity,?_⟩
  intro p x X y Y hp uk ul xo yo Xcap Ycap ax ay s w z
  have pr:=Nat.cast_pos (α:=ℝ).mpr hp.pos
  let D:=hurwitzChordDomain k l (((p:ℤ)*n:ℤ):ℝ) s x X y Y
  have cap {i : ℕ} (j : ℕ) (h : (i:ℝ)≤R*p) : A*(1+(i:ℝ)*j/p)≤V j := by
    apply mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) a0
    exact (div_le_iff₀ pr).mpr ((mul_le_mul_of_nonneg_right h (Nat.cast_nonneg j)).trans_eq (by ring))
  have vol : volume.real D≤R*p := by
    apply le_trans (measureReal_mono (s₂:=Set.Ioc (x:ℝ) X) Set.inter_subset_left (by simp))
    rw [Real.volume_real_Ioc_of_le (Nat.cast_le.mpr xo)]
    linarith [Nat.cast_nonneg (α:=ℝ) x]
  apply (raw hp uk ul kp lp xo yo ax ay n s w z).trans
  apply div_le_div_of_nonneg_right _ pr.le
  apply add_le_add
  · apply mul_le_mul (mul_le_mul_of_nonneg_left (cap k Xcap) (by positivity)) (cap l Ycap) (by positivity) (by dsimp only [V];positivity)
  · apply mul_le_mul_of_nonneg_left _ (norm_nonneg c)
    exact (mul_le_mul_of_nonneg_left vol (by positivity : 0≤B*(((k:ℝ)+l)/p))).trans_eq (by field_simp)

end YoungWu
end

-- FixedShortUnits
section
open Finset MeasureTheory Real
open scoped ComplexConjugate
namespace YoungWu

private theorem layer_inj {k l : ℕ} (kp : 0<k) (lp : 0<l) {s : Bool} {u v : ℕ×ℕ}
    (h : hurwitzDeterminantForm k l s u.1 u.2=hurwitzDeterminantForm k l s v.1 v.2) :
    (u.1=v.1 → u=v) ∧ (u.2=v.2 → u=v) := by
  have K : (k:ℤ)≠0 := by exact_mod_cast kp.ne'
  have L : (l:ℤ)≠0 := by exact_mod_cast lp.ne'
  constructor
  · intro e;apply Prod.ext e
    have q : hurwitzDetSign s (u.2:ℤ)=hurwitzDetSign s (v.2:ℤ) := by
      apply mul_left_cancel₀ K
      unfold hurwitzDeterminantForm at h;rw [e] at h;exact add_left_cancel h
    cases s <;> simpa [hurwitzDetSign] using q
  · intro e;apply Prod.ext _ e
    have q : (l:ℤ)*u.1=l*v.1 := by
      unfold hurwitzDeterminantForm at h;rw [e] at h;exact add_right_cancel h
    exact_mod_cast mul_left_cancel₀ L q

theorem hurwitz_fixed_short_bad_units {p k l x X y Y : ℕ} (kp : 0<k) (lp : 0<l)
    (m : ℤ) (s : Bool) :
    let N:=hurwitzPrimitiveDeterminantPoints k l m s x X y Y
    (N.filter (fun i=>p∣i.1 ∨ p∣i.2)).card≤X/p+Y/p+2 := by
  intro N
  let A:=N.filter (fun i=>p∣i.1)
  let B:=N.filter (fun i=>p∣i.2)
  have bad : N.filter (fun i=>p∣i.1 ∨ p∣i.2)=A∪B := by
    ext i;simp [A,B];tauto
  have fst : A.card≤X/p+1 := by
    apply (card_le_card_of_injOn (s:=A) (t:=range (X/p+1)) (fun i=>i.1/p) ?_ ?_).trans_eq (card_range _)
    · intro i hi
      have q:=mem_filter.mp hi
      have h:=(mem_Ioc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp q.1).1).1).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h))
    · intro u hu v hv e
      have a:=mem_filter.mp hu
      have b:=mem_filter.mp hv
      apply (layer_inj kp lp ((mem_filter.mp a.1).2.trans (mem_filter.mp b.1).2.symm)).1
      calc u.1=(u.1/p)*p := (Nat.div_mul_cancel a.2).symm
           _=(v.1/p)*p := congrArg (·*p) e
           _=v.1 := Nat.div_mul_cancel b.2
  have snd : B.card≤Y/p+1 := by
    apply (card_le_card_of_injOn (s:=B) (t:=range (Y/p+1)) (fun i=>i.2/p) ?_ ?_).trans_eq (card_range _)
    · intro i hi
      have q:=mem_filter.mp hi
      have h:=(mem_Ioc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp q.1).1).2).1).2
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h))
    · intro u hu v hv e
      have a:=mem_filter.mp hu
      have b:=mem_filter.mp hv
      apply (layer_inj kp lp ((mem_filter.mp a.1).2.trans (mem_filter.mp b.1).2.symm)).2
      calc u.2=(u.2/p)*p := (Nat.div_mul_cancel a.2).symm
           _=(v.2/p)*p := congrArg (·*p) e
           _=v.2 := Nat.div_mul_cancel b.2
  rw [bad]
  exact (card_union_le A B).trans ((add_le_add fst snd).trans_eq (by omega))

theorem hurwitz_short_unit_correction {a : ℝ} (ap : 0<a) : ∃ A : ℝ,0≤A ∧
    ∀(R : ℕ) {p k l x X y Y : ℕ},p.Prime → 0<k → 0<l → X≤R*p → Y≤R*p →
    a≤(k:ℝ)*x/p → a≤(l:ℝ)*y/p → ∀(n : ℤ) (s w z : Bool),
    let N:=hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s x X y Y
    ‖(∑ i∈N,hurwitzSieveUnitWeight p k w i.1*conj (hurwitzSieveUnitWeight p l z i.2))-
      (∑ i∈N,hurwitzMellinSignedRayWeight p ((i.1,k),w)*conj (hurwitzMellinSignedRayWeight p ((i.2,l),z)))‖ ≤
      (2*(R:ℝ)+2)*A/p := by
  obtain ⟨A,a0,H⟩:=hurwitz_signed_profile_lipschitz ap
  refine ⟨A^2,sq_nonneg _,?_⟩
  intro R p k l x X y Y hp kp lp Xcap Ycap ax ay n s w z N
  let W (i : ℕ×ℕ):=hurwitzMellinSignedRayWeight p ((i.1,k),w)*conj (hurwitzMellinSignedRayWeight p ((i.2,l),z))
  let U (i : ℕ×ℕ):=hurwitzSieveUnitWeight p k w i.1*conj (hurwitzSieveUnitWeight p l z i.2)
  let bad (i : ℕ×ℕ):=p∣i.1 ∨ p∣i.2
  have pr:=Nat.cast_pos (α:=ℝ).mpr hp.pos
  have count : ((N.filter bad).card:ℝ)≤2*(R:ℝ)+2 := by
    have left : X/p≤(R*p)/p := Nat.div_le_div_right Xcap
    have right : Y/p≤(R*p)/p := Nat.div_le_div_right Ycap
    rw [Nat.mul_div_cancel _ hp.pos] at left right
    exact_mod_cast (hurwitz_fixed_short_bad_units kp lp ((p:ℤ)*n) s).trans
      (show X/p+Y/p+2≤2*R+2 by omega)
  have bound (i : ℕ×ℕ) (hi : i∈N) : ‖W i‖≤A^2/p := by
    have mem:=mem_product.mp (mem_filter.mp hi).1
    have u:= (mem_Ioc.mp (mem_filter.mp mem.1).1).1.le
    have v:= (mem_Ioc.mp (mem_filter.mp mem.2).1).1.le
    have hk:=ax.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr u) (Nat.cast_nonneg _)) pr.le)
    have hl:=ay.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr v) (Nat.cast_nonneg _)) pr.le)
    have q:=congrArg norm (hurwitz_layer_grid_weight hp.pos w z ((k,l),(i.1,i.2)))
    change ‖(p:ℂ)*W i‖=‖hurwitzNormalizedSignedProfile w _*conj (hurwitzNormalizedSignedProfile z _)‖ at q
    rw [norm_mul,Complex.norm_natCast] at q
    apply (le_div_iff₀ pr).mpr;rw [mul_comm,q,norm_mul,Complex.norm_conj,pow_two]
    exact mul_le_mul ((H w).1 _ hk) ((H z).1 _ hl) (norm_nonneg _) a0
  have point (i:ℕ×ℕ) : U i-W i=(if bad i then -W i else 0) := by
    by_cases h:p∣i.1 <;> by_cases j:p∣i.2 <;> simp [U,W,bad,hurwitzSieveUnitWeight,h,j]
  have correction : ‖(∑i∈N,U i)-(∑i∈N,W i)‖≤(2*(R:ℝ)+2)*A^2/p := by
    rw [←sum_sub_distrib]
    simp_rw [point]
    rw [←sum_filter]
    apply (norm_sum_le ..).trans
    calc _≤∑i∈N.filter bad,A^2/p:=sum_le_sum (fun i hi=>by rw [norm_neg];exact bound i (mem_filter.mp hi).1)
         _=(↑(N.filter bad).card:ℝ)*(A^2/p):=by simp
         _≤_ := (mul_le_mul_of_nonneg_right count (div_nonneg (sq_nonneg _) pr.le)).trans_eq (by ring)
  exact correction

theorem hurwitz_fixed_short_unit_layer {a : ℝ} (ap : 0<a) (R : ℕ)
    {k l : ℕ} (kp : 0<k) (lp : 0<l) (n : ℤ) :
    ∃ C : ℝ,0≤C ∧ ∀{p x X y Y : ℕ},p.Prime → ¬p∣k → ¬p∣l →
    x≤X → y≤Y → X≤R*p → Y≤R*p → a≤(k:ℝ)*x/p → a≤(l:ℝ)*y/p →
    ∀(s w z : Bool),
    ‖(∑ i∈hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s x X y Y,
      hurwitzSieveUnitWeight p k w i.1*conj (hurwitzSieveUnitWeight p l z i.2))-
      hurwitzFixedShortMain k l n s w z ((x:ℝ)/p) (X/p) (y/p) (Y/p)‖ ≤ C/p := by
  obtain ⟨A,a0,corr⟩:=hurwitz_short_unit_correction ap
  obtain ⟨B,b0,main⟩:=hurwitz_fixed_short_mellin_layer ap (Nat.cast_nonneg R) kp lp n
  refine ⟨(2*(R:ℝ)+2)*A+B,by positivity,?_⟩
  intro p x X y Y hp uk ul xo yo Xcap Ycap ax ay s w z
  have first:=corr R hp kp lp Xcap Ycap ax ay n s w z
  have tail:=main hp uk ul xo yo (by exact_mod_cast Xcap) (by exact_mod_cast Ycap) ax ay s w z
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add first tail).trans_eq (by ring))

end YoungWu
end

-- FixedShortEndpoints
section
open MeasureTheory Real
open scoped ComplexConjugate
namespace YoungWu
open private domain_meas domain_fin from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation
open private displace from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part034PhysicalOppositeSector

private theorem strip {k l : ℕ} (kp : 0<k) (lp : 0<l) (m : ℤ) (s : Bool)
    {x X y Y : ℝ} (xx : x≤X) (yy : y≤Y) :
    volume.real (hurwitzChordDomain k l m s x X y Y) ≤ min (X-x) (((k:ℝ)/l)*(Y-y)) := by
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  rw [hurwitz_chord_domain_volume kr lr]
  apply le_min
  · apply max_le (sub_nonneg.mpr xx);exact sub_le_sub (min_le_left ..) (le_max_left ..)
  · apply max_le (mul_nonneg (div_nonneg kr.le lr.le) (sub_nonneg.mpr yy))
    apply (sub_le_sub (min_le_right X (((m:ℝ)+(if s then -((k:ℝ)*y) else k*Y))/l))
      (le_max_right x (((m:ℝ)+(if s then -((k:ℝ)*Y) else k*y))/l))).trans_eq
    cases s <;> simp only [ite_true,ite_false,Bool.false_eq_true] <;> ring

private theorem edges {k l : ℕ} (kp : 0<k) (lp : 0<l) (m : ℤ) (s : Bool)
    {x' X' y' Y' x X y Y : ℝ} (xx : x'≤x) (XX : X'≤X) (yy : y'≤y) (YY : Y'≤Y)
    (ox : x'≤X') (xo : x≤X) (oy : y'≤Y') (yo : y≤Y) :
    let D:=hurwitzChordDomain k l m s
    volume.real (D x' X' y' Y' \ D x X y Y)+volume.real (D x X y Y \ D x' X' y' Y')≤
      (x-x')+(X-X')+(k:ℝ)/l*((y-y')+(Y-Y')) := by
  intro D
  have left : D x' X' y' Y' \ D x X y Y ⊆ D x' x y' Y' ∪ D x' X' y' y := by
    intro u ⟨h,hn⟩
    by_cases ux : u≤x
    · exact Or.inl ⟨⟨h.1.1,ux⟩,h.2⟩
    · right;refine ⟨h.1,h.2.1,?_⟩
      by_contra! hy
      exact hn ⟨⟨lt_of_not_ge ux,h.1.2.trans XX⟩,hy,h.2.2.trans YY⟩
  have right : D x X y Y \ D x' X' y' Y' ⊆ D X' X y Y ∪ D x X Y' Y := by
    intro u ⟨h,hn⟩
    by_cases ux : X'<u
    · exact Or.inl ⟨⟨ux,h.1.2⟩,h.2⟩
    · right;refine ⟨h.1,?_,h.2.2⟩
      by_contra! hy
      exact hn ⟨⟨xx.trans_lt h.1.1,le_of_not_gt ux⟩,yy.trans_lt h.2.1,hy⟩
  have union {a b c d e f g h : ℝ} {E : Set ℝ} (sub : E⊆D a b c d ∪ D e f g h) :
      volume.real E≤volume.real (D a b c d)+volume.real (D e f g h) :=
    (measureReal_mono sub (measure_union_lt_top (domain_fin ..) (domain_fin ..)).ne).trans (measureReal_union_le ..)
  have A := (strip kp lp m s xx oy).trans (min_le_left ..)
  have B := (strip kp lp m s ox yy).trans (min_le_right ..)
  have C := (strip kp lp m s XX yo).trans (min_le_left ..)
  have E := (strip kp lp m s xo YY).trans (min_le_right ..)
  exact (add_le_add ((union left).trans (add_le_add A B)) ((union right).trans (add_le_add C E))).trans_eq (by ring)

theorem hurwitz_short_endpoints_error {a : ℝ} (ap : 0<a) : ∃ B : ℝ,0≤B ∧
    ∀{k l : ℕ},0<k → 0<l → ∀(n : ℤ),∀{x' X' y' Y' x X y Y : ℝ},a≤(k:ℝ)*x' → a≤(l:ℝ)*y' →
    x'≤x → X'≤X → y'≤y → Y'≤Y → x'≤X' → x≤X → y'≤Y' → y≤Y → ∀ (s w z : Bool),
    ‖hurwitzFixedShortMain k l n s w z x' X' y' Y'-hurwitzFixedShortMain k l n s w z x X y Y‖≤
      (‖(hurwitzDeterminantDensity n.natAbs k l:ℂ)/k‖*B)*((x-x')+(X-X')+(k:ℝ)/l*((y-y')+(Y-Y'))) := by
  obtain ⟨A,a0,H⟩:=hurwitz_signed_profile_lipschitz ap
  refine ⟨A^2,sq_nonneg _,?_⟩
  intro k l kp lp n
  let c : ℂ := (hurwitzDeterminantDensity n.natAbs k l:ℂ)/k
  intro x' X' y' Y' x X y Y ax ay xx XX yy YY ox xo oy yo s w z
  let P:=hurwitzChordPartner k l n s
  let D:=hurwitzChordDomain k l n s
  let F (u : ℝ):=hurwitzNormalizedSignedProfile w (k*u)*conj (hurwitzNormalizedSignedProfile z (l*P u))
  have pm : Measurable P := by
    change Measurable (hurwitzChordPartner (k:ℝ) l n s)
    cases s <;> unfold hurwitzChordPartner <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> fun_prop
  have fm : Measurable F := ((hurwitz_signed_profile_measurable w).comp (measurable_const.mul measurable_id)).mul
    (Complex.continuous_conj.measurable.comp ((hurwitz_signed_profile_measurable z).comp (measurable_const.mul pm)))
  have bound (u : ℝ) (h : u∈D x' X' y' Y' ∨ u∈D x X y Y) : ‖F u‖≤A^2 := by
    have h₁ : x'≤u := h.elim (fun i=>i.1.1.le) (fun i=>xx.trans i.1.1.le)
    have h₂ : y'≤P u := h.elim (fun i=>i.2.1.le) (fun i=>yy.trans i.2.1.le)
    dsimp only [F];rw [norm_mul,Complex.norm_conj,pow_two]
    exact mul_le_mul ((H w).1 _ (ax.trans (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg k))))
      ((H z).1 _ (ay.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg l)))) (norm_nonneg _) a0
  have q:=displace (μ:=volume) (domain_meas ..) (domain_meas ..) (domain_fin ..) (domain_fin ..) fm bound
  have e:=edges kp lp n s xx XX yy YY ox xo oy yo
  change ‖c*(∫u in D x' X' y' Y',F u)-c*(∫u in D x X y Y,F u)‖≤_
  rw [←mul_sub,norm_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (q.trans (mul_le_mul_of_nonneg_left e (sq_nonneg A))) (norm_nonneg _)

theorem hurwitz_fixed_short_endpoints {a : ℝ} (ap : 0<a) {k l : ℕ} (kp : 0<k) (lp : 0<l) (n : ℤ) :
    ∃ C : ℝ,0≤C ∧ ∀{x' X' y' Y' x X y Y : ℝ},a≤(k:ℝ)*x' → a≤(l:ℝ)*y' →
    x'≤x → X'≤X → y'≤y → Y'≤Y → x'≤X' → x≤X → y'≤Y' → y≤Y → ∀ (s w z : Bool),
    ‖hurwitzFixedShortMain k l n s w z x' X' y' Y'-hurwitzFixedShortMain k l n s w z x X y Y‖≤
      C*((x-x')+(X-X')+(k:ℝ)/l*((y-y')+(Y-Y'))) := by
  obtain ⟨B,b0,H⟩:=hurwitz_short_endpoints_error ap
  exact ⟨‖(hurwitzDeterminantDensity n.natAbs k l:ℂ)/k‖*B,by positivity,H kp lp n⟩

end YoungWu
end

-- GrowingShortBudget
section
open Finset Real
namespace YoungWu

noncomputable def hurwitzShortHeights (k l : ℕ) (A B : ℝ) :=
  hurwitzCompactLevels ⌈(l:ℝ)*(A/k)+(k:ℝ)*(B/l)⌉₊

private theorem count {A B : ℝ} (a0 : 0≤A) (b0 : 0≤B) {k l : ℕ} :
    ((hurwitzShortHeights k l A B).card:ℝ)≤3+2*A*((l:ℝ)/k)+2*B*((k:ℝ)/l) := by
  let x:=(l:ℝ)*(A/k)+(k:ℝ)*(B/l)
  let N:=⌈x⌉₊
  have c : (hurwitzShortHeights k l A B).card≤2*N+1 := by
    apply (card_le_card (erase_subset ..)).trans_eq
    change (Icc (-(N:ℤ)) (N:ℤ)).card=_
    rw [Int.card_Icc];omega
  have c' : ((hurwitzShortHeights k l A B).card:ℝ)≤2*(N:ℝ)+1:=by exact_mod_cast c
  have nn : (N:ℝ)≤x+1 := (Nat.ceil_lt_add_one (show 0≤x by dsimp [x];positivity)).le
  apply c'.trans
  calc 2*(N:ℝ)+1≤2*(x+1)+1:=by linarith only [nn]
       _=_:=by dsimp [x];ring

end YoungWu
end

-- FixedShortPhysical
section
open Finset Real
open scoped ComplexConjugate
namespace YoungWu

noncomputable def hurwitzFixedShortPhysical (p k l : ℕ) (n : ℤ) (s w z : Bool)
    (a A b B : ℝ) : ℂ :=
  ∑i∈hurwitzPrimitiveDeterminantPoints k l ((p:ℤ)*n) s ⌊a*p⌋₊ ⌊A*p⌋₊ ⌊b*p⌋₊ ⌊B*p⌋₊,
    hurwitzSieveUnitWeight p k w i.1*conj (hurwitzSieveUnitWeight p l z i.2)

theorem hurwitz_fixed_short_physical_constant {a A b B : ℝ} (ap : 0<a) (aA : a<A)
    (bp : 0<b) (bB : b<B) {k l : ℕ} (kp : 0<k) (lp : 0<l) (n : ℤ) :
    ∃ T C : ℝ,1≤T ∧ 0≤C ∧ ∀{p : ℕ},p.Prime → T≤(p:ℝ) → ∀s w z : Bool,
    ‖hurwitzFixedShortPhysical p k l n s w z a A b B - hurwitzFixedShortMain k l n s w z a A b B‖≤C/p := by
  let δ:=min ((k:ℝ)*(a/2)) ((l:ℝ)*(b/2))
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  have δp : 0<δ := lt_min (mul_pos kr (half_pos ap)) (mul_pos lr (half_pos bp))
  obtain ⟨T₁,R₁,_,_,gx⟩:=hurwitz_fixed_floor_geometry ap aA
  obtain ⟨T₂,R₂,_,_,gy⟩:=hurwitz_fixed_floor_geometry bp bB
  let R:=⌈max A B⌉₊
  obtain ⟨C,c0,core⟩:=hurwitz_fixed_short_unit_layer δp R kp lp n
  obtain ⟨F,f0,edge⟩:=hurwitz_fixed_short_endpoints δp kp lp n
  let T:=max (max T₁ T₂) (1+max (k:ℝ) l)
  have t1 : 1≤T := (by linarith only [le_max_left (k:ℝ) l,kr] : 1≤1+max (k:ℝ) l).trans (le_max_right ..)
  refine ⟨T,C+F*(2+2*((k:ℝ)/l)),t1,by positivity,?_⟩
  intro p hp large s w z
  have pr:=Nat.cast_pos (α:=ℝ).mpr hp.pos
  have short : 1+max (k:ℝ) l≤p := (le_max_right ..).trans large
  have hk : k<p := (Nat.cast_lt (α:=ℝ)).mp (by linarith only [short,le_max_left (k:ℝ) l])
  have hl : l<p := (Nat.cast_lt (α:=ℝ)).mp (by linarith only [short,le_max_right (k:ℝ) l])
  let x:=⌊a*p⌋₊;let X:=⌊A*p⌋₊;let y:=⌊b*p⌋₊;let Y:=⌊B*p⌋₊
  obtain ⟨_,ordx,_,lowx,capx⟩:=gx ((le_max_left ..).trans ((le_max_left ..).trans large))
  obtain ⟨_,ordy,_,lowy,capy⟩:=gy ((le_max_right ..).trans ((le_max_left ..).trans large))
  have loX : δ≤(k:ℝ)*((x:ℝ)/p) := (min_le_left ..).trans (mul_le_mul_of_nonneg_left lowx kr.le)
  have loY : δ≤(l:ℝ)*((y:ℝ)/p) := (min_le_right ..).trans (mul_le_mul_of_nonneg_left lowy lr.le)
  have cap {j : ℕ} {u : ℝ} (h : (j:ℝ)/p≤u) (ur : u≤R) : j≤R*p := by exact_mod_cast (div_le_iff₀ pr).mp (h.trans ur)
  have actual:=core hp (Nat.not_dvd_of_pos_of_lt kp hk) (Nat.not_dvd_of_pos_of_lt lp hl) ordx.le ordy.le
    (cap capx ((le_max_left A B).trans (Nat.le_ceil _))) (cap capy ((le_max_right A B).trans (Nat.le_ceil _)))
    (by simpa only [mul_div_assoc] using loX) (by simpa only [mul_div_assoc] using loY) s w z
  have xw:=hurwitz_layer_floor_width pr ap.le
  have Xw:=hurwitz_layer_floor_width pr (ap.le.trans aA.le)
  have yw:=hurwitz_layer_floor_width pr bp.le
  have Yw:=hurwitz_layer_floor_width pr (bp.le.trans bB.le)
  have floor:=edge loX loY xw.1 Xw.1 yw.1 Yw.1 (div_le_div_of_nonneg_right (Nat.cast_le.mpr ordx.le) pr.le) aA.le
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr ordy.le) pr.le) bB.le s w z
  have e:=add_le_add (add_le_add xw.2 Xw.2) (mul_le_mul_of_nonneg_left (add_le_add yw.2 Yw.2) (div_nonneg kr.le lr.le))
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add actual
    (floor.trans (mul_le_mul_of_nonneg_left e f0))).trans_eq (by ring))

end YoungWu
end

-- FixedShortCenteredSplit
section
open Finset Real
open scoped ComplexConjugate
namespace YoungWu
open private detect detect_congruence from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part034PhysicalOppositeSector

noncomputable def hurwitzFixedShortCentered (p k l : ℕ) (a A b B : ℝ) (w z : Bool) : ℂ :=
  hurwitzDistinctPrimitiveBox p k l (w.xor z) ⌊a*p⌋₊ ⌊A*p⌋₊ ⌊b*p⌋₊ ⌊B*p⌋₊
    (hurwitzSieveUnitWeight p k w) (fun j=>conj (hurwitzSieveUnitWeight p l z j))

noncomputable def hurwitzFixedShortSingle (p k : ℕ) (a A : ℝ) (w : Bool) : ℂ :=
  ∑h∈(Ioc ⌊a*p⌋₊ ⌊A*p⌋₊).filter (fun h=>h.Coprime k),hurwitzSieveUnitWeight p k w h

theorem hurwitz_fixed_short_centered_split {p k l : ℕ} [Fact p.Prime] (odd : p≠2) (lp : 0<l)
    (lu : ¬p∣l) {a A b B : ℝ} (A0 : 0≤A) (B0 : 0≤B) (w z : Bool) :
    let N:=⌈(l:ℝ)*A+(k:ℝ)*B⌉₊
    hurwitzFixedShortCentered p k l a A b B w z =
      (∑n∈hurwitzCompactLevels N,hurwitzFixedShortPhysical p k l n (w.xor z) w z a A b B)-
      hurwitzFixedShortSingle p k a A w*conj (hurwitzFixedShortSingle p l b B z)/(p:ℂ) := by
  intro N
  let S:=(Ioc ⌊a*p⌋₊ ⌊A*p⌋₊).filter (fun h=>h.Coprime k)
  let T:=(Ioc ⌊b*p⌋₊ ⌊B*p⌋₊).filter (fun j=>j.Coprime l)
  let f:=hurwitzSieveUnitWeight p k w
  let g:=fun j=>conj (hurwitzSieveUnitWeight p l z j)
  let s:=w.xor z
  let U:=hurwitzCompactLevels N
  let P:=hurwitzDistinctLinearWeight (R:=ℝ) p k l s (fun _ _=>1)
  have pr:=Nat.cast_pos (α:=ℝ).mpr (Fact.out:p.Prime).pos
  have cap {h j : ℕ} (hs:h∈S) (jt:j∈T) : |hurwitzDeterminantForm k l s h j|≤(p:ℤ)*N := by
    have H : (h:ℝ)≤A*p := (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hs).1).2).trans (Nat.floor_le (mul_nonneg A0 pr.le))
    have J : (j:ℝ)≤B*p := (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp jt).1).2).trans (Nat.floor_le (mul_nonneg B0 pr.le))
    have hN : (l:ℝ)*h+k*j≤p*N := by
      calc _≤(l:ℝ)*(A*p)+k*(B*p):=add_le_add (mul_le_mul_of_nonneg_left H (Nat.cast_nonneg l)) (mul_le_mul_of_nonneg_left J (Nat.cast_nonneg k))
           _=p*((l:ℝ)*A+k*B):=by ring
           _≤_:=mul_le_mul_of_nonneg_left (Nat.le_ceil _) pr.le
    have hN' : (l:ℤ)*h+k*j≤(p:ℤ)*N := by exact_mod_cast hN
    apply (abs_add_le ..).trans
    cases s <;> simpa [hurwitzDetSign,abs_mul] using hN'
  have row {h j : ℕ} (hh : h∈S) (hj : j∈T) :
      f h*g j*(P h j:ℂ)=∑n∈U,if hurwitzDeterminantForm k l s h j=(p:ℤ)*n then f h*g j else 0 := by
    by_cases hu : p∣h
    · simp [f,hurwitzSieveUnitWeight,hu]
    have hpos:=Nat.zero_lt_of_lt (mem_Ioc.mp (mem_filter.mp hh).1).1
    have eq:=detect_congruence (k:=k) (j:=j) odd hpos lp hu lu s
    have val : P h j=∑n∈U,if hurwitzDeterminantForm k l s h j=(p:ℤ)*n then (1:ℝ) else 0 := by
      unfold P hurwitzDistinctLinearWeight;rw [if_congr eq rfl rfl];exact detect (Fact.out:p.Prime).pos (cap hh hj)
    rw [val,Complex.ofReal_sum,mul_sum]
    apply sum_congr rfl;intro n _;split_ifs <;> simp
  have hit : (∑h∈S,∑j∈T,f h*g j*(P h j:ℂ))=
      ∑n∈U,hurwitzFixedShortPhysical p k l n s w z a A b B := by
    calc _=∑h∈S,∑j∈T,∑n∈U,if hurwitzDeterminantForm k l s h j=(p:ℤ)*n then f h*g j else 0 :=
            sum_congr rfl (fun _ hh=>sum_congr rfl (fun _ hj=>row hh hj))
         _=_:=by
           simp_rw [sum_comm (s:=T) (t:=U)];rw [sum_comm];apply sum_congr rfl;intro n _
           symm;change (∑q∈(S×ˢT).filter (fun q=>hurwitzDeterminantForm k l s q.1 q.2=(p:ℤ)*n),f q.1*g q.2)=_
           rw [sum_filter,sum_product]
  have each (h j:ℕ) : f h*g j*(hurwitzDistinctDensityKernel p k l s h j:ℂ) =
      f h*g j*(P h j:ℂ)-f h*g j/(p:ℂ) := by unfold hurwitzDistinctDensityKernel;dsimp only [P];push_cast;ring
  change (∑h∈S,∑j∈T,f h*g j*(hurwitzDistinctDensityKernel p k l s h j:ℂ))=_
  simp_rw [each,sum_sub_distrib]
  rw [hit]
  congr 1
  simp_rw [←sum_div]
  congr 1
  unfold hurwitzFixedShortSingle
  rw [map_sum,sum_mul]
  apply sum_congr rfl;intro h _;rw [mul_sum]

end YoungWu
end

-- FixedRaySampling
section
open Real Finset MeasureTheory
namespace YoungWu
open private unit_interval from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part015OppositeHaarChord

noncomputable def hurwitzFixedRayUnits (p k x X:ℕ) :=
  ((Ioc x X).filter (fun h=>h.Coprime k)).filter (fun h=>¬p∣h)

private theorem bad_units {p k x X:ℕ} :
    (((Ioc x X).filter (fun h=>h.Coprime k)).filter (fun h=>p∣h)).card≤X/p+1:=by
  apply (card_le_card_of_injOn (t:=range (X/p+1)) (fun i=>i/p) ?_ ?_).trans_eq (card_range _)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hi).1).1).2))
  · intro i hi j hj e
    exact (Nat.div_mul_cancel (mem_filter.mp hi).2).symm.trans ((congrArg (·*p) e).trans (Nat.div_mul_cancel (mem_filter.mp hj).2))

private theorem average_units {p k x X:ℕ} (kp:0<k) (f:ℕ→ℂ) {M:ℝ} (m0:0≤M)
    (bd:∀h∈Ioc x X,‖f h‖≤M) :
    ‖(∑h∈hurwitzFixedRayUnits p k x X,f h)-((k.totient:ℂ)/k)*(∑h∈Ioc x X,f h)‖≤
      (X/p+1:ℕ)*M+2*(k.divisors.card:ℝ)*hurwitzWindowVariation x X f := by
  classical
  let F:=(Ioc x X).filter (fun h=>h.Coprime k)
  let c (h:ℕ):ℝ:=(if h.Coprime k then 1 else 0)-(k.totient:ℝ)/k
  have pref (i:ℕ) (hi:i∈Ioc x X):‖∑h∈Ioc x i,(c h:ℂ)‖≤2*(k.divisors.card:ℝ):=by
    rw [←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
    exact unit_interval k x i kp (mem_Ioc.mp hi).1.le
  have a:=hurwitz_window_abel x X f (fun h=>(c h:ℂ)) (by positivity) pref
  have ab : (∑h∈F,f h)-((k.totient:ℂ)/k)*(∑h∈Ioc x X,f h)=∑h∈Ioc x X,f h*(c h:ℂ):=by
    dsimp only [F];rw [sum_filter,mul_sum,←sum_sub_distrib];apply sum_congr rfl;intro h _
    dsimp only [c];split_ifs <;> push_cast <;> ring
  have cut: (∑h∈hurwitzFixedRayUnits p k x X,f h)-(∑h∈F,f h) = -(∑h∈F.filter (fun h=>p∣h),f h):=by
    have q:=sum_filter_add_sum_filter_not F (fun h=>p∣h) f
    change (∑h∈F.filter (fun h=>¬p∣h),f h)-_=_
    linear_combination q
  have card:((F.filter (fun h=>p∣h)).card:ℝ)≤((X/p+1:ℕ):ℝ):=by exact_mod_cast (bad_units (k:=k) (x:=x))
  apply (norm_sub_le_norm_sub_add_norm_sub _ (∑h∈F,f h) _).trans (add_le_add _ (by rw [ab];exact a))
  rw [cut,norm_neg]
  apply (norm_sum_le ..).trans ((sum_le_sum (fun h hh=>bd h (mem_filter.mp (mem_filter.mp hh).1).1)).trans _)
  simpa only [sum_const,nsmul_eq_mul] using mul_le_mul_of_nonneg_right card m0

private theorem grid {p x X:ℕ} (pp:0<p) (xo:x≤X) (f:ℝ→ℂ) {M:ℝ} (m0:0≤M)
    (lip:∀ u∈Set.Icc ((x:ℝ)/p) (X/p),∀v∈Set.Icc ((x:ℝ)/p) (X/p),‖f u-f v‖≤M*|u-v|) :
    ‖(∑h∈Ioc x X,f ((h:ℝ)/p))/(p:ℂ)-(∫u in (x:ℝ)/p..(X:ℝ)/p,f u)‖≤(X:ℝ)*M/(p:ℝ)^2 := by
  let u (h:ℕ):ℝ:=(h:ℝ)/p
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have mono:Monotone u:=fun _ _ h=>div_le_div_of_nonneg_right (Nat.cast_le.mpr h) pr.le
  have gap (i:ℕ):u (i+1)-u i=(p:ℝ)⁻¹:=by dsimp [u];push_cast;ring
  have fl:LipschitzOnWith ⟨M,m0⟩ f (Set.Icc (u x) (u X)):=by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro v hv w hw;exact (by simpa only [dist_eq_norm,Real.norm_eq_abs] using lip v hv w hw : dist (f v) (f w)≤M*dist v w)
  have int {i:ℕ} (hi:i∈Ico x X):IntervalIntegrable f volume (u i) (u (i+1)):=by
    apply fl.continuousOn.mono _ |>.intervalIntegrable
    rw [Set.uIcc_of_le (mono (Nat.le_succ i))]
    exact Set.Icc_subset_Icc (mono (mem_Ico.mp hi).1) (mono (mem_Ico.mp hi).2)
  have term {i:ℕ} (hi:i∈Ico x X):‖f (u (i+1))/(p:ℂ)-(∫v in u i..u (i+1),f v)‖≤M*(p:ℝ)⁻¹*(p:ℝ)⁻¹:=by
    have id:f (u (i+1))/(p:ℂ)=∫_v in u i..u (i+1),f (u (i+1)):=by rw [intervalIntegral.integral_const,gap,Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast];ring
    rw [id,←intervalIntegral.integral_sub intervalIntegrable_const (int hi)]
    have bound:=intervalIntegral.norm_integral_le_of_norm_le_const (C:=M*(p:ℝ)⁻¹) (a:=u i) (b:=u (i+1))
      (f:=fun v=>f (u (i+1))-f v) (fun v hv=>by
        rw [Set.uIoc_of_le (mono (Nat.le_succ i))] at hv
        have l:=mono (mem_Ico.mp hi).1;have r:=mono (mem_Ico.mp hi).2
        apply (lip _ ⟨l.trans (mono (Nat.le_succ i)),r⟩ _ ⟨l.trans hv.1.le,hv.2.trans r⟩).trans
        apply mul_le_mul_of_nonneg_left _ m0
        rw [abs_of_nonneg (sub_nonneg.mpr hv.2),←gap i];linarith only [hv.1])
    simpa only [gap,abs_of_nonneg (inv_pos.mpr pr).le] using bound
  have idx:(∑h∈Ioc x X,f (u h))=∑i∈Ico x X,f (u (i+1)):=by
    symm;apply sum_bij (fun i _=>i+1)
    · intro i hi;obtain ⟨a,b⟩:=mem_Ico.mp hi;exact mem_Ioc.mpr ⟨by omega,by omega⟩
    · intro i _ j _ e;omega
    · intro h hh;obtain ⟨a,b⟩:=mem_Ioc.mp hh;exact ⟨h-1,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
    · intro i hi;rfl
  change ‖(∑h∈Ioc x X,f (u h))/(p:ℂ)-(∫u' in u x..u X,f u')‖≤_
  rw [idx,Finset.sum_div,←intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=u) xo (fun _ h=>int (mem_Ico.mpr h)),←sum_sub_distrib]
  apply (norm_sum_le ..).trans ((sum_le_sum (fun _ h=>term h)).trans _)
  rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
  have le:((X-x:ℕ):ℝ)≤X:=by exact_mod_cast Nat.sub_le X x
  exact (mul_le_mul_of_nonneg_right le (by positivity)).trans_eq (by ring)

end YoungWu
end

-- FixedRayMarginal
section
open Real Finset MeasureTheory
namespace YoungWu



noncomputable def hurwitzFixedMarginal (p k:ℕ) (a A:ℝ) (s:Bool) (W:HurwitzSignedRay→ℂ) :=
  (∑h∈hurwitzFixedRayUnits p k ⌊a*(p:ℝ)⌋₊ ⌊A*(p:ℝ)⌋₊,W ((h,k),s))/(Real.sqrt p:ℂ)

noncomputable def hurwitzFixedMarginalMain (k:ℕ) (a A:ℝ) (s:Bool) :=
  ((k.totient:ℂ)/k)*∫u in a..A,hurwitzNormalizedSignedProfile s (k*u)

private theorem endpoints {u U a A:ℝ} (ua:u≤a) (vA:U≤A) {M b:ℝ} (_m0:0≤M)
    (bu:b≤u) (bU:b≤U) (f:ℝ→ℂ) (ct:ContinuousOn f (Set.Ici b))
    (bd:∀z:ℝ,b≤z→‖f z‖≤M) :
    ‖(∫z in u..U,f z)-(∫z in a..A,f z)‖≤M*((a-u)+(A-U)):=by
  have it {x y:ℝ} (bx:b≤x) (by':b≤y) : IntervalIntegrable f volume x y:=
    (ct.mono (fun _ (h:_∈Set.uIcc x y)=> (le_min bx by').trans h.1)).intervalIntegrable
  have e:=intervalIntegral.integral_add_adjacent_intervals (it bu bU) (it bU (bU.trans vA))
  have g:=intervalIntegral.integral_add_adjacent_intervals (it bu (bu.trans ua)) (it (bu.trans ua) (bU.trans vA))
  have eq:(∫z in u..U,f z)-(∫z in a..A,f z)=(∫z in u..a,f z)-(∫z in U..A,f z):=by linear_combination e-g
  rw [eq,mul_add]
  apply (norm_sub_le ..).trans (add_le_add _ _)
  · have h:= intervalIntegral.norm_integral_le_of_norm_le_const (a:=u) (b:=a) (f:=f) (C:=M) (fun z hz=>bd _ (bu.trans (by rw [Set.uIoc_of_le ua] at hz;exact hz.1.le)))
    simpa only [abs_of_nonneg (sub_nonneg.mpr ua)] using h
  · have h:= intervalIntegral.norm_integral_le_of_norm_le_const (a:=U) (b:=A) (f:=f) (C:=M) (fun z hz=>bd _ (bU.trans (by rw [Set.uIoc_of_le vA] at hz;exact hz.1.le)))
    simpa only [abs_of_nonneg (sub_nonneg.mpr vA)] using h

private theorem raw_marginal {k:ℕ} (kp:0<k) {a A b M:ℝ} (ap:0<a) (aA:a<A) (m0:0≤M)
    (H:∀s:Bool,(∀z:ℝ,(k:ℝ)*b≤z→‖hurwitzNormalizedSignedProfile s z‖≤M) ∧
      ∀{v w:ℝ},(k:ℝ)*b≤v → (k:ℝ)*b≤w → ‖hurwitzNormalizedSignedProfile s v-hurwitzNormalizedSignedProfile s w‖≤M*|v-w|)
    (p:ℕ) (pp:0<p) (bu0:b≤(⌊a*(p:ℝ)⌋₊:ℝ)/p) (s:Bool):
    ‖hurwitzFixedMarginal p k a A s (hurwitzMellinSignedRayWeight p)-hurwitzFixedMarginalMain k a A s‖≤
      ((A+1)*M+2*(k.divisors.card:ℝ)*(M*(1+A*k))+‖(k.totient:ℂ)/k‖*(A*(M*k)+2*M))/p:=by
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  let D:=M*k
  let t:ℂ:=(k.totient:ℂ)/k
  let Q:=(A+1)*M+2*(k.divisors.card:ℝ)*(M*(1+A*k))
  let x:=⌊a*(p:ℝ)⌋₊
  let X:=⌊A*(p:ℝ)⌋₊
  let f (u:ℝ):=hurwitzNormalizedSignedProfile s (k*u)
  let F (h:ℕ):=f ((h:ℝ)/p)
  let S:=hurwitzFixedRayUnits p k x X
  let I:=Ioc x X
  let u:=(x:ℝ)/p
  let U:=(X:ℝ)/p
  have bu:b≤u:=bu0
  have xo:x≤X:=Nat.floor_mono (mul_le_mul_of_nonneg_right aA.le (Nat.cast_nonneg _))
  have UA:U≤A:=(hurwitz_layer_floor_width (Nat.cast_pos.mpr pp) (ap.trans aA).le).1
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have pc: (p:ℂ)≠0:=Nat.cast_ne_zero.mpr pp.ne'
  have Xcap:(X:ℝ)≤A*p:=(div_le_iff₀ pr).mp UA
  have uU:u≤U:=div_le_div_of_nonneg_right (Nat.cast_le.mpr xo) pr.le
  have bounds (z:ℝ) (bz:b≤z):‖f z‖≤M:=(H s).1 _ (mul_le_mul_of_nonneg_left bz kr.le)
  have lip {v w:ℝ} (bv:b≤v) (bw:b≤w):‖f v-f w‖≤D*|v-w|:=by
    exact ((H s).2 (mul_le_mul_of_nonneg_left bv kr.le) (mul_le_mul_of_nonneg_left bw kr.le)).trans_eq
      (by dsimp only [D];rw [←mul_sub,abs_mul,abs_of_pos kr];ring)
  have dl:0≤D:=mul_nonneg m0 kr.le
  have ct : ContinuousOn f (Set.Ici b):=by
    apply LipschitzOnWith.continuousOn (K:=⟨D,dl⟩)
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    intro v bv w bw;change dist (f v) (f w)≤D*dist v w;simpa only [dist_eq_norm,Real.norm_eq_abs] using lip bv bw
  have vary:hurwitzWindowVariation x X F≤M*(1+A*k):=by
    have init:=profile_variation H m0 pp xo (show (k:ℝ)*b≤(k:ℝ)*x/p by rw [mul_div_assoc];exact mul_le_mul_of_nonneg_left bu kr.le) s
    have eq:(fun h:ℕ=>hurwitzFixedShortRadial p k s h)=F:=by funext h;dsimp only [hurwitzFixedShortRadial,F,f];rw [mul_div_assoc]
    rw [eq] at init
    apply init.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl _) m0)
    rw [mul_comm (X:ℝ),mul_div_assoc,mul_comm A];exact mul_le_mul_of_nonneg_left UA kr.le
  have pre:=average_units (p:=p) (x:=x) (X:=X) kp F m0 (fun h hh=>bounds _ (bu.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr (mem_Ioc.mp hh).1.le) pr.le)))
  have ctX:((X/p:ℕ):ℝ)≤A:=(by exact_mod_cast Nat.div_mul_le_self X p : ((X/p:ℕ):ℝ)*p≤X).trans Xcap |> (fun h=>(le_of_mul_le_mul_right h pr))
  have cost:‖(∑h∈S,F h)-t*(∑h∈I,F h)‖≤Q:=by
    apply pre.trans (add_le_add _ (mul_le_mul_of_nonneg_left vary (by positivity)))
    push_cast;exact mul_le_mul_of_nonneg_right (add_le_add ctX le_rfl) m0
  have gi:=grid pp xo f dl (fun v hv w hw=>lip (bu.trans hv.1) (bu.trans hw.1))
  have e1:=hurwitz_layer_floor_width pr ap.le
  have e2:=hurwitz_layer_floor_width pr (ap.trans aA).le
  have edges:=endpoints e1.1 e2.1 m0 bu (bu.trans uU) f ct bounds
  have intBD: ‖(∑h∈I,F h)/(p:ℂ)-(∫z in a..A,f z)‖≤(A*D+2*M)/p:=by
    have ex:=edges.trans (mul_le_mul_of_nonneg_left (add_le_add e1.2 e2.2) m0)
    apply (norm_sub_le_norm_sub_add_norm_sub _ (∫z in u..U,f z) _).trans ((add_le_add gi ex).trans _)
    have q:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Xcap dl) (sq_nonneg (p:ℝ))
    calc
      _≤(A*p*D)/(p:ℝ)^2+M*(1/p+1/p):=add_le_add q le_rfl
      _=_:=by field_simp;ring
  have normed: ‖((∑h∈S,F h)-t*(∑h∈I,F h))/(p:ℂ)‖≤Q/p:=by
    rw [norm_div,Complex.norm_natCast];exact div_le_div_of_nonneg_right cost pr.le
  have mainid:hurwitzFixedMarginal p k a A s (hurwitzMellinSignedRayWeight p)=(∑h∈S,F h)/(p:ℂ):=by
    let r:ℂ:=Real.sqrt p
    have rp:r≠0:=Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pr).ne'
    have rr:r*r=(p:ℂ):=by dsimp only [r];rw [←Complex.ofReal_mul,Real.mul_self_sqrt pr.le,Complex.ofReal_natCast]
    have eq:(∑h∈S,F h)=r*∑h∈S,hurwitzMellinSignedRayWeight p ((h,k),s):=by
      rw [mul_sum];apply sum_congr rfl;intro h _
      rw [show r=(Real.sqrt p:ℂ) from rfl,hurwitz_signed_profile_exact p pp]
      dsimp only [F,f];rw [mul_comm (h:ℝ),mul_div_assoc]
    rw [eq,←rr];dsimp only [hurwitzFixedMarginal,r,S,x,X];field_simp
  rw [mainid,hurwitzFixedMarginalMain]
  change ‖(∑h∈S,F h)/(p:ℂ)-t*(∫z in a..A,f z)‖≤_
  have sumerr: (∑h∈S,F h)/(p:ℂ)-t*(∫z in a..A,f z)=((∑h∈S,F h)-t*(∑h∈I,F h))/(p:ℂ)+t*((∑h∈I,F h)/(p:ℂ)-(∫z in a..A,f z)):=by ring
  rw [sumerr]
  apply (norm_add_le ..).trans ((add_le_add normed (show ‖t*_‖≤‖t‖*((A*D+2*M)/p) by rw [norm_mul];exact mul_le_mul_of_nonneg_left intBD (norm_nonneg t))).trans_eq (by ring))

theorem hurwitz_fixed_mellin_marginal {k:ℕ} (kp:0<k) {a A:ℝ} (ap:0<a) (aA:a<A) :
    ∃ T C:ℝ,0≤C ∧ ∀ (p:ℕ),T≤p → 0<p → ∀s:Bool,
    ‖hurwitzFixedMarginal p k a A s (hurwitzMellinSignedRayWeight p)-hurwitzFixedMarginalMain k a A s‖≤C/p:=by
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  obtain ⟨M,m0,H⟩:=hurwitz_signed_profile_lipschitz (mul_pos kr (half_pos ap))
  obtain ⟨T,R,_,_,geom⟩:=hurwitz_fixed_floor_geometry ap aA
  refine ⟨T,(A+1)*M+2*(k.divisors.card:ℝ)*(M*(1+A*k))+‖(k.totient:ℂ)/k‖*(A*(M*k)+2*M),by positivity [ap.trans aA],fun p th pp s=>?_⟩
  exact raw_marginal kp ap aA m0 H p pp (geom th).2.2.2.1 s

end YoungWu
end

-- ShortPhysicalRays
section
open Finset Real
open scoped ComplexConjugate
namespace YoungWu

noncomputable def hurwitzShortPhysicalRays (p K : ℕ) (a A : ℝ) :=
  (hurwitzForwardRays p).filter (fun z=>z.2≤K ∧ a*p<(z.1:ℝ)*z.2 ∧ (z.1:ℝ)*z.2≤A*p)

private theorem fiber {p K : ℕ} (pp : 0<p) (kp : K<p) {a A : ℝ} (a0 : 0≤a) (aA : a≤A)
    (orient : (K:ℝ)^2≤a*p) (cap : A≤p) (k : ℕ) (hk : k∈Icc 1 K) (h : ℕ) :
    (h,k)∈hurwitzShortPhysicalRays p K a A ↔
      h∈hurwitzFixedRayUnits p k ⌊(a/k)*(p:ℝ)⌋₊ ⌊(A/k)*(p:ℝ)⌋₊ := by
  have ⟨k1,kK⟩:=mem_Icc.mp hk
  have kr:=Nat.cast_pos (α:=ℝ).mpr k1
  have pr:=Nat.cast_pos (α:=ℝ).mpr pp
  have range : h∈Ioc ⌊(a/k)*(p:ℝ)⌋₊ ⌊(A/k)*(p:ℝ)⌋₊ ↔ a*p<(h:ℝ)*k ∧ (h:ℝ)*k≤A*p := by
    rw [mem_Ioc,Nat.floor_lt (mul_nonneg (div_nonneg a0 kr.le) pr.le),Nat.le_floor_iff (mul_nonneg (div_nonneg (a0.trans aA) kr.le) pr.le),
      div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ kr,le_div_iff₀ kr]
  have nz (j:ℕ) : (j:ZMod p)≠0 ↔ ¬p∣j := not_congr (ZMod.natCast_eq_zero_iff j p)
  constructor
  · intro hm
    obtain ⟨forward,_,lo,hi⟩:=mem_filter.mp hm
    have unit:=mem_filter.mp (mem_filter.mp forward).1
    have prim:=hurwitz_second_rays_iff.mp unit.1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨range.mpr ⟨lo,hi⟩,prim.2.2.1⟩,(nz h).mp unit.2.1⟩
  · intro hm
    obtain ⟨prim,hu⟩:=mem_filter.mp hm
    have ⟨i,cop⟩:=mem_filter.mp prim
    have ⟨lo,hi⟩:=range.mp i
    have kbound:=pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) k) (Nat.cast_le.mpr kK) 2
    have kh : k<h := (Nat.cast_lt (α:=ℝ)).mp (lt_of_mul_lt_mul_right (by simpa only [pow_two] using (kbound.trans orient).trans_lt lo) kr.le)
    have area : h*k≤p^2 := by exact_mod_cast hi.trans ((mul_le_mul_of_nonneg_right cap pr.le).trans_eq (pow_two _).symm)
    have unit : (h,k)∈hurwitzUnitRays p (p^2) := mem_filter.mpr
      ⟨hurwitz_second_rays_iff.mpr ⟨(show 0<k from k1).trans kh,k1,cop,area⟩,(nz h).mpr hu,
        (nz k).mpr (Nat.not_dvd_of_pos_of_lt k1 (kK.trans_lt kp))⟩
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨unit,kh⟩,kK,lo,hi⟩

end YoungWu
end

-- TrueShortArithmetic
section
open Finset Real Filter
open scoped Topology
namespace YoungWu

private theorem shape {d A B : ℝ} (dp : 0<d) :
    ∀ᶠ p : ℕ in atTop,∀{K : ℕ},0<K → (K:ℝ)≤(p:ℝ)^(13/28:ℝ) →
    K<p ∧ 2*(K:ℝ)≤d*p ∧ (K:ℝ)^2≤d*p ∧ A≤p ∧ B≤p ∧ 2<p := by
  have power : Tendsto (fun p:ℕ=>(p:ℝ)^(1/14:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0<(1/14:ℝ))).comp tendsto_natCast_atTop_atTop
  filter_upwards [power.eventually_ge_atTop (2/d),tendsto_natCast_atTop_atTop.eventually_ge_atTop A,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop B,eventually_gt_atTop 2] with p large ca cb p2
  intro K kp size
  have pr : 0<(p:ℝ):=by exact_mod_cast (by omega : 0<p)
  have p1 : 1<(p:ℝ):=by exact_mod_cast (by omega : 1<p)
  have kr : 1≤(K:ℝ):=by exact_mod_cast kp
  have pow : (p:ℝ)^(13/14:ℝ)*(p:ℝ)^(1/14:ℝ)=p := by rw [←rpow_add pr];norm_num
  have sq : (K:ℝ)^2≤(p:ℝ)^(13/14:ℝ) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) K) size 2).trans_eq
    rw [←rpow_mul_natCast pr.le];norm_num
  have q:=mul_le_mul_of_nonneg_right ((div_le_iff₀ dp).mp large) (rpow_nonneg pr.le (13/14:ℝ))
  have main : 2*((K:ℝ)^2)≤d*p := by nlinarith only [q,sq,congrArg (d*·) pow]
  have less : (K:ℝ)<p := size.trans_lt ((rpow_lt_rpow_of_exponent_lt p1 (by norm_num : (13/28:ℝ)<1)).trans_eq (rpow_one _))
  have linear : (K:ℝ)≤(K:ℝ)^2 := by rw [pow_two];exact le_mul_of_one_le_left (Nat.cast_nonneg _) kr
  exact ⟨Nat.cast_lt.mp less,by linarith only [linear,main],by linarith only [main,sq_nonneg (K:ℝ)],ca,cb,p2⟩

end YoungWu
end

-- FixedShortFullChord
section
open Real Set MeasureTheory Filter
open scoped Topology ComplexConjugate
namespace YoungWu
open private affine_integral from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part038IndependentProfileProduct
open private cross_meas from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part038IndependentProfileProduct
open private domain_meas from Conjectures.Goldbach.YoungWu2022DirichletFourthMomentPowerSaving.Part028RadialFarVariation

noncomputable def hurwitzFixedChordFactor (k l:ℕ) (n:ℤ):ℂ:=
  (hurwitzDeterminantDensity n.natAbs k l:ℂ)/((k:ℂ)*l)

noncomputable def hurwitzFixedShortFullChord (k l:ℕ) (n:ℤ) (s w z:Bool):ℂ:=
  hurwitzFixedChordFactor k l n*∫a in hurwitzCrossDomain n s,hurwitzCrossChordTest ((l:ℝ)/k) n a s w z

theorem hurwitz_fixed_short_cross {k l:ℕ} (kp:0<k) (lp:0<l) (n:ℤ) (s w z:Bool) (x X y Y:ℝ):
    hurwitzFixedShortMain k l n s w z x X y Y=hurwitzFixedChordFactor k l n*
      ∫a in hurwitzCrossInterval 1 k l x X y Y n s,hurwitzCrossChordTest ((l:ℝ)/k) n a s w z:=by
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  let D:=hurwitzCrossInterval 1 k l x X y Y n s
  let E:=hurwitzChordDomain k l n s x X y Y
  let f:=fun a=>hurwitzCrossChordTest ((l:ℝ)/k) n a s w z
  let g:=fun h=>hurwitzNormalizedSignedProfile w ((k:ℝ)*h)*conj (hurwitzNormalizedSignedProfile z ((l:ℝ)*hurwitzChordPartner k l n s h))
  have rel (h:ℝ):hurwitzChordPartner k l n s h=hurwitzCrossPartner n s ((l:ℝ)*h)/k:=by cases s <;> rfl
  have eq:(∫a in D,f a)=(l:ℂ)*(∫h in E,g h):=by
    apply affine_integral (cross_meas ..) (domain_meas ..) _ _ lr 0
    · intro h
      change (h∈Ioc x X ∧ hurwitzChordPartner k l n s h∈Ioc y Y) ↔ 1*((l*h+0)/l)∈Ioc x X ∧
        (1:ℝ)⁻¹*(hurwitzCrossPartner n s (l*h+0)/k)∈Ioc y Y
      rw [add_zero,mul_div_cancel_left₀ h lr.ne',rel,inv_one,one_mul,one_mul]
    · intro h _
      simp only [f,g,hurwitzCrossChordTest,add_zero]
      rw [rel,show (l:ℝ)*h/((l:ℝ)/k)=k*h by field_simp [lr.ne',kr.ne'],
        show hurwitzCrossPartner n s ((l:ℝ)*h)*((l:ℝ)/k)=l*(hurwitzCrossPartner n s ((l:ℝ)*h)/k) by ring]
  change ((hurwitzDeterminantDensity n.natAbs k l:ℂ)/k)*(∫h in E,g h)=hurwitzFixedChordFactor k l n*(∫a in D,f a)
  rw [eq,hurwitzFixedChordFactor]
  field_simp [show (k:ℂ)≠0 from Nat.cast_ne_zero.mpr kp.ne',show (l:ℂ)≠0 from Nat.cast_ne_zero.mpr lp.ne']

theorem hurwitz_fixed_short_full_limit {k l:ℕ} (kp:0<k) (lp:0<l) {n:ℤ} (hn:n≠0) (s w z:Bool):
    Tendsto (fun t:ℕ=>hurwitzFixedShortMain k l n s w z ((t:ℝ)+1)⁻¹ (2*(t+1)) ((t:ℝ)+1)⁻¹ (2*(t+1))) atTop
      (𝓝 (hurwitzFixedShortFullChord k l n s w z)):=by
  have kr:=Nat.cast_pos (α:=ℝ).mpr kp
  have lr:=Nat.cast_pos (α:=ℝ).mpr lp
  apply ((hurwitz_cross_chord_radial_limit (ρ:=1) zero_lt_one kr lr (div_pos lr kr) (by exact_mod_cast hn:(n:ℝ)≠0) s w z).const_mul (hurwitzFixedChordFactor k l n)).congr
  intro t
  exact (hurwitz_fixed_short_cross kp lp n s w z ..).symm

end YoungWu
end

-- HeckeBumpExpectation
section
open Real Matrix Set MeasureTheory
open scoped Classical MatrixGroups ContDiff YoungWu.HurwitzOrbit
namespace YoungWu

noncomputable def hurwitzHeckeTensorCut (w : HurwitzChartTriple) : ℝ :=
  hurwitzUnitCutoff w.1 * hurwitzUnitCutoff w.2.1 * hurwitzUnitCutoff w.2.2

theorem hurwitz_hecke_tensor_smooth : ContDiff ℝ ∞ hurwitzHeckeTensorCut := by
  have f:=hurwitz_unit_cutoff.1
  unfold hurwitzHeckeTensorCut;fun_prop

theorem hurwitz_hecke_tensor_support (w:HurwitzChartTriple) (out:w∉hurwitzHeckeBumpCube) :
    hurwitzHeckeTensorCut w=0 := by
  have nz (u:ℝ) (h:hurwitzUnitCutoff u≠0) : -1 ≤ u ∧ u ≤ 1 :=
    abs_le.mp (le_of_lt (lt_of_not_ge (fun hh => h (hurwitz_unit_cutoff.2.2.1 u hh))))
  by_contra n
  unfold hurwitzHeckeTensorCut at n
  have x:=nz _ (left_ne_zero_of_mul (left_ne_zero_of_mul n))
  have y:=nz _ (right_ne_zero_of_mul (left_ne_zero_of_mul n))
  have z:=nz _ (right_ne_zero_of_mul n)
  exact out ⟨⟨x.1,y.1,z.1⟩,x.2,y.2,z.2⟩

theorem hurwitz_hecke_bump_expectation (F:SL(2,ℝ)→ℝ)
    {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/2) (ab:α*β≤η)
    (hi:Integrable (fun g => F g * hurwitzRealBump α β η g) hurwitzProbabilityHaar) :
    (∫g:SL(2,ℝ),F g * hurwitzRealBump α β η g ∂hurwitzProbabilityHaar)=
      ∫z:ℝ,∫y:ℝ,∫x:ℝ,
        F (hurwitzMatrixChart (β*y,1+η*z) (α*x))*hurwitzHeckeTensorCut (x,y,z) := by
  let G := fun (x y z:ℝ) => F (hurwitzMatrixChart (β*y,1+η*z) (α*x))*hurwitzHeckeTensorCut (x,y,z)
  let L := (π^2/6)/(α*β*η)
  have supp (g:SL(2,ℝ)) (ng:g 1 1≤0) : F g*hurwitzRealBump α β η g=0 := by
    apply mul_eq_zero_of_right
    by_contra n
    have d:= (abs_le.mp (hurwitz_real_bump_support ap bp ep eh ab n).2.2.2).1
    linarith
  have pt (d:ℝ) (dp:0<d) (c b:ℝ) : F (hurwitzMatrixChart (c,d) b)*
      hurwitzRealBump α β η (hurwitzMatrixChart (c,d) b) =
      (L*d)*G (b/α) (c/β) ((d-1)/η) := by
    have ed:1+η*((d-1)/η)=d := by field_simp;ring
    dsimp only [G]
    rw [ed,show α*(b/α)=b by field_simp,show β*(c/β)=c by field_simp,hurwitz_matrix_chart_basic b c d dp.ne']
    dsimp [hurwitzRealBump,hurwitzHeckeChartBump,hurwitzHeckeTensorCut,L,hurwitzHaarRowChart]
    ring
  have inner (d:ℝ) (dp:0<d) :
      (6/π^2)* (∫c:ℝ,d⁻¹ * (∫b:ℝ,F (hurwitzMatrixChart (c,d) b)*
        hurwitzRealBump α β η (hurwitzMatrixChart (c,d) b))) =
      η⁻¹*(∫y:ℝ,∫x:ℝ,G x y ((d-1)/η)) := by
    have xb (c:ℝ) : (∫b:ℝ,G (b/α) (c/β) ((d-1)/η))=α*(∫x:ℝ,G x (c/β) ((d-1)/η)) := by
      have h:=Measure.integral_comp_div (fun x:ℝ=>G x (c/β) ((d-1)/η)) α
      simpa only [abs_of_pos ap,smul_eq_mul] using h
    simp_rw [pt d dp,integral_const_mul,xb]
    rw [integral_const_mul,show (∫c:ℝ,∫x:ℝ,G x (c/β) ((d-1)/η)) =
      |β| • (∫y:ℝ,∫x:ℝ,G x y ((d-1)/η)) from
        Measure.integral_comp_div (fun y:ℝ=>∫x:ℝ,G x y ((d-1)/η)) β,abs_of_pos bp,smul_eq_mul]
    dsimp only [L];field_simp [Real.pi_ne_zero,ap.ne',bp.ne',ep.ne',dp.ne']
  rw [hurwitz_probability_chart _ hi supp,smul_eq_mul,←integral_const_mul]
  simp only [smul_eq_mul]
  rw [setIntegral_congr_fun (s:=Ioi (0:ℝ)) measurableSet_Ioi (fun d hd=>inner d hd),integral_const_mul]
  let J:=fun z:ℝ=>∫y:ℝ,∫x:ℝ,G x y z
  have outside (d:ℝ) (bad:d∉Ioi (0:ℝ)) : J ((d-1)/η)=0 := by
    have dn:d≤0 := le_of_not_gt bad
    have small : (d-1)/η ≤ -1 := (div_le_iff₀ ep).mpr (by linarith)
    have zz :=hurwitz_unit_cutoff.2.2.1 ((d-1)/η) (by rw [abs_of_nonpos (by linarith)];linarith)
    simp [J,G,hurwitzHeckeTensorCut,zz]
  change η⁻¹*(∫d in Ioi (0:ℝ),J ((d-1)/η))=_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero outside,show (∫d:ℝ,J ((d-1)/η))=∫d:ℝ,J (d/η) from
    integral_add_right_eq_self (fun d:ℝ=>J (d/η)) (-1),Measure.integral_comp_div _ η,abs_of_pos ep,smul_eq_mul,
    inv_mul_cancel_left₀ ep.ne']

end YoungWu
end

-- HeckeTrueSquare
section
open Real Matrix Set MeasureTheory Finset
open scoped Classical MatrixGroups ENNReal YoungWu.HurwitzOrbit
namespace YoungWu

theorem hurwitz_bump_window {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/2) (ab:α*β≤η)
    {x:SL(2,ℝ)} (nz:hurwitzPositiveBump α β η x≠0): HurwitzHeckeEntryWindow α β (4*η) x:=by
  have hx:hurwitzRealBump α β η x≠0:=fun h=>nz (by simp [hurwitzPositiveBump,h])
  obtain ⟨a,b,c,d⟩:=hurwitz_real_bump_support ap bp ep eh ab hx
  exact ⟨a,b,c,by linarith⟩

theorem hurwitz_overlap_support {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/32) (ab:α*β≤η)
    {g:SL(2,ℝ)} (nz:hurwitzRealOverlap α β η g≠0): HurwitzHeckeEntryWindow (4*α) (4*β) (16*η) g:=by
  let f:=hurwitzPositiveBump α β η
  have ex:∃x:SL(2,ℝ),f (g*x)*f x≠0:=by
    by_contra! h
    apply nz
    change (∫⁻x,f (g*x)*f x ∂hurwitzProbabilityHaar).toReal=0
    simp only [h,lintegral_zero,ENNReal.toReal_zero]
  obtain ⟨x,h⟩:=ex
  have b:=hurwitz_hecke_relative_window (show 4*η≤1 by linarith) (show α*β≤4*η by linarith)
    (hurwitz_bump_window ap bp ep (by linarith) ab (left_ne_zero_of_mul h))
    (hurwitz_bump_window ap bp ep (by linarith) ab (right_ne_zero_of_mul h))
  simpa only [mul_inv_cancel_right,show 4*(4*η)=16*η by ring] using b

theorem hurwitz_overlap_integrable {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η) (eh:η≤1/2) (ab:α*β≤η):
    Integrable (hurwitzRealOverlap α β η) hurwitzProbabilityHaar:=by
  by_contra hi;exact zero_ne_one ((integral_undef hi).symm.trans (hurwitz_overlap_mass ap bp ep eh ab))

theorem hurwitz_normalized_square (p:ℕ) [Fact p.Prime] {α β η:ℝ} (ap:0<α) (bp:0<β) (ep:0<η)
    (ah:α≤1/8) (bh:β≤1/8) (eh:η≤1/32) (ab:α*β≤η):
    let f:=hurwitzPositiveBump α β η
    let H:=hurwitzHeckeQuotientAverage p (hurwitzSLPeriod f)
    let G:=hurwitzHeckeUnitMatrix (q:=p) (sq_pos_of_pos (Fact.out:p.Prime).pos)
    let Q:=(π^2/6)/(α*β*η)*(∫x:ℝ,(hurwitzUnitCutoff x)^2)^2*(∫x:ℝ,(1+η*x)*(hurwitzUnitCutoff x)^2)
    (∫x in hurwitzFrameDomain,((H x).toReal-1)^2 ∂hurwitzProbabilityHaar)= Q/((p:ℝ)+1)+
      (∑i∈hurwitzHeckeCorrelationWindow (p^2) p α β (4*η),hurwitzRealOverlap α β η (G i))/((p:ℝ)+1)^2-1:=by
  intro f H G Q
  have e:η≤1/2:=by linarith
  have mf:Measurable f:=(hurwitz_real_bump_continuous ..).measurable.ennreal_ofReal
  obtain ⟨K,kn,cap⟩:=hurwitz_bump_uniform_cap ap bp ep e ab
  have v:=hurwitz_hecke_bounded_bump_variance p ah bh (show 4*η≤1/8 by linarith) (show α*β≤4*η by linarith) mf
    (hurwitz_real_bump_lmass ap bp ep e ab) kn cap (fun x h=>hurwitz_bump_window ap bp ep e ab h)
  have sq:(∫⁻x,f x*f x ∂hurwitzProbabilityHaar).toReal=Q:=by
    have t:=hurwitz_overlap_integral_eq α β η 1 (hurwitz_real_bump_nonneg ap bp ep e ab)
    simp only [hurwitzRealOverlap,one_mul,←sq] at t
    change (∫⁻x,hurwitzPositiveBump α β η x*hurwitzPositiveBump α β η x ∂hurwitzProbabilityHaar).toReal=_
    simpa only [Q,sq] using t.trans (hurwitz_real_bump_square ap bp ep e ab)
  change _=(∫⁻x,f x*f x ∂hurwitzProbabilityHaar).toReal/_+_*((∑i∈hurwitzHeckeCorrelationWindow (p^2) p α β (4*η),hurwitzRealOverlap α β η (G i))/_)-1 at v
  rw [v,sq];have pos:(0:ℝ)<p:=by exact_mod_cast (Fact.out:p.Prime).pos
  field_simp

end YoungWu
end
