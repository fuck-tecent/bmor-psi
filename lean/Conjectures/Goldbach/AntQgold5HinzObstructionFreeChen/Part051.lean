import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part049
import Conjectures.Goldbach.AntQgold5HinzObstructionFreeChen.Part017
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue

section
namespace GoldbachDot.HinzMitsuiSiegelTaylor
open scoped Classical
open Ideal
variable {R : Type*} [CommRing R]

 

theorem isUnit_quotient_mul_iff (I J : Ideal R) (x : R) :
    IsUnit (Ideal.Quotient.mk (I*J) x) ↔
      IsUnit (Ideal.Quotient.mk I x) ∧ IsUnit (Ideal.Quotient.mk J x) := by
  constructor
  · intro h
    constructor
    · simpa only [Ideal.Quotient.factor_mk] using
        (h.map (Ideal.Quotient.factor (Ideal.mul_le_left : I*J≤I)))
    · simpa only [Ideal.Quotient.factor_mk] using
        (h.map (Ideal.Quotient.factor (Ideal.mul_le_right : I*J≤J)))
  · rintro ⟨hI,hJ⟩
    obtain ⟨b,hb⟩ := isUnit_iff_exists_inv.mp hI
    obtain ⟨c,hc⟩ := isUnit_iff_exists_inv.mp hJ
    obtain ⟨B,rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨C,rfl⟩ := Ideal.Quotient.mk_surjective c
    have hB : 1-x*B∈I := Ideal.Quotient.eq_zero_iff_mem.mp (by simp only [map_sub,map_one,map_mul,hb,sub_self])
    have hC : 1-x*C∈J := Ideal.Quotient.eq_zero_iff_mem.mp (by simp only [map_sub,map_one,map_mul,hc,sub_self])
    have hm : 1-x*(B+C-x*B*C)∈I*J := by
      rw [show 1-x*(B+C-x*B*C)=(1-x*B)*(1-x*C) by ring]
      exact Ideal.mul_mem_mul hB hC
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (I*J) (B+C-x*B*C),?_⟩
    have he : Ideal.Quotient.mk (I*J) (1-x*(B+C-x*B*C))=0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rw [map_sub,map_one,map_mul] at he
    exact (sub_eq_zero.mp he).symm

 

noncomputable def commonProductChar {I J : Ideal R}
    (χ : MulChar (R⧸I) ℂ) (ψ : MulChar (R⧸J) ℂ) : MulChar (R⧸(I*J)) ℂ where
  toFun x := χ (Ideal.Quotient.factor Ideal.mul_le_left x) *
    ψ (Ideal.Quotient.factor Ideal.mul_le_right x)
  map_one' := by simp
  map_mul' x y := by simp only [map_mul]; ring
  map_nonunit' x hx := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    simp only [Ideal.Quotient.factor_mk]
    rw [isUnit_quotient_mul_iff] at hx
    by_cases hI : IsUnit (Ideal.Quotient.mk I a)
    · rw [ψ.map_nonunit (fun hJ=>hx ⟨hI,hJ⟩),mul_zero]
    · rw [χ.map_nonunit hI,zero_mul]

theorem commonProductChar_apply {I J : Ideal R}
    (χ : MulChar (R⧸I) ℂ) (ψ : MulChar (R⧸J) ℂ) (x : R) :
    commonProductChar χ ψ (Ideal.Quotient.mk (I*J) x)=
      χ (Ideal.Quotient.mk I x)*ψ (Ideal.Quotient.mk J x) := by
  change χ (Ideal.Quotient.factor _ (Ideal.Quotient.mk (I*J) x))*_ = _
  simp only [Ideal.Quotient.factor_mk]

open HinzVaughan HinzMitsuiAngle HinzMitsuiShifted HinzGoldenEuler

theorem commonProductChar_period {I J : Ideal GI}
    (χ : MulChar (GI⧸I) ℂ) (ψ : MulChar (GI⧸J) ℂ)
    (hχ : χ (Ideal.Quotient.mk I (periodUnit:GI))=1)
    (hψ : ψ (Ideal.Quotient.mk J (periodUnit:GI))=1) :
    commonProductChar χ ψ (Ideal.Quotient.mk (I*J) (periodUnit:GI))=1 := by
  rw [commonProductChar_apply,hχ,hψ,one_mul]

theorem twistedIdeal_zero_product {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {I J : Ideal GI} (χ : MulChar (GI⧸I) ℂ) (ψ : MulChar (GI⧸J) ℂ) (A : Ideal GI) :
    twistedIdeal ht hn hr (commonProductChar χ ψ) 0 A=
      twistedIdeal ht hn hr χ 0 A*twistedIdeal ht hn hr ψ 0 A := by
  by_cases h : A=⊥
  · simp [twistedIdeal,h]
  · simp [twistedIdeal,h,twistedValue,wave,commonProductChar_apply]

end GoldbachDot.HinzMitsuiSiegelTaylor

end

section
namespace GoldbachDot.HinzMitsuiSmoothAngle
open GoldenTypeI HinzVaughan HinzDivisorMoment HinzMitsuiAngle HinzMitsuiModes HinzMitsuiShifted
open scoped Classical BigOperators
open Set

 

noncomputable def angularBump (x : ℝ) : ℝ := (max 0 (1-|x|))^2*(1+2*|x|)

theorem angularBump_nonzero_iff {x : ℝ} : angularBump x≠0 ↔ |x|<1 := by
  constructor
  · intro hx
    by_contra! hh
    simp [angularBump,max_eq_left (sub_nonpos.mpr hh)] at hx
  · intro hx
    exact (mul_pos (sq_pos_of_pos (lt_max_of_lt_right (sub_pos.mpr hx)))
      (by have := abs_nonneg x; linarith)).ne'

theorem angularBump_partition {x : ℝ} (hx : x∈Icc 0 1) :
    angularBump x+angularBump (x-1)=1 := by
  unfold angularBump
  rw [abs_of_nonneg hx.1,abs_of_nonpos (sub_nonpos.mpr hx.2)]
  rw [max_eq_right (sub_nonneg.mpr hx.2),max_eq_right (by linarith [hx.1])]
  ring

 

theorem smoothing_support_exact {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {a b : GI} (ha : 0<σ r a ∧ 0<σ s a) (hb : 0<σ r b ∧ 0<σ s b)
    (hA : rawAngle r s a ∈ Ico 0 1) (he : prin a=prin b)
    (hs : angularBump (rawAngle r s b)≠0) :
    b=a ∨ b=a*(↑(periodUnit⁻¹) : GI) := by
  obtain ⟨j,hj,hangle⟩ := positive_generators_related ht hn hr ha hb he
  have hh := abs_lt.mp (angularBump_nonzero_iff.mp hs)
  have hlow : (-2:ℝ)<j := by linarith [hA.2,hh.1]
  have hhi : (j:ℝ)<1 := by linarith [hA.1,hh.2]
  have hlz : (-2:ℤ)<j := by exact_mod_cast hlow
  have hhz : j<1 := by exact_mod_cast hhi
  have hj' : j=0 ∨ j= -1 := by omega
  rcases hj' with rfl | rfl
  · exact Or.inl (by simpa using hj)
  · exact Or.inr (by simpa using hj)

 

theorem zero_mode_smooth_two_lifts {r s : ℝ} (ht : r+s=1) (hn : r*s= -1) (hr : 1<r)
    {Q : Ideal GI} (ψ : MulChar (GI ⧸ Q) ℂ)
    (hperiod : ψ (Ideal.Quotient.mk Q (periodUnit:GI))=1)
    {a : GI} {J : Ideal GI} (ha : 0<σ r a ∧ 0<σ s a) (hJ : prin a=J)
    (hA : rawAngle r s a∈Ico 0 1) :
    let b : GI := a*↑(periodUnit⁻¹)
    (angularBump (rawAngle r s a):ℂ)*ψ (Ideal.Quotient.mk Q a)+
      (angularBump (rawAngle r s b):ℂ)*ψ (Ideal.Quotient.mk Q b)
        = twistedIdeal ht hn hr ψ 0 J := by
  dsimp only
  let b : GI := a*↑(periodUnit⁻¹)
  have hbJ : prin b=J := by
    rw [←hJ]
    apply Ideal.span_singleton_eq_span_singleton.mpr
    exact ⟨periodUnit,by simp [b,mul_assoc]⟩
  have hb : 0<σ r b ∧ 0<σ s b := by
    simpa [b] using mul_pos_both ht hn ha (period_power_pos ht hn (-1))
  have hp : ψ (Ideal.Quotient.mk Q (periodUnit:GI))*wave 0 1=1 := by simp [hperiod,wave]
  have hval (c : GI) (hc : 0<σ r c ∧ 0<σ s c) (hcJ : prin c=J) :
      ψ (Ideal.Quotient.mk Q c)=twistedIdeal ht hn hr ψ 0 J := by
    rw [twistedIdeal_generator ht hn hr ψ hp hc hcJ]
    simp [twistedValue,wave]
  have hθ : rawAngle r s b=rawAngle r s a-1 := by
    simpa [b,sub_eq_add_neg] using rawAngle_translate ht hn hr ha (-1)
  change (angularBump (rawAngle r s a):ℂ)*ψ (Ideal.Quotient.mk Q a)+
    (angularBump (rawAngle r s b):ℂ)*ψ (Ideal.Quotient.mk Q b)=_
  rw [hval a ha hJ,hval b hb hbJ,hθ,←add_mul,←Complex.ofReal_add,
    angularBump_partition (Ico_subset_Icc_self hA),Complex.ofReal_one,one_mul]

end GoldbachDot.HinzMitsuiSmoothAngle

end

section
namespace GoldbachDot.HinzMitsuiHeatBump

open Set HinzMitsuiSmoothAngle

 

noncomputable def angularSlope (x : ℝ) : ℝ := 6*x*(min 1 |x|-1)

theorem angularBump_hasDerivAt (x : ℝ) : HasDerivAt angularBump (angularSlope x) x := by
  let A : Set ℝ := Iic (-1)
  let B : Set ℝ := Icc (-1) 0
  let C : Set ℝ := Icc 0 1
  let D : Set ℝ := Ici 1
  have hA : HasDerivWithinAt angularBump (angularSlope x) A x := by
    by_cases hx : x∈A
    · have hz (u : ℝ) (hu : u∈A) : angularBump u=0 :=
        not_ne_iff.mp (mt angularBump_nonzero_iff.mp (by have h : u≤ -1 := hu; exact not_lt.mpr (by rw [abs_of_nonpos (by linarith)]; linarith)))
      have hs : angularSlope x=0 := by
        have h : x≤ -1 := hx
        simp [angularSlope, abs_of_nonpos (by linarith : x≤0), min_eq_left (by linarith : 1≤ -x)]
      rw [hs]
      exact (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.congr_of_mem hz hx
    · apply HasFDerivWithinAt.of_notMem_closure
      simpa [A, isClosed_Iic.closure_eq] using hx
  have hB : HasDerivWithinAt angularBump (angularSlope x) B x := by
    by_cases hx : x∈B
    · have hb (u : ℝ) (hu : u∈B) : angularBump u = 1-3*u^2-2*u^3 := by
        have hu' : -1≤u ∧ u≤0 := hu
        unfold angularBump
        rw [abs_of_nonpos hu'.2, max_eq_right (by linarith [hu'.1])]
        ring
      have hs : angularSlope x= -6*x-6*x^2 := by
        have hx' : -1≤x ∧ x≤0 := hx
        rw [angularSlope,abs_of_nonpos hx'.2,min_eq_right (by linarith [hx'.1])]
        ring
      have hd : HasDerivAt (fun u : ℝ ↦ 1-3*u^2-2*u^3) (angularSlope x) x := by
        convert ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).const_mul 3)).sub
          ((hasDerivAt_pow 3 x).const_mul 2) using 1 <;> rw [hs] <;> push_cast <;> ring
      exact hd.hasDerivWithinAt.congr_of_mem hb hx
    · apply HasFDerivWithinAt.of_notMem_closure
      simpa [B,isClosed_Icc.closure_eq] using hx
  have hC : HasDerivWithinAt angularBump (angularSlope x) C x := by
    by_cases hx : x∈C
    · have hb (u : ℝ) (hu : u∈C) : angularBump u = 1-3*u^2+2*u^3 := by
        have hu' : 0≤u ∧ u≤1 := hu
        unfold angularBump
        rw [abs_of_nonneg hu'.1,max_eq_right (sub_nonneg.mpr hu'.2)]
        ring
      have hs : angularSlope x= -6*x+6*x^2 := by
        have hx' : 0≤x ∧ x≤1 := hx
        rw [angularSlope,abs_of_nonneg hx'.1,min_eq_right hx'.2]
        ring
      have hd : HasDerivAt (fun u : ℝ ↦ 1-3*u^2+2*u^3) (angularSlope x) x := by
        convert ((hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_pow 2 x).const_mul 3)).add
          ((hasDerivAt_pow 3 x).const_mul 2) using 1 <;> rw [hs] <;> push_cast <;> ring
      exact hd.hasDerivWithinAt.congr_of_mem hb hx
    · apply HasFDerivWithinAt.of_notMem_closure
      simpa [C,isClosed_Icc.closure_eq] using hx
  have hD : HasDerivWithinAt angularBump (angularSlope x) D x := by
    by_cases hx : x∈D
    · have hz (u : ℝ) (hu : u∈D) : angularBump u=0 :=
        not_ne_iff.mp (mt angularBump_nonzero_iff.mp (by have h : 1≤u := hu; exact not_lt.mpr (by rwa [abs_of_nonneg (by linarith)])))
      have hs : angularSlope x=0 := by
        have h : 1≤x := hx
        simp [angularSlope,abs_of_nonneg (by linarith : 0≤x),min_eq_left h]
      rw [hs]
      exact (hasDerivAt_const x (0:ℝ)).hasDerivWithinAt.congr_of_mem hz hx
    · apply HasFDerivWithinAt.of_notMem_closure
      simpa [D,isClosed_Ici.closure_eq] using hx
  have huniv : A ∪ B ∪ C ∪ D = univ := by
    ext u
    simp only [A,B,C,D,mem_union,mem_Iic,mem_Icc,mem_Ici,mem_univ,iff_true]
    by_cases hh : u≤ -1
    · tauto
    · by_cases hhh : u≤0
      · exact Or.inl (Or.inl (Or.inr ⟨le_of_not_ge hh,hhh⟩))
      · by_cases hhhh : u≤1
        · exact Or.inl (Or.inr ⟨le_of_not_ge hhh,hhhh⟩)
        · exact Or.inr (le_of_not_ge hhhh)
  exact hasDerivWithinAt_univ.mp (huniv ▸ (((hA.union hB).union hC).union hD))

theorem angularBump_contDiff : ContDiff ℝ 1 angularBump := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x ↦ (angularBump_hasDerivAt x).differentiableAt, ?_⟩
  have he : deriv angularBump = angularSlope := funext fun x ↦ (angularBump_hasDerivAt x).deriv
  rw [he]
  unfold angularSlope
  fun_prop

theorem angularSlope_lipschitz : LipschitzWith 12 angularSlope := by
  let c : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
  have hc : LipschitzWith 1 c := by
    simpa only [c,id_eq] using ((LipschitzWith.id (α:=ℝ)).const_min 1).const_max (-1)
  have hc' (x : ℝ) : |c x|≤1 := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have he (x : ℝ) : angularSlope x = 6*c x*(|c x|-1) := by
    by_cases hl : x≤ -1
    · simp [c,min_eq_right (by linarith : x≤1),max_eq_left hl,angularSlope,
        abs_of_nonpos (by linarith : x≤0),min_eq_left (by linarith : 1≤ -x)]
    · by_cases hh : 1≤x
      · simp [c, min_eq_left hh,max_eq_right (by norm_num : (-1:ℝ)≤1),angularSlope,
          abs_of_nonneg (by linarith : 0≤x),min_eq_left hh]
      · have hxc : c x=x := by simp [c,min_eq_right (le_of_not_ge hh),max_eq_right (le_of_not_ge hl)]
        rw [angularSlope,hxc,min_eq_right (by simpa [hxc] using hc' x)]
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [Real.dist_eq, NNReal.coe_ofNat]
  rw [he,he,show 6*c x*(|c x|-1)-6*c y*(|c y|-1)=
    6*((c x-c y)*(|c x|-1)+c y*(|c x|-|c y|)) by ring,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤6)]
  have hdiff : |c x-c y| ≤ |x-y| := by
    simpa [Real.dist_eq] using (lipschitzWith_iff_dist_le_mul.mp hc x y)
  have h1 : |(|c x|)-1|≤1 := by
    exact abs_le.mpr ⟨by linarith [abs_nonneg (c x)],by linarith [hc' x]⟩
  have h2 : |(|c x|)-(|c y|)|≤|c x-c y| := abs_abs_sub_abs_le_abs_sub (c x) (c y)
  have h3 : |(c x-c y)*(|c x|-1)| ≤ |x-y| := by
    rw [abs_mul]
    simpa using mul_le_mul hdiff h1 (abs_nonneg _) (abs_nonneg _)
  have h4 : |c y*(|c x|-|c y|)| ≤ |x-y| := by
    rw [abs_mul]
    simpa using mul_le_mul (hc' y) (h2.trans hdiff) (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
  linarith [abs_add_le ((c x-c y)*(|c x|-1)) (c y*(|c x|-|c y|))]


end GoldbachDot.HinzMitsuiHeatBump

end

section
namespace GoldbachDot.HinzMitsuiHeatWeight

open HinzMitsuiSmoothAngle HinzMitsuiHeatBump HinzMitsuiAngle GoldenTypeI HinzVaughan
open scoped Topology

noncomputable def angleOf (P : ℝ) (v : ℝ×ℝ) : ℝ :=
  (Real.log v.1 - Real.log v.2)/(2*P)

 

noncomputable def heatWeight (P τ : ℝ) (v : ℝ×ℝ) : ℝ :=
  if 0<v.1 ∧ 0<v.2 then angularBump (angleOf P v)*Real.exp (-τ*(v.1*v.2)) else 0

theorem heatWeight_embeddings {r s τ : ℝ} {a : GI}
    (ha : 0<σ r a ∧ 0<σ s a) :
    heatWeight (Real.log (r^2)) τ (σ r a, σ s a) =
      angularBump (rawAngle r s a)*Real.exp (-τ*(σ r a*σ s a)) := by
  simp [heatWeight, angleOf, rawAngle, ha.1, ha.2]

 

theorem heatWeight_scale (P τ : ℝ) {d : ℝ} (hd : 0<d) (v : ℝ×ℝ) :
    heatWeight P τ (d • v) = heatWeight P (τ*d^2) v := by
  by_cases hv : 0<v.1 ∧ 0<v.2
  · have hdl : (0:ℝ) < d*v.1 ∧ 0<d*v.2 := ⟨mul_pos hd hv.1,mul_pos hd hv.2⟩
    simp only [heatWeight,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,hdl,hv]
    unfold angleOf
    rw [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,smul_eq_mul,Real.log_mul hd.ne' hv.1.ne',
      Real.log_mul hd.ne' hv.2.ne',show Real.log d+Real.log v.1-(Real.log d+Real.log v.2)=
        Real.log v.1-Real.log v.2 by ring]
    rw [show -τ*(d*v.1*(d*v.2))= -(τ*d^2)*(v.1*v.2) by ring]
  · have hdl : ¬ ((0:ℝ) < d*v.1 ∧ 0<d*v.2) := by
      simpa only [mul_pos_iff_of_pos_left hd] using hv
    simp [heatWeight,hv,hdl, smul_eq_mul]

 


theorem heatWeight_support_ratio {P τ : ℝ} {v : ℝ×ℝ} (hP : 0<P)
    (hv : heatWeight P τ v≠0) :
    0<v.1 ∧ 0<v.2 ∧ max v.1 v.2 ≤ Real.exp (2*P)*min v.1 v.2 := by
  have hp : 0<v.1 ∧ 0<v.2 := by
    by_contra hh
    exact hv (ite_eq_right hh)
  have hn : angularBump (angleOf P v)≠0 := by
    intro h
    exact hv (by simp [heatWeight,hp,h])
  have h2 : 0<2*P := by positivity
  have he : Real.exp (2*P*angleOf P v) = v.1/v.2 := by
    rw [angleOf, mul_div_cancel₀ _ h2.ne', ← Real.log_div hp.1.ne' hp.2.ne',
      Real.exp_log (div_pos hp.1 hp.2)]
  have hθ := abs_lt.mp (angularBump_nonzero_iff.mp hn)
  have htop : v.1 ≤ Real.exp (2*P)*v.2 := by
    have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hθ.2.le h2.le)
    rw [mul_one,he] at hh
    exact (div_le_iff₀ hp.2).mp hh
  have hbot : v.2 ≤ Real.exp (2*P)*v.1 := by
    have hh := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hθ.1.le h2.le)
    rw [mul_neg, mul_one, he, Real.exp_neg] at hh
    have hev := Real.exp_pos (2*P)
    have hratio : v.2 / Real.exp (2*P) ≤ v.1 := by
      rw [div_eq_mul_inv, mul_comm]
      exact (le_div_iff₀ hp.2).mp hh
    simpa only [mul_comm v.1] using (div_le_iff₀ hev).mp hratio
  refine ⟨hp.1,hp.2,?_⟩
  rcases le_total v.1 v.2 with h | h
  · rw [max_eq_right h,min_eq_left h]
    exact hbot
  · rw [max_eq_left h,min_eq_right h]
    exact htop

noncomputable def Dangle (P : ℝ) (v : ℝ×ℝ) : (ℝ×ℝ) →L[ℝ] ℝ :=
  (2*P)⁻¹ • (v.1⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ -
    v.2⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)

noncomputable def Dnorm (v : ℝ×ℝ) : (ℝ×ℝ) →L[ℝ] ℝ :=
  v.1 • ContinuousLinearMap.snd ℝ ℝ ℝ + v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ

noncomputable def Dheat (P τ : ℝ) (v : ℝ×ℝ) : (ℝ×ℝ) →L[ℝ] ℝ :=
  angularBump (angleOf P v) • (Real.exp (-τ*(v.1*v.2)) • ((-τ) • Dnorm v)) +
  Real.exp (-τ*(v.1*v.2)) • (angularSlope (angleOf P v) • Dangle P v)

 

theorem heatWeight_hasFDerivAt {P τ : ℝ} {v : ℝ×ℝ} (hv : 0<v.1 ∧ 0<v.2) :
    HasFDerivAt (heatWeight P τ) (Dheat P τ v) v := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) v := hasFDerivAt_fst
  have hsnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) v := hasFDerivAt_snd
  have ha : HasFDerivAt (angleOf P) (Dangle P v) v := by
    have hh := ((hfst.log hv.1.ne').sub (hsnd.log hv.2.ne')).const_smul ((2*P)⁻¹)
    have hfun : angleOf P = (2*P)⁻¹ •
        ((fun q : ℝ×ℝ ↦ Real.log q.1) - (fun q : ℝ×ℝ ↦ Real.log q.2)) := by
      funext q
      simp only [angleOf,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,div_eq_mul_inv]
      ring
    rw [hfun,Dangle]
    exact hh
  have hb := (angularBump_hasDerivAt (angleOf P v)).comp_hasFDerivAt v ha
  have hn : HasFDerivAt (fun y : ℝ×ℝ ↦ y.1*y.2) (Dnorm v) v := hfst.mul hsnd
  have he := (hn.const_mul (-τ)).exp
  have hh := hb.mul he
  apply hh.congr_of_eventuallyEq
  have h₁ : ∀ᶠ w : ℝ×ℝ in 𝓝 v, 0<w.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hv.1)
  have h₂ : ∀ᶠ w : ℝ×ℝ in 𝓝 v, 0<w.2 :=
    continuous_snd.continuousAt.eventually (lt_mem_nhds hv.2)
  filter_upwards [h₁,h₂] with w hw₁ hw₂
  simp [heatWeight,hw₁,hw₂,Function.comp_def]


end GoldbachDot.HinzMitsuiHeatWeight

end

section
namespace GoldbachDot.HinzMitsuiHeatFactors
open Set HinzMitsuiHeatWeight HinzMitsuiHeatBump HinzMitsuiSmoothAngle

private noncomputable def fst : (ℝ×ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
private noncomputable def snd : (ℝ×ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
private theorem fst_le : ‖fst‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ
private theorem snd_le : ‖snd‖ ≤ 1 := ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ

 
noncomputable def angularConstant (P : ℝ) : ℝ := 2 * ‖(2*P)⁻¹‖

theorem angularConstant_nonneg (P : ℝ) : 0≤angularConstant P :=
  mul_nonneg (by norm_num) (norm_nonneg _)

private theorem norm_coeff_fst (a : ℝ) : ‖a • fst‖ ≤ ‖a‖ := by
  simpa only [norm_smul,mul_one] using mul_le_mul_of_nonneg_left fst_le (norm_nonneg a)
private theorem norm_coeff_snd (a : ℝ) : ‖a • snd‖ ≤ ‖a‖ := by
  simpa only [norm_smul,mul_one] using mul_le_mul_of_nonneg_left snd_le (norm_nonneg a)

theorem Dangle_norm {P u : ℝ} (hu : 0<u) {z : ℝ×ℝ} (hz₁ : u≤z.1) (hz₂ : u≤z.2) :
    ‖Dangle P z‖ ≤ angularConstant P * u⁻¹ := by
  have ih₁ : ‖z.1⁻¹‖ ≤ u⁻¹ := by
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hu.le.trans hz₁))]
    exact inv_anti₀ hu hz₁
  have ih₂ : ‖z.2⁻¹‖ ≤ u⁻¹ := by
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hu.le.trans hz₂))]
    exact inv_anti₀ hu hz₂
  change ‖(2*P)⁻¹ • (z.1⁻¹ • fst - z.2⁻¹ • snd)‖ ≤ _
  rw [norm_smul]
  calc
    _ ≤ ‖(2*P)⁻¹‖*(‖z.1⁻¹‖+‖z.2⁻¹‖) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (norm_coeff_fst _) (norm_coeff_snd _))) (norm_nonneg _)
    _ ≤ ‖(2*P)⁻¹‖*(u⁻¹+u⁻¹) := mul_le_mul_of_nonneg_left (add_le_add ih₁ ih₂) (norm_nonneg _)
    _ = _ := by unfold angularConstant; ring

private theorem inv_sub_bound {u a b : ℝ} (hu : 0<u) (ha : u≤a) (hb : u≤b) :
    ‖a⁻¹-b⁻¹‖ ≤ (u^2)⁻¹ * ‖a-b‖ := by
  have ha' := hu.trans_le ha
  have hb' := hu.trans_le hb
  rw [show a⁻¹-b⁻¹=(b-a)/(a*b) by field_simp, norm_div,
    show b-a= -(a-b) by ring, norm_neg,
    Real.norm_eq_abs (a*b),abs_of_nonneg (mul_nonneg ha'.le hb'.le)]
  have hh : u^2≤a*b := by nlinarith only [mul_le_mul ha hb hu.le ha'.le]
  rw [div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ (sq_pos_of_pos hu) hh) (norm_nonneg _)

theorem Dangle_sub_norm {P u : ℝ} (hu : 0<u) {z w : ℝ×ℝ}
    (hz₁ : u≤z.1) (hz₂ : u≤z.2) (hw₁ : u≤w.1) (hw₂ : u≤w.2) :
    ‖Dangle P z-Dangle P w‖ ≤ angularConstant P*(u^2)⁻¹*‖z-w‖ := by
  change ‖(2*P)⁻¹ • (z.1⁻¹ • fst - z.2⁻¹ • snd) -
    (2*P)⁻¹ • (w.1⁻¹ • fst - w.2⁻¹ • snd)‖ ≤ _
  have he : (2*P)⁻¹ • (z.1⁻¹ • fst - z.2⁻¹ • snd) -
       (2*P)⁻¹ • (w.1⁻¹ • fst - w.2⁻¹ • snd) =
       (2*P)⁻¹ • ((z.1⁻¹-w.1⁻¹) • fst - (z.2⁻¹-w.2⁻¹) • snd) := by
    apply ContinuousLinearMap.ext
    intro p
    simp only [sub_apply, smul_apply,smul_eq_mul]
    ring
  rw [he,norm_smul]
  have hd₁ := (inv_sub_bound hu hz₁ hw₁).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le (z-w)) (by positivity : 0≤(u^2)⁻¹))
  have hd₂ := (inv_sub_bound hu hz₂ hw₂).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le (z-w)) (by positivity : 0≤(u^2)⁻¹))
  calc
    _ ≤ ‖(2*P)⁻¹‖*(‖z.1⁻¹-w.1⁻¹‖+‖z.2⁻¹-w.2⁻¹‖) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (norm_coeff_fst _) (norm_coeff_snd _))) (norm_nonneg _)
    _ ≤ ‖(2*P)⁻¹‖*(((u^2)⁻¹*‖z-w‖)+((u^2)⁻¹*‖z-w‖)) :=
      mul_le_mul_of_nonneg_left (add_le_add hd₁ hd₂) (norm_nonneg _)
    _ = _ := by unfold angularConstant; ring

theorem Dnorm_norm {U : ℝ} {z : ℝ×ℝ} (hz₁ : 0≤z.1 ∧ z.1≤U) (hz₂ : 0≤z.2 ∧ z.2≤U) :
    ‖Dnorm z‖ ≤ 2*U := by
  change ‖z.1 • snd+z.2 • fst‖ ≤ _
  calc
    _ ≤ ‖z.1‖+‖z.2‖ := (norm_add_le _ _).trans (add_le_add (norm_coeff_snd _) (norm_coeff_fst _))
    _ ≤ 2*U := by rw [Real.norm_of_nonneg hz₁.1,Real.norm_of_nonneg hz₂.1]; linarith [hz₁.2,hz₂.2]

theorem Dnorm_sub_norm (z w : ℝ×ℝ) : ‖Dnorm z-Dnorm w‖ ≤ 2*‖z-w‖ := by
  change ‖(z.1 • snd+z.2 • fst)-(w.1 • snd+w.2 • fst)‖ ≤ _
  rw [show (z.1 • snd+z.2 • fst)-(w.1 • snd+w.2 • fst) =
      (z.1-w.1) • snd+(z.2-w.2) • fst by
      apply ContinuousLinearMap.ext
      intro p
      simp only [sub_apply,add_apply,smul_apply,smul_eq_mul]
      ring]
  calc
    _ ≤ ‖z.1-w.1‖+‖z.2-w.2‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_coeff_snd _) (norm_coeff_fst _))
    _ ≤ _ := by
      have h₁ : ‖z.1-w.1‖≤‖z-w‖ := norm_fst_le (z-w)
      have h₂ : ‖z.2-w.2‖≤‖z-w‖ := norm_snd_le (z-w)
      linarith

private theorem log_sub_norm {u a b : ℝ} (hu : 0<u) (ha : u≤a) (hb : u≤b) :
    ‖Real.log a-Real.log b‖ ≤ u⁻¹*‖a-b‖ :=
  (convex_Ici u).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun p hp ↦ (Real.hasDerivAt_log (hu.trans_le hp).ne').hasDerivWithinAt)
    (fun p hp ↦ by
      rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hu.le.trans hp))]
      exact inv_anti₀ hu hp) hb ha

theorem angle_sub_norm {P u : ℝ} (hu : 0<u) {z w : ℝ×ℝ}
    (hz₁ : u≤z.1) (hz₂ : u≤z.2) (hw₁ : u≤w.1) (hw₂ : u≤w.2) :
    ‖angleOf P z-angleOf P w‖ ≤ angularConstant P*u⁻¹*‖z-w‖ := by
  unfold angleOf
  rw [←sub_div,show (Real.log z.1-Real.log z.2)-(Real.log w.1-Real.log w.2) =
    (Real.log z.1-Real.log w.1)-(Real.log z.2-Real.log w.2) by ring,div_eq_mul_inv,norm_mul]
  have hd₁ := (log_sub_norm hu hz₁ hw₁).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le (z-w)) (by positivity : 0≤u⁻¹))
  have hd₂ := (log_sub_norm hu hz₂ hw₂).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le (z-w)) (by positivity : 0≤u⁻¹))
  calc
    _ ≤ ((u⁻¹*‖z-w‖)+(u⁻¹*‖z-w‖))*‖(2*P)⁻¹‖ :=
      mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add hd₁ hd₂)) (norm_nonneg _)
    _ = _ := by unfold angularConstant; ring


end GoldbachDot.HinzMitsuiHeatFactors

end
