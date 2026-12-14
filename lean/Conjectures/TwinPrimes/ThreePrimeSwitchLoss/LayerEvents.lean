import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.SieveMarginal
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.SieveLayer
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.LayerPrice
import Mathlib
import Conjectures.TwinPrimes.ThreePrimeSwitchLoss.StageDefinition

section PartSieveLayerCake

open MeasureTheory Real Set BuchstabSwitching intervalIntegral

namespace Tri

noncomputable def thirdLevelKernel (p z L : ℝ) : ℝ :=
  if p+3*z ≤ L then marginalSlope ((L-p)/z-1)/z^3 else 0

noncomputable def fourthLevelKernel (P w L : ℝ) : ℝ :=
  let s := (L-P)/w-1
  (buchstabF 2 s-buchstabf 2 (s-1))/(s*w^3)

theorem thirdLevelKernel_nonneg {p z L : ℝ} (hz : 0 < z) :
    0 ≤ thirdLevelKernel p z L := by
  unfold thirdLevelKernel
  split_ifs with h
  · have hs : 2 ≤ (L-p)/z-1 := by
      have hq := (le_div_iff₀ hz).mpr (show 3*z ≤ L-p by linarith)
      linarith
    exact div_nonneg (marginalSlope_nonneg hs) (by positivity)
  · rfl

private theorem thirdLevel_above {p z C D : ℝ}
    (hz : 0 < z) (hC : p+3*z ≤ C) (hCD : C ≤ D) :
    IntervalIntegrable (thirdLevelKernel p z) volume C D ∧
      (∫ L in C..D, thirdLevelKernel p z L) =
        (buchstabf 2 ((D-p)/z-1)-buchstabf 2 ((C-p)/z-1))/z^2 := by
  let t : ℝ → ℝ := fun L => (L-p)/z-1
  have ht (L : ℝ) (hL : L ∈ Icc C D) : 2 ≤ t L := by
    dsimp [t]
    have h := (le_div_iff₀ hz).mpr (show 3*z ≤ L-p by linarith [hL.1])
    linarith
  have tcont : Continuous t := by dsimp [t]; fun_prop
  have hp : ContinuousOn (fun L => buchstabf 2 (t L)/z^2) (Icc C D) :=
    ((buchstabf_continuousOn 2).comp tcont.continuousOn (fun L hL => by
      show 0 < t L
      linarith [ht L hL])).div_const _
  have hs : ContinuousOn (fun L => marginalSlope (t L)/z^3) (Icc C D) :=
    (marginalSlope_continuous.comp tcont.continuousOn (fun L hL => by
      show 1 < t L
      linarith [ht L hL])).div_const _
  have hker : ContinuousOn (thirdLevelKernel p z) (Icc C D) := by
    apply hs.congr
    intro L hL
    rw [thirdLevelKernel,ite_eq_left (hC.trans hL.1)]
  have hderiv (L : ℝ) (hL : L ∈ Ioo C D) :
      HasDerivAt (fun A => buchstabf 2 (t A)/z^2) (thirdLevelKernel p z L) L := by
    have hs' : 2 < t L := by
      dsimp [t]
      have h := (lt_div_iff₀ hz).mpr (show 3*z < L-p by linarith [hL.1])
      linarith
    have harg : HasDerivAt t (1/z) L := by
      exact (((hasDerivAt_id L).sub_const p).div_const z).sub_const 1
    have he := ((marginalSlope_deriv hs').comp L harg).div_const (z^2)
    rw [thirdLevelKernel,ite_eq_left (hC.trans hL.1.le)]
    convert he using 1
    · rfl
    · change marginalSlope (t L)/z^3 = (marginalSlope (t L)*(1/z))/z^2
      field_simp
  have hi : IntervalIntegrable (thirdLevelKernel p z) volume C D :=
    hker.intervalIntegrable_of_Icc hCD
  refine ⟨hi,?_⟩
  rw [integral_eq_sub_of_hasDerivAt_of_le hCD hp hderiv hi]
  exact (sub_div _ _ _).symm

private theorem thirdLevel_below {p z C D : ℝ}
    (hCD : C ≤ D) (hD : D ≤ p+3*z) :
    IntervalIntegrable (thirdLevelKernel p z) volume C D ∧
      (∫ L in C..D, thirdLevelKernel p z L) = 0 := by
  have hEq : EqOn (thirdLevelKernel p z) (fun _ => (0:ℝ)) (uIoo C D) := by
    rw [uIoo_of_le hCD]
    intro L hL
    rw [thirdLevelKernel,ite_eq_right (not_le.mpr (hL.2.trans_le hD))]
  exact ⟨(intervalIntegrable_congr_uIoo hEq).mpr intervalIntegrable_const,
    (intervalIntegral.integral_congr_uIoo hEq).trans (by simp)⟩

theorem thirdLevel_integral {p z C D : ℝ} (hz : 0 < z) (hCD : C ≤ D) :
    IntervalIntegrable (thirdLevelKernel p z) volume C D ∧
      (∫ L in C..D, thirdLevelKernel p z L) =
        (buchstabf 2 ((D-p)/z-1)-buchstabf 2 ((C-p)/z-1))/z^2 := by
  have hf (L : ℝ) (hL : L ≤ p+3*z) : buchstabf 2 ((L-p)/z-1) = 0 := by
    apply buchstabf_le_two
    have h := (div_le_iff₀ hz).mpr (show L-p ≤ 3*z by linarith)
    linarith
  by_cases hC : p+3*z ≤ C
  · exact thirdLevel_above hz hC hCD
  · by_cases hD : D ≤ p+3*z
    · simpa [hf D hD,hf C (hCD.trans hD)] using thirdLevel_below (p:=p) (z:=z) hCD hD
    · have ha := thirdLevel_below (p:=p) (z:=z) (le_of_not_ge hC) le_rfl
      have hb := thirdLevel_above hz (p:=p) (C:=p+3*z) le_rfl (le_of_not_ge hD)
      refine ⟨ha.1.trans hb.1,?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals ha.1 hb.1,ha.2,hb.2,
        zero_add,hf C (le_of_not_ge hC),hf _ le_rfl]

theorem fourthLevel_integral {P w C D : ℝ}
    (hw : 0 < w) (hC : P+w < C) (hCD : C ≤ D) :
    IntervalIntegrable (fourthLevelKernel P w) volume C D ∧
      (∫ L in C..D, fourthLevelKernel P w L) =
        (buchstabF 2 ((C-P)/w-1)-buchstabF 2 ((D-P)/w-1))/w^2 := by
  let s : ℝ → ℝ := fun L => (L-P)/w-1
  have hs (L : ℝ) (hL : L ∈ Icc C D) : 0 < s L := by
    dsimp [s]
    have h := (lt_div_iff₀ hw).mpr (show 1*w < L-P by linarith [hL.1])
    linarith
  have harg : Continuous s := by dsimp [s]; fun_prop
  have hF : ContinuousOn (fun L => buchstabF 2 (s L)) (Icc C D) :=
    (buchstabF_continuousOn 2).comp harg.continuousOn hs
  have hf : ContinuousOn (fun L => buchstabf 2 (s L-1)) (Icc C D) := by
    have hc : Continuous (fun L => max 1 (s L-1)) :=
      continuous_max.comp (continuous_const.prodMk (harg.sub continuous_const))
    apply ((buchstabf_continuousOn 2).comp hc.continuousOn
      (fun L _ => zero_lt_one.trans_le (le_max_left (1:ℝ) (s L-1)))).congr
    intro L _
    change buchstabf 2 (s L-1) = buchstabf 2 (max 1 (s L-1))
    by_cases h : 1 ≤ s L-1
    · rw [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h),buchstabf_le_two 2 (by linarith : s L-1 ≤ 2),
        buchstabf_le_two 2 (by norm_num : (1:ℝ) ≤ 2)]
  have hk : ContinuousOn (fourthLevelKernel P w) (Icc C D) :=
    (hF.sub hf).div ((harg.mul continuous_const).continuousOn)
      (fun L hL => mul_ne_zero (hs L hL).ne' (pow_ne_zero _ hw.ne'))
  have hi : IntervalIntegrable (fourthLevelKernel P w) volume C D :=
    hk.intervalIntegrable_of_Icc hCD
  have hd (L : ℝ) (hL : L ∈ Ioo C D) :
      HasDerivAt (fun A => -buchstabF 2 (s A)/w^2) (fourthLevelKernel P w L) L := by
    have harg' : HasDerivAt s (1/w) L :=
      (((hasDerivAt_id L).sub_const P).div_const w).sub_const 1
    have H := ((fourth_F_deriv (hs L (Ioo_subset_Icc_self hL))).comp L harg').neg.div_const (w^2)
    convert H using 1
    · rfl
    · change (buchstabF 2 (s L)-buchstabf 2 (s L-1))/(s L*w^3) =
        -((buchstabf 2 (s L-1)-buchstabF 2 (s L))/s L*(1/w))/w^2
      field_simp [hw.ne',(hs L (Ioo_subset_Icc_self hL)).ne']
      ring
  have hp : ContinuousOn (fun L => -buchstabF 2 (s L)/w^2) (Icc C D) := hF.neg.div_const _
  refine ⟨hi,?_⟩
  rw [integral_eq_sub_of_hasDerivAt_of_le hCD hp hd hi]
  change -buchstabF 2 (s D)/w^2 - -buchstabF 2 (s C)/w^2 =
    (buchstabF 2 (s C)-buchstabF 2 (s D))/w^2
  ring

end Tri

end PartSieveLayerCake

section PartSieveLayerCoordinates

open MeasureTheory intervalIntegral Set BuchstabSwitching

namespace Tri

theorem layerLevel_reflect (f : ℝ → ℝ) (C D : ℝ) :
    (∫ L in C..D, f L) = ∫ k in 0..D-C, f (D-k) := by
  simpa only [sub_self,sub_zero,sub_sub_cancel] using
    (intervalIntegral.integral_comp_sub_left f (a:=0) (b:=D-C) D).symm

theorem layerSum_translate (f : ℝ → ℝ) (x a b : ℝ) :
    (∫ y in a..b, f y) = ∫ p in x+a..x+b, f (p-x) := by
  simpa only [add_sub_cancel_left] using
    (intervalIntegral.integral_comp_sub_right f (a:=x+a) (b:=x+b) x).symm

theorem thirdLevel_change_z {p L a b : ℝ} (hL : p < L)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1/3) (M : ℝ → ℝ) :
    (∫ z in (L-p)*a..(L-p)*b, thirdLevelKernel p z L * M z) =
      (1/(L-p)^2) * (∫ u in a..b, marginalSlope (1/u-1)/u^3 * M ((L-p)*u)) := by
  let A := L-p
  have hA : 0 < A := sub_pos.mpr hL
  rw [← intervalIntegral.mul_integral_comp_mul_left (f:=fun z => thirdLevelKernel p z L*M z)]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hab] at hu
  have hu₀ : 0 < u := ha.trans_le hu.1
  have hu₁ : u ≤ 1/3 := hu.2.trans hb
  have hcut : p+3*(A*u) ≤ L := by
    have h := mul_le_mul_of_nonneg_left (show 3*u ≤ 1 by linarith) hA.le
    dsimp [A] at h ⊢
    nlinarith
  change A*(thirdLevelKernel p (A*u) L*M (A*u)) =
    (1/A^2)*(marginalSlope (1/u-1)/u^3*M (A*u))
  rw [thirdLevelKernel,ite_eq_left hcut]
  change A*(marginalSlope (A/(A*u)-1)/(A*u)^3*M (A*u)) = _
  have he : A/(A*u)=1/u := by field_simp [hA.ne',hu₀.ne']
  rw [he]
  field_simp [hA.ne',hu₀.ne']

theorem fourthLevel_change_w {P L a b : ℝ} (hL : P < L)
    (ha : 0 < a) (hab : a ≤ b) (M : ℝ → ℝ) :
    (∫ w in (L-P)*a..(L-P)*b, fourthLevelKernel P w L * M w) =
      (1/(L-P)^2) * (∫ v in a..b, fourthSlope v * M ((L-P)*v)) := by
  let A := L-P
  have hA : 0 < A := sub_pos.mpr hL
  rw [← intervalIntegral.mul_integral_comp_mul_left (f:=fun w => fourthLevelKernel P w L*M w)]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro v hv
  rw [uIcc_of_le hab] at hv
  have hv₀ : 0 < v := ha.trans_le hv.1
  have he : A/(A*v)=1/v := by field_simp [hA.ne',hv₀.ne']
  let s := 1/v-1
  change A*((buchstabF 2 (A/(A*v)-1)-buchstabf 2 (A/(A*v)-1-1))/
    ((A/(A*v)-1)*(A*v)^3)*M (A*v)) = _
  rw [he]
  change A*((buchstabF 2 s-buchstabf 2 (s-1))/(s*(A*v)^3)*M (A*v)) =
    (1/A^2)*((buchstabF 2 s-buchstabf 2 (s-1))/(s*v^3)*M (A*v))
  by_cases hs : s = 0
  · rw [hs]
    simp
  · field_simp [hA.ne',hv₀.ne',hs]

theorem fourthLevel_high_affine (f : ℝ → ℝ) (b : ℝ) :
    (∫ v in (1/4:ℝ)..b, (27/2)*f v) =
      ((27/2)*(b-1/4)) * (∫ t in (0:ℝ)..1, f (1/4+(b-1/4)*t)) := by
  have he := intervalIntegral.mul_integral_comp_mul_add
    (f:=f) (a:=0) (b:=1) (b-1/4) (1/4)
  simp only [mul_zero,zero_add,mul_one,sub_add_cancel] at he
  simp_rw [add_comm (1/4:ℝ)]
  rw [intervalIntegral.integral_const_mul,← he,mul_assoc]

theorem fourthLevel_low_affine (f : ℝ → ℝ) (b : ℝ) :
    (∫ v in (1/5:ℝ)..b, 270*(v-1/5)*f v) =
      (135*(b-1/5)^2) * (∫ t in (0:ℝ)..1, (2*t)*f (1/5+(b-1/5)*t)) := by
  let d := b-(1/5:ℝ)
  let g := fun v : ℝ => 270*(v-1/5)*f v
  have he := intervalIntegral.mul_integral_comp_mul_add (f:=g) (a:=0) (b:=1) d (1/5)
  simp only [d,mul_zero,zero_add,mul_one,sub_add_cancel] at he
  change (∫ v in (1/5:ℝ)..b, g v) = _
  rw [← he,← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp [g]
  rw [add_comm (1/5:ℝ)]
  ring

theorem fourthLevel_w_lower {p L u v : ℝ} (hL : 4/7 ≤ L) (hp : p ≤ 5/12)
    (hu : u ≤ 1/3) (hv : 1/5 ≤ v) : 13/630 ≤ (L-p)*(1-u)*v := by
  have hA : 13/84 ≤ L-p := by linarith
  have hB : 2/3 ≤ 1-u := by linarith
  have h₁ : (13/84:ℝ)*(2/3) ≤ (L-p)*(1-u) :=
    mul_le_mul hA hB (by norm_num) (by linarith)
  have h₂ := mul_le_mul h₁ hv (by norm_num : (0:ℝ) ≤ 1/5) (by positivity : 0 ≤ (L-p)*(1-u))
  norm_num at h₂
  exact h₂

end Tri

end PartSieveLayerCoordinates

section PartSieveLayerEvents

open MeasureTheory Set intervalIntegral BuchstabSwitching
open scoped Classical

namespace Tri.LayerPolicy

noncomputable section

private theorem interval_cut_above {A C D : ℝ} (hAC : A ≤ C) (hCD : C ≤ D)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f volume C D) :
    (∫ L in A..D, if C < L then f L else 0) = ∫ L in C..D, f L := by
  have h₀ : EqOn (fun L => if C < L then f L else 0) (fun _ => (0:ℝ)) (uIoo A C) := by
    rw [uIoo_of_le hAC]
    intro L hL
    simp [not_lt_of_gt hL.2]
  have h₁ : EqOn (fun L => if C < L then f L else 0) f (uIoo C D) := by
    rw [uIoo_of_le hCD]
    intro L hL
    simp [hL.1]
  have hi₀ := (intervalIntegrable_congr_uIoo h₀).mpr (intervalIntegrable_const (μ:=volume))
  have hi₁ := (intervalIntegrable_congr_uIoo h₁).mpr hf
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁,
    intervalIntegral.integral_congr_uIoo h₀,intervalIntegral.integral_congr_uIoo h₁]
  simp

private theorem interval_cut_below {A C D : ℝ} (hAC : A ≤ C) (hCD : C ≤ D)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f volume A C) :
    (∫ L in A..D, if L ≤ C then f L else 0) = ∫ L in A..C, f L := by
  have h₀ : EqOn (fun L => if L ≤ C then f L else 0) f (uIoo A C) := by
    rw [uIoo_of_le hAC]
    intro L hL
    simp [hL.2.le]
  have h₁ : EqOn (fun L => if L ≤ C then f L else 0) (fun _ => (0:ℝ)) (uIoo C D) := by
    rw [uIoo_of_le hCD]
    intro L hL
    simp [hL.1.not_ge]
  have hi₀ := (intervalIntegrable_congr_uIoo h₀).mpr hf
  have hi₁ := (intervalIntegrable_congr_uIoo h₁).mpr (intervalIntegrable_const (μ:=volume))
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁,
    intervalIntegral.integral_congr_uIoo h₀,intervalIntegral.integral_congr_uIoo h₁]
  simp

theorem rectThird_loss_integral {x y z a b c : ℝ} (hz : 0 < z) :
    (∫ L in (4/7:ℝ)..5/8,
      if LayerRect L x y z a b c then 0 else thirdLevelKernel (x+y) z L) =
      (buchstabf 2 (((5/8)-(x+y))/z-1) -
        buchstabf 2 ((rectThird x y z a b c-(x+y))/z-1))/z^2 := by
  classical
  let C := rectThird x y z a b c
  have hc := (rectThird_spec x y z a b c).1
  have hs := thirdLevel_integral (p:=x+y) hz hc.2
  rw [← hs.2,← interval_cut_above hc.1 hc.2 _ hs.1]
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (4/7:ℝ) ≤ 5/8)
  intro L hL
  change (if LayerRect L x y z a b c then 0 else thirdLevelKernel (x+y) z L) =
    (if C<L then thirdLevelKernel (x+y) z L else 0)
  have hiff : L ≤ C ↔ LayerRect L x y z a b c := rectThird_level_iff hL.1 hL.2.le
  by_cases h : L ≤ C
  · simp [hiff.mp h,h.not_gt]
  · have hn : ¬ LayerRect L x y z a b c := fun htest => h (hiff.mpr htest)
    simp [hn,lt_of_not_ge h]

theorem rectFourth_gain_integral {x y z w a b c : ℝ} (hw : 0 < w)
    (hsafe : x+y+3*z ≤ rectThird x y z a b c) (hwz : w ≤ z) :
    (∫ L in rectThird x y z a b c..(5/8:ℝ),
      if FourthTest L x y z w a b c then fourthLevelKernel (x+y+z) w L else 0) =
      (buchstabF 2 ((rectThird x y z a b c-(x+y+z))/w-1) -
        buchstabF 2 ((rectFourth x y z w a b c-(x+y+z))/w-1))/w^2 := by
  classical
  have hc := (rectFourth_spec x y z w a b c).1
  have hh : x+y+z+w < rectThird x y z a b c := by linarith
  have H := fourthLevel_integral hw hh hc.1
  rw [← H.2,← interval_cut_below hc.1 hc.2 _ H.1]
  apply intervalIntegral.integral_congr_Ioo_of_le (hc.1.trans hc.2)
  intro L hL
  change (if FourthTest L x y z w a b c then fourthLevelKernel (x+y+z) w L else 0) =
    (if L ≤ rectFourth x y z w a b c then fourthLevelKernel (x+y+z) w L else 0)
  have hiff : L ≤ rectFourth x y z w a b c ↔ FourthTest L x y z w a b c :=
    rectFourth_level_iff hL.1 hL.2.le
  by_cases h : L ≤ rectFourth x y z w a b c
  · simp [h,hiff.mp h]
  · have hn : ¬ FourthTest L x y z w a b c := fun htest => h (hiff.mpr htest)
    simp [h,hn]

theorem rectFourth_gain_common_integral {x y z w a b c : ℝ} (hw : 0 < w)
    (hsafe : x+y+3*z ≤ rectThird x y z a b c) (hwz : w ≤ z) :
    (∫ L in (4/7:ℝ)..5/8,
      if ¬LayerRect L x y z a b c ∧ FourthTest L x y z w a b c then
        fourthLevelKernel (x+y+z) w L else 0) =
      (buchstabF 2 ((rectThird x y z a b c-(x+y+z))/w-1) -
        buchstabF 2 ((rectFourth x y z w a b c-(x+y+z))/w-1))/w^2 := by
  classical
  let C := rectThird x y z a b c
  let D := rectFourth x y z w a b c
  let f := fourthLevelKernel (x+y+z) w
  have hC : 4/7 ≤ C := (rectThird_spec x y z a b c).1.1
  have hCD : C ≤ D := (rectFourth_spec x y z w a b c).1.1
  have hD : D ≤ 5/8 := (rectFourth_spec x y z w a b c).1.2
  have hsafe' : x+y+z+w < C := by dsimp [C]; linarith
  have H := fourthLevel_integral hw hsafe' hCD
  have hi : IntervalIntegrable (fun L => if L ≤ D then f L else 0) volume C (5/8) := by
    have hEq₀ : EqOn (fun L => if L ≤ D then f L else 0) f (uIoo C D) := by
      rw [uIoo_of_le hCD]
      intro L hL
      simp [hL.2.le]
    have hEq₁ : EqOn (fun L => if L ≤ D then f L else 0) (fun _ => (0:ℝ)) (uIoo D (5/8)) := by
      rw [uIoo_of_le hD]
      intro L hL
      simp [hL.1.not_ge]
    exact ((intervalIntegrable_congr_uIoo hEq₀).mpr H.1).trans
      ((intervalIntegrable_congr_uIoo hEq₁).mpr intervalIntegrable_const)
  rw [← H.2, ← interval_cut_below hCD hD f H.1,← interval_cut_above hC (hCD.trans hD) _ hi]
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (4/7:ℝ) ≤ 5/8)
  intro L hL
  change (if ¬LayerRect L x y z a b c ∧ FourthTest L x y z w a b c then f L else 0) =
    (if C<L then (if L≤D then f L else 0) else 0)
  have h₁ : L ≤ C ↔ LayerRect L x y z a b c :=
    rectThird_level_iff hL.1 hL.2.le
  by_cases hl : C<L
  · have h₂ : L ≤ D ↔ FourthTest L x y z w a b c :=
      rectFourth_level_iff hl hL.2.le
    have h₃ : ¬LayerRect L x y z a b c := fun h => hl.not_ge (h₁.mpr h)
    by_cases hLD : L ≤ D
    · simp [hl,h₃,hLD,h₂.mp hLD]
    · have hf : ¬FourthTest L x y z w a b c := fun h => hLD (h₂.mpr h)
      simp [hl,hLD,hf]
  · simp [hl,h₁.mp (le_of_not_gt hl)]

theorem rectLevel_safe_event {L x y z w a b c : ℝ}
    (hL : 4/7 < L) (hLD : L ≤ 5/8) (hcut : x+y+3*z ≤ L) :
    (rectThird x y z a b c < L ∧ L ≤ rectFourth x y z w a b c ∧
      x+y+3*z ≤ rectThird x y z a b c) ↔
    (¬LayerRect L x y z a b c ∧ FourthTest L x y z w a b c ∧
      (x+y+3*z ≤ 4/7 ∨ LayerRect (x+y+3*z) x y z a b c)) := by
  have h₃ : rectThird x y z a b c < L ↔ ¬ LayerRect L x y z a b c := by
    rw [← rectThird_level_iff hL hLD,not_le]
  have hsafe : x+y+3*z ≤ rectThird x y z a b c ↔
      x+y+3*z ≤ 4/7 ∨ LayerRect (x+y+3*z) x y z a b c := by
    by_cases h₀ : x+y+3*z ≤ 4/7
    · simp [h₀,h₀.trans (rectThird_spec x y z a b c).1.1]
    · simpa only [h₀,false_or] using (rectThird_level_iff (lt_of_not_ge h₀) (hcut.trans hLD)
        (x:=x) (y:=y) (z:=z) (a:=a) (b:=b) (c:=c))
  constructor
  · rintro ⟨hC,h₄,hs⟩
    exact ⟨h₃.mp hC,(rectFourth_level_iff hC hLD).mp h₄,hsafe.mp hs⟩
  · rintro ⟨hr,h₄,hs⟩
    have hC := h₃.mpr hr
    exact ⟨hC,(rectFourth_level_iff hC hLD).mpr h₄,hsafe.mpr hs⟩

theorem rectLevel_safe_failure_nested {L x y z a b c : ℝ} (hcut : x+y+3*z ≤ L)
    (hs : ¬ (x+y+3*z ≤ 4/7 ∨ LayerRect (x+y+3*z) x y z a b c)) :
    ¬ LayerRect L x y z a b c :=
  fun h => hs (Or.inr (h.lower hcut))

end

end Tri.LayerPolicy

end PartSieveLayerEvents

section PartSieveMeshLevelCake

open Finset BuchstabSwitching MeasureTheory
open scoped Classical

namespace Tri.LayerPolicy

noncomputable section

def meshLevelThird (N : ℕ) (x y z a b c : ℝ) : ℝ :=
  1/(N:ℝ)*(∫ L in (4/7:ℝ)..5/8, if LayerRect L x y z a b c then 0
    else thirdLevelKernel (x+y) z L)

def meshLevelFourth (N : ℕ) (x y z w a b c : ℝ) : ℝ :=
  1/(N:ℝ)*(∫ L in (4/7:ℝ)..5/8,
    if ¬LayerRect L x y z a b c ∧ FourthTest L x y z w a b c then
      fourthLevelKernel (x+y+z) w L else 0)

theorem meshLevelThird_eq {N k : ℕ} (hN : 0 < N) (hk : 0 < k) (x y a b c : ℝ) :
    let z := point N k
    1/(k:ℝ)*(f (5/8) (x+y+z) z - f ((rectPolicy a b c).third x y z) (x+y+z) z) =
      meshLevelThird N x y z a b c := by
  let z := point N k
  have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hkr : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hz : 0 < z := div_pos hkr hNr
  have hkz : (k:ℝ) = (N:ℝ)*z := by dsimp [z,point]; field_simp
  dsimp only
  rw [meshLevelThird,rectThird_loss_integral hz]
  change 1/(k:ℝ)*(buchstabf 2 ((5/8-(x+y+z))/z)/z -
      buchstabf 2 ((rectThird x y z a b c-(x+y+z))/z)/z) = _
  have h₀ : (5/8-(x+y+z))/z = (5/8-(x+y))/z-1 := by field_simp; ring
  have h₁ : (rectThird x y z a b c-(x+y+z))/z =
      (rectThird x y z a b c-(x+y))/z-1 := by field_simp; ring
  rw [h₀,h₁,hkz]
  field_simp [hNr.ne',hz.ne']

theorem meshLevelFourth_eq {N k s : ℕ} (hN : 0 < N) (hs : 0 < s) (hsk : s ≤ k)
    (x y a b c : ℝ) (hsafe : x+y+3*point N k ≤ (rectPolicy a b c).third x y (point N k)) :
    let z := point N k
    let w := point N s
    1/(s:ℝ)*(F ((rectPolicy a b c).third x y z) (x+y+z+w) w -
      F ((rectPolicy a b c).fourth x y z w) (x+y+z+w) w) =
      meshLevelFourth N x y z w a b c := by
  let z := point N k
  let w := point N s
  have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hs' : 0 < (s:ℝ) := Nat.cast_pos.mpr hs
  have hw : 0 < w := div_pos hs' hNr
  have hwz : w ≤ z := div_le_div_of_nonneg_right (Nat.cast_le.mpr hsk) hNr.le
  have hsw : (s:ℝ) = (N:ℝ)*w := by dsimp [w,point]; field_simp
  dsimp only
  rw [meshLevelFourth,rectFourth_gain_common_integral hw hsafe hwz]
  change 1/(s:ℝ)*(buchstabF 2 ((rectThird x y z a b c-(x+y+z+w))/w)/w -
      buchstabF 2 ((rectFourth x y z w a b c-(x+y+z+w))/w)/w) = _
  have h₀ : (rectThird x y z a b c-(x+y+z+w))/w =
      (rectThird x y z a b c-(x+y+z))/w-1 := by field_simp; ring
  have h₁ : (rectFourth x y z w a b c-(x+y+z+w))/w =
      (rectFourth x y z w a b c-(x+y+z))/w-1 := by field_simp; ring
  rw [h₀,h₁,hsw]
  field_simp [hNr.ne',hw.ne'] <;> rfl

theorem meshLevel_loss_eq {N lo k : ℕ} (hN : 0 < N) (hlo : 0 < lo) (hk : lo ≤ k)
    (x y a b c : ℝ) :
    let z := point N k
    1/(k:ℝ)*(rectPolicy a b c).gridLoss N lo x y z k =
      meshLevelThird N x y z a b c -
        1/(k:ℝ)*(if x+y+3*z+5/(N:ℝ) ≤ rectThird x y z a b c then
          ∑ s ∈ Ico lo k, meshLevelFourth N x y z (point N s) a b c else 0) := by
  let z := point N k
  dsimp only
  rw [gridLoss,mul_sub,meshLevelThird_eq hN (hlo.trans_le hk)]
  congr 1
  unfold gridSaving
  apply congrArg (fun t : ℝ => 1/(k:ℝ)*t)
  change (if x+y+3*z+5/(N:ℝ) ≤ rectThird x y z a b c then _ else 0) =
    (if x+y+3*z+5/(N:ℝ) ≤ rectThird x y z a b c then _ else 0)
  split_ifs with hsafe
  · apply sum_congr rfl
    intro s hs
    have hs' := mem_Ico.mp hs
    exact meshLevelFourth_eq hN (hlo.trans_le hs'.1) hs'.2.le x y a b c (by
      have hpos : 0 ≤ 5/(N:ℝ) := by positivity
      exact (le_add_of_nonneg_right hpos).trans hsafe)
  · rfl

end

end Tri.LayerPolicy

end PartSieveMeshLevelCake

section PartSieveLayerSlab

open MeasureTheory Set
open scoped ENNReal

namespace Tri

open scoped Classical

theorem layerSlab_measure (a b ε : ℝ) (ha : a ≠ 0) :
    volume {x : ℝ | |a*x+b| ≤ ε} = ENNReal.ofReal (2*ε/|a|) := by
  wlog ha' : 0 < a generalizing a b
  · have hn : 0 < -a := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt ha') ha)
    have hh := this (-a) (-b) (ne_of_gt hn) hn
    have he : {x : ℝ | |(-a)*x+(-b)| ≤ ε} = {x : ℝ | |a*x+b| ≤ ε} := by
      ext x
      have he' : (-a)*x+(-b) = -(a*x+b) := by ring
      simp only [mem_ofPred_eq, he', abs_neg]
    simpa only [he,abs_neg] using hh
  have he : {x : ℝ | |a*x+b| ≤ ε} = Icc ((-ε-b)/a) ((ε-b)/a) := by
    ext x
    simp only [mem_ofPred_eq,mem_Icc,abs_le,div_le_iff₀ ha',le_div_iff₀ ha']
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [he,Real.volume_Icc,abs_of_pos ha']
  congr 1
  rw [← sub_div]
  ring

theorem layerSlab_card (N lo hi : ℕ) (a b ε : ℝ)
    (hN : 0 < N) (ha : a ≠ 0) (hε : 0 ≤ ε) :
    (((Finset.Ico lo hi).filter (fun i : ℕ => |a*((i:ℝ)/N)+b| ≤ ε)).card:ℝ) ≤
      1+2*ε*(N:ℝ)/|a| := by
  classical
  let s : Finset ℕ := (Finset.Ico lo hi).filter (fun i : ℕ => |a*((i:ℝ)/N)+b| ≤ ε)
  change (s.card:ℝ) ≤ _
  by_cases hs : s.Nonempty
  · let l := s.min' hs
    let r := s.max' hs
    have hl : l ∈ s := Finset.min'_mem s hs
    have hr : r ∈ s := Finset.max'_mem s hs
    have hlr : l ≤ r := Finset.min'_le s r hr
    have hc : s.card ≤ r+1-l := by
      have hsub : s ⊆ Finset.Icc l r := by
        intro i hi'
        exact Finset.mem_Icc.mpr ⟨Finset.min'_le s i hi',Finset.le_max' s i hi'⟩
      simpa only [Nat.card_Icc] using Finset.card_le_card hsub
    have hlow := (Finset.mem_filter.mp hl).2
    have hhigh := (Finset.mem_filter.mp hr).2
    have hbnd := (abs_sub_le (a*((r:ℝ)/N)+b) 0 (a*((l:ℝ)/N)+b)).trans
      (add_le_add (by simpa only [sub_zero] using hhigh)
        (by simpa only [zero_sub,abs_neg] using hlow))
    have hdelta : (a*((r:ℝ)/N)+b)-(a*((l:ℝ)/N)+b) = a*((r:ℝ)-(l:ℝ))/N := by
      ring
    have hlr' : (l:ℝ) ≤ (r:ℝ) := by exact_mod_cast hlr
    rw [hdelta,abs_div,abs_mul,abs_of_nonneg (sub_nonneg.mpr hlr'),
      abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)] at hbnd
    have hN₀ : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
    have habs : 0 < |a| := abs_pos.mpr ha
    have hdiff : (r:ℝ)-(l:ℝ) ≤ 2*ε*(N:ℝ)/|a| :=
      (le_div_iff₀ habs).mpr (by
        have hh := (div_le_iff₀ hN₀).mp hbnd
        linarith only [hh])
    have hcc := (show (s.card:ℝ) ≤ (r+1-l:ℕ) by exact_mod_cast hc)
    rw [Nat.cast_sub (by omega),Nat.cast_add,Nat.cast_one] at hcc
    linarith only [hcc,hdiff]
  · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    rw [he,Finset.card_empty,Nat.cast_zero]
    positivity

theorem layerSlab_prod_measure {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {B : Set α} (hB : MeasurableSet B) {b : α → ℝ}
    (hb : Measurable b) (a ε : ℝ) (ha : a ≠ 0) :
    (μ.prod volume) {p : α × ℝ | p.1 ∈ B ∧ |a*p.2+b p.1| ≤ ε} =
      ENNReal.ofReal (2*ε/|a|)*μ B := by
  let S := {p : α × ℝ | p.1 ∈ B ∧ |a*p.2+b p.1| ≤ ε}
  have hs : MeasurableSet S := by
    change MeasurableSet ((Prod.fst ⁻¹' B) ∩ {p : α × ℝ | |a*p.2+b p.1| ≤ ε})
    exact (measurable_fst hB).inter
      (measurableSet_le (((measurable_const.mul measurable_snd).add
        (hb.comp measurable_fst)).abs) measurable_const)
  change μ.prod volume S = _
  rw [Measure.prod_apply hs,← lintegral_indicator_const hB]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx]
    have hpre : Prod.mk x ⁻¹' S = {y : ℝ | |a*y+b x| ≤ ε} := by
      ext y
      change (x ∈ B ∧ |a*y+b x| ≤ ε) ↔ _
      simp [hx]
    rw [hpre,layerSlab_measure a (b x) ε ha]
  · rw [Set.indicator_of_notMem hx]
    have hpre : Prod.mk x ⁻¹' S = ∅ := by
      ext y
      change (x ∈ B ∧ |a*y+b x| ≤ ε) ↔ y ∈ (∅ : Set ℝ)
      simp [hx]
    rw [hpre,measure_empty]

end Tri

end PartSieveLayerSlab

section PartSieveLayerMeshIntegral

open MeasureTheory Set Finset intervalIntegral
open scoped Classical

namespace Tri.LayerPolicy

noncomputable section

def meshRound (N : ℕ) (x : ℝ) : ℝ := point N ⌊x*(N:ℝ)⌋₊

theorem meshRound_bounds {N : ℕ} {x : ℝ} (hN : 0 < N) (hx : 0 ≤ x) :
    meshRound N x ≤ x ∧ x-meshRound N x < 1/(N:ℝ) := by
  have h : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hxN : 0 ≤ x*(N:ℝ) := mul_nonneg hx h.le
  change (⌊x*(N:ℝ)⌋₊:ℝ)/(N:ℝ) ≤ x ∧ x-(⌊x*(N:ℝ)⌋₊:ℝ)/(N:ℝ) < 1/(N:ℝ)
  constructor
  · exact (div_le_iff₀ h).mpr (Nat.floor_le hxN)
  · rw [sub_lt_iff_lt_add,← add_div,lt_div_iff₀ h]
    simpa only [add_comm] using Nat.lt_floor_add_one (x*(N:ℝ))

theorem meshRound_cell {N i : ℕ} {x : ℝ} (hN : 0 < N)
    (hx : x ∈ Ico (point N i) (point N (i+1))) : meshRound N x = point N i := by
  have h : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hx₀ : 0 ≤ x := (show 0 ≤ point N i by unfold point; positivity).trans hx.1
  have hlo : (i:ℝ) ≤ x*(N:ℝ) := (div_le_iff₀ h).mp hx.1
  have hhi : x*(N:ℝ) < (i:ℝ)+1 := by
    have hh := (lt_div_iff₀ h).mp hx.2
    exact_mod_cast hh
  rw [meshRound,(Nat.floor_eq_iff (mul_nonneg hx₀ h.le)).mpr ⟨hlo,hhi⟩]

theorem meshRound_integral (N lo hi : ℕ) (hN : 0 < N) (hlo : lo ≤ hi) (f : ℝ → ℝ) :
    (∫ x in point N lo..point N hi, f (meshRound N x)) =
      ∑ i ∈ Finset.Ico lo hi, f (point N i)/(N:ℝ) := by
  have h : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hmono (i : ℕ) : point N i ≤ point N (i+1) :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) h.le
  have hEq (i : ℕ) : EqOn (fun x => f (meshRound N x)) (fun _ => f (point N i))
      (uIoo (point N i) (point N (i+1))) := by
    rw [uIoo_of_le (hmono i)]
    intro x hx
    simp only [meshRound_cell hN (show x ∈ Ico (point N i) (point N (i+1)) from
      ⟨hx.1.le,hx.2⟩)]
  have hInt (i : ℕ) (_ : i ∈ Set.Ico lo hi) :
      IntervalIntegrable (fun x => f (meshRound N x)) volume (point N i) (point N (i+1)) :=
    (intervalIntegrable_congr_uIoo (hEq i)).mpr intervalIntegrable_const
  rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico hlo hInt]
  apply Finset.sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_congr_uIoo (hEq i),intervalIntegral.integral_const,smul_eq_mul]
  have he : point N (i+1)-point N i = 1/(N:ℝ) := by
    unfold point
    rw [Nat.cast_add,Nat.cast_one,← sub_div,add_sub_cancel_left]
  rw [he]
  ring

theorem meshRound_integral_three {N lo hi : ℕ} (hN : 0 < N) (hlo : lo ≤ hi)
    (f : ℝ → ℝ → ℝ → ℝ) :
    (∫ x in point N lo..point N hi, ∫ y in point N lo..point N hi,
      ∫ z in point N lo..point N hi, f (meshRound N x) (meshRound N y) (meshRound N z)) =
      ∑ i ∈ Finset.Ico lo hi, (∑ j ∈ Finset.Ico lo hi,
        (∑ k ∈ Finset.Ico lo hi, f (point N i) (point N j) (point N k)/(N:ℝ))/(N:ℝ))/(N:ℝ) := by
  rw [meshRound_integral N lo hi hN hlo (fun x =>
    ∫ y in point N lo..point N hi, ∫ z in point N lo..point N hi,
      f x (meshRound N y) (meshRound N z))]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  rw [meshRound_integral N lo hi hN hlo (fun y => ∫ z in point N lo..point N hi,
    f (point N i) y (meshRound N z))]
  apply Finset.sum_congr rfl
  intro j _
  rw [meshRound_integral N lo hi hN hlo (f (point N i) (point N j))]

theorem meshRound_integral_four {N lo hi : ℕ} (hN : 0 < N) (hlo : lo ≤ hi)
    (f : ℝ → ℝ → ℝ → ℝ → ℝ) :
    (∫ x in point N lo..point N hi, ∫ y in point N lo..point N hi,
      ∫ z in point N lo..point N hi, ∫ w in point N lo..point N hi,
        f (meshRound N x) (meshRound N y) (meshRound N z) (meshRound N w)) =
      ∑ i ∈ Finset.Ico lo hi, (∑ j ∈ Finset.Ico lo hi,
        (∑ k ∈ Finset.Ico lo hi, (∑ h ∈ Finset.Ico lo hi,
          f (point N i) (point N j) (point N k) (point N h)/(N:ℝ))/(N:ℝ))/(N:ℝ))/(N:ℝ) := by
  rw [meshRound_integral N lo hi hN hlo (fun x =>
    ∫ y in point N lo..point N hi, ∫ z in point N lo..point N hi,
      ∫ w in point N lo..point N hi, f x (meshRound N y) (meshRound N z) (meshRound N w))]
  apply Finset.sum_congr rfl
  intro i _
  rw [meshRound_integral_three hN hlo (f (point N i))]

theorem meshLayer_sign_stable {x y e : ℝ} (hxy : |x-y| ≤ e) (hx : e < |x|) :
    (x ≤ 0) ↔ (y ≤ 0) := by
  have hb := abs_le.mp hxy
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h] at hx
    constructor <;> intro hu <;> linarith
  · rw [abs_of_neg (lt_of_not_ge h)] at hx
    constructor <;> intro hu <;> linarith

theorem meshLayer_integral_error {α : Type*} [MeasurableSpace α]
    {M : Measure α} [IsFiniteMeasure M] {f g : α → ℝ}
    (hf : Integrable f M) (hg : Integrable g M)
    {B : Set α} (hB : MeasurableSet B) {e A : ℝ}
    (herr : ∀ᵐ x ∂M, |f x-g x| ≤ e+B.indicator (fun _ => A) x) :
    |(∫ x, f x ∂M)-(∫ x, g x ∂M)| ≤ M.real univ*e+M.real B*A := by
  have hInt : Integrable (fun x => e+B.indicator (fun _ => A) x) M :=
    (integrable_const _).add ((integrable_const _).indicator hB)
  calc
    _ = |∫ x, f x-g x ∂M| := by rw [integral_sub hf hg]
    _ ≤ ∫ x, |f x-g x| ∂M := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=M) (fun x => f x-g x)
    _ ≤ ∫ x, e+B.indicator (fun _ => A) x ∂M :=
      integral_mono_ae ((hf.sub hg).abs) hInt herr
    _ = _ := by
      rw [integral_add (integrable_const _) ((integrable_const _).indicator hB),
        MeasureTheory.integral_const,MeasureTheory.integral_indicator hB,setIntegral_const,smul_eq_mul,smul_eq_mul]

end

end Tri.LayerPolicy

end PartSieveLayerMeshIntegral

section PartSieveLayerContinuous

open MeasureTheory Set BuchstabSwitching
open scoped Classical

namespace Tri.LayerPolicy

noncomputable section

def continuousThirdDensity (a b c L x y z : ℝ) : ℝ :=
  if z ≤ y ∧ y ≤ x ∧ ¬ LayerRect L x y z a b c then
    thirdLevelKernel (x+y) z L/(x*y)
  else 0

def continuousFourthDensity (a b c L x y z w : ℝ) : ℝ :=
  if w ≤ z ∧ z ≤ y ∧ y ≤ x ∧ x+y+3*z ≤ L ∧
    (x+y+3*z ≤ 4/7 ∨ LayerRect (x+y+3*z) x y z a b c) ∧
      ¬ LayerRect L x y z a b c ∧ FourthTest L x y z w a b c then
    fourthLevelKernel (x+y+z) w L/(x*y*z)
  else 0

def continuousThird (cut a b c : ℝ) : ℝ :=
  ∫ x in cut..(5/24:ℝ), ∫ y in cut..(5/24:ℝ), ∫ z in cut..(5/24:ℝ),
    ∫ L in (4/7:ℝ)..5/8, continuousThirdDensity a b c L x y z

def continuousFourth (cut a b c : ℝ) : ℝ :=
  ∫ x in cut..(5/24:ℝ), ∫ y in cut..(5/24:ℝ), ∫ z in cut..(5/24:ℝ),
    ∫ w in cut..(5/24:ℝ), ∫ L in (4/7:ℝ)..5/8, continuousFourthDensity a b c L x y z w

def continuousSurcharge (cut a b c : ℝ) : ℝ :=
  continuousThird cut a b c-continuousFourth cut a b c

private theorem fourthLevelKernel_nonneg' {P w L : ℝ} (hw : 0 < w) (hL : P+2*w ≤ L) :
    0 ≤ fourthLevelKernel P w L := by
  let s := (L-P)/w-1
  have hs : 1 ≤ s := by
    have hh := (le_div_iff₀ hw).mpr (show 2*w ≤ L-P by linarith)
    dsimp [s]
    linarith
  have hs₀ : 0 < s := by linarith
  have hf : buchstabf 2 (s-1) ≤ buchstabF 2 s := by
    by_cases h : 0 < s-1
    · exact (buchstabf_monotoneOn (c:=2) (by norm_num) h hs₀ (sub_le_self _ zero_le_one)).trans
        (buchstabf_lt_buchstabF (by norm_num) hs₀).le
    · rw [buchstabf_le_two 2 (by linarith)]
      exact (buchstabF_pos (by norm_num) hs₀).le
  exact div_nonneg (sub_nonneg.mpr hf) (by positivity)

theorem continuousThirdDensity_bounds {a b c L x y z h : ℝ}
    (hh : 0 < h) (hx : h ≤ x) (hy : h ≤ y) (hz : h ≤ z) :
    0 ≤ continuousThirdDensity a b c L x y z ∧
      continuousThirdDensity a b c L x y z ≤ 2/h^5 := by
  unfold continuousThirdDensity
  split_ifs
  · have hz₀ : 0 < z := hh.trans_le hz
    have hxy : 0 < x*y := mul_pos (hh.trans_le hx) (hh.trans_le hy)
    refine ⟨div_nonneg (thirdLevelKernel_nonneg hz₀) hxy.le,?_⟩
    unfold thirdLevelKernel
    split_ifs with hL
    · let s := (L-(x+y))/z-1
      have hs : 2 ≤ s := by
        have h := (le_div_iff₀ hz₀).mpr (show 3*z ≤ L-(x+y) by linarith)
        dsimp [s]
        linarith
      have hs₀ : 0 < s := by linarith
      have hf := (le_abs_self _).trans (profile_F_bound (show 1 ≤ s-1 by linarith))
      have hm : marginalSlope s ≤ 2 := by
        rw [marginalSlope]
        apply (div_le_iff₀ hs₀).mpr
        linarith [buchstabf_nonneg (by norm_num : (0:ℝ) ≤ 2) s]
      have hhxy : h*h ≤ x*y := mul_le_mul hx hy hh.le (hh.trans_le hx).le
      have hden : h^5 ≤ z^3*(x*y) := by
        rw [show h^5=h^3*(h*h) by ring]
        exact mul_le_mul (pow_le_pow_left₀ hh.le hz _) hhxy (by positivity) (by positivity)
      change marginalSlope s/z^3/(x*y) ≤ 2/h^5
      rw [div_div]
      exact div_le_div₀ (by norm_num) hm (by positivity) hden
    · simp only [zero_div]
      positivity
  · exact ⟨le_rfl,by positivity⟩

theorem continuousFourthDensity_bounds {a b c L x y z w h : ℝ}
    (hh : 0 < h) (hx : h ≤ x) (hy : h ≤ y) (hz : h ≤ z) (hw : h ≤ w) :
    0 ≤ continuousFourthDensity a b c L x y z w ∧
      continuousFourthDensity a b c L x y z w ≤ 2/h^6 := by
  unfold continuousFourthDensity
  split_ifs with hg
  · obtain ⟨hwz,hzy,hyx,hL,_⟩ := hg
    have hw₀ : 0 < w := hh.trans_le hw
    have hL' : x+y+z+2*w ≤ L := by linarith
    have hxyz : 0 < x*y*z := mul_pos (mul_pos (hh.trans_le hx) (hh.trans_le hy)) (hh.trans_le hz)
    refine ⟨div_nonneg (fourthLevelKernel_nonneg' hw₀ hL') hxyz.le,?_⟩
    let s := (L-(x+y+z))/w-1
    have hs : 1 ≤ s := by
      have h := (le_div_iff₀ hw₀).mpr (show 2*w ≤ L-(x+y+z) by linarith)
      dsimp [s]
      linarith
    have hf := (le_abs_self _).trans (profile_F_bound hs)
    have hnum : buchstabF 2 s-buchstabf 2 (s-1) ≤ 2 := by
      linarith [buchstabf_nonneg (by norm_num : (0:ℝ) ≤ 2) (s-1)]
    have hx₀ := hh.trans_le hx
    have hy₀ := hh.trans_le hy
    have hs₀ := zero_lt_one.trans_le hs
    have hxyz' : h*h*h ≤ x*y*z :=
      mul_le_mul (mul_le_mul hx hy hh.le hx₀.le) hz hh.le (mul_nonneg hx₀.le hy₀.le)
    have hww : h^3 ≤ s*w^3 := by
      simpa only [one_mul] using
        mul_le_mul hs (pow_le_pow_left₀ hh.le hw 3) (by positivity) (by linarith)
    have hden : h^6 ≤ (s*w^3)*(x*y*z) := by
      rw [show h^6=h^3*(h*h*h) by ring]
      exact mul_le_mul hww hxyz' (by positivity) (mul_nonneg hs₀.le (pow_nonneg hw₀.le _))
    change (buchstabF 2 s-buchstabf 2 (s-1))/(s*w^3)/(x*y*z) ≤ 2/h^6
    rw [div_div]
    exact div_le_div₀ (by norm_num) hnum (by positivity) hden
  · exact ⟨le_rfl,by positivity⟩

end

end Tri.LayerPolicy

end PartSieveLayerContinuous

section PartSieveChangeRaw

open Set MeasureTheory

namespace Tri.LayerPolicy

noncomputable section

/-- Density after changing the level L to 5/8-k, the first two exponents
to their sum p and half-difference d, and the third exponent to u*(L-p). -/
def continuousRaw (a b c k p d u : ℝ) : ℝ :=
  let L := 5/8-k
  let x := p/2+d
  let y := p/2-d
  let z := u*(L-p)
  if 1/1000 ≤ z ∧ z ≤ y ∧ x ≤ 5/24 then
    (L-p) * (continuousThirdDensity a b c L x y z -
      ∫ w in Icc (1/1000:ℝ) (5/24), continuousFourthDensity a b c L x y z w)
  else 0

end
end Tri.LayerPolicy

end PartSieveChangeRaw

section PartSieveChangeMeasurable

open MeasureTheory Set BuchstabSwitching
open scoped Classical

namespace Tri.LayerPolicy

private theorem measurable_zero_extension {f : ℝ → ℝ} (h : ContinuousOn f (Ioi 0))
    (hz : ∀ s ≤ 0, f s = 0) : Measurable f := by
  have e : f = (Ioi (0:ℝ)).piecewise f (fun _ => 0) := by
    ext s
    rcases lt_or_ge 0 s with hs|hs
    · simp [piecewise,hs]
    · simp [piecewise,not_lt.mpr hs,hz s hs]
  rw [e]
  exact h.measurable_piecewise continuousOn_const measurableSet_Ioi

theorem change_measurable_F : Measurable (buchstabF 2) :=
  measurable_zero_extension (buchstabF_continuousOn 2) (fun _ h => buchstabF_le_zero _ h)

theorem change_measurable_f : Measurable (buchstabf 2) :=
  measurable_zero_extension (buchstabf_continuousOn 2) (fun _ h =>
    buchstabf_le_two _ (h.trans (by norm_num)))

variable {Ω : Type*} [MeasurableSpace Ω] {L x y z w : Ω → ℝ}

theorem thirdLevelKernel_measurable (hL : Measurable L) (hx : Measurable x) (hz : Measurable z) :
    Measurable (fun i => thirdLevelKernel (x i) (z i) (L i)) := by
  unfold thirdLevelKernel marginalSlope
  refine Measurable.ite (measurableSet_le (by fun_prop) hL) ?_ measurable_const
  have hf := change_measurable_f
  have hF := change_measurable_F
  fun_prop

theorem fourthLevelKernel_measurable (hL : Measurable L) (hx : Measurable x) (hw : Measurable w) :
    Measurable (fun i => fourthLevelKernel (x i) (w i) (L i)) := by
  unfold fourthLevelKernel
  have hf := change_measurable_f
  have hF := change_measurable_F
  fun_prop

theorem continuousThirdDensity_measurable (a b c : ℝ)
    (hL : Measurable L) (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) :
    Measurable (fun i => continuousThirdDensity a b c (L i) (x i) (y i) (z i)) := by
  unfold continuousThirdDensity
  refine Measurable.ite ?_ ((thirdLevelKernel_measurable hL (hx.add hy) hz).div (hx.mul hy))
    measurable_const
  exact (measurableSet_le hz hy).inter ((measurableSet_le hy hx).inter
    (layerRect_measurableSet hL hx hy hz measurable_const measurable_const measurable_const).compl)

theorem continuousFourthDensity_measurable (a b c : ℝ)
    (hL : Measurable L) (hx : Measurable x) (hy : Measurable y) (hz : Measurable z)
    (hw : Measurable w) :
    Measurable (fun i => continuousFourthDensity a b c (L i) (x i) (y i) (z i) (w i)) := by
  unfold continuousFourthDensity
  refine Measurable.ite ?_ ((fourthLevelKernel_measurable hL ((hx.add hy).add hz) hw).div
    ((hx.mul hy).mul hz)) measurable_const
  have ht : Measurable (fun i => x i+y i+3*z i) := by fun_prop
  exact (measurableSet_le hw hz).inter ((measurableSet_le hz hy).inter
    ((measurableSet_le hy hx).inter ((measurableSet_le ht hL).inter
    (((measurableSet_le ht measurable_const).union
      (layerRect_measurableSet ht hx hy hz measurable_const measurable_const measurable_const)).inter
    ((layerRect_measurableSet hL hx hy hz measurable_const measurable_const measurable_const).compl.inter
      (fourthTest_measurableSet hL hx hy hz hw measurable_const measurable_const measurable_const))))))

theorem change_measurable_integral {f : Ω → ℝ → ℝ} {s : Set ℝ}
    (h : Measurable (fun z : Ω × ℝ => f z.1 z.2)) :
    Measurable (fun i => ∫ t in s, f i t) :=
  (StronglyMeasurable.integral_prod_right (f:=f) h.stronglyMeasurable).measurable

theorem continuousRaw_measurable (a b c : ℝ) :
    Measurable (fun z : ℝ × ℝ × ℝ × ℝ => continuousRaw a b c z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  let L := fun z : ℝ × ℝ × ℝ × ℝ => 5/8-z.1
  let g := fun z : ℝ × ℝ × ℝ × ℝ => L z-z.2.1
  let X := fun z : ℝ × ℝ × ℝ × ℝ => z.2.1/2+z.2.2.1
  let Y := fun z : ℝ × ℝ × ℝ × ℝ => z.2.1/2-z.2.2.1
  let Z := fun z : ℝ × ℝ × ℝ × ℝ => z.2.2.2*g z
  have hL : Measurable L := by unfold L; fun_prop
  have hg : Measurable g := by unfold g; fun_prop
  have hX : Measurable X := by unfold X; fun_prop
  have hY : Measurable Y := by unfold Y; fun_prop
  have hZ : Measurable Z := by unfold Z; fun_prop
  have hm : MeasurableSet {z | 1/1000 ≤ Z z ∧ Z z ≤ Y z ∧ X z ≤ 5/24} :=
    (measurableSet_le measurable_const hZ).inter
      ((measurableSet_le hZ hY).inter (measurableSet_le hX measurable_const))
  have hf : Measurable (fun z => ∫ w in Icc (1/1000:ℝ) (5/24),
      continuousFourthDensity a b c (L z) (X z) (Y z) (Z z) w) :=
    change_measurable_integral (continuousFourthDensity_measurable a b c (hL.comp measurable_fst)
      (hX.comp measurable_fst) (hY.comp measurable_fst) (hZ.comp measurable_fst) measurable_snd)
  exact Measurable.ite hm (hg.mul ((continuousThirdDensity_measurable a b c hL hX hY hZ).sub hf))
    measurable_const

end Tri.LayerPolicy

end PartSieveChangeMeasurable
