import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.MonomialPhase
import Conjectures.Cuts.Task31e1f893f221331ee19710f3

namespace RivatSargos2001

/-- Exact amplitude of the stationary phase term in Section 7, as a product of
    a constant depending on γ, the frequency difference u and the dual mode v. -/
theorem stationary_amplitude {γ u v : ℝ} (hg : 0 < γ) (hg' : γ < 1) (hu : 0 < u) (hv : 0 < v) :
    1 / Real.sqrt (monomialCurvature γ u (monomialStation γ u (-v))) =
      (γ^((2-γ)/(2*(1-γ))) / Real.sqrt (γ*(1-γ))) *
      u^(1/(2*(1-γ))) * v^((γ-2)/(2*(1-γ))) := by
  have hsub : 0 < 1-γ := sub_pos.mpr hg'
  have hden : γ-1 ≠ 0 := by linarith
  have hden' := hsub.ne'
  unfold monomialCurvature monomialStation
  rw [neg_neg]
  apply Real.log_injOn_pos
  · apply Set.mem_Ioi.mpr; positivity
  · apply Set.mem_Ioi.mpr; positivity
  repeat' first
    | rw [Real.log_div (by positivity) (by positivity)]
    | rw [Real.log_mul (by positivity) (by positivity)]
    | rw [Real.log_sqrt (by positivity)]
    | rw [Real.log_rpow (by positivity)]
    | rw [Real.log_one]
  field_simp
  ring

/-- Exact curvature error after specializing the B transform at scale M. -/
theorem curvature_error_eq {γ u M : ℝ} (hg : 0 < γ) (hg' : γ < 1)
    (hu : 0 < u) (hM : 0 < M) :
    1 / Real.sqrt (monomialCurvature γ u M / 4) =
      (2 / Real.sqrt (γ*(1-γ))) * M^(1-γ/2) / Real.sqrt u := by
  have hsub := sub_pos.mpr hg'
  unfold monomialCurvature
  rw [Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by norm_num]
  rw [one_div_div]
  conv_lhs => rw [show u*γ*(1-γ)*M^(γ-2) = (γ*(1-γ))*u*M^(γ-2) by ring]
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (M^(γ-2)),
    ← Real.rpow_mul hM.le, show (γ-2)*(1/(2:ℝ)) = -(1-γ/2) by ring, Real.rpow_neg hM.le]
  field_simp

end RivatSargos2001

namespace RivatSargos2001

open Finset
open LeanLab.BakerHarmanPintz1997.PortedVanDerCorput (eK eK_neg)
open scoped ComplexConjugate

noncomputable section

def transformConstant : ℝ := 60 + 4*(4:ℝ)^2 + (1+4)*PSScratch.BProcess.C_sp 4 8 24 96

def stationaryModes (γ u a b : ℝ) : Finset ℤ :=
  Ioo ⌊monomialSlope γ u a⌋ ⌈monomialSlope γ u b⌉

/-- The B transformation on an arbitrary subinterval of a dyadic block. The modes
    are negative because the convex phase is the negative of the power phase. -/
theorem monomial_transform_neg {γ u M a b : ℝ} (hg : 0 < γ) (hg' : γ < 1) (hu : 0 < u)
    (hM : 1 ≤ M) (ha : M ≤ a) (hb : b ≤ 2*M) (hab : a+1 ≤ b) :
    ‖(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, eK (-u*(n : ℝ)^γ)) -
      eK (1/8) * ∑ ν ∈ stationaryModes γ u a b,
        eK (-(1-γ)*u*(monomialStation γ u ν)^γ) /
        (Real.sqrt (monomialCurvature γ u (monomialStation γ u ν)) : ℂ)‖ ≤
      transformConstant * (1 / Real.sqrt (monomialCurvature γ u M / 4) +
        Real.log (2 + (monomialSlope γ u b - monomialSlope γ u a)) + 1) := by
  have hM0 : 0 < M := by linarith
  have ha0 : 0 < a := hM0.trans_le ha
  have hb0 : 0 < b := by linarith
  have hx (t : ℝ) (ht : t ∈ Set.Ioo (a/2) (2*b)) : 0 < t := by linarith only [ha0, ht.1]
  have hsub (t : ℝ) (ht : t ∈ Set.Icc a b) : t ∈ Set.Icc M (2*M) :=
    ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hd (t : ℝ) (ht : t ∈ Set.Ioo (a/2) (2*b)) :=
    monomial_derivatives (hx t ht) γ u
  have he (t : ℝ) (ht : t ∈ Set.Icc a b) := higher_monomial_bounds hg hg' hu hM0 (hsub t ht)
  have hpos : 0 < monomialCurvature γ u M / 4 := by unfold monomialCurvature; positivity
  have h := PSScratch.BProcessReal.vdC_B_process_real (f := fun t : ℝ => -u*t^γ)
    (f1 := monomialSlope γ u) (f2 := monomialCurvature γ u) (f3 := monomialThird γ u)
    (f4 := monomialFourth γ u) (f5 := monomialFifth γ u)
    (a_ext := a/2) (b_ext := 2*b) ha0.le hab (by linarith) (by linarith) hM
    (by linarith) hpos (by norm_num : (1 : ℝ) ≤ 4)
    (by norm_num : (0 : ℝ) ≤ 8) (by norm_num : (0 : ℝ) ≤ 24) (by norm_num : (0 : ℝ) ≤ 96)
    (fun t ht => (hd t ht).1) (fun t ht => (hd t ht).2.1)
    (fun t ht => (hd t ht).2.2.1) (fun t ht => (hd t ht).2.2.2.1)
    (fun t ht => (hd t ht).2.2.2.2)
    (fun t ht => continuousWithinAt_const.mul
      (Real.continuousAt_rpow_const t (γ-5) (Or.inl (hx t ht).ne')).continuousWithinAt)
    (fun t ht => curvature_bounds hg hg' hu hM0 (hsub t ht)) (fun t ht => (he t ht).1)
    (fun t ht => (he t ht).2.1) (fun t ht => (he t ht).2.2)
    (fun ν => monomialStation γ u ν) (fun _ hν => station_between hg hg' hu ha0 hb0 hν)
  have hphase (ν : ℤ) (hν : ν ∈ stationaryModes γ u a b) :
      -u*(monomialStation γ u ν)^γ - (ν : ℝ)*monomialStation γ u ν =
        -(1-γ)*u*(monomialStation γ u ν)^γ := by
    have hst := station_between hg hg' hu ha0 hb0 hν
    exact stationary_phase_eq (ha0.trans hst.1.1) hst.2
  have hsum : (∑ ν ∈ stationaryModes γ u a b,
      eK (-u * (monomialStation γ u ν)^γ - (ν : ℝ) * monomialStation γ u ν) /
        (Real.sqrt (monomialCurvature γ u (monomialStation γ u ν)) : ℂ)) =
      ∑ ν ∈ stationaryModes γ u a b,
        eK (-(1-γ)*u*(monomialStation γ u ν)^γ) /
          (Real.sqrt (monomialCurvature γ u (monomialStation γ u ν)) : ℂ) := by
    apply sum_congr rfl
    intro ν hν
    rw [hphase ν hν]
  rw [← hsum]
  exact h

/-- Returning to the positive phase gives the stationary factor e(-1/8).
    Taking the conjugate leaves the error constant unchanged. -/
theorem monomial_transform {γ u M a b : ℝ} (hg : 0 < γ) (hg' : γ < 1) (hu : 0 < u)
    (hM : 1 ≤ M) (ha : M ≤ a) (hb : b ≤ 2*M) (hab : a+1 ≤ b) :
    ‖(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, eK (u*(n : ℝ)^γ)) -
      eK (-(1/8)) * ∑ ν ∈ stationaryModes γ u a b,
        eK ((1-γ)*u*(monomialStation γ u ν)^γ) /
        (Real.sqrt (monomialCurvature γ u (monomialStation γ u ν)) : ℂ)‖ ≤
      transformConstant * (1 / Real.sqrt (monomialCurvature γ u M / 4) +
        Real.log (2 + (monomialSlope γ u b - monomialSlope γ u a)) + 1) := by
  have h := monomial_transform_neg hg hg' hu hM ha hb hab
  rw [← Complex.norm_conj] at h
  simpa only [map_sub, map_sum, map_mul, map_div₀, ← eK_neg, Complex.conj_ofReal,
    neg_mul, neg_neg] using h

/-- The fully evaluated B transform on positive u. Set v=-ν in its dual sum.
    The normalized monomial in this expression is the phase used in the row estimates. -/
theorem monomial_transform_closed {γ u M a b : ℝ} (hg : 0 < γ) (hg' : γ < 1) (hu : 0 < u)
    (hM : 1 ≤ M) (ha : M ≤ a) (hb : b ≤ 2*M) (hab : a+1 ≤ b) :
    ‖(∑ n ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, eK (u*(n : ℝ)^γ)) -
      eK (-(1/8)) * ∑ ν ∈ stationaryModes γ u a b,
        (((γ^((2-γ)/(2*(1-γ))) / Real.sqrt (γ*(1-γ))) *
          u^(1/(2*(1-γ))) * (-(ν : ℝ))^((γ-2)/(2*(1-γ))) : ℝ) : ℂ) *
        eK (((1-γ)*γ^(γ/(1-γ))) * u^(1/(1-γ)) * (-(ν : ℝ))^(-γ/(1-γ)))‖ ≤
      transformConstant * ((2 / Real.sqrt (γ*(1-γ))) * M^(1-γ/2) / Real.sqrt u +
        Real.log (2 + u*M^(γ-1)) + 1) := by
  have hM0 : 0 < M := by linarith
  have hb0 : 0 < b := by linarith
  have he (ν : ℤ) (hν : ν ∈ stationaryModes γ u a b) : 0 < -(ν : ℝ) := by
    have hh := Int.lt_ceil.mp (Finset.mem_Ioo.mp hν).2
    have hneg : monomialSlope γ u b < 0 := by
      unfold monomialSlope
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hu) hg)
        (Real.rpow_pos_of_pos hb0 _)
    exact neg_pos.mpr (hh.trans hneg)
  have eqsum : (∑ ν ∈ stationaryModes γ u a b,
        eK ((1-γ)*u*(monomialStation γ u ν)^γ) /
        (Real.sqrt (monomialCurvature γ u (monomialStation γ u ν)) : ℂ)) =
      ∑ ν ∈ stationaryModes γ u a b,
        (((γ^((2-γ)/(2*(1-γ))) / Real.sqrt (γ*(1-γ))) *
          u^(1/(2*(1-γ))) * (-(ν : ℝ))^((γ-2)/(2*(1-γ))) : ℝ) : ℂ) *
        eK (((1-γ)*γ^(γ/(1-γ))) * u^(1/(1-γ)) * (-(ν : ℝ))^(-γ/(1-γ))) := by
    apply sum_congr rfl
    intro ν hν
    have hp := monomial_dual_phase hg hg' hu (he ν hν)
    have hw := stationary_amplitude hg hg' hu (he ν hν)
    simp only [neg_neg] at hp hw
    rw [hp, ← hw, Complex.ofReal_div, Complex.ofReal_one]
    ring
  have h := monomial_transform hg hg' hu hM ha hb hab
  rw [eqsum, curvature_error_eq hg hg' hu hM0] at h
  apply h.trans
  have hC : 0 ≤ transformConstant := by
    unfold transformConstant
    have hh := PSScratch.BProcess.C_sp_nonneg (A2 := 4) (A3 := 8) (A4 := 24) (A5 := 96)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith only [hh]
  apply mul_le_mul_of_nonneg_left _ hC
  have hs := monomial_slope_span hg hg' hu hM0 ha hb0
  have hm := (monomialSlope_strict hg hg' hu).monotoneOn
    (show a ∈ Set.Ioi 0 from hM0.trans_le ha) (show b ∈ Set.Ioi 0 from hb0) (by linarith : a ≤ b)
  have hlog : Real.log (2 + (monomialSlope γ u b - monomialSlope γ u a)) ≤
      Real.log (2 + u * M ^ (γ - 1)) :=
    Real.log_le_log (by linarith only [hm]) (add_le_add_right hs 2)
  exact add_le_add_left (add_le_add_right hlog _) 1

end

end RivatSargos2001
