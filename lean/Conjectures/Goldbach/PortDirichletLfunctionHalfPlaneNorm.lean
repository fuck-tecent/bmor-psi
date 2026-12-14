import Mathlib

open MeasureTheory Filter Asymptotics
open scoped Topology

private lemma partialBound192 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hc : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)‖ ≤ (q : ℝ) := by
  have hq := NeZero.pos q
  have hfull : ∑ k ∈ Finset.range q, χ (k : ZMod q) = 0 := by
    cases q with
    | zero => omega
    | succ r =>
      rw [← Fin.sum_univ_eq_sum_range]
      convert χ.sum_eq_zero_of_ne_one hc using 1
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have hr (m : ℕ) : ‖∑ k ∈ Finset.range m, χ (k : ZMod q)‖ + 1 ≤ (q : ℝ) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hm : m < q
      · have hb : ‖∑ k ∈ Finset.range m, χ (k : ZMod q)‖ ≤ (m : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          simpa using (Finset.sum_le_sum (s := Finset.range m)
            (fun k _ => χ.norm_le_one (k : ZMod q)))
        exact (add_le_add_left hb 1).trans (by exact_mod_cast hm)
      · conv_lhs =>
          rw [show m = q + (m-q) by omega, Finset.sum_range_add, hfull, zero_add]
        simpa only [Nat.cast_add, ZMod.natCast_self, zero_add] using ih (m-q) (by omega)
  have hsplit : ∑ k ∈ Finset.range (n+1), χ (k : ZMod q) =
      χ 0 + ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q) := by
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc n.zero_le,
      Finset.sum_insert (by simp), Nat.cast_zero, zero_add]
  have ht := hr (n+1)
  rw [hsplit] at ht
  let w := ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)
  have hh := norm_sub_le (χ 0 + w) (χ 0)
  rw [add_sub_cancel_left] at hh
  exact hh.trans ((add_le_add_right (χ.norm_le_one _) _).trans ht)

private lemma integral192 {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hc : χ ≠ 1) (s : ℂ) (hs : 0 < s.re) :
    χ.LFunction s = s * ∫ t in Set.Ioi (1 : ℝ),
      (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, χ (k : ZMod q)) * (t : ℂ)^(-(s+1)) := by
  let a (n : ℕ) := ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod q)
  let f : ℝ → ℂ := (Set.Ioi (1 : ℝ)).indicator (fun t => a ⌊t⌋₊)
  have hf (t : ℝ) : ‖f t‖ ≤ q := by
    by_cases ht : 1 < t
    · simpa only [f, Set.indicator_of_mem (Set.mem_Ioi.mpr ht)] using partialBound192 χ hc ⌊t⌋₊
    · simp [f, ht]
  have hmeas : Measurable f :=
    ((measurable_of_countable (f := a)).comp Nat.measurable_floor).indicator measurableSet_Ioi
  have hloc : LocallyIntegrableOn f (Set.Ioi 0) := by
    apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).mpr
    intro V _ hV
    exact Measure.integrableOn_of_bounded hV.measure_lt_top.ne hmeas.aestronglyMeasurable
      (Eventually.of_forall hf)
  have htop : f =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) :=
    IsBigO.of_bound (q : ℝ) <| Eventually.of_forall fun t => by simpa using hf t
  have hzero (b : ℝ) : f =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
    apply IsBigO.of_bound 0
    filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 from
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht
    simp [f, not_lt.mpr ht.le]
  have hm (z : ℂ) : mellin f (-z) =
      ∫ t in Set.Ioi (1 : ℝ), a ⌊t⌋₊ * (t : ℂ)^(-(z+1)) := by
    have he : (fun t : ℝ => (t : ℂ)^(-z-1) • f t) =
        (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => a ⌊t⌋₊ * (t : ℂ)^(-(z+1))) := by
      funext t
      by_cases h : 1 < t <;>
        simp [f, Set.indicator, h, smul_eq_mul, show -z-1 = -(z+1) by ring, mul_comm]
    rw [mellin, he, setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.mpr
      (Set.Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))]
  let U := {z : ℂ | 0 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have ha : AnalyticOnNhd ℂ (fun z : ℂ => z * mellin f (-z)) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    have h := mellin_differentiableAt_of_isBigO_rpow (s := -z) hloc htop
      (show (-z).re < 0 by simpa using (show 0 < z.re from hz))
      (hzero ((-z).re - 1)) (by linarith)
    exact (differentiableAt_id.mul (h.comp z differentiableAt_id.neg)).differentiableWithinAt
  have hχ : AnalyticOnNhd ℂ χ.LFunction U :=
    (χ.differentiable_LFunction hc).differentiableOn.analyticOnNhd ho
  have hEq : χ.LFunction =ᶠ[𝓝 (2:ℂ)] fun z => z * mellin f (-z) := by
    filter_upwards [(Complex.continuous_re.isOpen_preimage (Set.Ioi (1:ℝ)) isOpen_Ioi).mem_nhds
      (show 1 < (2:ℂ).re by norm_num)] with z hz
    have hO : a =O[atTop] (fun n : ℕ => (n : ℝ)^(0 : ℝ)) :=
      IsBigO.of_bound (q : ℝ) <| Eventually.of_forall fun n => by
        simpa [a] using partialBound192 χ hc n
    rw [hm, χ.LFunction_eq_LSeries hz]
    exact LSeries_eq_mul_integral _ le_rfl (zero_lt_one.trans hz)
      (χ.LSeriesSummable_of_one_lt_re hz) hO
  rw [hχ.eqOn_of_preconnected_of_eventuallyEq ha (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ U by change 0 < (2:ℂ).re; norm_num) hEq hs]
  exact congrArg (s * ·) (hm s)

theorem Conjectures.Goldbach.PortDirichletLfunctionHalfPlaneNorm : (by
  classical
  exact
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ s : ℂ, 0 < s.re →
        ‖DirichletCharacter.LFunction χ s‖ ≤ (q : ℝ) * ‖s‖ / s.re) := by
  classical
  intro q _ χ hc s hs
  rw [integral192 χ hc s hs, norm_mul, mul_comm (q : ℝ), mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
  have he : -(s.re + 1) < -1 := by linarith
  calc
    _ ≤ ∫ t in Set.Ioi (1 : ℝ), (q : ℝ) * t ^ (-(s.re + 1)) := by
      apply norm_integral_le_of_norm_le
        ((integrableOn_Ioi_rpow_of_lt he zero_lt_one).const_mul (q : ℝ))
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
      have ht' : (0 : ℝ) < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht', Complex.neg_re,
        Complex.add_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_right (partialBound192 χ hc _) (Real.rpow_nonneg ht'.le _)
    _ = _ := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt he zero_lt_one,
        Real.one_rpow, show -(s.re + 1) + 1 = -s.re by ring]
      simp [div_eq_mul_inv]
