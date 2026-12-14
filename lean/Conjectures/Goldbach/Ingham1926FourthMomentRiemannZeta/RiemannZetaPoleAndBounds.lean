import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Meromorphic.Order
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsTransforms
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsSummationEulerMaclaurin
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsGammaBasic
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsGammaStirling
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsComplexAnalysisPhragmenLindelof
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.DirichletSeriesVerticalOrder

/- Adapted from AnalyticNumberTheory.RiemannZeta.PoleAndBounds, lixiang90 and contributors, Apache 2.0. -/
open Complex Real Filter MeasureTheory Set Asymptotics
open scoped Topology Nat ComplexConjugate
open AnalyticNumberTheory.AnalyticTools
open AnalyticNumberTheory.AnalyticTools.Summation
open AnalyticNumberTheory.AnalyticTools.Gamma
open AnalyticNumberTheory.AnalyticTools.ComplexAnalysis
open AnalyticNumberTheory.DirichletSeries

namespace AnalyticNumberTheory.RiemannZeta

section PoleAtOne

end PoleAtOne

section TrivialZerosAndNonvanishing

theorem riemannZeta_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_one_le_re hs.le

end TrivialZerosAndNonvanishing

section HalfPlaneAndVerticalLineBounds

private lemma summable_one_div_nat_add_one_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-σ) := by
  have h := Real.summable_one_div_nat_rpow.mpr hσ
  refine (summable_nat_add_iff 1).mpr h |>.congr fun n ↦ ?_
  rw [one_div, Real.rpow_neg (by positivity), Nat.cast_add, Nat.cast_one]

private lemma tsum_nat_add_one_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ) ≤ σ / (σ - 1) := by
  have hsumm := summable_one_div_nat_add_one_rpow hσ
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ (-σ)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hint_eval : ∫ u in Set.Ioi (1 : ℝ), u ^ (-σ) = 1 / (σ - 1) := by
    have htend : Tendsto (fun R : ℝ ↦ ∫ u in (1 : ℝ)..R, u ^ (-σ)) atTop
        (𝓝 (∫ u in Set.Ioi (1 : ℝ), u ^ (-σ))) :=
      intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id
    have hcalc : ∀ R : ℝ, 1 ≤ R →
        ∫ u in (1 : ℝ)..R, u ^ (-σ) = (1 - R ^ (1 - σ)) / (σ - 1) := by
      intro R hR
      rw [integral_rpow (Or.inr ⟨by linarith, fun h ↦ by
        rw [Set.uIcc_of_le hR] at h; linarith [h.1]⟩)]
      simp only [Real.one_rpow]
      have hexp : -σ + 1 = 1 - σ := by ring
      rw [hexp]
      field_simp [show 1 - σ ≠ 0 by linarith]
      ring
    have hlim : Tendsto (fun R : ℝ ↦ (1 - R ^ (1 - σ)) / (σ - 1)) atTop (𝓝 (1 / (σ - 1))) := by
      have hr : Tendsto (fun R : ℝ ↦ R ^ (1 - σ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < σ - 1)).congr fun R ↦ by
          rw [show -(σ - 1) = 1 - σ by ring]
      simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub hr).div_const (σ - 1)
    exact tendsto_nhds_unique htend (hlim.congr' (by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR; exact (hcalc R hR).symm))
  have hpart (N : ℕ) :
      ∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 1) ^ (-σ) ≤
        1 + ∫ u in Set.Ioi (1 : ℝ), u ^ (-σ) := by
    have hsplit : ∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 1) ^ (-σ) =
        1 + ∑ n ∈ Finset.range N, ((n + 1 : ℝ) + 1) ^ (-σ) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_add, Real.one_rpow]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      push_cast; ring_nf
    rw [hsplit]
    gcongr
    have hterm_le (n : ℕ) : ((n + 1 : ℝ) + 1) ^ (-σ) ≤
        ∫ u in ((n : ℝ) + 1)..((n : ℝ) + 2), u ^ (-σ) := by
      have hconst : ((n + 1 : ℝ) + 1) ^ (-σ) =
          ∫ _ in ((n : ℝ) + 1)..((n : ℝ) + 2), ((n + 1 : ℝ) + 1) ^ (-σ) := by
        simp only [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [hconst]
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ?_ ?_
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
        exact hint.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by linarith)))
      · intro u hu
        exact Real.rpow_le_rpow_of_nonpos (by linarith [hu.1]) (by linarith [hu.2]) (by linarith)
    have hsum_int : ∑ n ∈ Finset.range N, ((n + 1 : ℝ) + 1) ^ (-σ) ≤
        ∫ u in (1 : ℝ)..((N : ℝ) + 1), u ^ (-σ) := by
      calc
        ∑ n ∈ Finset.range N, ((n + 1 : ℝ) + 1) ^ (-σ)
            ≤ ∑ n ∈ Finset.range N, ∫ u in ((n : ℝ) + 1)..((n : ℝ) + 2), u ^ (-σ) :=
          Finset.sum_le_sum fun n _ ↦ hterm_le n
        _ = ∫ u in (1 : ℝ)..((N : ℝ) + 1), u ^ (-σ) := by
          clear hterm_le hsplit
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, ih,
              show ((N + 1 : ℕ) : ℝ) + 1 = (N : ℝ) + 2 by push_cast; ring]
            exact intervalIntegral.integral_add_adjacent_intervals
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
                (hint.mono_set Set.Ioc_subset_Ioi_self))
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
                (hint.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi (by linarith)))))
    refine hsum_int.trans ?_
    rw [intervalIntegral.integral_of_le (by linarith : (1 : ℝ) ≤ N + 1)]
    exact setIntegral_mono_set hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 1 < u) ↦
        Real.rpow_nonneg (by linarith) _)
      (Filter.Eventually.of_forall fun _ hu ↦ hu.1)
  have hlim : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), ((n : ℝ) + 1) ^ (-σ))
      atTop (𝓝 (∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ))) :=
    hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hle : ∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ) ≤ 1 + ∫ u in Set.Ioi (1 : ℝ), u ^ (-σ) :=
    le_of_tendsto hlim (Eventually.of_forall hpart)
  rw [hint_eval] at hle
  have heq : 1 + 1 / (σ - 1) = σ / (σ - 1) := by
    field_simp [show σ - 1 ≠ 0 by linarith]
    ring
  linarith [hle, heq]

theorem inv_norm_riemannZeta_le_of_one_lt_re {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖⁻¹ ≤ σ / (σ - 1) := by
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs : 1 < s.re := by simp [s, hσ]
  have hmul := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at hmul
  have hinv_eq := (eq_inv_of_mul_eq_one_right hmul).symm
  rw [← norm_inv, hinv_eq, LSeries]
  have hsumm_m : Summable fun n : ℕ ↦
      ‖LSeries.term (fun k : ℕ ↦ ((ArithmeticFunction.moebius k : ℤ) : ℂ)) s n‖ := by
    refine summable_norm_iff.mpr ?_
    exact (ArithmeticFunction.LSeriesSummable_moebius_iff (s := s)).mpr hs
  have hsumm_r : Summable fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ) := by
    have h := Real.summable_one_div_nat_rpow.mpr hσ
    refine h.congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (by linarith : σ ≠ 0)]
    · simp [hn, one_div, Real.rpow_neg (Nat.cast_nonneg n)]
  have htsum_r : ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) =
      ∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ) := by
    rw [Summable.tsum_eq_zero_add hsumm_r]
    simp only [↓reduceIte, zero_add]
    refine tsum_congr fun n ↦ ?_
    simp [Nat.cast_add, Nat.cast_one]
  calc
    ‖∑' n : ℕ, LSeries.term (fun k : ℕ ↦ ((ArithmeticFunction.moebius k : ℤ) : ℂ)) s n‖
        ≤ ∑' n : ℕ, ‖LSeries.term (fun k : ℕ ↦ ((ArithmeticFunction.moebius k : ℤ) : ℂ)) s n‖ :=
      norm_tsum_le_tsum_norm hsumm_m
    _ ≤ ∑' n : ℕ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-σ)) := by
      refine hsumm_m.tsum_le_tsum (fun n ↦ ?_) hsumm_r
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp only [LSeries.term_of_ne_zero hn, hn, ↓reduceIte, norm_div,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
        have hmu : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
          have h1 : |ArithmeticFunction.moebius n| ≤ 1 := by
            simpa using ArithmeticFunction.abs_moebius_le_one (n := n)
          rw [Complex.norm_intCast]
          exact_mod_cast h1
        rw [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
        simpa [s] using mul_le_of_le_one_left (Real.rpow_nonneg (Nat.cast_nonneg n) _) hmu
    _ = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ) := htsum_r
    _ ≤ σ / (σ - 1) := tsum_nat_add_one_rpow_le hσ

end HalfPlaneAndVerticalLineBounds

section CriticalStripConvexityBounds

end CriticalStripConvexityBounds

end AnalyticNumberTheory.RiemannZeta
