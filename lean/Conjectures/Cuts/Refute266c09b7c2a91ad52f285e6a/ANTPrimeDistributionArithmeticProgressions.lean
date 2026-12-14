import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletSeriesPerronRectangle
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAnalyticToolsSummationAbel
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTDirichletSeriesPerron
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.WeakPNT
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTPrimeDistributionArithmeticProgressionsPart1

-- Adapted from the analytic number theory library maintained by lixiang90.
-- Apache-2.0: https://www.apache.org/licenses/LICENSE-2.0
-- Copyright (c) 2026, the original library contributors; see the accompanying source ledger.
-- Changes: local module layout and explicit expressions.

namespace AnalyticNumberTheory.PrimeDistribution
open Finset MeasureTheory Set Filter Asymptotics
open Complex (I reProdIm)
open scoped Topology ArithmeticFunction.vonMangoldt
open AnalyticNumberTheory.AnalyticTools.Summation
open Classical

private lemma summable_rpow_tail_inv {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ => if n < 2 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))) := by
  refine Summable.of_nonneg_of_le
    (fun n => by split_ifs <;> positivity) (fun n => ?_)
    (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + α))
  split_ifs with hn
  · positivity
  · rw [Real.rpow_neg (Nat.cast_nonneg n)]

private lemma tsum_rpow_tail_le {α : ℝ} (hα : 0 < α) :
    ∑' n : ℕ, (if n < 2 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))) ≤ 1 / α := by
  let g : ℕ → ℝ := fun n => if n < 2 then 0 else (n : ℝ) ^ (-(1 + α))
  have hg_sum := summable_rpow_tail_inv hα
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 2), g n ≤ 1 / α := by
    intro N
    have hsum_shift : ∑ n ∈ Finset.range (N + 2), g n =
        ∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℝ) ^ (-(1 + α)) := by
      induction N with
      | zero =>
          simp [g, Finset.sum_range_succ]
      | succ m ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
          have hge : ¬(m + 2 < 2) := by omega
          simp [g]
    have hint_part : ∀ m : ℕ,
        ∑ k ∈ Finset.range m, ((k + 2 : ℕ) : ℝ) ^ (-(1 + α)) ≤
          ∫ t in (1 : ℝ)..((m + 1 : ℕ) : ℝ), t ^ (-(1 + α)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
          have h1m : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
          have hmm1 : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
            exact_mod_cast (by omega : m + 1 ≤ m + 2)
          have hint1 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 + α))) volume 1 (m + 1 : ℕ) :=
            intervalIntegral.intervalIntegrable_rpow (Or.inr fun h0 => by
              rw [Set.uIcc_of_le h1m] at h0; linarith [h0.1])
          have hint2 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 + α))) volume (m + 1 : ℕ) (m + 2 : ℕ) :=
            intervalIntegral.intervalIntegrable_rpow (Or.inr fun h0 => by
              rw [Set.uIcc_of_le hmm1] at h0
              have hm0 : (0 : ℝ) < m + 1 := by positivity
              linarith [h0.1])
          have hstep : ((m + 2 : ℕ) : ℝ) ^ (-(1 + α)) ≤
              ∫ t in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ), t ^ (-(1 + α)) := by
            have hmono : ∫ _t in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ),
                  ((m + 2 : ℕ) : ℝ) ^ (-(1 + α)) ≤
                ∫ t in ((m + 1 : ℕ) : ℝ)..((m + 2 : ℕ) : ℝ), t ^ (-(1 + α)) := by
              refine intervalIntegral.integral_mono_on hmm1 (by simp) hint2 fun t ht => ?_
              have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
              exact Real.rpow_le_rpow_of_nonpos ht0 ht.2 (by linarith)
            refine le_trans ?_ hmono
            rw [intervalIntegral.integral_const, smul_eq_mul,
              show ((m + 2 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = 1 by push_cast; ring, one_mul]
          rw [Finset.sum_range_succ]
          have hadj := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
          have h12 : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := rfl
          rw [h12, hadj]
          linarith
    have hint_eval : ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), t ^ (-(1 + α)) ≤ 1 / α := by
      have h1N : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 1)
      have hr : -(1 + α) ≠ -1 := by linarith
      rw [integral_rpow (Or.inr ⟨hr, fun h0 => by rw [Set.uIcc_of_le h1N] at h0; linarith [h0.1]⟩)]
      have hexp : -(1 + α) + 1 = -α := by ring
      rw [hexp, Real.one_rpow]
      have hnn : 0 ≤ (((N + 1 : ℕ) : ℝ) ^ (-α)) := Real.rpow_nonneg (by positivity) _
      calc ((((N + 1 : ℕ) : ℝ) ^ (-α)) - 1) / (-α)
          = (1 - ((N + 1 : ℕ) : ℝ) ^ (-α)) / α := by field_simp [hα.ne']; ring
        _ ≤ 1 / α := by gcongr; linarith
    rw [hsum_shift]
    exact (hint_part N).trans hint_eval
  have htend : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 2), g n) atTop (𝓝 (∑' n : ℕ, g n)) :=
    (hg_sum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 2)
  exact le_of_tendsto htend (Eventually.of_forall hpart)

theorem LSeriesSummable_twist_vonMangoldt {q : ℕ} (χ : DirichletCharacter ℂ q) {c : ℝ}
    (hc : 1 < c) : LSeriesSummable (fun n : ℕ => χ n * (Λ n : ℂ)) (c : ℂ) := by
  let α : ℝ := (c - 1) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hdom : Summable fun n : ℕ =>
      (1 / α) * (if n < 2 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))) :=
    (summable_rpow_tail_inv hα).mul_left (1 / α)
  refine Summable.of_norm_bounded hdom fun n => ?_
  by_cases hn2 : n < 2
  · have hΛ0 : Λ n = 0 := by
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · exact ArithmeticFunction.map_zero
      · exact ArithmeticFunction.vonMangoldt_apply_one
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hn2]
    · rw [LSeries.term_of_ne_zero hn0, hΛ0]
      simp [hn2]
  · have hn_ge2 : 2 ≤ n := Nat.le_of_not_lt hn2
    have hn_pos : 0 < n := by omega
    have hnr_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos
    rw [LSeries.term_of_ne_zero hn_pos.ne', norm_div, norm_mul, Complex.norm_real,
      Complex.norm_natCast_cpow_of_pos hn_pos]
    simp only [Complex.ofReal_re]
    have hΛ_le : |Λ n| ≤ Real.log n := by
      rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log
    have hlog_le : Real.log n ≤ (n : ℝ) ^ α / α := Real.log_le_rpow_div hnr_pos.le hα
    have h1 : ‖χ n‖ * |Λ n| ≤ 1 * ((n : ℝ) ^ α / α) :=
      mul_le_mul (χ.norm_le_one (n : ZMod q)) (hΛ_le.trans hlog_le) (abs_nonneg _) zero_le_one
    simp only [hn2, ↓reduceIte]
    calc ‖χ n‖ * |Λ n| / (n : ℝ) ^ c
        ≤ ((n : ℝ) ^ α / α) / (n : ℝ) ^ c := by
          gcongr
          simpa using h1
      _ = (1 / α) * ((n : ℝ) ^ α * (n : ℝ) ^ (-c)) := by
          rw [Real.rpow_neg hnr_pos.le]
          ring
      _ = (1 / α) * (n : ℝ) ^ (-(1 + α)) := by
          rw [← Real.rpow_add hnr_pos]
          congr 2
          ring

theorem tsum_norm_LSeries_term_twist_le {q : ℕ} (χ : DirichletCharacter ℂ q) {c : ℝ}
    (hc : 1 < c) :
    ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => χ n * (Λ n : ℂ)) (c : ℂ) n‖ ≤ 4 / (c - 1) ^ 2 := by
  let α : ℝ := (c - 1) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hsum_norm : Summable fun n : ℕ =>
      ‖LSeries.term (fun n : ℕ => χ n * (Λ n : ℂ)) (c : ℂ) n‖ :=
    (LSeriesSummable_twist_vonMangoldt χ hc).norm
  have hsum_dom : Summable fun n : ℕ =>
      (1 / α) * (if n < 2 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))) :=
    (summable_rpow_tail_inv hα).mul_left (1 / α)
  calc ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => χ n * (Λ n : ℂ)) (c : ℂ) n‖
      ≤ ∑' n : ℕ, (1 / α) * (if n < 2 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))) := by
        refine hsum_norm.tsum_le_tsum (fun n => ?_) hsum_dom
        by_cases hn2 : n < 2
        · have hΛ0 : Λ n = 0 := by
            rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
            · exact ArithmeticFunction.map_zero
            · exact ArithmeticFunction.vonMangoldt_apply_one
          rcases eq_or_ne n 0 with rfl | hn0
          · simp [hn2]
          · rw [LSeries.term_of_ne_zero hn0, hΛ0]
            simp [hn2]
        · have hn_ge2 : 2 ≤ n := Nat.le_of_not_lt hn2
          have hn_pos : 0 < n := by omega
          have hnr_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos
          rw [LSeries.term_of_ne_zero hn_pos.ne', norm_div, norm_mul, Complex.norm_real,
            Complex.norm_natCast_cpow_of_pos hn_pos]
          simp only [hn2, ↓reduceIte]
          simp only [Complex.ofReal_re]
          have hΛ_le : |Λ n| ≤ Real.log n := by
            rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
            exact ArithmeticFunction.vonMangoldt_le_log
          have hlog_le : Real.log n ≤ (n : ℝ) ^ α / α := Real.log_le_rpow_div hnr_pos.le hα
          have h1 : ‖χ n‖ * |Λ n| ≤ (n : ℝ) ^ α / α := by
            calc ‖χ n‖ * |Λ n| ≤ 1 * ((n : ℝ) ^ α / α) :=
                  mul_le_mul (χ.norm_le_one (n : ZMod q)) (hΛ_le.trans hlog_le)
                    (abs_nonneg _) zero_le_one
              _ = (n : ℝ) ^ α / α := one_mul _
          calc ‖χ n‖ * |Λ n| / (n : ℝ) ^ c
              ≤ ((n : ℝ) ^ α / α) / (n : ℝ) ^ c := by gcongr
            _ = (1 / α) * ((n : ℝ) ^ α * (n : ℝ) ^ (-c)) := by
                rw [Real.rpow_neg hnr_pos.le]; ring
            _ = (1 / α) * (n : ℝ) ^ (-(1 + α)) := by
                rw [← Real.rpow_add hnr_pos]; congr 2; ring
    _ = (1 / α) * ∑' n : ℕ, (if n < 2 then (0 : ℝ) else (n : ℝ) ^ (-(1 + α))) := tsum_mul_left
    _ ≤ (1 / α) * (1 / α) := mul_le_mul_of_nonneg_left (tsum_rpow_tail_le hα) (by positivity)
    _ = 4 / (c - 1) ^ 2 := by
        dsimp [α]
        field_simp [(by linarith : c - 1 ≠ 0)]
        ring

theorem LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => χ n * (Λ n : ℂ)) s = -deriv (DirichletCharacter.LFunction χ) s /
      DirichletCharacter.LFunction χ s := by
  have h1 := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs,
    ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs] at h1
  exact h1

private lemma contour_rect_vert_eval (T : ℝ) {a : ℝ} (ha : a ≠ 0) :
    ∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I)⁻¹ = ((2 * Real.arctan (T / a) : ℝ) : ℂ) := by
  have hsplit : ∀ t : ℝ, ((a : ℂ) + (t : ℂ) * I)⁻¹ =
      ((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) + I * ((-t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) := by
    intro t
    have hden_pos : 0 < a ^ 2 + t ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg t)
    have hden : (a ^ 2 + t ^ 2 : ℝ) ≠ 0 := hden_pos.ne'
    have hdenC' : (a : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden
    symm
    refine eq_inv_of_mul_eq_one_left ?_
    push_cast
    field_simp [hdenC']
    calc ((a : ℂ) + -((t : ℂ) * I)) * ((a : ℂ) + (t : ℂ) * I)
        = (a : ℂ) ^ 2 - (t : ℂ) ^ 2 * I ^ 2 := by ring
      _ = (a : ℂ) ^ 2 + (t : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  have hc1 : Continuous fun t : ℝ => (a / (a ^ 2 + t ^ 2) : ℝ) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun t =>
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg t)).ne'
  have hc2 : Continuous fun t : ℝ => (-t / (a ^ 2 + t ^ 2) : ℝ) :=
    continuous_neg.div (continuous_const.add (continuous_pow 2)) fun t =>
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg t)).ne'
  have hi1 : IntervalIntegrable (fun t : ℝ => ((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ)) volume (-T) T :=
    (Complex.continuous_ofReal.comp hc1).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ => I * ((-t / (a ^ 2 + t ^ 2) : ℝ) : ℂ))
      volume (-T) T :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hc2)).intervalIntegrable _ _
  have h_int1 : ∫ t in (-T)..T, (a / (a ^ 2 + t ^ 2) : ℝ) = 2 * Real.arctan (T / a) := by
    have hd : ∀ t ∈ Set.uIcc (-T) T,
        HasDerivAt (fun u : ℝ => Real.arctan (u / a)) (a / (a ^ 2 + t ^ 2)) t := by
      intro t _
      have hd1 : HasDerivAt (fun u : ℝ => u / a) (a⁻¹) t :=
        ((hasDerivAt_id' t).div_const a).congr_deriv (by rw [one_div])
      refine ((Real.hasDerivAt_arctan (t / a)).comp t hd1).congr_deriv ?_
      field_simp [ha]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc1.intervalIntegrable _ _)]
    rw [neg_div, Real.arctan_neg]
    ring
  have h_int2 : ∫ t in (-T)..T, (-t / (a ^ 2 + t ^ 2) : ℝ) = 0 := by
    have hd : ∀ t ∈ Set.uIcc (-T) T,
        HasDerivAt (fun u : ℝ => -(1 / 2 : ℝ) * Real.log (a ^ 2 + u ^ 2))
          (-t / (a ^ 2 + t ^ 2)) t := by
      intro t _
      have hpos : a ^ 2 + t ^ 2 ≠ 0 :=
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg t)).ne'
      have hsub : HasDerivAt (fun u : ℝ => a ^ 2 + u ^ 2) (2 * t) t := by
        convert (hasDerivAt_pow 2 t).const_add (a ^ 2) using 1
        ring
      refine (((Real.hasDerivAt_log hpos).comp t hsub).const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
      field_simp [hpos]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc2.intervalIntegrable _ _)]
    simp only [neg_sq, sub_self]
  calc ∫ t in (-T)..T, ((a : ℂ) + (t : ℂ) * I)⁻¹
      = ∫ t in (-T)..T,
          (((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ) + I * ((-t / (a ^ 2 + t ^ 2) : ℝ) : ℂ)) :=
        intervalIntegral.integral_congr fun t _ => hsplit t
    _ = (∫ t in (-T)..T, ((a / (a ^ 2 + t ^ 2) : ℝ) : ℂ)) +
          ∫ t in (-T)..T, I * ((-t / (a ^ 2 + t ^ 2) : ℝ) : ℂ) :=
        intervalIntegral.integral_add hi1 hi2
    _ = ((∫ t in (-T)..T, (a / (a ^ 2 + t ^ 2) : ℝ) : ℝ) : ℂ) +
          I * ((∫ t in (-T)..T, (-t / (a ^ 2 + t ^ 2) : ℝ) : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_ofReal]
    _ = ((2 * Real.arctan (T / a) : ℝ) : ℂ) := by
        rw [h_int1, h_int2, Complex.ofReal_zero, mul_zero, add_zero]

private lemma contour_rect_horiz_diff {σ₀ c T : ℝ} (hT : 0 < T) :
    (∫ u in σ₀..c, ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) -
        (∫ u in σ₀..c, ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) =
      I * ((2 * (Real.arctan ((c - 1) / T) + Real.arctan ((1 - σ₀) / T)) : ℝ) : ℂ) := by
  have hcont_bot : Continuous fun u : ℝ => ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹ :=
    ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).inv₀ fun u h0 => by
      have := congrArg Complex.im h0; simp at this; linarith
  have hcont_top : Continuous fun u : ℝ => ((u : ℂ) + (T : ℂ) * I - 1)⁻¹ :=
    ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).inv₀ fun u h0 => by
      have := congrArg Complex.im h0; simp at this; linarith
  rw [← intervalIntegral.integral_sub (hcont_bot.intervalIntegrable _ _)
    (hcont_top.intervalIntegrable _ _)]
  have hdiff_pt : ∀ u : ℝ,
      ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹ - ((u : ℂ) + (T : ℂ) * I - 1)⁻¹ =
        I * ((2 * T / ((u - 1) ^ 2 + T ^ 2) : ℝ) : ℂ) := by
    intro u
    have hz1 : (u : ℂ) - 1 - (T : ℂ) * I ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
    have hz2 : (u : ℂ) - 1 + (T : ℂ) * I ≠ 0 := by
      intro h0; have := congrArg Complex.im h0; simp at this; linarith
    have hden : ((u - 1) ^ 2 + T ^ 2 : ℝ) ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hT.ne')).ne'
    have hdenC' : ((u : ℂ) - 1) ^ 2 + (T : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden
    have hprod : ((u : ℂ) - 1 + (T : ℂ) * I) * ((u : ℂ) - 1 - (T : ℂ) * I) =
        ((u : ℂ) - 1) ^ 2 + (T : ℂ) ^ 2 := by
      calc ((u : ℂ) - 1 + (T : ℂ) * I) * ((u : ℂ) - 1 - (T : ℂ) * I)
          = ((u : ℂ) - 1) ^ 2 - (T : ℂ) ^ 2 * I ^ 2 := by ring
        _ = ((u : ℂ) - 1) ^ 2 + (T : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    push_cast
    rw [show (u : ℂ) + -(T : ℂ) * I - 1 = (u : ℂ) - 1 - (T : ℂ) * I by ring,
      show (u : ℂ) + (T : ℂ) * I - 1 = (u : ℂ) - 1 + (T : ℂ) * I by ring]
    rw [inv_sub_inv hz1 hz2, ← mul_div_assoc, div_eq_div_iff (mul_ne_zero hz1 hz2) hdenC']
    calc ((u : ℂ) - 1 + (T : ℂ) * I - ((u : ℂ) - 1 - (T : ℂ) * I)) * (((u : ℂ) - 1) ^ 2 + (T : ℂ) ^ 2)
        = (2 * (T : ℂ) * I) * (((u : ℂ) - 1 + (T : ℂ) * I) * ((u : ℂ) - 1 - (T : ℂ) * I)) := by
          rw [hprod]; ring
      _ = I * (2 * (T : ℂ)) * (((u : ℂ) - 1 - (T : ℂ) * I) * ((u : ℂ) - 1 + (T : ℂ) * I)) := by ring
  have hc_real : Continuous fun u : ℝ => (T / ((u - 1) ^ 2 + T ^ 2) : ℝ) :=
    continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      fun u => (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hT.ne')).ne'
  have h_int_u : ∫ u in σ₀..c, (T / ((u - 1) ^ 2 + T ^ 2) : ℝ) =
      Real.arctan ((c - 1) / T) + Real.arctan ((1 - σ₀) / T) := by
    have hd : ∀ u ∈ Set.uIcc σ₀ c,
        HasDerivAt (fun v : ℝ => Real.arctan ((v - 1) / T)) (T / ((u - 1) ^ 2 + T ^ 2)) u := by
      intro u _
      have hd1 : HasDerivAt (fun v : ℝ => (v - 1) / T) T⁻¹ u :=
        (((hasDerivAt_id' u).sub_const 1).div_const T).congr_deriv (by rw [one_div])
      refine ((Real.hasDerivAt_arctan ((u - 1) / T)).comp u hd1).congr_deriv ?_
      have hpos1 : 1 + ((u - 1) / T) ^ 2 ≠ 0 :=
        (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'
      field_simp [hpos1, hT.ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_real.intervalIntegrable _ _)]
    have heq : (σ₀ - 1) / T = -((1 - σ₀) / T) := by ring
    rw [heq, Real.arctan_neg]
    ring
  calc ∫ u in σ₀..c, (((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹ - ((u : ℂ) + (T : ℂ) * I - 1)⁻¹)
      = ∫ u in σ₀..c, I * ((2 : ℂ) * ((T / ((u - 1) ^ 2 + T ^ 2) : ℝ) : ℂ)) := by
        refine intervalIntegral.integral_congr fun u _ => ?_
        rw [hdiff_pt u]
        push_cast; ring
    _ = I * ((2 : ℂ) * ((∫ u in σ₀..c, (T / ((u - 1) ^ 2 + T ^ 2) : ℝ) : ℝ) : ℂ)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_ofReal]
    _ = I * ((2 * (Real.arctan ((c - 1) / T) + Real.arctan ((1 - σ₀) / T)) : ℝ) : ℂ) := by
        rw [h_int_u]
        push_cast; ring

theorem contour_rect_inv_sub_one_eq_one {σ₀ c T : ℝ} (hσ : σ₀ < 1) (hc : 1 < c) (hT : 0 < T) :
    (1 / (2 * Real.pi * I)) *
        ((∫ u in σ₀..c, ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) -
          (∫ u in σ₀..c, ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) +
          I * (∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) -
          I * (∫ t in (-T)..T, ((σ₀ : ℂ) + (t : ℂ) * I - 1)⁻¹)) = 1 := by
  have hc_sub : c - 1 ≠ 0 := by linarith
  have hσ_sub : σ₀ - 1 ≠ 0 := by linarith
  have hright : ∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I - 1)⁻¹ =
      ((2 * Real.arctan (T / (c - 1)) : ℝ) : ℂ) := by
    refine (intervalIntegral.integral_congr fun t _ => ?_).trans
      (contour_rect_vert_eval T hc_sub)
    rw [show (c : ℂ) + (t : ℂ) * I - 1 = ((c - 1 : ℝ) : ℂ) + (t : ℂ) * I by push_cast; ring]
  have hleft : ∫ t in (-T)..T, ((σ₀ : ℂ) + (t : ℂ) * I - 1)⁻¹ =
      ((-2 * Real.arctan (T / (1 - σ₀)) : ℝ) : ℂ) := by
    have hcong : ∫ t in (-T)..T, ((σ₀ : ℂ) + (t : ℂ) * I - 1)⁻¹ =
        ∫ t in (-T)..T, (((σ₀ - 1 : ℝ) : ℂ) + (t : ℂ) * I)⁻¹ := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      rw [show (σ₀ : ℂ) + (t : ℂ) * I - 1 = ((σ₀ - 1 : ℝ) : ℂ) + (t : ℂ) * I by push_cast; ring]
    rw [hcong, contour_rect_vert_eval T hσ_sub]
    have heq : T / (σ₀ - 1) = -(T / (1 - σ₀)) := by
      field_simp [hσ_sub, (by linarith : 1 - σ₀ ≠ 0)]
      ring
    rw [heq, Real.arctan_neg]
    push_cast; ring
  have hhoriz := contour_rect_horiz_diff (σ₀ := σ₀) (c := c) hT
  have hsum_pi :
      Real.arctan ((c - 1) / T) + Real.arctan (T / (c - 1)) = Real.pi / 2 ∧
        Real.arctan ((1 - σ₀) / T) + Real.arctan (T / (1 - σ₀)) = Real.pi / 2 := by
    have h1 : 0 < (c - 1) / T := div_pos (by linarith) hT
    have h2 : 0 < (1 - σ₀) / T := div_pos (by linarith) hT
    have ha1 := Real.arctan_inv_of_pos h1
    have ha2 := Real.arctan_inv_of_pos h2
    rw [inv_div] at ha1 ha2
    exact ⟨by linarith, by linarith⟩
  rw [hhoriz, hright, hleft]
  have hsum_in : I * ((2 * (Real.arctan ((c - 1) / T) + Real.arctan ((1 - σ₀) / T)) : ℝ) : ℂ) +
        I * ((2 * Real.arctan (T / (c - 1)) : ℝ) : ℂ) -
        I * ((-2 * Real.arctan (T / (1 - σ₀)) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * I := by
    have hr : (2 * (Real.arctan ((c - 1) / T) + Real.arctan ((1 - σ₀) / T)) +
        2 * Real.arctan (T / (c - 1)) + 2 * Real.arctan (T / (1 - σ₀))) = 2 * Real.pi := by
      linarith [hsum_pi.1, hsum_pi.2]
    have hc_eq : I * ((2 * (Real.arctan ((c - 1) / T) + Real.arctan ((1 - σ₀) / T)) : ℝ) : ℂ) +
        I * ((2 * Real.arctan (T / (c - 1)) : ℝ) : ℂ) -
        I * ((-2 * Real.arctan (T / (1 - σ₀)) : ℝ) : ℂ) =
        I * ((2 * (Real.arctan ((c - 1) / T) + Real.arctan ((1 - σ₀) / T)) +
          2 * Real.arctan (T / (c - 1)) + 2 * Real.arctan (T / (1 - σ₀)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc_eq, hr]
    push_cast; ring
  rw [hsum_in]
  field_simp [Complex.I_ne_zero, Real.pi_ne_zero]

private lemma differentiable_ofReal_cpow {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun s : ℂ => (x : ℂ) ^ s) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have heq : (fun s : ℂ => (x : ℂ) ^ s) = fun s : ℂ => Complex.exp (Complex.log (x : ℂ) * s) := by
    ext s
    exact Complex.cpow_def_of_ne_zero hx0 s
  rw [heq]
  exact Complex.differentiable_exp.comp (differentiable_const _ |>.mul differentiable_id)

private lemma continuous_ofReal_cpow {x : ℝ} (hx : 0 < x) :
    Continuous (fun s : ℂ => (x : ℂ) ^ s) :=
  (differentiable_ofReal_cpow hx).continuous

theorem norm_dirichletContourIntegral_twist_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1)
    {x σ₀ c T B_vert B_horiz : ℝ} (hx : 1 ≤ x) (hσ : 0 < σ₀) (hσc : σ₀ ≤ c) (hc : 1 < c)
    (hT : 0 < T) (hB_vert : 0 ≤ B_vert) (hB_horiz : 0 ≤ B_horiz)
    (hnonzero : ∀ s ∈ Set.Icc σ₀ c ×ℂ Set.Icc (-T) T, DirichletCharacter.LFunction χ s ≠ 0)
    (hvert : ∀ t ∈ Set.Icc (-T) T,
      ‖-deriv (DirichletCharacter.LFunction χ) ((σ₀ : ℂ) + (t : ℂ) * I) /
        DirichletCharacter.LFunction χ ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ B_vert)
    (htop : ∀ u ∈ Set.Icc σ₀ c,
      ‖-deriv (DirichletCharacter.LFunction χ) ((u : ℂ) + (T : ℂ) * I) /
        DirichletCharacter.LFunction χ ((u : ℂ) + (T : ℂ) * I)‖ ≤ B_horiz)
    (hbot : ∀ u ∈ Set.Icc σ₀ c,
      ‖-deriv (DirichletCharacter.LFunction χ) ((u : ℂ) + ((-T : ℝ) : ℂ) * I) /
        DirichletCharacter.LFunction χ ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ B_horiz) :
    ‖AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
        (fun n : ℕ => χ n * (Λ n : ℂ)) x c T‖ ≤
      (Real.sqrt 2 / Real.pi) * B_vert * x ^ σ₀ * Real.log (1 + T / σ₀) +
        ((c - σ₀) / (Real.pi * T)) * B_horiz * x ^ c := by
  apply DirichletSeries.norm_dirichletContourIntegral_le_of_rectangle hx hσ hσc hT
    hB_vert hB_horiz (F := fun s => -deriv (DirichletCharacter.LFunction χ) s /
      DirichletCharacter.LFunction χ s) _ _ hvert htop hbot
  · have hd := DirichletCharacter.differentiable_LFunction hχ
    exact hd.deriv.neg.differentiableOn.div hd.differentiableOn hnonzero
  · intro t
    exact LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction χ (by simpa using hc)

private lemma sum_norm_twist_Icc_le {q : ℕ} (χ : DirichletCharacter ℂ q) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, ‖χ n * (Λ n : ℂ)‖ ≤ (Real.log 4 + 4) * M := by
  have h1 : ∑ n ∈ Finset.Icc 1 M, ‖χ n * (Λ n : ℂ)‖ ≤ ∑ n ∈ Finset.Icc 1 M, Λ n := by
    refine Finset.sum_le_sum fun n _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one (n : ZMod q))
  have h2 : ∑ n ∈ Finset.Icc 1 M, Λ n = Chebyshev.psi M := by
    rw [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc, zero_add, Nat.floor_natCast]
  exact h1.trans (h2.symm ▸ Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg M))

theorem norm_psiChar_le_const_mul_self {x : ℝ} (hx : 0 ≤ x) {q : ℕ}
    (χ : DirichletCharacter ℂ q) : ‖psiChar x χ‖ ≤ (Real.log 4 + 4) * x := by
  exact (norm_sum_le _ _).trans ((sum_norm_twist_Icc_le χ ⌊x⌋₊).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by positivity)))

theorem norm_psiChar_le_of_rect_zeroFree {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1)
    {N : ℕ} (hN : 1 ≤ N) {σ₀ c T B_vert B_horiz : ℝ} (hσ : 0 < σ₀) (hσc : σ₀ ≤ c) (hc : 1 < c)
    (hT : 0 < T) (hB_vert : 0 ≤ B_vert) (hB_horiz : 0 ≤ B_horiz)
    (hnonzero : ∀ s ∈ Set.Icc σ₀ c ×ℂ Set.Icc (-T) T, DirichletCharacter.LFunction χ s ≠ 0)
    (hvert : ∀ t ∈ Set.Icc (-T) T,
      ‖-deriv (DirichletCharacter.LFunction χ) ((σ₀ : ℂ) + (t : ℂ) * I) /
        DirichletCharacter.LFunction χ ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ B_vert)
    (htop : ∀ u ∈ Set.Icc σ₀ c,
      ‖-deriv (DirichletCharacter.LFunction χ) ((u : ℂ) + (T : ℂ) * I) /
        DirichletCharacter.LFunction χ ((u : ℂ) + (T : ℂ) * I)‖ ≤ B_horiz)
    (hbot : ∀ u ∈ Set.Icc σ₀ c,
      ‖-deriv (DirichletCharacter.LFunction χ) ((u : ℂ) + ((-T : ℝ) : ℂ) * I) /
        DirichletCharacter.LFunction χ ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ B_horiz) :
    let x : ℝ := N + 1 / 2
    ‖psiChar x χ‖ ≤
      (Real.sqrt 2 / Real.pi) * B_vert * x ^ σ₀ * Real.log (1 + T / σ₀) +
        ((c - σ₀) / (Real.pi * T)) * B_horiz * x ^ c +
        (x ^ c / (Real.pi * T * Real.log 2)) * (4 / (c - 1) ^ 2) +
        (2 ^ c * (4 * x) / (Real.pi * T)) * ((Real.log 4 + 4) * (2 * x)) := by
  intro x
  have hx1 : 1 ≤ x := by dsimp [x]; linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
  have hc_pos : 0 < c := by linarith
  have ha := LSeriesSummable_twist_vonMangoldt χ hc
  have hperron := AnalyticNumberTheory.DirichletSeries.perron_truncated_half_integer
    (a := fun n : ℕ => χ n * (Λ n : ℂ)) (N := N) hc_pos hT ha
  have hfl : ⌊x⌋₊ = N := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hpsi_eq : psiChar x χ = ∑ n ∈ Finset.Icc 1 N, χ n * (Λ n : ℂ) := by
    rw [psiChar, hfl]
  have hshift := norm_dirichletContourIntegral_twist_le hχ hx1 hσ hσc hc hT hB_vert hB_horiz
    hnonzero hvert htop hbot
  have hterm := tsum_norm_LSeries_term_twist_le χ hc
  have htail : ∑ n ∈ Finset.Icc 1 (2 * N + 1), ‖χ n * (Λ n : ℂ)‖ ≤
      (Real.log 4 + 4) * (2 * x) := by
    have h2N : ((2 * N + 1 : ℕ) : ℝ) = 2 * x := by dsimp [x]; push_cast; ring
    simpa [h2N] using sum_norm_twist_Icc_le χ (2 * N + 1)
  have htri : ‖psiChar x χ‖ ≤
      ‖AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
          (fun n : ℕ => χ n * (Λ n : ℂ)) x c T‖ +
        ‖AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
          (fun n : ℕ => χ n * (Λ n : ℂ)) x c T - psiChar x χ‖ := by
    have hid : psiChar x χ =
        AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
          (fun n : ℕ => χ n * (Λ n : ℂ)) x c T -
          (AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
            (fun n : ℕ => χ n * (Λ n : ℂ)) x c T - psiChar x χ) := by ring
    calc ‖psiChar x χ‖ =
          ‖AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
              (fun n : ℕ => χ n * (Λ n : ℂ)) x c T -
            (AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
              (fun n : ℕ => χ n * (Λ n : ℂ)) x c T - psiChar x χ)‖ := by rw [← hid]
      _ ≤ _ := norm_sub_le _ _
  rw [hpsi_eq] at htri ⊢
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : (x ^ c / (Real.pi * T * Real.log 2)) *
        ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => χ n * (Λ n : ℂ)) (c : ℂ) n‖ ≤
      (x ^ c / (Real.pi * T * Real.log 2)) * (4 / (c - 1) ^ 2) := by
    gcongr
  have h2 : (2 ^ c * (4 * x) / (Real.pi * T)) *
        ∑ n ∈ Finset.Icc 1 (2 * N + 1), ‖χ n * (Λ n : ℂ)‖ ≤
      (2 ^ c * (4 * x) / (Real.pi * T)) * ((Real.log 4 + 4) * (2 * x)) := by
    gcongr
  dsimp only at hperron
  linarith

theorem norm_dirichletContourIntegral_trivChar_sub_le (q : ℕ) [NeZero q]
    {x σ₀ c T B_vert B_horiz : ℝ} (hx : 1 ≤ x) (hσ : 0 < σ₀) (hσ1 : σ₀ < 1) (hc : 1 < c)
    (hT : 0 < T) (hB_vert : 0 ≤ B_vert) (hB_horiz : 0 ≤ B_horiz)
    (hnonzero : ∀ s ∈ Set.Icc σ₀ c ×ℂ Set.Icc (-T) T,
      DirichletCharacter.LFunctionTrivChar₁ q s ≠ 0)
    (hvert : ∀ t ∈ Set.Icc (-T) T,
      ‖-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
          ((σ₀ : ℂ) + (t : ℂ) * I) /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)
          ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ B_vert)
    (htop : ∀ u ∈ Set.Icc σ₀ c,
      ‖-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
          ((u : ℂ) + (T : ℂ) * I) /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)
          ((u : ℂ) + (T : ℂ) * I)‖ ≤ B_horiz)
    (hbot : ∀ u ∈ Set.Icc σ₀ c,
      ‖-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
          ((u : ℂ) + ((-T : ℝ) : ℂ) * I) /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)
          ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ B_horiz) :
    ‖AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
        (fun n : ℕ => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) x c T - (x : ℂ)‖ ≤
      (Real.sqrt 2 / Real.pi) * B_vert * x ^ σ₀ * Real.log (1 + T / σ₀) +
        ((c - σ₀) / (Real.pi * T)) * B_horiz * x ^ c := by
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hσc : σ₀ ≤ c := (hσ1.trans hc).le
  let G : ℂ → ℂ := fun s =>
    (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s /
      DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) * (x : ℂ) ^ s / s
  let hx_pow : ℂ → ℂ := fun w => (x : ℂ) ^ w / w
  let F₁ : ℂ → ℂ := fun s =>
    (-deriv (DirichletCharacter.LFunctionTrivChar₁ q) s /
      DirichletCharacter.LFunctionTrivChar₁ q s) * hx_pow s + dslope hx_pow 1 s
  have hL1_entire : Differentiable ℂ (DirichletCharacter.LFunctionTrivChar₁ q) :=
    DirichletCharacter.differentiable_LFunctionTrivChar₁ q
  have hL1_deriv_entire : Differentiable ℂ (deriv (DirichletCharacter.LFunctionTrivChar₁ q)) :=
    hL1_entire.deriv
  have h_half_open : IsOpen {s : ℂ | 0 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h_hx_diff : DifferentiableOn ℂ hx_pow {s : ℂ | 0 < s.re} := by
    intro s hs
    have hs_ne : s ≠ 0 := by
      intro h0
      have hre : s.re = 0 := by rw [h0]; simp
      linarith [show 0 < s.re from hs]
    exact ((differentiable_ofReal_cpow hx_pos).differentiableAt.div
      differentiableAt_id hs_ne).differentiableWithinAt
  have h_dslope_diff : DifferentiableOn ℂ (dslope hx_pow 1) {s : ℂ | 0 < s.re} :=
    (Complex.differentiableOn_dslope (h_half_open.mem_nhds (by simp))).mpr h_hx_diff
  have hrect_sub : Set.Icc σ₀ c ×ℂ Set.Icc (-T) T ⊆ {s : ℂ | 0 < s.re} := fun _ hs =>
    hσ.trans_le hs.1.1
  have hdiff_F₁ : DifferentiableOn ℂ F₁ (Set.Icc σ₀ c ×ℂ Set.Icc (-T) T) := by
    intro s hs
    have hs_half : s ∈ {s : ℂ | 0 < s.re} := hrect_sub hs
    have hL1_ne := hnonzero s hs
    have hd1 : DifferentiableAt ℂ (fun w : ℂ =>
        -deriv (DirichletCharacter.LFunctionTrivChar₁ q) w /
          DirichletCharacter.LFunctionTrivChar₁ q w) s :=
      hL1_deriv_entire.differentiableAt.neg.div hL1_entire.differentiableAt hL1_ne
    have hd2 : DifferentiableAt ℂ hx_pow s :=
      h_hx_diff.differentiableAt (h_half_open.mem_nhds hs_half)
    have hd3 : DifferentiableWithinAt ℂ (dslope hx_pow 1) (Set.Icc σ₀ c ×ℂ Set.Icc (-T) T) s :=
      (h_dslope_diff s hs_half).mono hrect_sub
    exact (hd1.mul hd2).differentiableWithinAt.add hd3
  let z : ℂ := (σ₀ : ℂ) + ((-T : ℝ) : ℂ) * I
  let w : ℂ := (c : ℂ) + (T : ℂ) * I
  have hrect_eq : (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) =
      Set.Icc σ₀ c ×ℂ Set.Icc (-T) T := by
    have hzre : z.re = σ₀ := by simp [z]
    have hzim : z.im = -T := by simp [z]
    have hwre : w.re = c := by simp [w]
    have hwim : w.im = T := by simp [w]
    rw [hzre, hzim, hwre, hwim, Set.uIcc_of_le hσc, Set.uIcc_of_le (by linarith)]
  have hcauchy_F₁ := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F₁ z w
    (by rwa [hrect_eq])
  simp only [show z.re = σ₀ by simp [z], show z.im = -T by simp [z],
    show w.re = c by simp [w], show w.im = T by simp [w], smul_eq_mul] at hcauchy_F₁
  have h_split_ne1 : ∀ s ∈ Set.Icc σ₀ c ×ℂ Set.Icc (-T) T, s ≠ 1 →
      G s = (x : ℂ) * (s - 1)⁻¹ + F₁ s := by
    intro s hs hs1
    have hs_ne : s ≠ 0 := by
      intro h0
      have hre : s.re = 0 := by rw [h0]; simp
      linarith [hs.1.1]
    have hL1_ne := hnonzero s hs
    have hL1_eq : DirichletCharacter.LFunctionTrivChar₁ q s =
        (s - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s :=
      Function.update_of_ne hs1 _ _
    have hL_ne : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s ≠ 0 := by
      intro h0
      apply hL1_ne
      rw [hL1_eq, h0, mul_zero]
    have hderiv1 : deriv (DirichletCharacter.LFunctionTrivChar₁ q) s =
        (s - 1) * deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s +
          DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s :=
      DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1
    have hlog_id :
        -deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s /
            DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s =
          (s - 1)⁻¹ + (-deriv (DirichletCharacter.LFunctionTrivChar₁ q) s /
            DirichletCharacter.LFunctionTrivChar₁ q s) := by
      rw [hderiv1, hL1_eq]
      have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      field_simp [hs1', hL_ne]
      ring
    have hx_one : hx_pow 1 = (x : ℂ) := by
      dsimp [hx_pow]
      simp
    have hdslope_val : dslope hx_pow 1 s = (hx_pow s - (x : ℂ)) * (s - 1)⁻¹ := by
      rw [dslope_of_ne _ hs1, slope_def_module, hx_one, smul_eq_mul, mul_comm]
    have hG_eq : G s =
        (-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)) s /
          DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q) s) * hx_pow s := by
      dsimp [G, hx_pow]
      ring
    rw [hG_eq, hlog_id]
    dsimp [F₁]
    rw [hdslope_val]
    ring
  have hc_rect_1 := contour_rect_inv_sub_one_eq_one hσ1 hc hT
  have hc_rect_x :
      (∫ u in σ₀..c, (x : ℂ) * ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) -
        (∫ u in σ₀..c, (x : ℂ) * ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) +
        I * (∫ t in (-T)..T, (x : ℂ) * ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) -
        I * (∫ t in (-T)..T, (x : ℂ) * ((σ₀ : ℂ) + (t : ℂ) * I - 1)⁻¹) =
      2 * Real.pi * I * (x : ℂ) := by
    simp_rw [intervalIntegral.integral_const_mul]
    let L : ℂ :=
      (∫ u in σ₀..c, ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) -
        (∫ u in σ₀..c, ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) +
        I * (∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I - 1)⁻¹) -
        I * (∫ t in (-T)..T, ((σ₀ : ℂ) + (t : ℂ) * I - 1)⁻¹)
    have hne : (2 * Real.pi * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have h2 : L = 2 * Real.pi * I := by
      calc L = (2 * Real.pi * I) * ((1 / (2 * Real.pi * I)) * L) := by field_simp [hne]
        _ = (2 * Real.pi * I) * 1 := by rw [hc_rect_1]
        _ = 2 * Real.pi * I := mul_one _
    calc (x : ℂ) * (∫ u in σ₀..c, ((u : ℂ) + ((-T : ℝ) : ℂ) * I - 1)⁻¹) -
          (x : ℂ) * (∫ u in σ₀..c, ((u : ℂ) + (T : ℂ) * I - 1)⁻¹) +
          I * ((x : ℂ) * (∫ t in (-T)..T, ((c : ℂ) + (t : ℂ) * I - 1)⁻¹)) -
          I * ((x : ℂ) * (∫ t in (-T)..T, ((σ₀ : ℂ) + (t : ℂ) * I - 1)⁻¹))
        = (x : ℂ) * L := by dsimp [L]; ring
      _ = (x : ℂ) * (2 * Real.pi * I) := by rw [h2]
      _ = 2 * Real.pi * I * (x : ℂ) := by ring
  have hcont_F₁ := hdiff_F₁.continuousOn
  have hcont_vert_pair : ∀ (α : ℝ) (hα : α ∈ Set.Icc σ₀ c) (hα1 : α ≠ 1),
      ContinuousOn (fun t : ℝ => (x : ℂ) * ((α : ℂ) + (t : ℂ) * I - 1)⁻¹) (Set.Icc (-T) T) ∧
        ContinuousOn (fun t : ℝ => F₁ ((α : ℂ) + (t : ℂ) * I)) (Set.Icc (-T) T) := by
    intro α hα hα1
    constructor
    · refine Continuous.continuousOn ?_
      refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun t => ?_)
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      exact hα1 (sub_eq_zero.mp hre)
    · exact hcont_F₁.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
        fun t ht => ⟨by simpa using hα, by simpa using ht⟩
  have hcont_horiz_pair : ∀ (τ : ℝ) (hτ : τ ∈ Set.Icc (-T) T) (hτ0 : τ ≠ 0),
      ContinuousOn (fun u : ℝ => (x : ℂ) * ((u : ℂ) + (τ : ℂ) * I - 1)⁻¹) (Set.Icc σ₀ c) ∧
        ContinuousOn (fun u : ℝ => F₁ ((u : ℂ) + (τ : ℂ) * I)) (Set.Icc σ₀ c) := by
    intro τ hτ hτ0
    constructor
    · refine Continuous.continuousOn ?_
      refine continuous_const.mul (Continuous.inv₀ (by fun_prop) fun u => ?_)
      intro h0
      have him := congrArg Complex.im h0
      simp at him
      exact hτ0 him
    · exact hcont_F₁.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
        fun u hu => ⟨by simpa using hu, by simpa using hτ⟩
  have hsplit_vert : ∀ (α : ℝ) (hα : α ∈ Set.Icc σ₀ c) (hα1 : α ≠ 1),
      ∫ t in (-T)..T, G ((α : ℂ) + (t : ℂ) * I) =
        (∫ t in (-T)..T, (x : ℂ) * ((α : ℂ) + (t : ℂ) * I - 1)⁻¹) +
          ∫ t in (-T)..T, F₁ ((α : ℂ) + (t : ℂ) * I) := by
    intro α hα hα1
    obtain ⟨hc1, hc2⟩ := hcont_vert_pair α hα hα1
    rw [← Set.uIcc_of_le (by linarith : -T ≤ T)] at hc1 hc2
    rw [← intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by linarith : -T ≤ T)] at ht
    have hs1 : (α : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
      exact hα1 hre
    exact h_split_ne1 _ ⟨by simpa using hα, by simpa using ht⟩ hs1
  have hsplit_horiz : ∀ (τ : ℝ) (hτ : τ ∈ Set.Icc (-T) T) (hτ0 : τ ≠ 0),
      ∫ u in σ₀..c, G ((u : ℂ) + (τ : ℂ) * I) =
        (∫ u in σ₀..c, (x : ℂ) * ((u : ℂ) + (τ : ℂ) * I - 1)⁻¹) +
          ∫ u in σ₀..c, F₁ ((u : ℂ) + (τ : ℂ) * I) := by
    intro τ hτ hτ0
    obtain ⟨hc1, hc2⟩ := hcont_horiz_pair τ hτ hτ0
    rw [← Set.uIcc_of_le hσc] at hc1 hc2
    rw [← intervalIntegral.integral_add hc1.intervalIntegrable hc2.intervalIntegrable]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hσc] at hu
    have hs1 : (u : ℂ) + (τ : ℂ) * I ≠ 1 := by
      intro h0
      have him := congrArg Complex.im h0
      simp at him
      exact hτ0 him
    exact h_split_ne1 _ ⟨by simpa using hu, by simpa using hτ⟩ hs1
  have hrect_G :
      (∫ u in σ₀..c, G ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) -
        (∫ u in σ₀..c, G ((u : ℂ) + (T : ℂ) * I)) +
        I * (∫ t in (-T)..T, G ((c : ℂ) + (t : ℂ) * I)) -
        I * (∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I)) =
      2 * Real.pi * I * (x : ℂ) := by
    rw [hsplit_horiz (-T) ⟨le_rfl, by linarith⟩ (neg_ne_zero.mpr hT.ne'),
      hsplit_horiz T ⟨by linarith, le_rfl⟩ hT.ne',
      hsplit_vert c ⟨hσc, le_rfl⟩ hc.ne',
      hsplit_vert σ₀ ⟨le_rfl, hσc⟩ hσ1.ne]
    linear_combination hc_rect_x + hcauchy_F₁
  have hright_eq :
      (1 / (2 * Real.pi * I)) * (I * ∫ t in (-T)..T, G ((c : ℂ) + (t : ℂ) * I)) =
        AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
          (fun n : ℕ => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) x c T := by
    rw [← AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral_eq_div_two_pi_mul_I]
    refine congrArg (fun z : ℂ => (1 / (2 * Real.pi * I)) * (I * z)) ?_
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hre : ((c : ℂ) + (t : ℂ) * I).re = c := by simp
    dsimp [G]
    rw [LSeries_twist_vonMangoldt_eq_neg_logDeriv_LFunction (1 : DirichletCharacter ℂ q)
      (by rw [hre]; exact hc)]
  have hshifted_sub :
      AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
          (fun n : ℕ => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) x c T - (x : ℂ) =
        (1 / (2 * Real.pi * I)) *
          (I * (∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I)) +
            (∫ u in σ₀..c, G ((u : ℂ) + (T : ℂ) * I)) -
            (∫ u in σ₀..c, G ((u : ℂ) + ((-T : ℝ) : ℂ) * I))) := by
    have hne : (2 * Real.pi * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    rw [← hright_eq]
    have halg : I * (∫ t in (-T)..T, G ((c : ℂ) + (t : ℂ) * I)) - 2 * Real.pi * I * (x : ℂ) =
        I * (∫ t in (-T)..T, G ((σ₀ : ℂ) + (t : ℂ) * I)) +
          (∫ u in σ₀..c, G ((u : ℂ) + (T : ℂ) * I)) -
          (∫ u in σ₀..c, G ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) := by
      linear_combination hrect_G
    calc (1 / (2 * Real.pi * I)) * (I * ∫ t in (-T)..T, G ((c : ℂ) + (t : ℂ) * I)) - (x : ℂ)
        = (1 / (2 * Real.pi * I)) *
            (I * (∫ t in (-T)..T, G ((c : ℂ) + (t : ℂ) * I)) - 2 * Real.pi * I * (x : ℂ)) := by
          field_simp [hne]
      _ = _ := by rw [halg]
  have hG_split : ∀ (s : ℂ) (hs : s ∈ Set.Icc σ₀ c ×ℂ Set.Icc (-T) T) (hs1 : s ≠ 1),
      G s = (x : ℂ) * (s - 1)⁻¹ + F₁ s := h_split_ne1
  have hcont_vert_G : ContinuousOn (fun t : ℝ => G ((σ₀ : ℂ) + (t : ℂ) * I)) (Set.Icc (-T) T) := by
    obtain ⟨hc1, hc2⟩ := hcont_vert_pair σ₀ ⟨le_rfl, hσc⟩ hσ1.ne
    refine (hc1.add hc2).congr fun t ht => ?_
    have hs1 : (σ₀ : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro h0; have hre := congrArg Complex.re h0; simp at hre; exact hσ1.ne hre
    exact hG_split _ ⟨⟨by simp, by simp; linarith⟩, by simpa using ht⟩ hs1
  have hcont_top_G : ContinuousOn (fun u : ℝ => G ((u : ℂ) + (T : ℂ) * I)) (Set.Icc σ₀ c) := by
    obtain ⟨hc1, hc2⟩ := hcont_horiz_pair T ⟨by linarith, le_rfl⟩ hT.ne'
    refine (hc1.add hc2).congr fun u hu => ?_
    have hs1 : (u : ℂ) + (T : ℂ) * I ≠ 1 := by
      intro h0; have him := congrArg Complex.im h0; simp at him; exact hT.ne' him
    exact hG_split _ ⟨by simpa using hu, ⟨by simp; linarith, by simp⟩⟩ hs1
  have hcont_bot_G : ContinuousOn (fun u : ℝ => G ((u : ℂ) + ((-T : ℝ) : ℂ) * I)) (Set.Icc σ₀ c) := by
    obtain ⟨hc1, hc2⟩ := hcont_horiz_pair (-T) ⟨le_rfl, by linarith⟩ (neg_ne_zero.mpr hT.ne')
    refine (hc1.add hc2).congr fun u hu => ?_
    have hs1 : (u : ℂ) + ((-T : ℝ) : ℂ) * I ≠ 1 := by
      intro h0; have him := congrArg Complex.im h0; simp at him; exact hT.ne' him
    exact hG_split _ ⟨by simpa using hu, ⟨by simp, by simp; linarith⟩⟩ hs1
  have hbound_vert : ∀ t ∈ Set.Icc (-T) T,
      ‖G ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ B_vert * x ^ σ₀ / Real.sqrt (σ₀ ^ 2 + t ^ 2) := by
    intro t ht
    have hnorm_s : ‖(σ₀ : ℂ) + (t : ℂ) * I‖ = Real.sqrt (σ₀ ^ 2 + t ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]; simp [pow_two]
    have hnorm_x : ‖(x : ℂ) ^ ((σ₀ : ℂ) + (t : ℂ) * I)‖ = x ^ σ₀ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp
    dsimp [G]
    rw [norm_div, norm_mul, hnorm_s, hnorm_x]
    gcongr
    exact hvert t ht
  have hbound_top : ∀ u ∈ Set.Icc σ₀ c,
      ‖G ((u : ℂ) + (T : ℂ) * I)‖ ≤ B_horiz * x ^ c / T := by
    intro u hu
    have hnorm_s : T ≤ ‖(u : ℂ) + (T : ℂ) * I‖ := by
      have him : ((u : ℂ) + (T : ℂ) * I).im = T := by simp
      calc T = |((u : ℂ) + (T : ℂ) * I).im| := by rw [him, abs_of_pos hT]
        _ ≤ ‖(u : ℂ) + (T : ℂ) * I‖ := Complex.abs_im_le_norm _
    have hnorm_x : ‖(x : ℂ) ^ ((u : ℂ) + (T : ℂ) * I)‖ ≤ x ^ c := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      exact Real.rpow_le_rpow_of_exponent_le hx hu.2
    dsimp [G]
    rw [norm_div, norm_mul]
    exact div_le_div₀ (by positivity) (mul_le_mul (htop u hu) hnorm_x (norm_nonneg _) hB_horiz) hT hnorm_s
  have hbound_bot : ∀ u ∈ Set.Icc σ₀ c,
      ‖G ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ B_horiz * x ^ c / T := by
    intro u hu
    have hnorm_s : T ≤ ‖(u : ℂ) + ((-T : ℝ) : ℂ) * I‖ := by
      have him : ((u : ℂ) + ((-T : ℝ) : ℂ) * I).im = -T := by simp
      calc T = |((u : ℂ) + ((-T : ℝ) : ℂ) * I).im| := by rw [him, abs_neg, abs_of_pos hT]
        _ ≤ ‖(u : ℂ) + ((-T : ℝ) : ℂ) * I‖ := Complex.abs_im_le_norm _
    have hnorm_x : ‖(x : ℂ) ^ ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ x ^ c := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      exact Real.rpow_le_rpow_of_exponent_le hx hu.2
    dsimp [G]
    rw [norm_div, norm_mul]
    exact div_le_div₀ (by positivity) (mul_le_mul (hbot u hu) hnorm_x (norm_nonneg _) hB_horiz) hT hnorm_s
  rw [hshifted_sub]
  exact DirichletSeries.norm_shifted_perron_sides_le hx_pos hσ hσc hT hB_vert hB_horiz
    hcont_vert_G hcont_top_G hcont_bot_G hbound_vert hbound_top hbound_bot

theorem norm_psiChar_one_sub_le_of_rect_zeroFree (q : ℕ) [NeZero q]
    {N : ℕ} (hN : 1 ≤ N) {σ₀ c T B_vert B_horiz : ℝ} (hσ : 0 < σ₀) (hσ1 : σ₀ < 1) (hc : 1 < c)
    (hT : 0 < T) (hB_vert : 0 ≤ B_vert) (hB_horiz : 0 ≤ B_horiz)
    (hnonzero : ∀ s ∈ Set.Icc σ₀ c ×ℂ Set.Icc (-T) T,
      DirichletCharacter.LFunctionTrivChar₁ q s ≠ 0)
    (hvert : ∀ t ∈ Set.Icc (-T) T,
      ‖-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
          ((σ₀ : ℂ) + (t : ℂ) * I) /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)
          ((σ₀ : ℂ) + (t : ℂ) * I)‖ ≤ B_vert)
    (htop : ∀ u ∈ Set.Icc σ₀ c,
      ‖-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
          ((u : ℂ) + (T : ℂ) * I) /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)
          ((u : ℂ) + (T : ℂ) * I)‖ ≤ B_horiz)
    (hbot : ∀ u ∈ Set.Icc σ₀ c,
      ‖-deriv (DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q))
          ((u : ℂ) + ((-T : ℝ) : ℂ) * I) /
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ q)
          ((u : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ B_horiz) :
    let x : ℝ := N + 1 / 2
    ‖psiChar x (1 : DirichletCharacter ℂ q) - (x : ℂ)‖ ≤
      (Real.sqrt 2 / Real.pi) * B_vert * x ^ σ₀ * Real.log (1 + T / σ₀) +
        ((c - σ₀) / (Real.pi * T)) * B_horiz * x ^ c +
        (x ^ c / (Real.pi * T * Real.log 2)) * (4 / (c - 1) ^ 2) +
        (2 ^ c * (4 * x) / (Real.pi * T)) * ((Real.log 4 + 4) * (2 * x)) := by
  intro x
  have hx1 : 1 ≤ x := by dsimp [x]; linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]
  have hc_pos : 0 < c := by linarith
  have ha := LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ q) hc
  have hperron := AnalyticNumberTheory.DirichletSeries.perron_truncated_half_integer
    (a := fun n : ℕ => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) (N := N) hc_pos hT ha
  have hfl : ⌊x⌋₊ = N := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  have hpsi_eq : psiChar x (1 : DirichletCharacter ℂ q) =
      ∑ n ∈ Finset.Icc 1 N, (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ) := by
    rw [psiChar, hfl]
  have hshift := norm_dirichletContourIntegral_trivChar_sub_le q hx1 hσ hσ1 hc hT hB_vert hB_horiz
    hnonzero hvert htop hbot
  have hterm := tsum_norm_LSeries_term_twist_le (1 : DirichletCharacter ℂ q) hc
  have htail : ∑ n ∈ Finset.Icc 1 (2 * N + 1), ‖(1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)‖ ≤
      (Real.log 4 + 4) * (2 * x) := by
    have h2N : ((2 * N + 1 : ℕ) : ℝ) = 2 * x := by dsimp [x]; push_cast; ring
    simpa [h2N] using sum_norm_twist_Icc_le (1 : DirichletCharacter ℂ q) (2 * N + 1)
  have htri : ‖psiChar x (1 : DirichletCharacter ℂ q) - (x : ℂ)‖ ≤
      ‖AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
          (fun n : ℕ => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) x c T - (x : ℂ)‖ +
        ‖AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
          (fun n : ℕ => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) x c T -
            psiChar x (1 : DirichletCharacter ℂ q)‖ := by
    have hid : psiChar x (1 : DirichletCharacter ℂ q) - (x : ℂ) =
        (AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
            (fun n : ℕ => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) x c T - (x : ℂ)) -
          (AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
            (fun n : ℕ => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) x c T -
              psiChar x (1 : DirichletCharacter ℂ q)) := by ring
    calc ‖psiChar x (1 : DirichletCharacter ℂ q) - (x : ℂ)‖ =
          ‖(AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
              (fun n : ℕ => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) x c T - (x : ℂ)) -
            (AnalyticNumberTheory.DirichletSeries.dirichletContourIntegral
              (fun n : ℕ => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)) x c T -
                psiChar x (1 : DirichletCharacter ℂ q))‖ := by rw [← hid]
      _ ≤ _ := norm_sub_le _ _
  rw [hpsi_eq] at htri ⊢
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : (x ^ c / (Real.pi * T * Real.log 2)) *
        ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => (1 : DirichletCharacter ℂ q) n * (Λ n : ℂ))
          (c : ℂ) n‖ ≤
      (x ^ c / (Real.pi * T * Real.log 2)) * (4 / (c - 1) ^ 2) := by
    gcongr
  have h2 : (2 ^ c * (4 * x) / (Real.pi * T)) *
        ∑ n ∈ Finset.Icc 1 (2 * N + 1), ‖(1 : DirichletCharacter ℂ q) n * (Λ n : ℂ)‖ ≤
      (2 ^ c * (4 * x) / (Real.pi * T)) * ((Real.log 4 + 4) * (2 * x)) := by
    gcongr
  dsimp only at hperron
  linarith

end AnalyticNumberTheory.PrimeDistribution
