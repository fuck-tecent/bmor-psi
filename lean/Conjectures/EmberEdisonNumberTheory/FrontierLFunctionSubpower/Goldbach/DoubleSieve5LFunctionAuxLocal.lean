import Mathlib
import Statements
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve5LFunctionAuxLocal (v0.2.0).
Adapted for Goldbach Proofs.
-/

open Complex DirichletCharacter ArithmeticFunction Filter Set Topology

namespace Goldbach.DS5LFunction

theorem lFunction_ne_zero (H : DirichletLZerosOnLine) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 / 2 < s.re)
    (hp : χ ≠ 1 ∨ s ≠ 1) : LFunction χ s ≠ 0 := by
  rcases lt_or_ge s.re 1 with h | h
  · intro he
    have := H q χ s (by linarith) h he
    linarith
  · exact LFunction_ne_zero_of_one_le_re χ hp h

noncomputable def regularL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then LFunctionTrivChar₁ q else LFunction χ

theorem differentiable_regularL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    Differentiable ℂ (regularL χ) := by
  by_cases hχ : χ = 1
  · simpa [regularL, hχ] using differentiable_LFunctionTrivChar₁ q
  · simpa [regularL, hχ] using differentiable_LFunction hχ

theorem regularL_ne_zero (H : DirichletLZerosOnLine) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 / 2 < s.re) : regularL χ s ≠ 0 := by
  by_cases hχ : χ = 1
  · by_cases hs1 : s = 1
    · rw [regularL, if_pos hχ, hs1]
      exact LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [regularL, if_pos hχ, LFunctionTrivChar₁, Function.update_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1) (lFunction_ne_zero H 1 hs (.inr hs1))
  · rw [regularL, if_neg hχ]
    exact lFunction_ne_zero H χ hs (.inl hχ)

theorem regularL_logDeriv (H : DirichletLZerosOnLine) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    logDeriv (regularL χ) s =
      logDeriv (LFunction χ) s + (if χ = 1 then 1 / (s - 1) else 0) := by
  by_cases hχ : χ = 1
  · subst χ
    simp only [regularL, if_true, logDeriv_apply, deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1]
    rw [LFunctionTrivChar₁, Function.update_of_ne hs1]
    field_simp [sub_ne_zero.mpr hs1,
      lFunction_ne_zero H (1 : DirichletCharacter ℂ q) hs (.inr hs1)]
  · simp [regularL, hχ]

open GoldbachDensityProgression Metric

private theorem regularZeta_logDeriv_of_separation (s : ℂ) (hs₀ : 1/4 ≤ s.re) (hs₁ : s.re ≤ 2)
    {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → δ ≤ ‖s - ρ‖) :
    ‖logDeriv riemannZeta₁ s‖ ≤
      (1440 + (1440 * Real.log 48 + 1/δ) / Real.log (47/46)) *
        (11 * Real.log (2 + |s.im|)) := by
  let c : ℂ := ⟨3, s.im⟩
  let U : ℝ := 2 + |s.im|
  let f (w : ℂ) := riemannZeta₁ (c + w)
  let B : ℝ := 512 * U^2
  have hU : 2 ≤ U := le_add_of_nonneg_right (abs_nonneg _)
  have hUpos : 0 < U := by linarith
  have hB : 1 ≤ B := by dsimp only [B]; nlinarith [sq_nonneg (U-2)]
  have hc : ‖c‖ ≤ 3 + |s.im| := by simpa [c] using Complex.norm_le_abs_re_add_abs_im c
  have hcenter : 1 ≤ ‖f 0‖ := by
    have hfac : 2 ≤ ‖c - 1‖ := by
      have hb := Complex.abs_re_le_norm (c-1)
      norm_num [c] at hb
      exact hb
    have hz : (1/2 : ℝ) ≤ ‖riemannZeta c‖ := by
      simpa only [DirichletCharacter.LFunction_modOne_eq] using
        (half_le_norm_LFunction_of_re_eq_three (1 : DirichletCharacter ℂ 1) (s := c) rfl)
    have hne : c ≠ 1 := by intro h; have := congrArg Complex.re h; norm_num [c] at this
    have hreg : riemannZeta₁ c = (c-1) * riemannZeta c := by
      rw [riemannZeta_eq_inv_sub_mul hne, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hne), one_mul]
    simp only [f, add_zero, hreg, norm_mul]
    calc (1:ℝ) = 2 * (1/2) := by norm_num
         _ ≤ _ := mul_le_mul hfac hz (by norm_num) (norm_nonneg _)
  have hpos := zero_lt_one.trans_le hcenter
  have hbound (w : ℂ) (hw : w ∈ sphere 0 (47/16)) : ‖f w‖ ≤ B := by
    have hwN : ‖w‖ = 47/16 := by simpa [mem_sphere] using hw
    have hrew : - (47 /16) ≤ w.re := by
      have := Complex.abs_re_le_norm w
      rw [hwN] at this
      exact (abs_le.mp this).1
    have hzre : 1/16 ≤ (c+w).re := by simp only [add_re, c]; linarith
    have hn : 1 + ‖c + w‖ ≤ 4 * U := by
      have h := norm_add_le c w
      rw [hwN] at h
      dsimp only [U]
      linarith [abs_nonneg s.im]
    calc
      _ ≤ 17 * (1 + ‖c + w‖)^2 := zeta_regular_norm_le_sixteenth _ hzre
      _ ≤ 17 * (4 * U)^2 := by gcongr
      _ ≤ B := by dsimp only [B]; nlinarith [sq_nonneg U]
  have hlog : Real.log (B / ‖f 0‖) ≤ 11 * Real.log U := by
    calc
      _ ≤ Real.log B := Real.log_le_log (div_pos (by linarith) hpos) (div_le_self (by linarith) hcenter)
      _ = 9 * Real.log 2 + 2 * Real.log U := by
        rw [show B = (2 : ℝ)^9 * U^2 by norm_num [B], Real.log_mul (by norm_num) (pow_ne_zero _ hUpos.ne'),
          Real.log_pow, Real.log_pow]
        norm_num
      _ ≤ _ := by linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hU]
  let z := s - c
  have hz0 : c + z = s := by dsimp [z]; abel
  have hzN : ‖z‖ ≤ 11/4 := by
    have hz' : z = ((s.re - 3 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [z,c]
    rw [hz', Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith
  have hloc (w : ℂ) (hw : w ∈ closedBall 0 (23/8)) (hfw : f w = 0) : δ ≤ ‖z - w‖ := by
    have hwN : ‖w‖ ≤ 23/8 := mem_closedBall_zero_iff.mp hw
    have hwb := (abs_le.mp ((Complex.abs_re_le_norm w).trans hwN)).1
    have hre : 0 < (c+w).re := by simp only [c, add_re]; linarith
    have hne : c+w ≠ 1 := by
      intro h
      have : riemannZeta₁ (c+w) = 0 := hfw
      simp [h,riemannZeta₁_one] at this
    have hζ : riemannZeta (c+w) = 0 := by
      rw [riemannZeta_eq_inv_sub_mul hne, show riemannZeta₁ (c+w) = 0 from hfw, mul_zero]
    have hlt : (c+w).re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hζ
    have h := hsep _ hre hlt hζ
    rwa [show s - (c+w) = z - w by dsimp [z]; abel] at h
  have han : AnalyticOnNhd ℂ f (closedBall 0 (47/16)) := by
    intro w _
    exact (differentiable_riemannZeta₁.analyticAt (c+w)).comp (by fun_prop)
  have hL := local_logDeriv_bound_of_distance f han (norm_pos_iff.mp hpos) hB
    (show 0 < 11 * Real.log U from mul_pos (by norm_num) (Real.log_pos (by linarith))) hδ
    hbound hlog hzN hloc
  have heq : logDeriv f z = logDeriv riemannZeta₁ s := by
    simp only [logDeriv_apply, f, deriv_comp_const_add, hz0]
  rw [heq] at hL
  exact hL

private theorem regularL_modOne :
    regularL (1 : DirichletCharacter ℂ 1) = riemannZeta₁ := by
  funext z
  rw [regularL, if_pos rfl]
  by_cases hz : z = 1
  · subst z
    simp [LFunctionTrivChar₁, riemannZeta₁_one]
  · rw [LFunctionTrivChar₁, Function.update_of_ne hz]
    change (z - 1) * (1 : DirichletCharacter ℂ 1).LFunction z = riemannZeta₁ z
    rw [DirichletCharacter.LFunction_modOne_eq, riemannZeta_eq_inv_sub_mul hz,
      ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hz), one_mul]

theorem regularL_logDeriv_bound (H : DirichletLZerosOnLine) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 →
      ‖logDeriv (regularL χ) s‖ ≤ C * Real.log ((q : ℝ) * (|s.im| + 2)) := by
  let A : ℝ := 1440 + (1440 * Real.log 48 + 1 / δ) / Real.log (47 / 46)
  have hden : 0 < Real.log (47 / 46) := Real.log_pos (by norm_num)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨11 * A, by positivity, fun q _ χ hχ s hl hr => ?_⟩
  have hsep (ρ : ℂ) (h₀ : 0 < ρ.re) (h₁ : ρ.re < 1) (hρ : LFunction χ ρ = 0) :
      δ ≤ ‖s - ρ‖ := by
    have hre := H q χ ρ h₀ h₁ hρ
    exact (show δ ≤ (s - ρ).re by rw [sub_re, hre]; linarith).trans
      ((le_abs_self _).trans (abs_re_le_norm _))
  have hs₀ : 1 / 4 ≤ s.re := by linarith
  by_cases hp : χ = 1
  · subst χ
    have hc : (1 : DirichletCharacter ℂ q).conductor = q := hχ
    have hq : q = 1 := by simpa only [DirichletCharacter.conductor_one] using hc.symm
    subst q
    rw [regularL_modOne]
    simp only [DirichletCharacter.LFunction_modOne_eq] at hsep
    have hz := regularZeta_logDeriv_of_separation s hs₀ hr hδ hsep
    simp only [Nat.cast_one, one_mul]
    rw [add_comm |s.im| (2 : ℝ)]
    convert hz using 1
    dsimp [A]
    ring
  · rw [regularL, if_neg hp]
    have h := GoldbachDensityProgression.nonprincipal_strip_logDeriv_of_separation
      χ hp s hs₀ hr hδ hsep
    rw [add_comm (2 : ℝ) |s.im|] at h
    have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
    have hlog : 0 ≤ Real.log ((q : ℝ) * (|s.im| + 2)) :=
      Real.log_nonneg (calc
        (1 : ℝ) ≤ |s.im| + 2 := by linarith [abs_nonneg s.im]
        _ ≤ (q : ℝ) * (|s.im| + 2) := le_mul_of_one_le_left (by positivity) hq)
    have h' : A * (9 * Real.log ((q : ℝ) * (|s.im| + 2))) ≤
        (11 * A) * Real.log ((q : ℝ) * (|s.im| + 2)) := by
      nlinarith only [mul_nonneg hA.le hlog]
    exact h.trans h'

private theorem norm_lSeries_bound_of_re_eq {a b : ℕ → ℂ} {s : ℂ}
    (hs : s.re = 2) (hab : ∀ n, ‖a n‖ ≤ ‖b n‖) (hb : LSeriesSummable b 2) :
    ‖LSeries a s‖ ≤ ∑' n, ‖LSeries.term b 2 n‖ := by
  have h n : ‖LSeries.term a s n‖ ≤ ‖LSeries.term b 2 n‖ :=
    (LSeries.norm_term_le s (hab n)).trans
      (LSeries.norm_term_le_of_re_le_re b (by simp [hs]) n)
  have ha := Summable.of_nonneg_of_le (fun n => norm_nonneg (LSeries.term a s n)) h hb.norm
  exact (norm_tsum_le_tsum_norm ha).trans (ha.tsum_le_tsum h hb.norm)

theorem lFunction_line_two : ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (s : ℂ), s.re = 2 → ‖LFunction χ s‖ ≤ C := by
  have hs : LSeriesSummable (1 : ℕ → ℂ) 2 := LSeriesSummable_one_iff.mpr (by norm_num)
  refine ⟨1 + ∑' n, ‖LSeries.term (1 : ℕ → ℂ) 2 n‖,
    (add_pos_of_pos_of_nonneg) zero_lt_one (tsum_nonneg fun n => norm_nonneg _),
    fun q _ χ s hs2 => ?_⟩
  rw [LFunction_eq_LSeries χ (by linarith)]
  exact (norm_lSeries_bound_of_re_eq hs2 (fun n => by simpa using χ.norm_le_one (n : ZMod q)) hs).trans
    (le_add_of_nonneg_left zero_le_one)

theorem regularL_logDeriv_line_two (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      s.re = 2 → ‖logDeriv (regularL χ) s‖ ≤ C := by
  have hs : LSeriesSummable (fun n => ((Λ n : ℝ) : ℂ)) 2 := LSeriesSummable_vonMangoldt (by norm_num)
  refine ⟨1 + ∑' n, ‖LSeries.term (fun n => ((Λ n : ℝ) : ℂ)) 2 n‖,
    (add_pos_of_pos_of_nonneg) zero_lt_one (tsum_nonneg fun n => norm_nonneg _),
    fun q _ χ s hs2 => ?_⟩
  have h1 : 1 ≤ ‖s - 1‖ := by
    simpa [sub_re, hs2, show (2 : ℝ) - 1 = 1 by norm_num] using abs_re_le_norm (s - 1)
  have hs1 : s ≠ 1 := fun e => by rw [e] at hs2; norm_num at hs2
  have hP : ‖(if χ = 1 then (1 : ℂ) / (s - 1) else 0)‖ ≤ 1 := by
    split_ifs with h
    · rw [norm_div, norm_one, div_le_one (by linarith)]
      exact h1
    · simp
  have hL : ‖logDeriv (LFunction χ) s‖ ≤
      ∑' n, ‖LSeries.term (fun n => ((Λ n : ℝ) : ℂ)) 2 n‖ := by
    have hs' : 1 < s.re := by linarith
    rw [← norm_neg, logDeriv_apply, ← neg_div, deriv_LFunction_eq_deriv_LSeries χ hs',
      LFunction_eq_LSeries χ hs', ← LSeries_twist_vonMangoldt_eq χ hs']
    apply norm_lSeries_bound_of_re_eq hs2 (hb := hs)
    intro n
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
  rw [regularL_logDeriv H χ (by linarith) hs1, add_comm]
  exact (norm_add_le _ _).trans (add_le_add hP hL)

end Goldbach.DS5LFunction
