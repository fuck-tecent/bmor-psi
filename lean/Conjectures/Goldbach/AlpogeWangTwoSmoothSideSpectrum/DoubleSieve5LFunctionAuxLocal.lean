import Conjectures.Goldbach.GrhProgressionError
import Statements

private alias wangPackAddPosOfPosOfNonneg := add_pos_of_pos_of_nonneg

/- DoubleSieve5LFunctionAuxLocal -/
section SourceDoubleSieve5LFunctionAuxLocal

/- Droll et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Adapted from DoubleSieve5LFunctionAuxLocal and DoubleSieveTwistPerron to compiler version 4.36.0 in namespace WangDS. -/

open Complex DirichletCharacter ArithmeticFunction Filter Set Topology
open scoped Classical

namespace WangDS.DSTwist

theorem vonMangoldt_twist_fun {q : ℕ} (χ : DirichletCharacter ℂ q) :
    (fun n : ℕ => ((Λ n : ℝ) : ℂ) * χ (n : ZMod q)) =
      (fun n : ℕ => (χ (n : ZMod q) : ℂ)) * (fun n : ℕ => ((Λ n : ℝ) : ℂ)) := by
  funext n
  simp only [Pi.mul_apply]
  ring

theorem neg_logDeriv_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {w : ℂ}
    (hw : 1 < w.re) :
    -(deriv (LFunction χ) w / LFunction χ w) =
      LSeries (fun n : ℕ => ((Λ n : ℝ) : ℂ) * χ (n : ZMod q)) w := by
  rw [LFunction_eq_LSeries χ hw, deriv_LFunction_eq_deriv_LSeries χ hw, ← neg_div,
    ← LSeries_twist_vonMangoldt_eq χ hw, vonMangoldt_twist_fun χ]

end WangDS.DSTwist

namespace WangDS.DS5LFunction

/-- GRH and the classical nonvanishing on the line `Re s = 1` together
give nonvanishing at every point to the right of the critical line where
the character L-function is holomorphic. -/
theorem lFunction_ne_zero (H : DirichletLZerosOnLine) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 / 2 < s.re)
    (hp : χ ≠ 1 ∨ s ≠ 1) : LFunction χ s ≠ 0 := by
  rcases lt_or_ge s.re 1 with h | h
  · intro he
    have := H q χ s (by linarith) h he
    linarith
  · exact LFunction_ne_zero_of_one_le_re χ hp h

/-- The entire function used for interpolation, with the principal pole removed. -/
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
    · rw [regularL, ite_eq_left hχ, hs1]
      exact LFunctionTrivChar₁_apply_one_ne_zero q
    · rw [regularL, ite_eq_left hχ, LFunctionTrivChar₁, Function.update_of_ne hs1]
      exact mul_ne_zero (sub_ne_zero.mpr hs1) (lFunction_ne_zero H 1 hs (.inr hs1))
  · rw [regularL, ite_eq_right hχ]
    exact lFunction_ne_zero H χ hs (.inl hχ)

theorem regularL_logDeriv (H : DirichletLZerosOnLine) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    logDeriv (regularL χ) s =
      logDeriv (LFunction χ) s + (if χ = 1 then 1 / (s - 1) else 0) := by
  by_cases hχ : χ = 1
  · subst χ
    simp only [regularL, ite_true, logDeriv_apply, deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1]
    rw [LFunctionTrivChar₁, Function.update_of_ne hs1]
    field_simp [sub_ne_zero.mpr hs1,
      lFunction_ne_zero H (1 : DirichletCharacter ℂ q) hs (.inr hs1)]
  · simp [regularL, hχ]

/- Uniform logarithmic derivative estimate for all characters. The zero separation
follows directly from the right margin δ. The Goldbach project's estimate for the
regularized function also works at the removable singularity when χ is principal. -/
set_option maxHeartbeats 900000 in
theorem regularL_logDeriv_bound (H : DirichletLZerosOnLine) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      ∀ s : ℂ, 1 / 2 + δ ≤ s.re → s.re ≤ 2 →
      ‖logDeriv (regularL χ) s‖ ≤ C * Real.log ((q : ℝ) * (|s.im| + 2)) := by
  obtain ⟨C,hC,hB⟩ := Goldbach.norm_logDeriv_regularizedL_le
  refine ⟨C * 2 * (1 + δ⁻¹), by positivity, fun q _ χ s hl hr => ?_⟩
  have sep (ρ : ℂ) (hρ : 0 < ρ.re) (hz : Goldbach.regularizedL χ ρ = 0) :
      δ ≤ ‖(⟨s.re, s.im⟩ : ℂ) - ρ‖ := by
    have hline := Goldbach.regularizedL_zero_line χ H hρ hz
    have h := Complex.re_le_norm (s - ρ)
    rw [Complex.sub_re, hline] at h
    exact le_trans (by linarith : δ ≤ s.re - 1/2) h
  have h := hB q χ s.im s.re δ (by linarith) hr hδ sep
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq' : 2 ≤ (q:ℝ) * (|s.im| + 2) :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (le_mul_of_one_le_left (by positivity) hq)
  have hlog : Real.log (2 * (q:ℝ) * (2 + |s.im|)) ≤
      2 * Real.log ((q:ℝ) * (|s.im| + 2)) := by
    rw [mul_assoc, add_comm (2:ℝ), Real.log_mul (by norm_num) (by positivity)]
    rw [two_mul (Real.log ((q:ℝ) * (|s.im| + 2)))]
    exact add_le_add (Real.log_le_log (by norm_num) hq') le_rfl
  have hreg : regularL χ = Goldbach.regularizedL χ := by
    by_cases hχ : χ = 1 <;> simp [regularL, Goldbach.regularizedL, hχ]
  rw [hreg]
  calc
    _ ≤ C * Real.log (2 * (q : ℝ) * (2 + |s.im|)) * (1 + δ⁻¹) := h
    _ ≤ C * (2 * Real.log ((q : ℝ) * (|s.im| + 2))) * (1 + δ⁻¹) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC.le) (by positivity)
    _ = _ := by ring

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
    wangPackAddPosOfPosOfNonneg zero_lt_one (tsum_nonneg fun n => norm_nonneg _),
    fun q _ χ s hs2 => ?_⟩
  rw [LFunction_eq_LSeries χ (by linarith)]
  exact (norm_lSeries_bound_of_re_eq hs2 (fun n => by simpa using χ.norm_le_one (n : ZMod q)) hs).trans
    (le_add_of_nonneg_left zero_le_one)

theorem regularL_logDeriv_line_two (H : DirichletLZerosOnLine) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      s.re = 2 → ‖logDeriv (regularL χ) s‖ ≤ C := by
  have hs : LSeriesSummable (fun n => ((Λ n : ℝ) : ℂ)) 2 := LSeriesSummable_vonMangoldt (by norm_num)
  refine ⟨1 + ∑' n, ‖LSeries.term (fun n => ((Λ n : ℝ) : ℂ)) 2 n‖,
    wangPackAddPosOfPosOfNonneg zero_lt_one (tsum_nonneg fun n => norm_nonneg _),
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
    rw [← norm_neg, logDeriv_apply, DSTwist.neg_logDeriv_eq_LSeries χ (by linarith)]
    apply norm_lSeries_bound_of_re_eq hs2 (hb := hs)
    intro n
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
  rw [regularL_logDeriv H χ (by linarith) hs1, add_comm]
  exact (norm_add_le _ _).trans (add_le_add hP hL)

end WangDS.DS5LFunction

end SourceDoubleSieve5LFunctionAuxLocal
