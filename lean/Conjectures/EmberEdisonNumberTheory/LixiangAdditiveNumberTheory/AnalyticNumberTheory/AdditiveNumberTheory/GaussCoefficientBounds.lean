import Conjectures.EmberEdisonNumberTheory.LixiangAdditiveNumberTheory.AnalyticNumberTheory.AdditiveNumberTheory.PageCharacterExpansion
import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.PrimeDistribution.ReciprocalTotient

/-
SPDX-License-Identifier: Apache-2.0
Copyright lixiang90 and contributors.
Upstream project AnalyticNumberTheory by lixiang90 (GitHub).
Source AnalyticNumberTheory.AdditiveNumberTheory.GaussCoefficientBounds (ee0c5f6412e1e6b564f60fda355415ff90173ee3).
Adapted for Goldbach Proofs.
-/

noncomputable section
open Real
open LixiangAnalyticNumberTheory.PrimeDistribution

namespace LixiangAnalyticNumberTheory.AdditiveNumberTheory

theorem rationalCharacterCoefficient_loglog :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {a : ℕ}, a.Coprime q →
      ‖rationalCharacterCoefficient χ a‖ ≤ C*Real.log (Real.log (10*q))*Real.sqrt χ.conductor/q ∧
      ‖rationalCharacterCoefficient χ a‖ ≤ C*Real.log (Real.log (10*q))/Real.sqrt q := by
  obtain ⟨C,hC,H⟩ := div_totient_le_loglog
  refine ⟨C,hC,?_⟩
  intro q _ χ a ha
  have hq : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  let W := C*Real.log (Real.log (10*q))
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q))
  have hratio : (q : ℝ)/q.totient ≤ W := H (NeZero.pos _)
  have hW := (div_nonneg hq.le hφ.le).trans hratio
  have h₁ : ‖rationalCharacterCoefficient χ a‖ ≤ W*Real.sqrt χ.conductor/q := by
    apply (norm_rationalCharacterCoefficient_le_conductor χ ha).trans
    calc
      _ = ((q : ℝ)/q.totient)*(Real.sqrt χ.conductor/q) := by field_simp
      _ ≤ W*(Real.sqrt χ.conductor/q) := mul_le_mul_of_nonneg_right hratio (by positivity)
      _ = _ := by ring
  refine ⟨h₁,h₁.trans ?_⟩
  have hdq : (χ.conductor : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
  calc
    _ ≤ W*Real.sqrt q/q := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdq) hW) hq.le
    _ = W/Real.sqrt q := by
      apply (div_eq_div_iff hq.ne' (Real.sqrt_pos.mpr hq).ne').mpr
      rw [mul_assoc, ← sq, Real.sq_sqrt hq.le]

end LixiangAnalyticNumberTheory.AdditiveNumberTheory
