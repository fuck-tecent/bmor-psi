import Mathlib

theorem Conjectures.Goldbach.SynthB48DirichletClassNumberToSiegelExclusion : (letI := Classical.propDecidable;
∀ (p Q : ℕ) (Lval beta C1 c_L : ℝ),
  3 ≤ p → 3 ≤ Q → (1 : ℝ) / 2 < beta → beta < 1 → 0 < C1 → 0 < c_L →
  (Real.pi / Real.sqrt (p : ℝ) ≤ Lval) →
  (Lval ≤ C1 * (1 - beta) * (Real.log (p : ℝ)) ^ 2) →
  (Real.pi / (C1 * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2) ≤ 1 - beta) ∧
  ((c_L / Real.log ((p : ℝ) * (Q : ℝ)) ≤ Real.pi / (C1 * Real.sqrt (p : ℝ) * (Real.log (p : ℝ)) ^ 2)) →
    c_L / Real.log ((p : ℝ) * (Q : ℝ)) ≤ 1 - beta)) := by
  intro p Q L b C c hp hQ hb hb' hC hc hL hU
  have hp' : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hs : 0 < Real.sqrt (p:ℝ) := Real.sqrt_pos.2 (by linarith)
  have hl := Real.log_pos hp'
  have h := (div_le_iff₀ hs).mp (le_trans hL hU)
  have hh : Real.pi / (C * Real.sqrt (p:ℝ) * Real.log (p:ℝ)^2) ≤ 1-b := (div_le_iff₀ (by positivity)).2 (by nlinarith only [h])
  exact ⟨hh, fun ht => ht.trans hh⟩
