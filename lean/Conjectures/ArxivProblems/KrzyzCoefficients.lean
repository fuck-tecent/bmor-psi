import Conjectures.ArxivProblems.KrzyzCoefficients.Part30

theorem Conjectures.ArxivProblems.KrzyzCoefficients : (by
  classical
  exact
    ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) → (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) → (∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) → ∀ n : ℕ, 1 ≤ n → ‖iteratedDeriv n f 0‖ / n.factorial ≤ 2 / Real.exp 1) := by
  intro f hf hnorm hne n hn
  have hadm : Krzyz.Published.Class f :=
    ⟨hf, fun z hz => ⟨norm_pos_iff.mpr (hne z hz), hnorm z hz⟩⟩
  simpa only [Krzyz.coeff, norm_div, Complex.norm_natCast] using
    (Krzyz.closed_bound hn hadm).1
