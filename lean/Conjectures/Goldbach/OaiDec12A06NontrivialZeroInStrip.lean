import Mathlib

theorem Conjectures.Goldbach.OaiDec12A06NontrivialZeroInStrip : (by
  classical
  exact
    ∀ {s : ℂ}, ∀ (hz : riemannZeta s = 0)
        (hnt : ¬ ∃ n : ℕ, s = -2 * (n + 1)), 0 < s.re ∧ s.re < 1) := by
  intro s hz hnt
  constructor
  · by_contra h
    push_neg at h
    exact hnt ((riemannZeta_eq_zero_iff_of_re_nonpos h).mp hz)
  · by_contra h
    push_neg at h
    exact riemannZeta_ne_zero_of_one_le_re h hz
