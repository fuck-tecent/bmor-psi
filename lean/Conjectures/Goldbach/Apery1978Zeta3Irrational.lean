import Conjectures.Goldbach.Apery1978Zeta3Irrational.ZetaThreeC

theorem Conjectures.Goldbach.Apery1978Zeta3Irrational : (letI := Classical.propDecidable;
Irrational (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ 3))) := by
  letI := Classical.propDecidable
  have h := PolylogBeukers.zeta_three_irrational
  rw [PolylogBeukers.Bridge.riemannZeta_three_eq_ofReal] at h
  exact h
