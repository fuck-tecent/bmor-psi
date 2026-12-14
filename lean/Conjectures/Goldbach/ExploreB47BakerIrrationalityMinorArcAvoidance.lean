import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.ExploreB47BakerIrrationalityMinorArcAvoidance : (letI := Classical.propDecidable;
∀ (alpha C0 mu X eta : ℝ),
  1 ≤ C0 → 2 ≤ mu → 1 < X → 0 < eta → eta < 1 / (mu + 1) →
  (∀ (p : ℤ) (q : ℕ), 1 ≤ q → 1 / (C0 * (q : ℝ) ^ mu) ≤ |alpha - (p : ℝ) / (q : ℝ)|) →
  (∀ (Q : ℕ) (delta : ℝ), 1 ≤ Q → 0 < delta → delta < 1 / (C0 * (Q : ℝ) ^ mu) →
    ∀ (p : ℤ) (q : ℕ), 1 ≤ q → q ≤ Q → delta < |alpha - (p : ℝ) / (q : ℝ)|) ∧
  (C0 < X ^ (1 - (mu + 1) * eta) →
    X ^ (eta - 1) < 1 / (C0 * (X ^ eta) ^ mu))) := by
  classical
  intro alpha C0 mu X eta hC hmu hX _ _ hirr
  have hCpos : 0 < C0 := lt_of_lt_of_le zero_lt_one hC
  have hXpos : 0 < X := zero_lt_one.trans hX
  constructor
  · intro Q delta _ _ hdelta p q hq hqQ
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    have hqQr : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    have hmupos : 0 ≤ mu := by linarith only [hmu]
    have hd : C0 * (q : ℝ) ^ mu ≤ C0 * (Q : ℝ) ^ mu :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hqpos.le hqQr hmupos) hCpos.le
    have hv : 0 < C0 * (q : ℝ) ^ mu := mul_pos hCpos (Real.rpow_pos_of_pos hqpos _)
    exact hdelta.trans_le ((one_div_le_one_div_of_le hv hd).trans (hirr p q hq))
  · intro hscale
    have hXe : 0 < X ^ (eta - 1) := Real.rpow_pos_of_pos hXpos _
    have hXem : 0 < (X ^ eta) ^ mu :=
      Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hXpos _) _
    apply (lt_div_iff₀ (mul_pos hCpos hXem)).mpr
    calc
      X ^ (eta - 1) * (C0 * (X ^ eta) ^ mu) <
          X ^ (eta - 1) * (X ^ (1 - (mu + 1) * eta) * (X ^ eta) ^ mu) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hscale hXem) hXe
      _ = 1 := by
        rw [← Real.rpow_mul hXpos.le, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
        have hexp : eta - 1 + (1 - (mu + 1) * eta + eta * mu) = 0 := by ring
        rw [hexp, Real.rpow_zero]
