import Mathlib

namespace Conjectures.Goldbach.SynthB51LinnikDispersionKloostermanLevelThresholdAux

theorem disp (theta delta eps X Q : ℝ) (hd2 : delta < 1 / 2) (he : 0 < eps) (hX : 1 < X)
    (hQ : 0 < Q) (hQle : Q ≤ X ^ (((1 / 2 - theta) / (1 / 2 - delta)) - eps)) :
    X ^ (1 / 2 + theta) * Q ^ (1 / 2 - delta) ≤ X ^ (1 - (1 / 2 - delta) * eps) ∧
      X ^ (1 - (1 / 2 - delta) * eps) < X := by
  have hX0 : 0 < X := by linarith
  have ha : 0 < 1 / 2 - delta := by linarith
  refine ⟨?_, ?_⟩
  · have h1 : Q ^ (1 / 2 - delta) ≤ (X ^ ((1 / 2 - theta) / (1 / 2 - delta) - eps)) ^ (1 / 2 - delta) :=
      Real.rpow_le_rpow hQ.le hQle ha.le
    rw [← Real.rpow_mul hX0.le] at h1
    have e : ((1 / 2 - theta) / (1 / 2 - delta) - eps) * (1 / 2 - delta) =
        (1 / 2 - theta) - (1 / 2 - delta) * eps := by
      have hne := ha.ne'
      rw [sub_mul, div_mul_cancel₀ _ hne]
      ring
    rw [e] at h1
    calc X ^ (1 / 2 + theta) * Q ^ (1 / 2 - delta)
        ≤ X ^ (1 / 2 + theta) * X ^ ((1 / 2 - theta) - (1 / 2 - delta) * eps) :=
          mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hX0.le _)
      _ = X ^ (1 - (1 / 2 - delta) * eps) := by
          rw [← Real.rpow_add hX0]
          congr 1
          ring
  · have h2 : X ^ (1 - (1 / 2 - delta) * eps) < X ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hX (by nlinarith [mul_pos ha he])
    rwa [Real.rpow_one] at h2

end Conjectures.Goldbach.SynthB51LinnikDispersionKloostermanLevelThresholdAux

theorem Conjectures.Goldbach.SynthB51LinnikDispersionKloostermanLevelThreshold : (letI := Classical.propDecidable;
∀ (theta delta eps X Q : ℝ),
  0 < theta → theta < 1 / 2 → 0 < delta → delta < 1 / 2 →
  0 < eps → 1 < X → 0 < Q →
  Q ≤ X ^ (((1 / 2 - theta) / (1 / 2 - delta)) - eps) →
  X ^ (1 / 2 + theta) * Q ^ (1 / 2 - delta) ≤ X ^ (1 - (1 / 2 - delta) * eps) ∧
  X ^ (1 - (1 / 2 - delta) * eps) < X ∧
  (((1 : ℝ) / 2 - 7 / 64) / ((1 : ℝ) / 2 - 1 / 12) = 15 / 16)) := by
  intro theta delta eps X Q hth hth2 hd hd2 he hX hQ hQle
  have h := Conjectures.Goldbach.SynthB51LinnikDispersionKloostermanLevelThresholdAux.disp theta delta eps X Q hd2 he hX hQ hQle
  exact ⟨h.1, h.2, by norm_num⟩
