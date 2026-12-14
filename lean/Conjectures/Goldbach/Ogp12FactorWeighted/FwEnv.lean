import Conjectures.Goldbach.Ogp12FiWeighted.Asymptotic
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPSpec
import Conjectures.Goldbach.Ogp12FactorWeighted.FwPLoss
import Conjectures.Goldbach.Ogp12FactorWeighted.FwSBand

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

lemma fw_band_uniform (α : ℝ) (j : ℕ) : ∀ᶠ X : ℝ in atTop, ∀ A : ℝ, 0 < A → X ^ (1 / 2 : ℝ) ≤ A ^ 2 →
    diskSaving ((Real.log X ^ j) ^ 320) ((Real.log X ^ j) ^ 320 / A)
      (A ^ 2 / (Real.log X ^ j) ^ 1000) (fwBand X α A) := by
  obtain ⟨N, hn⟩ := eventually_atTop.mp (band_saving (2 * j * 320) (2 * j * 1000))
  have ht := tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [eventually_gt_atTop 1, log_large 4, ht.eventually (eventually_ge_atTop N)] with X hx hl hN
  intro A ha ha'
  have hs := hn (A ^ 2) (hN.trans ha') true (fwLargeCut X α) ⌊A ^ 2⌋₊ (Nat.floor_le (sq_nonneg _))
  have hl₁ := Real.log_le_log (by positivity) ha'
  rw [Real.log_rpow (by linarith : 0 < X)] at hl₁
  have hl₂ : 0 < Real.log (A ^ 2) := by linarith
  have hl₃ : Real.log X ≤ Real.log (A ^ 2) ^ 2 := by nlinarith
  have hl₄ (i : ℕ) : (Real.log X ^ j) ^ i ≤ Real.log (A ^ 2) ^ (2 * j * i) := by
    rw [pow_mul, pow_mul]; gcongr
  rw [Real.sqrt_sq ha.le] at hs
  intro u hu hu' a b x y hx hy
  exact (hs u hu (hu'.trans (hl₄ _)) a b x y (hx.trans (div_le_div_of_nonneg_right (hl₄ _) ha.le))
    (hy.trans (div_le_div_of_nonneg_right (hl₄ _) ha.le))).trans
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (hl₄ _))

lemma fw_wide_div {δ : ℝ} (hd : 0 < δ) : ∀ᶠ X : ℝ in atTop,
    ∀ n : ℕ, 0 < n → (n : ℝ) ≤ X^1000 → tau n ≤ X ^ δ := by
  have ht : Tendsto (fun x : ℝ => x ^ (1000 : ℕ)) atTop atTop :=
    tendsto_pow_atTop (by decide)
  filter_upwards [eventually_gt_atTop 1,
    ht.eventually (small_divisors (show 0 < δ / 1000 by positivity))] with X hx h
  have he : (X ^ (1000:ℕ)) ^ (δ / 1000) = X ^ δ := by
    rw [← Real.rpow_natCast_mul (by linarith : 0 ≤ X)]
    congr 1
    push_cast
    ring
  rwa [← he]

structure FwEnv (X α δ G F L : ℝ) : Prop where
  size : 1 ≤ X
  logs : 1 ≤ Real.log X
  fine : 2 ≤ G
  million : 1000000 ≤ G
  logG : 1 + Real.log X ≤ G
  cutoff : G ^ 4 ≤ L
  save : G ^ 100 ≤ L
  full : G ^ 1000 = L
  large : 1000000 ≤ L
  big : L ^ 1000 ≤ F
  scale : F = X ^ δ
  loss : (G^8)^3 * (L^100)^(4*Real.log (G^8) / Real.log 2) ≤ F
  wide : ∀ u : ℕ, 0 < u → (u : ℝ) ≤ X^1000 → tau u ≤ F
  spec : ∃ C : ℝ, 0 ≤ C ∧ C ≤ G ∧ PDisp.Spec C
  minor : ∀ u : ℕ, 0 < u → (u : ℝ) ≤ X → tau u ≤ F
  quarter : ∀ u : ℕ, 0 < u → (u : ℝ) ≤ X → tau u ^ 4 ≤ L * u
  log : 66 * Real.log X ≤ L
  physical : physLoss X ≤ L * X
  major : ∀ A : ℝ, 0 < A → X ^ (1 / 2 : ℝ) ≤ A ^ 2 → diskSaving (L ^ 320) (L ^ 320 / A)
    (A ^ 2 / L ^ 1000) (fwBand X α A)


end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
