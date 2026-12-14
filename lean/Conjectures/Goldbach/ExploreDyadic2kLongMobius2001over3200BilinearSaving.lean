import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

theorem Conjectures.Goldbach.ExploreDyadic2kLongMobius2001over3200BilinearSaving : (letI := Classical.propDecidable;
∀ (k : ℕ) (C δ ε : ℝ) (a G_long : ℕ → ℂ),
  2 ≤ k → 0 ≤ C → 0 < δ → 0 < ε → ε < ((2001 : ℝ) / 3200) →
  let H : ℕ := 2 ^ k;
  let E : ℕ := Nat.floor ((H : ℝ) ^ (((2001 : ℝ) / 3200) - ε));
  (∀ e ∈ Finset.Icc 1 E, ‖a e‖ ≤ 1) →
  (∀ e ∈ Finset.Icc 1 E, ‖G_long e‖ ≤ C * ((H : ℝ) ^ (1 - δ))) →
  ‖∑ e ∈ Finset.Icc 1 E, a e * G_long e‖ ^ 2 ≤
    (C ^ 2) * ((H : ℝ) ^ (2 - 2 * δ + ((2001 : ℝ) / 3200) - ε)) * (E : ℝ)) := by
  classical
  intro k C δ ε a G_long hk hC hδ hε hεu
  dsimp only
  intro ha hG
  let H : ℕ := 2 ^ k
  let t : ℝ := (2001 : ℝ) / 3200 - ε
  let E : ℕ := Nat.floor ((H : ℝ) ^ t)
  let B : ℝ := C * ((H : ℝ) ^ (1 - δ))
  have hH : (0 : ℝ) < H := by
    dsimp [H]
    positivity
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hE : (E : ℝ) ≤ (H : ℝ) ^ t := by
    exact Nat.floor_le (by positivity)
  have hcard : (Finset.Icc 1 E).card = E := by
    simp
  have hsum : ‖∑ e ∈ Finset.Icc 1 E, a e * G_long e‖ ≤ (E : ℝ) * B := by
    calc
      ‖∑ e ∈ Finset.Icc 1 E, a e * G_long e‖ ≤
          ∑ e ∈ Finset.Icc 1 E, ‖a e * G_long e‖ := norm_sum_le _ _
      _ ≤ ∑ e ∈ Finset.Icc 1 E, B := by
        apply Finset.sum_le_sum
        intro e he
        rw [norm_mul]
        calc
          ‖a e‖ * ‖G_long e‖ ≤ 1 * B :=
            mul_le_mul (ha e he) (hG e he) (norm_nonneg _) (by norm_num)
          _ = B := one_mul _
      _ = (E : ℝ) * B := by simp [hcard]
  have hsq : ‖∑ e ∈ Finset.Icc 1 E, a e * G_long e‖ ^ 2 ≤
      ((E : ℝ) * B) ^ 2 := by
    nlinarith [norm_nonneg (∑ e ∈ Finset.Icc 1 E, a e * G_long e)]
  have hpow : ((H : ℝ) ^ (1 - δ)) ^ 2 * (H : ℝ) ^ t =
      (H : ℝ) ^ (2 - 2 * δ + (2001 : ℝ) / 3200 - ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hH), ← Real.rpow_add hH]
    congr 1
    dsimp [t]
    ring
  calc
    ‖∑ e ∈ Finset.Icc 1 E, a e * G_long e‖ ^ 2 ≤ ((E : ℝ) * B) ^ 2 := hsq
    _ ≤ (C ^ 2) * (((H : ℝ) ^ (1 - δ)) ^ 2 * (H : ℝ) ^ t) * (E : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hE ((by positivity) : 0 ≤ (E : ℝ) * B ^ 2)
      dsimp [B] at hm ⊢
      nlinarith [hm]
    _ = (C ^ 2) * ((H : ℝ) ^ (2 - 2 * δ + (2001 : ℝ) / 3200 - ε)) * (E : ℝ) := by
      rw [hpow]
