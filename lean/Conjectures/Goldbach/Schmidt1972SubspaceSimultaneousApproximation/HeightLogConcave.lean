import Conjectures.Goldbach.Schmidt1972SubspaceSimultaneousApproximation.HeightPrekopaLeindler

/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Authors: Ralf Stephan
Released under the Apache License, Version 2.0. The complete license is included
at lean/Migrated/abc/.lean-packages/mathlib/LICENSE in this repository.
Modified for the Goldbach 4.36 toolchain from the following source revision.
https://github.com/rwst/Subspace-Theorems/tree/d12aa25a9725e8d28c1bfc018c664b7ceb8d35c5
-/

-- Adapted from ArithmeticHeights.LogConcave
section

open MeasureTheory Set

def LogConcave {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ENNReal) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 → ∀ x y, f x ^ a * f y ^ b ≤ f (a • x + b • y)

theorem LogConcave.convex_support {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ENNReal}
    (hf : LogConcave f) : Convex ℝ {x | f x ≠ 0} := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · have hb1 : b = 1 := by rw [← hab, ← ha0, zero_add]
    simpa [← ha0, hb1] using hy
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · have ha1 : a = 1 := by rw [← hab, ← hb0, add_zero]
    simpa [← hb0, ha1] using hx
  refine ne_of_gt (lt_of_lt_of_le ?_ (hf a b ha0 hb0 hab x y))
  refine pos_iff_ne_zero.mpr (mul_ne_zero ?_ ?_)
  · exact fun hc => hx (by simpa [ENNReal.rpow_eq_zero_iff, ha0, ha0.not_gt] using hc)
  · exact fun hc => hy (by simpa [ENNReal.rpow_eq_zero_iff, hb0, hb0.not_gt] using hc)

theorem LogConcave.convex_lt {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ENNReal}
    (hf : LogConcave f) (c : ENNReal) : Convex ℝ {x | c < f x} := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · have hb1 : b = 1 := by rw [← hab, ← ha0, zero_add]
    simpa [← ha0, hb1] using hy
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · have ha1 : a = 1 := by rw [← hab, ← hb0, add_zero]
    simpa [← hb0, ha1] using hx
  refine (lt_min hx hy).trans_le (le_trans ?_ (hf a b ha0 hb0 hab x y))
  calc min (f x) (f y) = min (f x) (f y) ^ (a + b) := by rw [hab, ENNReal.rpow_one]
    _ = min (f x) (f y) ^ a * min (f x) (f y) ^ b :=
        ENNReal.rpow_add_of_nonneg a b ha0.le hb0.le
    _ ≤ f x ^ a * f y ^ b :=
        mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) ha0.le)
          (ENNReal.rpow_le_rpow (min_le_right _ _) hb0.le)

theorem logConcave_indicator {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}
    (hs : Convex ℝ s) (c : ENNReal) : LogConcave (Set.indicator s (fun _ => c)) := by
  intro a b ha hb hab x y
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
        Set.indicator_of_mem (hs hx hy ha.le hb.le hab),
        ← ENNReal.rpow_add_of_nonneg a b ha.le hb.le, hab, ENNReal.rpow_one]
    · simp [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hb]
  · simp [Set.indicator_of_notMem hx, ENNReal.zero_rpow_of_pos ha]

theorem LogConcave.mul {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : E → ENNReal}
    (hf : LogConcave f) (hg : LogConcave g) : LogConcave (f * g) := by
  intro a b ha hb hab x y
  have h1 : (f x * g x) ^ a = f x ^ a * g x ^ a := ENNReal.mul_rpow_of_nonneg _ _ ha.le
  have h2 : (f y * g y) ^ b = f y ^ b * g y ^ b := ENNReal.mul_rpow_of_nonneg _ _ hb.le
  simp only [Pi.mul_apply, h1, h2]
  calc f x ^ a * g x ^ a * (f y ^ b * g y ^ b)
      = f x ^ a * f y ^ b * (g x ^ a * g y ^ b) := by ring
    _ ≤ f (a • x + b • y) * g (a • x + b • y) :=
        mul_le_mul' (hf a b ha hb hab x y) (hg a b ha hb hab x y)

theorem LogConcave.setLIntegral_prod_right {E F : Type*} [MeasurableSpace E] [AddCommGroup E]
    [Module ℝ E] [MeasurableSpace F] [AddCommGroup F] [Module ℝ F] {ν : Measure F}
    (hF : HasPrekopaLeindler ν) {f : E × F → ENNReal} (hf : Measurable f) (hlc : LogConcave f)
    {A : Set F} (hA : MeasurableSet A) (hAc : Convex ℝ A) :
    LogConcave fun x => ∫⁻ y in A, f (x, y) ∂ν := by
  intro a b ha hb hab x₁ x₂
  have hind : ∀ x : E, (∫⁻ y in A, f (x, y) ∂ν)
      = ∫⁻ y, Set.indicator A (fun y => f (x, y)) y ∂ν :=
    fun x => (lintegral_indicator hA _).symm
  have hmeas : ∀ x : E, Measurable (Set.indicator A fun y => f (x, y)) :=
    fun x => (hf.comp measurable_prodMk_left).indicator hA
  simp only [hind]
  refine hF a b ha hb hab _ _ _ (hmeas x₁) (hmeas x₂) (hmeas (a • x₁ + b • x₂)) fun y₁ y₂ => ?_
  by_cases hy₁ : y₁ ∈ A
  · by_cases hy₂ : y₂ ∈ A
    · rw [Set.indicator_of_mem hy₁, Set.indicator_of_mem hy₂,
        Set.indicator_of_mem (hAc hy₁ hy₂ ha.le hb.le hab)]
      exact hlc a b ha hb hab (x₁, y₁) (x₂, y₂)
    · simp [Set.indicator_of_notMem hy₂, ENNReal.zero_rpow_of_pos hb]
  · simp [Set.indicator_of_notMem hy₁, ENNReal.zero_rpow_of_pos ha]

end
