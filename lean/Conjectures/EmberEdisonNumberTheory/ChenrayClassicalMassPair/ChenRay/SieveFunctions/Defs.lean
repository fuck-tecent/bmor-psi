import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Monotone.Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching (release/v3.0 (blob identical to feat/chenray-gray), commit 9cd39507d69a9b9029674950f834f6fdfc7be926).
Source ChenRay.SieveFunctions.Defs (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace ChenrayClassicalMassPair.ChenRay.SieveFunctions

open MeasureTheory intervalIntegral

structure LinearSieveFns (A : ℝ) (F f : ℝ → ℝ) : Prop where
  F_init : ∀ s : ℝ, 1 ≤ s → s ≤ 3 → F s = A / s
  f_init : ∀ s : ℝ, s ≤ 2 → f s = 0
  F_eq : ∀ s : ℝ, 3 ≤ s → s * F s = A + ∫ u in (2 : ℝ)..(s - 1), f u
  f_eq : ∀ s : ℝ, 2 ≤ s → s * f s = ∫ u in (1 : ℝ)..(s - 1), F u
  F_anti : AntitoneOn F (Set.Ici 1)
  f_mono : MonotoneOn f (Set.Ici 1)

end ChenrayClassicalMassPair.ChenRay.SieveFunctions
