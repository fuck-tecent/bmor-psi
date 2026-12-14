import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Monotone.Basic

/-
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/tree/ac3ddfb89ad29579bfb398e213a45e9999dfe493/k2/ChenRay
Adapted for Goldbach Proofs.
-/

namespace Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.SieveFunctions

open MeasureTheory intervalIntegral

structure LinearSieveFns (A : ℝ) (F f : ℝ → ℝ) : Prop where
  F_init : ∀ s : ℝ, 1 ≤ s → s ≤ 3 → F s = A / s
  f_init : ∀ s : ℝ, s ≤ 2 → f s = 0
  F_eq : ∀ s : ℝ, 3 ≤ s → s * F s = A + ∫ u in (2 : ℝ)..(s - 1), f u
  f_eq : ∀ s : ℝ, 2 ≤ s → s * f s = ∫ u in (1 : ℝ)..(s - 1), F u
  F_anti : AntitoneOn F (Set.Ici 1)
  f_mono : MonotoneOn f (Set.Ici 1)

end Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.SieveFunctions
