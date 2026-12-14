import Mathlib
import Main
import Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.GRay.Scale
import Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.GRay.Decay

/-
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/tree/ac3ddfb89ad29579bfb398e213a45e9999dfe493/k2/ChenRay
Adapted for Goldbach Proofs.
-/

open scoped BigOperators

namespace Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Entry

open Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.GRay Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Rosser

theorem item_mass_eq {Z lo hi : ℝ} (hZ : 0 < Z) (hlo : 0 < lo) (h : lo < hi) :
    Item.g (labItem Z lo hi) = 1 - lo / hi := by
  unfold Item.g labItem
  rw [chain_g (labItem_chain hZ hlo h).1]
  field_simp [hlo.ne', (hlo.trans h).ne']

theorem window_mass_eq {Z : ℝ} (hZ : 0 < Z) {e : ℕ → ℝ}
    (he : StrictAnti e) (hpos : ∀ j, 0 < e j) :
    ∀ (m i : ℕ), gsum (labs Z e i m) =
      ∑ j ∈ Finset.range m, (1 - e (i + j + 1) / e (i + j))
  | 0, i => by simp [gsum, labs]
  | m + 1, i => by
    have hs : e (i + 1) < e i := he (Nat.lt_succ_self i)
    simp only [gsum, labs, List.map_cons, List.sum_cons]
    change Item.g (labItem Z (e (i + 1)) (e i)) + gsum (labs Z e (i + 1) m) = _
    rw [item_mass_eq hZ (hpos _) hs, window_mass_eq hZ he hpos m (i + 1),
      Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hj : i + 1 + j = i + (j + 1) := by omega
    rw [hj]

end Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Entry

theorem Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale :
    (∀ (Z : ℝ) (e : ℕ → ℝ) (m i : ℕ),
  0 < Z → StrictAnti e → (∀ j, 0 < e j) →
  (∑ j ∈ Finset.range m, (1 - e (i + j + 1) / e (i + j))) ≤
    Real.log (e i / e (i + m))) := by
  intro Z e m i hZ he hpos
  rw [← Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.Entry.window_mass_eq hZ he hpos m i]
  exact Conjectures.EmberEdisonNumberTheory.ChenrayGrayScale.GRay.sum_g_labs_le hZ he hpos m i
