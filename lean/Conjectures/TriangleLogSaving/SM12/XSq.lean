import Conjectures.TriangleLogSaving.SM12.JDefs

open MeasureTheory Set
noncomputable section
namespace Mesh12.Jensen

theorem squash {ι : Type} [Fintype ι] (X : (ι → ℝ) → ℂ)
    (hX : ContinuousOn X (cube ι)) (M : (ι → ℝ) → ℝ)
    (hM : MemLp M 2 (volume.restrict (cube ι))) (S : Set (ι → ℝ))
    (h : ∀ x ∈ cube ι, x ∈ S → ∀ y ∈ cube ι, y ∈ S →
      ‖X x - X y‖ ≤ dist x y * (M x + M y)) :
    ∃ M' : (ι → ℝ) → ℝ, MemLp M' 2 (volume.restrict (cube ι)) ∧
      ∀ x ∈ cube ι, x ∈ S → ∀ y ∈ cube ι, y ∈ S →
        |‖X x‖^2 - ‖X y‖^2| ≤ dist x y * (M' x + M' y) := by
  have hc : IsCompact (cube ι) := isCompact_Icc
  obtain ⟨R, hR⟩ := hc.exists_bound_of_continuousOn hX
  let C := 2 * max R 0
  have hC : 0 ≤ C := mul_nonneg (by norm_num) (le_max_right _ _)
  refine ⟨fun x => C * M x, hM.const_smul C, ?_⟩
  intro x hx hxs y hy hys
  have hsum0 : 0 ≤ ‖X x‖ + ‖X y‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hsum : ‖X x‖ + ‖X y‖ ≤ C := by
    have hRx := (hR x hx).trans (le_max_left R 0)
    have hRy := (hR y hy).trans (le_max_left R 0)
    dsimp [C]
    linarith
  calc
    |‖X x‖^2 - ‖X y‖^2| =
        |‖X x‖ - ‖X y‖| * (‖X x‖ + ‖X y‖) := by
      rw [show ‖X x‖^2 - ‖X y‖^2 = (‖X x‖ - ‖X y‖) * (‖X x‖ + ‖X y‖) by ring,
        abs_mul, abs_of_nonneg hsum0]
    _ ≤ ‖X x - X y‖ * C :=
      mul_le_mul (abs_norm_sub_norm_le _ _) hsum hsum0 (norm_nonneg _)
    _ ≤ (dist x y * (M x + M y)) * C := mul_le_mul_of_nonneg_right (h x hx hxs y hy hys) hC
    _ = dist x y * (C * M x + C * M y) := by ring

end Mesh12.Jensen
