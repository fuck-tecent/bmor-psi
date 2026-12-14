import Mathlib
import Main

/-
SPDX-License-Identifier: Apache-2.0
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/SieveParity/ZeroZ0ChenWeightedLiouville.lean#L373
-/

theorem Conjectures.EmberEdisonNumberTheory.VisioNonnegativeSmoothWeightObstruction :
    (∀ {θ θ_sw M_W : ℝ},
  0 < θ → 0 < θ_sw → 2 / θ ≤ M_W →
  (2 / θ_sw) * (M_W / 2 - 1) < M_W / 2 →
  2 < 2 * θ + θ_sw ∧
    (θ_sw = θ → 2 / 3 < θ) ∧
    (θ_sw = 139 / 228 → 317 / 456 < θ)) := by
  intro θ θ_sw M_W hθ hθ_sw hMW hstrict
  have hmain : 2 < 2 * θ + θ_sw := by
    by_cases h2 : 2 ≤ θ_sw
    · linarith
    · have hpos : 0 < 2 - θ_sw := by linarith
      have hmul : 2 * (M_W / 2 - 1) < θ_sw * (M_W / 2) := by
        have h1 := mul_lt_mul_of_pos_left hstrict hθ_sw
        have hne : θ_sw ≠ 0 := ne_of_gt hθ_sw
        have hcancel : θ_sw * ((2 / θ_sw) * (M_W / 2 - 1)) = 2 * (M_W / 2 - 1) := by
          field_simp [hne]
        linarith
      have hbound : (2 - θ_sw) * M_W < 4 := by linarith
      have hscale : (2 - θ_sw) * (2 / θ) ≤ (2 - θ_sw) * M_W :=
        mul_le_mul_of_nonneg_left hMW hpos.le
      have hlt4 : (2 - θ_sw) * (2 / θ) < 4 := lt_of_le_of_lt hscale hbound
      have hmulθ : 2 * (2 - θ_sw) < 4 * θ := by
        have h2' := mul_lt_mul_of_pos_right hlt4 hθ
        have hne : θ ≠ 0 := ne_of_gt hθ
        have hcancel : (2 - θ_sw) * (2 / θ) * θ = 2 * (2 - θ_sw) := by
          field_simp [hne]
        linarith
      linarith
  exact ⟨hmain, fun h => by linarith, fun h => by linarith⟩
