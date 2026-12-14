import Conjectures.Goldbach.ZwsCentral.Part41
import Mathlib

-- Adapted from Zhe Wei (nabla), Higgsinos/goldbach at 8e970333,
-- chen-spectral/lean/Audit.lean and SpectralChen/SharpCount.lean.
-- Use the involution directly on the central window in the target.
open Finset SpectralChen
open scoped Classical

theorem Conjectures.Goldbach.ZwsCentral : (by
  classical
  exact
    let P := fun m : ℕ => Nat.Prime m ∨ ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ m = q*r
    let I := fun N : ℕ => (Finset.range N).filter (fun m : ℕ => N ≤ 4*m ∧ 4*m ≤ 3*N ∧ m.Coprime N)
    let R := fun N : ℕ => ((I N).filter (fun p => p.Prime ∧ P (N-p))).card
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    (N : ℝ) / (74 * Real.log N ^ 2) < (R N : ℝ)) := by
  obtain ⟨M, h⟩ := sharp_count
  refine ⟨M, fun N hn he => ?_⟩
  have hs := h N hn he
  have hc : (R₁ N : ℝ) + R₂ N = (ROut N : ℝ) + RCenter N := by
    exact_mod_cast exact_count N
  rw [hc] at hs
  have hl : (N : ℝ) / (74 * Real.log N ^ 2) ≤
      singularSeries N * N / (74 * Real.log N ^ 2) :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) (singularSeries_lower N))
      (by positivity)
  have bound : (N : ℝ) / (74 * Real.log N ^ 2) < (RCenter N : ℝ) := by
    linarith only [hl, hs]
  refine lt_of_lt_of_le bound (Nat.cast_le.mpr ?_)
  unfold RCenter
  refine card_le_card_of_injOn (fun m => N-m) ?_ ?_
  · intro m hm
    obtain ⟨hc, hp, pn⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨reflect_center hc, pn, ?_⟩
    rw [Nat.sub_sub_self (mem_center.mp hc).1.le]
    exact hp
  · intro x hx y hy hxy
    have hx' := (mem_center.mp (mem_filter.mp hx).1).1
    have hy' := (mem_center.mp (mem_filter.mp hy).1).1
    dsimp at hxy
    omega
