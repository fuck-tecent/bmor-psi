import Conjectures.Goldbach.RefinedChenCount17693.DuetPrimeCover

/-!
# Explicit eventual bounds for the ordered prime pair pool and its transition bands

SPDX-License-Identifier: Apache-2.0
-/
namespace DuetMass
open Finset Filter
open scoped Classical

namespace Prime

/-- Combine the two logarithmic weights on large products with the reciprocal
bound for small products. The full set is counted before any prime test on
the remaining summand. -/
theorem total (S : ℕ → Finset (ℕ × ℕ)) (P : ℕ → Finset ℕ) {R C : ℝ}
    (hS : ∀ N, S N ⊆ pool N)
    (hP : ∀ N : ℕ, 1 < (N:ℝ) → ∀ v ∈ S N, Heavy N v → v.1 ∈ P N ∧ v.2 ∈ P N)
    (hr : ∀ᶠ N : ℕ in atTop, harmonic (P N) ≤ R)
    (hc : 2*(10001/10000)*R + 1/20000 ≤ (99999/100000)*C) :
    ∀ᶠ N : ℕ in atTop, ((S N).card:ℝ) ≤ C*(N:ℝ)/Real.log N := by
  filter_upwards [theta_eventually, full_eventually, small_eventually, hr,
    eventually_gt_atTop (1:ℕ)] with N hθ hf hs hR hn
  have hN : 1 < (N:ℝ) := by exact_mod_cast hn
  have hlog := Real.log_pos hN
  have hlarge := (large_bound (zero_lt_one.trans hN) hθ (S N) (hS N) (P N)
    (hP N hN)).trans (mul_le_mul_of_nonneg_left hR (by positivity))
  have hthin := (mul_le_mul_of_nonneg_right
    (small_bound hN (S N) (hS N) (hf.trans (by norm_num))) hlog.le).trans hs
  have hsplit :
      (((S N).filter (Heavy N)).card:ℝ) + (((S N).filter fun v => ¬ Heavy N v).card:ℝ) =
        ((S N).card:ℝ) := by
    exact_mod_cast card_filter_add_card_filter_not (s := S N) (p := Heavy N)
  rw [le_div_iff₀ hlog, ← hsplit]
  have hn0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  linarith only [hlarge,hthin,mul_le_mul_of_nonneg_right hc hn0,hn0]

end Prime

/-- Ordered pairs of primes, including equal factors. -/
theorem pool_bound : ∀ᶠ N : ℕ in atTop,
    ((pool N).card:ℝ) ≤ (565/1000)*(N:ℝ)/Real.log N :=
  Prime.total pool Prime.full (fun _ => Subset.rfl)
    (fun _ hN _ hv _ => Prime.full_cover hN hv) Prime.full_eventually (by norm_num)

/-- The transition predicate tests only the second coordinate, with closed endpoints. -/
theorem belt_bound : ∀ᶠ N : ℕ in atTop,
    ((belt N).card:ℝ) ≤ (109/1000)*(N:ℝ)/Real.log N :=
  Prime.total belt Prime.fringe (fun _ => filter_subset _ _)
    (fun _ hN _ hv hh => Prime.fringe_cover hN hv hh) Prime.fringe_eventually (by norm_num)

end DuetMass
