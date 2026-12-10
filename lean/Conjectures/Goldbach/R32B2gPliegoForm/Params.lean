import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.Triples

/-!
Concrete parameters: `v(n) = ⌊n^e⌋`, `u(n) = v(n)/2 + 1`, and the lower bound
`μ_R(n) ≥ (c³/32) n^(e(1-α) + 1 - 2α)`.
-/

namespace PliegoTriples

open Finset Real PliegoProb

/-- Upper end of the small range. -/
noncomputable def vv (e : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ e⌋₊

/-- Lower end of the small range. -/
noncomputable def uu (e : ℝ) (n : ℕ) : ℕ := vv e n / 2 + 1

theorem mu_lower {c α : ℝ} (hc0 : 0 ≤ c) (hα0 : 1 / 2 ≤ α) (hα1 : α < 1) (e : ℝ) (n : ℕ)
    (hv2 : 2 ≤ vv e n) (hv : vv e n < n / 4) :
    c ^ 3 / 32 * (n : ℝ) ^ (e * (1 - α) + (1 - 2 * α)) ≤
      mu (pw c α) (tri (uu e n) (vv e n) n) := by
  set V := vv e n with hV
  have hα : 0 ≤ α := by linarith
  have hu : 1 ≤ uu e n := by unfold uu; omega
  have huv : uu e n ≤ V := by unfold uu; omega
  have h := mu_tri_ge (u := uu e n) (v := V) (n := n) hc0 hα hu huv hv
  refine le_trans ?_ h
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hVr : (2 : ℝ) ≤ V := by exact_mod_cast hv2
  have hV0 : (0 : ℝ) < V := by linarith
  -- floor facts
  have hfl : (n : ℝ) ^ e < V + 1 := by
    rw [hV]; unfold vv; exact Nat.lt_floor_add_one _
  have hVhalf : (n : ℝ) ^ e / 2 ≤ V := by linarith
  have hA : (V : ℝ) / 2 ≤ ((V + 1 - uu e n : ℕ) : ℝ) := by
    have : V ≤ 2 * (V + 1 - uu e n) := by unfold uu; omega
    have : (V : ℝ) ≤ 2 * ((V + 1 - uu e n : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hB : (n : ℝ) / 8 ≤ ((n / 4 / 2 + 1 : ℕ) : ℝ) := by
    have : n ≤ 8 * (n / 4 / 2 + 1) := by omega
    have : (n : ℝ) ≤ 8 * ((n / 4 / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have hc3 : 0 ≤ c * (V : ℝ) ^ (-α) * (c * (n : ℝ) ^ (-α)) ^ 2 := by positivity
  calc c ^ 3 / 32 * (n : ℝ) ^ (e * (1 - α) + (1 - 2 * α))
      = c ^ 3 / 32 * ((n : ℝ) ^ e) ^ (1 - α) * (n : ℝ) ^ (1 - 2 * α) := by
        rw [← rpow_mul hn0.le, rpow_add hn0]; ring
    _ ≤ c ^ 3 / 16 * (V : ℝ) ^ (1 - α) * (n : ℝ) ^ (1 - 2 * α) := by
        have h1 : ((n : ℝ) ^ e / 2) ^ (1 - α) ≤ (V : ℝ) ^ (1 - α) :=
          rpow_le_rpow (by positivity) hVhalf (by linarith)
        rw [div_rpow (by positivity) (by norm_num)] at h1
        have h2 : (2 : ℝ) ^ (1 - α) ≤ 2 := by
          have := rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) (show 1 - α ≤ 1 by linarith)
          rwa [rpow_one] at this
        have h2' : (0 : ℝ) < (2 : ℝ) ^ (1 - α) := by positivity
        have h3 : ((n : ℝ) ^ e) ^ (1 - α) / 2 ≤ (V : ℝ) ^ (1 - α) := by
          refine le_trans ?_ h1
          apply div_le_div_of_nonneg_left (by positivity) h2' h2
        have h4 : 0 ≤ c ^ 3 * (n : ℝ) ^ (1 - 2 * α) := by positivity
        nlinarith
    _ = ((V : ℝ) / 2) * ((n : ℝ) / 8) * (c * (V : ℝ) ^ (-α) * (c * (n : ℝ) ^ (-α)) ^ 2) := by
        have e1 : (V : ℝ) ^ (1 - α) = V * (V : ℝ) ^ (-α) := by
          rw [sub_eq_add_neg, rpow_add hV0, rpow_one]
        have e2 : (n : ℝ) ^ (1 - 2 * α) = n * ((n : ℝ) ^ (-α)) ^ 2 := by
          rw [← rpow_natCast, ← rpow_mul hn0.le, show 1 - 2 * α = 1 + (-α * ((2 : ℕ) : ℝ)) by
            push_cast; ring, rpow_add hn0, rpow_one]
        rw [e1, e2]; ring
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ hc3
        exact mul_le_mul hA hB (by positivity) (Nat.cast_nonneg _)

end PliegoTriples
