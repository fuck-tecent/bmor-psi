import Conjectures.Goldbach.GmxRoughFifthMass.TailDelay
import Conjectures.Goldbach.GmxRoughFifthMass.BernoulliAtoms
import Conjectures.Goldbach.GmxRoughFifthMass.PrimeCells

/-!
Distribution of the logarithm of the squarefree cost.

On inserting a prime the cell coordinate is divided by the probability
of missing that prime. The delay inequality then gives a lower bound
for the new distribution at every threshold, including its atoms.
-/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Tail
open Atoms Products

/-- Cumulative probability for the supports formed from primes below q. -/
theorem cdf_lower (q : ℕ) (x : ℝ) : F (x / t q) ≤ cdf q x := by
  induction q generalizing x with
  | zero =>
    rw [cdf_initial (by decide)]
    split
    · exact F_le_one _
    · next hx =>
      exact (F_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (le_of_not_ge hx) (t_pos 0).le)).le
  | succ q ih =>
    by_cases h : 3 ≤ q ∧ q.Prime
    · obtain ⟨h3, hp⟩ := h
      rw [t_succ h3 hp, cdf_succ h3 hp]
      refine (delay_scaled x (g_pos h3).le (g_lt_one h3).le (t_pos q)
        (log_shift_le_t h3 hp)).trans ?_
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _) (factor_pos h3).le)
        (mul_le_mul_of_nonneg_left (ih _) (g_pos h3).le)
    · have gap : ∀ p : ℕ, 3 ≤ p → p.Prime → q ≤ p → p < q+1 → False := by
        intro p h3 hp hq hl
        have he : p = q := le_antisymm (Nat.le_of_lt_succ hl) hq
        exact h (he ▸ And.intro h3 hp)
      rw [t, ← V_gap (Nat.le_succ q) gap, cdf, ← expect_gap (Nat.le_succ q) gap]
      exact ih x

/-- Removing the survival factor gives a lower bound on the normalizing sum. -/
theorem reciprocal_lower (q : ℕ) (x : ℝ) :
    F (x / t q) / V q ≤ ∑ s ∈ truncated q x, 1 / Rows.c s := by
  apply (div_le_iff₀' (V_pos q)).mpr
  exact (cdf_lower q x).trans_eq (cdf_eq q x)

end Conjectures.Goldbach.GmxRoughFifthMass.Tail
