import Mathlib
import Conjectures.Goldbach.Pillai1929Erdos1935TotientValueDistribution.ShiftedPrime
import Conjectures.Goldbach.Pillai1929Erdos1935TotientValueDistribution.Upper

/-!
# Pillai (1929) / Erdős (1935) Totient Value Distribution Theorem

Proves that the number `V(X) = #{m ∈ [1, X] : ∃ n ≥ 1, φ(n) = m}` of distinct totient values
up to `X` satisfies `X / (log X)^(1 + ε) ≤ V(X) ≤ X / (log X)^(1 - ε)` for all `ε > 0` and
all sufficiently large `X`.

Reuses verified community modules:
- `Conjectures.Goldbach.GrhProgressionError` (together with `Main`'s `LFunction_eq_zero_re`)
- `Conjectures.Goldbach.ExplicitPsiSubTheta`
- `Conjectures.Cuts.Refute381823bab84c203ff962aeb2` (Mertens' second theorem)
-/

theorem Conjectures.Goldbach.Pillai1929Erdos1935TotientValueDistribution : (letI := Classical.propDecidable;
∀ ε : ℝ, 0 < ε →
  ∃ X0 : ℕ, 3 ≤ X0 ∧
    ∀ X : ℕ, X0 ≤ X →
      ((X : ℝ) / ((Real.log (X : ℝ)) ^ (1 + ε))) ≤
        (((Finset.Icc 1 X).filter (fun m : ℕ => ∃ n : ℕ, 1 ≤ n ∧ Nat.totient n = m)).card : ℝ) ∧
      (((Finset.Icc 1 X).filter (fun m : ℕ => ∃ n : ℕ, 1 ≤ n ∧ Nat.totient n = m)).card : ℝ) ≤
        ((X : ℝ) / ((Real.log (X : ℝ)) ^ (1 - ε)))) := by
  let _ := Classical.propDecidable
  intro ε hε
  obtain ⟨X1, hX1, hlo⟩ := PillaiErdosTotient.lower_bound_totient_values ε hε
  obtain ⟨X2, hX2, hhi⟩ := PillaiErdosTotient.upper_bound_totient_values ε hε
  refine ⟨max X1 X2, le_trans hX1 (le_max_left X1 X2), fun X hX => ?_⟩
  exact ⟨hlo X (le_trans (le_max_left X1 X2) hX), hhi X (le_trans (le_max_right X1 X2) hX)⟩
