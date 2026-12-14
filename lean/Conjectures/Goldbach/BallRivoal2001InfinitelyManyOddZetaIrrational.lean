import Mathlib
import Conjectures.Goldbach.PolylogBeukersTangHypergeometricIrrationality.InfinitudeB

theorem Conjectures.Goldbach.BallRivoal2001InfinitelyManyOddZetaIrrational : (letI := Classical.propDecidable;
∀ K : ℕ, ∃ k : ℕ, k ≥ K ∧ k ≥ 1 ∧
  Irrational (∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℝ) ^ (2 * k + 1)))) := by
  intro K
  obtain ⟨n, ⟨x, hx, heq⟩, hn⟩ := BallRivoalProof.rivoal_main.exists_gt (K + 1)
  have hz := BallRivoalProof.riemannZeta_nat_eq_zetaReal (j := 2 * n + 1) (by omega)
  have hcast : ((2 * n + 1 : ℕ) : ℂ) = 2 * (n : ℂ) + 1 := by push_cast; ring
  rw [hcast, heq] at hz
  have hxz : x = BallRivoalProof.zetaReal (2 * n + 1) := Complex.ofReal_injective hz
  refine ⟨n, by omega, by omega, ?_⟩
  have hsum : (∑' m : ℕ, (1 : ℝ) / (((m : ℝ) + 1) ^ (2 * n + 1)))
      = BallRivoalProof.zetaReal (2 * n + 1) := rfl
  rw [hsum, ← hxz]
  exact hx
