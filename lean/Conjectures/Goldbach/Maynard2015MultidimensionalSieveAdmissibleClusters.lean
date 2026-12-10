import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.R32TaoZieglerPartialSumsets.MultiScaleBlocks
import Conjectures.Goldbach.Maynard2015MultidimensionalSieveAdmissibleClusters.BlockCounting

theorem Conjectures.Goldbach.Maynard2015MultidimensionalSieveAdmissibleClusters : (letI := Classical.propDecidable;
∀ m : ℕ, 1 ≤ m →
  ∃ k₀ : ℕ, m + 1 ≤ k₀ ∧
    ∀ H : Finset ℕ,
      k₀ ≤ H.card →
      (∀ p : ℕ, p.Prime → ((H.image (fun h : ℕ => h % p)).card < p)) →
      ∀ N₀ : ℕ,
        ∃ n : ℕ, N₀ ≤ n ∧
          m + 1 ≤ ((H.filter (fun h : ℕ => (n + h).Prime)).card)) := by
  apply MaynardClusters.of_block_measure TZPS.blockK
  exact TZPS.exists_uniform_block_measure
    (Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re)
