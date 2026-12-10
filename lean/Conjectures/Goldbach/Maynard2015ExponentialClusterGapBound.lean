import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.Maynard2015ExponentialClusterGapBound.Assembly

theorem Conjectures.Goldbach.Maynard2015ExponentialClusterGapBound : (letI := Classical.propDecidable;
∃ C_cl : ℝ, 0 < C_cl ∧
  ∀ (m N₀ : ℕ), 1 ≤ m →
    ∃ y : ℕ, N₀ ≤ y ∧
      m + 1 ≤
        (((Finset.Icc y
            (y + ⌊C_cl * ((m : ℝ) ^ 3) * Real.exp (4 * (m : ℝ))⌋₊)).filter
          (fun p : ℕ => p.Prime)).card)) := by
  exact MaynardExpCluster.maynard_cluster_of_grh_and_schoenfeld
    (Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re)
    (Conjectures.Goldbach.RhSchoenfeldPsi fun s hs hne1 => by
      simpa only [DirichletCharacter.LFunction_modOne_eq] using
        LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hne1))
