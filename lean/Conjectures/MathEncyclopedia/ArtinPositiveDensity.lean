import Mathlib
import Conjectures.Erdos.Beal55SplitPrimeEstimate
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh
import Conjectures.QuadraticPrimes.FiSingleBaseArtinAssembly
import Conjectures.MathEncyclopedia.ArtinPowerPlain.Hooley3Main

/-!
Hooley (1967) conditional proof of Artin's primitive root conjecture under ERH,
instantiated unconditionally via the verified ERH/Chebotarev theorem
`Conjectures.Erdos.Beal55SplitPrimeEstimate`,
`Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh`,
`Conjectures.QuadraticPrimes.FiSingleBaseArtinAssembly`, and
`Conjectures.MathEncyclopedia.ArtinPowerPlain.Hooley3Main`.
-/

private lemma beal55_split_hyp : ArtinHooleyArtinPowerPlain.Beal55SplitHyp := by
  classical
  obtain ⟨C, hC, h⟩ := Conjectures.Erdos.Beal55SplitPrimeEstimate
  refine ⟨C, hC, fun K _ _ _ X hX => ?_⟩
  have hK := h K X hX
  dsimp only at hK ⊢
  convert hK using 2
  congr 1
  · congr 2; congr 1; congr 1
  · congr 4

theorem Conjectures.MathEncyclopedia.ArtinPositiveDensity : (by
  classical
  exact
    ∀ a : ℤ, ¬ IsSquare a → a ≠ -1 →
      let rate := fun N : ℕ =>
        let P := (Finset.range N).filter Nat.Prime
        ((P.filter (fun p => orderOf (a : ZMod p) = p-1)).card : ℝ) / P.card
      ∃ x : ℝ, 0 < x ∧ Filter.Tendsto rate Filter.atTop (nhds x)) := by
  exact ArtinHooleyArtinPowerPlain.artin_positive_density
    beal55_split_hyp
    Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh
    Conjectures.QuadraticPrimes.FiSingleBaseArtinAssembly.2.1
