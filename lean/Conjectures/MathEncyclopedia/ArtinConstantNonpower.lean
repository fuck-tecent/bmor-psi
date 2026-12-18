import Mathlib
import Conjectures.Erdos.Beal55SplitPrimeEstimate
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh
import Conjectures.QuadraticPrimes.FiSingleBaseArtinAssembly
import Conjectures.MathEncyclopedia.ArtinConstantNonpower.Hooley3Main

/-!
Hooley (1967) conditional proof of Artin's primitive root conjecture under ERH,
instantiated unconditionally via the verified ERH/Chebotarev theorem
`Conjectures.Erdos.Beal55SplitPrimeEstimate`, `Conjectures.Erdos.Beal55KummerRealization`,
`Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh`, and
`Conjectures.QuadraticPrimes.FiSingleBaseArtinAssembly`.
-/

private lemma beal55_split_hyp : ArtinHooleyArtinConstantNonpower.Beal55SplitHyp := by
  classical
  obtain ⟨C, hC, h⟩ := Conjectures.Erdos.Beal55SplitPrimeEstimate
  refine ⟨C, hC, fun K _ _ _ X hX => ?_⟩
  have hK := h K X hX
  dsimp only at hK ⊢
  convert hK using 2
  congr 1
  · congr 2; congr 1; congr 1
  · congr 4

theorem Conjectures.MathEncyclopedia.ArtinConstantNonpower : (by
  classical
  exact
    ∀ a u b : ℤ, a = u*b^2 → (∀ (v : ℤ) (j : ℕ), j ≠ 1 → a ≠ v^j) → Squarefree u → u % 4 ≠ 1 →
      let rate := fun N : ℕ =>
        let P := (Finset.range N).filter Nat.Prime
        ((P.filter (fun p => orderOf (a : ZMod p) = p-1)).card : ℝ) / P.card
      let A := ∏' p : Nat.Primes, (1 - 1 / ((p.val:ℝ)*(p.val-1)))
      Filter.Tendsto rate Filter.atTop (nhds (A))) := by
  exact ArtinHooleyArtinConstantNonpower.artin_constant_nonpower
    beal55_split_hyp
    Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh
    Conjectures.QuadraticPrimes.FiSingleBaseArtinAssembly.2.1
