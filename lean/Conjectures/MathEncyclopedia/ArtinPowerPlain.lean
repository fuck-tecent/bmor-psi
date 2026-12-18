import Mathlib
import Conjectures.Erdos.Beal55SplitPrimeEstimate
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh
import Conjectures.QuadraticPrimes.FiSingleBaseArtinAssembly
import Conjectures.MathEncyclopedia.ArtinPowerPlain.Hooley3Main

/-!
Hooley (1967) conditional proof of Artin's primitive root conjecture under ERH,
instantiated unconditionally via the verified ERH/Chebotarev theorem
`Conjectures.Erdos.Beal55SplitPrimeEstimate`, `Conjectures.Erdos.Beal55KummerRealization`,
`Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh`, and
`Conjectures.QuadraticPrimes.FiSingleBaseArtinAssembly`.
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

theorem Conjectures.MathEncyclopedia.ArtinPowerPlain : (by
  classical
  exact
    ∀ b m : ℕ, (∀ u v : ℕ, 1 < u → b ≠ v^u) → 1 < m → Odd m →
      let d := b.factorization.prod (fun p e : ℕ => p^(e % 2))
      d % 4 ≠ 1 →
      let a : ℤ := ↑(b^m)
      let rate := fun N : ℕ =>
        let P := (Finset.range N).filter Nat.Prime
        ((P.filter (fun p => orderOf (a : ZMod p) = p-1)).card : ℝ) / P.card
      let A := ∏' p : Nat.Primes, (1 - 1 / ((p.val:ℝ)*(p.val-1)))
      let B := ∏ p ∈ m.primeFactors, (p:ℝ)*(p-2)/(p^2-(p:ℝ)-1)
      Filter.Tendsto rate Filter.atTop (nhds (A*B))) := by
  exact ArtinHooleyArtinPowerPlain.artin_power_plain
    beal55_split_hyp
    Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh
    Conjectures.QuadraticPrimes.FiSingleBaseArtinAssembly.2.1
