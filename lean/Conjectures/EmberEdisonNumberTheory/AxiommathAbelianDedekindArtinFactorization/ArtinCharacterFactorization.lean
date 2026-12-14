import Conjectures.EmberEdisonNumberTheory.AxiommathArtinPrimeValueOverBase.PrimeArtinValue
import Conjectures.EmberEdisonNumberTheory.AxiommathArtinPrimeWeightExtension.IdealPrimeWeights
import Conjectures.EmberEdisonNumberTheory.AxiommathAbelianDedekindFactorization.GaloisCharacterFactorization

/-
SPDX-License-Identifier: Apache-2.0
Artin factorization using the adapted local polynomial and ideal weights.
https://github.com/AxiomMath/DedekindZetaZeroFree/blob/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4/DedekindZetaZeroFree/LFunctions/Dedekind/GaloisCharacterFactorization.lean
-/

namespace DedekindZetaZeroFree.AbelianQuotient

open IsDedekindDomain
open scoped NumberField BigOperators

local instance (K L : Type*) [Field K] [Field L] [Algebra K L]
    [IsAbelianGalois K L] : CommGroup (L ≃ₐ[K] L) :=
  { (inferInstance : Group (L ≃ₐ[K] L)) with
    mul_comm := fun σ τ => mul_comm' σ τ }

private theorem exists_upstairsHeightOnePrime
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    (p : HeightOneSpectrum (𝓞 K)) :
    ∃ W : HeightOneSpectrum (𝓞 L), W.asIdeal.LiesOver p.asIdeal := by
  obtain ⟨Q⟩ := Ideal.nonempty_primesOver (R := 𝓞 K) (S := 𝓞 L) p.asIdeal
  exact ⟨⟨Q.1, Q.2.1, Ideal.ne_bot_of_mem_primesOver p.ne_bot Q.2⟩, Q.2.2⟩

theorem abelianDedekindArtinFactorization
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] :
    ∃ w : ComplexDual (L ≃ₐ[K] L) → (Ideal (𝓞 K) →*₀ ℂ),
      (∀ (ρ : ComplexDual (L ≃ₐ[K] L))
        (p : HeightOneSpectrum (𝓞 K)) (W : HeightOneSpectrum (𝓞 L)),
        W.asIdeal.LiesOver p.asIdeal → w ρ p.asIdeal = primeArtinValue ρ W) ∧
      (∀ ρ I, ‖w ρ I‖ ≤ 1) ∧
      (∀ s : ℂ, 1 < s.re → NumberField.dedekindZeta L s =
        ∏ ρ : ComplexDual (L ≃ₐ[K] L), ∑' I : Ideal (𝓞 K),
          w ρ I * (Ideal.absNorm I : ℂ) ^ (-s)) := by
  classical
  choose W hW using exists_upstairsHeightOnePrime K L
  let a (ρ : ComplexDual (L ≃ₐ[K] L)) (p : HeightOneSpectrum (𝓞 K)) : ℂ :=
    primeArtinValue ρ (W p)
  have ha (ρ : ComplexDual (L ≃ₐ[K] L)) (p : HeightOneSpectrum (𝓞 K)) :
      ‖a ρ p‖ ≤ 1 :=
    primeArtinValue_norm_le_one K L ρ (W p)
  choose w hw using fun ρ => idealPrimeWeightExtension K (a ρ) (ha ρ)
  have hprime (ρ : ComplexDual (L ≃ₐ[K] L)) (p : HeightOneSpectrum (𝓞 K))
      (Q : HeightOneSpectrum (𝓞 L)) (hQ : Q.asIdeal.LiesOver p.asIdeal) :
      w ρ p.asIdeal = primeArtinValue ρ Q :=
    (hw ρ).1 p |>.trans (primeArtinValue_eq_of_liesOver K L ρ p (W p) Q (hW p) hQ)
  refine ⟨w, hprime, fun ρ => (hw ρ).2, fun s hs => ?_⟩
  exact allCharacterFactorizationOfWeights K L (fun ρ I => w ρ I)
    (fun ρ I J => map_mul (w ρ) I J)
    (fun ρ => by rw [← Ideal.one_eq_top]; exact map_one (w ρ))
    (fun ρ => map_zero (w ρ)) (fun ρ => (hw ρ).2) hprime s hs

end DedekindZetaZeroFree.AbelianQuotient
