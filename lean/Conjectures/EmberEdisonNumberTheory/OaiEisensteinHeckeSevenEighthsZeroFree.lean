import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3
import Conjectures.EmberEdisonNumberTheory.OaiHeckeIdealResidueCoefficients
import Conjectures.EmberEdisonNumberTheory.OaiHeckeRightHalfFromOpenStrip
import Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeIdelicContinuation
import Conjectures.EmberEdisonNumberTheory.OaiErhHeckeOpenStripNonvanishing

/- Uses the Eisenstein Hecke and ERH theories of OpenAI/math at
0a7d702ba75db81ba09de7600adeefcd637588c1. SPDX-License-Identifier: Apache-2.0. -/

namespace OAI.SevenEighths.PortedHeckeNonvanishing

noncomputable section

open NumberField Filter OAI.NumberTheory.Transcendence.Arith
open scoped Topology

private abbrev EisensteinField := CyclotomicField 3 ℚ

theorem eisenstein (M : Ideal (𝓞 EisensteinField)) (hM : M ≠ ⊥)
    (χ : MulChar (𝓞 EisensteinField ⧸ M) ℂ)
    (hχ : ∀ u : (𝓞 EisensteinField)ˣ, χ (Ideal.Quotient.mk M (u : 𝓞 EisensteinField)) = 1) :
    ∃ (a : Ideal (𝓞 EisensteinField) →*₀ ℂ) (L : ℂ → ℂ),
      (∀ z : 𝓞 EisensteinField, z ≠ 0 → a (Ideal.span {z}) = χ (Ideal.Quotient.mk M z)) ∧
      MeromorphicNFOn L Set.univ ∧
      (∀ s : ℂ, (s ≠ 1 ∨ χ ≠ 1) → AnalyticAt ℂ L s) ∧
      (∀ s : ℂ, 1 < s.re → HasSum
        (fun I : Ideal (𝓞 EisensteinField) => a I * (I.absNorm : ℂ) ^ (-s)) (L s)) ∧
      ∀ s : ℂ, (7 / 8 : ℝ) < s.re → (s ≠ 1 ∨ χ ≠ 1) → L s ≠ 0 := by
  classical
  letI : IsPrincipalIdealRing (𝓞 EisensteinField) := IsCyclotomicExtension.Rat.three_pid _
  letI : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  obtain ⟨a, ψ, S, ha, hNonprincipal, hSum⟩ :=
    Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeIdelicContinuation M hM χ hχ
  have hNoPole (s : ℂ) (hpole : s ≠ 1 ∨ χ ≠ 1) : s ≠ 1 ∨ ψ ≠ 1 := hpole.imp id hNonprincipal
  refine ⟨a, ψ.L S, ha, ψ.L_meromorphicNFOn S,
    fun s h => ψ.L_analyticAt S (fun hp => (hNoPole s h).resolve_right (fun h' => h' hp)), hSum, ?_⟩
  intro s hs hpole
  exact Conjectures.EmberEdisonNumberTheory.OaiHeckeRightHalfFromOpenStrip
    Conjectures.EmberEdisonNumberTheory.OaiErhHeckeOpenStripNonvanishing
    EisensteinField ψ S s (by linarith) (hNoPole s hpole)

end

end OAI.SevenEighths.PortedHeckeNonvanishing

open OAI.NumberTheory.Transcendence.Arith

theorem Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeSevenEighthsZeroFree :
    let K := CyclotomicField 3 ℚ
      let O := NumberField.RingOfIntegers K
      ∀ (M : Ideal O), M ≠ ⊥ → ∀ (χ : MulChar (O ⧸ M) ℂ),
      (∀ u : Oˣ, χ (Ideal.Quotient.mk M (u : O)) = 1) →
      ∃ (a : Ideal O →*₀ ℂ) (L : ℂ → ℂ),
        (∀ z : O, z ≠ 0 → a (Ideal.span {z}) = χ (Ideal.Quotient.mk M z)) ∧
        MeromorphicNFOn L Set.univ ∧
        (∀ s : ℂ, (s ≠ 1 ∨ χ ≠ 1) → AnalyticAt ℂ L s) ∧
        (∀ s : ℂ, 1 < s.re → HasSum
          (fun I : Ideal O => a I * (I.absNorm : ℂ) ^ (-s)) (L s)) ∧
        ∀ s : ℂ, (7 / 8 : ℝ) < s.re → (s ≠ 1 ∨ χ ≠ 1) → L s ≠ 0 := by
  intro K O M hM χ hχ
  exact OAI.SevenEighths.PortedHeckeNonvanishing.eisenstein M hM χ hχ
