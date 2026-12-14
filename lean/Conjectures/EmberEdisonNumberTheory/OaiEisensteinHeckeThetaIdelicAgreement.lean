import Mathlib
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithThesis3
import Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeThetaIdealSeries
import Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeIdelicContinuation

/- Uses the Hecke continuation of OpenAI/math at
0a7d702ba75db81ba09de7600adeefcd637588c1. SPDX-License-Identifier: Apache-2.0. -/

namespace OAI.SevenEighths.HeckeFamily

open Filter Set OAI.NumberTheory.Transcendence.Arith
open scoped Topology

theorem LFunction_eq_idelic (χ : Character) :
    ∃ (ψ : CFT.Hecke K) (S : Finset (FinPlace K)),
      (χ.residue ≠ 1 → ψ ≠ 1) ∧
      ∀ s : ℂ, s ≠ 0 → (s ≠ 1 ∨ χ.residue ≠ 1) → LFunction χ s = ψ.L S s := by
  classical
  letI : Thesis.LTheory.{0} := Thesis.assemblyStepLTheory
  obtain ⟨a, ψ, S, ha, hNonprincipal, hSum⟩ :=
    Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeIdelicContinuation
      χ.modulus χ.modulus_ne_bot χ.residue χ.unit_trivial
  let bad : Set ℂ := if χ.residue = 1 then {0, 1} else {0}
  have hfinite : bad.Finite := by
    by_cases h : χ.residue = 1 <;> simp [bad, h]
  have hmem (z : ℂ) : z ∈ badᶜ ↔ z ≠ 0 ∧ (z ≠ 1 ∨ χ.residue ≠ 1) := by
    by_cases h : χ.residue = 1 <;> simp [bad, h]
  have hdim : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hconnected : IsPreconnected badᶜ :=
    (hfinite.countable.isConnected_compl_of_one_lt_rank hdim).isPreconnected
  have hDeriv : DifferentiableOn ℂ (LFunction χ) badᶜ := by
    intro z hz
    obtain ⟨h₀, h₁⟩ := (hmem z).mp hz
    exact (LFunction_differentiableAt χ h₀ h₁).differentiableWithinAt
  have hAnalytic := hDeriv.analyticOnNhd hfinite.isClosed.isOpen_compl
  have hAnalyticL : AnalyticOnNhd ℂ (ψ.L S) badᶜ := fun z hz =>
    ψ.L_analyticAt S (fun hψ => ((hmem z).mp hz).2.resolve_right (fun hc => hNonprincipal hc hψ))
  have hTwo : (2 : ℂ) ∈ badᶜ := (hmem 2).mpr ⟨by norm_num, Or.inl (by norm_num)⟩
  have hAgree : LFunction χ =ᶠ[𝓝 (2 : ℂ)] ψ.L S := by
    have hR : ∀ᶠ z : ℂ in 𝓝 (2 : ℂ), 1 < z.re :=
      Complex.continuous_re.continuousAt.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hR] with z hz
    rw [LFunction_eq_weighted_ideal_tsum χ a ha hz, (hSum z hz).tsum_eq]
  have heq := hAnalytic.eqOn_of_preconnected_of_eventuallyEq hAnalyticL hconnected hTwo hAgree
  exact ⟨ψ, S, hNonprincipal, fun s hs₀ hs₁ => heq ((hmem s).mpr ⟨hs₀, hs₁⟩)⟩

end OAI.SevenEighths.HeckeFamily

theorem Conjectures.EmberEdisonNumberTheory.OaiEisensteinHeckeThetaIdelicAgreement :
    ∀ χ : OAI.SevenEighths.HeckeFamily.Character,
      ∃ (ψ : OAI.NumberTheory.Transcendence.Arith.CFT.Hecke OAI.SevenEighths.HeckeFamily.K) (S : Finset (OAI.NumberTheory.Transcendence.Arith.FinPlace OAI.SevenEighths.HeckeFamily.K)),
        (χ.residue ≠ 1 → ψ ≠ 1) ∧
        ∀ s : ℂ, s ≠ 0 → (s ≠ 1 ∨ χ.residue ≠ 1) → OAI.SevenEighths.HeckeFamily.LFunction χ s = ψ.L S s := OAI.SevenEighths.HeckeFamily.LFunction_eq_idelic
