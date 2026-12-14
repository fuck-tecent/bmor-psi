import Conjectures.EmberEdisonNumberTheory.OaiVojtaLinearFormsProbeDimensions.Unbounded_LinearForms_ProbePlan_Format
import Conjectures.EmberEdisonNumberTheory.OaiVojtaJointRadicalFromForms.Unbounded_LinearForms_UniformBound
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.EmberEdisonNumberTheory.OaiVojtaProjectiveHeightRadical
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcAffineNormalization.Arith_AlgHeight_Defs
import Conjectures.EmberEdisonNumberTheory.OaiVojtaLinearFormsProbeSavings.Unbounded_LinearForms_ProbePlan_SavingsBound

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiVojtaLinearFormsProbeSavings :
    (∀ (α β γ : Type) [Fintype α] [Nonempty α] [DecidableEq β]
      [Fintype γ] [Nonempty γ] (idx : β → α → γ) (E : ℕ) (ρ : ℝ),
      10 * Fintype.card α ≤ E → 0 < ρ → ρ ≤ 1 / (10 * E : ℝ) →
      Filter.Eventually (fun k : ℕ =>
        ∃ (τ σ : Type) (tfin : Fintype τ) (_ : DecidableEq τ)
          (sfin : Fintype σ) (_ : DecidableEq σ) (_ : Nonempty σ)
          (plans : Set (OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan idx τ σ E k)), plans.Finite ∧
        ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K] (a : γ → K),
          C * OAI.NumberTheory.Transcendence.Arith.Gauge.fieldLoss K ≤ OAI.NumberTheory.Transcendence.Arith.projectiveHeight a → (∀ j, a j ≠ 0) →
          (∃ sel : OAI.NumberTheory.Transcendence.Arith.Place K → β,
            OAI.NumberTheory.Vojta.Unbounded.LinearForms.factor α γ E * OAI.NumberTheory.Transcendence.Arith.projectiveHeight a + OAI.NumberTheory.Vojta.Unbounded.radical a <
              OAI.NumberTheory.Transcendence.Arith.Gauge.mean (fun v => Finset.univ.sum
                (fun i => OAI.NumberTheory.Vojta.Unbounded.LinearForms.lam a v (idx (sel v) i)))) →
          ∃ F ∈ plans, ∃ z : σ → NumberField.RingOfIntegers K,
            (∃ c : K, c ≠ 0 ∧ ∀ j, (F.val z j).val = c * a j) ∧
            (∀ i (v : NumberField.InfinitePlace K), v (z i : K) ≤
              Real.exp (2 * OAI.NumberTheory.Transcendence.Arith.projectiveHeight a / k)) ∧
            Filter.Eventually (fun T : ℕ =>
              let J := ⌊ρ * T⌋₊
              let H := OAI.NumberTheory.Transcendence.Arith.projectiveHeight a
              (∀ b (v : OAI.NumberTheory.Transcendence.Arith.Place K) i m, v.abv (F.S T J z b i m).val ≤
                Real.exp (OAI.NumberTheory.Transcendence.Arith.Gauge.arch v (3 * (T * H)))) ∧
              (∃ f : OAI.NumberTheory.Transcendence.Arith.Place K → ℝ, OAI.NumberTheory.Transcendence.Arith.Gauge.Light f ∧
                OAI.NumberTheory.Transcendence.Arith.Gauge.mean f ≤ -(1 / (E : ℝ)) * (T * H) ∧
                ∀ v, ∃ b, ∀ i m, v.abv (F.S T J z b i m).val ≤ Real.exp (f v)))
              Filter.atTop) Filter.atTop) := by
  intro α β γ _ _ _ _ _ idx E ρ hE hρ hρ'
  filter_upwards [OAI.NumberTheory.Vojta.Unbounded.LinearForms.ProbePlan.savingsBound α β γ idx E ρ hE hρ hρ'] with k hk
  obtain ⟨τ, σ, ht, hd, hs, hd', hn, plans, hfin, C, bound⟩ := hk
  refine ⟨τ, σ, ht, hd, hs, hd', hn, plans, hfin, C, ?_⟩
  intro K _ _ a hheight hne hwin
  obtain ⟨F, hF, z, hval, hmodest, h⟩ := bound K a hheight hne hwin
  exact ⟨F, hF, z, hval, hmodest, h.mono fun _ ht => ⟨ht.upper, ht.saving⟩⟩
