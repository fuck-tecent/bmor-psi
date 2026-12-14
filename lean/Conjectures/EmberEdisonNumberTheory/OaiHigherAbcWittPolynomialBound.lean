import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcExceptionalDegreeComputable.Unbounded_LinearForms_JetCount_Degree
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcWittPolynomialBound.Unbounded_LinearForms_JetCount_WittPolynomial

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiHigherAbcWittPolynomialBound :
    (∀ (α β : Type) [Fintype α] [DecidableEq α] [Nontrivial α] [Fintype β],
      ∀ E : ℕ, 10 * Fintype.card α ≤ E →
      ∃ s T₀ : ℕ, ∃ ρ : ℝ,
        10 ^ 6 ≤ s ∧ 0 < T₀ ∧ 0 < ρ ∧ ρ ≤ 1 / (10 * E) ∧
          ∀ [NeZero s], Filter.Eventually (fun p : ℕ => ∀ [Fact p.Prime]
          (M : β → (Matrix α α (OAI.NumberTheory.ABC.Witt.W p s (ZMod p)))ˣ),
            ∃ P : MvPolynomial α (ZMod p),
              P ≠ 0 ∧ P.IsHomogeneous (OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.exceptionalDegree (Fintype.card α) (Fintype.card β) E) ∧
              ∀ x : α → OAI.NumberTheory.ABC.Witt.W p s (ZMod p), MvPolynomial.eval (OAI.NumberTheory.ABC.Witt.W.base ∘ x) P ≠ 0 →
                ∀ T : ℕ, T₀ ∣ T → ∃ f : OAI.NumberTheory.ABC.Witt.WP α s (ZMod p),
                  let D : ℝ := T * (p : ℝ) ^ (s - 1)
                  OAI.NumberTheory.ABC.Witt.Deg (OAI.NumberTheory.ABC.Witt.wt p) D f ∧ OAI.NumberTheory.ABC.Witt.waeval x f ≠ 0 ∧
                    ∀ (b : β) (r : α → ℕ), (∀ j, r j ≤ E) →
                    ∀ {σ : Type} (w : σ → ℝ), (∀ i, 0 ≤ w i) →
                    ∀ (G : OAI.NumberTheory.ABC.Witt.W p s (MvPolynomial σ (ZMod p)))
                      (Y Δ : α → OAI.NumberTheory.ABC.Witt.W p s (MvPolynomial σ (ZMod p))),
                      OAI.NumberTheory.ABC.Witt.Low w 1 (OAI.NumberTheory.ABC.Witt.W.base G) → (∀ j, OAI.NumberTheory.ABC.Witt.WLow w (E + s) (Δ j)) →
                      let t : ℝ := (Finset.univ.sum r : ℕ)
                      let pulled := OAI.NumberTheory.ABC.Witt.waeval (((M b).val.map (OAI.NumberTheory.ABC.Witt.W.map MvPolynomial.C)).mulVec OAI.NumberTheory.ABC.Witt.wx) f
                      OAI.NumberTheory.ABC.Witt.Low w (((t - 1) / Fintype.card α - t / E + (E + s) * ρ) * D)
                        (OAI.NumberTheory.ABC.Witt.waeval (fun j => G ^ r j * Y j + Δ j) pulled)) Filter.atTop) := by
  intro α β _ _ _ _ E hE
  obtain ⟨s, T₀, ρ, hs, hT₀, hρ, hupper, h⟩ := (OAI.NumberTheory.Vojta.Unbounded.LinearForms.JetCount.wittPolynomialBound α β).2 E hE
  refine ⟨s, T₀, ρ, hs, hT₀, hρ, hupper, ?_⟩
  intro hsInstance
  filter_upwards [h] with p hp
  intro hpInstance M
  obtain ⟨P, hP, hhom, target⟩ := hp M
  refine ⟨P, hP, hhom, fun x hx T hT => ?_⟩
  obtain ⟨f, conditions, hnonzero⟩ := target x hx T hT
  exact ⟨f, conditions.deg, hnonzero, conditions.order⟩
