import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.EmberEdisonNumberTheory.OaiVojtaBaseFieldCost.Unbounded_RamificationMean
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcFiniteObstruction.Unbounded_LinearForms_FiniteObstruction_Nonexistence

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

theorem Conjectures.EmberEdisonNumberTheory.OaiHigherAbcFiniteObstruction :
    (∀ (s : ℕ) [NeZero s], 10 ^ 6 ≤ s → ∀ u : ℝ, 0 < u →
      Filter.Eventually (fun S : ℝ => Filter.Eventually (fun k : ℕ =>
        ∀ (Axis : Type) [Fintype Axis] [DecidableEq Axis] [Nonempty Axis] (n₀ : ℕ),
          ∃ σ : OAI.NumberTheory.ABC.Scale, σ.S = S ∧ n₀ ≤ σ.n ∧
            ∃ C : ℝ, ∀ (K : Type) [Field K] [NumberField K]
              (z : Fin σ.N → Axis → NumberField.RingOfIntegers K) (H : Fin σ.N → ℝ),
              (∀ i j, i < j → σ.separation * H i ≤ H j) →
              (∀ i, ∃ (L : Type) (_ : Field L) (_ : NumberField L)
                (f : NumberField.RingOfIntegers L →+* NumberField.RingOfIntegers K)
                (y : Axis → NumberField.RingOfIntegers L),
                (∀ x, f (y x) = z i x) ∧
                (∀ x (v : NumberField.InfinitePlace L), v (y x : L) ≤ Real.exp (2 * H i / k)) ∧
                C * OAI.NumberTheory.Vojta.Unbounded.cost u L ≤ H i) →
              ¬ (∃ growth : ℕ, Filter.Frequently (fun T : ℕ =>
                ∃ d : OAI.NumberTheory.ABC.ProbeData K σ,
                  (∀ i, d.h i = T * H i) ∧
                  Fintype.card d.Row ≤ T ^ growth ∧ Fintype.card d.Col ≤ T ^ growth ∧
                  Filter.Frequently (fun p : ℕ =>
                    ∃ (_ : Fact p.Prime)
                      (red : NumberField.RingOfIntegers K →+* OAI.NumberTheory.ABC.Witt.W p s (ZMod p)),
                      ∀ target : Fin σ.N,
                        OAI.NumberTheory.ABC.HasCert
                          (fun i x => red (z i x))
                          (fun i l => (d.probe i l).map (OAI.NumberTheory.ABC.Witt.W.base.comp red))
                          d.first target
                          (σ.Cstar * T * (p : ℝ) ^ (s - 1))
                          (σ.rho * T * (p : ℝ) ^ (s - 1))) Filter.atTop)
                Filter.atTop))
        Filter.atTop) Filter.atTop) := by
  exact OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.listObstruction
