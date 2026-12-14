import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveAbcLineNonvanishing.LogValuation.Basic

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Line/DerivativeBound.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

namespace OAI.NumberTheory.ABC.Effective.Line

open ABC.Witt OAI.RingTheory MvPolynomial

def DerivativeBound (σ : Type) (s T p : ℕ) [NeZero s] : Prop :=
  ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
      {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
      (t : Γ), 0 < t →
    ∀ v : LogValuation (WP σ s K) Γ,
      (∀ {g : MvPolynomial σ K}, g ≠ 0 → v (rename (fun i => (i, 0)) g) = 0) →
      (∀ i, v (X i) ≤ ↑(p ^ i.2.val • t)) →
    ∀ f, f ≠ 0 → Deg (wt p) (T * (p : ℝ) ^ (s - 1)) f →
      ∃ m, Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s - 1) ∧
        0 ≤ v (invDeriv p m f) + ↑(p ^ (s - 1) • t)

end OAI.NumberTheory.ABC.Effective.Line
