import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Line/GenericSpan.lean
Changes: adjusted module headers, reused verified libraries, and exported a Goldbach entry.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Effective.Line.Span
open ABC.Witt MvPolynomial

 
def base (σ : Type*) (s : ℕ) [NeZero s] (K : Type*) [CommSemiring K] :
    Subalgebra K (MvPolynomial (σ × Fin s) K) :=
  (rename (fun i => (i, 0))).range

 
def Identity (σ : Type) (s T p : ℕ) [NeZero s] : Prop :=
  ∀ [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectRing K p]
    (y : σ) (G : Set (WP σ s K))
    {f : WP σ s K} (_ : f ≠ 0) (_ : Deg (wt p) (T * (p : ℝ) ^ (s-1)) f)
    (_ : ∀ m, Finsupp.weight (wt p) m ≤ (p : ℝ) ^ (s-1) → ∀ j : σ × Fin s, ∃ n : ℕ,
      X (y, 0) ^ n * X j ^ (p ^ (s-1-j.2.val)) * invDeriv p m f ∈ G)
    (S : ℕ),
    ∃ (n : ℕ) (h : WP σ s K), h ≠ 0 ∧ h ∈ base σ s K ∧
      h ∈ Submodule.span (base σ s K) {g | ∃ l : List (WP σ s K),
        (∀ a ∈ l, a ∈ G) ∧ p ^ n ≤ l.length ∧ S * l.length ≤ (S+1) * p ^ n ∧ g = l.prod}

end OAI.NumberTheory.ABC.Effective.Line.Span
