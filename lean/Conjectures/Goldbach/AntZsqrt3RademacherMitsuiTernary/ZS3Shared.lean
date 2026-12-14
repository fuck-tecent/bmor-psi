import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Totient
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Torus
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Shared

/-!
# ZS3Shared: shared circle-method definitions (port of QGold5Shared to Z[sqrt 3])

Namespace `ZS3Mitsui`.

## INTERFACE DIFFERENCES FROM THE TEMPLATE (QGold5Shared) -- read before porting

REUSED from the template, NOT redefined here (field free; they live in namespace
`QGold5Mitsui`, and the `open` line of this file does not propagate to other files):
* `distToInt`, `distToInt_nonneg`, `distToInt_le_half`, `majorArc`, `majorCenters`, `majorUnion`.
  Downstream files must write `QGold5Mitsui.distToInt`, `QGold5Mitsui.majorArc`,
  `QGold5Mitsui.majorCenters`, `QGold5Mitsui.majorUnion`, or repeat the line
  `open QGold5Mitsui (distToInt distToInt_nonneg distToInt_le_half majorArc majorCenters
  majorUnion)`.
  Do NOT open `QGold5Mitsui.qTotientNat`, `rectBox`, `mem_rectBox`, `primeBox_eq_rectBox`,
  `circleQ`, `circleDelta`, `BoxSiegelWalfiszProp`: those are the Q(sqrt 5) objects.

Moved:
* `qTotientNat` is defined in ZS3Totient (same formula, type `ZS3`), not in this file.

Same names, type `ZS3`, statements verbatim: `rectBox`, `mem_rectBox`, `primeBox_eq_rectBox`,
`circleQ` (`⌊(log (qnorm z)) ^ 20⌋₊`), `circleDelta` (`circleQ z / sqrt (qnorm z)`).

Changed constants:
* `BoxSiegelWalfiszProp`: the density constant is
  `Real.sqrt 3 / (Real.log (2 + Real.sqrt 3) * (qTotientNat q : ℝ))`
  (template: `Real.sqrt 5 / (2 * Real.log phi * (qTotientNat q : ℝ))`); the literal
  `Real.log (2 + Real.sqrt 3)` is `Real.log etaR` after `unfold etaR`
  (see `log_two_add_sqrt3_eq`). `boxHalfWidth` is the ZS3Torus one (`sqrt (qnorm z) / 100`),
  the threshold `10000 ≤ qnorm z` is unchanged, and there is no parity hypothesis.

New:
* `log_two_add_sqrt3_eq : Real.log (2 + Real.sqrt 3) = Real.log etaR`.
-/

namespace ZS3Mitsui

open scoped BigOperators Classical
open Complex Real MeasureTheory
open QGold5Mitsui (distToInt distToInt_nonneg distToInt_le_half majorArc majorCenters majorUnion)

/-! ### Shared Circle-Method Definitions for Major Arcs, Minor Arcs, and Box Siegel-Walfisz -/

/-- The sub-rectangle of `ZS3` with `u1 ≤ x.re ≤ u2` and `v1 ≤ x.im ≤ v2`. -/
noncomputable def rectBox (u1 u2 v1 v2 : ℤ) : Finset ZS3 :=
  ((Finset.Icc u1 u2) ×ˢ (Finset.Icc v1 v2)).image (fun p => (⟨p.1, p.2⟩ : ZS3))

lemma mem_rectBox {u1 u2 v1 v2 : ℤ} {x : ZS3} :
    x ∈ rectBox u1 u2 v1 v2 ↔ u1 ≤ x.re ∧ x.re ≤ u2 ∧ v1 ≤ x.im ∧ x.im ≤ v2 := by
  simp only [rectBox, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨x.re, x.im, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by cases x; rfl⟩

lemma primeBox_eq_rectBox (z : ZS3) :
    primeBox z = rectBox (z.re / 3 - (boxHalfWidth z : ℤ)) (z.re / 3 + (boxHalfWidth z : ℤ))
      (z.im / 3 - (boxHalfWidth z : ℤ)) (z.im / 3 + (boxHalfWidth z : ℤ)) := by
  ext x; simp [mem_primeBox, mem_rectBox]

/-- Standard circle-method cutoff parameters for a primary target `z`. -/
noncomputable def circleQ (z : ZS3) : ℕ :=
  ⌊(Real.log (qnorm z : ℝ)) ^ 20⌋₊

noncomputable def circleDelta (z : ZS3) : ℝ :=
  (circleQ z : ℝ) / Real.sqrt (qnorm z : ℝ)

lemma log_two_add_sqrt3_eq : Real.log (2 + Real.sqrt 3) = Real.log etaR := rfl

/-- Uniform Box Siegel-Walfisz hypothesis on sub-rectangles of `primeBox z` for rational
moduli `q`. The density constant is `sqrt 3 / log (2 + sqrt 3)` divided by the totient. -/
def BoxSiegelWalfiszProp : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C : ℝ, 0 < C ∧
    ∀ (z : ZS3), IsPrimary z → 10000 ≤ qnorm z →
    ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log (qnorm z : ℝ)) ^ A →
    ∀ (u1 u2 v1 v2 : ℤ),
      z.re / 3 - (boxHalfWidth z : ℤ) ≤ u1 → u1 ≤ u2 → u2 ≤ z.re / 3 + (boxHalfWidth z : ℤ) →
      z.im / 3 - (boxHalfWidth z : ℤ) ≤ v1 → v1 ≤ v2 → v2 ≤ z.im / 3 + (boxHalfWidth z : ℤ) →
    ∀ (b : ZS3), IsCoprime b (q : ZS3) →
      |(∑ x ∈ (rectBox u1 u2 v1 v2).filter (fun x => (q : ZS3) ∣ x - b), qLambda x) -
        (Real.sqrt 3 / (Real.log (2 + Real.sqrt 3) * (qTotientNat q : ℝ))) *
          (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ))| ≤
        C * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ B

/-- Sanity check that the reused template objects are visible under their short names here. -/
example (Q : ℕ) (δ : ℝ) : majorUnion Q δ = ⋃ c ∈ majorCenters Q, majorArc c.1 c.2.1 c.2.2 δ := rfl

end ZS3Mitsui
