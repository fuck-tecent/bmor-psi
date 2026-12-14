import Mathlib
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Arithmetic
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Torus

namespace QGold5Mitsui

open scoped BigOperators Classical
open Complex Real MeasureTheory

/-! ### Shared Circle-Method Definitions for Major Arcs, Minor Arcs, and Box Siegel-Walfisz -/

/-- Distance from a real number to the nearest integer. -/
noncomputable def distToInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x

/-- Number of elements of `QGold / (q)` coprime to `(q : QGold)`, for `q : ℕ`. -/
noncomputable def qTotientNat (q : ℕ) : ℕ :=
  (((Finset.range q) ×ˢ (Finset.range q)).filter
    (fun p => IsCoprime (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : QGold) (q : QGold))).card

/-- The sub-rectangle of `QGold` with `u1 ≤ x.re ≤ u2` and `v1 ≤ x.im ≤ v2`. -/
noncomputable def rectBox (u1 u2 v1 v2 : ℤ) : Finset QGold :=
  ((Finset.Icc u1 u2) ×ˢ (Finset.Icc v1 v2)).image (fun p => (⟨p.1, p.2⟩ : QGold))

lemma mem_rectBox {u1 u2 v1 v2 : ℤ} {x : QGold} :
    x ∈ rectBox u1 u2 v1 v2 ↔ u1 ≤ x.re ∧ x.re ≤ u2 ∧ v1 ≤ x.im ∧ x.im ≤ v2 := by
  simp only [rectBox, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨x.re, x.im, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by ext <;> rfl⟩

lemma primeBox_eq_rectBox (z : QGold) :
    primeBox z = rectBox (z.re / 3 - (boxHalfWidth z : ℤ)) (z.re / 3 + (boxHalfWidth z : ℤ))
      (z.im / 3 - (boxHalfWidth z : ℤ)) (z.im / 3 + (boxHalfWidth z : ℤ)) := by
  ext x; simp [mem_primeBox, mem_rectBox]

/-- A single rational major arc around `(a1 / q, a2 / q)` of half-width `δ` in `[0, 1]^2`. -/
def majorArc (q a1 a2 : ℕ) (δ : ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
    distToInt (p.1 - (a1 : ℝ) / (q : ℝ)) ≤ δ ∧
    distToInt (p.2 - (a2 : ℝ) / (q : ℝ)) ≤ δ }

/-- Reduced rational major-arc centers with denominator `1 ≤ q ≤ Q`. -/
def majorCenters (Q : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 Q) ×ˢ ((Finset.range Q) ×ˢ (Finset.range Q))).filter
    (fun c => c.2.1 < c.1 ∧ c.2.2 < c.1 ∧ Nat.gcd (Nat.gcd c.2.1 c.2.2) c.1 = 1)

/-- The union of all major arcs with `1 ≤ q ≤ Q` and half-width `δ`. -/
def majorUnion (Q : ℕ) (δ : ℝ) : Set (ℝ × ℝ) :=
  ⋃ c ∈ majorCenters Q, majorArc c.1 c.2.1 c.2.2 δ

/-- Standard circle-method cutoff parameters for a primary target `z`. -/
noncomputable def circleQ (z : QGold) : ℕ :=
  ⌊(Real.log (qnorm z : ℝ)) ^ 20⌋₊

noncomputable def circleDelta (z : QGold) : ℝ :=
  (circleQ z : ℝ) / Real.sqrt (qnorm z : ℝ)

/-- Uniform Box Siegel-Walfisz hypothesis on sub-rectangles of `primeBox z` for rational moduli `q`. -/
def BoxSiegelWalfiszProp : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C : ℝ, 0 < C ∧
    ∀ (z : QGold), IsPrimary z → 10000 ≤ qnorm z →
    ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log (qnorm z : ℝ)) ^ A →
    ∀ (u1 u2 v1 v2 : ℤ),
      z.re / 3 - (boxHalfWidth z : ℤ) ≤ u1 → u1 ≤ u2 → u2 ≤ z.re / 3 + (boxHalfWidth z : ℤ) →
      z.im / 3 - (boxHalfWidth z : ℤ) ≤ v1 → v1 ≤ v2 → v2 ≤ z.im / 3 + (boxHalfWidth z : ℤ) →
    ∀ (b : QGold), IsCoprime b (q : QGold) →
      |(∑ x ∈ (rectBox u1 u2 v1 v2).filter (fun x => (q : QGold) ∣ x - b), qLambda x) -
        (Real.sqrt 5 / (2 * Real.log phi * (qTotientNat q : ℝ))) *
          (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ))| ≤
        C * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ B

end QGold5Mitsui
