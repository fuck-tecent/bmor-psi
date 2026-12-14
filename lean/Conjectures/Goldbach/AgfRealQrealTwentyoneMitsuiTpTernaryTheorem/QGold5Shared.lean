import Mathlib
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.QGold5Arithmetic
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.QGold5Torus

-- Apache-2.0. Adapted for the totally positive ternary theorem in discriminant 21.
-- Adapted from zc635, goldbach-proofs, AntQgold5RademacherMitsuiObstructionFreeTernary,
-- revision af7eef3704114b0076e335a928102ff6200cab17.

namespace QGold5Mitsui

open scoped BigOperators Classical
open Complex Real MeasureTheory

noncomputable def distToInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x

noncomputable def qTotientNat (q : ℕ) : ℕ :=
  (((Finset.range q) ×ˢ (Finset.range q)).filter
    (fun p => IsCoprime (⟨(p.1 : ℤ), (p.2 : ℤ)⟩ : QGold) (q : QGold))).card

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

def majorArc (q a1 a2 : ℕ) (δ : ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧
    distToInt (p.1 - (a1 : ℝ) / (q : ℝ)) ≤ δ ∧
    distToInt (p.2 - (a2 : ℝ) / (q : ℝ)) ≤ δ }

def majorCenters (Q : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.Icc 1 Q) ×ˢ ((Finset.range Q) ×ˢ (Finset.range Q))).filter
    (fun c => c.2.1 < c.1 ∧ c.2.2 < c.1 ∧ Nat.gcd (Nat.gcd c.2.1 c.2.2) c.1 = 1)

def majorUnion (Q : ℕ) (δ : ℝ) : Set (ℝ × ℝ) :=
  ⋃ c ∈ majorCenters Q, majorArc c.1 c.2.1 c.2.2 δ

noncomputable def circleQ (z : QGold) : ℕ :=
  ⌊(Real.log (qnorm z : ℝ)) ^ 20⌋₊

noncomputable def circleDelta (z : QGold) : ℝ :=
  (circleQ z : ℝ) / Real.sqrt (qnorm z : ℝ)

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
