import Mathlib
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21Arithmetic
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21Totient
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.Q21Torus
import Conjectures.Goldbach.AgfRealQrealTwentyoneMitsuiTpTernaryTheorem.QGold5Shared

-- Apache-2.0. Adapted for the totally positive ternary theorem in discriminant 21.
-- Adapted from jiazhenz026, goldbach-proofs, AntZsqrt3RademacherMitsuiTernary,
-- revision b14ada53228d59e2661e74f85d35b9da774ed4db.
-- Adapted from zc635, goldbach-proofs, AntQgold5RademacherMitsuiObstructionFreeTernary,
-- revision af7eef3704114b0076e335a928102ff6200cab17.

namespace Q21Mitsui

open scoped BigOperators Classical
open Complex Real MeasureTheory
open QGold5Mitsui (distToInt distToInt_nonneg distToInt_le_half majorArc majorCenters majorUnion)

noncomputable def rectBox (u1 u2 v1 v2 : ℤ) : Finset Q21 :=
  ((Finset.Icc u1 u2) ×ˢ (Finset.Icc v1 v2)).image (fun p => (⟨p.1, p.2⟩ : Q21))

lemma mem_rectBox {u1 u2 v1 v2 : ℤ} {x : Q21} :
    x ∈ rectBox u1 u2 v1 v2 ↔ u1 ≤ x.re ∧ x.re ≤ u2 ∧ v1 ≤ x.im ∧ x.im ≤ v2 := by
  simp only [rectBox, Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨x.re, x.im, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, by cases x; rfl⟩

lemma primeBox_eq_rectBox (z : Q21) :
    primeBox z = rectBox (z.re / 3 - (boxHalfWidth z : ℤ)) (z.re / 3 + (boxHalfWidth z : ℤ))
      (z.im / 3 - (boxHalfWidth z : ℤ)) (z.im / 3 + (boxHalfWidth z : ℤ)) := by
  ext x; simp [mem_primeBox, mem_rectBox]

noncomputable def circleQ (z : Q21) : ℕ :=
  ⌊(Real.log (qnorm z : ℝ)) ^ 20⌋₊

noncomputable def circleDelta (z : Q21) : ℝ :=
  (circleQ z : ℝ) / Real.sqrt (qnorm z : ℝ)

def BoxSiegelWalfiszProp : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ C : ℝ, 0 < C ∧
    ∀ (z : Q21), IsPrimary z → 10000 ≤ qnorm z →
    ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log (qnorm z : ℝ)) ^ A →
    ∀ (u1 u2 v1 v2 : ℤ),
      z.re / 3 - (boxHalfWidth z : ℤ) ≤ u1 → u1 ≤ u2 → u2 ≤ z.re / 3 + (boxHalfWidth z : ℤ) →
      z.im / 3 - (boxHalfWidth z : ℤ) ≤ v1 → v1 ≤ v2 → v2 ≤ z.im / 3 + (boxHalfWidth z : ℤ) →
    ∀ (b : Q21), IsCoprime b (q : Q21) →
      |(∑ x ∈ (rectBox u1 u2 v1 v2).filter (fun x => (q : Q21) ∣ x - b), qLambda x) -
        (Real.sqrt 21 / (2 * Real.log etaR * (qTotientNat q : ℝ))) *
          (((u2 - u1 + 1 : ℤ) : ℝ) * ((v2 - v1 + 1 : ℤ) : ℝ))| ≤
        C * (qnorm z : ℝ) / (Real.log (qnorm z : ℝ)) ^ B

example (Q : ℕ) (δ : ℝ) : majorUnion Q δ = ⋃ c ∈ majorCenters Q, majorArc c.1 c.2.1 c.2.2 δ := rfl

end Q21Mitsui
