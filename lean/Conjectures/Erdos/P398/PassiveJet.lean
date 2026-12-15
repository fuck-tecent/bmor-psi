import Conjectures.Erdos.P398.Sharp
import Conjectures.Erdos.Oai14Beal.CyclicPart01

-- Alex Berish, Azerite Labs
-- SPDX-License-Identifier: Apache-2.0

/-! Variant of the local calculation in openai/math,
lean/OAI/NumberTheory/Beal/Cyclic/{FiberLocal,Rational}.lean (Apache-2.0).
Crucial change: choose a different admissible slope at each prime,
and use a passive square-root certificate at small nonzero valuations. -/

namespace Brocard.FiberCalc
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Fiber OAI.NumberTheory.Beal.Cyclic.Shape
noncomputable section

private lemma price (x t : ℕ) (h : t < 3) :
    award x t ≤ 0 ∧ (x = 0 ∨ award x t ≤ (x : ℝ)/6 - 1) := by
  by_cases z : x = 0
  · exact ⟨by simp [award, z, show ¬12 ≤ t by omega, show ¬5 ≤ t by omega, not_le.mpr h],
      .inl z⟩
  simp only [award, ite_eq_right z]
  exact ⟨min_le_left _ _, Or.inr (min_le_right _ _)⟩

variable {p : Nat.Primes} {r : PadicAlgCl p.val}

private lemma passive {x D g : ℝ} (hx : 0 ≤ x)
    (he : JExact (r ^ 2) x (x-D)) (hD : 0 ≤ D) (hg : g ≤ 0)
    (hr : g ≤ x/6-D) : six.s.Local p six.q r (g - six.loss p.val) := by
  have h2 : VExact p.val ((2 : ℕ) : PadicAlgCl p.val)
      (if p.val = 2 then 1 else 0) := by rw [Nat.cast_ofNat]; exact .two
  have jet := he.of_pow h2
  rw [sub_sub] at jet
  refine .inactive jet ?_ (le_min ?_ ?_)
  · split_ifs <;> linarith
  · simp [loss, s, Shape.vd, Shape.wild, Shape.n]
    split_ifs <;> linarith
  · rw [abs_of_nonneg (div_nonneg hx (Nat.cast_nonneg _))]
    simp [loss, s, Shape.vd, Shape.wild, Shape.n]
    split_ifs <;> linarith

lemma integer_jet (X : ℤ) {U : ℕ} (hu : 0 < U) (ex : X.natAbs = U) :
    JExact (X : PadicAlgCl p.val) (U.factorization p.val)
      ((U.factorization p.val : ℝ) - 1) := by
  have ne : X ≠ 0 := by omega
  rw [Nat.factorization_def U p.property, ← ex]
  exact .intCast ne

lemma inactive_pair {X : ℤ} {x t : ℕ}
    (hx : JExact (X : PadicAlgCl p.val) x ((x : ℝ)-1))
    (hr : r^2 = (X : PadicAlgCl p.val)) (ht : t < 3) :
    six.s.Local p six.q r (award x t - six.loss p.val) := by
  obtain ⟨gn,ge⟩ := price x t ht
  rcases ge with z | ge
  · subst x
    rw [Nat.cast_zero] at hx
    have hu : JExact (r^2) 0 (0-0) := by
      rw [hr, sub_zero]
      exact (JBound.intCast X).exact hx.val
    exact passive le_rfl hu le_rfl gn (by simpa using gn)
  · rw [← hr] at hx
    exact passive (Nat.cast_nonneg _) hx (by norm_num) gn ge


end
end Brocard.FiberCalc
