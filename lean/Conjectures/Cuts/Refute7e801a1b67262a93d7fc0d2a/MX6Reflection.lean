import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

open Polynomial
open scoped ComplexConjugate

namespace AR.MX6.Reflection

noncomputable def flip (D : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  (p.reflect D).map (starRingEnd ℂ)

theorem flip_coeff (D : ℕ) (p : Polynomial ℂ) (i : ℕ) :
    (flip D p).coeff i = conj (p.coeff (Polynomial.revAt D i)) := by
  simp [flip, Polynomial.coeff_reflect]

theorem flip_flip (D : ℕ) (p : Polynomial ℂ) : flip D (flip D p) = p := by
  ext i
  simp only [flip_coeff, Polynomial.revAt_invol, map_star, star_star]
  simp

theorem flip_bound_iff (D : ℕ) (p : Polynomial ℂ) (M : ℝ) :
    (∀ i, ‖(flip D p).coeff i‖ ≤ M) ↔ (∀ i, ‖p.coeff i‖ ≤ M) := by
  constructor
  · intro h i
    simpa only [flip_coeff, Polynomial.revAt_invol, Complex.norm_conj] using
      h (Polynomial.revAt D i)
  · intro h i
    simpa only [flip_coeff, Complex.norm_conj] using h (Polynomial.revAt D i)

theorem flip_mul (p q : Polynomial ℂ) {D E : ℕ}
    (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ E) :
    flip (D+E) (p*q) = flip D p * flip E q := by
  simp only [flip, Polynomial.reflect_mul p q hp hq, Polynomial.map_mul]

noncomputable def numerator : List ℂ → Polynomial ℂ
  | [] => 1
  | a :: l => (X-C a)*numerator l

noncomputable def denominator : List ℂ → Polynomial ℂ
  | [] => 1
  | a :: l => (1-C (conj a)*X)*denominator l

theorem numerator_degree (l : List ℂ) : (numerator l).natDegree ≤ l.length := by
  induction l with
  | nil => simp [numerator]
  | cons a l ih =>
    exact (Polynomial.natDegree_mul_le).trans (by simpa [Polynomial.natDegree_X_sub_C,
      List.length_cons, Nat.add_comm] using Nat.add_le_add_left ih 1)

theorem denominator_degree (l : List ℂ) : (denominator l).natDegree ≤ l.length := by
  induction l with
  | nil => simp [denominator]
  | cons a l ih =>
    have ha : (1-C (conj a)*X : Polynomial ℂ).natDegree ≤ 1 := by
      apply (Polynomial.natDegree_sub_le _ _).trans
      simp only [natDegree_one, max_le_iff, zero_le, true_and]
      exact (Polynomial.natDegree_mul_le).trans (by simp)
    calc
      _ ≤ (1-C (conj a)*X : Polynomial ℂ).natDegree + (denominator l).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 1+l.length := Nat.add_le_add ha ih
      _ = (a::l).length := by simp [Nat.add_comm]

theorem flip_linear (a : ℂ) : flip 1 (X-C a) = 1-C (conj a)*X := by
  simp [flip, Polynomial.reflect_sub, Polynomial.reflect_C]

theorem flip_numerator (l : List ℂ) : flip l.length (numerator l) = denominator l := by
  induction l with
  | nil => simp [numerator, denominator, flip, Polynomial.reflect_one]
  | cons a l ih =>
    change flip (l.length+1) ((X-C a)*numerator l) = _
    rw [Nat.add_comm l.length 1, flip_mul _ _ (by simp) (numerator_degree l),
      flip_linear, ih]
    rfl

theorem flip_denominator (l : List ℂ) : flip l.length (denominator l) = numerator l := by
  rw [← flip_numerator, flip_flip]

theorem flip_relation (l : List ℂ) (p q : Polynomial ℂ) (D : ℕ)
    (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D)
    (h : denominator l*p = numerator l*q) :
    denominator l * flip D q = numerator l * flip D p := by
  have hh := congrArg (flip (l.length+D)) h
  rw [flip_mul _ _ (denominator_degree l) hp,
    flip_mul _ _ (numerator_degree l) hq,
    flip_denominator, flip_numerator] at hh
  exact hh.symm


end AR.MX6.Reflection
