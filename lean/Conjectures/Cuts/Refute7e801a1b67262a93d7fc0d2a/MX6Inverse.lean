import Conjectures.Cuts.Refute7e801a1b67262a93d7fc0d2a.MX6Reflection
import Conjectures.Cuts.Refute7e801a1b67262a93d7fc0d2a.MX6FiniteCore
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

open Polynomial
open scoped ComplexConjugate

namespace AR.MX6

open Reflection

theorem denominator_product (l : List ℂ) :
    (denominator l : PowerSeries ℂ) * product l = (numerator l : PowerSeries ℂ) := by
  induction l with
  | nil => simp [denominator, numerator, product]
  | cons a l ih =>
    simp only [denominator, numerator, product, Polynomial.coe_mul,
      Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X]
    calc
      _ = ((1-PowerSeries.C (conj a)*PowerSeries.X)*geom a) *
          (PowerSeries.X-PowerSeries.C a) * ((denominator l : PowerSeries ℂ)*product l) := by
        unfold blaschke
        ring
      _ = _ := by rw [denom_geom, ih, one_mul]

theorem denominator_constant (l : List ℂ) : (denominator l).coeff 0 = 1 := by
  induction l with
  | nil => simp [denominator]
  | cons a l ih => simp [denominator, Polynomial.coeff_mul, ih]

theorem denominator_coe_ne_zero (l : List ℂ) :
    (denominator l : PowerSeries ℂ) ≠ 0 := by
  intro h
  have hc := congrArg (PowerSeries.coeff 0) h
  simpa [denominator_constant] using hc

theorem polynomial_product_iff (l : List ℂ) (p q : Polynomial ℂ) :
    (p : PowerSeries ℂ) = product l * (q : PowerSeries ℂ) ↔
      denominator l*p = numerator l*q := by
  constructor
  · intro h
    apply Polynomial.coe_injective (R := ℂ)
    simp only [Polynomial.coe_mul]
    rw [h, ← mul_assoc, denominator_product]
  · intro h
    apply mul_left_cancel₀ (denominator_coe_ne_zero l)
    rw [← mul_assoc, denominator_product]
    exact_mod_cast h

theorem inverse_product_coeff_bound (l : List ℂ)
    (hl : ∀ a ∈ l, ‖a‖ < 1) (p q : Polynomial ℂ)
    (heq : (p : PowerSeries ℂ) = product l * (q : PowerSeries ℂ))
    (M : ℝ) (hM : 0 ≤ M) (hp : ∀ n, ‖p.coeff n‖ ≤ M) :
    ∀ n, ‖q.coeff n‖ ≤ (1+2*(l.length : ℝ))*M := by
  let D := max p.natDegree q.natDegree
  have hrel := flip_relation l p q D (le_max_left _ _) (le_max_right _ _)
    ((polynomial_product_iff l p q).mp heq)
  have hps : (Reflection.flip D q : PowerSeries ℂ) = product l * (Reflection.flip D p : PowerSeries ℂ) :=
    (polynomial_product_iff l (Reflection.flip D q) (Reflection.flip D p)).mpr hrel
  apply (flip_bound_iff D q _).mp
  intro n
  have hh := product_coeff_bound l (fun a ha => (hl a ha).le)
    (Reflection.flip D p : PowerSeries ℂ) hM
    (by simpa using (flip_bound_iff D p M).mpr hp) n
  rw [← hps, Polynomial.coeff_coe] at hh
  exact hh


end AR.MX6
