import Conjectures.Goldbach.Anon03Single.AsIDefs

open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction.Moebius
namespace ASingle.TI

lemma divisors_mobius {f g : ℕ → ℝ} :
    (∀ n > 0, ∑ d ∈ n.divisors, f d = g n) ↔
    ∀ n > 0, ∑ d ∈ n.divisors, (moebius (n / d) : ℝ) * g d = f n := by
  rw [sum_eq_iff_sum_mul_moebius_eq]
  simp_rw [Nat.sum_divisorsAntidiagonal' (fun a b => (moebius a : ℝ) * g b)]

lemma rc_sum {m : ℕ} (hm : 1 ≤ m) (v : ℕ) :
    (∑ r ∈ m.divisors, rc r v) = if m ∣ v then (m:ℝ) else 0 := by
  refine (divisors_mobius (f := fun r => rc r v)
    (g := fun d => if d ∣ v then (d:ℝ) else 0)).mpr ?_ m hm
  intro n _
  simp only [rc, mul_ite, mul_zero]

end ASingle.TI
