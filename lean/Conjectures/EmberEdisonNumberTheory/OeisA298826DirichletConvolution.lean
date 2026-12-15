import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisA298826MatrixCrt.Matrix
import Conjectures.EmberEdisonNumberTheory.OeisA298826DirichletConvolution.Convolution

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/notes/top1000/a298826_twin_prime_dirichlet.md
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisA298826DirichletConvolution : (∀ (G : ArithmeticFunction ℤ),
  (∀ m : ℕ, G m = ∑ ef ∈ m.divisorsAntidiagonal,
    ArithmeticFunction.moebius ef.1 * ArithmeticFunction.moebius ef.2 *
      (if ef.1.gcd ef.2 ∣ 2 then (ef.1.gcd ef.2 : ℤ) else 0)) →
  ∀ (n : ℕ), 0 < n →
    (∑ j ∈ Finset.Icc 1 n, ∑ d ∈ n.divisors,
      (∑ e ∈ d.divisors.filter (fun e => e ∣ j),
        ArithmeticFunction.moebius e * (e : ℤ)) *
      (∑ f ∈ (n / d).divisors.filter (fun f => f ∣ j + 2),
        ArithmeticFunction.moebius f * (f : ℤ))) =
    (n : ℤ) * (ArithmeticFunction.zeta * ArithmeticFunction.zeta * G) n) := by
  intro G hG n hn
  have heq : G = Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution.G := by
    ext m
    simp only [hG m, Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution.G_apply, Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution.twinWeight]
  rw [heq]
  exact Conjectures.EmberEdisonNumberTheory.OeisA298826Crt.Convolution.a298826_matrix_crt_convolution n hn
