import Mathlib
import Main
import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.APMain
import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.Series
import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.WaveArc
import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.Finish

/-!
# One prime and two squares of primes

We prove the power saving form of the exceptional set bound of
Hongze Li, Acta Arithmetica 134 (2008), 1–9, doi 10.4064/aa134-1-1.

At X = t^1024 take the two square variables up to t^511 and approximate
the linear prime weight by the Ramanujan model of order t^16. The
local density calculation and prime progression estimate give a
lower bound t^1020 for the model convolution on the admissible set
above twice the square of that cutoff. The fourth moment and Bessel
inequality turn the uniform Fourier error t^1018 into an exceptional
set estimate. The final saving is 1 / 512.

The progression and fourth moment estimates come from the verified
Hua five prime squares modules. The uniform approximation uses the
major arc theorems of the verified Goldbach Frontier development
by Andrew D. Droll and contributors. Dirichlet GRH is supplied by
the pinned grh-lean formalization.
-/

theorem Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet : (by
  classical
  exact
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      (((Finset.range (N+1)).filter (fun n => Odd n ∧ n % 3 ≠ 2 ∧
          ¬ ∃ p q₁ q₂ : ℕ, p.Prime ∧ q₁.Prime ∧ q₂.Prime ∧ n = p + q₁ ^ 2 + q₂ ^ 2)).card : ℝ)
        ≤ C * (N : ℝ) ^ (1 - δ)) := by
  exact HLi.finish (HLi.main_eventually LFunction_eq_zero_re HLi.series_main)
    (HLi.wave_eventually LFunction_eq_zero_re)
