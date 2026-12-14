import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.FixedBasic

/-!
# Fixed-point natural logarithms of positive integers

After binary normalization, the ratio `x = (n - d) / (n + d)` lies in [0,1/3],
where `d` is the largest power of two not exceeding `n`. We use the odd power
series for `log ((1+x)/(1-x))`. In the Horner recurrence, the running integer
is scaled by `2^k`, and the only divisors are the odd indices and the square
of the small denominator of `x`.
-/

namespace CesOsc
open Fixed

namespace PrimeLog

/-- Reverse Horner evaluation with ratio `p/q`. At step `j+1`, the new
coefficient has index `m-j`. The intended final step is `m+1`. -/
def horner (scale p q m : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => scale / (2 * (m - j) + 1) + p * horner scale p q m j / q

/-- Integer approximation to `2^k * log ((b+a)/(b-a))`, for `0 ≤ 3a ≤ b`. -/
def roundLog (k a b : ℕ) : ℕ :=
  2 * a * horner (S k) (a * a) (b * b) (k / 3) (k / 3 + 1) / b

end PrimeLog

/-- Binary fixed-point approximation to `log n`, with no bias. -/
def primeLog (k n : ℕ) : ℕ :=
  let r := Nat.log2 n
  let d := 2 ^ r
  r * PrimeLog.roundLog k 1 3 + PrimeLog.roundLog k (n - d) (n + d)

end CesOsc
