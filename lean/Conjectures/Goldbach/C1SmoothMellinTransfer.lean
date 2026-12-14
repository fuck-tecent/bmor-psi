import Mathlib
import Conjectures.Goldbach.C1SmoothMellinTransfer.Eventual
import Conjectures.Goldbach.FixedEvenSquaredWindowFrequencyTail

/-!
# Transfer for smooth squared windows

The only hypothesis on zeros is the one in the statement. We take the lower
bound for B to be one. The estimates do not require the parity of N.

* Fourier through Frequency develop the kernel on the log scale. A single
  nonzero Fourier coefficient of the input controls the mass of the smoothed
  window even when w changes sign.
* Shape and Norm use H = exp (log (log N) / 200). The denominator is at
  least H to the power -17. The slowest envelope still beats exp (|y| / 2)
  after squaring V.
* Cut through Product insert a compact cutoff on the logarithmic variable.
  The error at the pole is estimated asymmetrically. A convolution bound on
  the Fourier side supplies uniform cubic decay for the truncated weight.
* Count through Primitive split the critical sum at the given height and at
  H to the power 2000, accounting for multiplicities. The smoothing exponent
  at the first split is at least 33/32 times log (log (log N)).
* Weight through Rows remove the cutoff, bound the loss on prime powers
  dividing the modulus, and apply orthogonality. Group characters by
  conductor and isolate the conductor-one term before squaring.
* Euler through PrimeBudget control the omitted conductors by Rankin's
  method and Mertens' second theorem. Parameters and Eventual combine the
  bounds, allowing thresholds to depend on w, B and epsilon.
-/

theorem Conjectures.Goldbach.C1SmoothMellinTransfer : (by
  classical
  exact let g := fun y : ℝ =>
      ((∫ t : ℝ, (Real.exp (-Real.cosh (6*t)) : ℂ) *
        Complex.exp (-((t*y : ℝ) : ℂ)*Complex.I)).re)/(2*Real.pi)
    let V := fun (m : ℕ) (w : ℝ → ℝ) (y : ℝ) =>
      ∫ s : ℝ, g (y-s)/g 0 * (Real.sinc (5*(y-s)))^m *
        ((m : ℝ)/(4*Real.pi))*Real.sinc ((m : ℝ)*(y-s)/4) *
        Real.exp (s/4)*w (Real.exp s)
    let U := fun (m : ℕ) (w : ℝ → ℝ) =>
      let A := fun x : ℝ => (x ^ (-(1/2) : ℝ)) * (V m w (Real.log x))^2
      fun x => A x / (∫ y in Set.Ioi (0 : ℝ), A y)
    let Q := fun (N : ℕ) (w : ℝ → ℝ) (B : ℝ) =>
      let l := Real.log (Real.log (N : ℝ))
      let m := ⌊Real.log l / 16⌋₊
      let T := B + Real.log (8*l)
      let R := Real.exp (10*l^2/Real.log l)
      (∑ d ∈ N.divisors, if hd : d ≠ 0 then
        letI : NeZero d := ⟨hd⟩
        if 1 < d ∧ (N : ℝ)/(d : ℝ) ≤ R then
          ∑ χ : DirichletCharacter ℂ d, if χ.IsPrimitive then
            (χ (-1 : ZMod d)).re *
              ‖∑' t : ℝ, let z : ℂ := 1/2 + (t : ℂ)*Complex.I
                if |t| ≤ T ∧ χ.LFunction z = 0 then
                  (analyticOrderNatAt χ.LFunction z : ℂ) *
                    (N : ℂ)^((t : ℂ)*Complex.I) *
                    (∫ x in Set.Ioi (0 : ℝ), (U m w x : ℂ)*(x : ℂ)^(z-1))
                else 0‖^2
          else 0
        else 0
      else 0)/(N : ℝ)
    (∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d) (z : ℂ),
      χ.IsPrimitive → 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2) →
    ∀ w : ℝ → ℝ, (ContDiff ℝ (↑(⊤ : ENat)) w ∧ HasCompactSupport w ∧
      Function.support w ⊆ Set.Ioo (42/100 : ℝ) (58/100) ∧ (∫ x : ℝ, (w x)^2) = 1) →
      ∃ B₀ : ℝ, 0 < B₀ ∧ ∀ B : ℝ, B₀ ≤ B → ∀ ε : ℝ, 0 < ε →
        ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
          let L := Real.log (N : ℝ)
          let m := ⌊Real.log (Real.log L) / 16⌋₊
          let S := ∑' p : ℕ × ℕ, if 0 < p.1 ∧ 0 < p.2 ∧
            N ∣ p.1+p.2 ∧ (p.1*p.2).Coprime N then
              ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
                U m w ((p.1 : ℝ)/N) * U m w ((p.2 : ℝ)/N)
            else 0
          |1 + Q N w B - (N.totient : ℝ)/(N : ℝ)^2*S| ≤ ε/L^2) := by
  exact SmoothCOne.prove_all
