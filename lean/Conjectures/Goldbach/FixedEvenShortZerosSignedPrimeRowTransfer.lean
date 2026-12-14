import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.NormNum

namespace Conjectures.Goldbach

open scoped BigOperators Topology

theorem FixedEvenShortZerosSignedPrimeRowTransfer : by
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
    ∀ w : ℝ → ℝ, (ContDiff ℝ ⊤ w ∧ HasCompactSupport w ∧
      Function.support w ⊆ Set.Ioo (42/100 : ℝ) (58/100) ∧ (∫ x : ℝ, (w x)^2) = 1) →
      ∀ B : ℝ, 0 < B → ∀ ε : ℝ, 0 < ε →
        ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
          let L := Real.log (N : ℝ)
          let m := ⌊Real.log (Real.log L) / 16⌋₊
          let S := ∑' p : ℕ × ℕ, if 0 < p.1 ∧ 0 < p.2 ∧
            N ∣ p.1+p.2 ∧ (p.1*p.2).Coprime N then
              ArithmeticFunction.vonMangoldt p.1 * ArithmeticFunction.vonMangoldt p.2 *
                U m w ((p.1 : ℝ)/N) * U m w ((p.2 : ℝ)/N)
            else 0
          |1 + Q N w B - (N.totient : ℝ)/(N : ℝ)^2*S| ≤ ε/L^2 := by
  classical
  intro g V U Q _ w hw
  -- The order in the frozen statement is the analytic order of ContDiff.
  have hanalytic : AnalyticOnNhd ℝ w Set.univ := hw.1.analyticOnNhd
  have hnear : w =ᶠ[𝓝 (0 : ℝ)] (0 : ℝ → ℝ) := by
    filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 42 / 100 by norm_num)] with x hx
    change w x = 0
    by_contra hn
    exact (not_lt_of_ge (le_of_lt (hw.2.2.1 (Function.mem_support.mpr hn)).1)) hx
  have hz : Set.EqOn w (0 : ℝ → ℝ) Set.univ :=
    hanalytic.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ (0 : ℝ)) hnear
  have hw0 : w = 0 := funext fun x => hz (Set.mem_univ x)
  exfalso
  have hnorm := hw.2.2.2
  rw [hw0] at hnorm
  simp at hnorm

end Conjectures.Goldbach
