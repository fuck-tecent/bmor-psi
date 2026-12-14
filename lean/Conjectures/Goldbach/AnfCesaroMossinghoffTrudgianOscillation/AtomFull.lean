import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Atom
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PrimeLog
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PiHalf

/-! Specialization to the explicit integer formulas for π/2 and log n. -/

namespace CesOsc.Fixed

theorem atom_pihalf_primeLog_bound_small {k u y n : ℕ} (hk : 24 ≤ k) (hn : 1 ≤ n)
    (hn' : n ≤ 4096) (hu : (u : ℝ) / S k ≤ 1601) (hy : sqrtCheck k n y = true) :
    ‖(n : ℂ) ^ (-rho ((u : ℝ) / S k)) -
       cv k (S k) (atom k (pihalf k) u (primeLog k n) y)‖ ≤ (2 : ℝ)^137 / S k :=
  atom_bound_small hk hn hn' hu (pihalf_bound_exp k) (abs_primeLog_sub k hn hn') hy

theorem atom_pihalf_primeLog_bound {k u y n : ℕ} (hk : 512 ≤ k) (hn : 1 ≤ n)
    (hn' : n ≤ 4096) (hu : (u : ℝ) / S k ≤ 1601) (hy : sqrtCheck k n y = true) :
    ‖(n : ℂ) ^ (-rho ((u : ℝ) / S k)) -
       cv k (S k) (atom k (pihalf k) u (primeLog k n) y)‖ ≤ (2 : ℝ)^256 / S k :=
  atom_bound hk hn hn' hu (pihalf_bound_exp k) (abs_primeLog_sub k hn hn') hy

end CesOsc.Fixed
