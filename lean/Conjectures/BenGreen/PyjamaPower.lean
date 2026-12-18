import Mathlib
import Conjectures.BenGreen.PyjamaPower.Defs
import Conjectures.BenGreen.PyjamaPower.PrimesAndDiff
import Conjectures.BenGreen.PyjamaPower.RingAlgebra
import Conjectures.BenGreen.PyjamaPower.Beal55Bridge
import Conjectures.BenGreen.PyjamaPower.RationalRotationsCore
import Conjectures.BenGreen.PyjamaPower.RationalRotations
import Conjectures.BenGreen.PyjamaPower.FiniteCirclesCore
import Conjectures.BenGreen.PyjamaPower.FiniteCirclesPrime
import Conjectures.BenGreen.PyjamaPower.FiniteCircles
import Conjectures.BenGreen.PyjamaPower.SamplingCore
import Conjectures.BenGreen.PyjamaPower.Sampling
import Conjectures.BenGreen.PyjamaPower.CoverAndMain

theorem Conjectures.BenGreen.PyjamaPower : (by
  classical
  exact
    ∃ C b : ℝ, 0 < b ∧ ∀ ε : ℝ, 0 < ε → ε ≤ b → ((sInf {n : ℕ | ∃ T : Finset ℝ, T.card = n ∧ ∀ z : ℂ, ∃ θ ∈ T, ∃ w : ℂ, (∃ k : ℤ, |w.re - (k : ℝ)| ≤ ε) ∧ Complex.exp ((θ : ℂ)*Complex.I)*w=z} : ℕ) : ℝ) ≤ ε^(-C)) :=
  PyjamaUpper.pyjama_power_of_hyps
    PyjamaUpper.primesMod12Hyp_true
    (PyjamaUpper.lem_approx PyjamaUpper.primeMod4Hyp_true)
    (PyjamaUpper.lem_sample PyjamaUpper.lem_local)
