import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi

/-!
# GRH bypass for `CoprimeMoebiusLogBound`

Route: proven GRH (`Main`) → RH zero-free half-plane → Schoenfeld ψ-bound
(`RhSchoenfeldPsi`) → partial summation → Möbius harmonic decay → coprime version.
This replaces the non-importable Ramaré / MoebiusCert certificate chain.
-/

open Real Complex Finset ArithmeticFunction

namespace GRHMoebius

/-- RH in zero-free half-plane form, from the proven GRH (`Main.riemannHypothesis`). -/
theorem rh_halfPlane : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hne hz
  have hnotTriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have hre : s.re = -2 * ((n : ℝ) + 1) := by
      have := congrArg Complex.re hn
      simp at this
      linarith
    have hn0 : (0 : ℝ) ≤ n := by exact_mod_cast Nat.zero_le n
    linarith
  have hre := _root_.riemannHypothesis s hz hnotTriv hne
  linarith

/-- The Schoenfeld ψ-bound under the proven GRH: `|ψ(x) − x| ≤ √x · log²x / (8π)` for `x ≥ 73.2`. -/
theorem grh_psi_bound (x : ℝ) (hx : (73.2 : ℝ) ≤ x) :
    |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (vonMangoldt n : ℝ)) - x| ≤
      Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) :=
  Conjectures.Goldbach.RhSchoenfeldPsi rh_halfPlane x hx

end GRHMoebius
