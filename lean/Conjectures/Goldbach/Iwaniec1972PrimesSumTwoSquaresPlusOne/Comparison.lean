import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Terminal
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.ContinuousMass
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.EulerLimit

open Finset Filter Real
open scoped ENNReal
namespace IwaniecShift

/-- The continuous mass identity supplies the sharp constant once finite-depth
prime quadrature and a uniform remainder have been established. -/
theorem diagonal_of_comparison
    (finiteDepth : ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ D : ℕ in atTop,
      terminalMass (2*n) false D D ≤ sieveEuler D *
        ((∑ j ∈ range n, ContinuousMass.evenEndpoint j).toReal + ε))
    (remainder : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ᶠ D : ℕ in atTop,
      terminalMass D false D D - terminalMass (2*n) false D D ≤ ε*sieveEuler D) :
    ∀ η : ℝ, 0 < η → ∀ᶠ D : ℕ in atTop,
      -(η/Real.sqrt (Real.log D)) ≤ lowerMain D D := by
  obtain ⟨c,hc,hlim⟩ := sieveEuler_limit
  intro η hη
  let ε := η/(4*c)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨n,hn⟩ := remainder ε hε
  have hsum : (∑ j ∈ range n, ContinuousMass.evenEndpoint j) ≤ 1 := by
    rw [← ContinuousMass.endpoint_budget n]
    exact le_add_self
  have hr : (∑ j ∈ range n, ContinuousMass.evenEndpoint j).toReal ≤ 1 :=
    (ENNReal.toReal_mono ENNReal.one_ne_top hsum).trans_eq ENNReal.toReal_one
  filter_upwards [hn,finiteDepth n ε hε,hlim.eventually_lt_const (show c < 2*c by linarith),
    eventually_ge_atTop (2:ℕ)] with D ht hf he hD
  have hS := sieveEuler_pos D
  have hd2 : 1 < D := by omega
  have hd := Real.sqrt_pos.mpr (Real.log_pos (by exact_mod_cast hd2 : (1:ℝ)<D))
  apply (diagonal_iff_terminal D hd2 _).mpr
  have h1 := mul_le_mul_of_nonneg_left (add_le_add_right hr ε) hS.le
  have h2 : (2*ε)*sieveEuler D ≤ η/Real.sqrt (Real.log D) := by
    apply (le_div_iff₀ hd).mpr
    change sieveEuler D * Real.sqrt (Real.log D) < 2*c at he
    have h := mul_le_mul_of_nonneg_left he.le (show 0 ≤ 2*ε by positivity)
    have eq : 2*ε*(2*c) = η := by dsimp [ε]; field_simp; norm_num
    rw [eq] at h
    linarith only [h]
  linarith only [ht,hf,h1,h2]

end IwaniecShift
