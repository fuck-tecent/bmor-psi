import Mathlib
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBDH
















namespace Conjectures.Goldbach.Maynard11over21

open Finset Filter Complex
open scoped BigOperators Topology Classical ComplexConjugate

noncomputable section



lemma h5TripleRoughDispersion_z0Param_one_le {x : ℝ} (hx : 16 ≤ x) : 1 ≤ z0Param x := by
  have hx1 : 1 < x := by linarith
  have hlogx_gt2 : 2 < Real.log x := by
    have h1 : Real.exp 2 < 16 := by
      have he3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
      have hsq : (Real.exp 1) ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
      linarith
    simpa using Real.log_lt_log (Real.exp_pos 2) (lt_of_lt_of_le h1 hx)
  have hu_pos : 0 < Real.log (Real.log x) := Real.log_pos (by linarith)
  unfold z0Param
  exact Real.one_le_rpow hx1.le (by positivity)


end
end Conjectures.Goldbach.Maynard11over21
