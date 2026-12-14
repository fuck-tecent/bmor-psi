import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Scalar conclusion of the two shell variations

This file translates S5 and its elementary inverse-nondegeneracy consequence
from the existing shell-boundary-law proof. The input inequalities are the
conclusions of S3 and S4. Their derivation from full Pohozaev minimality, shell
limits, and exact spatial restoration is not supplied by this scalar module.

All nonintegral powers are real powers. No ground-state conclusion is declared.
-/

namespace TfcTf000.BoundaryScalar

/-- The local cost of a shell carrying the boundary amplitude. -/
noncomputable def localCost (q lam : ℝ) : ℝ := lam ^ 2 / 2 + lam ^ q / q

/-- The scalar positive-region potential-amplitude relation. -/
noncomputable def boundaryNonlinearity (p q s : ℝ) : ℝ :=
  s ^ (2 - p) + s ^ (q - p)

/-- The threshold in the published source, in the fixed-coefficient normalization. -/
noncomputable def lambdaStar (p q : ℝ) : ℝ :=
  ((p - 2) / (q - p)) ^ (1 / (q - 2))

/-- The positive scalar root forced by both shell inequalities. -/
noncomputable def jumpValue (p q : ℝ) : ℝ :=
  (q * (p - 2) / (2 * (q - p))) ^ (1 / (q - 2))

/-- The distinct deletion and insertion inequalities yield equality. -/
theorem balance_of_shell_variations {p q lam V : ℝ}
    (hinner : 0 ≤ -localCost q lam + V * lam ^ p / p)
    (houter : 0 ≤ localCost q lam - V * lam ^ p / p) :
    localCost q lam = V * lam ^ p / p := by
  linarith

/-- Passing the positive-region equation to a positive trace gives this product identity. -/
theorem boundary_interaction {p q lam V : ℝ} (hlam : 0 < lam)
    (hV : V = boundaryNonlinearity p q lam) :
    V * lam ^ p = lam ^ 2 + lam ^ q := by
  have htwo : lam ^ (2 - p) * lam ^ p = lam ^ 2 := by
    rw [← Real.rpow_add hlam]
    rw [show (2 - p) + p = (2 : ℝ) by ring, Real.rpow_two]
  have hq : lam ^ (q - p) * lam ^ p = lam ^ q := by
    rw [← Real.rpow_add hlam, sub_add_cancel]
  rw [hV, boundaryNonlinearity, add_mul, htwo, hq]

/-- Exact coefficient identity, before dividing by the positive squared trace. -/
theorem boundary_scalar_balance {p q lam V : ℝ} (hp : 2 < p) (hpq : p < q)
    (hlam : 0 < lam) (hV : V = boundaryNonlinearity p q lam)
    (hinner : 0 ≤ -localCost q lam + V * lam ^ p / p)
    (houter : 0 ≤ localCost q lam - V * lam ^ p / p) :
    q * (p - 2) * lam ^ 2 = 2 * (q - p) * lam ^ q := by
  have hp0 : p ≠ 0 := ne_of_gt (by linarith : 0 < p)
  have hq0 : q ≠ 0 := ne_of_gt (by linarith : 0 < q)
  have hbalance := balance_of_shell_variations hinner houter
  rw [localCost, boundary_interaction hlam hV] at hbalance
  field_simp [hp0, hq0] at hbalance
  nlinarith only [hbalance]

/-- S5: the exact jump law follows from the two independent scalar variations and S0. -/
theorem boundary_scalar_power {p q lam V : ℝ} (hp : 2 < p) (hpq : p < q)
    (hlam : 0 < lam) (hV : V = boundaryNonlinearity p q lam)
    (hinner : 0 ≤ -localCost q lam + V * lam ^ p / p)
    (houter : 0 ≤ localCost q lam - V * lam ^ p / p) :
    lam ^ (q - 2) = q * (p - 2) / (2 * (q - p)) := by
  have hfactor : lam ^ q = lam ^ 2 * lam ^ (q - 2) := by
    calc
      lam ^ q = lam ^ ((2 : ℝ) + (q - 2)) := by congr 1 <;> ring
      _ = lam ^ 2 * lam ^ (q - 2) := by
        rw [Real.rpow_add hlam, Real.rpow_two]
  have hbalance := boundary_scalar_balance hp hpq hlam hV hinner houter
  rw [hfactor] at hbalance
  apply (eq_div_iff (by positivity : 2 * (q - p) ≠ 0)).2
  apply mul_left_cancel₀ (pow_ne_zero 2 hlam.ne')
  nlinarith only [hbalance]

/-- Uniqueness of the positive real root, with no integer-exponent restriction. -/
theorem positive_root_of_power {p q lam : ℝ} (hp : 2 < p) (hpq : p < q)
    (hlam : 0 < lam)
    (hlaw : lam ^ (q - 2) = q * (p - 2) / (2 * (q - p))) :
    lam = jumpValue p q := by
  have hq2 : 0 < q - 2 := by linarith
  have hq0 : 0 < q := by linarith
  have hp2 : 0 < p - 2 := sub_pos.mpr hp
  have hqp : 0 < q - p := sub_pos.mpr hpq
  have hbase : 0 ≤ q * (p - 2) / (2 * (q - p)) := by positivity
  unfold jumpValue
  rw [one_div]
  exact (Real.eq_rpow_inv hlam.le hbase hq2.ne').2 hlaw

/-- A positive threshold exists in the exact range q > p > 2. -/
theorem lambdaStar_pos {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    0 < lambdaStar p q := by
  unfold lambdaStar
  exact Real.rpow_pos_of_pos (div_pos (sub_pos.mpr hp) (sub_pos.mpr hpq)) _

/-- The source threshold has the exact (q - 2)-power specified by its definition. -/
theorem lambdaStar_power {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    (lambdaStar p q) ^ (q - 2) = (p - 2) / (q - p) := by
  have hq2 : 0 < q - 2 := by linarith
  unfold lambdaStar
  rw [one_div, Real.rpow_inv_rpow (by positivity) hq2.ne']

/-- The positive root factors as the source threshold times the exact q/2 correction. -/
theorem factor_of_power {p q lam : ℝ} (hp : 2 < p) (hpq : p < q)
    (hlam : 0 < lam)
    (hlaw : lam ^ (q - 2) = q * (p - 2) / (2 * (q - p))) :
    lam = (q / 2) ^ (1 / (q - 2)) * lambdaStar p q := by
  have hq0 : 0 < q := by linarith
  have hbase : q * (p - 2) / (2 * (q - p)) =
      (q / 2) * ((p - 2) / (q - p)) := by
    field_simp
  rw [positive_root_of_power hp hpq hlam hlaw]
  unfold jumpValue lambdaStar
  rw [hbase, Real.mul_rpow (by positivity) (by positivity)]

/-- Strictness is a scalar consequence of q/2 > 1 and the positive threshold. -/
theorem strict_threshold_of_power {p q lam : ℝ} (hp : 2 < p) (hpq : p < q)
    (hlam : 0 < lam)
    (hlaw : lam ^ (q - 2) = q * (p - 2) / (2 * (q - p))) :
    lambdaStar p q < lam := by
  have hq2 : 0 < q - 2 := by linarith
  have hfactor : 1 < (q / 2) ^ (1 / (q - 2)) :=
    Real.one_lt_rpow (by linarith) (one_div_pos.mpr hq2)
  calc
    lambdaStar p q = 1 * lambdaStar p q := by ring
    _ < (q / 2) ^ (1 / (q - 2)) * lambdaStar p q :=
      mul_lt_mul_of_pos_right hfactor (lambdaStar_pos hp hpq)
    _ = lam := (factor_of_power hp hpq hlam hlaw).symm

/-- The exact derivative formula for the scalar potential-amplitude function. -/
theorem hasDerivAt_boundaryNonlinearity {p q lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (boundaryNonlinearity p q)
      (lam ^ (1 - p) * (-(p - 2) + (q - p) * lam ^ (q - 2))) lam := by
  have hd : HasDerivAt (boundaryNonlinearity p q)
      ((2 - p) * lam ^ ((2 - p) - 1) +
        (q - p) * lam ^ ((q - p) - 1)) lam :=
    (Real.hasDerivAt_rpow_const (p := 2 - p) (Or.inl hlam.ne')).add
      (Real.hasDerivAt_rpow_const (p := q - p) (Or.inl hlam.ne'))
  convert hd using 1
  rw [show (2 - p) - 1 = 1 - p by ring,
    show (q - p) - 1 = (1 - p) + (q - 2) by ring, Real.rpow_add hlam]
  ring

/-- At the exact jump value, the derivative is the explicit positive coefficient. -/
theorem hasDerivAt_of_power {p q lam : ℝ} (hp : 2 < p) (hpq : p < q)
    (hlam : 0 < lam)
    (hlaw : lam ^ (q - 2) = q * (p - 2) / (2 * (q - p))) :
    HasDerivAt (boundaryNonlinearity p q)
      (lam ^ (1 - p) * (p - 2) * (q - 2) / 2) lam := by
  have hqp : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
  have hbracket : -(p - 2) + (q - p) * lam ^ (q - 2) =
      (p - 2) * (q - 2) / 2 := by
    rw [hlaw]
    field_simp [hqp]
    ring
  convert hasDerivAt_boundaryNonlinearity hlam using 1
  rw [hbracket]
  ring

/-- The scalar inverse is nondegenerate at the trace forced by both shell variations. -/
theorem derivative_pos_of_power {p q lam : ℝ} (hp : 2 < p) (hpq : p < q)
    (hlam : 0 < lam)
    (hlaw : lam ^ (q - 2) = q * (p - 2) / (2 * (q - p))) :
    0 < deriv (boundaryNonlinearity p q) lam := by
  rw [(hasDerivAt_of_power hp hpq hlam hlaw).deriv]
  exact div_pos
    (mul_pos (mul_pos (Real.rpow_pos_of_pos hlam _) (sub_pos.mpr hp))
      (by linarith : 0 < q - 2)) (by norm_num)

/-- The complete scalar chain; its analytic input consists of S0, S3c, and S4b. -/
theorem boundary_scalar_chain {p q lam V : ℝ} (hp : 2 < p) (hpq : p < q)
    (hlam : 0 < lam) (hV : V = boundaryNonlinearity p q lam)
    (hinner : 0 ≤ -localCost q lam + V * lam ^ p / p)
    (houter : 0 ≤ localCost q lam - V * lam ^ p / p) :
    lam ^ (q - 2) = q * (p - 2) / (2 * (q - p)) ∧
    lam = jumpValue p q ∧
    lam = (q / 2) ^ (1 / (q - 2)) * lambdaStar p q ∧
    lambdaStar p q < lam ∧
    0 < deriv (boundaryNonlinearity p q) lam := by
  have hlaw := boundary_scalar_power hp hpq hlam hV hinner houter
  exact ⟨hlaw, positive_root_of_power hp hpq hlam hlaw,
    factor_of_power hp hpq hlam hlaw, strict_threshold_of_power hp hpq hlam hlaw,
    derivative_pos_of_power hp hpq hlam hlaw⟩

/-- The exact p=5/2, q=4 prediction, relevant to the retained numerical-source tension. -/
theorem trace_power_p_five_halves_q_four {lam V : ℝ} (hlam : 0 < lam)
    (hV : V = boundaryNonlinearity (5 / 2) 4 lam)
    (hinner : 0 ≤ -localCost 4 lam + V * lam ^ (5 / 2 : ℝ) / (5 / 2))
    (houter : 0 ≤ localCost 4 lam - V * lam ^ (5 / 2 : ℝ) / (5 / 2)) :
    lam ^ 2 = (2 / 3 : ℝ) := by
  have hlaw := boundary_scalar_power (by norm_num : (2 : ℝ) < 5 / 2)
    (by norm_num : (5 / 2 : ℝ) < 4) hlam hV hinner houter
  norm_num [Real.rpow_two] at hlaw
  exact hlaw

end TfcTf000.BoundaryScalar
