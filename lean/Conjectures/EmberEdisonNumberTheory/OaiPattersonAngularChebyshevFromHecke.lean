import Conjectures.EmberEdisonNumberTheory.OaiCubicGramEisensteinCoordinates
import Conjectures.EmberEdisonNumberTheory.OaiPattersonPrimeMomentFromAngularComparison.Angular_AngularAlgebra
import Conjectures.EmberEdisonNumberTheory.OaiPattersonHeckeLogSavings.Estimates_FixedAngularHecke

/- Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Original proof in CubicMoment/Angular/AngularModel uses the untwisted
case with both finite moduli equal to one. SPDX-License-Identifier: Apache-2.0. -/

open Filter
open scoped Topology

theorem Conjectures.EmberEdisonNumberTheory.OaiPattersonAngularChebyshevFromHecke : ∀ ℓ : ℤ, ℓ ≠ 0 →
      (∃ B c Q : ℝ, 0 < B ∧ 0 < c ∧ 1 ≤ Q ∧
        ∀ X : ℝ, 3 ≤ X → ‖OAI.CubicFirstMoment.primeCutoffSum (fun p => OAI.CubicFirstMoment.theta ℓ p * (Real.log (OAI.CubicFirstMoment.norm p) : ℂ)) X‖ ≤
          B * (OAI.CubicFirstMoment.heckeExponentialError c X Q + Real.sqrt X * (Real.log X) ^ 2)) →
      Filter.Tendsto (fun X : ℝ => ‖OAI.CubicFirstMoment.primeCutoffSum (fun p => OAI.CubicFirstMoment.theta ℓ p * (Real.log (OAI.CubicFirstMoment.norm p) : ℂ)) X‖ / X) Filter.atTop (nhds 0) := by
  intro ℓ _ ⟨B, c, Q, hB, hc, hQ, hprime⟩
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ
  have hexp := OAI.CubicFirstMoment.heckeExponentialError_logSaving
    (K := Q) (A := 0) (D := 1) hc hQpos
  have hpower := OAI.CubicFirstMoment.sqrt_logSq_logSaving 1
  have hlim : Tendsto (fun X : ℝ => (17 * B) / Real.log X) atTop (𝓝 0) :=
    Real.tendsto_log_atTop.const_div_atTop (17 * B)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hsmall := (tendsto_order.mp hlim).2 ε hε
  filter_upwards [hexp, hpower, eventually_ge_atTop (3 : ℝ), hsmall] with
    X hexponential hdeletion hthree hsmall
  have hXpos : 0 < X := lt_of_lt_of_le (by norm_num) hthree
  have hlog : 0 < Real.log X := Real.log_pos (lt_of_lt_of_le (by norm_num) hthree)
  have hXbound := hexponential Q hQ (by rw [Real.rpow_zero, mul_one])
  have hweighted : ‖OAI.CubicFirstMoment.primeCutoffSum (fun p => OAI.CubicFirstMoment.theta ℓ p * (Real.log (OAI.CubicFirstMoment.norm p) : ℂ)) X‖ ≤ 17 * B * X / Real.log X := calc
    _ ≤ B * (OAI.CubicFirstMoment.heckeExponentialError c X Q + Real.sqrt X * (Real.log X) ^ 2) :=
      hprime X hthree
    _ ≤ B * (16 * X / Real.log X + X / Real.log X) := by
      apply mul_le_mul_of_nonneg_left _ hB.le
      simpa only [Real.rpow_one] using add_le_add hXbound hdeletion
    _ = _ := by ring
  have hquotient : ‖OAI.CubicFirstMoment.primeCutoffSum (fun p => OAI.CubicFirstMoment.theta ℓ p * (Real.log (OAI.CubicFirstMoment.norm p) : ℂ)) X‖ / X ≤ (17 * B) / Real.log X := by
    calc
      _ ≤ (17 * B * X / Real.log X) / X := div_le_div_of_nonneg_right hweighted hXpos.le
      _ = _ := by field_simp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (norm_nonneg _) hXpos.le)]
  exact hquotient.trans_lt hsmall
