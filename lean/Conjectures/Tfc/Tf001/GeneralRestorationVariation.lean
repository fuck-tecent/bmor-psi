import Conjectures.Tfc.Tf000
import Conjectures.Tfc.Tf001.RestorationDerivatives

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.

/-!
# General-parameter first variation of the restored energy

TfcTf000-F016-general-restoration-variation translates shell-boundary-law.md
S1d and the normalized first-order consequence of S1e. The scalar cost is
the frozen original `restoredEnergy N alpha p C D`, with arbitrary positive
original parameters; no special tuple or rescaled local cost is substituted.

The derivative theorem differentiates the actual scalar path. The limit
theorem accepts explicit normalized jets of genuine scalar cost paths and a
vanishing nonzero normalization scale. It does not assert physical shell jets,
ground-state minimality, a quadratic remainder estimate, or J-STRICT.
-/

noncomputable section

namespace TfcTf000.Restoration

open Filter
open scoped Topology

private theorem restoringRatio_as_quotient (N alpha p C D : ℝ) :
    restoringRatio N alpha p C D = (2 * p * N / (N + alpha)) * C / D := by
  unfold restoringRatio
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem constraint_interaction_formula {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p) (hD : 0 < D)
    (hP : scalarPohozaev N alpha p C D = 0) :
    D = 2 * p * N * C / (N + alpha) := by
  have hr := restoringRatio_eq_one_at_constraint hN ha hp hD hP
  unfold restoringRatio at hr
  have hbalance := (div_eq_iff
    (mul_ne_zero (ne_of_gt (add_pos hN ha)) (ne_of_gt hD))).1 hr
  apply (eq_div_iff (ne_of_gt (add_pos hN ha))).2
  nlinarith only [hbalance]

/-- The exact coefficient at the original positive own-P fixed point. -/
private theorem constraint_first_variation_coefficient {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D) (hP : scalarPohozaev N alpha p C D = 0)
    (c d : ℝ) :
    alpha / (N + alpha) * c +
      (alpha / (N + alpha) * C) * (N / alpha) *
        (((2 * p * N / (N + alpha)) * c - d) / D) = c - d / (2 * p) := by
  rw [constraint_interaction_formula hN ha hp hD hP]
  field_simp [ne_of_gt hN, ne_of_gt ha, ne_of_gt hp, ne_of_gt hC,
    ne_of_gt (add_pos hN ha)] <;> ring

/-- Actual derivative of the original restored-energy path at a positive own-P point. -/
theorem restoredEnergy_variation_hasDerivAt_at_constraint
    {N alpha p : ℝ} {C D : ℝ → ℝ} {x c d : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C x) (hD : 0 < D x)
    (hP : scalarPohozaev N alpha p (C x) (D x) = 0)
    (hc : HasDerivAt C c x) (hd : HasDerivAt D d x) :
    HasDerivAt (fun t => restoredEnergy N alpha p (C t) (D t))
      (c - d / (2 * p)) x := by
  let k : ℝ := 2 * p * N / (N + alpha)
  have hratio_one := restoringRatio_eq_one_at_constraint hN ha hp hD hP
  have hbalance : k * C x = D x := by
    have h := hratio_one
    rw [restoringRatio_as_quotient] at h
    simpa only [k, one_mul] using (div_eq_iff (ne_of_gt hD)).1 h
  have hratio : HasDerivAt (fun t => restoringRatio N alpha p (C t) (D t))
      ((k * c - d) / D x) x := by
    have hfun : (fun t => restoringRatio N alpha p (C t) (D t)) =
        (fun t => k * C t / D t) := by
      funext t
      exact restoringRatio_as_quotient N alpha p (C t) (D t)
    rw [hfun]
    refine ((hc.const_mul k).div hd (ne_of_gt hD)).congr_deriv ?_
    rw [hbalance]
    field_simp [ne_of_gt hD] <;> ring
  have hpow := hratio.rpow_const (p := N / alpha)
    (Or.inl (ne_of_gt (restoringRatio_pos hN ha hp hC hD)))
  have hJ := (hc.const_mul (alpha / (N + alpha))).mul hpow
  refine hJ.congr_deriv ?_
  simp only [hratio_one, Real.one_rpow, mul_one]
  calc
    alpha / (N + alpha) * c + alpha / (N + alpha) * C x *
        ((k * c - d) / D x * (N / alpha)) =
        alpha / (N + alpha) * c + (alpha / (N + alpha) * C x) *
          (N / alpha) * ((k * c - d) / D x) := by ring
    _ = c - d / (2 * p) :=
      constraint_first_variation_coefficient hN ha hp hC hD hP c d

/-- The literal derivative, not an auxiliary expression with the same proposed name. -/
theorem restoredEnergy_variation_deriv_at_constraint
    {N alpha p : ℝ} {C D : ℝ → ℝ} {x c d : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C x) (hD : 0 < D x)
    (hP : scalarPohozaev N alpha p (C x) (D x) = 0)
    (hc : HasDerivAt C c x) (hd : HasDerivAt D d x) :
    deriv (fun t => restoredEnergy N alpha p (C t) (D t)) x = c - d / (2 * p) :=
  (restoredEnergy_variation_hasDerivAt_at_constraint hN ha hp hC hD hP hc hd).deriv

private theorem tendsto_cost_of_normalized_jet {ι : Type*} {L : Filter ι}
    {F m : ι → ℝ} {F0 d : ℝ}
    (hm : Tendsto m L (𝓝 0)) (hmne : ∀ᶠ i in L, m i ≠ 0)
    (hjet : Tendsto (fun i => (F i - F0) / m i) L (𝓝 d)) :
    Tendsto F L (𝓝 F0) := by
  have hmul : Tendsto (fun i => ((F i - F0) / m i) * m i) L (𝓝 0) := by
    simpa only [mul_zero] using hjet.mul hm
  have heq : (fun i => ((F i - F0) / m i) * m i) =ᶠ[L] fun i => F i - F0 := by
    filter_upwards [hmne] with i hi
    exact div_mul_cancel₀ _ hi
  have hdiff := (tendsto_congr' heq).1 hmul
  have hcost : Tendsto (fun i => (F i - F0) + F0) L (𝓝 (0 + F0)) :=
    hdiff.add tendsto_const_nhds
  simpa only [sub_add_cancel, zero_add] using hcost

private theorem updated_slope_mul_delta (f : ℝ → ℝ) (a d b : ℝ) :
    Function.update (fun y => (f y - f a) / (y - a)) a d b * (b - a) =
      f b - f a := by
  by_cases h : b = a
  · simp [h]
  · rw [Function.update_of_ne h]
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr h)

/--
Normalized first variation of genuine scalar cost paths. Neither a two-sided
shell derivative nor differentiability of these paths is assumed. The jets
and scale convergence are explicit analytic premises.
-/
theorem restoredEnergy_normalized_first_variation
    {ι : Type*} {L : Filter ι} {C D m : ι → ℝ} {N alpha p C0 D0 c d : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C0) (hD : 0 < D0)
    (hP : scalarPohozaev N alpha p C0 D0 = 0)
    (hm : Tendsto m L (𝓝 0)) (hmne : ∀ᶠ i in L, m i ≠ 0)
    (hCjet : Tendsto (fun i => (C i - C0) / m i) L (𝓝 c))
    (hDjet : Tendsto (fun i => (D i - D0) / m i) L (𝓝 d)) :
    Tendsto (fun i =>
      (restoredEnergy N alpha p (C i) (D i) - restoredEnergy N alpha p C0 D0) / m i)
      L (𝓝 (c - d / (2 * p))) := by
  classical
  let a : ℝ := alpha / (N + alpha)
  let beta : ℝ := N / alpha
  let k : ℝ := 2 * p * N / (N + alpha)
  let R : ι → ℝ := fun i => restoringRatio N alpha p (C i) (D i)
  have hRform (i : ι) : R i = k * C i / D i :=
    restoringRatio_as_quotient N alpha p (C i) (D i)
  have hbase : k * C0 / D0 = 1 := by
    simpa only [restoringRatio_as_quotient, k] using
      restoringRatio_eq_one_at_constraint hN ha hp hD hP
  have hbalance : k * C0 = D0 := by
    simpa only [one_mul] using (div_eq_iff (ne_of_gt hD)).1 hbase
  have hCt := tendsto_cost_of_normalized_jet hm hmne hCjet
  have hDt := tendsto_cost_of_normalized_jet hm hmne hDjet
  have hRt : Tendsto R L (𝓝 1) := by
    have h := (hCt.const_mul k).div hDt (ne_of_gt hD)
    rw [hbase] at h
    exact Tendsto.congr (fun i => (hRform i).symm) h
  have hDne : ∀ᶠ i in L, D i ≠ 0 :=
    hDt.eventually (eventually_ne_nhds (ne_of_gt hD))
  have hratioJet : Tendsto (fun i => (R i - 1) / m i) L (𝓝 ((k * c - d) / D0)) := by
    have h := ((hCjet.const_mul k).sub hDjet).div hDt (ne_of_gt hD)
    have heq : (fun i => (k * ((C i - C0) / m i) - (D i - D0) / m i) / D i) =ᶠ[L]
        fun i => (R i - 1) / m i := by
      filter_upwards [hmne, hDne] with i hmi hDi
      rw [hRform, ← hbalance]
      field_simp [hmi, hDi] <;> ring
    exact (tendsto_congr' heq).1 h
  have hpowDerivative : HasDerivAt (fun y : ℝ => y ^ beta) beta 1 := by
    simpa only [Real.one_rpow, mul_one] using
      Real.hasDerivAt_rpow_const (x := 1) (p := beta) (Or.inl one_ne_zero)
  have hpowLimit : Tendsto (fun i => (R i) ^ beta) L (𝓝 1) := by
    simpa only [Real.one_rpow, Function.comp_def] using hpowDerivative.continuousAt.tendsto.comp hRt
  let S : ℝ → ℝ := Function.update (fun y => (y ^ beta - 1) / (y - 1)) 1 beta
  have hSlopeContinuous : ContinuousAt S 1 := by
    simpa only [S, Real.one_rpow] using hpowDerivative.continuousAt_div
  have hSlopeLimit : Tendsto (fun i => S (R i)) L (𝓝 beta) := by
    simpa only [S, Function.update_self, Function.comp_def] using hSlopeContinuous.tendsto.comp hRt
  have hSlopeFactor (i : ι) : S (R i) * (R i - 1) = (R i) ^ beta - 1 := by
    simpa only [S, Real.one_rpow] using
      updated_slope_mul_delta (fun y => y ^ beta) 1 beta (R i)
  have hJbase : restoredEnergy N alpha p C0 D0 = a * C0 := by
    unfold restoredEnergy
    rw [restoringRatio_eq_one_at_constraint hN ha hp hD hP, Real.one_rpow, mul_one]
  have hJpath (i : ι) : restoredEnergy N alpha p (C i) (D i) = a * C i * (R i) ^ beta := rfl
  have hlimit := ((hCjet.const_mul a).mul hpowLimit).add
    ((hSlopeLimit.const_mul (a * C0)).mul hratioJet)
  have hcoefficient : a * c * 1 + (a * C0) * beta * ((k * c - d) / D0) =
      c - d / (2 * p) := by
    simpa only [a, beta, k, mul_one] using
      constraint_first_variation_coefficient hN ha hp hC hD hP c d
  rw [hcoefficient] at hlimit
  refine Tendsto.congr (fun i => ?_) hlimit
  calc
    a * ((C i - C0) / m i) * (R i) ^ beta +
        (a * C0 * S (R i)) * ((R i - 1) / m i) =
        a * ((C i - C0) / m i) * (R i) ^ beta +
          a * C0 * (S (R i) * (R i - 1)) / m i := by ring
    _ = a * ((C i - C0) / m i) * (R i) ^ beta +
          a * C0 * ((R i) ^ beta - 1) / m i := by rw [hSlopeFactor]
    _ = (a * C i * (R i) ^ beta - a * C0) / m i := by ring
    _ = (restoredEnergy N alpha p (C i) (D i) - restoredEnergy N alpha p C0 D0) / m i := by
      rw [hJpath, hJbase]

end TfcTf000.Restoration
