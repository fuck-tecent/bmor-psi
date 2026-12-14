import Conjectures.Tfc.Tf000.Definitions
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# A qualitative Young criterion for the original interaction

Claim TfcTf000-F012-young-energy-integrability translates the standard trilinear
Young argument. It proves product integrability from actual `MemLp` hypotheses,
using weighted AM-GM and Lebesgue-measure-preserving shears. The two real-valued
densities may differ, and the kernel need not be even or nonnegative.

This file supplies the analytic criterion for a later Riesz near/far splitting.
It does not assume `AdmissibleInteractionFiniteness`, restrict admissible profiles,
or infer uniqueness. The original Riesz kernel and parameter-domain input must
still be supplied by that consumer.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TfcTf000.YoungEnergy

/-- The pointwise three-factor Young domination, including zero bases. -/
private theorem weightedYoung_bound {r t x y z : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * z * y ≤
      (1 - 1 / t) * (x ^ r * y ^ r) +
      (1 / (2 * t)) * (x ^ r * z ^ t) +
      (1 / (2 * t)) * (y ^ r * z ^ t) := by
  let a : ℝ := 1 - 1 / t
  let b : ℝ := 1 / (2 * t)
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hrelation : 2 * t + r = 2 * r * t := by
    have h := hbalance
    field_simp [ne_of_gt hr, ne_of_gt ht0] at h
    nlinarith [h]
  have ha : 0 ≤ a := by
    have hi : 1 / t ≤ 1 := (div_le_iff₀ ht0).2 (by linarith)
    dsimp [a]
    linarith
  have hb : 0 ≤ b := by
    dsimp [b]
    positivity
  have hsum : a + b + b = 1 := by
    dsimp [a, b]
    field_simp [ne_of_gt ht0] <;> ring
  have hxy : r * a + r * b = 1 := by
    dsimp [a, b]
    field_simp [ne_of_gt ht0] <;> nlinarith [hrelation]
  have hzexp : t * b + t * b = 1 := by
    dsimp [b]
    field_simp [ne_of_gt ht0] <;> ring
  have hfactor :
      (x ^ r * y ^ r) ^ a * (x ^ r * z ^ t) ^ b * (y ^ r * z ^ t) ^ b =
        x * y * z := by
    rw [Real.mul_rpow (Real.rpow_nonneg hx r) (Real.rpow_nonneg hy r),
      Real.mul_rpow (Real.rpow_nonneg hx r) (Real.rpow_nonneg hz t),
      Real.mul_rpow (Real.rpow_nonneg hy r) (Real.rpow_nonneg hz t)]
    simp_rw [← Real.rpow_mul hx, ← Real.rpow_mul hy, ← Real.rpow_mul hz]
    calc
      x ^ (r * a) * y ^ (r * a) * (x ^ (r * b) * z ^ (t * b)) *
          (y ^ (r * b) * z ^ (t * b)) =
          (x ^ (r * a) * x ^ (r * b)) *
            (y ^ (r * a) * y ^ (r * b)) *
            (z ^ (t * b) * z ^ (t * b)) := by ring
      _ = x ^ (r * a + r * b) * y ^ (r * a + r * b) * z ^ (t * b + t * b) := by
        rw [← Real.rpow_add_of_nonneg hx (mul_nonneg hr.le ha) (mul_nonneg hr.le hb),
          ← Real.rpow_add_of_nonneg hy (mul_nonneg hr.le ha) (mul_nonneg hr.le hb),
          ← Real.rpow_add_of_nonneg hz (mul_nonneg ht0.le hb) (mul_nonneg ht0.le hb)]
      _ = x * y * z := by rw [hxy, hzexp, Real.rpow_one, Real.rpow_one, Real.rpow_one]
  have hgm := Real.geom_mean_le_arith_mean3_weighted ha hb hb
    (mul_nonneg (Real.rpow_nonneg hx r) (Real.rpow_nonneg hy r))
    (mul_nonneg (Real.rpow_nonneg hx r) (Real.rpow_nonneg hz t))
    (mul_nonneg (Real.rpow_nonneg hy r) (Real.rpow_nonneg hz t)) hsum
  rw [hfactor] at hgm
  simpa only [a, b, mul_assoc, mul_left_comm, mul_comm] using hgm

/-- Core mixed trilinear criterion. All three factors are genuine `MemLp` inputs. -/
theorem trilinear_integrable_of_one_lt_t {N : ℕ} {f g K : Profile N} {r t : ℝ}
    (hr : 0 < r) (ht : 1 < t) (hbalance : 2 / r + 1 / t = 2)
    (hf : MemLp f (ENNReal.ofReal r) (lebesgue N))
    (hg : MemLp g (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N)) :
    Integrable (fun z : Space N × Space N => f z.1 * K (z.1 - z.2) * g z.2)
      ((lebesgue N).prod (lebesgue N)) := by
  dsimp only [lebesgue] at hf hg hK ⊢
  have ht0 : 0 < t := lt_trans zero_lt_one ht
  have hfP : Integrable (fun x => |f x| ^ r) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top
  have hgP : Integrable (fun x => |g x| ^ r) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr.le] using
      hg.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top
  have hKP : Integrable (fun x => |K x| ^ t) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht0.le] using
      hK.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
  have hfg : Integrable (fun z : Space N × Space N => |f z.1| ^ r * |g z.2| ^ r)
      ((volume : Measure (Space N)).prod volume) := hfP.mul_prod hgP
  have hfK : Integrable
      (fun z : Space N × Space N => |f z.1| ^ r * |K (z.1 - z.2)| ^ t)
      ((volume : Measure (Space N)).prod volume) := by
    have h := (measurePreserving_prod_sub (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hfP.mul_prod hKP.comp_neg)
    simpa only [Function.comp_def, neg_sub] using h
  have hgK : Integrable
      (fun z : Space N × Space N => |g z.2| ^ r * |K (z.1 - z.2)| ^ t)
      ((volume : Measure (Space N)).prod volume) := by
    have h := (measurePreserving_sub_prod (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hKP.mul_prod hgP)
    simpa only [Function.comp_def, mul_comm] using h
  have hmajorant := ((hfg.const_mul (1 - 1 / t)).add
    (hfK.const_mul (1 / (2 * t)))).add (hgK.const_mul (1 / (2 * t)))
  have hKdiff : AEStronglyMeasurable
      (fun z : Space N × Space N => K (z.1 - z.2))
      ((volume : Measure (Space N)).prod volume) :=
    hK.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub (volume : Measure (Space N)) volume)
  refine hmajorant.mono' ((hf.aestronglyMeasurable.comp_fst.mul hKdiff).mul
    hg.aestronglyMeasurable.comp_snd) ?_
  exact Filter.Eventually.of_forall fun z => by
    simpa only [Real.norm_eq_abs, abs_mul, Pi.add_apply] using
      weightedYoung_bound hr ht hbalance (abs_nonneg (f z.1))
        (abs_nonneg (g z.2)) (abs_nonneg (K (z.1 - z.2)))

/-- The exponents used by the Riesz near/far split imply `1 < t`. -/
theorem one_lt_kernel_exponent {r t : ℝ} (hr : 1 < r) (hr2 : r < 2)
    (ht : 0 < t) (hbalance : 2 / r + 1 / t = 2) : 1 < t := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hrelation : 2 * t + r = 2 * r * t := by
    have h := hbalance
    field_simp [ne_of_gt hr0, ne_of_gt ht] at h
    nlinarith [h]
  by_contra h
  have ht1 : t ≤ 1 := le_of_not_gt h
  have hprod : 0 ≤ (1 - t) * (r - 1) :=
    mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr hr.le)
  nlinarith [hprod]

/-- Mixed Young integrability in the exponent form of the original Riesz split. -/
theorem trilinear_integrable {N : ℕ} {f g K : Profile N} {r t : ℝ}
    (hr : 1 < r) (hr2 : r < 2) (ht : 0 < t) (hbalance : 2 / r + 1 / t = 2)
    (hf : MemLp f (ENNReal.ofReal r) (lebesgue N))
    (hg : MemLp g (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N)) :
    Integrable (fun z : Space N × Space N => f z.1 * K (z.1 - z.2) * g z.2)
      ((lebesgue N).prod (lebesgue N)) :=
  trilinear_integrable_of_one_lt_t (lt_trans zero_lt_one hr)
    (one_lt_kernel_exponent hr hr2 ht hbalance) hbalance hf hg hK

/-- Self-energy is a specialization of the mixed theorem, with no second proof. -/
theorem self_energy_integrable {N : ℕ} {rho K : Profile N} {r t : ℝ}
    (hr : 1 < r) (hr2 : r < 2) (ht : 0 < t) (hbalance : 2 / r + 1 / t = 2)
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N)) :
    Integrable (fun z : Space N × Space N => rho z.1 * K (z.1 - z.2) * rho z.2)
      ((lebesgue N).prod (lebesgue N)) :=
  trilinear_integrable hr hr2 ht hbalance hrho hrho hK

end TfcTf000.YoungEnergy
