import Conjectures.Tfc.Tf153.Tf000Group3
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/- Adapted from TF-022-05, TBBnozomi (0ff01d8b9), Apache-2.0.
   Module paths and outer namespace adjusted for TF-153. -/

/- Adapted for TF-022-05 from lmhy006, TF-022-02 (7181827ae), Apache-2.0.
   Only the module paths and enclosing namespace have been changed. -/
/- From goldbach-proofs, Tf004 by kamyururi (501876edb), Apache-2.0.
   Local adaptation for TF-022-02 groups the cited files in a separate namespace. -/
namespace TF153Prior
-- Conjectures.Tfc.Tf004.SolutionRegularityYoung
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Noncritical mixed Young inputs for the original solution bootstrap

F031. The fixed source uses HLS operator gains. At strict parameters its
qualitative finite-power bootstrap can instead use the literal near/far
Riesz kernel Lp bounds and a mixed Young integral with unequal factor
exponents. This file proves those actual analytic inputs; it does not assume
original-solution boundedness, a lower exponent, or an HLS operator theorem.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace TfcTf000.SolutionRegularity

/-- Mixed exponents are needed when testing the original equation with a
power different from the source density. -/
private theorem weightedYoung_bound {r s t x y z : ℝ}
    (hr : 1 < r) (hs : 1 < s) (ht : 1 < t)
    (hb : 1 / r + 1 / s + 1 / t = 2)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * z * y ≤ (1 - 1 / t) * (x ^ r * y ^ s) +
      (1 - 1 / s) * (x ^ r * z ^ t) +
      (1 - 1 / r) * (y ^ s * z ^ t) := by
  let A : ℝ := 1 - 1 / t
  let B : ℝ := 1 - 1 / s
  let C : ℝ := 1 - 1 / r
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs0 : 0 < s := zero_lt_one.trans hs
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hA : 0 ≤ A := by
    dsimp [A]; have hi : 1 / t ≤ 1 := (div_le_iff₀ ht0).2 (by linarith); linarith
  have hB : 0 ≤ B := by
    dsimp [B]; have hi : 1 / s ≤ 1 := (div_le_iff₀ hs0).2 (by linarith); linarith
  have hC : 0 ≤ C := by
    dsimp [C]; have hi : 1 / r ≤ 1 := (div_le_iff₀ hr0).2 (by linarith); linarith
  have hsum : A + B + C = 1 := by dsimp [A, B, C]; linarith [hb]
  have hxexp : r * A + r * B = 1 := by
    have h : A + B = 1 / r := by dsimp [A, B]; linarith [hb]
    rw [← mul_add, h, mul_one_div_cancel hr0.ne']
  have hyexp : s * A + s * C = 1 := by
    have h : A + C = 1 / s := by dsimp [A, C]; linarith [hb]
    rw [← mul_add, h, mul_one_div_cancel hs0.ne']
  have hzexp : t * B + t * C = 1 := by
    have h : B + C = 1 / t := by dsimp [B, C]; linarith [hb]
    rw [← mul_add, h, mul_one_div_cancel ht0.ne']
  have hfactor :
      (x ^ r * y ^ s) ^ A * (x ^ r * z ^ t) ^ B * (y ^ s * z ^ t) ^ C =
        x * y * z := by
    rw [Real.mul_rpow (Real.rpow_nonneg hx r) (Real.rpow_nonneg hy s),
      Real.mul_rpow (Real.rpow_nonneg hx r) (Real.rpow_nonneg hz t),
      Real.mul_rpow (Real.rpow_nonneg hy s) (Real.rpow_nonneg hz t)]
    simp_rw [← Real.rpow_mul hx, ← Real.rpow_mul hy, ← Real.rpow_mul hz]
    calc
      x ^ (r * A) * y ^ (s * A) * (x ^ (r * B) * z ^ (t * B)) *
          (y ^ (s * C) * z ^ (t * C)) =
          (x ^ (r * A) * x ^ (r * B)) *
            (y ^ (s * A) * y ^ (s * C)) *
            (z ^ (t * B) * z ^ (t * C)) := by ring
      _ = x ^ (r * A + r * B) * y ^ (s * A + s * C) * z ^ (t * B + t * C) := by
        rw [← Real.rpow_add_of_nonneg hx (mul_nonneg hr0.le hA) (mul_nonneg hr0.le hB),
          ← Real.rpow_add_of_nonneg hy (mul_nonneg hs0.le hA) (mul_nonneg hs0.le hC),
          ← Real.rpow_add_of_nonneg hz (mul_nonneg ht0.le hB) (mul_nonneg ht0.le hC)]
      _ = x * y * z := by rw [hxexp, hyexp, hzexp, Real.rpow_one, Real.rpow_one, Real.rpow_one]
  have hgm := Real.geom_mean_le_arith_mean3_weighted hA hB hC
    (mul_nonneg (Real.rpow_nonneg hx r) (Real.rpow_nonneg hy s))
    (mul_nonneg (Real.rpow_nonneg hx r) (Real.rpow_nonneg hz t))
    (mul_nonneg (Real.rpow_nonneg hy s) (Real.rpow_nonneg hz t)) hsum
  rw [hfactor] at hgm
  simpa only [A, B, C, mul_assoc, mul_left_comm, mul_comm] using hgm

/-- Actual finite mixed double integral, with all three Lp inputs exposed. -/
theorem trilinear_integrable {N : ℕ} {f g K : Profile N} {r s t : ℝ}
    (hr : 1 < r) (hs : 1 < s) (ht : 1 < t)
    (hb : 1 / r + 1 / s + 1 / t = 2)
    (hf : MemLp f (ENNReal.ofReal r) (lebesgue N))
    (hg : MemLp g (ENNReal.ofReal s) (lebesgue N))
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N)) :
    Integrable (fun z : Space N × Space N => f z.1 * K (z.1 - z.2) * g z.2)
      ((lebesgue N).prod (lebesgue N)) := by
  dsimp only [lebesgue] at hf hg hK ⊢
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hs0 : 0 < s := zero_lt_one.trans hs
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hfP : Integrable (fun x => |f x| ^ r) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le] using
      hf.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr0) ENNReal.ofReal_ne_top
  have hgP : Integrable (fun x => |g x| ^ s) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hs0.le] using
      hg.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hs0) ENNReal.ofReal_ne_top
  have hKP : Integrable (fun x => |K x| ^ t) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht0.le] using
      hK.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
  have hfg := hfP.mul_prod hgP
  have hfK : Integrable
      (fun z : Space N × Space N => |f z.1| ^ r * |K (z.1 - z.2)| ^ t)
      ((volume : Measure (Space N)).prod volume) := by
    have h := (measurePreserving_prod_sub (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hfP.mul_prod hKP.comp_neg)
    simpa only [Function.comp_def, neg_sub] using h
  have hgK : Integrable
      (fun z : Space N × Space N => |g z.2| ^ s * |K (z.1 - z.2)| ^ t)
      ((volume : Measure (Space N)).prod volume) := by
    have h := (measurePreserving_sub_prod (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hKP.mul_prod hgP)
    simpa only [Function.comp_def, mul_comm] using h
  have hmajorant := ((hfg.const_mul (1 - 1 / t)).add
    (hfK.const_mul (1 - 1 / s))).add (hgK.const_mul (1 - 1 / r))
  have hKdiff : AEStronglyMeasurable
      (fun z : Space N × Space N => K (z.1 - z.2))
      ((volume : Measure (Space N)).prod volume) :=
    hK.aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub (volume : Measure (Space N)) volume)
  refine hmajorant.mono' ((hf.aestronglyMeasurable.comp_fst.mul hKdiff).mul
    hg.aestronglyMeasurable.comp_snd) ?_
  exact Filter.Eventually.of_forall fun z => by
    simpa only [Real.norm_eq_abs, abs_mul, Pi.add_apply] using
      weightedYoung_bound hr hs ht hb (abs_nonneg (f z.1))
        (abs_nonneg (g z.2)) (abs_nonneg (K (z.1 - z.2)))

/-- A pointwise convolution bound with genuine row integrability. Young's
inequality gives a finite uniform constant from the two paid powers. -/
theorem convolution_rows_bounded {N : ℕ} {K rho : Profile N} {t r : ℝ}
    (ht : 1 < t) (hr : 1 < r) (hb : 1 / t + 1 / r = 1)
    (hK : MemLp K (ENNReal.ofReal t) (lebesgue N))
    (hrho : MemLp rho (ENNReal.ofReal r) (lebesgue N)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space N,
      Integrable (fun y => K (x - y) * rho y) (lebesgue N) ∧
      |∫ y, K (x - y) * rho y ∂lebesgue N| ≤ C := by
  dsimp only [lebesgue] at hK hrho ⊢
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hr0 : 0 < r := zero_lt_one.trans hr
  have hconj : t.HolderConjugate r := Real.holderConjugate_iff.mpr ⟨ht, by simpa only [one_div] using hb⟩
  have hKP : Integrable (fun y => |K y| ^ t) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht0.le] using
      hK.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
  have hrP : Integrable (fun y => |rho y| ^ r) (volume : Measure (Space N)) := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hr0.le] using
      hrho.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hr0) ENNReal.ofReal_ne_top
  let C : ℝ := (∫ y, |K y| ^ t) / t + (∫ y, |rho y| ^ r) / r
  have hC : 0 ≤ C := by
    dsimp [C]
    exact add_nonneg (div_nonneg (integral_nonneg (fun y => Real.rpow_nonneg (abs_nonneg _) _)) ht0.le)
      (div_nonneg (integral_nonneg (fun y => Real.rpow_nonneg (abs_nonneg _) _)) hr0.le)
  refine ⟨C, hC, ?_⟩
  intro x
  have hmp := Measure.measurePreserving_sub_left (volume : Measure (Space N)) x
  have hkx : Integrable (fun y => |K (x - y)| ^ t) volume :=
    hmp.integrable_comp_of_integrable (g := fun y : Space N => |K y| ^ t) hKP
  have hmajorant : Integrable (fun y => |K (x - y)| ^ t / t + |rho y| ^ r / r) volume :=
    (hkx.div_const t).add (hrP.div_const r)
  have hprodMeas : AEStronglyMeasurable (fun y => K (x - y) * rho y) volume :=
    (hK.aestronglyMeasurable.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).mul
      hrho.aestronglyMeasurable
  have hyoung : ∀ y, ‖K (x - y) * rho y‖ ≤ |K (x - y)| ^ t / t + |rho y| ^ r / r := by
    intro y
    simpa only [Real.norm_eq_abs, abs_mul] using
      Real.young_inequality_of_nonneg (abs_nonneg (K (x - y))) (abs_nonneg (rho y)) hconj
  have hi : Integrable (fun y => K (x - y) * rho y) volume :=
    hmajorant.mono' hprodMeas (Filter.Eventually.of_forall hyoung)
  refine ⟨hi, ?_⟩
  calc
    |∫ y, K (x - y) * rho y| ≤ ∫ y, ‖K (x - y) * rho y‖ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y => K (x - y) * rho y)
    _ ≤ ∫ y, |K (x - y)| ^ t / t + |rho y| ^ r / r :=
      integral_mono hi.norm hmajorant hyoung
    _ = C := by
      rw [integral_add (hkx.div_const t) (hrP.div_const r), integral_div, integral_div,
        integral_sub_left_eq_self (fun y => |K y| ^ t) volume x]

/-- Interpolation of finite positive power integrals on the whole original
Lebesgue space, without a finite ambient-measure assumption. -/
theorem absPow_integrable_between {N : ℕ} {u : Profile N} {a b s : ℝ}
    (hu : AEStronglyMeasurable u (lebesgue N))
    (ha : 0 < a) (has : a ≤ s) (hsb : s ≤ b)
    (hia : Integrable (absPow a u) (lebesgue N))
    (hib : Integrable (absPow b u) (lebesgue N)) :
    Integrable (absPow s u) (lebesgue N) := by
  have hmeas : AEStronglyMeasurable (absPow s u) (lebesgue N) := by
    change AEStronglyMeasurable (fun x => |u x| ^ s) (lebesgue N)
    simpa only [Real.norm_eq_abs] using
      (hu.norm.aemeasurable.pow_const s).aestronglyMeasurable
  refine (hia.add hib).mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
  rw [absPow, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  by_cases hx : |u x| ≤ 1
  · have h := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (u x)) hx ha.le has
    exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg (u x)) b))
  · have h := Real.rpow_le_rpow_of_exponent_le (le_of_lt (lt_of_not_ge hx)) hsb
    exact h.trans (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg (u x)) a))

/-- Turn a paid power integral into the required density Lp input. -/
theorem absPow_memLp {N : ℕ} {u : Profile N} {a r : ℝ}
    (hu : AEStronglyMeasurable u (lebesgue N)) (hr : 0 < r)
    (hi : Integrable (absPow (a * r) u) (lebesgue N)) :
    MemLp (absPow a u) (ENNReal.ofReal r) (lebesgue N) := by
  have hmeas : AEStronglyMeasurable (absPow a u) (lebesgue N) := by
    change AEStronglyMeasurable (fun x => |u x| ^ a) (lebesgue N)
    simpa only [Real.norm_eq_abs] using
      (hu.norm.aemeasurable.pow_const a).aestronglyMeasurable
  apply (integrable_norm_rpow_iff hmeas (ENNReal.ofReal_ne_zero_iff.mpr hr)
    ENNReal.ofReal_ne_top).1
  apply hi.congr
  filter_upwards [] with x
  simp only [absPow, ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg (u x))]

end TfcTf000.SolutionRegularity
end
end

-- Conjectures.Tfc.Tf004.SolutionRegularity
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Original nonnegative Thomas--Fermi solution regularity

F031, GHLM Lemmas 3.1 and 3.2. The original admission predicate remains
unchanged. The fixed strict inequalities permit noncritical mixed Young
power gains rather than the exact critical HLS operator estimate. All
finite-power and convolution statements below retain genuine integrability.
No origin bound, support assumption or lower-integrability premise is added
to either final original-solution consumer.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace TfcTf000.SolutionRegularity

/-- The literal convolution, with Euclidean Lebesgue measure fixed. -/
def kernelPotential {N : ℕ} (K rho : Profile N) (x : Space N) : ℝ :=
  ∫ y, K (x - y) * rho y ∂lebesgue N

private theorem absPow_meas {N : ℕ} {u : Profile N}
    (hu : AEStronglyMeasurable u (lebesgue N)) (a : ℝ) :
    AEStronglyMeasurable (absPow a u) (lebesgue N) := by
  change AEStronglyMeasurable (fun x => |u x| ^ a) (lebesgue N)
  simpa only [Real.norm_eq_abs] using
    (hu.norm.aemeasurable.pow_const a).aestronglyMeasurable

/-- Measurability of the integral is independent of its finiteness proof. -/
theorem kernelPotential_meas {N : ℕ} {K rho : Profile N}
    (hK : AEStronglyMeasurable K (lebesgue N))
    (hrho : AEStronglyMeasurable rho (lebesgue N)) :
    AEStronglyMeasurable (kernelPotential K rho) (lebesgue N) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  dsimp only [kernelPotential, lebesgue] at *
  have hjoint : AEStronglyMeasurable
      (fun z : Space N × Space N => K (z.1 - z.2) * rho z.2)
      ((volume : Measure (Space N)).prod volume) :=
    (hK.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub (volume : Measure (Space N)) volume)).mul hrho.comp_snd
  exact hjoint.integral_prod_right'

/-- Genuine product integrability pays the actual integral with a test factor. -/
theorem tested_potential_integrable {N : ℕ} {K rho f : Profile N}
    (hi : Integrable (fun z : Space N × Space N => f z.1 * K (z.1 - z.2) * rho z.2)
      ((lebesgue N).prod (lebesgue N))) :
    Integrable (fun x => f x * kernelPotential K rho x) (lebesgue N) := by
  letI : SFinite (lebesgue N) := by unfold lebesgue; infer_instance
  apply hi.integral_prod_left.congr
  exact Eventually.of_forall (fun x => by
    change (∫ y, f x * K (x - y) * rho y ∂lebesgue N) =
      f x * ∫ y, K (x - y) * rho y ∂lebesgue N
    simp only [mul_assoc, integral_const_mul])

/-- An indicator test inherits its Lp input from the paid full power. -/
private theorem indicator_absPow_memLp {N : ℕ} {u : Profile N} {S : Set (Space N)}
    (hu : AEStronglyMeasurable u (lebesgue N)) (hS : NullMeasurableSet S (lebesgue N))
    {a s : ℝ} (ha : 0 < a) (has : a < s)
    (hi : Integrable (absPow s u) (lebesgue N)) :
    MemLp (S.indicator (absPow a u)) (ENNReal.ofReal (s / a)) (lebesgue N) := by
  have hs : 0 < s := ha.trans has
  have hr : 0 < s / a := div_pos hs ha
  have hia : Integrable (absPow (a * (s / a)) u) (lebesgue N) := by
    have he : a * (s / a) = s := by field_simp
    simpa only [he] using hi
  have hf := absPow_memLp hu hr hia
  apply hf.mono' ((absPow_meas hu a).indicator₀ hS)
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ S
    · simp [hx, absPow, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    · simp [hx, absPow, Real.rpow_nonneg]

/-- The original kernel split is an actual finite integral identity at every
point where its two rows have been paid. -/
theorem potential_eq_split {params : Parameters} {u : Profile params.N} {x : Space params.N}
    (hn : Integrable (fun y => rieszNearKernel params.N params.alpha (x - y) *
      absPow params.p u y) (lebesgue params.N))
    (hf : Integrable (fun y => rieszFarKernel params.N params.alpha (x - y) *
      absPow params.p u y) (lebesgue params.N)) :
    potential params u x =
      kernelPotential (rieszNearKernel params.N params.alpha) (absPow params.p u) x +
      kernelPotential (rieszFarKernel params.N params.alpha) (absPow params.p u) x := by
  unfold potential kernelPotential
  rw [← integral_add hn hf]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only [Pi.add_apply, Pi.sub_apply]
    have he := congrFun (rieszKernel_eq_near_add_far params.N params.alpha) (x - y)
    rw [he]
    ring

/-- Bare original row finiteness and a paid far row pay the near row, without
using the value of the profile at the evaluation point. -/
theorem near_row_integrable_of_far {params : Parameters} {u : Profile params.N}
    {x : Space params.N}
    (hi : Integrable (fun y => rieszKernel params.N params.alpha (x - y) *
      absPow params.p u y) (lebesgue params.N))
    (hf : Integrable (fun y => rieszFarKernel params.N params.alpha (x - y) *
      absPow params.p u y) (lebesgue params.N)) :
    Integrable (fun y => rieszNearKernel params.N params.alpha (x - y) *
      absPow params.p u y) (lebesgue params.N) := by
  apply (hi.sub hf).congr
  exact Eventually.of_forall fun y => by
    dsimp only [Pi.add_apply, Pi.sub_apply]
    have he := congrFun (rieszKernel_eq_near_add_far params.N params.alpha) (x - y)
    rw [he]
    ring

/-- A far-kernel conjugate exponent is available strictly inside the original
L2/Lq range, in every admissible p sector. -/
theorem exists_far_exponents {params : Parameters} (hp : params.IsAdmissible) :
    ∃ r t : ℝ, 1 < r ∧ 1 < t ∧ 1 / t + 1 / r = 1 ∧
      2 ≤ params.p * r ∧ params.p * r ≤ params.q ∧
      (params.N : ℝ) < ((params.N : ℝ) - params.alpha) * t := by
  let crit : ℝ := (params.N : ℝ) * params.p / params.alpha
  have hcritp : params.p < crit := by
    dsimp [crit]
    apply (lt_div_iff₀ hp.alpha_pos).2
    nlinarith [hp.alpha_lt_N, hp.p_pos]
  have hcrit2 : 2 < crit := by
    dsimp [crit]
    apply (lt_div_iff₀ hp.alpha_pos).2
    have hbase := (div_lt_iff₀ hp.N_pos_real).1 hp.2.2.2.1
    nlinarith [hp.alpha_lt_N]
  have hleft : max 2 params.p < min params.q crit := by
    exact max_lt (lt_min hp.q_gt_two hcrit2) (lt_min hp.q_gt_p hcritp)
  obtain ⟨s, hslo, hshi⟩ := exists_between hleft
  have hs2 : 2 < s := (le_max_left _ _).trans_lt hslo
  have hsp : params.p < s := (le_max_right _ _).trans_lt hslo
  have hsq : s < params.q := hshi.trans_le (min_le_left _ _)
  have hsc : s < crit := hshi.trans_le (min_le_right _ _)
  let r : ℝ := s / params.p
  let t : ℝ := s / (s - params.p)
  have hs0 : 0 < s := (by norm_num : (0 : ℝ) < 2).trans hs2
  have hden : 0 < s - params.p := sub_pos.mpr hsp
  have hr : 1 < r := by dsimp [r]; exact (lt_div_iff₀ hp.p_pos).2 (by linarith)
  have ht : 1 < t := by dsimp [t]; exact (lt_div_iff₀ hden).2 (by linarith [hp.p_pos])
  have hbal : 1 / t + 1 / r = 1 := by
    dsimp [r, t]
    field_simp [hs0.ne', hp.p_pos.ne', hden.ne']
    ring
  have hpr : params.p * r = s := by dsimp [r]; exact mul_div_cancel₀ s hp.p_pos.ne'
  have hfar : (params.N : ℝ) < ((params.N : ℝ) - params.alpha) * t := by
    dsimp [t]
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hden).2
    have hsmall := (lt_div_iff₀ hp.alpha_pos).1 hsc
    nlinarith [hsmall]
  exact ⟨r, t, hr, ht, hbal, by simpa only [hpr] using hs2.le,
    by simpa only [hpr] using hsq.le, hfar⟩

/-- The far part has a finite uniform bound for every original profile. -/
theorem far_potential_bounded {params : Parameters} {u : Profile params.N}
    (hp : params.IsAdmissible) (hu : AdmissibleFunction params u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space params.N,
      Integrable (fun y => rieszFarKernel params.N params.alpha (x - y) *
        absPow params.p u y) (lebesgue params.N) ∧
      |kernelPotential (rieszFarKernel params.N params.alpha) (absPow params.p u) x| ≤ C := by
  obtain ⟨r, t, hr, ht, hb, hlo, hhi, hfar⟩ := exists_far_exponents hp
  exact convolution_rows_bounded ht hr hb
    (rieszFarKernel_memLp hp.1 hp.alpha_pos hp.alpha_lt_N (zero_lt_one.trans ht) hfar)
    (hu.density_memLp hp (zero_lt_one.trans hr) hlo hhi)

/-- A literal high-value equation test yields the increased full-space power
integral once its near mixed integral is paid. -/
theorem high_power_gain {params : Parameters} {u : Profile params.N}
    (hp : params.IsAdmissible) (hu : IsSolution params u)
    {s a t : ℝ} (ha : 0 < a) (has : a < s) (hps : params.p < s)
    (hd : 2 ≤ params.q - params.p + a)
    (ht : 1 < t) (hbal : 1 / (s / a) + 1 / (s / params.p) + 1 / t = 2)
    (hnear : ((params.N : ℝ) - params.alpha) * t < (params.N : ℝ))
    (hi : Integrable (absPow s u) (lebesgue params.N)) :
    Integrable (absPow (params.q - params.p + a) u) (lebesgue params.N) := by
  classical
  let S : Set (Space params.N) := {x | 1 < |u x|}
  let f : Profile params.N := S.indicator (absPow a u)
  have humeas := hu.1.1.aestronglyMeasurable
  have hS : NullMeasurableSet S (lebesgue params.N) :=
    stronglyMeasurable_const.aestronglyMeasurable.nullMeasurableSet_lt humeas.norm
  have hfmeas : AEStronglyMeasurable f (lebesgue params.N) := (absPow_meas humeas a).indicator₀ hS
  have hf : MemLp f (ENNReal.ofReal (s / a)) (lebesgue params.N) :=
    indicator_absPow_memLp humeas hS ha has hi
  have hsr : 1 < s / a := (lt_div_iff₀ ha).2 (by linarith)
  have hpr : 1 < s / params.p := (lt_div_iff₀ hp.p_pos).2 (by linarith)
  have hidensity : Integrable (absPow (params.p * (s / params.p)) u)
      (lebesgue params.N) := by
    have he : params.p * (s / params.p) = s := mul_div_cancel₀ s hp.p_pos.ne'
    simpa only [he] using hi
  have hdensity := absPow_memLp humeas (div_pos (hp.p_pos.trans hps) hp.p_pos) hidensity
  have hK := rieszNearKernel_memLp hp.1 hp.alpha_pos hp.alpha_lt_N (zero_lt_one.trans ht) hnear
  have hin := tested_potential_integrable (trilinear_integrable hsr hpr ht hbal hf hdensity hK)
  have hiF : Integrable f (lebesgue params.N) := by
    refine hi.mono' hfmeas (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ S
    · have hx1 : 1 ≤ |u x| := hx.le
      simp only [f, indicator_of_mem hx, Real.norm_eq_abs,
        absPow, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow_of_exponent_le hx1 has.le
    · simp only [f, indicator_of_notMem hx, norm_zero]
      exact Real.rpow_nonneg (abs_nonneg _) _
  obtain ⟨C, hC, hfar⟩ := far_potential_bounded hp hu.1
  have hfarmeas := kernelPotential_meas (rieszFarKernel_measurable params.N params.alpha).aestronglyMeasurable
    (absPow_meas humeas params.p)
  have hif := hiF.mul_bdd hfarmeas (Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using (hfar x).2)
  have hwhole : Integrable (fun x => f x * potential params u x) (lebesgue params.N) := by
    apply (hin.add hif).congr
    filter_upwards [hu.1.potential_integrable_ae hp] with x hx
    have hn := near_row_integrable_of_far hx (hfar x).1
    simp only [Pi.add_apply]
    rw [potential_eq_split hn (hfar x).1]
    ring
  have hmass : Integrable (absPow 2 u) (lebesgue params.N) := by
    change Integrable (fun x => |u x| ^ (2 : ℝ)) (lebesgue params.N)
    simpa only [Real.rpow_two] using hu.1.massL2_integrable
  refine (hwhole.add hmass).mono' (absPow_meas humeas _) ?_
  filter_upwards [hu.2.1, hu.2.2.2] with x hxnn hxeq
  simp only [Pi.add_apply, absPow, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) _)]
  by_cases hx : x ∈ S
  · have hux : 0 < u x := by
      have hx1 : 1 < |u x| := hx
      rw [abs_of_nonneg hxnn] at hx1
      linarith
    have hV := TfcTf000.RadialBoundary.boundaryNonlinearity_of_equation hux hxeq
    have hpbound : u x ^ (params.q - params.p) ≤ potential params u x := by
      rw [hV, TfcTf000.BoundaryScalar.boundaryNonlinearity]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hux.le _)
    have hmul := mul_le_mul_of_nonneg_left hpbound (Real.rpow_nonneg hux.le a)
    simp only [f, indicator_of_mem hx, absPow, abs_of_nonneg hxnn, Pi.add_apply]
    calc
      u x ^ (params.q - params.p + a) = u x ^ a * u x ^ (params.q - params.p) := by
        rw [← Real.rpow_add hux]; congr 1; ring
      _ ≤ u x ^ a * potential params u x := hmul
      _ ≤ u x ^ a * potential params u x + u x ^ 2 :=
        le_add_of_nonneg_right (Real.rpow_nonneg hxnn _)
  · have hx1 : |u x| ≤ 1 := le_of_not_gt hx
    simp only [f, indicator_of_notMem hx, zero_mul, zero_add, absPow]
    exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (u x)) hx1 (by norm_num) hd


/-- A fixed positive minimum gain follows from the original strict q bound. -/
def upperIncrement (params : Parameters) : ℝ :=
  params.alpha / (2 * (params.N : ℝ)) * params.q + params.q - params.p -
    min (params.q / 2) params.p

theorem upperIncrement_pos {params : Parameters} (hp : params.IsAdmissible) :
    0 < upperIncrement params := by
  have hden : 0 < 2 * (params.N : ℝ) := mul_pos two_pos hp.N_pos_real
  have hbase := (div_lt_iff₀ hp.N_add_alpha_pos).1 hp.2.2.2.2
  have hstrict : params.p < params.alpha / (2 * (params.N : ℝ)) * params.q + params.q / 2 := by
    have h : params.p < (params.alpha * params.q + (params.N : ℝ) * params.q) /
        (2 * (params.N : ℝ)) := (lt_div_iff₀ hden).2 (by nlinarith [hbase])
    convert h using 1 <;> field_simp [hp.N_pos_real.ne'] <;> ring
  unfold upperIncrement
  by_cases hq : params.q / 2 ≤ params.p
  · rw [min_eq_left hq]; linarith
  · rw [min_eq_right (le_of_not_ge hq)]
    have he : 0 < params.alpha / (2 * (params.N : ℝ)) * params.q :=
      mul_pos (div_pos hp.alpha_pos hden) hp.q_pos
    linarith

/-- The strict near-kernel mixed exponent gives a gain at every subcritical
stage, including q equal to the critical Np/alpha threshold. -/
theorem upper_step_exponents {params : Parameters} (hp : params.IsAdmissible)
    {s : ℝ} (hs : params.q ≤ s) (hsc : s ≤ (params.N : ℝ) * params.p / params.alpha) :
    ∃ a t : ℝ, 0 < a ∧ a < s ∧ params.p < s ∧
      2 ≤ params.q - params.p + a ∧
      1 < t ∧ 1 / (s / a) + 1 / (s / params.p) + 1 / t = 2 ∧
      ((params.N : ℝ) - params.alpha) * t < (params.N : ℝ) ∧
      s + upperIncrement params ≤ params.q - params.p + a := by
  let e : ℝ := params.alpha / (2 * (params.N : ℝ))
  let k : ℝ := min (params.q / 2) params.p
  let a : ℝ := s + e * s - k
  let t : ℝ := s / (2 * s - a - params.p)
  have hdenN : 0 < 2 * (params.N : ℝ) := mul_pos two_pos hp.N_pos_real
  have he : 0 < e := div_pos hp.alpha_pos hdenN
  have hs0 : 0 < s := hp.q_pos.trans_le hs
  have hps : params.p < s := hp.q_gt_p.trans_le hs
  have hkp : k ≤ params.p := min_le_right _ _
  have hkq : k ≤ params.q / 2 := min_le_left _ _
  have hkp2 : params.p / 2 < k :=
    lt_min (by linarith [hp.q_gt_p]) (by linarith [hp.p_pos])
  have hes : e * s ≤ params.p / 2 := by
    have h0 := (le_div_iff₀ hp.alpha_pos).1 hsc
    dsimp [e]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hdenN).2
    nlinarith [h0]
  have ha : 0 < a := by dsimp [a]; nlinarith [mul_pos he hs0]
  have has : a < s := by dsimp [a]; linarith
  have hsumlo : s < a + params.p := by dsimp [a]; nlinarith [mul_pos he hs0]
  have hsumhi : a + params.p < 2 * s := by linarith
  have hden : 0 < 2 * s - a - params.p := by linarith
  have ht : 1 < t := by dsimp [t]; exact (lt_div_iff₀ hden).2 (by linarith)
  have hbalance : 1 / (s / a) + 1 / (s / params.p) + 1 / t = 2 := by
    dsimp [t]
    field_simp [hs0.ne', ha.ne', hp.p_pos.ne', hden.ne']
    ring
  have hgrowth : 0 < e * s + k - params.p := by
    by_cases hq : params.q / 2 ≤ params.p
    · have hinc := upperIncrement_pos hp
      dsimp [upperIncrement] at hinc
      rw [min_eq_left hq] at hinc
      dsimp [k]
      rw [min_eq_left hq]
      have heqs : e * params.q ≤ e * s := mul_le_mul_of_nonneg_left hs he.le
      dsimp [e] at heqs ⊢
      linarith
    · dsimp [k]
      rw [min_eq_right (le_of_not_ge hq)]
      nlinarith [mul_pos he hs0]
  have hnearpay : ((params.N : ℝ) - params.alpha) * t < (params.N : ℝ) := by
    dsimp [t]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).2
    have heN : (params.N : ℝ) * e = params.alpha / 2 := by
      dsimp [e]; field_simp [hp.N_pos_real.ne']
    have heNs : (params.N : ℝ) * e * s = params.alpha * s / 2 := by rw [heN]; ring
    have hprod := mul_pos hp.N_pos_real hgrowth
    dsimp [a]
    nlinarith [heNs]
  have hincrement : s + upperIncrement params ≤ params.q - params.p + a := by
    dsimp [upperIncrement, a, e, k]
    have hmul := mul_le_mul_of_nonneg_left hs he.le
    dsimp [e] at hmul
    linarith
  have hd : 2 ≤ params.q - params.p + a := by
    have hinc := upperIncrement_pos hp
    linarith [hp.q_gt_two]
  exact ⟨a, t, ha, has, hps, hd, ht, hbalance, hnearpay, hincrement⟩

/-- Finite iteration of the actual equation gain reaches a supercritical
power; the proof cannot loop forever below the fixed threshold. -/
theorem exists_supercritical_power {params : Parameters} {u : Profile params.N}
    (hp : params.IsAdmissible) (hu : IsSolution params u) :
    ∃ s : ℝ, (params.N : ℝ) * params.p / params.alpha < s ∧
      Integrable (absPow s u) (lebesgue params.N) := by
  by_contra h
  have hbound : ∀ s : ℝ, Integrable (absPow s u) (lebesgue params.N) →
      s ≤ (params.N : ℝ) * params.p / params.alpha := by
    intro s hi
    by_contra hs
    exact h ⟨s, lt_of_not_ge hs, hi⟩
  have hdelta := upperIncrement_pos hp
  have hiq : Integrable (absPow params.q u) (lebesgue params.N) := hu.1.localLq_integrable hp.q_pos
  have hseq : ∀ n : ℕ, ∃ s : ℝ, params.q + (n : ℝ) * upperIncrement params ≤ s ∧
      Integrable (absPow s u) (lebesgue params.N) := by
    intro n
    induction n with
    | zero => exact ⟨params.q, by simp, hiq⟩
    | succ n ih =>
      obtain ⟨s, hs, hi⟩ := ih
      have hqs : params.q ≤ s := by
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [mul_nonneg hn hdelta.le]
      obtain ⟨a, t, ha, has, hps, hd, ht, hb, hnear, hgain⟩ :=
        upper_step_exponents hp hqs (hbound s hi)
      refine ⟨params.q - params.p + a, ?_,
        high_power_gain hp hu ha has hps hd ht hb hnear hi⟩
      push_cast
      nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt
    (((params.N : ℝ) * params.p / params.alpha - params.q) / upperIncrement params)
  obtain ⟨s, hs, hi⟩ := hseq n
  have hlarge := (div_lt_iff₀ hdelta).1 hn
  linarith [hbound s hi]

/-- A paid supercritical density power controls the near convolution at
EVERY point; the far part still uses the unchanged original L2/Lq input. -/
theorem potential_bounded_of_supercritical_power {params : Parameters} {u : Profile params.N}
    (hp : params.IsAdmissible) (hu : AdmissibleFunction params u)
    {s : ℝ} (hs : (params.N : ℝ) * params.p / params.alpha < s)
    (hi : Integrable (absPow s u) (lebesgue params.N)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Space params.N,
      Integrable (fun y => rieszKernel params.N params.alpha (x - y) *
        absPow params.p u y) (lebesgue params.N) ∧
      |potential params u x| ≤ C := by
  have hcritp : params.p < (params.N : ℝ) * params.p / params.alpha := by
    apply (lt_div_iff₀ hp.alpha_pos).2
    nlinarith [hp.alpha_lt_N, hp.p_pos]
  have hsp := hcritp.trans hs
  have hs0 := hp.p_pos.trans hsp
  let r : ℝ := s / params.p
  let t : ℝ := s / (s - params.p)
  have hden : 0 < s - params.p := sub_pos.mpr hsp
  have hr : 1 < r := by dsimp [r]; exact (lt_div_iff₀ hp.p_pos).2 (by linarith)
  have ht : 1 < t := by dsimp [t]; exact (lt_div_iff₀ hden).2 (by linarith [hp.p_pos])
  have hb : 1 / t + 1 / r = 1 := by
    dsimp [r, t]
    field_simp [hs0.ne', hden.ne', hp.p_pos.ne']
    ring
  have hnear : ((params.N : ℝ) - params.alpha) * t < (params.N : ℝ) := by
    dsimp [t]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hden).2
    have hlarge := (div_lt_iff₀ hp.alpha_pos).1 hs
    nlinarith [hlarge]
  have hrpow : Integrable (absPow (params.p * r) u) (lebesgue params.N) := by
    have he : params.p * r = s := by dsimp [r]; exact mul_div_cancel₀ s hp.p_pos.ne'
    simpa only [he] using hi
  have hrho := absPow_memLp hu.1.aestronglyMeasurable (zero_lt_one.trans hr) hrpow
  obtain ⟨Cn, hCn, hn⟩ := convolution_rows_bounded ht hr hb
    (rieszNearKernel_memLp hp.1 hp.alpha_pos hp.alpha_lt_N (zero_lt_one.trans ht) hnear) hrho
  obtain ⟨Cf, hCf, hf⟩ := far_potential_bounded hp hu
  refine ⟨Cn + Cf, add_nonneg hCn hCf, ?_⟩
  intro x
  have hrows : Integrable (fun y => rieszKernel params.N params.alpha (x - y) *
      absPow params.p u y) (lebesgue params.N) := by
    apply ((hn x).1.add (hf x).1).congr
    exact Eventually.of_forall fun y => by
      dsimp only [Pi.add_apply, Pi.sub_apply]
      have he := congrFun (rieszKernel_eq_near_add_far params.N params.alpha) (x - y)
      rw [he]
      ring
  refine ⟨hrows, ?_⟩
  rw [potential_eq_split (hn x).1 (hf x).1]
  exact (abs_add_le _ _).trans (add_le_add (hn x).2 (hf x).2)

end TfcTf000.SolutionRegularity

namespace TfcTf000.IsSolution

open SolutionRegularity

/-- Original solution boundedness: only the unchanged original parameter,
L2/Lq, nonnegative and fixed-coefficient a.e. equation inputs are required. -/
theorem memLp_top {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) :
    MemLp u ∞ (lebesgue params.N) := by
  obtain ⟨s, hs, hi⟩ := exists_supercritical_power hp hu
  obtain ⟨C, hC, hV⟩ := potential_bounded_of_supercritical_power hp hu.1 hs hi
  let B : ℝ := max 1 (C ^ (1 / (params.q - params.p)))
  have hr : 0 < params.q - params.p := sub_pos.mpr hp.q_gt_p
  apply memLp_top_of_bound hu.1.1.aestronglyMeasurable B
  filter_upwards [hu.2.1, hu.2.2.2] with x hxnn hxeq
  rw [Real.norm_eq_abs, abs_of_nonneg hxnn]
  by_cases hx0 : u x = 0
  · rw [hx0]
    exact zero_le_one.trans (le_max_left _ _)
  · have hux : 0 < u x := lt_of_le_of_ne hxnn (Ne.symm hx0)
    have hVeq := TfcTf000.RadialBoundary.boundaryNonlinearity_of_equation hux hxeq
    have hpow : u x ^ (params.q - params.p) ≤ C := by
      calc
        u x ^ (params.q - params.p) ≤ potential params u x := by
          rw [hVeq, TfcTf000.BoundaryScalar.boundaryNonlinearity]
          exact le_add_of_nonneg_left (Real.rpow_nonneg hux.le _)
        _ ≤ |potential params u x| := le_abs_self _
        _ ≤ C := (hV x).2
    have hroot : (C ^ (1 / (params.q - params.p))) ^ (params.q - params.p) = C :=
      by simpa only [one_div] using Real.rpow_inv_rpow hC hr.ne'
    have hule : u x ≤ C ^ (1 / (params.q - params.p)) := by
      apply (Real.rpow_le_rpow_iff hxnn (Real.rpow_nonneg hC _) hr).1
      rw [hroot]
      exact hpow
    exact hule.trans (le_max_right _ _)

end TfcTf000.IsSolution
end
end

end TF153Prior
