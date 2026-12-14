import Conjectures.Tfc.Tf074.Tf000Group3
import Conjectures.Tfc.Tf074.Tf001Group2
import Mathlib
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic
/- Adapted from the archived TF075 package, Git revision 884101853b057dca7e8bc5fad8cdc1dce5cba2fe. Local module paths changed. -/

/- Adapted from Tf004 by kamyururi (501876edb), Apache-2.0, with local module paths. -/
namespace TF075Prior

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

-- Conjectures.Tfc.Tf004.SolutionRegularityLower
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The p < 2 original solution density is integrable

F031, the lower-power input from GHLM Lemma 3.1. This consumer uses the
independently paid original boundedness theorem before running the lower
power tests, so the near-kernel density input has no critical HLS endpoint.
Every final premise is an original IsSolution/admissible-parameter premise.
Radiality and compact support are not needed for this integral consequence;
no far-field ratio or full Holder regularity is asserted here.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace TfcTf000.SolutionRegularity

private theorem power_meas {N : ℕ} {u : Profile N}
    (hu : AEStronglyMeasurable u (lebesgue N)) (a : ℝ) :
    AEStronglyMeasurable (absPow a u) (lebesgue N) := by
  change AEStronglyMeasurable (fun x => |u x| ^ a) (lebesgue N)
  simpa only [Real.norm_eq_abs] using
    (hu.norm.aemeasurable.pow_const a).aestronglyMeasurable

/-- A bounded profile with a genuine finite a-power integral has every
higher power integral. No finite ambient measure is assumed. -/
theorem higher_power_integrable {N : ℕ} {u : Profile N} {a b : ℝ}
    (hu : MemLp u ∞ (lebesgue N)) (ha : 0 < a) (hab : a ≤ b)
    (hia : Integrable (absPow a u) (lebesgue N)) :
    Integrable (absPow b u) (lebesgue N) := by
  have hess : eLpNormEssSup u (lebesgue N) < ⊤ := by
    simpa only [eLpNorm_exponent_top hu.aestronglyMeasurable] using hu.eLpNorm_lt_top
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.1 hess
  let B : ℝ := max 1 (C : ℝ)
  have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
  have hmeas := power_meas hu.aestronglyMeasurable b
  apply (hia.const_mul (B ^ (b - a))).mono' hmeas
  filter_upwards [hC] with x hx
  have hxB : |u x| ≤ B := by
    have hxC : |u x| ≤ (C : ℝ) := by
      simpa only [coe_nnnorm, Real.norm_eq_abs] using (NNReal.coe_le_coe.mpr hx)
    exact hxC.trans (le_max_right _ _)
  simp only [absPow, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) _)]
  have hr := Real.rpow_le_rpow (abs_nonneg (u x)) hxB (sub_nonneg.mpr hab)
  calc
    absPow b u x = |u x| ^ (b - a) * |u x| ^ a := by
      unfold absPow
      rw [← Real.rpow_add_of_nonneg (abs_nonneg (u x)) (sub_nonneg.mpr hab) ha.le]
      congr 1; ring
    _ ≤ B ^ (b - a) * absPow a u x :=
      mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg (abs_nonneg _) _)

/-- A low-value original equation test pays its lower full-space power once
both actual mixed kernel products have been proved finite. -/
theorem low_power_gain {params : Parameters} {u : Profile params.N}
    (hp : params.IsAdmissible) (hu : IsSolution params u)
    {s a tn tf : ℝ} (hps : params.p < s) (ha : 0 < a) (has : a < s)
    (hd : 0 < 2 - params.p + a) (hd2 : 2 - params.p + a ≤ 2)
    (htn : 1 < tn) (htf : 1 < tf)
    (hbn : 1 / (s / a) + 1 / s + 1 / tn = 2)
    (hbf : 1 / (s / a) + 1 / (s / params.p) + 1 / tf = 2)
    (hnear : ((params.N : ℝ) - params.alpha) * tn < (params.N : ℝ))
    (hfar : (params.N : ℝ) < ((params.N : ℝ) - params.alpha) * tf)
    (hi : Integrable (absPow s u) (lebesgue params.N)) :
    Integrable (absPow (2 - params.p + a) u) (lebesgue params.N) := by
  classical
  let S : Set (Space params.N) := {x | |u x| ≤ 1}
  let f : Profile params.N := S.indicator (absPow a u)
  have humeas := hu.1.1.aestronglyMeasurable
  have hs0 : 0 < s := hp.p_pos.trans hps
  have hs1 : 1 < s := hp.p_gt_one.trans hps
  have hsr : 1 < s / a := (lt_div_iff₀ ha).2 (by linarith)
  have hpr : 1 < s / params.p := (lt_div_iff₀ hp.p_pos).2 (by linarith)
  have hS : NullMeasurableSet S (lebesgue params.N) :=
    humeas.norm.nullMeasurableSet_le stronglyMeasurable_const.aestronglyMeasurable
  have hfmeas : AEStronglyMeasurable f (lebesgue params.N) := (power_meas humeas a).indicator₀ hS
  have hfa : Integrable (absPow (a * (s / a)) u) (lebesgue params.N) := by
    have he : a * (s / a) = s := mul_div_cancel₀ s ha.ne'
    simpa only [he] using hi
  have hfbase := absPow_memLp humeas (div_pos hs0 ha) hfa
  have hf : MemLp f (ENNReal.ofReal (s / a)) (lebesgue params.N) := by
    apply hfbase.mono' hfmeas
    exact Eventually.of_forall fun x => by
      by_cases hx : x ∈ S
      · simp [f, hx, absPow, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      · simp [f, hx, absPow, Real.rpow_nonneg]
  have hip : Integrable (absPow (params.p * s) u) (lebesgue params.N) :=
    higher_power_integrable (hu.memLp_top hp) hs0 (by nlinarith [hp.p_gt_one]) hi
  have hdensityn := absPow_memLp humeas hs0 hip
  have hif : Integrable (absPow (params.p * (s / params.p)) u) (lebesgue params.N) := by
    have he : params.p * (s / params.p) = s := mul_div_cancel₀ s hp.p_pos.ne'
    simpa only [he] using hi
  have hdensityf := absPow_memLp humeas (div_pos hs0 hp.p_pos) hif
  have hin := tested_potential_integrable (trilinear_integrable hsr hs1 htn hbn hf hdensityn
    (rieszNearKernel_memLp hp.1 hp.alpha_pos hp.alpha_lt_N (zero_lt_one.trans htn) hnear))
  have hifull := tested_potential_integrable (trilinear_integrable hsr hpr htf hbf hf hdensityf
    (rieszFarKernel_memLp hp.1 hp.alpha_pos hp.alpha_lt_N (zero_lt_one.trans htf) hfar))
  obtain ⟨C, hC, hfarrows⟩ := far_potential_bounded hp hu.1
  have hwhole : Integrable (fun x => f x * potential params u x) (lebesgue params.N) := by
    apply (hin.add hifull).congr
    filter_upwards [hu.1.potential_integrable_ae hp] with x hx
    have hn := near_row_integrable_of_far hx (hfarrows x).1
    simp only [Pi.add_apply]
    rw [potential_eq_split hn (hfarrows x).1]
    ring
  have hmass : Integrable (absPow 2 u) (lebesgue params.N) := by
    change Integrable (fun x => |u x| ^ (2 : ℝ)) (lebesgue params.N)
    simpa only [Real.rpow_two] using hu.1.massL2_integrable
  refine (hwhole.add hmass).mono' (power_meas humeas _) ?_
  filter_upwards [hu.2.1, hu.2.2.2] with x hxnn hxeq
  simp only [Pi.add_apply, absPow, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (u x)) _)]
  by_cases hx : x ∈ S
  · by_cases hx0 : u x = 0
    · simp [absPow, hx0, f, hx, Real.zero_rpow ha.ne', Real.zero_rpow hd.ne']
    · have hux : 0 < u x := lt_of_le_of_ne hxnn (Ne.symm hx0)
      have hV := TfcTf000.RadialBoundary.boundaryNonlinearity_of_equation hux hxeq
      have hpbound : u x ^ (2 - params.p) ≤ potential params u x := by
        rw [hV, TfcTf000.BoundaryScalar.boundaryNonlinearity]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hux.le _)
      have hmul := mul_le_mul_of_nonneg_left hpbound (Real.rpow_nonneg hux.le a)
      simp only [f, indicator_of_mem hx, absPow, abs_of_nonneg hxnn, Pi.add_apply]
      calc
        u x ^ (2 - params.p + a) = u x ^ a * u x ^ (2 - params.p) := by
          rw [← Real.rpow_add hux]; congr 1; ring
        _ ≤ u x ^ a * potential params u x := hmul
        _ ≤ u x ^ a * potential params u x + u x ^ 2 :=
          le_add_of_nonneg_right (Real.rpow_nonneg hxnn _)
  · have hx1 : 1 ≤ |u x| := (lt_of_not_ge hx).le
    simp only [f, indicator_of_notMem hx, zero_mul, zero_add, absPow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 hd2

/-- The source strict p bound supplies a fixed positive downward gain. -/
def lowerIncrement (params : Parameters) : ℝ := params.p - 1 - params.alpha / (params.N : ℝ)

theorem lowerIncrement_pos {params : Parameters} (hp : params.IsAdmissible) :
    0 < lowerIncrement params := by
  have hbase := (div_lt_iff₀ hp.N_pos_real).1 hp.2.2.2.1
  unfold lowerIncrement
  have hdiv : params.alpha / (params.N : ℝ) < params.p - 1 :=
    (div_lt_iff₀ hp.N_pos_real).2 (by nlinarith [hbase])
  linarith

/-- Two literal noncritical kernel exponents pay every low-power stage.
The equality stopping case yields Lp itself and is not silently discarded. -/
theorem lower_step_exponents {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {s : ℝ} (hps : params.p < s) (hs2 : s ≤ 2) :
    ∃ a tn tf : ℝ, 0 < a ∧ a < s ∧
      0 < 2 - params.p + a ∧ 2 - params.p + a ≤ 2 ∧
      1 < tn ∧ 1 < tf ∧
      1 / (s / a) + 1 / s + 1 / tn = 2 ∧
      1 / (s / a) + 1 / (s / params.p) + 1 / tf = 2 ∧
      ((params.N : ℝ) - params.alpha) * tn < (params.N : ℝ) ∧
      (params.N : ℝ) < ((params.N : ℝ) - params.alpha) * tf ∧
      2 - params.p + a ≤ s - lowerIncrement params := by
  let e : ℝ := params.alpha / (2 * (params.N : ℝ))
  let a : ℝ := s + e * s - 1
  let tn : ℝ := (2 * (params.N : ℝ)) / (2 * (params.N : ℝ) - params.alpha)
  let tf : ℝ := s / (2 * s - a - params.p)
  have hdenN : 0 < 2 * (params.N : ℝ) := mul_pos two_pos hp.N_pos_real
  have he : 0 < e := div_pos hp.alpha_pos hdenN
  have hs0 : 0 < s := hp.p_pos.trans hps
  have hs1 : 1 < s := hp.p_gt_one.trans hps
  have hdelta := lowerIncrement_pos hp
  have hes : e * s ≤ params.alpha / (params.N : ℝ) := by
    calc
      e * s ≤ e * 2 := mul_le_mul_of_nonneg_left hs2 he.le
      _ = params.alpha / (params.N : ℝ) := by
        dsimp [e]
        field_simp [hp.N_pos_real.ne']
  have ha : 0 < a := by dsimp [a]; nlinarith [mul_pos he hs0]
  have has : a < s := by dsimp [a, lowerIncrement] at *; linarith
  have hd : 0 < 2 - params.p + a := by dsimp [a]; nlinarith [mul_pos he hs0]
  have hgain : 2 - params.p + a ≤ s - lowerIncrement params := by
    dsimp [a, lowerIncrement]; linarith
  have hd2 : 2 - params.p + a ≤ 2 := by linarith
  have hdn : 0 < 2 * (params.N : ℝ) - params.alpha := by linarith [hp.alpha_lt_N]
  have htn : 1 < tn := by
    dsimp [tn]; exact (lt_div_iff₀ hdn).2 (by linarith [hp.alpha_pos])
  have hden : 0 < 2 * s - a - params.p := by linarith
  have hsumlo : s < a + params.p := by dsimp [a]; nlinarith [mul_pos he hs0, hp.p_gt_one]
  have htf : 1 < tf := by dsimp [tf]; exact (lt_div_iff₀ hden).2 (by linarith)
  have hbn : 1 / (s / a) + 1 / s + 1 / tn = 2 := by
    dsimp [a, tn, e]
    field_simp [hs0.ne', ha.ne', hdn.ne', hp.N_pos_real.ne']
    ring
  have hbf : 1 / (s / a) + 1 / (s / params.p) + 1 / tf = 2 := by
    dsimp [tf]
    field_simp [hs0.ne', ha.ne', hp.p_pos.ne', hden.ne']
    ring
  have hn : ((params.N : ℝ) - params.alpha) * tn < (params.N : ℝ) := by
    dsimp [tn]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hdn).2
    nlinarith [mul_pos hp.N_pos_real hp.alpha_pos]
  have hf : (params.N : ℝ) < ((params.N : ℝ) - params.alpha) * tf := by
    dsimp [tf]
    rw [← mul_div_assoc]
    apply (lt_div_iff₀ hden).2
    have heN : (params.N : ℝ) * e = params.alpha / 2 := by
      dsimp [e]; field_simp [hp.N_pos_real.ne']
    have heNs : (params.N : ℝ) * e * s = params.alpha * s / 2 := by rw [heN]; ring
    have hbase := (div_lt_iff₀ hp.N_pos_real).1 hp.2.2.2.1
    have hmul : params.alpha * s ≤ params.alpha * 2 :=
      mul_le_mul_of_nonneg_left hs2 hp.alpha_pos.le
    dsimp [a]
    nlinarith [heNs, hbase, hmul]
  exact ⟨a, tn, tf, ha, has, hd, hd2, htn, htf, hbn, hbf, hn, hf, hgain⟩

/-- Finite actual downward iteration reaches a positive exponent at or below
p. The equality case already pays the needed source density L1. -/
theorem exists_lower_power {params : Parameters} {u : Profile params.N}
    (hp : params.IsAdmissible) (hu : IsSolution params u) (hp2 : params.p < 2) :
    ∃ s : ℝ, 0 < s ∧ s ≤ params.p ∧ Integrable (absPow s u) (lebesgue params.N) := by
  by_contra h
  have hbound : ∀ s : ℝ, 0 < s → Integrable (absPow s u) (lebesgue params.N) → params.p < s := by
    intro s hs hi
    by_contra hsp
    exact h ⟨s, hs, le_of_not_gt hsp, hi⟩
  have hdelta := lowerIncrement_pos hp
  have hseq : ∀ n : ℕ, ∃ s : ℝ, 0 < s ∧ s ≤ 2 - (n : ℝ) * lowerIncrement params ∧
      Integrable (absPow s u) (lebesgue params.N) := by
    intro n
    induction n with
    | zero =>
      refine ⟨2, by norm_num, by simp, ?_⟩
      change Integrable (fun x => |u x| ^ (2 : ℝ)) (lebesgue params.N)
      simpa only [Real.rpow_two] using hu.1.massL2_integrable
    | succ n ih =>
      obtain ⟨s, hs0, hs, hi⟩ := ih
      have hs2 : s ≤ 2 := by
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [mul_nonneg hn hdelta.le]
      have hps := hbound s hs0 hi
      obtain ⟨a, tn, tf, ha, has, hd, hd2, htn, htf, hbn, hbf, hn, hf, hgain⟩ :=
        lower_step_exponents hp hp2 hps hs2
      refine ⟨2 - params.p + a, hd, ?_,
        low_power_gain hp hu hps ha has hd hd2 htn htf hbn hbf hn hf hi⟩
      push_cast
      nlinarith
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / lowerIncrement params)
  obtain ⟨s, hs0, hs, hi⟩ := hseq n
  have hlarge := (div_lt_iff₀ hdelta).1 hn
  linarith

end TfcTf000.SolutionRegularity

namespace TfcTf000.IsSolution

open SolutionRegularity

/-- The original p<2 source density input, derived from the unchanged original
solution class. No lower-integrability assumption occurs in this statement. -/
theorem density_integrable_of_p_lt_two {params : Parameters}
    {u : Profile params.N} (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hp2 : params.p < 2) : Integrable (absPow params.p u) (lebesgue params.N) := by
  obtain ⟨s, hs0, hsp, hi⟩ := exists_lower_power hp hu hp2
  have hmass : Integrable (absPow 2 u) (lebesgue params.N) := by
    change Integrable (fun x => |u x| ^ (2 : ℝ)) (lebesgue params.N)
    simpa only [Real.rpow_two] using hu.1.massL2_integrable
  exact absPow_integrable_between hu.1.1.aestronglyMeasurable hs0 hsp hp2.le hi hmass

end TfcTf000.IsSolution
end
end

-- Conjectures.Tfc.Tf004.SolutionPotential
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The literal potential of every original nonnegative solution

F035 composes the paid original solution regularity with the frozen generic
potential theorems. The full original parameter range is retained. No lower
integrability, global bound, origin bound, compact support, radiality or
interior smoothness premise is added to the original solution consumers.
The final decay result takes only the existing weak radial witness in
addition to the original inputs. No Newton identity or uniqueness is claimed.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.IsSolution

/-- The literal source density belongs to L1 for every admissible original
parameter, reusing the existing p>2 interpolation and p=2 mass branches. -/
theorem density_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) :
    Integrable (absPow params.p u) (lebesgue params.N) := by
  rcases lt_trichotomy params.p 2 with hp2 | hp2 | hp2
  · exact hu.density_integrable_of_p_lt_two hp hp2
  · rw [hp2]
    change Integrable (fun x => |u x| ^ (2 : ℝ)) (lebesgue params.N)
    simpa only [Real.rpow_two] using hu.1.massL2_integrable
  · exact TfcTf000.RadialBoundary.density_integrable hp hu.1 hp2

/-- Essential boundedness of the actual density follows from the already
proved original solution bound, without a finite ambient measure. -/
theorem density_memLp_top {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) :
    MemLp (absPow params.p u) ∞ (lebesgue params.N) := by
  have h := (hu.memLp_top hp).norm_rpow_div (ENNReal.ofReal params.p)
  change MemLp (fun x => |u x| ^ params.p) ∞ (lebesgue params.N)
  simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hp.p_pos.le,
    ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] using h

/-- A finite essential density bound is derived, rather than assumed. -/
theorem density_ae_bound {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᵐ y ∂lebesgue params.N, ‖absPow params.p u y‖ ≤ K := by
  have hess : eLpNormEssSup (absPow params.p u) (lebesgue params.N) < ⊤ := by
    have hm := hu.density_memLp_top hp
    simpa only [eLpNorm_exponent_top hm.aestronglyMeasurable] using hm.eLpNorm_lt_top
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.1 hess
  refine ⟨(C : ℝ), C.coe_nonneg, ?_⟩
  filter_upwards [hC] with y hy
  simpa only [coe_nnnorm] using (NNReal.coe_le_coe.mpr hy)

/-- Every point, including the origin, has the local a.e. density bound
required by the frozen generic theorem. This is an output of original inputs. -/
theorem density_locally_bounded {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (x : Space params.N) :
    ∃ R > 0, ∃ K ≥ 0,
      ∀ᵐ y ∂lebesgue params.N, y ∈ Metric.ball x R → ‖absPow params.p u y‖ ≤ K := by
  obtain ⟨K, hK, hb⟩ := hu.density_ae_bound hp
  exact ⟨1, zero_lt_one, K, hK, hb.mono (fun _ hy _ => hy)⟩

/-- The original integral is genuinely finite at every point. The chosen
zero value of the kernel at its null singular point is unchanged. -/
theorem potential_row_integrable {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (x : Space params.N) :
    Integrable (fun y => rieszKernel params.N params.alpha (x - y) *
      absPow params.p u y) (lebesgue params.N) :=
  TfcTf000.PotentialRegularity.densityPotential_row_integrable hp.1 hp.alpha_pos hp.alpha_lt_N
    (hu.density_integrable hp) (hu.density_locally_bounded hp x)

/-- Continuity of the canonical literal potential for every original solution.
No continuity of the chosen profile representative is presumed. -/
theorem potential_continuous {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) :
    Continuous (potential params u) := by
  apply continuous_iff_continuousAt.2
  intro x
  change ContinuousAt
    (TfcTf000.SmallSetInteraction.densityPotential params.N params.alpha (absPow params.p u)) x
  exact TfcTf000.PotentialRegularity.densityPotential_continuousAt hp.1 hp.alpha_pos hp.alpha_lt_N
    (hu.density_integrable hp) (hu.density_locally_bounded hp x)

/-- The actual source density is nonzero in the a.e. quotient. -/
theorem density_nonzeroAE {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) :
    NonzeroAE (absPow params.p u) := by
  intro hrho
  apply hu.2.2.1
  filter_upwards [hrho] with x hx
  change u x = 0
  change |u x| ^ params.p = 0 at hx
  by_contra hux
  exact (Real.rpow_pos_of_pos (abs_pos.mpr hux) params.p).ne' hx

/-- The finite original density mass is strictly positive. -/
theorem density_integral_pos {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) :
    0 < ∫ y, absPow params.p u y ∂lebesgue params.N := by
  have hnn (y : Space params.N) : 0 ≤ absPow params.p u y :=
    Real.rpow_nonneg (abs_nonneg (u y)) params.p
  have hzero : (∫ y, absPow params.p u y ∂lebesgue params.N) ≠ 0 := by
    intro hz
    exact hu.density_nonzeroAE hp ((integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall hnn) (hu.density_integrable hp)).1 hz)
  exact lt_of_le_of_ne (integral_nonneg hnn) hzero.symm

/-- At every point, strict potential positivity follows from the actual finite
row and nonzero density, with the singular singleton explicitly excluded a.e. -/
theorem potential_pos {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible) (x : Space params.N) :
    0 < potential params u x := by
  letI : Nonempty (Fin params.N) := ⟨⟨0, hp.N_pos⟩⟩
  have hnn (y : Space params.N) : 0 ≤ rieszKernel params.N params.alpha (x - y) *
      absPow params.p u y :=
    mul_nonneg (rieszKernel_nonneg hp.alpha_pos hp.alpha_lt_N _)
      (Real.rpow_nonneg (abs_nonneg (u y)) params.p)
  have hVnn : 0 ≤ potential params u x := integral_nonneg hnn
  have hVne : potential params u x ≠ 0 := by
    intro hz
    have hzero : (fun y => rieszKernel params.N params.alpha (x - y) * absPow params.p u y)
        =ᵐ[lebesgue params.N] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnn)
        (hu.potential_row_integrable hp x)).1 hz
    have haway : ∀ᵐ y ∂lebesgue params.N, y ≠ x := by
      simpa only [lebesgue] using (volume : Measure (Space params.N)).ae_ne x
    apply hu.density_nonzeroAE hp
    filter_upwards [hzero, haway] with y hy hyx
    change absPow params.p u y = 0
    change rieszKernel params.N params.alpha (x - y) * absPow params.p u y = 0 at hy
    have hxy : x - y ≠ 0 := fun h => hyx (sub_eq_zero.mp h).symm
    have hK := rieszKernel_pos_of_ne_zero hp.alpha_pos hp.alpha_lt_N hxy
    exact (mul_eq_zero.mp hy).resolve_left hK.ne'
  exact lt_of_le_of_ne hVnn hVne.symm

/-- The unchanged weak radial witness pays the existing essential-tail decay
criterion once the genuine original density L1 has been derived. -/
theorem potential_tendsto_zero_of_weakRadial {params : Parameters} {u : Profile params.N}
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    Tendsto (potential params u) (cocompact (Space params.N)) (𝓝 0) := by
  change Tendsto
    (TfcTf000.SmallSetInteraction.densityPotential params.N params.alpha (absPow params.p u))
    (cocompact (Space params.N)) (𝓝 0)
  exact TfcTf000.PotentialRegularity.densityPotential_tendsto_zero hp.1 hp.alpha_pos hp.alpha_lt_N
    (hu.density_integrable hp) (w.density_tail_small hp.1 hp.p_pos.le (hu.density_integrable hp))

end TfcTf000.IsSolution
end
end

-- Conjectures.Tfc.Tf004.OriginalSupport
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# Original weak radial ground-state support in the p<=2 regimes

F036 translates the positive/support inputs of Newton G1a-G1b. The full
original IsGroundState and its real own-P comparison class are retained.
The only radial input is the frozen positive-radius WeakRadialWitness.
No positivity, support, trace, cost jet, or origin bound is assumed.

The published p<2 positive-patch perturbation is composed with the already
proved actual shell insertion and exact spatial restoration. This pays the
same original-ground conclusion without assuming a quotient maximizer.
All-point potential continuity/positivity comes from frozen original
SolutionPotential consumers. Assigned point values of the raw u are not
claimed continuous or positive; the witness is unconstrained at radius zero.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.OriginalPositiveInverse

open TfcTf000.RadialBoundary TfcTf000.BoundaryScalar TfcTf000.ShellAverages

/-- Supremum bookkeeping with an actually paid upper bound. -/
theorem supportRadius_pos_of_bddAbove {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) (hN : 1 ≤ N) (hnz : NonzeroAE u)
    (hb : BddAbove w.positivityRadii) : 0 < w.supportRadius := by
  obtain ⟨r, hr, hp⟩ := w.exists_positive_radius hN hnz
  exact hr.trans_le (le_csSup hb ⟨hr, hp⟩)

theorem radial_positive_inside_of_bddAbove {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) (hN : 1 ≤ N) (hnz : NonzeroAE u)
    {r : ℝ} (hr : 0 < r) (hrR : r < w.supportRadius) : 0 < w.radial r := by
  obtain ⟨s, hs, hrs⟩ :=
    exists_lt_of_lt_csSup (w.positivityRadii_nonempty hN hnz) hrR
  exact hs.2.trans_le (w.antitone hr hs.1 hrs.le)

theorem radial_zero_outside_of_bddAbove {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) (hN : 1 ≤ N) (hnz : NonzeroAE u)
    (hb : BddAbove w.positivityRadii) {r : ℝ} (hRr : w.supportRadius < r) :
    w.radial r = 0 := by
  have hr := (supportRadius_pos_of_bddAbove w hN hnz hb).trans hRr
  by_contra hz
  have hs : 0 < w.radial r :=
    lt_of_le_of_ne (w.nonnegative r hr) (fun h => hz h.symm)
  exact (not_le_of_gt hRr) (le_csSup hb ⟨hr, hs⟩)

theorem ae_zero_outside_ball_of_bddAbove {N : ℕ} {u : Profile N}
    (w : WeakRadialWitness u) (hN : 1 ≤ N) (hnz : NonzeroAE u)
    (hb : BddAbove w.positivityRadii) :
    ∀ᵐ x ∂lebesgue N, x ∉ Metric.ball (0 : Space N) w.supportRadius → u x = 0 := by
  letI : (lebesgue N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  have hR := supportRadius_pos_of_bddAbove w hN hnz hb
  have hnull : lebesgue N (Metric.sphere (0 : Space N) w.supportRadius) = 0 :=
    Measure.addHaar_sphere_of_ne_zero (lebesgue N) 0 hR.ne'
  have hne : ∀ᵐ x ∂lebesgue N, x ∉ Metric.sphere (0 : Space N) w.supportRadius :=
    measure_eq_zero_iff_ae_notMem.mp hnull
  filter_upwards [w.ae_eq, hne] with x hx hxne hxout
  have hxR : w.supportRadius ≤ ‖x‖ := by
    simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hxout
  have hxneq : ‖x‖ ≠ w.supportRadius := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hxne
  rw [hx]
  exact radial_zero_outside_of_bddAbove w hN hnz hb (lt_of_le_of_ne hxR hxneq.symm)

/-- Positive equation-valid interior points pay the true boundary value.
For p=2 the zero trace is handled by the constant s^0=1, with no division
at the trace. For p<2 all powers extend continuously to zero. -/
theorem boundary_at_finite_support_le_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsSolution params u) (hp : params.IsAdmissible)
    (hp2 : params.p ≤ 2) (hb : BddAbove w.positivityRadii)
    {x : Space params.N} (hx : ‖x‖ = w.supportRadius) :
    potential params u x =
      boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius) := by
  classical
  have hR := supportRadius_pos_of_bddAbove w hp.1 hu.2.2.1 hb
  have hhalf : 0 < w.supportRadius / 2 := half_pos hR
  have hhalfR : w.supportRadius / 2 < w.supportRadius := half_lt_self hR
  have hP : ∀ᵐ y ∂lebesgue params.N,
      u y = w.radial ‖y‖ ∧
        u y + u y ^ (params.q - 1) = potential params u y * u y ^ (params.p - 1) :=
    w.ae_eq.and hu.2.2.2
  have hex : ∀ n : ℕ, ∃ y,
      y ∈ Metric.ball x (1 / ((n : ℝ) + 1)) ∩
        innerStrip params.N w.supportRadius (w.supportRadius / 2) ∧
      (u y = w.radial ‖y‖ ∧
        u y + u y ^ (params.q - 1) = potential params u y * u y ^ (params.p - 1)) := by
    intro n
    exact exists_mem_ball_inter_innerStrip_of_ae hR hx hhalf hhalfR
      (by positivity) hP
  choose y hy hyP using hex
  have hdist : Tendsto (fun n => dist (y n) x) atTop (𝓝 0) :=
    squeeze_zero (fun n => dist_nonneg)
      (fun n => (Metric.mem_ball.mp (hy n).1).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hyT : Tendsto y atTop (𝓝 x) := tendsto_iff_dist_tendsto_zero.mpr hdist
  have hnormT : Tendsto (fun n => ‖y n‖) atTop (𝓝 w.supportRadius) := by
    simpa only [hx] using hyT.norm
  have hnormL : Tendsto (fun n => ‖y n‖) atTop (𝓝[<] w.supportRadius) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hnormT, Eventually.of_forall fun n => (hy n).2.2⟩
  have hradT : Tendsto (fun n => w.radial ‖y n‖) atTop
      (𝓝 (w.innerTrace w.supportRadius)) := (w.tendsto_innerTrace hR).comp hnormL
  have huT : Tendsto (fun n => u (y n)) atTop (𝓝 (w.innerTrace w.supportRadius)) :=
    Filter.Tendsto.congr' (Eventually.of_forall fun n => (hyP n).1.symm) hradT
  have hVT : Tendsto (fun n => potential params u (y n)) atTop (𝓝 (potential params u x)) :=
    (hu.potential_continuous hp).continuousAt.tendsto.comp hyT
  have hupos : ∀ n, 0 < u (y n) := by
    intro n
    rw [(hyP n).1]
    have hnlow : w.supportRadius - w.supportRadius / 2 < ‖y n‖ := (hy n).2.1
    have hnpos : 0 < ‖y n‖ := by linarith
    exact radial_positive_inside_of_bddAbove w hp.1 hu.2.2.1 hnpos (hy n).2.2
  have hF : Tendsto (fun n => boundaryNonlinearity params.p params.q (u (y n))) atTop
      (𝓝 (boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius))) := by
    exact (huT.rpow_const (Or.inr (sub_nonneg.mpr hp2))).add
      (huT.rpow_const (Or.inr (sub_pos.mpr hp.q_gt_p).le))
  have hW : Tendsto (fun n => potential params u (y n)) atTop
      (𝓝 (boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius))) :=
    Filter.Tendsto.congr'
      (Eventually.of_forall fun n =>
        (boundaryNonlinearity_of_equation (hupos n) (hyP n).2).symm) hF
  exact tendsto_nhds_unique hVT hW

private theorem localCost_lt_boundary_product_le_two {p q lam V : ℝ}
    (hp : 0 < p) (hp2 : p ≤ 2) (hpq : p < q) (hlam : 0 < lam)
    (hV : V = boundaryNonlinearity p q lam) : localCost q lam < V * lam ^ p / p := by
  rw [boundary_interaction hlam hV]
  have hA : lam ^ 2 / 2 ≤ lam ^ 2 / p :=
    div_le_div_of_nonneg_left (sq_nonneg _) hp hp2
  have hB : lam ^ q / q < lam ^ q / p :=
    div_lt_div_of_pos_left (Real.rpow_pos_of_pos hlam _) hp hpq
  calc
    localCost q lam = lam ^ 2 / 2 + lam ^ q / q := rfl
    _ < lam ^ 2 / p + lam ^ q / p := add_lt_add_of_le_of_lt hA hB
    _ = (lam ^ 2 + lam ^ q) / p := (add_div _ _ _).symm

/-- Full original minimality excludes a positive finite inner trace when
p<=2. The actual inserted shell family and its jets are already proved. -/
theorem ground_no_positive_finite_trace_le_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : params.p ≤ 2)
    (hb : BddAbove w.positivityRadii) : ¬ 0 < w.innerTrace w.supportRadius := by
  intro hlam
  have hp := hu.isAdmissible
  have hR := supportRadius_pos_of_bddAbove w hp.1 hu.isSolution.2.2.1 hb
  let V := boundaryNonlinearity params.p params.q (w.innerTrace w.supportRadius)
  have hface : ∀ x, ‖x‖ = w.supportRadius → potential params u x = V :=
    fun _ hx => boundary_at_finite_support_le_two w hu.isSolution hp hp2 hb hx
  have htrace : UniformShellTrace (outerShell params.N w.supportRadius) (potential params u) V :=
    uniform_outerTrace_of_boundary_continuous hR
      (fun _ _ => (hu.isSolution.potential_continuous hp).continuousAt) hface
  have hzero := ae_zero_outside_ball_of_bddAbove w hp.1 hu.isSolution.2.2.1 hb
  obtain ⟨hw, hC, hD⟩ := GroundJump.outer_shell_cost_limits hu.isSolution.1 hp
    hu.isSolution.2.1 hu.isSolution.2.2.1 hR hlam hzero htrace
  have hmpos : ∀ᶠ eps : ℝ in 𝓝[>] 0, 0 < outerVolume params.N w.supportRadius eps := by
    filter_upwards [self_mem_nhdsWithin] with eps he
    exact outerVolume_pos hp.1 hR he
  have hineq := hu.normalized_first_variation_nonnegative (Eventually.of_forall hw)
    hmpos (outerVolume_tendsto_zero hR) hC hD
  have hcalc : (2 * V * (w.innerTrace w.supportRadius) ^ params.p) / (2 * params.p) =
      V * (w.innerTrace w.supportRadius) ^ params.p / params.p := by
    field_simp [hp.p_pos.ne']
  rw [hcalc] at hineq
  have hlt := localCost_lt_boundary_product_le_two hp.p_pos hp2 hp.q_gt_p hlam (V := V) rfl
  exact (not_lt_of_ge hineq) (sub_neg.mpr hlt)

/-- Every positive-radius value of the actual weak radial ground representative
is positive for p<2. The arbitrary raw representative is treated only a.e. -/
theorem ground_radial_positive_p_lt_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : params.p < 2) :
    ∀ r > 0, 0 < w.radial r := by
  intro r hr
  have hp := hu.isAdmissible
  by_contra hpos
  have hz : w.radial r = 0 := le_antisymm (le_of_not_gt hpos) (w.nonnegative r hr)
  have hb : BddAbove w.positivityRadii := by
    refine ⟨r, ?_⟩
    intro s hs
    by_contra hsr
    have hrs : r < s := lt_of_not_ge hsr
    have hle := w.antitone hr hs.1 hrs.le
    rw [hz] at hle
    exact (not_le_of_gt hs.2) hle
  have hR := supportRadius_pos_of_bddAbove w hp.1 hu.isSolution.2.2.1 hb
  letI : Nonempty (Fin params.N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hp.1⟩⟩
  obtain ⟨x, hx⟩ := exists_norm_eq (Space params.N) hR.le
  have hV := boundary_at_finite_support_le_two w hu.isSolution hp hp2.le hb hx
  have hlam : 0 < w.innerTrace w.supportRadius := by
    by_contra h
    have hztrace : w.innerTrace w.supportRadius = 0 :=
      le_antisymm (le_of_not_gt h) (w.innerTrace_nonnegative hR)
    rw [hztrace, boundaryNonlinearity, Real.zero_rpow (sub_pos.mpr hp2).ne',
      Real.zero_rpow (sub_pos.mpr hp.q_gt_p).ne', zero_add] at hV
    exact (hu.isSolution.potential_pos hp x).ne' hV
  exact ground_no_positive_finite_trace_le_two w hu hp2.le hb hlam

theorem ground_positiveAE_p_lt_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : params.p < 2) :
    ∀ᵐ x ∂lebesgue params.N, 0 < u x := by
  letI : Nonempty (Fin params.N) :=
    ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hu.isAdmissible.1⟩⟩
  have hne : ∀ᵐ x ∂lebesgue params.N, x ≠ 0 := by
    simpa [lebesgue] using (volume : Measure (Space params.N)).ae_ne (0 : Space params.N)
  filter_upwards [w.ae_eq, hne] with x hx hxne
  rw [hx]
  exact ground_radial_positive_p_lt_two w hu hp2 ‖x‖ (norm_pos_iff.mpr hxne)

/-- The p=2 finite support implication is already a true solution consequence;
zero boundary trace and continuity require the original ground hypothesis. -/
theorem exists_outer_zero_p_eq_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsSolution params u) (hp : params.IsAdmissible) (hp2 : params.p = 2) :
    ∃ A > 0, ∀ r > A, w.radial r = 0 := by
  have hdecay := hu.potential_tendsto_zero_of_weakRadial hp w
  have hsmall : ∀ᶠ x in cocompact (Space params.N), potential params u x < 1 :=
    hdecay.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨B, hB⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hsmall (0 : Space params.N)
  let A : ℝ := max B 1
  have hA : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨A, hA, ?_⟩
  intro r hr
  have hrpos : 0 < r := hA.trans hr
  by_contra hz
  have hpositive : 0 < w.radial r :=
    lt_of_le_of_ne (w.nonnegative r hrpos) (fun h => hz h.symm)
  let delta : ℝ := (r - A) / 2
  have hd : 0 < delta := by dsimp [delta]; linarith
  have hdr : delta < r := by dsimp [delta]; linarith
  have hP : ∀ᵐ x ∂lebesgue params.N,
      u x = w.radial ‖x‖ ∧
        u x + u x ^ (params.q - 1) = potential params u x * u x ^ (params.p - 1) :=
    w.ae_eq.and hu.2.2.2
  obtain ⟨x, hxstrip, hxP⟩ := exists_mem_innerStrip_of_ae hp.1 hrpos hd hdr hP
  have hxlow : r - delta < ‖x‖ := hxstrip.1
  have hxhigh : ‖x‖ < r := hxstrip.2
  have hxA : A < ‖x‖ := by dsimp [delta] at hxlow; linarith
  have hxpos : 0 < ‖x‖ := hA.trans hxA
  have hup : 0 < u x := by
    rw [hxP.1]
    exact hpositive.trans_le (w.antitone hxpos hrpos hxhigh.le)
  have hxout : x ∈ (Metric.closedBall (0 : Space params.N) B)ᶜ := by
    have hBX : B < ‖x‖ := (le_max_left B 1).trans_lt hxA
    simpa only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] using hBX
  have hVlt : potential params u x < 1 := hB hxout
  have hVeq := boundaryNonlinearity_of_equation hup hxP.2
  have hVge : 1 ≤ potential params u x := by
    rw [hVeq, hp2, boundaryNonlinearity]
    simpa only [sub_self, Real.rpow_zero, le_add_iff_nonneg_right] using
      Real.rpow_nonneg hup.le (params.q - 2)
  linarith

theorem positivityRadii_bddAbove_p_eq_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsSolution params u) (hp : params.IsAdmissible) (hp2 : params.p = 2) :
    BddAbove w.positivityRadii := by
  obtain ⟨A, _, hzero⟩ := exists_outer_zero_p_eq_two w hu hp hp2
  refine ⟨A, ?_⟩
  intro r hr
  by_contra h
  exact hr.2.ne' (hzero r (lt_of_not_ge h))

/-- Actual p=2 support and zero trace, with the true potential value one on
EVERY boundary sphere point. No boundary equation or zero trace is assumed. -/
theorem ground_support_p_eq_two {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (hp2 : params.p = 2) :
    0 < w.supportRadius ∧
    (∀ r > 0, r < w.supportRadius → 0 < w.radial r) ∧
    (∀ r > w.supportRadius, w.radial r = 0) ∧
    (∀ᵐ x ∂lebesgue params.N,
      x ∉ Metric.ball (0 : Space params.N) w.supportRadius → u x = 0) ∧
    w.innerTrace w.supportRadius = 0 ∧
    (∀ x, ‖x‖ = w.supportRadius → potential params u x = 1) := by
  have hp := hu.isAdmissible
  have hb := positivityRadii_bddAbove_p_eq_two w hu.isSolution hp hp2
  have hR := supportRadius_pos_of_bddAbove w hp.1 hu.isSolution.2.2.1 hb
  have htrace : w.innerTrace w.supportRadius = 0 := by
    apply le_antisymm
    · exact le_of_not_gt (ground_no_positive_finite_trace_le_two w hu hp2.le hb)
    · exact w.innerTrace_nonnegative hR
  refine ⟨hR, fun _ hr hrR => radial_positive_inside_of_bddAbove w hp.1
    hu.isSolution.2.2.1 hr hrR,
    fun _ hr => radial_zero_outside_of_bddAbove w hp.1 hu.isSolution.2.2.1 hb hr,
    ae_zero_outside_ball_of_bddAbove w hp.1 hu.isSolution.2.2.1 hb, htrace, ?_⟩
  intro x hx
  have heq := boundary_at_finite_support_le_two w hu.isSolution hp hp2.le hb hx
  simpa only [hp2, htrace, boundaryNonlinearity, sub_self, Real.rpow_zero,
    Real.zero_rpow (sub_pos.mpr hp.q_gt_two).ne', add_zero] using heq

end TfcTf000.OriginalPositiveInverse
end
end

-- Conjectures.Tfc.Tf004.EndpointMoments
section
-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# The original variational moment consumer at the alpha-to-N endpoint

Claim TfcTf000-F028, first exact consumer of E0a/E0c/E0d in the complete audited
alphaN-profile-uniqueness source. The class is the original IsGroundState and
the moments are the actual original Lebesgue integrals. The normalized profile
is literally u(R x)/L with the original exact jump amplitude L.

This file proves no profile convergence, uniform potential estimate,
nondegeneracy, near-endpoint uniqueness, source existence, or alpha-to-zero
logarithmic-model theorem. Its indexed-family conclusion is universal over
every actual ground-state choice and every positive spatial radius, not a
selected local variational branch.
-/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace TfcTf000.Endpoint

def nearNParameters (N : ℕ) (p q delta : ℝ) : Parameters :=
  ⟨N, (N : ℝ) - delta, p, q⟩

/-- The fixed initial majorant retained when later source estimates shrink
their actual endpoint neighborhood. -/
def deltaMajorant (N : ℕ) (p q : ℝ) : ℝ :=
  (N : ℝ) * (q - p) / (2 * q)

def eta (N : ℕ) (p q delta : ℝ) : ℝ :=
  p * (q - 2) * delta /
    ((p - 2) * (2 * (N : ℝ) * (q - p) - q * delta))

/-- One finite parameter-only coefficient; sharpness is not needed. -/
def etaCoefficient (N : ℕ) (p q : ℝ) : ℝ :=
  p * (q - 2) / ((p - 2) * (N : ℝ) * (q - p))

def normalizedProfile {N : ℕ} (R L : ℝ) (u : Profile N) : Profile N :=
  fun x => u (R • x) / L

theorem deltaMajorant_pos {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 2 < p) (hpq : p < q) : 0 < deltaMajorant N p q := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hq : 0 < q := by linarith
  exact div_pos (mul_pos hNr (sub_pos.mpr hpq)) (mul_pos two_pos hq)

theorem deltaMajorant_lt_half {N : ℕ} (hN : 1 ≤ N) {p q : ℝ}
    (hp : 2 < p) (hpq : p < q) : deltaMajorant N p q < (N : ℝ) / 2 := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hq : 0 < q := by linarith
  have hNp : 0 < (N : ℝ) * p := mul_pos hNr (by linarith)
  unfold deltaMajorant
  apply (div_lt_iff₀ (mul_pos two_pos hq)).mpr
  nlinarith only [hNp]

theorem nearN_denominator_bound {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : delta ≤ deltaMajorant N p q) :
    (3 / 2 : ℝ) * (N : ℝ) * (q - p) ≤
      2 * (N : ℝ) * (q - p) - q * delta := by
  have hq : 0 < q := by linarith
  have hmajor : delta * (2 * q) ≤ (N : ℝ) * (q - p) :=
    (le_div_iff₀ (mul_pos two_pos hq)).mp hdelta
  nlinarith only [hmajor]

theorem nearN_denominator_pos {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : delta ≤ deltaMajorant N p q) :
    0 < 2 * (N : ℝ) * (q - p) - q * delta := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  exact lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hNr) (sub_pos.mpr hpq))
    (nearN_denominator_bound hN hp hpq hdelta)

/-- E0a: the fixed entrance interval lies inside the original parameter domain. -/
theorem nearNParameters_isAdmissible {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hmajor : delta ≤ deltaMajorant N p q) :
    (nearNParameters N p q delta).IsAdmissible := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hdN : delta < (N : ℝ) / 2 :=
    hmajor.trans_lt (deltaMajorant_lt_half hN hp hpq)
  have ha : 0 < (N : ℝ) - delta := by linarith
  have hNa : 0 < (N : ℝ) + ((N : ℝ) - delta) := add_pos hNr ha
  have hNp : 0 < (N : ℝ) * (p - 2) := mul_pos hNr (sub_pos.mpr hp)
  have hden := nearN_denominator_pos hN hp hpq hmajor
  change 1 ≤ N ∧ 0 < (N : ℝ) - delta ∧ (N : ℝ) - delta < (N : ℝ) ∧
    ((N : ℝ) + ((N : ℝ) - delta)) / (N : ℝ) < p ∧
    2 * (N : ℝ) * p / ((N : ℝ) + ((N : ℝ) - delta)) < q
  refine ⟨hN, ha, by linarith, ?_, ?_⟩
  · apply (div_lt_iff₀ hNr).mpr
    nlinarith only [hNp, hdelta]
  · apply (div_lt_iff₀ hNa).mpr
    nlinarith only [hden]

/-- Actual Nehari and own-P identities, before dividing by positive moments. -/
theorem ground_moment_balance {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) :
    (params.q * ((params.N : ℝ) + params.alpha) - 2 * (params.N : ℝ) * params.p) *
        localLq params.q u =
      params.q * ((params.N : ℝ) * params.p - ((params.N : ℝ) + params.alpha)) * massL2 u := by
  have hP := hu.isPohozaevCompetitor.2.2
  rw [pohozaev, hu.isSolution.nehari hu.isAdmissible] at hP
  field_simp [hu.isAdmissible.p_pos.ne', hu.isAdmissible.q_pos.ne'] at hP
  nlinarith only [hP]

theorem ground_moment_denominator_pos {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) :
    0 < params.q * ((params.N : ℝ) + params.alpha) - 2 * (params.N : ℝ) * params.p := by
  have h := (div_lt_iff₀ hu.isAdmissible.N_add_alpha_pos).mp hu.isAdmissible.2.2.2.2
  nlinarith only [h]

/-- E0c for every original ground state; no radiality or local-branch premise. -/
theorem ground_moment_ratio {params : Parameters} {u : Profile params.N}
    (hu : IsGroundState params u) :
    localLq params.q u / massL2 u =
      params.q * ((params.N : ℝ) * params.p - ((params.N : ℝ) + params.alpha)) /
        (params.q * ((params.N : ℝ) + params.alpha) - 2 * (params.N : ℝ) * params.p) := by
  have hA : 0 < massL2 u := hu.isSolution.1.massL2_pos hu.isSolution.2.2.1
  have hD := ground_moment_denominator_pos hu
  have hbalance := ground_moment_balance hu
  apply (div_eq_div_iff hA.ne' hD.ne').2
  simpa only [mul_comm] using hbalance

theorem normalizedProfile_eq_scaled_dilate {N : ℕ} (R L : ℝ) (u : Profile N) :
    normalizedProfile R L u = fun x => L⁻¹ * dilate R⁻¹ u x := by
  funext x
  simp only [normalizedProfile, dilate, inv_inv, div_eq_mul_inv, mul_comm]

theorem normalizedProfile_admissible {params : Parameters} {u : Profile params.N}
    (hu : AdmissibleFunction params u) {R : ℝ} (hR : 0 < R) (L : ℝ) :
    AdmissibleFunction params (normalizedProfile R L u) := by
  rw [normalizedProfile_eq_scaled_dilate]
  have hd := hu.dilate (inv_pos.mpr hR)
  exact ⟨hd.1.const_mul L⁻¹, hd.2.const_mul L⁻¹⟩

private theorem massL2_const_mul {N : ℕ} (c : ℝ) (u : Profile N) :
    massL2 (fun x => c * u x) = c ^ 2 * massL2 u := by
  unfold massL2
  simp_rw [abs_mul, mul_pow, sq_abs]
  exact integral_const_mul _ _

private theorem localLq_const_mul {N : ℕ} {c : ℝ} (hc : 0 < c) (q : ℝ) (u : Profile N) :
    localLq q (fun x => c * u x) = c ^ q * localLq q u := by
  unfold localLq absPow
  simp_rw [abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]
  exact integral_const_mul _ _

theorem normalizedProfile_massL2 {N : ℕ} (u : Profile N) {R : ℝ} (hR : 0 < R) (L : ℝ) :
    massL2 (normalizedProfile R L u) = L⁻¹ ^ 2 * (R⁻¹ ^ N * massL2 u) := by
  rw [normalizedProfile_eq_scaled_dilate, massL2_const_mul,
    massL2_dilate u (inv_pos.mpr hR)]

theorem normalizedProfile_localLq {N : ℕ} (q : ℝ) (u : Profile N) {R L : ℝ}
    (hR : 0 < R) (hL : 0 < L) :
    localLq q (normalizedProfile R L u) = L⁻¹ ^ q * (R⁻¹ ^ N * localLq q u) := by
  rw [normalizedProfile_eq_scaled_dilate, localLq_const_mul (inv_pos.mpr hL),
    localLq_dilate q u (inv_pos.mpr hR)]

theorem normalizedProfile_moment_ratio {N : ℕ} {u : Profile N} (hA : 0 < massL2 u)
    (q : ℝ) {R L : ℝ} (hR : 0 < R) (hL : 0 < L) :
    localLq q (normalizedProfile R L u) / massL2 (normalizedProfile R L u) =
      (localLq q u / massL2 u) / L ^ (q - 2) := by
  rw [normalizedProfile_massL2 u hR L, normalizedProfile_localLq q u hR hL,
    Real.inv_rpow hL.le q, Real.rpow_sub hL q 2, Real.rpow_two]
  field_simp [hA.ne', hL.ne', pow_ne_zero N (inv_ne_zero hR.ne'),
    (Real.rpow_pos_of_pos hL q).ne'] <;> ring

theorem jumpValue_pos {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    0 < BoundaryScalar.jumpValue p q := by
  unfold BoundaryScalar.jumpValue
  have hq : 0 < q := by linarith
  exact Real.rpow_pos_of_pos
    (div_pos (mul_pos hq (sub_pos.mpr hp)) (mul_pos two_pos (sub_pos.mpr hpq))) _

theorem jumpValue_power {p q : ℝ} (hp : 2 < p) (hpq : p < q) :
    (BoundaryScalar.jumpValue p q) ^ (q - 2) = q * (p - 2) / (2 * (q - p)) := by
  have hq : 0 < q := by linarith
  have hq2 : q - 2 ≠ 0 := by linarith
  have hbase : 0 < q * (p - 2) / (2 * (q - p)) :=
    div_pos (mul_pos hq (sub_pos.mpr hp)) (mul_pos two_pos (sub_pos.mpr hpq))
  unfold BoundaryScalar.jumpValue
  rw [one_div, Real.rpow_inv_rpow hbase.le hq2]

/-- E0d: the original moments and the literal u(R x)/L normalization give the
same parameter-only saturation ratio for every original ground state. -/
theorem normalized_ground_moment_ratio {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ}
    (hp : 2 < p) (hpq : p < q) (hdelta : 0 < delta)
    (hmajor : delta ≤ deltaMajorant N p q) {u : Profile N}
    (hu : IsGroundState (nearNParameters N p q delta) u) {R : ℝ} (hR : 0 < R) :
    localLq q (normalizedProfile R (BoundaryScalar.jumpValue p q) u) /
        massL2 (normalizedProfile R (BoundaryScalar.jumpValue p q) u) =
      1 + eta N p q delta := by
  have hA : 0 < massL2 u := hu.isSolution.1.massL2_pos hu.isSolution.2.2.1
  have hratio : localLq q u / massL2 u =
      q * ((N : ℝ) * p - ((N : ℝ) + ((N : ℝ) - delta))) /
        (q * ((N : ℝ) + ((N : ℝ) - delta)) - 2 * (N : ℝ) * p) := by
    simpa only [nearNParameters] using ground_moment_ratio hu
  rw [normalizedProfile_moment_ratio hA q hR (jumpValue_pos hp hpq),
    hratio, jumpValue_power hp hpq]
  have hD := nearN_denominator_pos hN hp hpq hmajor
  have hD' : q * ((N : ℝ) + ((N : ℝ) - delta)) - 2 * (N : ℝ) * p =
      2 * (N : ℝ) * (q - p) - q * delta := by ring
  have hp2 : p - 2 ≠ 0 := (sub_pos.mpr hp).ne'
  have hqp : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
  have hq : q ≠ 0 := by linarith
  change (q * ((N : ℝ) * p - ((N : ℝ) + ((N : ℝ) - delta))) /
      (q * ((N : ℝ) + ((N : ℝ) - delta)) - 2 * (N : ℝ) * p)) /
      (q * (p - 2) / (2 * (q - p))) = 1 + eta N p q delta
  rw [hD']
  unfold eta
  generalize hform : 2 * (N : ℝ) * (q - p) - q * delta = d at hD ⊢
  field_simp [hD.ne', hp2, hqp, hq]
  rw [← hform]
  ring

theorem eta_nonneg {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ} (hp : 2 < p)
    (hpq : p < q) (hdelta : 0 ≤ delta) (hmajor : delta ≤ deltaMajorant N p q) :
    0 ≤ eta N p q delta := by
  unfold eta
  exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hdelta)
    (mul_pos (sub_pos.mpr hp) (nearN_denominator_pos hN hp hpq hmajor)).le

theorem etaCoefficient_pos {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 2 < p)
    (hpq : p < q) : 0 < etaCoefficient N p q := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  unfold etaCoefficient
  exact div_pos (mul_pos (by linarith) (by linarith))
    (mul_pos (mul_pos (sub_pos.mpr hp) hNr) (sub_pos.mpr hpq))

/-- The source's O(delta) saturation bound is uniform over all state choices. -/
theorem eta_le_linear {N : ℕ} (hN : 1 ≤ N) {p q delta : ℝ} (hp : 2 < p)
    (hpq : p < q) (hdelta : 0 ≤ delta) (hmajor : delta ≤ deltaMajorant N p q) :
    eta N p q delta ≤ etaCoefficient N p q * delta := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbase : 0 < (N : ℝ) * (q - p) := mul_pos hNr (sub_pos.mpr hpq)
  have hD := nearN_denominator_bound hN hp hpq hmajor
  have hlow : (N : ℝ) * (q - p) ≤ 2 * (N : ℝ) * (q - p) - q * delta := by
    nlinarith only [hbase, hD]
  have hb : 0 < (p - 2) * ((N : ℝ) * (q - p)) := mul_pos (sub_pos.mpr hp) hbase
  have hmul := mul_le_mul_of_nonneg_left hlow (sub_pos.mpr hp).le
  have hnum : 0 ≤ p * (q - 2) * delta :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hdelta
  have hdiv := div_le_div_of_nonneg_left hnum hb hmul
  simpa only [eta, etaCoefficient, div_mul_eq_mul_div, mul_assoc] using hdiv

theorem eta_tendsto_zero {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 2 < p)
    (hpq : p < q) : Tendsto (eta N p q) (𝓝 0) (𝓝 0) := by
  change Tendsto
    (fun delta : ℝ => p * (q - 2) * delta /
      ((p - 2) * (2 * (N : ℝ) * (q - p) - q * delta))) (𝓝 0) (𝓝 0)
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hn : Tendsto (fun delta : ℝ => p * (q - 2) * delta) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun delta : ℝ => delta) (𝓝 0) (𝓝 0)).const_mul
      (p * (q - 2))
  have hd : Tendsto
      (fun delta : ℝ => (p - 2) * (2 * (N : ℝ) * (q - p) - q * delta)) (𝓝 0)
      (𝓝 ((p - 2) * (2 * (N : ℝ) * (q - p)))) := by
    simpa using (tendsto_const_nhds.sub
      ((tendsto_id : Tendsto (fun delta : ℝ => delta) (𝓝 0) (𝓝 0)).const_mul q)).const_mul (p - 2)
  have hbase : 0 < (p - 2) * (2 * (N : ℝ) * (q - p)) :=
    mul_pos (sub_pos.mpr hp) (mul_pos (mul_pos two_pos hNr) (sub_pos.mpr hpq))
  simpa only [Pi.div_def, zero_div] using hn.div hd hbase.ne'

/-- Any indexed family of actual ground states has this same moment-ratio
limit. The spatial radii are arbitrary positive choices; the source's actual
positivity radii and lower bound on the unit ball remain separate inputs to E1. -/
theorem all_ground_normalized_moment_ratio_tendsto {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p q : ℝ} (hp : 2 < p) (hpq : p < q)
    (delta R : ι → ℝ) (u : ι → Profile N) (hdelta : Tendsto delta l (𝓝 0))
    (hrange : ∀ᶠ i in l, 0 < delta i ∧ delta i ≤ deltaMajorant N p q)
    (hR : ∀ᶠ i in l, 0 < R i)
    (hu : ∀ᶠ i in l, IsGroundState (nearNParameters N p q (delta i)) (u i)) :
    Tendsto (fun i =>
      localLq q (normalizedProfile (R i) (BoundaryScalar.jumpValue p q) (u i)) /
        massL2 (normalizedProfile (R i) (BoundaryScalar.jumpValue p q) (u i))) l (𝓝 1) := by
  have hlim : Tendsto (fun i => 1 + eta N p q (delta i)) l (𝓝 1) := by
    simpa using tendsto_const_nhds.add ((eta_tendsto_zero hN hp hpq).comp hdelta)
  apply hlim.congr'
  filter_upwards [hrange, hR, hu] with i hi hri hui
  exact (normalized_ground_moment_ratio hN hp hpq hi.1 hi.2 hui hri).symm

end TfcTf000.Endpoint
end
end

end TF075Prior
