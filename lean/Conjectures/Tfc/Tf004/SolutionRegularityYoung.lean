import Conjectures.Tfc.Tf000
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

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
