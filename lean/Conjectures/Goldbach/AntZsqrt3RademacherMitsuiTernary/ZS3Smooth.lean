import Mathlib
import Conjectures.Goldbach.AntZsqrt3RademacherMitsuiTernary.ZS3Arithmetic
import Conjectures.Goldbach.AntQgold5RademacherMitsuiObstructionFreeTernary.QGold5Smooth

/-!
# ZS3Smooth: the smooth kernel for Z[sqrt 3] (port of QGold5Smooth, Section 3)

Namespace `ZS3Mitsui`. Depends on Mathlib, `ZS3Arithmetic` (for `etaR = 2 + sqrt 3`) and the
template module `QGold5Smooth`.

## What is reused from the template (use these directly, as `QGold5Mitsui.name`)

Sections 1 and 2 of the template (its lines 1-565) mention neither the field, nor `phi`, nor
`sqrt 5`; they are pure real / complex analysis and are NOT copied here. Downstream ZS3 files
should refer to them as `QGold5Mitsui.name`, or through a selective
`open QGold5Mitsui (qStep qEta ...)`. Never open `QGold5Mitsui` wholesale (its `qKernel`, `emb1`,
`qnorm`, ... would clash with the `ZS3Mitsui` ones).

* step: `qStep`, `qStepD1`, `qStepD2`, `qStep_of_le_zero`, `qStep_of_one_le`,
  `qStep_of_mem_Ioo`, `qStep_nonneg`, `qStep_le_one`, `qStep_one_sub`, `qStepD1_one_sub`,
  `abs_qStepD1_le` (30), `abs_qStepD2_le` (60), `hasDerivAt_qStep`, `hasDerivAt_qStepD1`,
  `continuous_qStep`, `continuous_qStepD1`, `continuous_qStepD2`;
* angular partition of unity: `qEta`, `qEtaD1`, `qEtaD2`, `qEta_nonneg`, `qEta_le_one`,
  `qEta_eq_zero_of_le` (`t ≤ -(1/4)`), `qEta_eq_zero_of_ge` (`5/4 ≤ t`),
  `qEta_sum_three` (`0 ≤ t < 1 → qEta (t - 1) + qEta t + qEta (t + 1) = 1`),
  `hasDerivAt_qEta`, `hasDerivAt_qEtaD1`, `continuous_qEta`, `continuous_qEtaD1`,
  `continuous_qEtaD2`, `abs_qEtaD1_le` (120), `abs_qEtaD2_le` (8000);
* `norm_second_diff_le`, `summable_int_sq_rpow`, `summable_int_pair_sq_rpow`.

The only private declaration of the template's Sections 1-2 is
`hasDerivAt_zero_of_quad_bound`, which Section 3 does not need. The private Section 3 lemma
`qKernel_small_dichotomy` is re-proved here (private again).

## Public declarations of this file (exact statements, final constants)

```
lemma one_le_log_etaR : 1 ≤ Real.log etaR
lemma etaR_pow_five : etaR ^ 5 = 209 * etaR - 56
lemma etaR_rpow_half_le : etaR ^ ((1 / 2 : ℝ)) ≤ 2
lemma etaR_rpow_five_halves_le : etaR ^ ((5 / 2 : ℝ)) ≤ 27
lemma half_le_etaR_rpow_neg_half : (1 / 2 : ℝ) ≤ etaR ^ (-(1 / 2) : ℝ)

def qKernel (s : ℂ) (u v : ℝ) : ℂ :=
  if 0 < u ∧ 0 < v then
    ((QGold5Mitsui.qStep (u * v - 1) *
        QGold5Mitsui.qEta (Real.log (u / v) / (2 * Real.log etaR)) : ℝ) : ℂ) *
      ((u * v : ℝ) : ℂ) ^ (-s)
  else 0

lemma qKernel_of_pos {s : ℂ} {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    qKernel s u v = ((qStep (u * v - 1) * qEta (Real.log (u / v) / (2 * Real.log etaR)) : ℝ) : ℂ) *
      ((u * v : ℝ) : ℂ) ^ (-s)
lemma qKernel_of_not_pos {s : ℂ} {u v : ℝ} (h : ¬ (0 < u ∧ 0 < v)) : qKernel s u v = 0
lemma qKernel_differentiable (u v : ℝ) : Differentiable ℂ (fun s : ℂ => qKernel s u v)
lemma qKernel_eq_zero_of_small {s : ℂ} {u v : ℝ} (h : u < 1 / 6 ∨ v < 1 / 6) : qKernel s u v = 0
lemma qKernel_support_bounds {s : ℂ} {u v : ℝ} (hne : qKernel s u v ≠ 0) :
    0 < u ∧ 0 < v ∧ 1 ≤ u * v ∧ 1 / 6 ≤ u ∧ 1 / 6 ≤ v ∧
      etaR ^ (-(1 / 2) : ℝ) ≤ u / v ∧ u / v ≤ etaR ^ ((5 / 2 : ℝ)) ∧
      1 + u ^ 2 + v ^ 2 ≤ 30 * (u * v)
lemma qKernel_support_ratio {s : ℂ} {u v : ℝ} (hne : qKernel s u v ≠ 0) :
    v ≤ 2 * u ∧ u ≤ 27 * v
lemma norm_qKernel_le {s : ℂ} {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ‖qKernel s u v‖ ≤ (u * v) ^ (-s.re)
lemma qKernel_line_second_diff {s : ℂ} (hs : 0 < s.re) (u₀ v₀ u₁ v₁ α : ℝ) :
    let g : ℝ → ℂ := fun t => qKernel s (u₀ + t * u₁) (v₀ + t * v₁)
    ∃ C : ℝ, 0 ≤ C ∧ C = 10 ^ 7 * (1 + ‖s‖ + ‖s‖ ^ 2) * (30 : ℝ) ^ (s.re + 1) * (u₁ ^ 2 + v₁ ^ 2) ∧
      ∀ M : ℝ, (∀ t, min 0 (min 1 α) ≤ t → t ≤ max 0 (max 1 α) →
        (1 + (u₀ + t * u₁) ^ 2 + (v₀ + t * v₁) ^ 2) ^ (-s.re - 1) ≤ M) →
      ‖g α - g 0 - (α : ℂ) * (g 1 - g 0)‖ ≤ |α| * (|α| + 1) * C * M
```

## Differences from the template (QGold5Smooth Section 3)

* Angle normalisation `4 * Real.log phi` -> `2 * Real.log etaR` (the period of the totally
  positive fundamental unit `2 + sqrt 3`), in `qKernel` and everywhere in the proofs.
* Support of the kernel: `u / v` in `[etaR ^ (-1/2), etaR ^ (5/2)]`, contained in `[1/2, 27]`
  (template: `[phi ^ (-1), phi ^ 5]`, contained in `[1/2, 15]`). Proved from `etaR < 4` and
  `etaR ^ 5 = 209 * etaR - 56 < 729`.
* Cut-off in `qKernel_eq_zero_of_small` and in `qKernel_support_bounds`: `1 / 6` (template `1 / 4`).
* `1 + u ^ 2 + v ^ 2 ≤ 30 * (u * v)` (template `20`).
* `qKernel_line_second_diff`: same statement, for ARBITRARY lines `(u₀, v₀, u₁, v₁)`, with
  `(30 : ℝ) ^ (s.re + 1)` in place of `(20 : ℝ) ^ (s.re + 1)`; the leading `10 ^ 7` is unchanged.
  Inner numerals: `1 / u ≤ 4 / sqrt P`, `1 / v ≤ 6 / sqrt P` (template `4`, `4`), still giving
  `|P'/P|, |L'| ≤ 10 * V / sqrt P`; `|L''| ≤ 30 * V ^ 2 / P` (template `20`);
  `‖E''‖ ≤ 803600 * V ^ 2 / P ≤ 10 ^ 6 * V ^ 2 / P`; `‖g''‖ ≤ 5 * 10 ^ 6 * ...` as before.
* New small conveniences without template counterpart (the template proves them inline in
  Siegel1): `qKernel_of_pos`, `qKernel_of_not_pos`, `qKernel_differentiable`, `norm_qKernel_le`,
  `qKernel_support_ratio`, and the numeric lemmas about `etaR`.
* The kernel is still supported in the open first quadrant. The contribution of elements of
  negative norm is obtained downstream by calling the lemmas with `(-v₀, -v₁)`.
-/

namespace ZS3Mitsui

open scoped BigOperators Classical ComplexConjugate
open Finset Complex Real Filter Topology Set MeasureTheory
open QGold5Mitsui (qStep qStepD1 qStepD2 qStep_of_le_zero qStep_of_one_le qStep_nonneg
  qStep_le_one abs_qStepD1_le abs_qStepD2_le hasDerivAt_qStep hasDerivAt_qStepD1
  qEta qEtaD1 qEtaD2 qEta_nonneg qEta_le_one qEta_eq_zero_of_le qEta_eq_zero_of_ge
  hasDerivAt_qEta hasDerivAt_qEtaD1 abs_qEtaD1_le abs_qEtaD2_le norm_second_diff_le)

noncomputable section

/-!
### Numeric facts about `etaR = 2 + sqrt 3`
-/

lemma one_le_log_etaR : 1 ≤ Real.log etaR := by
  have h1 : Real.exp 1 ≤ etaR := by
    have h := Real.exp_one_lt_d9
    linarith only [h, three_lt_etaR]
  have h2 := Real.log_le_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

lemma etaR_pow_five : etaR ^ 5 = 209 * etaR - 56 := by
  linear_combination (etaR ^ 3 + 4 * etaR ^ 2 + 15 * etaR + 56) * etaR_sq

lemma etaR_rpow_half_le : etaR ^ ((1 / 2 : ℝ)) ≤ 2 := by
  have hx : 0 ≤ etaR ^ ((1 / 2 : ℝ)) := Real.rpow_nonneg etaR_pos.le _
  have hxx : etaR ^ ((1 / 2 : ℝ)) * etaR ^ ((1 / 2 : ℝ)) = etaR := by
    rw [← Real.rpow_add etaR_pos]; norm_num
  nlinarith only [hx, hxx, etaR_lt_four]

lemma etaR_rpow_five_halves_le : etaR ^ ((5 / 2 : ℝ)) ≤ 27 := by
  have hx : 0 ≤ etaR ^ ((5 / 2 : ℝ)) := Real.rpow_nonneg etaR_pos.le _
  have hxx : etaR ^ ((5 / 2 : ℝ)) * etaR ^ ((5 / 2 : ℝ)) = etaR ^ 5 := by
    rw [← Real.rpow_add etaR_pos, ← Real.rpow_natCast]; norm_num
  have h5 : etaR ^ 5 < 729 := by
    have h4 : etaR < 15 / 4 := by unfold etaR; linarith only [sqrt3_lt]
    rw [etaR_pow_five]; linarith only [h4]
  nlinarith only [hx, hxx, h5]

lemma half_le_etaR_rpow_neg_half : (1 / 2 : ℝ) ≤ etaR ^ (-(1 / 2) : ℝ) := by
  rw [Real.rpow_neg etaR_pos.le]
  have hpos : 0 < etaR ^ ((1 / 2 : ℝ)) := Real.rpow_pos_of_pos etaR_pos _
  have h := inv_anti₀ hpos etaR_rpow_half_le
  linarith only [h]

/-!
### The kernel `qKernel` and its support
-/

/-- Smooth kernel `ρ(uv) η(log(u/v) / (2 log etaR)) (uv)^{-s}` supported strictly inside the
first quadrant. -/
def qKernel (s : ℂ) (u v : ℝ) : ℂ :=
  if 0 < u ∧ 0 < v then
    ((qStep (u * v - 1) * qEta (Real.log (u / v) / (2 * Real.log etaR)) : ℝ) : ℂ) *
      ((u * v : ℝ) : ℂ) ^ (-s)
  else 0

lemma qKernel_of_pos {s : ℂ} {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    qKernel s u v =
      ((qStep (u * v - 1) * qEta (Real.log (u / v) / (2 * Real.log etaR)) : ℝ) : ℂ) *
        ((u * v : ℝ) : ℂ) ^ (-s) := by
  unfold qKernel; rw [ite_eq_left ⟨hu, hv⟩]

lemma qKernel_of_not_pos {s : ℂ} {u v : ℝ} (h : ¬ (0 < u ∧ 0 < v)) : qKernel s u v = 0 := by
  unfold qKernel; rw [ite_eq_right h]

lemma qKernel_differentiable (u v : ℝ) : Differentiable ℂ (fun s : ℂ => qKernel s u v) := by
  unfold qKernel
  split_ifs with hp
  · have hpos : 0 < u * v := mul_pos hp.1 hp.2
    exact (differentiable_const _).mul
      (differentiable_neg.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne')))
  · exact differentiable_const 0

/-- From the angular support `-(1/4) ≤ L ≤ 5/4` to bounds for the ratio `u / v`. -/
private lemma ratio_bounds_of_angle {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hlo : -(1 / 4 : ℝ) ≤ Real.log (u / v) / (2 * Real.log etaR))
    (hhi : Real.log (u / v) / (2 * Real.log etaR) ≤ 5 / 4) :
    etaR ^ (-(1 / 2) : ℝ) ≤ u / v ∧ u / v ≤ etaR ^ ((5 / 2 : ℝ)) ∧ v ≤ 2 * u ∧ u ≤ 27 * v := by
  have hlog : 0 < Real.log etaR := log_etaR_pos
  have hdiv_lo : etaR ^ (-(1 / 2) : ℝ) ≤ u / v := by
    have h1 : (-(1 / 2) : ℝ) * Real.log etaR ≤ Real.log (u / v) := by
      have := (le_div_iff₀ (by positivity : 0 < 2 * Real.log etaR)).mp hlo
      linarith only [this]
    rw [← Real.log_rpow etaR_pos] at h1
    exact (Real.log_le_log_iff (Real.rpow_pos_of_pos etaR_pos _) (div_pos hu hv)).mp h1
  have hdiv_hi : u / v ≤ etaR ^ ((5 / 2 : ℝ)) := by
    have h1 : Real.log (u / v) ≤ (5 / 2 : ℝ) * Real.log etaR := by
      have := (div_le_iff₀ (by positivity : 0 < 2 * Real.log etaR)).mp hhi
      linarith only [this]
    rw [← Real.log_rpow etaR_pos] at h1
    exact (Real.log_le_log_iff (div_pos hu hv) (Real.rpow_pos_of_pos etaR_pos _)).mp h1
  refine ⟨hdiv_lo, hdiv_hi, ?_, ?_⟩
  · have h1 := (le_div_iff₀ hv).mp (half_le_etaR_rpow_neg_half.trans hdiv_lo)
    linarith only [h1]
  · exact (div_le_iff₀ hv).mp (hdiv_hi.trans etaR_rpow_five_halves_le)

private lemma qKernel_small_dichotomy {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hsmall : u < 1 / 6 ∨ v < 1 / 6) :
    (u * v - 1 ≤ 0) ∨
      (Real.log (u / v) / (2 * Real.log etaR) ≤ -(1 / 4 : ℝ)) ∨
      ((5 / 4 : ℝ) ≤ Real.log (u / v) / (2 * Real.log etaR)) := by
  by_cases huv : u * v ≤ 1
  · left; linarith only [huv]
  · right
    have huv' : 1 < u * v := lt_of_not_ge huv
    have hlog : 0 < Real.log etaR := log_etaR_pos
    rcases hsmall with hu6 | hv6
    · left
      have hv6' : 6 < v := by nlinarith only [hu, hv, huv', hu6]
      have hdiv : u / v < etaR ^ (-(1 / 2) : ℝ) := by
        calc u / v < (1 / 6 : ℝ) / 6 := by
              have h1 : u / v < (1 / 6 : ℝ) / v := div_lt_div_of_pos_right hu6 hv
              have h2 : (1 / 6 : ℝ) / v < (1 / 6 : ℝ) / 6 :=
                div_lt_div_of_pos_left (by norm_num) (by norm_num) hv6'
              exact h1.trans h2
          _ ≤ 1 / 2 := by norm_num
          _ ≤ etaR ^ (-(1 / 2) : ℝ) := half_le_etaR_rpow_neg_half
      rw [div_le_iff₀ (by positivity)]
      have hl := Real.log_lt_log (div_pos hu hv) hdiv
      rw [Real.log_rpow etaR_pos] at hl
      linarith only [hl]
    · right
      have hu6' : 6 < u := by nlinarith only [hu, hv, huv', hv6]
      have hdiv : etaR ^ ((5 / 2 : ℝ)) < u / v := by
        calc etaR ^ ((5 / 2 : ℝ)) ≤ 27 := etaR_rpow_five_halves_le
          _ < (6 : ℝ) / (1 / 6) := by norm_num
          _ < u / v := by
              have h1 : (6 : ℝ) / (1 / 6) < (6 : ℝ) / v :=
                div_lt_div_of_pos_left (by norm_num) hv hv6
              have h2 : (6 : ℝ) / v < u / v := div_lt_div_of_pos_right hu6' hv
              exact h1.trans h2
      rw [le_div_iff₀ (by positivity)]
      have hl := Real.log_lt_log (Real.rpow_pos_of_pos etaR_pos _) hdiv
      rw [Real.log_rpow etaR_pos] at hl
      linarith only [hl]

lemma qKernel_eq_zero_of_small {s : ℂ} {u v : ℝ} (h : u < 1 / 6 ∨ v < 1 / 6) :
    qKernel s u v = 0 := by
  unfold qKernel
  split_ifs with hp
  · rcases qKernel_small_dichotomy hp.1 hp.2 h with h1 | h2 | h3
    · rw [qStep_of_le_zero h1, zero_mul, Complex.ofReal_zero, zero_mul]
    · rw [qEta_eq_zero_of_le h2, mul_zero, Complex.ofReal_zero, zero_mul]
    · rw [qEta_eq_zero_of_ge h3, mul_zero, Complex.ofReal_zero, zero_mul]
  · rfl

lemma qKernel_support_bounds {s : ℂ} {u v : ℝ} (hne : qKernel s u v ≠ 0) :
    0 < u ∧ 0 < v ∧ 1 ≤ u * v ∧ 1 / 6 ≤ u ∧ 1 / 6 ≤ v ∧
      etaR ^ (-(1 / 2) : ℝ) ≤ u / v ∧ u / v ≤ etaR ^ ((5 / 2 : ℝ)) ∧
      1 + u ^ 2 + v ^ 2 ≤ 30 * (u * v) := by
  have hu6 : 1 / 6 ≤ u := by
    by_contra h; exact hne (qKernel_eq_zero_of_small (Or.inl (lt_of_not_ge h)))
  have hv6 : 1 / 6 ≤ v := by
    by_contra h; exact hne (qKernel_eq_zero_of_small (Or.inr (lt_of_not_ge h)))
  have hu : 0 < u := by linarith only [hu6]
  have hv : 0 < v := by linarith only [hv6]
  have huv : 1 ≤ u * v := by
    by_contra h; apply hne; unfold qKernel
    rw [ite_eq_left ⟨hu, hv⟩, qStep_of_le_zero (by linarith only [h]), zero_mul,
      Complex.ofReal_zero, zero_mul]
  have hth_lo : -(1 / 4 : ℝ) ≤ Real.log (u / v) / (2 * Real.log etaR) := by
    by_contra h; apply hne; unfold qKernel
    rw [ite_eq_left ⟨hu, hv⟩, qEta_eq_zero_of_le (le_of_not_ge h), mul_zero,
      Complex.ofReal_zero, zero_mul]
  have hth_hi : Real.log (u / v) / (2 * Real.log etaR) ≤ 5 / 4 := by
    by_contra h; apply hne; unfold qKernel
    rw [ite_eq_left ⟨hu, hv⟩, qEta_eq_zero_of_ge (le_of_not_ge h), mul_zero,
      Complex.ofReal_zero, zero_mul]
  obtain ⟨hdiv_lo, hdiv_hi, h2u, h27v⟩ := ratio_bounds_of_angle hu hv hth_lo hth_hi
  have hu2_le : u ^ 2 ≤ 27 * (u * v) := by nlinarith only [h27v, hu]
  have hv2_le : v ^ 2 ≤ 2 * (u * v) := by nlinarith only [h2u, hv]
  exact ⟨hu, hv, huv, hu6, hv6, hdiv_lo, hdiv_hi, by linarith only [huv, hu2_le, hv2_le]⟩

lemma qKernel_support_ratio {s : ℂ} {u v : ℝ} (hne : qKernel s u v ≠ 0) :
    v ≤ 2 * u ∧ u ≤ 27 * v := by
  obtain ⟨hu, hv, _, _, _, hlo, hhi, _⟩ := qKernel_support_bounds hne
  refine ⟨?_, ?_⟩
  · have h1 := (le_div_iff₀ hv).mp (half_le_etaR_rpow_neg_half.trans hlo)
    linarith only [h1]
  · exact (div_le_iff₀ hv).mp (hhi.trans etaR_rpow_five_halves_le)

lemma norm_qKernel_le {s : ℂ} {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ‖qKernel s u v‖ ≤ (u * v) ^ (-s.re) := by
  unfold qKernel
  rw [ite_eq_left ⟨hu, hv⟩, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (qStep_nonneg _) (qEta_nonneg _)),
    Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hu hv), Complex.neg_re]
  have h1 : qStep (u * v - 1) * qEta (Real.log (u / v) / (2 * Real.log etaR)) ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul (qStep_le_one _) (qEta_le_one _) (qEta_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact mul_le_of_le_one_left (Real.rpow_nonneg (mul_pos hu hv).le _) h1

/-!
### Directional second-difference bound
-/

set_option maxHeartbeats 800000 in
/-- Second-order directional difference bound for `qKernel` along any line `(u₀ + t u₁, v₀ + t v₁)`. -/
lemma qKernel_line_second_diff {s : ℂ} (hs : 0 < s.re) (u₀ v₀ u₁ v₁ α : ℝ) :
    let g : ℝ → ℂ := fun t => qKernel s (u₀ + t * u₁) (v₀ + t * v₁)
    ∃ C : ℝ, 0 ≤ C ∧ C = 10 ^ 7 * (1 + ‖s‖ + ‖s‖ ^ 2) * (30 : ℝ) ^ (s.re + 1) * (u₁ ^ 2 + v₁ ^ 2) ∧
      ∀ M : ℝ, (∀ t, min 0 (min 1 α) ≤ t → t ≤ max 0 (max 1 α) →
        (1 + (u₀ + t * u₁) ^ 2 + (v₀ + t * v₁) ^ 2) ^ (-s.re - 1) ≤ M) →
      ‖g α - g 0 - (α : ℂ) * (g 1 - g 0)‖ ≤ |α| * (|α| + 1) * C * M := by
  intro g
  set C : ℝ := 10 ^ 7 * (1 + ‖s‖ + ‖s‖ ^ 2) * (30 : ℝ) ^ (s.re + 1) * (u₁ ^ 2 + v₁ ^ 2)
  refine ⟨C, by dsimp [C]; positivity, rfl, fun M hM => ?_⟩
  have hlogeta : 0 < Real.log etaR := log_etaR_pos
  have hden : 1 ≤ 2 * Real.log etaR := by linarith only [one_le_log_etaR]
  let u : ℝ → ℝ := fun t => u₀ + t * u₁
  let v : ℝ → ℝ := fun t => v₀ + t * v₁
  have hcu : Continuous u := continuous_const.add (continuous_id.mul continuous_const)
  have hcv : Continuous v := continuous_const.add (continuous_id.mul continuous_const)
  let P : ℝ → ℝ := fun t => u t * v t
  let P1 : ℝ → ℝ := fun t => u₁ * v t + u t * v₁
  let P2 : ℝ := 2 * u₁ * v₁
  let L : ℝ → ℝ := fun t => Real.log (u t / v t) / (2 * Real.log etaR)
  let L1 : ℝ → ℝ := fun t => (u₁ / u t - v₁ / v t) / (2 * Real.log etaR)
  let L2 : ℝ → ℝ := fun t => (-(u₁ ^ 2 / u t ^ 2) + v₁ ^ 2 / v t ^ 2) / (2 * Real.log etaR)
  let R : ℝ → ℂ := fun t => ((qStep (P t - 1) : ℝ) : ℂ)
  let R1 : ℝ → ℂ := fun t => ((qStepD1 (P t - 1) * P1 t : ℝ) : ℂ)
  let R2 : ℝ → ℂ := fun t => ((qStepD2 (P t - 1) * P1 t ^ 2 + qStepD1 (P t - 1) * P2 : ℝ) : ℂ)
  let E : ℝ → ℂ := fun t => ((qEta (L t) : ℝ) : ℂ)
  let E1 : ℝ → ℂ := fun t => ((qEtaD1 (L t) * L1 t : ℝ) : ℂ)
  let E2 : ℝ → ℂ := fun t => ((qEtaD2 (L t) * L1 t ^ 2 + qEtaD1 (L t) * L2 t : ℝ) : ℂ)
  let W : ℝ → ℂ := fun t => ((P t : ℝ) : ℂ) ^ (-s)
  let W1 : ℝ → ℂ := fun t => (-s) * ((P1 t / P t : ℝ) : ℂ) * W t
  let W2 : ℝ → ℂ := fun t =>
    ((-s) * ((P2 / P t - P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ) +
      (-s) ^ 2 * ((P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ)) * W t
  let g' : ℝ → ℂ := fun t =>
    if 0 < u t ∧ 0 < v t then R1 t * E t * W t + R t * E1 t * W t + R t * E t * W1 t else 0
  let g'' : ℝ → ℂ := fun t =>
    if 0 < u t ∧ 0 < v t then
      R2 t * E t * W t + R t * E2 t * W t + R t * E t * W2 t +
      2 * (R1 t * E1 t * W t + R1 t * E t * W1 t + R t * E1 t * W1 t)
    else 0
  -- Helper: vanishing of R/R1/R2 or E/E1/E2 outside support
  have hR_zero : ∀ t, P t - 1 ≤ 0 → R t = 0 ∧ R1 t = 0 ∧ R2 t = 0 := fun t hP0 => by
    have h1 : qStep (P t - 1) = 0 := qStep_of_le_zero hP0
    have h2 : qStepD1 (P t - 1) = 0 := by unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.1, hP0]
    have h3 : qStepD2 (P t - 1) = 0 := by unfold qStepD2; rw [ite_eq_right]; intro h; linarith only [h.1, hP0]
    exact ⟨by dsimp [R]; rw [h1]; simp, by dsimp [R1]; rw [h2]; simp, by dsimp [R2]; rw [h2, h3]; simp⟩
  have hE_zero_lo : ∀ t, L t ≤ -(1 / 4 : ℝ) → E t = 0 ∧ E1 t = 0 ∧ E2 t = 0 := fun t hL1 => by
    have h0 : qStep (2 * L t + 1 / 2) = 0 := qStep_of_le_zero (by linarith only [hL1])
    have h1 : qStepD1 (2 * L t + 1 / 2) = 0 := by
      unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.1, hL1]
    have h2 : qStepD2 (2 * L t + 1 / 2) = 0 := by
      unfold qStepD2; rw [ite_eq_right]; intro h; linarith only [h.1, hL1]
    exact ⟨by dsimp [E, qEta]; rw [h0]; simp,
      by dsimp [E1, qEtaD1]; rw [h0, h1]; simp,
      by dsimp [E2, qEtaD1, qEtaD2]; rw [h0, h1, h2]; simp⟩
  have hE_zero_hi : ∀ t, (5 / 4 : ℝ) ≤ L t → E t = 0 ∧ E1 t = 0 ∧ E2 t = 0 := fun t hL2 => by
    have h0 : qStep (2 * L t - 3 / 2) = 1 := qStep_of_one_le (by linarith only [hL2])
    have h1 : qStepD1 (2 * L t - 3 / 2) = 0 := by
      unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.2, hL2]
    have h2 : qStepD2 (2 * L t - 3 / 2) = 0 := by
      unfold qStepD2; rw [ite_eq_right]; intro h; linarith only [h.2, hL2]
    exact ⟨by dsimp [E, qEta]; rw [h0]; simp,
      by dsimp [E1, qEtaD1]; rw [h0, h1]; simp,
      by dsimp [E2, qEtaD1, qEtaD2]; rw [h0, h1, h2]; simp⟩
  have hvanish : ∀ t : ℝ, u t < 1 / 6 ∨ v t < 1 / 6 → g t = 0 ∧ g' t = 0 ∧ g'' t = 0 := by
    intro t hsmall
    refine ⟨qKernel_eq_zero_of_small hsmall, ?_, ?_⟩
    · dsimp only [g']; split_ifs with hp
      · rcases qKernel_small_dichotomy hp.1 hp.2 hsmall with h1 | h2 | h3
        · obtain ⟨r0, r1, _⟩ := hR_zero t h1; simp [r0, r1]
        · obtain ⟨e0, e1, _⟩ := hE_zero_lo t h2; simp [e0, e1]
        · obtain ⟨e0, e1, _⟩ := hE_zero_hi t h3; simp [e0, e1]
      · rfl
    · dsimp only [g'']; split_ifs with hp
      · rcases qKernel_small_dichotomy hp.1 hp.2 hsmall with h1 | h2 | h3
        · obtain ⟨r0, r1, r2⟩ := hR_zero t h1; simp [r0, r1, r2]
        · obtain ⟨e0, e1, e2⟩ := hE_zero_lo t h2; simp [e0, e1, e2]
        · obtain ⟨e0, e1, e2⟩ := hE_zero_hi t h3; simp [e0, e1, e2]
      · rfl
  -- Derivatives on the open set {0 < u t ∧ 0 < v t}
  have hderiv_pos : ∀ t : ℝ, 0 < u t ∧ 0 < v t →
      HasDerivAt (fun x => R x * E x * W x) (R1 t * E t * W t + R t * E1 t * W t + R t * E t * W1 t) t ∧
      HasDerivAt (fun x => R1 x * E x * W x + R x * E1 x * W x + R x * E x * W1 x)
        (R2 t * E t * W t + R t * E2 t * W t + R t * E t * W2 t +
          2 * (R1 t * E1 t * W t + R1 t * E t * W1 t + R t * E1 t * W1 t)) t := by
    intro t ⟨hu, hv⟩
    have hdu : HasDerivAt u u₁ t := by
      have h := (hasDerivAt_const t u₀).fun_add ((hasDerivAt_id t).mul_const u₁)
      simpa [u] using h
    have hdv : HasDerivAt v v₁ t := by
      have h := (hasDerivAt_const t v₀).fun_add ((hasDerivAt_id t).mul_const v₁)
      simpa [v] using h
    have hdP : HasDerivAt P (P1 t) t := by
      have h := hdu.fun_mul hdv
      change HasDerivAt P _ t at h
      exact h
    have hdP1 : HasDerivAt P1 P2 t := by
      have h := (hdv.const_mul u₁).fun_add (hdu.mul_const v₁)
      change HasDerivAt P1 _ t at h
      convert h using 1; dsimp [P2]; ring
    have hPpos : 0 < P t := mul_pos hu hv
    have hdR : HasDerivAt R (R1 t) t := by
      have h := ((hasDerivAt_qStep (P t - 1)).comp t (hdP.sub_const 1)).ofReal_comp
      simpa [R, R1] using h
    have hdR1 : HasDerivAt R1 (R2 t) t := by
      have h1 : HasDerivAt (fun x => qStepD1 (P x - 1)) (qStepD2 (P t - 1) * P1 t) t := by
        simpa only [Function.comp_def] using (hasDerivAt_qStepD1 (P t - 1)).comp t (hdP.sub_const 1)
      have h := (h1.fun_mul hdP1).ofReal_comp
      convert h using 1; dsimp only [R2]; push_cast; ring
    have hdL : HasDerivAt L (L1 t) t := by
      have hlu : HasDerivAt (fun x => Real.log (u x)) (u₁ / u t) t := hdu.log hu.ne'
      have hlv : HasDerivAt (fun x => Real.log (v x)) (v₁ / v t) t := hdv.log hv.ne'
      have hev : (fun x => Real.log (u x / v x)) =ᶠ[𝓝 t] fun x => Real.log (u x) - Real.log (v x) := by
        have hopen : IsOpen {x : ℝ | 0 < u x ∧ 0 < v x} :=
          (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) hcu).inter
            (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) hcv)
        filter_upwards [hopen.mem_nhds ⟨hu, hv⟩] with x ⟨hux, hvx⟩
        exact Real.log_div hux.ne' hvx.ne'
      exact ((hlu.fun_sub hlv).congr_of_eventuallyEq hev).div_const (2 * Real.log etaR)
    have hdL1 : HasDerivAt L1 (L2 t) t := by
      have h1 : HasDerivAt (fun x => u₁ / u x) (-(u₁ ^ 2 / u t ^ 2)) t := by
        convert (hasDerivAt_const t u₁).fun_div hdu hu.ne' using 1; ring
      have h2 : HasDerivAt (fun x => v₁ / v x) (-(v₁ ^ 2 / v t ^ 2)) t := by
        convert (hasDerivAt_const t v₁).fun_div hdv hv.ne' using 1; ring
      convert (h1.fun_sub h2).div_const (2 * Real.log etaR) using 1
      dsimp [L2]; ring
    have hdE : HasDerivAt E (E1 t) t := by
      have h := ((hasDerivAt_qEta (L t)).comp t hdL).ofReal_comp
      simpa [E, E1] using h
    have hdE1 : HasDerivAt E1 (E2 t) t := by
      have h1 : HasDerivAt (fun x => qEtaD1 (L x)) (qEtaD2 (L t) * L1 t) t := by
        simpa only [Function.comp_def] using (hasDerivAt_qEtaD1 (L t)).comp t hdL
      have h := (h1.fun_mul hdL1).ofReal_comp
      convert h using 1; dsimp only [E2]; push_cast; ring
    have hdW : HasDerivAt W (W1 t) t := by
      have hlogP : HasDerivAt (fun x => Real.log (P x)) (P1 t / P t) t := hdP.log hPpos.ne'
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp (((Real.log (P x) : ℝ) : ℂ) * (-s)))
          (Complex.exp (((Real.log (P t) : ℝ) : ℂ) * (-s)) * (((P1 t / P t : ℝ) : ℂ) * (-s))) t :=
        (hlogP.ofReal_comp.mul_const (-s)).cexp
      have hev : W =ᶠ[𝓝 t] fun x : ℝ => Complex.exp (((Real.log (P x) : ℝ) : ℂ) * (-s)) := by
        have hopen : IsOpen {x : ℝ | 0 < P x} :=
          isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) (hcu.mul hcv)
        filter_upwards [hopen.mem_nhds hPpos] with x hx
        dsimp only [W]
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le]
      have hW_eq : Complex.exp (((Real.log (P t) : ℝ) : ℂ) * (-s)) = W t := by
        dsimp only [W]
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hPpos.ne'), Complex.ofReal_log hPpos.le]
      have h2 := hexp.congr_of_eventuallyEq hev
      convert h2 using 1
      rw [hW_eq]; dsimp only [W1]; ring
    have hdW1 : HasDerivAt W1 (W2 t) t := by
      have hquot : HasDerivAt (fun x : ℝ => ((P1 x / P x : ℝ) : ℂ))
          (((P2 / P t - P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ)) t := by
        have hq := hdP1.fun_div hdP hPpos.ne'
        convert hq.ofReal_comp using 1
        congr 1; field_simp [hPpos.ne']
      have hmul := (hquot.const_mul (-s)).fun_mul hdW
      convert hmul using 1
      dsimp [W2, W1]
      push_cast; ring
    constructor
    · convert (hdR.fun_mul hdE).fun_mul hdW using 1; ring
    · have h1 := (hdR1.fun_mul hdE).fun_mul hdW
      have h2 := (hdR.fun_mul hdE1).fun_mul hdW
      have h3 := (hdR.fun_mul hdE).fun_mul hdW1
      convert (h1.fun_add h2).fun_add h3 using 1; ring
  have hd1 : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    by_cases hpos : 0 < u t ∧ 0 < v t
    · have hopen : IsOpen {x : ℝ | 0 < u x ∧ 0 < v x} :=
        (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) hcu).inter
          (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) hcv)
      have hev : g =ᶠ[𝓝 t] fun x => R x * E x * W x := by
        filter_upwards [hopen.mem_nhds hpos] with x hx
        dsimp only [g, qKernel, R, E, W]
        rw [ite_eq_left hx, Complex.ofReal_mul]
      have hg' : g' t = R1 t * E t * W t + R t * E1 t * W t + R t * E t * W1 t := by
        dsimp only [g']; rw [ite_eq_left hpos]
      rw [hg']
      exact (hderiv_pos t hpos).1.congr_of_eventuallyEq hev
    · have hsmall : u t < 1 / 6 ∨ v t < 1 / 6 := by
        rcases not_and_or.mp hpos with h1 | h2
        · left; linarith only [le_of_not_gt h1]
        · right; linarith only [le_of_not_gt h2]
      have hopen : IsOpen {x : ℝ | u x < 1 / 6 ∨ v x < 1 / 6} :=
        (isOpen_lt hcu continuous_const).union (isOpen_lt hcv continuous_const)
      have hev : g =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hsmall] with x hx
        exact (hvanish x hx).1
      rw [(hvanish t hsmall).2.1]
      exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev
  have hd2 : ∀ t, HasDerivAt g' (g'' t) t := by
    intro t
    by_cases hpos : 0 < u t ∧ 0 < v t
    · have hopen : IsOpen {x : ℝ | 0 < u x ∧ 0 < v x} :=
        (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) hcu).inter
          (isOpen_lt (continuous_const : Continuous fun _ : ℝ => (0 : ℝ)) hcv)
      have hev : g' =ᶠ[𝓝 t] fun x => R1 x * E x * W x + R x * E1 x * W x + R x * E x * W1 x := by
        filter_upwards [hopen.mem_nhds hpos] with x hx
        dsimp only [g']; rw [ite_eq_left hx]
      have hg'' : g'' t = R2 t * E t * W t + R t * E2 t * W t + R t * E t * W2 t +
          2 * (R1 t * E1 t * W t + R1 t * E t * W1 t + R t * E1 t * W1 t) := by
        dsimp only [g'']; rw [ite_eq_left hpos]
      rw [hg'']
      exact (hderiv_pos t hpos).2.congr_of_eventuallyEq hev
    · have hsmall : u t < 1 / 6 ∨ v t < 1 / 6 := by
        rcases not_and_or.mp hpos with h1 | h2
        · left; linarith only [le_of_not_gt h1]
        · right; linarith only [le_of_not_gt h2]
      have hopen : IsOpen {x : ℝ | u x < 1 / 6 ∨ v x < 1 / 6} :=
        (isOpen_lt hcu continuous_const).union (isOpen_lt hcv continuous_const)
      have hev : g' =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hsmall] with x hx
        exact (hvanish x hx).2.1
      rw [(hvanish t hsmall).2.2]
      exact (hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hev
  have hc1 : Continuous g' := continuous_iff_continuousAt.mpr fun t => (hd2 t).continuousAt
  have hg''_bnd : ∀ t : ℝ, ‖g'' t‖ ≤ C * (1 + u t ^ 2 + v t ^ 2) ^ (-s.re - 1) := by
    intro t
    by_cases hgt : g'' t = 0
    · rw [hgt, norm_zero]; exact mul_nonneg (by dsimp [C]; positivity) (Real.rpow_nonneg (by positivity) _)
    have hpos : 0 < u t ∧ 0 < v t := by
      by_contra h; apply hgt; dsimp only [g'']; rw [ite_eq_right h]
    have hP1_ge : 1 ≤ P t := by
      by_contra h; apply hgt; dsimp only [g'']; rw [ite_eq_left hpos]
      obtain ⟨r0, r1, r2⟩ := hR_zero t (by linarith only [h]); simp [r0, r1, r2]
    have hL_lo : -(1 / 4 : ℝ) ≤ L t := by
      by_contra h; apply hgt; dsimp only [g'']; rw [ite_eq_left hpos]
      obtain ⟨e0, e1, e2⟩ := hE_zero_lo t (le_of_not_ge h); simp [e0, e1, e2]
    have hL_hi : L t ≤ 5 / 4 := by
      by_contra h; apply hgt; dsimp only [g'']; rw [ite_eq_left hpos]
      obtain ⟨e0, e1, e2⟩ := hE_zero_hi t (le_of_not_ge h); simp [e0, e1, e2]
    set Q : ℝ := 1 + u t ^ 2 + v t ^ 2
    have hQpos : 0 < Q := by dsimp [Q]; positivity
    have hPpos : 0 < P t := mul_pos hpos.1 hpos.2
    obtain ⟨_, _, h2u, h27v⟩ := ratio_bounds_of_angle hpos.1 hpos.2 hL_lo hL_hi
    have hQ_le_30P : Q ≤ 30 * P t := by
      have hu2 : u t ^ 2 ≤ 27 * P t := by dsimp [P]; nlinarith only [h27v, hpos.1]
      have hv2 : v t ^ 2 ≤ 2 * P t := by dsimp [P]; nlinarith only [h2u, hpos.2]
      dsimp [Q]; linarith only [hP1_ge, hu2, hv2]
    have hu_sq_ge : P t / 2 ≤ u t ^ 2 := by
      dsimp [P]; nlinarith only [h2u, hpos.1]
    have hv_sq_ge : P t / 27 ≤ v t ^ 2 := by
      dsimp [P]; nlinarith only [h27v, hpos.2]
    set V : ℝ := Real.sqrt (u₁ ^ 2 + v₁ ^ 2)
    have hV_nn : 0 ≤ V := Real.sqrt_nonneg _
    have hV2 : V ^ 2 = u₁ ^ 2 + v₁ ^ 2 := Real.sq_sqrt (by positivity)
    have hu1_le : |u₁| ≤ V := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg v₁])
    have hv1_le : |v₁| ≤ V := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg u₁])
    have hW_norm : ‖W t‖ ≤ (30 : ℝ) ^ s.re * Q ^ (-s.re) := by
      dsimp [W]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hPpos, Complex.neg_re]
      have h1 : Q / 30 ≤ P t := by linarith only [hQ_le_30P]
      calc P t ^ (-s.re) ≤ (Q / 30) ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith only [hs])
        _ = (30 : ℝ) ^ s.re * Q ^ (-s.re) := by
            rw [div_eq_mul_inv, Real.mul_rpow hQpos.le (by positivity),
              Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 30), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 30),
              inv_inv, mul_comm]
    have hR_norm : ‖R t‖ ≤ 1 := by
      dsimp [R]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (qStep_nonneg _)]
      exact qStep_le_one _
    have hE_norm : ‖E t‖ ≤ 1 := by
      dsimp [E]; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (qEta_nonneg _)]
      exact qEta_le_one _
    have hu_inv : 1 / u t ≤ 4 / Real.sqrt (P t) := by
      rw [div_le_div_iff₀ hpos.1 (Real.sqrt_pos.mpr hPpos), one_mul]
      have hsq : Real.sqrt (P t) ^ 2 ≤ (4 * u t) ^ 2 := by
        rw [Real.sq_sqrt hPpos.le]; nlinarith only [hu_sq_ge]
      nlinarith only [hsq, Real.sqrt_nonneg (P t), hpos.1]
    have hv_inv : 1 / v t ≤ 6 / Real.sqrt (P t) := by
      rw [div_le_div_iff₀ hpos.2 (Real.sqrt_pos.mpr hPpos), one_mul]
      have hsq : Real.sqrt (P t) ^ 2 ≤ (6 * v t) ^ 2 := by
        rw [Real.sq_sqrt hPpos.le]; nlinarith only [hv_sq_ge, sq_nonneg (v t)]
      nlinarith only [hsq, Real.sqrt_nonneg (P t), hpos.2]
    have hu_pos : 0 < u t := hpos.1
    have hv_pos : 0 < v t := hpos.2
    have hP1_div_P : |P1 t / P t| ≤ 10 * V / Real.sqrt (P t) := by
      have h1 : P1 t / P t = u₁ / u t + v₁ / v t := by dsimp [P1, P]; field_simp [hu_pos.ne', hv_pos.ne']
      rw [h1]
      calc |u₁ / u t + v₁ / v t|
          ≤ |u₁ / u t| + |v₁ / v t| := abs_add_le _ _
        _ = |u₁| * (1 / u t) + |v₁| * (1 / v t) := by
            rw [abs_div, abs_div, abs_of_pos hu_pos, abs_of_pos hv_pos]; ring
        _ ≤ V * (4 / Real.sqrt (P t)) + V * (6 / Real.sqrt (P t)) :=
            (add_le_add (mul_le_mul hu1_le hu_inv (by positivity) hV_nn)
              (mul_le_mul hv1_le hv_inv (by positivity) hV_nn))
        _ ≤ 10 * V / Real.sqrt (P t) := by
            have : 0 ≤ V / Real.sqrt (P t) := by positivity
            linarith only [this, show V * (4 / Real.sqrt (P t)) + V * (6 / Real.sqrt (P t)) =
              10 * (V / Real.sqrt (P t)) by ring, show 10 * V / Real.sqrt (P t) = 10 * (V / Real.sqrt (P t)) by ring]
    have hP2_div_P : |P2 / P t| ≤ V ^ 2 / P t := by
      dsimp [P2]; rw [abs_div, abs_of_pos hPpos]
      refine div_le_div_of_nonneg_right ?_ hPpos.le
      rw [hV2]
      have h1 : |2 * u₁ * v₁| = 2 * |u₁| * |v₁| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [h1]; nlinarith only [sq_nonneg (|u₁| - |v₁|), sq_abs u₁, sq_abs v₁]
    have hR1_norm : ‖R1 t‖ ≤ 600 * V / Real.sqrt (P t) := by
      dsimp [R1]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      by_cases hP2 : P t < 2
      · have hP1_le : |P1 t| ≤ 20 * V / Real.sqrt (P t) := by
          have : |P1 t| = P t * |P1 t / P t| := by rw [abs_div, abs_of_pos hPpos]; field_simp [hPpos.ne']
          rw [this]
          calc P t * |P1 t / P t| ≤ 2 * (10 * V / Real.sqrt (P t)) :=
                mul_le_mul hP2.le hP1_div_P (abs_nonneg _) (by norm_num)
            _ = 20 * V / Real.sqrt (P t) := by ring
        calc |qStepD1 (P t - 1)| * |P1 t| ≤ 30 * (20 * V / Real.sqrt (P t)) :=
              mul_le_mul (abs_qStepD1_le _) hP1_le (abs_nonneg _) (by norm_num)
          _ = 600 * V / Real.sqrt (P t) := by ring
      · have h0 : qStepD1 (P t - 1) = 0 := by
          unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.2, hP2]
        rw [h0, abs_zero, zero_mul]; positivity
    have hR2_norm : ‖R2 t‖ ≤ 30000 * V ^ 2 / P t := by
      dsimp [R2]; rw [Complex.norm_real, Real.norm_eq_abs]
      by_cases hP2 : P t < 2
      · have hP1_le : |P1 t| ≤ 20 * V / Real.sqrt (P t) := by
          have : |P1 t| = P t * |P1 t / P t| := by rw [abs_div, abs_of_pos hPpos]; field_simp [hPpos.ne']
          rw [this]
          calc P t * |P1 t / P t| ≤ 2 * (10 * V / Real.sqrt (P t)) :=
                mul_le_mul hP2.le hP1_div_P (abs_nonneg _) (by norm_num)
            _ = 20 * V / Real.sqrt (P t) := by ring
        have hP1sq : P1 t ^ 2 ≤ 400 * V ^ 2 / P t := by
          have h1 := pow_le_pow_left₀ (abs_nonneg _) hP1_le 2
          rw [sq_abs, div_pow, mul_pow, Real.sq_sqrt hPpos.le] at h1
          linarith only [h1, show (20 : ℝ) ^ 2 * V ^ 2 / P t = 400 * V ^ 2 / P t by ring]
        have hP2_le : |P2| ≤ 2 * V ^ 2 / P t := by
          have : |P2| = P t * |P2 / P t| := by rw [abs_div, abs_of_pos hPpos]; field_simp [hPpos.ne']
          rw [this]
          calc P t * |P2 / P t| ≤ 2 * (V ^ 2 / P t) :=
                mul_le_mul hP2.le hP2_div_P (abs_nonneg _) (by norm_num)
            _ = 2 * V ^ 2 / P t := by ring
        calc |qStepD2 (P t - 1) * P1 t ^ 2 + qStepD1 (P t - 1) * P2|
            ≤ |qStepD2 (P t - 1) * P1 t ^ 2| + |qStepD1 (P t - 1) * P2| := abs_add_le _ _
          _ = |qStepD2 (P t - 1)| * P1 t ^ 2 + |qStepD1 (P t - 1)| * |P2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (P1 t))]
          _ ≤ 60 * (400 * V ^ 2 / P t) + 30 * (2 * V ^ 2 / P t) :=
              (add_le_add (mul_le_mul (abs_qStepD2_le _) hP1sq (sq_nonneg _) (by norm_num))
                (mul_le_mul (abs_qStepD1_le _) hP2_le (abs_nonneg _) (by norm_num)))
          _ ≤ 30000 * V ^ 2 / P t := by
              have : 0 ≤ V ^ 2 / P t := by positivity
              linarith only [this, show 60 * (400 * V ^ 2 / P t) + 30 * (2 * V ^ 2 / P t) =
                24060 * (V ^ 2 / P t) by ring, show 30000 * V ^ 2 / P t = 30000 * (V ^ 2 / P t) by ring]
      · have h1 : qStepD1 (P t - 1) = 0 := by unfold qStepD1; rw [ite_eq_right]; intro h; linarith only [h.2, hP2]
        have h2 : qStepD2 (P t - 1) = 0 := by unfold qStepD2; rw [ite_eq_right]; intro h; linarith only [h.2, hP2]
        rw [h1, h2]; simp; positivity
    have hL1_le : |L1 t| ≤ 10 * V / Real.sqrt (P t) := by
      dsimp [L1]; rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.log etaR)]
      refine (div_le_self (abs_nonneg _) hden).trans ?_
      calc |u₁ / u t - v₁ / v t|
          ≤ |u₁ / u t| + |v₁ / v t| := abs_sub _ _
        _ = |u₁| * (1 / u t) + |v₁| * (1 / v t) := by
            rw [abs_div, abs_div, abs_of_pos hpos.1, abs_of_pos hpos.2]; ring
        _ ≤ V * (4 / Real.sqrt (P t)) + V * (6 / Real.sqrt (P t)) :=
            (add_le_add (mul_le_mul hu1_le hu_inv (by positivity) hV_nn)
              (mul_le_mul hv1_le hv_inv (by positivity) hV_nn))
        _ ≤ 10 * V / Real.sqrt (P t) := by
            have : 0 ≤ V / Real.sqrt (P t) := by positivity
            linarith only [this, show V * (4 / Real.sqrt (P t)) + V * (6 / Real.sqrt (P t)) =
              10 * (V / Real.sqrt (P t)) by ring, show 10 * V / Real.sqrt (P t) = 10 * (V / Real.sqrt (P t)) by ring]
    have hL2_le : |L2 t| ≤ 30 * V ^ 2 / P t := by
      dsimp [L2]; rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.log etaR)]
      refine (div_le_self (abs_nonneg _) hden).trans ?_
      have h1 : u₁ ^ 2 / u t ^ 2 ≤ 2 * V ^ 2 / P t := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hpos.1) hPpos]
        have h1a : u₁ ^ 2 ≤ V ^ 2 := by rw [hV2]; linarith only [sq_nonneg v₁]
        nlinarith only [h1a, hu_sq_ge, hPpos]
      have h2 : v₁ ^ 2 / v t ^ 2 ≤ 27 * V ^ 2 / P t := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hpos.2) hPpos]
        have h2a : v₁ ^ 2 ≤ V ^ 2 := by rw [hV2]; linarith only [sq_nonneg u₁]
        nlinarith only [h2a, hv_sq_ge, hPpos]
      calc |-(u₁ ^ 2 / u t ^ 2) + v₁ ^ 2 / v t ^ 2|
          ≤ |-(u₁ ^ 2 / u t ^ 2)| + |v₁ ^ 2 / v t ^ 2| := abs_add_le _ _
        _ = u₁ ^ 2 / u t ^ 2 + v₁ ^ 2 / v t ^ 2 := by
            rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        _ ≤ 2 * V ^ 2 / P t + 27 * V ^ 2 / P t := add_le_add h1 h2
        _ ≤ 30 * V ^ 2 / P t := by
            have : 0 ≤ V ^ 2 / P t := by positivity
            linarith only [this, show 2 * V ^ 2 / P t + 27 * V ^ 2 / P t = 29 * (V ^ 2 / P t) by ring,
              show 30 * V ^ 2 / P t = 30 * (V ^ 2 / P t) by ring]
    have hE1_norm : ‖E1 t‖ ≤ 1200 * V / Real.sqrt (P t) := by
      dsimp [E1]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      calc |qEtaD1 (L t)| * |L1 t| ≤ 120 * (10 * V / Real.sqrt (P t)) :=
            mul_le_mul (abs_qEtaD1_le _) hL1_le (abs_nonneg _) (by norm_num)
        _ = 1200 * V / Real.sqrt (P t) := by ring
    have hE2_norm : ‖E2 t‖ ≤ 10 ^ 6 * V ^ 2 / P t := by
      dsimp [E2]; rw [Complex.norm_real, Real.norm_eq_abs]
      have hL1sq : L1 t ^ 2 ≤ 100 * V ^ 2 / P t := by
        calc L1 t ^ 2 = |L1 t| ^ 2 := (sq_abs _).symm
          _ ≤ (10 * V / Real.sqrt (P t)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hL1_le 2
          _ = 100 * V ^ 2 / P t := by rw [div_pow, mul_pow, Real.sq_sqrt hPpos.le]; ring
      calc |qEtaD2 (L t) * L1 t ^ 2 + qEtaD1 (L t) * L2 t|
          ≤ |qEtaD2 (L t) * L1 t ^ 2| + |qEtaD1 (L t) * L2 t| := abs_add_le _ _
        _ = |qEtaD2 (L t)| * L1 t ^ 2 + |qEtaD1 (L t)| * |L2 t| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (L1 t))]
        _ ≤ 8000 * (100 * V ^ 2 / P t) + 120 * (30 * V ^ 2 / P t) :=
            (add_le_add (mul_le_mul (abs_qEtaD2_le _) hL1sq (sq_nonneg _) (by norm_num))
              (mul_le_mul (abs_qEtaD1_le _) hL2_le (abs_nonneg _) (by norm_num)))
        _ ≤ 10 ^ 6 * V ^ 2 / P t := by
            have : 0 ≤ V ^ 2 / P t := by positivity
            linarith only [this, show 8000 * (100 * V ^ 2 / P t) + 120 * (30 * V ^ 2 / P t) =
              803600 * (V ^ 2 / P t) by ring, show (10 : ℝ) ^ 6 * V ^ 2 / P t = 10 ^ 6 * (V ^ 2 / P t) by ring]
    have hW1_norm : ‖W1 t‖ ≤ 10 * ‖s‖ * (V / Real.sqrt (P t)) * ‖W t‖ := by
      dsimp [W1]; rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      have h1 : ‖s‖ * |P1 t / P t| ≤ ‖s‖ * (10 * V / Real.sqrt (P t)) :=
        mul_le_mul_of_nonneg_left hP1_div_P (norm_nonneg s)
      calc ‖s‖ * |P1 t / P t| * ‖W t‖ ≤ ‖s‖ * (10 * V / Real.sqrt (P t)) * ‖W t‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = 10 * ‖s‖ * (V / Real.sqrt (P t)) * ‖W t‖ := by ring
    have hW2_norm : ‖W2 t‖ ≤ (101 * ‖s‖ + 100 * ‖s‖ ^ 2) * (V ^ 2 / P t) * ‖W t‖ := by
      dsimp [W2]; rw [norm_mul]
      have hP1sq : P1 t ^ 2 / P t ^ 2 ≤ 100 * V ^ 2 / P t := by
        calc P1 t ^ 2 / P t ^ 2 = |P1 t / P t| ^ 2 := by rw [sq_abs, div_pow]
          _ ≤ (10 * V / Real.sqrt (P t)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hP1_div_P 2
          _ = 100 * V ^ 2 / P t := by rw [div_pow, mul_pow, Real.sq_sqrt hPpos.le]; ring
      have h1 : ‖(-s) * ((P2 / P t - P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ) +
          (-s) ^ 2 * ((P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ)‖ ≤ (101 * ‖s‖ + 100 * ‖s‖ ^ 2) * (V ^ 2 / P t) := by
        calc ‖(-s) * ((P2 / P t - P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ) +
                (-s) ^ 2 * ((P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ)‖
            ≤ ‖(-s) * ((P2 / P t - P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ)‖ +
                ‖(-s) ^ 2 * ((P1 t ^ 2 / P t ^ 2 : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = ‖s‖ * |P2 / P t - P1 t ^ 2 / P t ^ 2| + ‖s‖ ^ 2 * |P1 t ^ 2 / P t ^ 2| := by
              rw [norm_mul, norm_mul, norm_neg, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ ‖s‖ * (|P2 / P t| + P1 t ^ 2 / P t ^ 2) + ‖s‖ ^ 2 * (P1 t ^ 2 / P t ^ 2) := by
              have ha := abs_sub (P2 / P t) (P1 t ^ 2 / P t ^ 2)
              rw [abs_of_nonneg (by positivity : 0 ≤ P1 t ^ 2 / P t ^ 2)] at ha ⊢
              exact add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg s)) le_rfl
          _ ≤ ‖s‖ * (V ^ 2 / P t + 100 * V ^ 2 / P t) + ‖s‖ ^ 2 * (100 * V ^ 2 / P t) :=
              (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hP2_div_P hP1sq) (norm_nonneg s))
                (mul_le_mul_of_nonneg_left hP1sq (sq_nonneg _)))
          _ = (101 * ‖s‖ + 100 * ‖s‖ ^ 2) * (V ^ 2 / P t) := by ring
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    have hVsq_P : (V / Real.sqrt (P t)) * (V / Real.sqrt (P t)) = V ^ 2 / P t := by
      rw [div_mul_div_comm, ← sq, Real.mul_self_sqrt hPpos.le]
    have hS : ‖g'' t‖ ≤ 5 * 10 ^ 6 * (1 + ‖s‖ + ‖s‖ ^ 2) * (V ^ 2 / P t) * ‖W t‖ := by
      dsimp only [g'']; rw [ite_eq_left hpos]
      have ht1 : ‖R2 t * E t * W t‖ ≤ 30000 * (V ^ 2 / P t) * ‖W t‖ := by
        rw [norm_mul, norm_mul]
        calc ‖R2 t‖ * ‖E t‖ * ‖W t‖ ≤ (30000 * V ^ 2 / P t) * 1 * ‖W t‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hR2_norm hE_norm (norm_nonneg _) (by positivity)) (norm_nonneg _)
          _ = 30000 * (V ^ 2 / P t) * ‖W t‖ := by ring
      have ht2 : ‖R t * E2 t * W t‖ ≤ 10 ^ 6 * (V ^ 2 / P t) * ‖W t‖ := by
        rw [norm_mul, norm_mul]
        calc ‖R t‖ * ‖E2 t‖ * ‖W t‖ ≤ 1 * (10 ^ 6 * V ^ 2 / P t) * ‖W t‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hR_norm hE2_norm (norm_nonneg _) zero_le_one) (norm_nonneg _)
          _ = 10 ^ 6 * (V ^ 2 / P t) * ‖W t‖ := by ring
      have ht3 : ‖R t * E t * W2 t‖ ≤ (101 * ‖s‖ + 100 * ‖s‖ ^ 2) * (V ^ 2 / P t) * ‖W t‖ := by
        rw [norm_mul, norm_mul]
        have h1 : ‖R t‖ * ‖E t‖ ≤ 1 := by
          calc ‖R t‖ * ‖E t‖ ≤ 1 * 1 := mul_le_mul hR_norm hE_norm (norm_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        calc ‖R t‖ * ‖E t‖ * ‖W2 t‖ ≤ 1 * ((101 * ‖s‖ + 100 * ‖s‖ ^ 2) * (V ^ 2 / P t) * ‖W t‖) :=
              mul_le_mul h1 hW2_norm (norm_nonneg _) zero_le_one
          _ = (101 * ‖s‖ + 100 * ‖s‖ ^ 2) * (V ^ 2 / P t) * ‖W t‖ := one_mul _
      have ht4 : ‖R1 t * E1 t * W t‖ ≤ 720000 * (V ^ 2 / P t) * ‖W t‖ := by
        rw [norm_mul, norm_mul]
        calc ‖R1 t‖ * ‖E1 t‖ * ‖W t‖
            ≤ (600 * V / Real.sqrt (P t)) * (1200 * V / Real.sqrt (P t)) * ‖W t‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul hR1_norm hE1_norm (norm_nonneg _) (by positivity)) (norm_nonneg _)
          _ = 720000 * ((V / Real.sqrt (P t)) * (V / Real.sqrt (P t))) * ‖W t‖ := by ring
          _ = 720000 * (V ^ 2 / P t) * ‖W t‖ := by rw [hVsq_P]
      have ht5 : ‖R1 t * E t * W1 t‖ ≤ 6000 * ‖s‖ * (V ^ 2 / P t) * ‖W t‖ := by
        rw [norm_mul, norm_mul]
        calc ‖R1 t‖ * ‖E t‖ * ‖W1 t‖
            ≤ ((600 * V / Real.sqrt (P t)) * 1) * (10 * ‖s‖ * (V / Real.sqrt (P t)) * ‖W t‖) :=
              mul_le_mul (mul_le_mul hR1_norm hE_norm (norm_nonneg _) (by positivity)) hW1_norm
                (norm_nonneg _) (by positivity)
          _ = 6000 * ‖s‖ * ((V / Real.sqrt (P t)) * (V / Real.sqrt (P t))) * ‖W t‖ := by ring
          _ = 6000 * ‖s‖ * (V ^ 2 / P t) * ‖W t‖ := by rw [hVsq_P]
      have ht6 : ‖R t * E1 t * W1 t‖ ≤ 12000 * ‖s‖ * (V ^ 2 / P t) * ‖W t‖ := by
        rw [norm_mul, norm_mul]
        calc ‖R t‖ * ‖E1 t‖ * ‖W1 t‖
            ≤ (1 * (1200 * V / Real.sqrt (P t))) * (10 * ‖s‖ * (V / Real.sqrt (P t)) * ‖W t‖) :=
              mul_le_mul (mul_le_mul hR_norm hE1_norm (norm_nonneg _) zero_le_one) hW1_norm
                (norm_nonneg _) (by positivity)
          _ = 12000 * ‖s‖ * ((V / Real.sqrt (P t)) * (V / Real.sqrt (P t))) * ‖W t‖ := by ring
          _ = 12000 * ‖s‖ * (V ^ 2 / P t) * ‖W t‖ := by rw [hVsq_P]
      have htri := norm_add_le (R2 t * E t * W t + R t * E2 t * W t + R t * E t * W2 t)
        (2 * (R1 t * E1 t * W t + R1 t * E t * W1 t + R t * E1 t * W1 t))
      have htriA := norm_add_le (R2 t * E t * W t + R t * E2 t * W t) (R t * E t * W2 t)
      have htriA1 := norm_add_le (R2 t * E t * W t) (R t * E2 t * W t)
      have htriB : ‖2 * (R1 t * E1 t * W t + R1 t * E t * W1 t + R t * E1 t * W1 t)‖ ≤
          2 * (‖R1 t * E1 t * W t‖ + ‖R1 t * E t * W1 t‖ + ‖R t * E1 t * W1 t‖) := by
        rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        have h1 := norm_add_le (R1 t * E1 t * W t + R1 t * E t * W1 t) (R t * E1 t * W1 t)
        have h2 := norm_add_le (R1 t * E1 t * W t) (R1 t * E t * W1 t)
        linarith only [h1, h2]
      have hfac_nn : 0 ≤ (V ^ 2 / P t) * ‖W t‖ := by positivity
      have hsn : 0 ≤ ‖s‖ := norm_nonneg s
      have hsn2 : 0 ≤ ‖s‖ ^ 2 := sq_nonneg _
      nlinarith only [htri, htriA, htriA1, htriB, ht1, ht2, ht3, ht4, ht5, ht6, hfac_nn, hsn, hsn2]
    have hPinv : 1 / P t ≤ 30 * Q ^ (-1 : ℝ) := by
      rw [Real.rpow_neg hQpos.le, Real.rpow_one, one_div]
      have : Q / 30 ≤ P t := by linarith only [hQ_le_30P]
      calc (P t)⁻¹ ≤ (Q / 30)⁻¹ := inv_anti₀ (by positivity) this
        _ = 30 * Q⁻¹ := by field_simp [hQpos.ne']
    have hcomb : (V ^ 2 / P t) * ‖W t‖ ≤ (30 : ℝ) ^ (s.re + 1) * V ^ 2 * Q ^ (-s.re - 1) := by
      calc (V ^ 2 / P t) * ‖W t‖
          = V ^ 2 * (1 / P t) * ‖W t‖ := by ring
        _ ≤ V ^ 2 * (30 * Q ^ (-1 : ℝ)) * ((30 : ℝ) ^ s.re * Q ^ (-s.re)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hPinv (sq_nonneg _)) hW_norm (norm_nonneg _) (by positivity)
        _ = ((30 : ℝ) ^ s.re * (30 : ℝ) ^ (1 : ℝ)) * V ^ 2 * (Q ^ (-s.re) * Q ^ (-1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = (30 : ℝ) ^ (s.re + 1) * V ^ 2 * Q ^ (-s.re - 1) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 30), ← Real.rpow_add hQpos]; ring_nf
    calc ‖g'' t‖ ≤ 5 * 10 ^ 6 * (1 + ‖s‖ + ‖s‖ ^ 2) * ((V ^ 2 / P t) * ‖W t‖) := by linarith only [hS]
      _ ≤ 5 * 10 ^ 6 * (1 + ‖s‖ + ‖s‖ ^ 2) * ((30 : ℝ) ^ (s.re + 1) * V ^ 2 * Q ^ (-s.re - 1)) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ ≤ C * Q ^ (-s.re - 1) := by
          dsimp [C]; rw [hV2]
          have hnn : 0 ≤ (1 + ‖s‖ + ‖s‖ ^ 2) * (30 : ℝ) ^ (s.re + 1) * (u₁ ^ 2 + v₁ ^ 2) * Q ^ (-s.re - 1) := by
            positivity
          nlinarith only [hnn]
  have hM_nn : 0 ≤ M := by
    have h0 := hM 0 (min_le_left _ _) (le_max_left _ _)
    exact (Real.rpow_nonneg (by positivity) _).trans h0
  have hdiff := norm_second_diff_le (α := α) (M := C * M) (mul_nonneg (by dsimp [C]; positivity) hM_nn)
    hd1 hd2 hc1 (fun t ht1 ht2 => (hg''_bnd t).trans (mul_le_mul_of_nonneg_left (hM t ht1 ht2) (by dsimp [C]; positivity)))
  simpa only [mul_assoc] using hdiff

end

end ZS3Mitsui
