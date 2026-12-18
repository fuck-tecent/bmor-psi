import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.Topology.Homeomorph.Lemmas
import Conjectures.QuantumProblems.SicAllDimensions.P016

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Real MeasureTheory Set Filter Asymptotics
namespace SIC
private lemma integral_Ioi_rpow_neg_three (N : ℕ) (hN : 0 < N) :
    ∫ x in Ioi (N : ℝ), x ^ (-3 : ℝ) = 1 / (2 * (N : ℝ) ^ 2) := by
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [integral_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hNR]
  rw [show (-3 : ℝ) + 1 = -2 by norm_num, Real.rpow_neg hNR.le]
  field_simp [hNR.ne']
  exact (Real.rpow_natCast (N : ℝ) 2).symm
private lemma summable_rpow_nat_add_neg_three (N : ℕ) :
    Summable (fun j : ℕ => ((j : ℝ) + N) ^ (-3 : ℝ)) := by
  have hall : Summable (fun j : ℕ => (j : ℝ) ^ (-3 : ℝ)) := by
    rw [Real.summable_nat_rpow]
    norm_num
  simpa only [Nat.cast_add] using (summable_nat_add_iff N).mpr hall
private lemma tsum_rpow_nat_add_neg_three_le (N : ℕ) (hN : 0 < N) :
    ∑' j : ℕ, ((j : ℝ) + N) ^ (-3 : ℝ) ≤ 3 / (2 * (N : ℝ) ^ 2) := by
  let f : ℝ → ℝ := fun x => x ^ (-3 : ℝ)
  have hNR : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hanti : AntitoneOn f (Ici (N : ℝ)) :=
    (Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by norm_num : (-3 : ℝ) ≤ 0)).mono
      fun x hx => hNR.trans_le hx
  have hint : IntegrableOn f (Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) hNR
  have hnonneg : ∀ x ∈ Ioi (N : ℝ), 0 ≤ f x :=
    fun x hx => Real.rpow_nonneg (le_of_lt <| hNR.trans hx) _
  have htail := hanti.tsum_comp_add_le_integral N hint hnonneg
  rw [integral_Ioi_rpow_neg_three N hN] at htail
  have hsum : Summable (fun j : ℕ => f ((j : ℝ) + N)) :=
    summable_rpow_nat_add_neg_three N
  have htail' : ∑' j : ℕ, f (((j + 1 : ℕ) : ℝ) + N) ≤
      1 / (2 * (N : ℝ) ^ 2) := by
    convert htail using 1
    congr 1
    funext j
    congr 1
    push_cast
    ring
  rw [hsum.tsum_eq_zero_add]
  have hfN : f N = 1 / (N : ℝ) ^ 3 := by
    dsimp [f]
    rw [Real.rpow_neg hNR.le, one_div]
    exact congrArg Inv.inv (Real.rpow_natCast (N : ℝ) 3)
  simp only [Nat.cast_zero, zero_add]
  rw [hfN]
  have hNge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc
    1 / (N : ℝ) ^ 3 + ∑' j : ℕ, f (((j + 1 : ℕ) : ℝ) + N) ≤
        1 / (N : ℝ) ^ 3 + 1 / (2 * (N : ℝ) ^ 2) := by
      exact add_le_add_right htail' _
    _ ≤ 3 / (2 * (N : ℝ) ^ 2) := by
      rw [div_eq_mul_inv]
      field_simp
      nlinarith
private lemma sum_range_inv_nat_add_cube_le (N M : ℕ) (hN : 0 < N) :
    ∑ j ∈ Finset.range M, (((N + j : ℕ) : ℝ) ^ 3)⁻¹ ≤
      3 / (2 * (N : ℝ) ^ 2) := by
  have hsum := summable_rpow_nat_add_neg_three N
  calc
    (∑ j ∈ Finset.range M, (((N + j : ℕ) : ℝ) ^ 3)⁻¹) =
        ∑ j ∈ Finset.range M, ((j : ℝ) + N) ^ (-3 : ℝ) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [Real.rpow_neg]
          · have hpow : ((((N + j : ℕ) : ℝ)) ^ 3) =
                ((j : ℝ) + N) ^ 3 := by
              push_cast
              ring
            exact (congrArg Inv.inv hpow).trans
              (congrArg Inv.inv (Real.rpow_natCast ((j : ℝ) + N) 3).symm)
          · positivity
    _ ≤ ∑' j : ℕ, ((j : ℝ) + N) ^ (-3 : ℝ) := by
      apply hsum.sum_le_tsum
      intro j hj
      exact Real.rpow_nonneg (by positivity) _
    _ ≤ _ := tsum_rpow_nat_add_neg_three_le N hN
private lemma slitPlane_nat_mul_add (tau : ℂ) (htau : tau ∈ Complex.slitPlane)
    (N : ℕ) (hN : 0 < N) (j : ℕ) : (N : ℂ) * tau + j ∈ Complex.slitPlane := by
  rcases htau with h | h
  · left
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero]
    positivity
  · right
    simpa using mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne' : (N : ℝ) ≠ 0) h
private lemma ray_denominator_pos (tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    0 < max tau.re |tau.im| := by
  rcases htau with h | h
  · exact lt_max_of_lt_left h
  · exact lt_max_of_lt_right (abs_pos.mpr h)
noncomputable def digammaRayConstant (tau : ℂ) : ℝ :=
  1 + (1 + ‖tau‖) / max tau.re |tau.im|
lemma digammaRayConstant_pos (tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    0 < digammaRayConstant tau := by
  have := ray_denominator_pos tau htau
  unfold digammaRayConstant
  positivity
lemma continuousOn_digammaRayConstant :
    ContinuousOn digammaRayConstant Complex.slitPlane := by
  intro tau htau
  exact (continuousAt_const.add ((continuousAt_const.add continuous_norm.continuousAt).div
    (Complex.continuous_re.continuousAt.max Complex.continuous_im.continuousAt.abs)
    (ray_denominator_pos tau htau).ne')).continuousWithinAt
lemma nat_add_le_digammaRayConstant_mul_norm (tau : ℂ)
    (htau : tau ∈ Complex.slitPlane) (N j : ℕ) :
    ((N + j : ℕ) : ℝ) ≤ digammaRayConstant tau * ‖(N : ℂ) * tau + j‖ := by
  let a : ℂ := (N : ℂ) * tau + j
  have hreal : (N : ℝ) * tau.re ≤ ‖a‖ := by
    have h := Complex.re_le_norm a
    simp only [a, Complex.add_re, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero] at h
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have him : (N : ℝ) * |tau.im| ≤ ‖a‖ := by
    simpa [a, abs_mul, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      using Complex.abs_im_le_norm a
  have hN : (N : ℝ) ≤ ‖a‖ / max tau.re |tau.im| := by
    apply (le_div_iff₀ (ray_denominator_pos tau htau)).2
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg N)]
    exact max_le hreal him
  have hj : (j : ℝ) ≤ ‖a‖ + (N : ℝ) * ‖tau‖ := by
    calc
      (j : ℝ) = ‖a - (N : ℂ) * tau‖ := by simp [a]
      _ ≤ ‖a‖ + ‖(N : ℂ) * tau‖ := norm_sub_le _ _
      _ = ‖a‖ + (N : ℝ) * ‖tau‖ := by simp
  have hNnorm := mul_le_mul_of_nonneg_right hN (norm_nonneg tau)
  rw [Nat.cast_add]
  calc
    (N : ℝ) + j ≤ ‖a‖ / max tau.re |tau.im| +
        (‖a‖ + (‖a‖ / max tau.re |tau.im|) * ‖tau‖) := by linarith
    _ = digammaRayConstant tau * ‖a‖ := by unfold digammaRayConstant; ring
private lemma norm_slitRay_inv_le (tau : ℂ) (htau : tau ∈ Complex.slitPlane)
    (N : ℕ) (hN : 0 < N) (j : ℕ) :
    ‖(((N : ℂ) * tau + j)⁻¹)‖ ≤ digammaRayConstant tau / ((N + j : ℕ) : ℝ) := by
  have ha := Complex.slitPlane_ne_zero (slitPlane_nat_mul_add tau htau N hN j)
  rw [norm_inv]
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.add_pos_left hN j))).2
  have h := nat_add_le_digammaRayConstant_mul_norm tau htau N j
  calc
    _ ≤ ‖(N : ℂ) * tau + j‖⁻¹ *
        (digammaRayConstant tau * ‖(N : ℂ) * tau + j‖) :=
      mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (norm_nonneg _))
    _ = digammaRayConstant tau := by field_simp [norm_ne_zero_iff.mpr ha]
private lemma norm_trigamma_remainder_le (tau : ℂ) (htau : tau ∈ Complex.slitPlane)
    (N : ℕ) (hN : 0 < N) (j : ℕ) :
    ‖(((N : ℂ) * tau + j)⁻¹ ^ 2 * ((N : ℂ) * tau + j + 1)⁻¹)‖ ≤
      digammaRayConstant tau ^ 3 * ((((N + j : ℕ) : ℝ) ^ 3)⁻¹) := by
  have hC := (digammaRayConstant_pos tau htau).le
  have hj := norm_slitRay_inv_le tau htau N hN j
  have hj1 := norm_slitRay_inv_le tau htau N hN (j + 1)
  have hj1' : ‖((N : ℂ) * tau + j + 1)⁻¹‖ ≤
      digammaRayConstant tau / (((N + (j + 1) : ℕ) : ℝ)) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hj1
  have hfrac : digammaRayConstant tau / (((N + (j + 1) : ℕ) : ℝ)) ≤
      digammaRayConstant tau / (((N + j : ℕ) : ℝ)) := by
    gcongr
    omega
  rw [norm_mul, norm_pow]
  calc
    ‖((N : ℂ) * tau + j)⁻¹‖ ^ 2 * ‖((N : ℂ) * tau + j + 1)⁻¹‖ ≤
        (digammaRayConstant tau / ((N + j : ℕ) : ℝ)) ^ 2 *
          (digammaRayConstant tau / ((N + (j + 1) : ℕ) : ℝ)) := by
      gcongr
    _ ≤ (digammaRayConstant tau / ((N + j : ℕ) : ℝ)) ^ 3 := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hfrac (sq_nonneg _)
    _ = digammaRayConstant tau ^ 3 * ((((N + j : ℕ) : ℝ) ^ 3)⁻¹) := by
      field_simp
private lemma gammaSeqTrigamma_sub_inv_add_endpoint (z : ℂ) (n : ℕ)
    (hz : ∀ j ∈ Finset.range (n + 2), z + j ≠ 0) :
    gammaSeqTrigamma z n - z⁻¹ + (z + (n + 1 : ℕ))⁻¹ =
      ∑ j ∈ Finset.range (n + 1), (z + j)⁻¹ ^ 2 * (z + j + 1)⁻¹ := by
  have htel : (∑ j ∈ Finset.range (n + 1),
      ((z + j)⁻¹ - (z + (j + 1 : ℕ))⁻¹)) =
      z⁻¹ - (z + (n + 1 : ℕ))⁻¹ := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] using
      (Finset.sum_range_sub' (fun j : ℕ => (z + j)⁻¹) (n + 1))
  rw [gammaSeqTrigamma]
  calc
    (∑ j ∈ Finset.range (n + 1), (z + j)⁻¹ ^ 2) - z⁻¹ +
        (z + (n + 1 : ℕ))⁻¹ =
        (∑ j ∈ Finset.range (n + 1), (z + j)⁻¹ ^ 2) -
          (z⁻¹ - (z + (n + 1 : ℕ))⁻¹) := by ring
    _ = (∑ j ∈ Finset.range (n + 1), (z + j)⁻¹ ^ 2) -
          ∑ j ∈ Finset.range (n + 1),
            ((z + j)⁻¹ - (z + (j + 1 : ℕ))⁻¹) := by rw [htel]
    _ = ∑ j ∈ Finset.range (n + 1),
          ((z + j)⁻¹ ^ 2 - ((z + j)⁻¹ - (z + (j + 1 : ℕ))⁻¹)) := by
        symm
        exact Finset.sum_sub_distrib
          (s := Finset.range (n + 1))
          (f := fun j : ℕ => (z + j)⁻¹ ^ 2)
          (g := fun j : ℕ => (z + j)⁻¹ - (z + (j + 1 : ℕ))⁻¹)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : j < n + 1 := Finset.mem_range.mp hj
      have hzero : z + j ≠ 0 := hz j (Finset.mem_range.mpr (by omega))
      have hzero1 : z + j + 1 ≠ 0 := by
        simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using
          hz (j + 1) (Finset.mem_range.mpr (by omega))
      rw [show z + (j + 1 : ℕ) = z + j + 1 by push_cast; ring]
      field_simp [hzero, hzero1]
      ring
private lemma gammaSeqTrigamma_remainder_norm_le (tau : ℂ) (htau : tau ∈ Complex.slitPlane)
    (N : ℕ) (hN : 0 < N) (n : ℕ) :
    ‖gammaSeqTrigamma ((N : ℂ) * tau) n - ((N : ℂ) * tau)⁻¹ +
        ((N : ℂ) * tau + (n + 1 : ℕ))⁻¹‖ ≤
      3 * digammaRayConstant tau ^ 3 / (2 * (N : ℝ) ^ 2) := by
  have hz : ∀ j ∈ Finset.range (n + 2), (N : ℂ) * tau + j ≠ 0 :=
    fun j _ => Complex.slitPlane_ne_zero (slitPlane_nat_mul_add tau htau N hN j)
  rw [gammaSeqTrigamma_sub_inv_add_endpoint ((N : ℂ) * tau) n hz]
  calc
    ‖∑ j ∈ Finset.range (n + 1),
        (((N : ℂ) * tau + j)⁻¹ ^ 2 * ((N : ℂ) * tau + j + 1)⁻¹)‖ ≤
        ∑ j ∈ Finset.range (n + 1),
          ‖(((N : ℂ) * tau + j)⁻¹ ^ 2 * ((N : ℂ) * tau + j + 1)⁻¹)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1),
          digammaRayConstant tau ^ 3 * ((((N + j : ℕ) : ℝ) ^ 3)⁻¹) := by
      gcongr with j hj
      exact norm_trigamma_remainder_le tau htau N hN j
    _ = digammaRayConstant tau ^ 3 *
          ∑ j ∈ Finset.range (n + 1), ((((N + j : ℕ) : ℝ) ^ 3)⁻¹) := by
      simp only [Finset.mul_sum]
    _ ≤ digammaRayConstant tau ^ 3 * (3 / (2 * (N : ℝ) ^ 2)) := by
      gcongr
      · exact pow_nonneg (digammaRayConstant_pos tau htau).le _
      · exact sum_range_inv_nat_add_cube_le N (n + 1) hN
    _ = 3 * digammaRayConstant tau ^ 3 / (2 * (N : ℝ) ^ 2) := by ring
theorem norm_deriv_digamma_mul_sub_inv_le (tau : ℂ) (htau : tau ∈ Complex.slitPlane)
    (N : ℕ) (hN : 0 < N) :
    ‖deriv Complex.digamma ((N : ℂ) * tau) - ((N : ℂ) * tau)⁻¹‖ ≤
      3 * (1 + (1 + ‖tau‖) / max tau.re |tau.im|) ^ 3 / (2 * (N : ℝ) ^ 2) := by
  let z : ℂ := (N : ℂ) * tau
  have hz : z ∈ Complex.slitPlane := by
    simpa [z] using slitPlane_nat_mul_add tau htau N hN 0
  have htri := tendsto_gammaSeqTrigamma_of_mem_slitPlane z hz
  have hend : Tendsto (fun n : ℕ => (z + ((n + 2 : ℕ) : ℂ))⁻¹) atTop (nhds 0) := by
    apply tendsto_inv₀_cobounded.comp
    exact (tendsto_const_add_cobounded z).comp
      (tendsto_natCast_atTop_cobounded.comp (tendsto_add_atTop_nat 2))
  have hlim : Tendsto (fun n : ℕ =>
      gammaSeqTrigamma z (n + 1) - z⁻¹ + (z + (n + 2 : ℕ))⁻¹) atTop
      (nhds (deriv Complex.digamma z - z⁻¹)) := by
    simpa only [add_zero] using (htri.sub_const z⁻¹).add hend
  apply le_of_tendsto hlim.norm
  apply Filter.Eventually.of_forall
  intro n
  simpa only [digammaRayConstant] using
    gammaSeqTrigamma_remainder_norm_le tau htau N hN (n + 1)
theorem deriv_digamma_mul_sub_inv_isBigO (tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    (fun n : ℕ => deriv Complex.digamma (((n + 1 : ℕ) : ℂ) * tau) -
      (((n + 1 : ℕ) : ℂ) * tau)⁻¹) =O[atTop]
      (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)) := by
  apply IsBigO.of_bound (3 * digammaRayConstant tau ^ 3 / 2)
  apply Filter.Eventually.of_forall
  intro n
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  calc
    ‖deriv Complex.digamma (((n + 1 : ℕ) : ℂ) * tau) -
        (((n + 1 : ℕ) : ℂ) * tau)⁻¹‖ ≤
        3 * digammaRayConstant tau ^ 3 / (2 * (((n + 1 : ℕ) : ℝ) ^ 2)) :=
      norm_deriv_digamma_mul_sub_inv_le tau htau (n + 1) (Nat.zero_lt_succ n)
    _ = 3 * digammaRayConstant tau ^ 3 / 2 *
          ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by ring
theorem summable_deriv_digamma_mul_sub_inv (tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    Summable (fun n : ℕ =>
      deriv Complex.digamma (((n + 1 : ℕ) : ℂ) * tau) -
        (((n + 1 : ℕ) : ℂ) * tau)⁻¹) := by
  have hs : Summable (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide))
  exact summable_of_isBigO_nat hs (deriv_digamma_mul_sub_inv_isBigO tau htau)
private lemma log_one_add_inv_eq_sub {a : ℂ} (ha : a ∈ Complex.slitPlane)
    (hinv : ‖a⁻¹‖ < 1) :
    Complex.log (1 + a⁻¹) = Complex.log (a + 1) - Complex.log a := by
  have ha0 := Complex.slitPlane_ne_zero ha
  have hw := Complex.mem_slitPlane_of_norm_lt_one hinv
  have him : (1 + a⁻¹).im = -a.im / Complex.normSq a := by simp [Complex.inv_im]
  have harg : a.arg + (1 + a⁻¹).arg ∈ Ioc (-π) π := by
    rcases lt_trichotomy a.im 0 with h | h | h
    · have haarg := Complex.arg_neg_iff.mpr h
      have hwarg := Complex.arg_nonneg_iff.mpr (show 0 ≤ (1 + a⁻¹).im by
        rw [him]; exact div_nonneg (neg_nonneg.mpr h.le) (normSq_nonneg a))
      constructor <;> linarith [Complex.neg_pi_lt_arg a, Complex.arg_le_pi (1 + a⁻¹)]
    · have hare : 0 < a.re := ha.resolve_right (not_ne_iff.mpr h)
      have hwre : 0 < (1 + a⁻¹).re := hw.resolve_right (by simp [him, h])
      simp [Complex.arg_eq_zero_iff.mpr ⟨hare.le, h⟩,
        Complex.arg_eq_zero_iff.mpr ⟨hwre.le, by simp [him, h]⟩, Real.pi_pos.le,
        Real.pi_pos]
    · have haarg := Complex.arg_nonneg_iff.mpr h.le
      have hwarg := Complex.arg_neg_iff.mpr (show (1 + a⁻¹).im < 0 by
        rw [him]; exact div_neg_of_neg_of_pos (neg_neg_of_pos h) (normSq_pos.mpr ha0))
      constructor <;> linarith [Complex.neg_pi_lt_arg (1 + a⁻¹), Complex.arg_le_pi a]
  have hlog := Complex.log_mul ha0 (Complex.slitPlane_ne_zero hw) harg
  rw [show a * (1 + a⁻¹) = a + 1 by field_simp] at hlog
  rw [hlog]
  ring
private noncomputable def correctedDigammaTerm (a : ℂ) : ℂ :=
  Complex.log (1 + a⁻¹) - a⁻¹ + (a⁻¹ - (a + 1)⁻¹) / 2
private lemma norm_correctedDigammaTerm_le {a : ℂ} (ha : a ≠ 0)
    (hinv : ‖a⁻¹‖ ≤ 1 / 2) :
    ‖correctedDigammaTerm a‖ ≤ (5 / 3 : ℝ) * ‖a⁻¹‖ ^ 3 := by
  let w : ℂ := a⁻¹
  have hw : ‖w‖ < 1 := lt_of_le_of_lt hinv (by norm_num)
  have hone : 1 + w ≠ 0 := by
    intro h
    have hneg : w = -1 := by linear_combination h
    rw [hneg, norm_neg, norm_one] at hw
    exact lt_irrefl 1 hw
  have hlog :
      ‖Complex.log (1 + w) - (w - w ^ 2 / 2)‖ ≤
        ‖w‖ ^ 3 * (1 - ‖w‖)⁻¹ / 3 := by
    have htaylor : Complex.logTaylor 3 w = w - w ^ 2 / 2 := by
      norm_num [Complex.logTaylor, Finset.sum_range_succ]
      ring
    have h := Complex.norm_log_sub_logTaylor_le 2 hw
    rw [htaylor] at h
    norm_num at h
    exact h
  have hden : (1 - ‖w‖)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (sub_pos_of_lt hw) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlog' :
      ‖Complex.log (1 + w) - (w - w ^ 2 / 2)‖ ≤ (2 / 3 : ℝ) * ‖w‖ ^ 3 := by
    calc
      _ ≤ ‖w‖ ^ 3 * (1 - ‖w‖)⁻¹ / 3 := hlog
      _ ≤ ‖w‖ ^ 3 * 2 / 3 := by gcongr
      _ = (2 / 3 : ℝ) * ‖w‖ ^ 3 := by ring
  have haone : (a + 1)⁻¹ = w / (1 + w) := by
    dsimp [w]
    field_simp [ha, hone]
  have hrewrite : correctedDigammaTerm a =
      (Complex.log (1 + w) - (w - w ^ 2 / 2)) - w ^ 3 / (2 * (1 + w)) := by
    unfold correctedDigammaTerm
    change Complex.log (1 + w) - w + (w - (a + 1)⁻¹) / 2 = _
    rw [haone]
    field_simp [hone]
    ring
  have honeNorm : (1 / 2 : ℝ) ≤ ‖1 + w‖ := by
    calc
      (1 / 2 : ℝ) ≤ 1 - ‖w‖ := by linarith
      _ ≤ ‖1 + w‖ := by
        simpa only [norm_one, norm_neg, sub_neg_eq_add] using norm_sub_norm_le 1 (-w)
  have hsecond : ‖w ^ 3 / (2 * (1 + w))‖ ≤ ‖w‖ ^ 3 := by
    rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow]
    apply (div_le_iff₀ (mul_pos (by norm_num) (norm_pos_iff.mpr hone))).2
    have hfactor : (1 : ℝ) ≤ 2 * ‖1 + w‖ := by linarith
    calc
      ‖w‖ ^ 3 = ‖w‖ ^ 3 * 1 := by ring
      _ ≤ ‖w‖ ^ 3 * (2 * ‖1 + w‖) :=
        mul_le_mul_of_nonneg_left hfactor (by positivity)
  rw [hrewrite]
  exact (norm_sub_le _ _).trans <| by linarith
private lemma gammaSeqLogDeriv_corrected_eq (z : ℂ) (hz : z ∈ Complex.slitPlane) (n : ℕ)
    (hinv : ∀ j ∈ Finset.range (n + 1), ‖(z + j)⁻¹‖ < 1) :
    gammaSeqLogDeriv z n - Complex.log z + z⁻¹ / 2 =
      Complex.log n - Complex.log (z + (n + 1 : ℕ)) +
        (z + (n + 1 : ℕ))⁻¹ / 2 +
        ∑ j ∈ Finset.range (n + 1), correctedDigammaTerm (z + j) := by
  have hlogtel : (∑ j ∈ Finset.range (n + 1), Complex.log (1 + (z + j)⁻¹)) =
      Complex.log (z + (n + 1 : ℕ)) - Complex.log z := by
    calc
      (∑ j ∈ Finset.range (n + 1), Complex.log (1 + (z + j)⁻¹)) =
          ∑ j ∈ Finset.range (n + 1),
            (Complex.log (z + (j + 1 : ℕ)) - Complex.log (z + j)) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [log_one_add_inv_eq_sub
          (by simpa using slitPlane_nat_mul_add z hz 1 (by decide) j) (hinv j hj)]
        congr 2
        push_cast
        ring
      _ = -(∑ j ∈ Finset.range (n + 1),
            (Complex.log (z + j) - Complex.log (z + (j + 1 : ℕ)))) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = -(Complex.log z - Complex.log (z + (n + 1 : ℕ))) := by
        rw [Finset.sum_range_sub']
        simp only [Nat.cast_zero, add_zero]
      _ = _ := by ring
  have hinvtel : (∑ j ∈ Finset.range (n + 1),
      ((z + j)⁻¹ - (z + (j + 1 : ℕ))⁻¹)) =
      z⁻¹ - (z + (n + 1 : ℕ))⁻¹ := by
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] using
      (Finset.sum_range_sub' (fun j : ℕ => (z + j)⁻¹) (n + 1))
  have hsumterm : (∑ j ∈ Finset.range (n + 1), correctedDigammaTerm (z + j)) =
      (Complex.log (z + (n + 1 : ℕ)) - Complex.log z) -
        ∑ j ∈ Finset.range (n + 1), (z + j)⁻¹ +
        (z⁻¹ - (z + (n + 1 : ℕ))⁻¹) / 2 := by
    calc
      (∑ j ∈ Finset.range (n + 1), correctedDigammaTerm (z + j)) =
          ∑ j ∈ Finset.range (n + 1),
            ((Complex.log (1 + (z + j)⁻¹) - (z + j)⁻¹) +
              ((z + j)⁻¹ - (z + j + 1)⁻¹) / 2) := by
        apply Finset.sum_congr rfl
        intro j hj
        unfold correctedDigammaTerm
        rfl
      _ = (∑ j ∈ Finset.range (n + 1), Complex.log (1 + (z + j)⁻¹)) -
            (∑ j ∈ Finset.range (n + 1), (z + j)⁻¹) +
            (∑ j ∈ Finset.range (n + 1),
              ((z + j)⁻¹ - (z + (j + 1 : ℕ))⁻¹)) / 2 := by
        simp_rw [show ∀ j : ℕ, z + j + 1 = z + (j + 1 : ℕ) by
          intro j; push_cast; ring]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_div]
      _ = _ := by rw [hlogtel, hinvtel]
  unfold gammaSeqLogDeriv
  rw [hsumterm]
  ring
private lemma tendsto_correctedDigamma_endpoint (z : ℂ) (hz : z ∈ Complex.slitPlane) :
    Tendsto (fun n : ℕ =>
      Complex.log (n + 1) - Complex.log (z + (n + 2 : ℕ)) +
        (z + (n + 2 : ℕ))⁻¹ / 2) atTop (nhds 0) := by
  have hinv : Tendsto (fun n : ℕ => ((((n + 1 : ℕ) : ℂ))⁻¹)) atTop (nhds 0) := by
    apply tendsto_inv₀_cobounded.comp
    exact tendsto_natCast_atTop_cobounded.comp (tendsto_add_atTop_nat 1)
  have hratio : Tendsto (fun n : ℕ => 1 + (z + 1) * (((n + 1 : ℕ) : ℂ))⁻¹)
      atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hlog : Tendsto (fun n : ℕ =>
      Complex.log (1 + (z + 1) * (((n + 1 : ℕ) : ℂ))⁻¹)) atTop (nhds 0) := by
    simpa using hratio.clog Complex.one_mem_slitPlane
  have hlogdiff : Tendsto (fun n : ℕ =>
      Complex.log (n + 1) - Complex.log (z + (n + 2 : ℕ))) atTop (nhds 0) := by
    have heq : (fun n : ℕ =>
        -Complex.log (1 + (z + 1) * (((n + 1 : ℕ) : ℂ))⁻¹)) =ᶠ[atTop]
        (fun n : ℕ => Complex.log (n + 1) - Complex.log (z + (n + 2 : ℕ))) := by
      filter_upwards with n
      have hnR : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hfactor : z + (n + 2 : ℕ) =
          ((n + 1 : ℕ) : ℝ) * (1 + (z + 1) * (((n + 1 : ℕ) : ℂ))⁻¹) := by
        field_simp
        push_cast
        ring
      rw [hfactor, Complex.log_ofReal_mul (r := ((n + 1 : ℕ) : ℝ)) hnR]
      · rw [show (n : ℂ) + 1 = ((n + 1 : ℕ) : ℂ) by push_cast; ring]
        simp only [Complex.natCast_log]
        ring
      · intro hzero
        have hendzero : z + (n + 2 : ℕ) = 0 := by rw [hfactor, hzero, mul_zero]
        exact Complex.slitPlane_ne_zero
          (by simpa using slitPlane_nat_mul_add z hz 1 (by decide) (n + 2)) hendzero
    simpa only [neg_zero] using hlog.neg.congr' heq
  have hend : Tendsto (fun n : ℕ => (z + ((n + 2 : ℕ) : ℂ))⁻¹ / 2) atTop
      (nhds 0) := by
    have hinvEnd : Tendsto (fun n : ℕ => (z + ((n + 2 : ℕ) : ℂ))⁻¹) atTop
        (nhds 0) := by
      apply tendsto_inv₀_cobounded.comp
      exact (tendsto_const_add_cobounded z).comp
        (tendsto_natCast_atTop_cobounded.comp (tendsto_add_atTop_nat 2))
    simpa using hinvEnd.div_const 2
  simpa using hlogdiff.add hend
private lemma summable_inv_nat_add_cube (N : ℕ) :
    Summable (fun j : ℕ => ((((N + j : ℕ) : ℝ) ^ 3)⁻¹)) := by
  simpa only [Nat.add_comm] using
    (summable_nat_add_iff N).mpr (Real.summable_nat_pow_inv.mpr (by decide : 1 < 3))
private lemma norm_slitRay_inv_le_half (tau : ℂ) (htau : tau ∈ Complex.slitPlane)
    (N : ℕ) (hN : 0 < N) (hlarge : 2 * digammaRayConstant tau ≤ (N : ℝ)) (j : ℕ) :
    ‖(((N : ℂ) * tau + j)⁻¹)‖ ≤ 1 / 2 := by
  have hC := (digammaRayConstant_pos tau htau).le
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hCN : digammaRayConstant tau / (N : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hNR).2
    nlinarith
  have hfrac : digammaRayConstant tau / (((N + j : ℕ) : ℝ)) ≤
      digammaRayConstant tau / (N : ℝ) := by
    gcongr
    exact_mod_cast Nat.le_add_right N j
  exact (norm_slitRay_inv_le tau htau N hN j).trans (hfrac.trans hCN)
private lemma norm_correctedDigammaTerm_slitRay_le (tau : ℂ) (htau : tau ∈ Complex.slitPlane)
    (N : ℕ) (hN : 0 < N) (hlarge : 2 * digammaRayConstant tau ≤ (N : ℝ)) (j : ℕ) :
    ‖correctedDigammaTerm ((N : ℂ) * tau + j)‖ ≤
      (5 / 3 : ℝ) * digammaRayConstant tau ^ 3 * ((((N + j : ℕ) : ℝ) ^ 3)⁻¹) := by
  have hC := (digammaRayConstant_pos tau htau).le
  have hj0 := Complex.slitPlane_ne_zero (slitPlane_nat_mul_add tau htau N hN j)
  calc
    ‖correctedDigammaTerm ((N : ℂ) * tau + j)‖ ≤
        (5 / 3 : ℝ) * ‖((N : ℂ) * tau + j)⁻¹‖ ^ 3 :=
      norm_correctedDigammaTerm_le hj0
        (norm_slitRay_inv_le_half tau htau N hN hlarge j)
    _ ≤ (5 / 3 : ℝ) *
        (digammaRayConstant tau / (((N + j : ℕ) : ℝ))) ^ 3 := by
      gcongr
      exact norm_slitRay_inv_le tau htau N hN j
    _ = (5 / 3 : ℝ) * digammaRayConstant tau ^ 3 *
        ((((N + j : ℕ) : ℝ) ^ 3)⁻¹) := by field_simp
private lemma hasSum_correctedDigammaTerm_slitRay (tau : ℂ) (htau : tau ∈ Complex.slitPlane)
    (N : ℕ) (hN : 0 < N) (hlarge : 2 * digammaRayConstant tau ≤ (N : ℝ)) :
    HasSum (fun j : ℕ => correctedDigammaTerm ((N : ℂ) * tau + j))
      (Complex.digamma ((N : ℂ) * tau) - Complex.log ((N : ℂ) * tau) +
        ((N : ℂ) * tau)⁻¹ / 2) := by
  let z : ℂ := (N : ℂ) * tau
  have hz : z ∈ Complex.slitPlane := by
    simpa [z] using slitPlane_nat_mul_add tau htau N hN 0
  have hnorm : Summable (fun j : ℕ => ‖correctedDigammaTerm (z + j)‖) := by
    apply Summable.of_nonneg_of_le (fun j => norm_nonneg _)
      (fun j => by simpa only [z] using
        norm_correctedDigammaTerm_slitRay_le tau htau N hN hlarge j)
    exact (summable_inv_nat_add_cube N).mul_left
      ((5 / 3 : ℝ) * digammaRayConstant tau ^ 3)
  apply (hasSum_iff_tendsto_nat_of_summable_norm hnorm).mpr
  have hleft : Tendsto (fun n : ℕ =>
      gammaSeqLogDeriv z (n + 1) - Complex.log z + z⁻¹ / 2) atTop
      (nhds (Complex.digamma z - Complex.log z + z⁻¹ / 2)) :=
    ((tendsto_gammaSeqLogDeriv_of_mem_slitPlane z hz).sub_const _).add_const _
  have hend := tendsto_correctedDigamma_endpoint z hz
  have hsum : Tendsto (fun n : ℕ =>
      ∑ j ∈ Finset.range (n + 2), correctedDigammaTerm (z + j)) atTop
      (nhds (Complex.digamma z - Complex.log z + z⁻¹ / 2)) := by
    have hdiff := hleft.sub hend
    simpa only [sub_zero] using hdiff.congr' (Filter.Eventually.of_forall fun n => by
      have hid := gammaSeqLogDeriv_corrected_eq z hz (n + 1)
        (fun j hj => lt_of_le_of_lt
          (by simpa only [z] using norm_slitRay_inv_le_half tau htau N hN hlarge j)
          (by norm_num))
      rw [show z + (n + 2 : ℕ) = z + (n : ℂ) + 2 by push_cast; ring]
      rw [hid]
      push_cast
      ring_nf)
  apply (tendsto_add_atTop_iff_nat 2).mp
  simpa only [Function.comp_apply, z, Nat.add_comm] using hsum
theorem norm_digamma_mul_sub_log_add_half_inv_le (tau : ℂ) (htau : tau ∈ Complex.slitPlane)
    (N : ℕ) (hN : 0 < N)
    (hlarge : 2 * (1 + (1 + ‖tau‖) / max tau.re |tau.im|) ≤ (N : ℝ)) :
    ‖Complex.digamma ((N : ℂ) * tau) - Complex.log ((N : ℂ) * tau) +
        ((N : ℂ) * tau)⁻¹ / 2‖ ≤
      5 * (1 + (1 + ‖tau‖) / max tau.re |tau.im|) ^ 3 / (2 * (N : ℝ) ^ 2) := by
  have hsum := hasSum_correctedDigammaTerm_slitRay tau htau N hN
    (by simpa only [digammaRayConstant] using hlarge)
  apply le_of_tendsto hsum.tendsto_sum_nat.norm
  apply Filter.Eventually.of_forall
  intro M
  calc
    ‖∑ j ∈ Finset.range M, correctedDigammaTerm ((N : ℂ) * tau + j)‖ ≤
        ∑ j ∈ Finset.range M,
          ‖correctedDigammaTerm ((N : ℂ) * tau + j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range M,
          (5 / 3 : ℝ) * digammaRayConstant tau ^ 3 *
            ((((N + j : ℕ) : ℝ) ^ 3)⁻¹) := by
      gcongr with j hj
      exact norm_correctedDigammaTerm_slitRay_le tau htau N hN
        (by simpa only [digammaRayConstant] using hlarge) j
    _ = (5 / 3 : ℝ) * digammaRayConstant tau ^ 3 *
          ∑ j ∈ Finset.range M, ((((N + j : ℕ) : ℝ) ^ 3)⁻¹) := by
      simp only [Finset.mul_sum]
    _ ≤ (5 / 3 : ℝ) * digammaRayConstant tau ^ 3 *
          (3 / (2 * (N : ℝ) ^ 2)) := by
      gcongr
      · exact mul_nonneg (by norm_num) (pow_nonneg (digammaRayConstant_pos tau htau).le _)
      · exact sum_range_inv_nat_add_cube_le N M hN
    _ = 5 * (1 + (1 + ‖tau‖) / max tau.re |tau.im|) ^ 3 / (2 * (N : ℝ) ^ 2) := by
      unfold digammaRayConstant
      ring
theorem digamma_mul_sub_log_add_half_inv_isBigO (tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    (fun n : ℕ => Complex.digamma (((n + 1 : ℕ) : ℂ) * tau) -
      Complex.log (((n + 1 : ℕ) : ℂ) * tau) +
      ((((n + 1 : ℕ) : ℂ) * tau)⁻¹) / 2) =O[atTop]
      (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)) := by
  apply IsBigO.of_bound (5 * digammaRayConstant tau ^ 3 / 2)
  have hlarge : ∀ᶠ n : ℕ in atTop,
      2 * digammaRayConstant tau ≤ (((n + 1 : ℕ) : ℝ)) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_ge_atTop (2 * digammaRayConstant tau))
  filter_upwards [hlarge] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  calc
    ‖Complex.digamma (((n + 1 : ℕ) : ℂ) * tau) -
        Complex.log (((n + 1 : ℕ) : ℂ) * tau) +
        ((((n + 1 : ℕ) : ℂ) * tau)⁻¹) / 2‖ ≤
        5 * digammaRayConstant tau ^ 3 /
          (2 * (((n + 1 : ℕ) : ℝ) ^ 2)) := by
      simpa only [digammaRayConstant] using
        norm_digamma_mul_sub_log_add_half_inv_le tau htau (n + 1)
          (Nat.zero_lt_succ n) (by simpa only [digammaRayConstant] using hn)
    _ = 5 * digammaRayConstant tau ^ 3 / 2 *
          ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by ring
theorem summable_digamma_mul_sub_log_add_half_inv (tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    Summable (fun n : ℕ =>
      Complex.digamma (((n + 1 : ℕ) : ℂ) * tau) -
        Complex.log (((n + 1 : ℕ) : ℂ) * tau) +
        ((((n + 1 : ℕ) : ℂ) * tau)⁻¹) / 2) := by
  have hs : Summable (fun n : ℕ => ((((n + 1 : ℕ) : ℝ) ^ 2)⁻¹)) :=
    (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide))
  exact summable_of_isBigO_nat hs (digamma_mul_sub_log_add_half_inv_isBigO tau htau)
end SIC
end
end

section
noncomputable section
open Complex Set Filter
namespace SIC
private lemma summableLocallyUniformlyOn_of_digammaRay_bound {f : ℕ → ℂ → ℂ}
    {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ n tau, tau ∈ Complex.slitPlane →
      2 * digammaRayConstant tau ≤ ((n + 1 : ℕ) : ℝ) →
      ‖f n tau‖ ≤ A * digammaRayConstant tau ^ 3 / (2 * ((n + 1 : ℕ) : ℝ) ^ 2)) :
    SummableLocallyUniformlyOn f Complex.slitPlane := by
  apply SummableLocallyUniformlyOn.of_locally_bounded_eventually Complex.isOpen_slitPlane
  intro K hK hKc
  obtain ⟨B, hB⟩ := hKc.bddAbove_image (continuousOn_digammaRayConstant.mono hK)
  let C := max B 1
  have hC (tau : ℂ) (htau : tau ∈ K) : digammaRayConstant tau ≤ C :=
    (hB (mem_image_of_mem _ htau)).trans (le_max_left _ _)
  have hs : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    exact (summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr (by decide))
  refine ⟨fun n => A * C ^ 3 / 2 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹,
    hs.mul_left _, ?_⟩
  have hlarge : ∀ᶠ n : ℕ in atTop, 2 * C ≤ ((n + 1 : ℕ) : ℝ) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_ge_atTop (2 * C))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hlarge] with n hn tau htau
  calc
    ‖f n tau‖ ≤ A * digammaRayConstant tau ^ 3 / (2 * ((n + 1 : ℕ) : ℝ) ^ 2) :=
      hf n tau (hK htau) ((mul_le_mul_of_nonneg_left (hC tau htau) (by norm_num)).trans hn)
    _ ≤ A * C ^ 3 / (2 * ((n + 1 : ℕ) : ℝ) ^ 2) := by
      gcongr
      · exact (digammaRayConstant_pos tau (hK htau)).le
      · exact hC tau htau
    _ = _ := by ring
theorem summableLocallyUniformlyOn_trigamma_remainder :
    SummableLocallyUniformlyOn (fun n : ℕ => fun tau : ℂ =>
      deriv Complex.digamma (((n + 1 : ℕ) : ℂ) * tau) -
        (((n + 1 : ℕ) : ℂ) * tau)⁻¹) Complex.slitPlane := by
  apply summableLocallyUniformlyOn_of_digammaRay_bound (A := 3) (by norm_num)
  intro n tau htau _
  exact norm_deriv_digamma_mul_sub_inv_le tau htau (n + 1) (Nat.zero_lt_succ n)
theorem summableLocallyUniformlyOn_digamma_remainder :
    SummableLocallyUniformlyOn (fun n : ℕ => fun tau : ℂ =>
      Complex.digamma (((n + 1 : ℕ) : ℂ) * tau) -
        Complex.log (((n + 1 : ℕ) : ℂ) * tau) +
        (((n + 1 : ℕ) : ℂ) * tau)⁻¹ / 2) Complex.slitPlane := by
  apply summableLocallyUniformlyOn_of_digammaRay_bound (A := 5) (by norm_num)
  intro n tau htau hlarge
  exact norm_digamma_mul_sub_log_add_half_inv_le tau htau (n + 1)
    (Nat.zero_lt_succ n) hlarge
private lemma slitPlane_succ_mul (n : ℕ) (tau : ℂ) (htau : tau ∈ Complex.slitPlane) :
    ((n + 1 : ℕ) : ℂ) * tau ∈ Complex.slitPlane := by
  rcases htau with h | h
  · left
    simpa using mul_pos (Nat.cast_pos.mpr (Nat.zero_lt_succ n) :
      (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) h
  · right
    simpa using mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.add_one_ne_zero n) :
      ((n + 1 : ℕ) : ℝ) ≠ 0) h
theorem differentiableOn_tsum_trigamma_remainder :
    DifferentiableOn ℂ (fun tau : ℂ => ∑' n : ℕ,
      (deriv Complex.digamma (((n + 1 : ℕ) : ℂ) * tau) -
        (((n + 1 : ℕ) : ℂ) * tau)⁻¹)) Complex.slitPlane := by
  apply summableLocallyUniformlyOn_trigamma_remainder.differentiableOn Complex.isOpen_slitPlane
  intro n tau htau
  have hz := slitPlane_succ_mul n tau htau
  have hmul := (differentiableAt_id (𝕜 := ℂ) (x := tau)).const_mul (((n + 1 : ℕ) : ℂ))
  exact ((analyticAt_digamma_of_mem_slitPlane _ hz).deriv.differentiableAt.comp tau hmul).sub
    (hmul.inv (Complex.slitPlane_ne_zero hz))
theorem differentiableOn_tsum_digamma_remainder :
    DifferentiableOn ℂ (fun tau : ℂ => ∑' n : ℕ,
      (Complex.digamma (((n + 1 : ℕ) : ℂ) * tau) -
        Complex.log (((n + 1 : ℕ) : ℂ) * tau) +
        (((n + 1 : ℕ) : ℂ) * tau)⁻¹ / 2)) Complex.slitPlane := by
  apply summableLocallyUniformlyOn_digamma_remainder.differentiableOn Complex.isOpen_slitPlane
  intro n tau htau
  have hz := slitPlane_succ_mul n tau htau
  have hmul := (differentiableAt_id (𝕜 := ℂ) (x := tau)).const_mul (((n + 1 : ℕ) : ℂ))
  exact (((analyticAt_digamma_of_mem_slitPlane _ hz).differentiableAt.comp tau hmul).sub
    (hmul.clog hz)).add ((hmul.inv (Complex.slitPlane_ne_zero hz)).div_const 2)
end SIC
end
end

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
private lemma norm_Gamma_le_Gamma_re (s : ℂ) (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos ht]
  simp
lemma analyticAt_Gamma_of_re_pos (s : ℂ) (hs : 0 < s.re) :
    AnalyticAt ℂ Complex.Gamma s := by
  have hdiff : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    change 0 < z.re at hz
    apply (Complex.differentiableAt_Gamma z _).differentiableWithinAt
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [neg_re, natCast_re] at hre
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  exact hdiff.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
private lemma norm_le_norm_add_one (s : ℂ) (hs : 0 ≤ s.re) :
    ‖s‖ ≤ ‖s + 1‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [Complex.sq_norm, Complex.normSq_apply, add_re, one_re, add_im, one_im, add_zero]
  nlinarith
lemma norm_Gamma_le_div_norm_sq (s : ℂ) (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma (s.re + 2) / ‖s‖ ^ 2 := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [add_re, one_re, zero_re] at this
    linarith
  have hrec : Complex.Gamma (s + 2) = (s + 1) * s * Complex.Gamma s := by
    rw [show s + 2 = (s + 1) + 1 by ring,
      Complex.Gamma_add_one (s + 1) hs1, Complex.Gamma_add_one s hs0]
    ring
  have hbound := norm_Gamma_le_Gamma_re (s + 2) (by simp; linarith)
  rw [hrec, norm_mul, norm_mul] at hbound
  simp only [add_re, re_ofNat] at hbound
  apply (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hs0))).mpr
  calc
    ‖Complex.Gamma s‖ * ‖s‖ ^ 2 ≤ ‖s + 1‖ * ‖s‖ * ‖Complex.Gamma s‖ := by
      nlinarith [mul_le_mul_of_nonneg_right (norm_le_norm_add_one s hs.le)
        (mul_nonneg (norm_nonneg s) (norm_nonneg (Complex.Gamma s)))]
    _ ≤ Real.Gamma (s.re + 2) := hbound
theorem exists_norm_Gamma_le (a b : ℝ) (ha : -1 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖Complex.Gamma s‖ ≤ C := by
  have hc : ContinuousOn (fun x : ℝ => Real.Gamma (x + 1)) (Icc a b) :=
    Real.differentiableOn_Gamma_Ioi.continuousOn.comp (by fun_prop)
      (fun x hx => show 0 < x + 1 by linarith [hx.1])
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨max C 0, le_max_right _ _, fun s hsa hsb hsi => ?_⟩
  have hn : 1 ≤ ‖s‖ := hsi.trans (Complex.abs_im_le_norm s)
  have hs0 : s ≠ 0 := norm_pos_iff.mp (by linarith)
  have hb := norm_Gamma_le_Gamma_re (s + 1) (by simp; linarith)
  rw [Complex.Gamma_add_one s hs0, norm_mul] at hb
  calc
    ‖Complex.Gamma s‖ ≤ ‖s‖ * ‖Complex.Gamma s‖ := by
      nlinarith [norm_nonneg (Complex.Gamma s)]
    _ ≤ Real.Gamma (s.re + 1) := by simpa using hb
    _ ≤ C := hC (mem_image_of_mem _ ⟨hsa, hsb⟩)
    _ ≤ max C 0 := le_max_left _ _
private lemma norm_mellin_le_endpoints {f : ℝ → ℂ} {a b : ℝ}
    (ha : MellinConvergent f (a : ℂ)) (hb : MellinConvergent f (b : ℂ))
    {s : ℂ} (hsa : a ≤ s.re) (hsb : s.re ≤ b) :
    ‖mellin f s‖ ≤
      (∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ ((a : ℂ) - 1) * f t‖) +
      ∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ ((b : ℂ) - 1) * f t‖ := by
  have hnorm (t : ℝ) (ht : 0 < t) (z : ℂ) :
      ‖(t : ℂ) ^ (z - 1) * f t‖ = t ^ (z.re - 1) * ‖f t‖ := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp
  have hbound (t : ℝ) (ht : t ∈ Ioi 0) :
      ‖(t : ℂ) ^ (s - 1) * f t‖ ≤
        ‖(t : ℂ) ^ ((a : ℂ) - 1) * f t‖ +
        ‖(t : ℂ) ^ ((b : ℂ) - 1) * f t‖ := by
    simp only [hnorm t ht, ofReal_re]
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact rpow_le_add_of_le ht (sub_le_sub_right hsa 1) (sub_le_sub_right hsb 1)
  have ha' : IntegrableOn (fun t : ℝ => ‖(t : ℂ) ^ ((a : ℂ) - 1) * f t‖) (Ioi 0) := ha.norm
  have hb' : IntegrableOn (fun t : ℝ => ‖(t : ℂ) ^ ((b : ℂ) - 1) * f t‖) (Ioi 0) := hb.norm
  refine (norm_integral_le_of_norm_le (ha'.add hb') ?_).trans_eq (integral_add ha' hb')
  exact (ae_restrict_mem measurableSet_Ioi).mono hbound
private lemma exists_norm_completedRiemannZeta₀_le (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
      ‖completedRiemannZeta₀ s‖ ≤ C := by
  let P := HurwitzZeta.hurwitzEvenFEPair 0
  let f := P.f_modif
  have hf (x : ℝ) : MellinConvergent f (x : ℂ) :=
    (P.isStrongFEPair_toStrongFEPair.hasMellin (x : ℂ)).1
  let C := (∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ (((a / 2 : ℝ) : ℂ) - 1) * f t‖) +
    ∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ (((b / 2 : ℝ) : ℂ) - 1) * f t‖
  refine ⟨C / 2, div_nonneg (add_nonneg (integral_nonneg (fun _ => norm_nonneg _))
    (integral_nonneg (fun _ => norm_nonneg _))) (by norm_num), ?_⟩
  intro s hsa hsb
  change ‖mellin f (s / 2) / 2‖ ≤ C / 2
  rw [norm_div, norm_ofNat]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact norm_mellin_le_endpoints (hf (a / 2)) (hf (b / 2))
    (by simpa using (div_le_div_of_nonneg_right hsa (by norm_num : (0:ℝ) ≤ 2)))
    (by simpa using (div_le_div_of_nonneg_right hsb (by norm_num : (0:ℝ) ≤ 2)))
private lemma norm_completedRiemannZeta_le (w : ℂ) :
    ‖completedRiemannZeta w‖ ≤
      ‖completedRiemannZeta₀ w‖ + ‖w‖⁻¹ + ‖1 - w‖⁻¹ := by
  rw [completedRiemannZeta_eq]
  calc
    _ ≤ ‖completedRiemannZeta₀ w - 1 / w‖ + ‖1 / (1 - w)‖ := norm_sub_le _ _
    _ ≤ (‖completedRiemannZeta₀ w‖ + ‖1 / w‖) + ‖1 / (1 - w)‖ := by
      gcongr
      exact norm_sub_le _ _
    _ = _ := by simp [one_div]
lemma exists_norm_completedRiemannZeta_vertical_le (x : ℝ)
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    ∃ C : ℝ, ∀ w : ℂ, w.re = x → ‖completedRiemannZeta w‖ ≤ C := by
  obtain ⟨C, _, hC⟩ := exists_norm_completedRiemannZeta₀_le x x
  refine ⟨C + |x|⁻¹ + |1 - x|⁻¹, fun w hw => ?_⟩
  apply (norm_completedRiemannZeta_le w).trans
  gcongr
  · exact hC w (by simp [hw]) (by simp [hw])
  · simpa [hw] using Complex.abs_re_le_norm w
  · simpa [hw] using Complex.abs_re_le_norm (1 - w)
lemma exists_norm_completedRiemannZeta_strip_le (a b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, a ≤ w.re → w.re ≤ b → 1 ≤ |w.im| →
      ‖completedRiemannZeta w‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_completedRiemannZeta₀_le a b
  refine ⟨C + 1 + 1, by positivity, fun w hwa hwb hwi => ?_⟩
  apply (norm_completedRiemannZeta_le w).trans
  have hn : 1 ≤ ‖w‖ := hwi.trans (Complex.abs_im_le_norm w)
  have hn' : 1 ≤ ‖1 - w‖ := by
    simpa using hwi.trans (by simpa using Complex.abs_im_le_norm (1 - w))
  have hi := inv_le_one_of_one_le₀ hn
  have hi' := inv_le_one_of_one_le₀ hn'
  linarith [hC w hwa hwb]
private lemma zeta_mul_Gamma_eq_completed (w : ℂ) (hwG : Complex.Gammaℝ w ≠ 0) :
    riemannZeta w * Complex.Gamma w =
      completedRiemannZeta w * Complex.Gammaℝ (w + 1) * (2 * Real.pi : ℂ) ^ w / 2 := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hwG (by simp [Complex.Gammaℝ_def, Complex.Gamma_zero])
  have hp : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hdup := Complex.Gammaℝ_mul_Gammaℝ_add_one w
  rw [Complex.Gammaℂ_def, Complex.cpow_neg] at hdup
  have hg : Complex.Gamma w = Complex.Gammaℝ w * Complex.Gammaℝ (w + 1) *
      (2 * Real.pi : ℂ) ^ w / 2 := by
    rw [hdup]
    field_simp
  rw [riemannZeta_def_of_ne_zero hw0, hg]
  field_simp
def gammaZetaBound (x : ℝ) : ℝ :=
  Real.pi ^ (-(x + 1) / 2) * Real.Gamma ((x + 1) / 2) * (2 * Real.pi) ^ x / 2
lemma gammaZetaBound_nonneg {x : ℝ} (hx : -1 < x) : 0 ≤ gammaZetaBound x := by
  unfold gammaZetaBound
  exact div_nonneg (mul_nonneg
    (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by linarith)).le) (by positivity))
    (by norm_num)
lemma continuousOn_gammaZetaBound : ContinuousOn gammaZetaBound (Ioi (-1)) := by
  unfold gammaZetaBound
  apply ContinuousOn.div_const
  apply ContinuousOn.mul
  · apply ContinuousOn.mul
    · exact (Real.continuous_const_rpow Real.pi_ne_zero).comp_continuousOn (by fun_prop)
    · exact Real.differentiableOn_Gamma_Ioi.continuousOn.comp (by fun_prop)
        (fun x hx => show 0 < (x + 1) / 2 by have hx' : -1 < x := hx; linarith)
  · exact (Real.continuous_const_rpow (by positivity)).continuousOn
lemma norm_zeta_mul_Gamma_le (w : ℂ) (hw : 0 < w.re) :
    ‖riemannZeta w * Complex.Gamma w‖ ≤ ‖completedRiemannZeta w‖ * gammaZetaBound w.re := by
  unfold gammaZetaBound
  rw [zeta_mul_Gamma_eq_completed w (Complex.Gammaℝ_ne_zero_of_re_pos hw),
    norm_div, norm_mul, norm_mul,
    Complex.Gammaℝ_def, norm_mul,
    show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), norm_ofNat]
  have hg := norm_Gamma_le_Gamma_re ((w + 1) / 2) (by simp; linarith)
  simp only [div_ofNat_re, add_re, one_re, neg_re] at *
  calc
    _ ≤ ‖completedRiemannZeta w‖ *
        (Real.pi ^ (-(w.re + 1) / 2) * Real.Gamma ((w.re + 1) / 2)) *
        (2 * Real.pi) ^ w.re / 2 := by gcongr
    _ = _ := by ring
private def gammaZetaDecayBound (x : ℝ) : ℝ :=
  Real.pi ^ (-(x + 1) / 2) * Real.Gamma ((x + 1) / 2 + 2) * (2 * Real.pi) ^ x / 2
private lemma exists_gammaZetaDecayBound_le (a b : ℝ) (ha : -5 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc a b, gammaZetaDecayBound x ≤ C := by
  have hc : ContinuousOn gammaZetaDecayBound (Icc a b) := by
    unfold gammaZetaDecayBound
    apply ContinuousOn.div_const
    apply ContinuousOn.mul
    · apply ContinuousOn.mul
      · exact (Real.continuous_const_rpow Real.pi_ne_zero).comp_continuousOn (by fun_prop)
      · exact Real.differentiableOn_Gamma_Ioi.continuousOn.comp (by fun_prop)
          (fun x hx => show 0 < (x + 1) / 2 + 2 by linarith [hx.1])
    · exact (Real.continuous_const_rpow (by positivity)).continuousOn
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hc
  exact ⟨max C 0, le_max_right _ _, fun x hx =>
    (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩
private lemma norm_zeta_mul_Gamma_le_div_norm_sq (s : ℂ) (hs : -1 < s.re)
    (hsG : Complex.Gammaℝ s ≠ 0) :
    ‖riemannZeta s * Complex.Gamma s‖ ≤
      ‖completedRiemannZeta s‖ * gammaZetaDecayBound s.re / ‖(s + 1) / 2‖ ^ 2 := by
  unfold gammaZetaDecayBound
  rw [zeta_mul_Gamma_eq_completed s hsG, norm_div, norm_mul, norm_mul,
    Complex.Gammaℝ_def, norm_mul,
    show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
    Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), norm_ofNat]
  have hg := norm_Gamma_le_div_norm_sq ((s + 1) / 2) (by simp; linarith)
  simp only [div_ofNat_re, add_re, one_re, neg_re] at *
  calc
    _ ≤ ‖completedRiemannZeta s‖ *
        (Real.pi ^ (-(s.re + 1) / 2) *
          (Real.Gamma ((s.re + 1) / 2 + 2) / ‖(s + 1) / 2‖ ^ 2)) *
        (2 * Real.pi) ^ s.re / 2 := by gcongr
    _ = _ := by ring
private lemma one_add_im_sq_le_eight_half_norm_sq (s : ℂ) (hs : 1 ≤ |s.im|) :
    1 + s.im ^ 2 ≤ 8 * ‖(s + 1) / 2‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [div_ofNat_re, div_ofNat_im, add_re, add_im, one_re, one_im, add_zero]
  nlinarith [sq_abs s.im, sq_nonneg (|s.im| - 1), sq_nonneg (s.re + 1)]
theorem exists_norm_zeta_mul_Gamma_le (a b : ℝ) (ha : -1 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖riemannZeta s * Complex.Gamma s‖ ≤ C / (1 + s.im ^ 2) := by
  obtain ⟨Cz, hCz0, hCz⟩ := exists_norm_completedRiemannZeta_strip_le a b
  obtain ⟨Cg, hCg0, hCg⟩ := exists_gammaZetaDecayBound_le a b (by linarith)
  refine ⟨8 * Cz * Cg, by positivity, fun s hsa hsb hsi => ?_⟩
  have hs : -1 < s.re := ha.trans_le hsa
  have hsim : s.im ≠ 0 := by intro h; norm_num [h] at hsi
  have hsG : Complex.Gammaℝ s ≠ 0 := by
    rw [ne_eq, Complex.Gammaℝ_eq_zero_iff]
    rintro ⟨n, rfl⟩
    exact hsim (by simp)
  have hG : 0 ≤ gammaZetaDecayBound s.re := by
    unfold gammaZetaDecayBound
    have := (Real.Gamma_pos_of_pos (show 0 < (s.re + 1) / 2 + 2 by linarith)).le
    positivity
  have hd := one_add_im_sq_le_eight_half_norm_sq s hsi
  have hn : 0 < ‖(s + 1) / 2‖ ^ 2 := by nlinarith [sq_nonneg s.im]
  calc
    _ ≤ ‖completedRiemannZeta s‖ * gammaZetaDecayBound s.re / ‖(s + 1) / 2‖ ^ 2 :=
      norm_zeta_mul_Gamma_le_div_norm_sq s hs hsG
    _ ≤ Cz * Cg / ‖(s + 1) / 2‖ ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul (hCz s hsa hsb hsi)
        (hCg _ ⟨hsa, hsb⟩) hG hCz0) hn.le
    _ ≤ 8 * Cz * Cg / (1 + s.im ^ 2) := by
      rw [div_le_div_iff₀ hn (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hd (mul_nonneg hCz0 hCg0)]
theorem exists_norm_zeta_mul_Gamma_mul_reflected_le (c a b : ℝ)
    (ha : -1 < a) (hcb : -1 < c - b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖(riemannZeta s * Complex.Gamma s) *
        (riemannZeta (c - s) * Complex.Gamma (c - s))‖ ≤ C / (1 + s.im ^ 2) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_zeta_mul_Gamma_le a b ha
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_norm_zeta_mul_Gamma_le (c - b) (c - a) hcb
  refine ⟨C₁ * C₂, mul_nonneg hC₁0 hC₂0, fun s hsa hsb hsi => ?_⟩
  have h₂ : ‖riemannZeta (c - s) * Complex.Gamma (c - s)‖ ≤ C₂ := by
    have h : ‖riemannZeta (c - s) * Complex.Gamma (c - s)‖ ≤
        C₂ / (1 + s.im ^ 2) := by
      simpa using hC₂ (c - s) (by simp; linarith) (by simp; linarith) (by simpa)
    exact h.trans (div_le_self hC₂0 (by nlinarith [sq_nonneg s.im]))
  calc
    _ = ‖riemannZeta s * Complex.Gamma s‖ *
        ‖riemannZeta (c - s) * Complex.Gamma (c - s)‖ := norm_mul _ _
    _ ≤ (C₁ / (1 + s.im ^ 2)) * C₂ :=
      mul_le_mul (hC₁ s hsa hsb hsi) h₂ (norm_nonneg _) (by positivity)
    _ = _ := by ring
end SIC
end
end

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology ENNReal
namespace SIC
private lemma betaMellin_image :
    (fun x : ℝ => x / (1 - x)) '' Ioo 0 1 = Ioi 0 := by
  ext t
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact div_pos hx.1 (sub_pos.mpr hx.2)
  · intro ht
    change 0 < t at ht
    have hden : 0 < 1 + t := by linarith
    refine ⟨t / (1 + t), ⟨div_pos ht hden, (div_lt_one hden).mpr ?_⟩, ?_⟩
    · linarith
    · field_simp
      ring
private lemma betaMellin_injOn :
    InjOn (fun x : ℝ => x / (1 - x)) (Ioo 0 1) := by
  intro x hx y hy hxy
  have h := (div_eq_div_iff (sub_pos.mpr hx.2).ne'
    (sub_pos.mpr hy.2).ne').mp hxy
  nlinarith
private lemma betaMellin_hasDerivAt (x : ℝ) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (fun y : ℝ => y / (1 - y)) ((1 - x)⁻¹ ^ 2) x := by
  convert! (hasDerivAt_id x).div ((hasDerivAt_id x).const_sub 1)
    (sub_pos.mpr hx.2).ne' using 1
  simp [id_eq, inv_pow]
private lemma betaMellin_integrand (s : ℂ) (x : ℝ) (hx : x ∈ Ioo 0 1) :
    |(1 - x)⁻¹ ^ 2| •
        ((↑(x / (1 - x)) : ℂ) ^ (s - 1) * (1 + (↑(x / (1 - x)) : ℂ))⁻¹ ^ 2) =
      (x : ℂ) ^ (s - 1) * (1 - x) ^ ((2 - s) - 1) := by
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1C : (1 - (x : ℂ)) ≠ 0 := by exact_mod_cast hx1.ne'
  rw [abs_of_nonneg (sq_nonneg _), Complex.real_smul, Complex.ofReal_pow,
    Complex.ofReal_inv, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg hx.1.le hx1.le]
  push_cast
  rw [show 2 - s - 1 = -(s - 1) by ring, Complex.cpow_neg]
  field_simp [hx1C]
  ring
private lemma hasMellin_one_add_inv_sq (s : ℂ) (hs : 0 < s.re) (hs2 : s.re < 2) :
    HasMellin (fun t : ℝ => (1 + (t : ℂ))⁻¹ ^ 2) s
      (Complex.Gamma s * Complex.Gamma (2 - s)) := by
  have hs' : 0 < (2 - s).re := by simp only [sub_re, re_ofNat]; linarith
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun y : ℝ => y / (1 - y)) ((1 - x)⁻¹ ^ 2) (Ioo 0 1) x :=
    fun x hx => (betaMellin_hasDerivAt x hx).hasDerivWithinAt
  have hbeta := Complex.betaIntegral_convergent hs hs'
  constructor
  · rw [MellinConvergent, ← betaMellin_image,
      integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
        hderiv betaMellin_injOn]
    refine ((hbeta.1.mono_set Ioo_subset_Ioc_self).congr_fun ?_ measurableSet_Ioo)
    intro x hx
    exact (betaMellin_integrand s x hx).symm
  · rw [mellin, ← betaMellin_image,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv betaMellin_injOn]
    simp_rw [smul_eq_mul]
    rw [setIntegral_congr_fun measurableSet_Ioo (betaMellin_integrand s)]
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      ← Complex.betaIntegral, Complex.betaIntegral_eq_Gamma_mul_div s (2 - s) hs hs']
    norm_num
private lemma add_inv_sq_eq_scaled (a : ℝ) (ha : 0 < a) :
    (fun t : ℝ => ((a : ℂ) + t)⁻¹ ^ 2) =
      fun t : ℝ => (a : ℂ)⁻¹ ^ 2 • (1 + (↑(a⁻¹ * t) : ℂ))⁻¹ ^ 2 := by
  funext t
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [show (a : ℂ) + t = (a : ℂ) * (1 + (↑(a⁻¹ * t) : ℂ)) by
    push_cast; field_simp]
  simp only [mul_inv, mul_pow, smul_eq_mul]
theorem hasMellin_add_inv_sq (a : ℝ) (ha : 0 < a) (s : ℂ)
    (hs : 0 < s.re) (hs2 : s.re < 2) :
    HasMellin (fun t : ℝ => ((a : ℂ) + t)⁻¹ ^ 2) s
      (Complex.Gamma s * Complex.Gamma (2 - s) * (a : ℂ) ^ (s - 2)) := by
  have hbase := hasMellin_one_add_inv_sq s hs hs2
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [add_inv_sq_eq_scaled a ha]
  constructor
  · exact ((MellinConvergent.comp_mul_left (inv_pos.mpr ha)).mpr hbase.1).const_smul _
  · rw [mellin_const_smul,
      mellin_comp_mul_left (fun t : ℝ => (1 + (t : ℂ))⁻¹ ^ 2) s (inv_pos.mpr ha), hbase.2]
    simp only [smul_eq_mul, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg ha.le,
      Complex.cpow_neg, inv_inv, Complex.cpow_sub _ _ haC, Complex.cpow_ofNat]
    ring
private lemma norm_mellin_add_inv_sq (a : ℝ) (ha : 0 < a) (s : ℂ)
    (t : ℝ) (ht : 0 < t) :
    ‖(t : ℂ) ^ (s - 1) * ((a : ℂ) + t)⁻¹ ^ 2‖ =
      ((t : ℂ) ^ ((s.re : ℂ) - 1) * ((a : ℂ) + t)⁻¹ ^ 2).re := by
  have hat : 0 < a + t := add_pos ha ht
  rw [norm_mul, norm_pow, norm_inv, ← Complex.ofReal_add,
    Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
    Real.norm_of_nonneg hat.le]
  rw [show (s.re : ℂ) - 1 = ((s.re - 1 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [sub_re, one_re]
private lemma integral_norm_mellin_add_inv_sq (a : ℝ) (ha : 0 < a) (s : ℂ)
    (hs : 0 < s.re) (hs2 : s.re < 2) :
    (∫ t : ℝ in Ioi 0, ‖(t : ℂ) ^ (s - 1) * ((a : ℂ) + t)⁻¹ ^ 2‖) =
      (Complex.Gamma (s.re : ℂ) * Complex.Gamma (2 - (s.re : ℂ))).re *
        a ^ (s.re - 2) := by
  have hreal := hasMellin_add_inv_sq a ha (s.re : ℂ) (by simpa) (by simpa)
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t (ht : t ∈ Ioi (0 : ℝ)) =>
    norm_mellin_add_inv_sq a ha s t (Set.mem_Ioi.mp ht))]
  have hint : IntegrableOn (fun t : ℝ =>
      (t : ℂ) ^ ((s.re : ℂ) - 1) * ((a : ℂ) + t)⁻¹ ^ 2) (Ioi 0) := hreal.1
  have hre : (∫ t : ℝ in Ioi 0,
      ((t : ℂ) ^ ((s.re : ℂ) - 1) * ((a : ℂ) + t)⁻¹ ^ 2).re) =
      (∫ t : ℝ in Ioi 0,
        (t : ℂ) ^ ((s.re : ℂ) - 1) * ((a : ℂ) + t)⁻¹ ^ 2).re := by
    simpa only [RCLike.re_to_complex] using integral_re hint
  rw [hre, show (∫ t : ℝ in Ioi 0,
      (t : ℂ) ^ ((s.re : ℂ) - 1) * ((a : ℂ) + t)⁻¹ ^ 2) =
      Complex.Gamma (s.re : ℂ) * Complex.Gamma (2 - (s.re : ℂ)) *
        (a : ℂ) ^ ((s.re : ℂ) - 2) from hreal.2]
  rw [show (s.re : ℂ) - 2 = ((s.re - 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow ha.le, mul_re]
  simp
private lemma summable_integral_norm_mellin_inv_sq (s : ℂ)
    (hs : 0 < s.re) (hs1 : s.re < 1) :
    Summable (fun n : ℕ => ∫ t : ℝ in Ioi 0,
      ‖(t : ℂ) ^ (s - 1) * (((n + 1 : ℕ) : ℂ) + t)⁻¹ ^ 2‖) := by
  have hp : Summable (fun n : ℕ => (n : ℝ) ^ (s.re - 2)) := by
    rw [Real.summable_nat_rpow]
    linarith
  have hshift : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (s.re - 2)) :=
    (summable_nat_add_iff 1).mpr hp
  apply (hshift.mul_left
    (Complex.Gamma (s.re : ℂ) * Complex.Gamma (2 - (s.re : ℂ))).re).congr
  intro n
  exact (integral_norm_mellin_add_inv_sq ((n + 1 : ℕ) : ℝ)
    (by positivity) s hs (by linarith)).symm
private lemma integrable_tsum_of_integral_norm {F : ℕ → ℝ → ℂ} {μ : Measure ℝ}
    (hF : ∀ n, Integrable (F n) μ)
    (hsum : Summable (fun n => ∫ t, ‖F n t‖ ∂μ)) :
    Integrable (fun t => ∑' n, F n t) μ := by
  refine ⟨AEStronglyMeasurable.tsum (fun n => (hF n).aestronglyMeasurable), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  calc
    (∫⁻ t, ‖∑' n, F n t‖ₑ ∂μ) ≤ ∫⁻ t, ∑' n, ‖F n t‖ₑ ∂μ :=
      lintegral_mono (fun _ => eNorm_tsum_le_tsum_eNorm)
    _ = ∑' n, ∫⁻ t, ‖F n t‖ₑ ∂μ :=
      lintegral_tsum (fun n => (hF n).aestronglyMeasurable.eNorm)
    _ < ∞ := by
      simp_rw [← ofReal_integral_norm_eq_lintegral_eNorm (hF _)]
      exact hsum.tsum_ofReal_lt_top
private lemma hasSum_mellin_trigamma_kernel (s : ℂ) (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => (t : ℂ) ^ (s - 1) * (((n + 1 : ℕ) : ℂ) + t)⁻¹ ^ 2)
      ((t : ℂ) ^ (s - 1) * (deriv Complex.digamma (t : ℂ) - (t : ℂ)⁻¹ ^ 2)) := by
  have htail := (hasSum_nat_add_iff' 1).mpr
    (hasSum_trigamma_series (t : ℂ) (by simpa))
  simpa only [Finset.sum_range_one, Nat.cast_zero, add_zero, add_comm (t : ℂ), zero_add] using
    htail.mul_left ((t : ℂ) ^ (s - 1))
private lemma hasSum_mellin_inv_sq_integrals (s : ℂ) (hs : 0 < s.re) (hs1 : s.re < 1) :
    HasSum (fun n : ℕ => ∫ t : ℝ in Ioi 0,
      (t : ℂ) ^ (s - 1) * (((n + 1 : ℕ) : ℂ) + t)⁻¹ ^ 2)
      (riemannZeta (2 - s) * Complex.Gamma s * Complex.Gamma (2 - s)) := by
  have hs' : 1 < (2 - s).re := by simp only [sub_re, re_ofNat]; linarith
  have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ (2 - s)) :=
    Complex.summable_one_div_nat_cpow.mpr hs'
  have hzeta : HasSum (fun n : ℕ => (((n + 1 : ℕ) : ℂ) ^ (s - 2)))
      (riemannZeta (2 - s)) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs']
    simpa only [show s - 2 = -(2 - s) by ring, Complex.cpow_neg, one_div,
      Nat.cast_add, Nat.cast_one] using ((summable_nat_add_iff 1).mpr hsum).hasSum
  have hterm (n : ℕ) : (∫ t : ℝ in Ioi 0,
      (t : ℂ) ^ (s - 1) * (((n + 1 : ℕ) : ℂ) + t)⁻¹ ^ 2) =
      Complex.Gamma s * Complex.Gamma (2 - s) * (((n + 1 : ℕ) : ℂ) ^ (s - 2)) := by
    simpa only [mellin, smul_eq_mul, Complex.ofReal_natCast] using
      (hasMellin_add_inv_sq ((n + 1 : ℕ) : ℝ) (by positivity) s hs (by linarith)).2
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    (hzeta.mul_left (Complex.Gamma s * Complex.Gamma (2 - s))).congr_fun hterm
theorem hasMellin_trigamma_sub_inv_sq (s : ℂ) (hs : 0 < s.re) (hs1 : s.re < 1) :
    HasMellin (fun t : ℝ => deriv Complex.digamma (t : ℂ) - (t : ℂ)⁻¹ ^ 2) s
      (riemannZeta (2 - s) * Complex.Gamma s * Complex.Gamma (2 - s)) := by
  let F (n : ℕ) (t : ℝ) : ℂ :=
    (t : ℂ) ^ (s - 1) * (((n + 1 : ℕ) : ℂ) + t)⁻¹ ^ 2
  have hint : ∀ n, IntegrableOn (F n) (Ioi 0) := fun n =>
    (hasMellin_add_inv_sq ((n + 1 : ℕ) : ℝ) (by positivity) s hs (by linarith)).1
  have hnorm := summable_integral_norm_mellin_inv_sq s hs hs1
  have heq : EqOn (fun t => ∑' n, F n t)
      (fun t : ℝ => (t : ℂ) ^ (s - 1) *
        (deriv Complex.digamma (t : ℂ) - (t : ℂ)⁻¹ ^ 2)) (Ioi 0) :=
    fun t ht => (hasSum_mellin_trigamma_kernel s t ht).tsum_eq
  constructor
  · exact IntegrableOn.congr_fun (integrable_tsum_of_integral_norm hint hnorm)
      heq measurableSet_Ioi
  · change (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (s - 1) *
        (deriv Complex.digamma (t : ℂ) - (t : ℂ)⁻¹ ^ 2)) = _
    rw [← setIntegral_congr_fun measurableSet_Ioi heq]
    exact (hasSum_integral_of_summable_integral_norm hint hnorm).unique
      (hasSum_mellin_inv_sq_integrals s hs hs1)
end SIC
end
end

section
noncomputable section
open Complex Filter Topology
namespace SIC
theorem tendsto_add_const_nhdsNE (c z : ℂ) :
    Tendsto (fun ζ : ℂ => ζ + c) (𝓝[≠] z) (𝓝[≠] (z + c)) := by
  change Filter.map (fun ζ : ℂ => ζ + c) (𝓝[≠] z) ≤ 𝓝[≠] (z + c)
  exact le_of_eq ((Homeomorph.addRight c).map_punctured_nhds_eq z)
theorem eventuallyEq_comp_add_const_nhdsNE {f g : ℂ → ℂ} {z c : ℂ}
    (h : f =ᶠ[𝓝[≠] (z + c)] g) :
    (fun w => f (w + c)) =ᶠ[𝓝[≠] z] fun w => g (w + c) := by
  simpa only [Function.comp_def] using h.comp_tendsto (tendsto_add_const_nhdsNE c z)
theorem eq_of_eventuallyEq_nhdsNE_of_continuousAt {f g : ℂ → ℂ} {z : ℂ}
    (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (h : f =ᶠ[𝓝[≠] z] g) : f z = g z := by
  exact tendsto_nhds_unique_of_eventuallyEq
    (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) h
private lemma eventuallyEq_add_neg_of_add {ι : Type*} [AddCommGroup ι]
    (F : ι → ℂ → ℂ) (c : ℂ) (v : ι)
    (h : ∀ p z, (fun w => F p (w + c)) =ᶠ[𝓝[≠] z] F (p + v))
    (p : ι) (z : ℂ) :
    (fun w => F p (w - c)) =ᶠ[𝓝[≠] z] F (p - v) := by
  have hs := eventuallyEq_comp_add_const_nhdsNE (c := -c) (h (p - v) (z - c))
  simpa [sub_eq_add_neg, add_assoc] using hs.symm
lemma eventuallyEq_add_int_mul_of_add {ι : Type*} [AddCommGroup ι]
    (F : ι → ℂ → ℂ) (c : ℂ) (v : ι)
    (h : ∀ p z, (fun w => F p (w + c)) =ᶠ[𝓝[≠] z] F (p + v))
    (k : ℤ) (p : ι) (z : ℂ) :
    (fun w => F p (w + (k : ℂ) * c)) =ᶠ[𝓝[≠] z] F (p + k • v) := by
  induction k using Int.induction_on generalizing p z with
  | zero => simp
  | succ i hi =>
    have hs := eventuallyEq_comp_add_const_nhdsNE (c := (i : ℂ) * c)
      (h p (z + (i : ℂ) * c))
    have ht := hs.trans (hi (p + v) z)
    simpa [add_mul, add_zsmul, add_assoc, add_left_comm, add_comm] using ht
  | pred i hi =>
    have hs := eventuallyEq_comp_add_const_nhdsNE (c := (-((i : ℂ) * c)))
      (eventuallyEq_add_neg_of_add F c v h p (z - (i : ℂ) * c))
    have hi' : (fun w => F (p - v) (w - (i : ℂ) * c)) =ᶠ[𝓝[≠] z]
        F (p - v + (-(i : ℤ)) • v) := by
      simpa only [Int.cast_neg, Int.cast_natCast, neg_mul, sub_eq_add_neg] using hi (p - v) z
    have ht := hs.trans hi'
    simpa [sub_eq_add_neg, add_mul, add_zsmul, add_assoc, add_left_comm, add_comm]
      using ht
theorem eventually_exp_affine_ne_nhdsNE (A B c z : ℂ) (hA : A ≠ 0) :
    ∀ᶠ ζ in 𝓝[≠] z, Complex.exp (A * ζ + B) ≠ c := by
  have hlin : HasDerivAt (fun ζ : ℂ => A * ζ + B) A z := by
    convert ((hasDerivAt_id z).const_mul A).add_const B using 1 <;> simp
  have hexp : HasDerivAt (fun ζ : ℂ => Complex.exp (A * ζ + B))
      (Complex.exp (A * z + B) * A) z := by
    simpa only [Function.comp_def] using (Complex.hasDerivAt_exp (A * z + B)).comp z hlin
  exact hexp.eventually_ne (mul_ne_zero (Complex.exp_ne_zero _) hA)
theorem eventually_exp_two_pi_I_affine_ne_one_nhdsNE (A B z : ℂ) (hA : A ≠ 0) :
    ∀ᶠ ζ in 𝓝[≠] z, Complex.exp (2 * Real.pi * I * (A * ζ + B)) ≠ 1 := by
  have hC : (2 * Real.pi * I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) I_ne_zero
  simpa only [mul_add, mul_assoc] using
    (eventually_exp_affine_ne_nhdsNE ((2 * Real.pi * I) * A)
      ((2 * Real.pi * I) * B) 1 z (mul_ne_zero hC hA))
end SIC
end
end

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
theorem verticalIntegrable_mul_cpow {F : ℂ → ℂ} {σ : ℝ}
    (hF : VerticalIntegrable F σ) (t : ℝ) (ht : 0 < t) :
    VerticalIntegrable (fun s => F s * (t : ℂ) ^ (-s)) σ := by
  have hc : Continuous (fun y : ℝ => (t : ℂ) ^ (-((σ : ℂ) + y * I))) :=
    Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr ht.ne'))
  exact hF.mul_bdd hc.aestronglyMeasurable (c := t ^ (-σ)) (by
    filter_upwards with y
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht]
    simp)
private lemma integrable_mellinInv_kernel_prod {F : ℂ → ℂ} {σ : ℝ}
    (hσ : σ < 1) (hF : VerticalIntegrable F σ) (t : ℝ) :
    Integrable (fun p : ℝ × ℝ =>
      (p.1 : ℂ) ^ (-((σ : ℂ) + p.2 * I)) * F (σ + p.2 * I))
      ((volume.restrict (Ioc 0 t)).prod volume) := by
  have hr : IntegrableOn (fun x : ℝ => x ^ (-σ)) (Ioc 0 t) :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -σ)).1
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ =>
      Complex.exp (-((σ : ℂ) + p.2 * I) * Real.log p.1) * F (σ + p.2 * I))
      ((volume.restrict (Ioc 0 t)).prod volume) := by
    apply AEStronglyMeasurable.mul _ hF.aestronglyMeasurable.comp_snd
    exact (show Measurable (fun p : ℝ × ℝ =>
      Complex.exp (-((σ : ℂ) + p.2 * I) * Real.log p.1)) by fun_prop).aestronglyMeasurable
  have he : (fun p : ℝ × ℝ =>
      Complex.exp (-((σ : ℂ) + p.2 * I) * Real.log p.1) * F (σ + p.2 * I)) =ᵐ[
      (volume.restrict (Ioc 0 t)).prod volume] (fun p : ℝ × ℝ =>
      (p.1 : ℂ) ^ (-((σ : ℂ) + p.2 * I)) * F (σ + p.2 * I)) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioc)] with p hp
    have hx : p.1 ∈ Ioc 0 t := hp
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.1.ne'),
      Complex.ofReal_log hx.1.le]
    congr 2
    exact mul_comm _ _
  apply ((hr.mul_prod hF.norm).mono' (hm.congr he) ?_)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with p hp
  have hx : p.1 ∈ Ioc 0 t := hp
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1]
  simp
theorem mellinInv_reflection {F : ℂ → ℂ} (c : ℝ)
    (hF : ∀ s : ℂ, F (c - s) = F s) (σ t : ℝ) (ht : 0 < t) :
    mellinInv (c - σ) F t = (t : ℂ) ^ (-(c : ℂ)) * mellinInv σ F t⁻¹ := by
  have hp (s : ℂ) : (t : ℂ) ^ (-(c - s)) =
      (t : ℂ) ^ (-(c : ℂ)) * ((t⁻¹ : ℝ) : ℂ) ^ (-s) := by
    rw [show -((c : ℂ) - s) = -(c : ℂ) + s by ring,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'),
      ofReal_inv, Complex.inv_cpow_ofReal_nonneg ht.le]
    simp only [Complex.cpow_neg, inv_inv]
  simp only [mellinInv, smul_eq_mul, Complex.real_smul]
  rw [← integral_neg_eq_self (fun y : ℝ =>
    (t : ℂ) ^ (-((c - σ : ℝ) + y * I)) * F ((c - σ : ℝ) + y * I))]
  have he (y : ℝ) : ((c - σ : ℝ) : ℂ) + (-y : ℝ) * I = c - ((σ : ℂ) + y * I) := by
    push_cast
    ring
  simp_rw [he, hF, hp]
  simp only [mul_assoc, integral_const_mul]
  ring
theorem integral_mellinInv_zero_to {F : ℂ → ℂ} {σ : ℝ}
    (hσ : σ < 1) (hF : VerticalIntegrable F σ) (t : ℝ) (ht : 0 < t) :
    (∫ x : ℝ in 0..t, mellinInv σ F x) =
      (t : ℂ) * mellinInv σ (fun s => F s / (1 - s)) t := by
  simp only [mellinInv, smul_eq_mul, Complex.real_smul]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le ht.le,
    integral_integral_swap (integrable_mellinInv_kernel_prod hσ hF t)]
  have hi (y : ℝ) : (∫ x : ℝ in Ioc 0 t,
      (x : ℂ) ^ (-((σ : ℂ) + y * I)) * F (σ + y * I)) =
      (t : ℂ) * ((t : ℂ) ^ (-((σ : ℂ) + y * I)) *
        (F (σ + y * I) / (1 - ((σ : ℂ) + y * I)))) := by
    rw [integral_mul_const, ← intervalIntegral.integral_of_le ht.le,
      integral_cpow (Or.inl (by simp; linarith))]
    have hn : -((σ : ℂ) + y * I) + 1 ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
    rw [Complex.ofReal_zero, Complex.zero_cpow hn, sub_zero,
      Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht.ne'), Complex.cpow_one]
    ring
  simp_rw [hi]
  rw [integral_const_mul]
  ring
end SIC
end
end

section
noncomputable section
open Complex MeasureTheory
namespace SIC
private lemma hasSum_nat_add_one_cpow_neg (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (((n + 1 : ℕ) : ℂ) ^ (-s))) (riemannZeta s) := by
  have hsum := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  simpa only [Complex.cpow_neg, one_div, Nat.cast_add, Nat.cast_one] using hsum.hasSum
private lemma summable_nat_add_one_rpow_neg (σ : ℝ) (hσ : 1 < σ) :
    Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-σ))) := by
  exact (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
private lemma norm_riemannZeta_vertical_le (σ : ℝ) (hσ : 1 < σ) (y : ℝ) :
    ‖riemannZeta ((σ : ℂ) + y * I)‖ ≤
      ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (-σ)) := by
  have hs : 1 < ((σ : ℂ) + y * I).re := by simpa using hσ
  rw [← (hasSum_nat_add_one_cpow_neg _ hs).tsum_eq]
  have hn (n : ℕ) : ‖(((n + 1 : ℕ) : ℂ) ^ (-((σ : ℂ) + y * I)))‖ =
      ((n + 1 : ℕ) : ℝ) ^ (-σ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    simp
  simpa only [hn] using norm_tsum_le_tsum_norm
    ((summable_nat_add_one_rpow_neg σ hσ).congr (fun n => (hn n).symm))
theorem verticalIntegrable_riemannZeta_mul {F : ℂ → ℂ} {σ : ℝ}
    (hσ : 1 < σ) (hF : VerticalIntegrable F σ) :
    VerticalIntegrable (fun s => riemannZeta s * F s) σ := by
  have hc : Continuous (fun y : ℝ => riemannZeta ((σ : ℂ) + y * I)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have hs : (σ : ℂ) + y * I ≠ 1 := by
      intro h
      have := congrArg Complex.re h
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        zero_mul, sub_self, add_zero, one_re] at this
      linarith
    exact (differentiableAt_riemannZeta hs).continuousAt.comp
      (f := fun y : ℝ => (σ : ℂ) + y * I) (by fun_prop)
  simpa only [VerticalIntegrable, mul_comm] using
    hF.mul_bdd hc.aestronglyMeasurable
      (Filter.Eventually.of_forall (norm_riemannZeta_vertical_le σ hσ))
private lemma integrable_mellinInv_kernel {F : ℂ → ℂ} {σ : ℝ}
    (hF : VerticalIntegrable F σ) (t : ℝ) (ht : 0 < t) :
    Integrable (fun y : ℝ => (t : ℂ) ^ (-((σ : ℂ) + y * I)) * F (σ + y * I)) := by
  simpa only [VerticalIntegrable, mul_comm] using verticalIntegrable_mul_cpow hF t ht
private lemma integral_norm_mellinInv_kernel (F : ℂ → ℂ) (σ t : ℝ) (ht : 0 < t) :
    (∫ y : ℝ, ‖(t : ℂ) ^ (-((σ : ℂ) + y * I)) * F (σ + y * I)‖) =
      t ^ (-σ) * ∫ y : ℝ, ‖F (σ + y * I)‖ := by
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, neg_re, add_re,
    ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_self, add_zero]
  exact integral_const_mul _ _
private lemma summable_integral_norm_mellinInv_nat_mul (F : ℂ → ℂ) (σ : ℝ)
    (hσ : 1 < σ) (t : ℝ) (ht : 0 < t) :
    Summable (fun n : ℕ => ∫ y : ℝ,
      ‖((((n + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) ^ (-((σ : ℂ) + y * I)) * F (σ + y * I)‖) := by
  have h := (summable_nat_add_one_rpow_neg σ hσ).mul_right
    (t ^ (-σ) * ∫ y : ℝ, ‖F (σ + y * I)‖)
  apply h.congr
  intro n
  rw [integral_norm_mellinInv_kernel F σ _ (mul_pos (by positivity) ht),
    Real.mul_rpow (by positivity) ht.le, mul_assoc]
private lemma hasSum_mellinInv_nat_mul_kernel (F : ℂ → ℂ) (s : ℂ) (hs : 1 < s.re)
    (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ =>
      ((((n + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) ^ (-s) * F s)
      ((t : ℂ) ^ (-s) * (riemannZeta s * F s)) := by
  have hterm (n : ℕ) :
      ((((n + 1 : ℕ) : ℝ) * t : ℝ) : ℂ) ^ (-s) * F s =
        (((n + 1 : ℕ) : ℂ) ^ (-s)) * ((t : ℂ) ^ (-s) * F s) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (by positivity) ht.le]
    simp only [Complex.ofReal_natCast, mul_assoc]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using
    ((hasSum_nat_add_one_cpow_neg s hs).mul_right ((t : ℂ) ^ (-s) * F s)).congr_fun hterm
theorem hasSum_mellinInv_nat_mul {F : ℂ → ℂ} {σ : ℝ}
    (hσ : 1 < σ) (hF : VerticalIntegrable F σ) (t : ℝ) (ht : 0 < t) :
    HasSum (fun n : ℕ => mellinInv σ F (((n + 1 : ℕ) : ℝ) * t))
      (mellinInv σ (fun s => riemannZeta s * F s) t) := by
  have h := hasSum_integral_of_summable_integral_norm
    (fun n : ℕ => integrable_mellinInv_kernel hF (((n + 1 : ℕ) : ℝ) * t)
      (mul_pos (by positivity) ht))
    (summable_integral_norm_mellinInv_nat_mul F σ hσ t ht)
  have heq (y : ℝ) := (hasSum_mellinInv_nat_mul_kernel F (σ + y * I)
    (by simpa using hσ) t ht).tsum_eq
  simp_rw [heq] at h
  simpa only [mellinInv, smul_eq_mul, Complex.real_smul] using
    h.mul_left ((1 / (2 * Real.pi) : ℝ) : ℂ)
end SIC
end
end
