import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothLeftContourBound
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteZeroPolynomialLogDerivative
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterFullPrimeCells
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WeightedRieszRectangle
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.FiniteLaplaceDensity
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothTruncatedContour
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SparseNumericalContradiction
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PositiveFourierCutoff
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticLogFourierEnvelope
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingHarmonicKeyMass

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothRightContour.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Filter
open scoped Topology BigOperators

noncomputable def rightContourIntegrand (χ : PrimitiveComplexCharacter) (X t : ℝ) : ℂ :=
  (-deriv χ.L (primeMellinLine t) / χ.L (primeMellinLine t)) * primeVerticalWeight X t

theorem character_logDeriv_re_two_bound : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (s : ℂ), s.re = 2 → ‖logDeriv χ.L s‖ ≤ C := by
  let f : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  let C : ℝ := ∑' n, ‖LSeries.term f (2 : ℂ) n‖
  have hsum : LSeriesSummable f (2 : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  have hC : 0 ≤ C := tsum_nonneg (fun _ => norm_nonneg _)
  refine ⟨C + 1, by positivity, ?_⟩
  intro χ s hs
  have hcs : LSeriesSummable (characterMangoldtCoefficient χ) s :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ.character (by rw [hs]; norm_num)
  have hterm (n : ℕ) : ‖LSeries.term (characterMangoldtCoefficient χ) s n‖ ≤
      ‖LSeries.term f (2 : ℂ) n‖ := by
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hs]
    rw [show (2 : ℂ).re = (2 : ℝ) by norm_num]
    split_ifs with hn
    · exact le_rfl
    · apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      dsimp only [characterMangoldtCoefficient, f]
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.character.norm_le_one _)
  calc
    ‖logDeriv χ.L s‖ = ‖LSeries (characterMangoldtCoefficient χ) s‖ := by
      rw [χ.mangoldt_LSeries_eq s (by rw [hs]; norm_num), logDeriv_apply, neg_div, norm_neg]
    _ ≤ ∑' n, ‖LSeries.term (characterMangoldtCoefficient χ) s n‖ :=
      norm_tsum_le_tsum_norm hcs.norm
    _ ≤ C := hcs.norm.tsum_le_tsum hterm hsum.norm
    _ ≤ C + 1 := by linarith

theorem rightContourIntegrand_integrable (χ : PrimitiveComplexCharacter) (X : ℝ)
    (hX : 0 < X) : Integrable (rightContourIntegrand χ X) := by
  obtain ⟨C, hC, hbound⟩ := character_logDeriv_re_two_bound
  have hcn : Continuous (rightContourIntegrand χ X) := by
    have hL : Continuous χ.L := continuous_iff_continuousAt.mpr
      (fun z => (χ.L_analytic z).continuousAt)
    have hL' : Continuous (deriv χ.L) := continuous_iff_continuousAt.mpr
      (fun z => (χ.L_analytic z).deriv.continuousAt)
    have hn (t : ℝ) : χ.L (primeMellinLine t) ≠ 0 :=
      χ.L_ne_zero_one_le_re _ (by simp)
    exact ((hL'.comp primeMellinLine_continuous).neg.div
      (hL.comp primeMellinLine_continuous) hn).mul (primeVerticalWeight_continuous X hX)
  apply ((primeVerticalWeight_integrable X hX).norm.const_mul C).mono' hcn.aestronglyMeasurable
  filter_upwards with t
  rw [rightContourIntegrand, norm_mul]
  have hn : ‖-deriv χ.L (primeMellinLine t) / χ.L (primeMellinLine t)‖ =
      ‖logDeriv χ.L (primeMellinLine t)‖ := by simp [logDeriv_apply, neg_div]
  rw [hn]
  exact mul_le_mul_of_nonneg_right (hbound χ _ (by simp)) (norm_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterGammaGrowthSequence.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter
open scoped Topology Classical

noncomputable def characterGammaSample (χ : PrimitiveComplexCharacter) (n : ℕ) : ℂ :=
  if χ.character.Even then 2 * ((n : ℂ) + 1) else 2 * (n : ℂ) + 1

theorem characterGammaSample_re_lower (χ : PrimitiveComplexCharacter) (n : ℕ) :
    2 * (n : ℝ) + 1 ≤ (characterGammaSample χ n).re := by
  unfold characterGammaSample
  split_ifs <;> simp
  linarith

theorem gammaReal_logDeriv_double_nat (n : ℕ) :
    logDeriv Complex.Gammaℝ (2 * ((n : ℂ) + 1)) =
      ((-Real.eulerMascheroniConstant + (harmonic n : ℝ) - Real.log Real.pi) / 2 : ℝ) := by
  have harg : 2 * ((n : ℂ) + 1) / 2 = (n : ℂ) + 1 := by ring
  have hn : ∀ k : ℕ, (n : ℂ) + 1 ≠ -(k : ℂ) := by
    intro k hk
    have hh := congrArg Complex.re hk
    simp only [add_re, natCast_re, one_re, neg_re] at hh
    have := Nat.cast_nonneg (α := ℝ) n
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  rw [gammaReal_logDeriv _ (by rwa [harg]), harg, Complex.digamma_def,
    gamma_logDeriv_nat, ← Complex.ofReal_log Real.pi_pos.le]
  push_cast
  rfl

theorem characterGamma_logDeriv_sample (χ : PrimitiveComplexCharacter) (n : ℕ) :
    logDeriv (DirichletCharacter.gammaFactor χ.character) (characterGammaSample χ n) =
      ((-Real.eulerMascheroniConstant + (harmonic n : ℝ) - Real.log Real.pi) / 2 : ℝ) := by
  by_cases hc : χ.character.Even
  · rw [show DirichletCharacter.gammaFactor χ.character = Complex.Gammaℝ from
      funext (fun u => by simp [DirichletCharacter.gammaFactor, hc])]
    simpa [characterGammaSample, hc] using gammaReal_logDeriv_double_nat n
  · have he : DirichletCharacter.gammaFactor χ.character =
        Complex.Gammaℝ ∘ (fun u : ℂ => u + 1) := by
      funext u
      simp [DirichletCharacter.gammaFactor, hc]
    rw [he]
    simp only [characterGammaSample, hc, ↓reduceIte]
    have ha : 2 * (n : ℂ) + 1 + 1 = 2 * ((n : ℂ) + 1) := by ring
    have hreg : ∀ k : ℕ, (2 * (n : ℂ) + 1 + 1) / 2 ≠ -(k : ℂ) := by
      intro k hk
      have hh := congrArg Complex.re hk
      norm_num at hh
      have := Nat.cast_nonneg (α := ℝ) n
      have := Nat.cast_nonneg (α := ℝ) k
      linarith
    rw [logDeriv_comp (g := fun u : ℂ => u + 1) (x := 2 * (n : ℂ) + 1)
      (gammaReal_differentiableAt _ hreg)
      (differentiableAt_id.add_const (1 : ℂ))]
    simpa only [deriv_add_const, deriv_id'', mul_one, ha] using gammaReal_logDeriv_double_nat n

theorem characterGamma_logDeriv_sample_re_tendsto (χ : PrimitiveComplexCharacter) :
    Tendsto (fun n => (logDeriv (DirichletCharacter.gammaFactor χ.character)
      (characterGammaSample χ n)).re) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  have hh := gamma_logDeriv_nat_re_tendsto.eventually_ge_atTop (2 * b + Real.log Real.pi)
  filter_upwards [hh] with n hn
  rw [characterGamma_logDeriv_sample]
  rw [gamma_logDeriv_nat] at hn
  simp only [add_re, neg_re, ofReal_re] at hn ⊢
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszNegativeTail.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set

theorem rightRieszIntegrand_negative_tail : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (X σ T : ℝ), 0 < X → 1 < σ → σ ≤ 2 → 0 < T →
      ‖∫ t in Iic (-T), rightRieszIntegrand χ X σ t‖ ≤
        (1 / (σ - 1) + C) * X ^ σ / T := by
  obtain ⟨C, hC, hb⟩ := character_logDeriv_right_pole_bound
  refine ⟨C, hC, ?_⟩
  intro χ X σ T hX hσ hσ2 hT
  rw [← integral_comp_neg_Ioi T (rightRieszIntegrand χ X σ)]
  let K := (1 / (σ - 1) + C) * X ^ σ
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hg : IntegrableOn (fun t : ℝ => K * t ^ (-(2 : ℝ))) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul K
  have hn : ‖∫ t in Ioi T, rightRieszIntegrand χ X σ (-t)‖ ≤
      ∫ t in Ioi T, K * t ^ (-(2 : ℝ)) := by
    apply norm_integral_le_of_norm_le hg
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have htp : 0 < t := hT.trans ht
    have hlog := hb χ (rieszMellinLine σ (-t)) (by simpa using hσ) (by simpa using hσ2)
    simp only [rieszMellinLine_re] at hlog
    have hkernel := rieszMellinKernel_im_bound (rieszMellinLine σ (-t)) (by simpa [rieszMellinLine, abs_neg, abs_of_pos htp] using htp)
    simp only [rieszMellinLine, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
      zero_add, abs_neg, abs_of_pos htp] at hkernel
    rw [rightRieszIntegrand, norm_mul, norm_neg, rieszVerticalWeight_norm X σ (-t) hX]
    calc
      _ ≤ (1 / (σ - 1) + C) * (X ^ σ * (1 / t ^ 2)) := by
        exact mul_le_mul hlog (mul_le_mul_of_nonneg_left hkernel (Real.rpow_nonneg hX.le _))
          (by positivity) (by positivity)
      _ = K * t ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg htp.le, Real.rpow_two]
        dsimp [K]
        ring
  apply hn.trans_eq
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hT]
  norm_num only [neg_add_cancel_left, neg_div_neg_eq, div_one, Real.rpow_neg_one]
  dsimp [K]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszTruncation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set
open scoped Interval

theorem rightRieszIntegrand_integrable (χ : PrimitiveComplexCharacter)
    (X b : ℝ) (hX : 0 < X) (hb : 1 < b) (hb2 : b ≤ 2) :
    Integrable (rightRieszIntegrand χ X b) := by
  obtain ⟨C, hC, hbound⟩ := character_logDeriv_right_pole_bound
  have hcL : Continuous χ.L := continuous_iff_continuousAt.mpr
    (fun s => (χ.L_analytic s).continuousAt)
  have hcD : Continuous (deriv χ.L) := continuous_iff_continuousAt.mpr
    (fun s => (χ.L_analytic s).deriv.continuousAt)
  have hn (t : ℝ) : χ.L (rieszMellinLine b t) ≠ 0 :=
    χ.L_ne_zero_one_le_re _ (by simpa using hb.le)
  have hcont : Continuous (rightRieszIntegrand χ X b) := by
    change Continuous (fun t => -(deriv χ.L (rieszMellinLine b t) /
      χ.L (rieszMellinLine b t)) * rieszVerticalWeight X b t)
    exact ((hcD.comp (rieszMellinLine_continuous b)).div
      (hcL.comp (rieszMellinLine_continuous b)) hn).neg.mul
      (rieszVerticalWeight_continuous X b hX (by linarith))
  apply ((rieszVerticalWeight_integrable X b hX hb.le).norm.const_mul
    (1 / (b - 1) + C)).mono' hcont.aestronglyMeasurable
  filter_upwards with t
  rw [rightRieszIntegrand, norm_mul, norm_neg]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [rieszMellinLine_re] using hbound χ (rieszMellinLine b t)
    (by simpa using hb) (by simpa using hb2)

theorem integral_three_parts (f : ℝ → ℂ) (hf : Integrable f) (T : ℝ) :
    (∫ t : ℝ, f t) = (∫ t in Iic (-T), f t) + (∫ t in -T..T, f t) +
      (∫ t in Ioi T, f t) := by
  have hfull := intervalIntegral.integral_Iic_add_Ioi (b := T) hf.integrableOn hf.integrableOn
  have hseg := intervalIntegral.integral_Iic_sub_Iic (a := -T) (b := T)
    hf.integrableOn hf.integrableOn
  linear_combination hseg - hfull

theorem characterRieszMean_truncation : ∃ C : ℝ, 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (X b T : ℝ), 0 < X → 1 < b → b ≤ 2 → 0 < T →
      ‖characterRieszMean χ X‖ ≤
        ‖∫ t in -T..T, rightRieszIntegrand χ X b t‖ +
          2 * (1 / (b - 1) + C) * X ^ b / T := by
  obtain ⟨C1, hC1, hpos⟩ := rightRieszIntegrand_tail
  obtain ⟨C2, hC2, hneg⟩ := rightRieszIntegrand_negative_tail
  refine ⟨C1 + C2, by positivity, ?_⟩
  intro χ X b T hX hb hb2 hT
  have hp := hpos χ X b T hX hb hb2 hT
  have hn := hneg χ X b T hX hb hb2 hT
  have hf := rightRieszIntegrand_integrable χ X b hX hb hb2
  have hnorm : ‖characterRieszMean χ X‖ ≤ ‖∫ t : ℝ, rightRieszIntegrand χ X b t‖ := by
    rw [characterRieszMean_eq_vertical_logDerivative χ X b hX hb, norm_mul]
    have hc : ‖((1 / (2 * Real.pi) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr (by linarith [Real.pi_gt_three])
    exact mul_le_of_le_one_left (norm_nonneg _) hc
  have hsum : ‖∫ t : ℝ, rightRieszIntegrand χ X b t‖ ≤
      ‖∫ t in Iic (-T), rightRieszIntegrand χ X b t‖ +
      ‖∫ t in -T..T, rightRieszIntegrand χ X b t‖ +
      ‖∫ t in Ioi T, rightRieszIntegrand χ X b t‖ := by
    rw [integral_three_parts _ hf T]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hbase : 0 ≤ X ^ b / T := div_nonneg (Real.rpow_nonneg hX.le _) hT.le
  have hslack := mul_nonneg (show 0 ≤ C1 + C2 by positivity) hbase
  calc
    _ ≤ ‖∫ t in Iic (-T), rightRieszIntegrand χ X b t‖ +
        ‖∫ t in -T..T, rightRieszIntegrand χ X b t‖ +
        ‖∫ t in Ioi T, rightRieszIntegrand χ X b t‖ := hnorm.trans hsum
    _ ≤ ((1 / (b - 1) + C2) * X ^ b / T) +
        ‖∫ t in -T..T, rightRieszIntegrand χ X b t‖ +
        ((1 / (b - 1) + C1) * X ^ b / T) :=
      (add_le_add) (add_le_add hn le_rfl) hp
    _ ≤ _ := by
      apply sub_nonneg.mp
      convert hslack using 1
      ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszRectangleBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set
open scoped Interval

theorem characterRieszMean_rectangle_bound : ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (X a b T M : ℝ),
      1 ≤ X → 1 / 2 ≤ a → a ≤ b → 1 < b → b ≤ 2 → 0 < T → 0 ≤ M →
      (∀ z ∈ uIcc a b ×ℂ uIcc (-T) T, χ.L z ≠ 0) →
      (∀ z ∈ uIcc a b ×ℂ uIcc (-T) T, ‖logDeriv χ.L z‖ ≤ M) →
      ‖characterRieszMean χ X‖ ≤ K * M * X ^ a +
        2 * (M * X ^ b / T ^ 2) * (b - a) +
        2 * (1 / (b - 1) + C) * X ^ b / T := by
  obtain ⟨K, hK, hleft⟩ := leftRieszIntegrand_segment_bound
  obtain ⟨C, hC, htrunc⟩ := characterRieszMean_truncation
  refine ⟨K, C, hK, hC, ?_⟩
  intro χ X a b T M hX ha hab hb hb2 hT hM hne hbound
  have hXp : 0 < X := by linarith
  have hpt (σ t : ℝ) (hσ : σ ∈ Icc a b) (ht : t ∈ Icc (-T) T) :
      ‖logDeriv χ.L ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M := by
    apply hbound _ ⟨?_, ?_⟩
    · simpa [uIcc_of_le hab] using hσ
    · simpa [uIcc_of_le (show -T ≤ T by linarith)] using ht
  have hl := hleft χ X a T M hXp ha hM (fun t ht => hpt a t ⟨le_rfl, hab⟩ ht)
  have hl' : ‖∫ t in -T..T, rightRieszIntegrand χ X a t‖ ≤ K * M * X ^ a := by
    simpa only [intervalIntegral.integral_of_le (show -T ≤ T by linarith),
      integral_Icc_eq_integral_Ioc] using hl
  have hu := riesz_horizontal_segment_bound χ X a b T M hX hab
    (by rwa [abs_of_pos hT]) hM (fun σ hσ => hpt σ T hσ ⟨by linarith, le_rfl⟩)
  have hd := riesz_horizontal_segment_bound χ X a b (-T) M hX hab
    (by rwa [abs_neg, abs_of_pos hT]) hM (fun σ hσ => hpt σ (-T) hσ ⟨le_rfl, by linarith⟩)
  rw [neg_sq] at hd
  have hz := rieszContour_rectangle_zero χ X hXp a b (-T) T (by linarith) hab hne
  have hv := rectangle_vertical_shift_norm_bound _ a b (-T) T hz
  change ‖∫ t in -T..T, rightRieszIntegrand χ X b t‖ ≤
    ‖∫ t in -T..T, rightRieszIntegrand χ X a t‖ + _ + _ at hv
  have hm := htrunc χ X b T hXp hb hb2 hT
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszPoleRectangle.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Set
open scoped Topology Interval

theorem rieszWeight_dslope_analytic (X : ℝ) (hX : 0 < X) (β : ℂ) (hβ : 0 < β.re)
    (s : ℂ) (hs : 0 < s.re) : AnalyticAt ℂ (dslope (rieszContourWeight X) β) s := by
  by_cases he : s = β
  · subst s
    obtain ⟨p, hp⟩ := rieszContourWeight_analyticAt X hX β hβ
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  · have hh : dslope (rieszContourWeight X) β =ᶠ[𝓝 s]
        (fun z => (z - β)⁻¹ * (rieszContourWeight X z - rieszContourWeight X β)) := by
      filter_upwards [isOpen_ne.mem_nhds he] with z hz
      rw [dslope_of_ne _ hz]
      rfl
    exact (((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr he)).mul
      ((rieszContourWeight_analyticAt X hX s hs).sub analyticAt_const)).congr hh.symm

theorem riesz_pole_rectangle (X : ℝ) (hX : 0 < X) (β a b c d : ℝ)
    (ha : 0 < a) (hab : a < β) (hβb : β < b) (hc : c < 0) (hd : 0 < d) :
    rectangleBoundaryIntegral (fun s => rieszContourWeight X s / (s - (β : ℂ))) a b c d =
      (2 * (Real.pi : ℂ) * I) * rieszContourWeight X (β : ℂ) := by
  let W := rieszContourWeight X
  let g := dslope W (β : ℂ)
  have hg : ∀ s ∈ uIcc a b ×ℂ uIcc c d, AnalyticAt ℂ g s := by
    intro s hs
    apply rieszWeight_dslope_analytic X hX (β : ℂ) (by simpa using ha.trans hab) s
    exact ha.trans_le ((uIcc_of_le (hab.trans hβb).le) ▸ hs.1).1
  have hnot (s : ℂ) (hs : s ∈ contourRectangleBoundary a b c d) : s ≠ (β : ℂ) :=
    contourBoundary_ne_interior ⟨hab, hβb, hc, hd⟩ hs
  have hgI : RectangleIntegrable g a b c d := rectangleIntegrable_of_continuousOn
    (fun s hs => (hg s ⟨hs.1, hs.2.1⟩).continuousAt.continuousWithinAt)
  have hpI : RectangleIntegrable (fun s => W (β : ℂ) * (s - (β : ℂ))⁻¹) a b c d :=
    (rectangleIntegrable_sub_inv ⟨hab, hβb, hc, hd⟩).const_mul _
  have heq : rectangleBoundaryIntegral (fun s => W s / (s - (β : ℂ))) a b c d =
      rectangleBoundaryIntegral (fun s => g s + W (β : ℂ) * (s - (β : ℂ))⁻¹) a b c d := by
    apply rectangleBoundaryIntegral_congr
    intro s hs
    dsimp [g]
    rw [dslope_of_ne _ (hnot s hs)]
    simp only [slope, smul_eq_mul, vsub_eq_sub]
    ring
  rw [heq, rectangleBoundaryIntegral_add hgI hpI,
    rectangleBoundaryIntegral_eq_zero hg, zero_add, rectangleBoundaryIntegral_const_mul,
    rectangleBoundaryIntegral_sub_inv (β : ℂ) a b c d hab hβb hc hd]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszSingleZeroRectangle.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Set
open scoped Topology Interval

theorem rieszContour_regular_part (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) (z : ℂ) (hz : 0 < z.re) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R z ∧
      (fun s => -logDeriv χ.L s * rieszContourWeight X s +
        (analyticOrderNatAt χ.L z : ℂ) * rieszContourWeight X z / (s - z)) =ᶠ[𝓝[≠] z] R := by
  obtain ⟨g, hg, hgne, hsplit⟩ := χ.logDeriv_local_split z
  let W := rieszContourWeight X
  have hW : AnalyticAt ℂ W z := rieszContourWeight_analyticAt X hX z hz
  have hds := rieszWeight_dslope_analytic X hX z hz z hz
  have hlog : AnalyticAt ℂ (logDeriv g) z := hg.deriv.div hg hgne
  let R : ℂ → ℂ := fun s => -(analyticOrderNatAt χ.L z : ℂ) * dslope W z s - logDeriv g s * W s
  refine ⟨R, (analyticAt_const.mul hds).sub (hlog.mul hW), ?_⟩
  filter_upwards [hsplit, self_mem_nhdsWithin] with s hs hsz
  rw [hs]
  dsimp only [R]
  rw [dslope_of_ne W hsz]
  simp only [slope, smul_eq_mul, vsub_eq_sub]
  ring

theorem rieszContour_single_regularization (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) (K : Set ℂ) (z : ℂ) (hz : 0 < z.re)
    (hK : ∀ s ∈ K, 0 < s.re) (hzeros : ∀ s ∈ K, χ.L s = 0 → s = z) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F K ∧ ∀ s ≠ z,
      F s = -logDeriv χ.L s * rieszContourWeight X s +
        (analyticOrderNatAt χ.L z : ℂ) * rieszContourWeight X z / (s - z) := by
  classical
  obtain ⟨R, hR, heR⟩ := rieszContour_regular_part χ X hX z hz
  let f : ℂ → ℂ := fun s => -logDeriv χ.L s * rieszContourWeight X s +
    (analyticOrderNatAt χ.L z : ℂ) * rieszContourWeight X z / (s - z)
  let F : ℂ → ℂ := fun s => if s = z then R z else f s
  refine ⟨F, ?_, fun s hs => by simp [F, hs, f]⟩
  intro s hsK
  by_cases hs : s = z
  · subst s
    apply hR.congr
    have he : ∀ᶠ s in 𝓝 z, s ≠ z → f s = R s := by
      simpa only [mem_compl_iff, mem_singleton_iff, f] using (eventually_nhdsWithin_iff.mp heR)
    filter_upwards [he] with s hs
    by_cases hsz : s = z
    · simp [F, hsz]
    · simpa only [F, ite_eq_right hsz] using (hs hsz).symm
  · have hn : χ.L s ≠ 0 := fun he => hs (hzeros s hsK he)
    have hL := χ.L_analytic s
    have hlog : AnalyticAt ℂ (logDeriv χ.L) s := hL.deriv.div hL hn
    have hweight := rieszContourWeight_analyticAt X hX s (hK s hsK)
    have hmain := hlog.neg.mul hweight
    let c : ℂ := (analyticOrderNatAt χ.L z : ℂ) * rieszContourWeight X z
    have hnum : AnalyticAt ℂ (fun _ : ℂ => c) s := analyticAt_const
    have hid : AnalyticAt ℂ (fun y : ℂ => y) s := analyticAt_id
    have hconst : AnalyticAt ℂ (fun _ : ℂ => z) s := analyticAt_const
    have hden := hid.sub hconst
    have hden_ne : s - z ≠ 0 := sub_ne_zero.mpr hs
    have hquot := hnum.div hden hden_ne
    have hsum := hmain.add hquot
    have hf : AnalyticAt ℂ f s := hsum
    apply hf.congr
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    simp only [F, if_neg ht]

theorem rieszContour_single_zero_rectangle (χ : PrimitiveComplexCharacter)
    (X : ℝ) (hX : 0 < X) (a b c d : ℝ) (z : ℂ)
    (ha : 0 < a) (haz : a < z.re) (hzb : z.re < b) (hcz : c < z.im) (hzd : z.im < d)
    (hzeros : ∀ s ∈ uIcc a b ×ℂ uIcc c d, χ.L s = 0 → s = z) :
    rectangleBoundaryIntegral (fun s => -logDeriv χ.L s * rieszContourWeight X s) a b c d =
      -(2 * (Real.pi : ℂ) * I) *
        ((analyticOrderNatAt χ.L z : ℂ) * rieszContourWeight X z) := by
  let f : ℂ → ℂ := fun s => -logDeriv χ.L s * rieszContourWeight X s
  let v : ℂ := (analyticOrderNatAt χ.L z : ℂ) * rieszContourWeight X z
  let p : ℂ → ℂ := fun s => v * (s - z)⁻¹
  have hpos (s : ℂ) (hs : s ∈ uIcc a b ×ℂ uIcc c d) : 0 < s.re :=
    ha.trans_le ((uIcc_of_le (haz.trans hzb).le) ▸ hs.1).1
  obtain ⟨F, hF, heF⟩ := rieszContour_single_regularization χ X hX
    (uIcc a b ×ℂ uIcc c d) z (ha.trans haz) hpos hzeros
  have hnot (s : ℂ) (hs : s ∈ contourRectangleBoundary a b c d) : s ≠ z :=
    contourBoundary_ne_interior ⟨haz, hzb, hcz, hzd⟩ hs
  have hf : RectangleIntegrable f a b c d := by
    apply rectangleIntegrable_of_continuousOn
    intro s hs
    have hn : χ.L s ≠ 0 := fun he => hnot s hs (hzeros s ⟨hs.1, hs.2.1⟩ he)
    exact ((((χ.L_analytic s).deriv.div (χ.L_analytic s) hn).neg).mul
      (rieszContourWeight_analyticAt X hX s (hpos s ⟨hs.1, hs.2.1⟩))).continuousAt.continuousWithinAt
  have hp : RectangleIntegrable p a b c d :=
    (rectangleIntegrable_sub_inv ⟨haz, hzb, hcz, hzd⟩).const_mul v
  have he : rectangleBoundaryIntegral F a b c d =
      rectangleBoundaryIntegral (fun s => f s + p s) a b c d := by
    apply rectangleBoundaryIntegral_congr
    intro s hs
    simpa only [f, p, v, div_eq_mul_inv] using heF s (hnot s hs)
  have hzero := rectangleBoundaryIntegral_eq_zero hF
  have hpval : rectangleBoundaryIntegral p a b c d = (2 * (Real.pi : ℂ) * I) * v := by
    rw [show p = (fun s => v * (s - z)⁻¹) from rfl, rectangleBoundaryIntegral_const_mul,
      rectangleBoundaryIntegral_sub_inv z a b c d haz hzb hcz hzd]
    ring
  rw [he, rectangleBoundaryIntegral_add hf hp, hpval] at hzero
  change rectangleBoundaryIntegral f a b c d = -(2 * (Real.pi : ℂ) * I) * v
  linear_combination hzero

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothZeroTermBounds.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem smoothZeroTerm_norm_bound {Z : ∀ χ, ComplexZeroEnumeration χ}
    (P : PublishedSmoothExplicitFormula Z) (χ : PrimitiveComplexCharacter)
    (X : ℝ) (i : ℕ) :
    ‖smoothZeroTerm Z χ X i‖ ≤
      Real.exp (((Z χ).zeros i).re * Real.log X) * P.mellinConstant *
        Real.exp (-8 * Real.log (1 + |((Z χ).zeros i).im|)) := by
  have hs := (Z χ).in_strip i
  have hm := P.mellin_decay ((Z χ).zeros i) (by linarith) (by linarith)
  rw [smoothZeroTerm, norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact (mul_le_mul_of_nonneg_left hm (Real.exp_nonneg _)).trans_eq (by ring)

theorem selected_zero_height_count {Z : ∀ χ, ComplexZeroEnumeration χ}
    (P : PublishedSmoothExplicitFormula Z) (Q : ℕ) (hQ : 1 ≤ Q)
    (F : Finset PrimitiveComplexCharacter) (hF : ∀ χ ∈ F, χ.modulus ≤ Q)
    (S : Finset (Σ _χ : PrimitiveComplexCharacter, ℕ))
    (hS : ∀ z ∈ S, z.1 ∈ F) (T : ℝ) (hT : 0 ≤ T) :
    ((S.filter (fun z => |((Z z.1).zeros z.2).im| ≤ T)).card : ℝ) ≤
      (P.zeroCountConstant * (Q : ℝ) ^ 2) * (T + 1) * Real.log ((Q : ℝ) * (T + 2)) := by
  have hsub : S.filter (fun z => |((Z z.1).zeros z.2).im| ≤ T) ⊆
      F.sigma (fun χ => (Z χ).heightIndices T) := by
    intro z hz
    obtain ⟨hzS, ht⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_sigma.mpr ⟨hS z hzS, ((Z z.1).mem_heightIndices T z.2).mpr ht⟩
  have hcard (χ : PrimitiveComplexCharacter) :
      ((Z χ).heightIndices T).card = (Z χ).count 0 T := by
    unfold ComplexZeroEnumeration.count
    rw [Finset.filter_eq_self.mpr (fun i _ => ((Z χ).in_strip i).1.le)]
  calc
    _ ≤ ((F.sigma (fun χ => (Z χ).heightIndices T)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    _ = ∑ χ ∈ F, ((Z χ).count 0 T : ℝ) := by
      rw [Finset.card_sigma, Nat.cast_sum]
      simp only [hcard]
    _ ≤ _ := P.zero_count Q hQ T hT F hF

theorem finite_high_smooth_zero_bound {Z : ∀ χ, ComplexZeroEnumeration χ}
    (P : PublishedSmoothExplicitFormula Z) (Q : ℕ) (hQ : 1 ≤ Q)
    (F : Finset PrimitiveComplexCharacter) (hF : ∀ χ ∈ F, χ.modulus ≤ Q)
    (S : Finset (Σ _χ : PrimitiveComplexCharacter, ℕ))
    (hS : ∀ z ∈ S, z.1 ∈ F) (T X : ℝ) (hT : 0 ≤ T) (hX : 1 ≤ X)
    (hheight : ∀ z ∈ S, T ≤ |((Z z.1).zeros z.2).im|) :
    (∑ z ∈ S, ‖smoothZeroTerm Z z.1 X z.2‖) ≤
      (X * P.mellinConstant) *
        (2 * (2 * (P.zeroCountConstant * (Q : ℝ) ^ 2) * (Real.log Q + 3)) ^ 2 *
          Real.exp (-4 * Real.log (1 + T))) := by
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hX0 : 0 < X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hpoint (z) (hz : z ∈ S) :
      ‖smoothZeroTerm Z z.1 X z.2‖ ≤ (X * P.mellinConstant) *
        Real.exp (-8 * Real.log (1 + |((Z z.1).zeros z.2).im|)) := by
    apply (smoothZeroTerm_norm_bound P z.1 X z.2).trans
    have he : Real.exp (((Z z.1).zeros z.2).re * Real.log X) ≤ X := by
      calc
        _ ≤ Real.exp (Real.log X) := Real.exp_le_exp.mpr (by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right ((Z z.1).in_strip z.2).2.le hlogX)
        _ = X := Real.exp_log hX0
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he P.mellinConstant_pos.le) (Real.exp_nonneg _)
  have htail := finite_high_zero_tail_bound S (fun z => |((Z z.1).zeros z.2).im|)
    (Q : ℝ) (P.zeroCountConstant * (Q : ℝ) ^ 2) T hQr
    (mul_nonneg P.zeroCountConstant_pos.le (sq_nonneg _)) hT hheight
    (selected_zero_height_count P Q hQ F hF S hS)
  calc
    _ ≤ ∑ z ∈ S, (X * P.mellinConstant) *
        Real.exp (-8 * Real.log (1 + |((Z z.1).zeros z.2).im|)) :=
      Finset.sum_le_sum hpoint
    _ = (X * P.mellinConstant) *
        ∑ z ∈ S, Real.exp (-8 * Real.log (1 + |((Z z.1).zeros z.2).im|)) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left htail (mul_nonneg hX0.le P.mellinConstant_pos.le)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/InfiniteHighZeroBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem high_smooth_zero_tsum_bound {Z : ∀ χ, ComplexZeroEnumeration χ}
    (P : PublishedSmoothExplicitFormula Z) (Q : ℕ) (hQ : 1 ≤ Q)
    (F : Finset PrimitiveComplexCharacter) (hF : ∀ χ ∈ F, χ.modulus ≤ Q)
    (T X : ℝ) (hT : 0 ≤ T) (hX : 1 ≤ X) :
    (∑ χ ∈ F, ∑' i : ℕ, if T ≤ |((Z χ).zeros i).im| then
      ‖smoothZeroTerm Z χ X i‖ else 0) ≤
      (X * P.mellinConstant) *
        (2 * (2 * (P.zeroCountConstant * (Q : ℝ) ^ 2) * (Real.log Q + 3)) ^ 2 *
          Real.exp (-4 * Real.log (1 + T))) := by
  let f : (Σ _χ : PrimitiveComplexCharacter, ℕ) → ℝ := fun z =>
    if z.1 ∈ F ∧ T ≤ |((Z z.1).zeros z.2).im| then ‖smoothZeroTerm Z z.1 X z.2‖ else 0
  have hf : 0 ≤ f := by intro z; dsimp [f]; split_ifs <;> positivity
  have hb (S : Finset (Σ _χ : PrimitiveComplexCharacter, ℕ)) :
      (∑ z ∈ S, f z) ≤
        (X * P.mellinConstant) *
          (2 * (2 * (P.zeroCountConstant * (Q : ℝ) ^ 2) * (Real.log Q + 3)) ^ 2 *
            Real.exp (-4 * Real.log (1 + T))) := by
    let G := S.filter (fun z => z.1 ∈ F ∧ T ≤ |((Z z.1).zeros z.2).im|)
    have he : (∑ z ∈ S, f z) = ∑ z ∈ G, ‖smoothZeroTerm Z z.1 X z.2‖ := by
      simp only [G, Finset.sum_filter, f]
    rw [he]
    exact finite_high_smooth_zero_bound P Q hQ F hF G
      (fun z hz => (Finset.mem_filter.mp hz).2.1) T X hT hX
      (fun z hz => (Finset.mem_filter.mp hz).2.2)
  have hsum := summable_of_sum_le hf hb
  have hbound := Real.tsum_le_of_sum_le hf hb
  rw [hsum.tsum_sigma] at hbound
  have houter : (∑' χ, ∑' i, f ⟨χ, i⟩) = ∑ χ ∈ F, ∑' i, f ⟨χ, i⟩ := by
    apply tsum_eq_sum
    intro χ hχ
    simp only [f, hχ, false_and, ite_false, tsum_zero]
  rw [houter] at hbound
  convert hbound using 1
  apply Finset.sum_congr rfl
  intro χ hχ
  apply tsum_congr
  intro i
  simp only [f, hχ, true_and]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothZeroSplit.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem nonnegative_tsum_finite_tail_bound {ι : Type*} (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hs : Summable f) (S : Finset ι) (P : ι → Prop)
    [DecidablePred P] (hcover : ∀ i ∉ S, P i) :
    (∑' i, f i) ≤ (∑ i ∈ S, f i) + ∑' i, if P i then f i else 0 := by
  let g := fun i => if i ∈ S then f i else 0
  let h := fun i => if P i then f i else 0
  have hg0 (i) : 0 ≤ g i := by dsimp [g]; split_ifs <;> simp_all
  have hh0 (i) : 0 ≤ h i := by dsimp [h]; split_ifs <;> simp_all
  have hg : Summable g := Summable.of_nonneg_of_le hg0
    (fun i => by dsimp [g]; split_ifs <;> simp_all) hs
  have hh : Summable h := Summable.of_nonneg_of_le hh0
    (fun i => by dsimp [h]; split_ifs <;> simp_all) hs
  have hpoint (i) : f i ≤ g i + h i := by
    by_cases hi : i ∈ S
    · simp only [g, hi, ite_true]
      exact le_add_of_nonneg_right (hh0 i)
    · simp only [g, hi, ite_false, zero_add, h, hcover i hi, ite_true, le_refl]
  have hsumg : (∑' i, g i) = ∑ i ∈ S, f i := by
    rw [tsum_eq_sum (s := S) (fun i hi => by simp [g, hi])]
    apply Finset.sum_congr rfl
    intro i hi
    simp [g, hi]
  have hbound := hs.tsum_le_tsum hpoint (hg.add hh)
  rw [hg.tsum_add hh, hsumg] at hbound
  exact hbound

theorem smoothZeroTerm_norm_coarse {Z : ∀ χ, ComplexZeroEnumeration χ}
    (P : PublishedSmoothExplicitFormula Z) (χ : PrimitiveComplexCharacter) (X : ℝ) (i : ℕ) :
    ‖smoothZeroTerm Z χ X i‖ ≤
      Real.exp (((Z χ).zeros i).re * Real.log X) * P.mellinConstant := by
  have hlog : 0 ≤ Real.log (1 + |((Z χ).zeros i).im|) :=
    Real.log_nonneg (by linarith [abs_nonneg ((Z χ).zeros i).im])
  have he : Real.exp (-8 * Real.log (1 + |((Z χ).zeros i).im|)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  exact (smoothZeroTerm_norm_bound P χ X i).trans (by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left he
      (mul_nonneg (Real.exp_nonneg _) P.mellinConstant_pos.le))

theorem bounded_height_zero_norm_sum {Z : ∀ χ, ComplexZeroEnumeration χ}
    (P : PublishedSmoothExplicitFormula Z) (χ : PrimitiveComplexCharacter)
    (T X : ℝ) (hX : 1 ≤ X) :
    (∑ i ∈ (Z χ).heightIndices T, ‖smoothZeroTerm Z χ X i‖) ≤
      (X * P.mellinConstant) *
        (∑ i ∈ ((Z χ).heightIndices T).filter (fun i => 1 / 2 ≤ ((Z χ).zeros i).re),
          Real.exp (-Real.log X * (1 - ((Z χ).zeros i).re))) +
      (Real.exp ((1 / 2 : ℝ) * Real.log X) * P.mellinConstant) *
        ((Z χ).heightIndices T).card := by
  have hXp : 0 < X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg hX
  have hpoint (i : ℕ) : ‖smoothZeroTerm Z χ X i‖ ≤
      (if 1 / 2 ≤ ((Z χ).zeros i).re then
        X * P.mellinConstant * Real.exp (-Real.log X * (1 - ((Z χ).zeros i).re)) else 0) +
      Real.exp ((1 / 2 : ℝ) * Real.log X) * P.mellinConstant := by
    by_cases hi : 1 / 2 ≤ ((Z χ).zeros i).re
    · simp only [hi, ite_true]
      have he : Real.exp (((Z χ).zeros i).re * Real.log X) =
          X * Real.exp (-Real.log X * (1 - ((Z χ).zeros i).re)) := by
        calc
          _ = Real.exp (Real.log X + (-Real.log X * (1 - ((Z χ).zeros i).re))) := by
            congr 1
            ring
          _ = Real.exp (Real.log X) * Real.exp (-Real.log X * (1 - ((Z χ).zeros i).re)) :=
            Real.exp_add _ _
          _ = _ := by rw [Real.exp_log hXp]
      have hh := smoothZeroTerm_norm_coarse P χ X i
      rw [he] at hh
      have hh' : ‖smoothZeroTerm Z χ X i‖ ≤
          X * P.mellinConstant * Real.exp (-Real.log X * (1 - ((Z χ).zeros i).re)) := by
        convert hh using 1
        ring
      exact hh'.trans (le_add_of_nonneg_right (mul_nonneg (Real.exp_nonneg _) P.mellinConstant_pos.le))
    · simp only [hi, ite_false, zero_add]
      apply (smoothZeroTerm_norm_coarse P χ X i).trans
      apply mul_le_mul_of_nonneg_right _ P.mellinConstant_pos.le
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_of_not_ge hi) hlogX)
  have hh := Finset.sum_le_sum (s := (Z χ).heightIndices T) (fun i _ => hpoint i)
  rw [Finset.sum_add_distrib] at hh
  simpa only [← Finset.sum_filter, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    mul_comm (((Z χ).heightIndices T).card : ℝ), mul_assoc] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/SmoothCharacterFamily.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical BigOperators

theorem smoothTrivialZeroTerm_norm_le {Z : ∀ χ, ComplexZeroEnumeration χ}
    (P : PublishedSmoothExplicitFormula Z) (χ : PrimitiveComplexCharacter) :
    ‖smoothTrivialZeroTerm χ‖ ≤ P.mellinConstant := by
  have hh := P.mellin_decay 0 (by norm_num) (by norm_num)
  simp only [Complex.zero_im, abs_zero, add_zero, Real.log_one, mul_zero,
    Real.exp_zero, mul_one] at hh
  unfold smoothTrivialZeroTerm
  split_ifs
  · exact hh
  · simpa only [norm_zero] using P.mellinConstant_pos.le

theorem smooth_character_bounded_height {Z : ∀ χ, ComplexZeroEnumeration χ}
    (P : PublishedSmoothExplicitFormula Z) (χ : PrimitiveComplexCharacter)
    (X T : ℝ) (hX : 2 ≤ X) :
    ‖smoothMangoldtMean χ.modulus χ.character X‖ ≤
      (∑ i ∈ (Z χ).heightIndices T, ‖smoothZeroTerm Z χ X i‖) +
      (∑' i, if T ≤ |((Z χ).zeros i).im| then ‖smoothZeroTerm Z χ X i‖ else 0) +
      P.mellinConstant + P.errorConstant / Real.sqrt X * Real.log (2 * (χ.modulus : ℝ)) := by
  have htri : ‖smoothMangoldtMean χ.modulus χ.character X‖ ≤
      ‖smoothMangoldtMean χ.modulus χ.character X +
        (∑' i, smoothZeroTerm Z χ X i) + smoothTrivialZeroTerm χ‖ +
        ‖∑' i, smoothZeroTerm Z χ X i‖ + ‖smoothTrivialZeroTerm χ‖ := by
    have he : smoothMangoldtMean χ.modulus χ.character X =
        (smoothMangoldtMean χ.modulus χ.character X +
          (∑' i, smoothZeroTerm Z χ X i) + smoothTrivialZeroTerm χ) -
          (∑' i, smoothZeroTerm Z χ X i) - smoothTrivialZeroTerm χ := by ring
    calc
      _ = ‖(smoothMangoldtMean χ.modulus χ.character X +
          (∑' i, smoothZeroTerm Z χ X i) + smoothTrivialZeroTerm χ) -
          (∑' i, smoothZeroTerm Z χ X i) - smoothTrivialZeroTerm χ‖ := congrArg norm he
      _ ≤ _ := (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
  have hn := norm_tsum_le_tsum_norm (P.absolute_summability χ X hX)
  have hz := nonnegative_tsum_finite_tail_bound (fun i => ‖smoothZeroTerm Z χ X i‖)
    (fun _ => norm_nonneg _) (P.absolute_summability χ X hX) ((Z χ).heightIndices T)
    (fun i => T ≤ |((Z χ).zeros i).im|) (fun i hi => by
      have hh : ¬ |((Z χ).zeros i).im| ≤ T := by
        simpa only [ComplexZeroEnumeration.mem_heightIndices] using hi
      exact (lt_of_not_ge hh).le)
  linarith [P.explicit_formula χ X hX, smoothTrivialZeroTerm_norm_le P χ]

theorem smooth_nonprincipal_family_bound {Z : ∀ χ, ComplexZeroEnumeration χ}
    (P : PublishedSmoothExplicitFormula Z) (Q : ℕ) (hQ : 1 ≤ Q)
    (F : Finset PrimitiveComplexCharacter) (hF : ∀ χ ∈ F, χ.modulus ≤ Q)
    (T X : ℝ) (hT : 0 ≤ T) (hX : 2 ≤ X) :
    (∑ χ ∈ F, ‖smoothMangoldtMean χ.modulus χ.character X‖) ≤
      (X * P.mellinConstant) *
        (∑ χ ∈ F, ∑ i ∈ ((Z χ).heightIndices T).filter
          (fun i => 1 / 2 ≤ ((Z χ).zeros i).re),
            Real.exp (-Real.log X * (1 - ((Z χ).zeros i).re))) +
      (Real.exp ((1 / 2 : ℝ) * Real.log X) * P.mellinConstant) *
        (P.zeroCountConstant * (Q : ℝ) ^ 2 * (T + 1) * Real.log ((Q : ℝ) * (T + 2))) +
      (X * P.mellinConstant) *
        (2 * (2 * (P.zeroCountConstant * (Q : ℝ) ^ 2) * (Real.log Q + 3)) ^ 2 *
          Real.exp (-4 * Real.log (1 + T))) +
      (F.card : ℝ) * (P.mellinConstant + P.errorConstant / Real.sqrt X * Real.log (2 * (Q : ℝ))) := by
  have hQp : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  have hX1 : 1 ≤ X := by linarith
  have hpoint (χ) (hχ : χ ∈ F) :
      ‖smoothMangoldtMean χ.modulus χ.character X‖ ≤
      (X * P.mellinConstant) *
        (∑ i ∈ ((Z χ).heightIndices T).filter (fun i => 1 / 2 ≤ ((Z χ).zeros i).re),
          Real.exp (-Real.log X * (1 - ((Z χ).zeros i).re))) +
      (Real.exp ((1 / 2 : ℝ) * Real.log X) * P.mellinConstant) *
        ((Z χ).heightIndices T).card +
      (∑' i, if T ≤ |((Z χ).zeros i).im| then ‖smoothZeroTerm Z χ X i‖ else 0) +
      (P.mellinConstant + P.errorConstant / Real.sqrt X * Real.log (2 * (Q : ℝ))) := by
    have ht := smooth_character_bounded_height P χ X T hX
    have hz := bounded_height_zero_norm_sum P χ T X hX1
    have hlog : Real.log (2 * (χ.modulus : ℝ)) ≤ Real.log (2 * (Q : ℝ)) := by
      apply Real.log_le_log (by have hp := χ.positive; positivity)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hF χ hχ) (by norm_num)
    have he := mul_le_mul_of_nonneg_left hlog
      (div_nonneg P.errorConstant_pos.le (Real.sqrt_nonneg X))
    linarith
  have hh := Finset.sum_le_sum hpoint
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hh
  have hc : (∑ χ ∈ F, (((Z χ).heightIndices T).card : ℝ)) ≤
      P.zeroCountConstant * (Q : ℝ) ^ 2 * (T + 1) * Real.log ((Q : ℝ) * (T + 2)) := by
    have he (χ : PrimitiveComplexCharacter) : ((Z χ).heightIndices T).card =
        (Z χ).count 0 T := by
      unfold ComplexZeroEnumeration.count
      rw [Finset.filter_eq_self.mpr (fun i _ => ((Z χ).in_strip i).1.le)]
    simp only [he]
    exact P.zero_count Q hQ T hT F hF
  have hc' := mul_le_mul_of_nonneg_left hc
    (mul_nonneg (Real.exp_nonneg ((1 / 2 : ℝ) * Real.log X)) P.mellinConstant_pos.le)
  have hhigh := high_smooth_zero_tsum_bound P Q hQ F hF T X hT hX1
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/WeightedRieszTails.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set

theorem inverse_square_tail_bound (f : ℝ → ℂ) (K T : ℝ) (hT : 0 < T)
    (hb : ∀ t > T, ‖f t‖ ≤ K / t ^ 2) :
    ‖∫ t in Ioi T, f t‖ ≤ K / T := by
  have hg : IntegrableOn (fun t : ℝ => K * t ^ (-(2 : ℝ))) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hT).const_mul K
  have hn : ‖∫ t in Ioi T, f t‖ ≤ ∫ t in Ioi T, K * t ^ (-(2 : ℝ)) := by
    apply norm_integral_le_of_norm_le hg
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp : 0 < t := hT.trans ht
    simpa only [Real.rpow_neg hp.le, Real.rpow_two, div_eq_mul_inv] using hb t ht
  apply hn.trans_eq
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) hT]
  norm_num only [neg_add_cancel_left, neg_div_neg_eq, div_one, Real.rpow_neg_one]
  ring

theorem weightedRiesz_integrable (f : ℂ → ℂ) (X b M : ℝ) (hX : 0 < X) (hb : 1 ≤ b)
    (hc : Continuous (fun t : ℝ => f (rieszMellinLine b t)))
    (hbound : ∀ t : ℝ, ‖f (rieszMellinLine b t)‖ ≤ M) :
    Integrable (fun t => f (rieszMellinLine b t) * rieszVerticalWeight X b t) := by
  apply ((rieszVerticalWeight_integrable X b hX hb).norm.const_mul M).mono'
    ((hc.mul (rieszVerticalWeight_continuous X b hX (by linarith))).aestronglyMeasurable)
  filter_upwards with t
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hbound t) (norm_nonneg _)

theorem weightedRiesz_both_tails (f : ℂ → ℂ) (X b M T : ℝ)
    (hX : 0 < X) (hM : 0 ≤ M) (hT : 0 < T)
    (hbound : ∀ t : ℝ, ‖f (rieszMellinLine b t)‖ ≤ M) :
    ‖∫ t in Ioi T, f (rieszMellinLine b t) * rieszVerticalWeight X b t‖ ≤ M * X ^ b / T ∧
    ‖∫ t in Iic (-T), f (rieszMellinLine b t) * rieszVerticalWeight X b t‖ ≤ M * X ^ b / T := by
  have hpoint (t : ℝ) (ht : t ≠ 0) :
      ‖f (rieszMellinLine b t) * rieszVerticalWeight X b t‖ ≤ M * X ^ b / t ^ 2 := by
    have hi : 0 < |(rieszMellinLine b t).im| := by
      simpa [rieszMellinLine] using abs_pos.mpr ht
    have hk := rieszMellinKernel_im_bound (rieszMellinLine b t) hi
    simp only [rieszMellinLine, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero,
      zero_add, sq_abs] at hk
    rw [norm_mul, rieszVerticalWeight_norm X b t hX]
    calc
      _ ≤ M * (X ^ b * (1 / t ^ 2)) :=
        mul_le_mul (hbound t) (mul_le_mul_of_nonneg_left hk (Real.rpow_nonneg hX.le _))
          (by positivity) hM
      _ = _ := by ring
  constructor
  · exact inverse_square_tail_bound _ (M * X ^ b) T hT
      (fun t ht => hpoint t (ne_of_gt (hT.trans ht)))
  · rw [← integral_comp_neg_Ioi T (fun t => f (rieszMellinLine b t) * rieszVerticalWeight X b t)]
    apply inverse_square_tail_bound _ (M * X ^ b) T hT
    intro t ht
    simpa only [neg_sq] using hpoint (-t) (neg_ne_zero.mpr (ne_of_gt (hT.trans ht)))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RieszResidueTruncation.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set
open scoped Interval

theorem riesz_residue_truncation (f : ℂ → ℂ) (X b M T : ℝ) (v : ℂ)
    (hX : 0 < X) (hb : 1 ≤ b) (hM : 0 ≤ M) (hT : 0 < T)
    (hc : Continuous (fun t : ℝ => f (rieszMellinLine b t)))
    (hbound : ∀ t : ℝ, ‖f (rieszMellinLine b t)‖ ≤ M) :
    ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t : ℝ, f (rieszMellinLine b t) * rieszVerticalWeight X b t) - v‖ ≤
      ‖(∫ t in -T..T, f (rieszMellinLine b t) * rieszVerticalWeight X b t) -
          ((2 * Real.pi : ℝ) : ℂ) * v‖ + 2 * M * X ^ b / T := by
  let F : ℝ → ℂ := fun t => f (rieszMellinLine b t) * rieszVerticalWeight X b t
  let τ : ℂ := ((1 / (2 * Real.pi) : ℝ) : ℂ)
  let q : ℂ := ((2 * Real.pi : ℝ) : ℂ)
  have hnorm : ‖τ‖ ≤ 1 := by
    dsimp [τ]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (div_le_one (by positivity : 0 < 2 * Real.pi)).mpr (by linarith [Real.pi_gt_three])
  have hτ : τ * q = 1 := by
    dsimp [τ, q]
    norm_cast
    exact div_mul_cancel₀ 1 (by positivity : 2 * Real.pi ≠ 0)
  have hi : Integrable F := weightedRiesz_integrable f X b M hX hb hc hbound
  obtain ⟨hp, hn⟩ := weightedRiesz_both_tails f X b M T hX hM hT hbound
  have he : τ * (∫ t : ℝ, F t) - v = τ *
      ((∫ t in Iic (-T), F t) + ((∫ t in -T..T, F t) - q * v) + (∫ t in Ioi T, F t)) := by
    rw [integral_three_parts F hi T]
    linear_combination (congrArg (fun z : ℂ => z * v) hτ)
  change ‖τ * (∫ t : ℝ, F t) - v‖ ≤ ‖(∫ t in -T..T, F t) - q * v‖ + _
  rw [he, norm_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hnorm).trans
  have hh := (norm_add_le ((∫ t in Iic (-T), F t) + ((∫ t in -T..T, F t) - q * v))
    (∫ t in Ioi T, F t)).trans
    (add_le_add (norm_add_le (∫ t in Iic (-T), F t) ((∫ t in -T..T, F t) - q * v)) le_rfl)
  change ‖∫ t in Ioi T, F t‖ ≤ _ at hp
  change ‖∫ t in Iic (-T), F t‖ ≤ _ at hn
  calc
    _ ≤ ‖∫ t in Iic (-T), F t‖ + ‖(∫ t in -T..T, F t) - q * v‖ +
        ‖∫ t in Ioi T, F t‖ := hh
    _ ≤ M * X ^ b / T + ‖(∫ t in -T..T, F t) - q * v‖ + M * X ^ b / T :=
      (add_le_add) (add_le_add hn le_rfl) hp
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/CharacterRieszResidueBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Set
open scoped Interval

theorem character_logDeriv_right_continuous (χ : PrimitiveComplexCharacter)
    (b : ℝ) (hb : 1 < b) :
    Continuous (fun t : ℝ => -logDeriv χ.L (rieszMellinLine b t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hn := χ.L_ne_zero_one_le_re (rieszMellinLine b t) (by simpa using hb.le)
  exact (((χ.L_analytic _).deriv.div (χ.L_analytic _) hn).neg.continuousAt).comp
    (rieszMellinLine_continuous b).continuousAt

theorem characterRieszMean_residue_rectangle_bound : ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
    ∀ (χ : PrimitiveComplexCharacter) (X a b T M : ℝ) (v : ℂ),
      1 ≤ X → 1 / 2 ≤ a → a ≤ b → 1 < b → b ≤ 2 → 0 < T → 0 ≤ M →
      rectangleBoundaryIntegral (fun s => -logDeriv χ.L s * rieszContourWeight X s)
        a b (-T) T = I * (((2 * Real.pi : ℝ) : ℂ) * v) →
      (∀ s : ℂ, ((s.re = a ∧ |s.im| ≤ T) ∨
        (a ≤ s.re ∧ s.re ≤ b ∧ |s.im| = T)) → ‖logDeriv χ.L s‖ ≤ M) →
      ‖characterRieszMean χ X - v‖ ≤ K * M * X ^ a +
        2 * (M * X ^ b / T ^ 2) * (b - a) +
        2 * (1 / (b - 1) + C) * X ^ b / T := by
  obtain ⟨K, hK, hleft⟩ := weightedRiesz_left_segment_bound
  obtain ⟨C, hC, hright⟩ := character_logDeriv_right_pole_bound
  refine ⟨K, C, hK, hC, ?_⟩
  intro χ X a b T M v hX ha hab hb hb2 hT hM hres hedge
  have hXp : 0 < X := by linarith
  have hlow (t : ℝ) (ht : t ∈ Icc (-T) T) :
      ‖-logDeriv χ.L (rieszMellinLine a t)‖ ≤ M := by
    rw [norm_neg]
    apply hedge
    left
    exact ⟨rieszMellinLine_re _ _, by simpa [rieszMellinLine] using abs_le.mpr ht⟩
  have he (σ t : ℝ) (hσ : σ ∈ Icc a b) (ht : |t| = T) :
      ‖-logDeriv χ.L ((σ : ℂ) + (t : ℂ) * I)‖ ≤ M := by
    rw [norm_neg]
    apply hedge
    right
    simpa using And.intro hσ.1 (And.intro hσ.2 ht)
  have hl := hleft (fun s => -logDeriv χ.L s) X a T M hXp ha hM hlow
  have hl' : ‖∫ t in -T..T, rightRieszIntegrand χ X a t‖ ≤ K * M * X ^ a := by
    simpa only [intervalIntegral.integral_of_le (show -T ≤ T by linarith),
      integral_Icc_eq_integral_Ioc, rightRieszIntegrand] using hl
  have hu := weightedRiesz_horizontal_segment_bound (fun s => -logDeriv χ.L s)
    X a b T M hX hab (by simpa [abs_of_pos hT]) hM
    (fun σ hσ => he σ T hσ (abs_of_pos hT))
  have hd := weightedRiesz_horizontal_segment_bound (fun s => -logDeriv χ.L s)
    X a b (-T) M hX hab (by simpa [abs_neg, abs_of_pos hT]) hM
    (fun σ hσ => he σ (-T) hσ (by rw [abs_neg, abs_of_pos hT]))
  rw [neg_sq] at hd
  have hv := rectangle_vertical_shift_residue_norm_bound _ a b (-T) T _ hres
  have hrightBound (t : ℝ) : ‖-logDeriv χ.L (rieszMellinLine b t)‖ ≤ 1 / (b - 1) + C := by
    simpa only [norm_neg, rieszMellinLine_re] using hright χ (rieszMellinLine b t)
      (by simpa using hb) (by simpa using hb2)
  have ht := riesz_residue_truncation (fun s => -logDeriv χ.L s) X b
    (1 / (b - 1) + C) T v hXp hb.le (by positivity) hT
    (character_logDeriv_right_continuous χ b hb) hrightBound
  rw [← characterRieszMean_eq_vertical_logDerivative χ X b hXp hb] at ht
  change ‖(∫ t in -T..T, rightRieszIntegrand χ X b t) - _‖ ≤
    ‖∫ t in -T..T, rightRieszIntegrand χ X a t‖ + _ + _ at hv
  change ‖characterRieszMean χ X - v‖ ≤
    ‖(∫ t in -T..T, rightRieszIntegrand χ X b t) - ((2 * Real.pi : ℝ) : ℂ) * v‖ + _ at ht
  change ‖∫ σ in a..b, -logDeriv χ.L ((σ : ℂ) + (T : ℂ) * I) *
    rieszContourWeight X ((σ : ℂ) + (T : ℂ) * I)‖ ≤ _ at hu
  change ‖∫ σ in a..b, -logDeriv χ.L ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) *
    rieszContourWeight X ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ _ at hd
  change ‖∫ t in -T..T, rightRieszIntegrand χ X a t‖ ≤ _ at hl'
  nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RectangleAnalyticPole.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter Set
open scoped Topology

 theorem analytic_dslope_of_analytic (f : ℂ → ℂ) (z s : ℂ)
    (hz : AnalyticAt ℂ f z) (hs : AnalyticAt ℂ f s) : AnalyticAt ℂ (dslope f z) s := by
  by_cases he : s = z
  · subst s
    obtain ⟨p, hp⟩ := hz
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  · have hh : dslope f z =ᶠ[𝓝 s] fun w => (w - z)⁻¹ * (f w - f z) := by
      filter_upwards [isOpen_ne.mem_nhds he] with w hw
      rw [dslope_of_ne f hw]
      rfl
    exact (((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr he)).mul
      (hs.sub analyticAt_const)).congr hh.symm

 theorem rectangle_analytic_pole (f : ℂ → ℂ) (a b c d : ℝ)
    (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d)
    (hf : ∀ z ∈ uIcc a b ×ℂ uIcc c d, AnalyticAt ℂ f z) :
    rectangleBoundaryIntegral (fun z => f z / z) a b c d =
      (2 * (Real.pi : ℂ) * I) * f 0 := by
  have hz : (0 : ℂ) ∈ uIcc a b ×ℂ uIcc c d := by
    simp only [mem_reProdIm, zero_re, zero_im, uIcc_of_le (ha.trans hb).le,
      uIcc_of_le (hc.trans hd).le, mem_Icc]
    exact ⟨⟨ha.le, hb.le⟩, hc.le, hd.le⟩
  let g := dslope f 0
  have hg : ∀ z ∈ uIcc a b ×ℂ uIcc c d, AnalyticAt ℂ g z :=
    fun z hz' => analytic_dslope_of_analytic f 0 z (hf 0 hz) (hf z hz')
  have hn (z : ℂ) (hz' : z ∈ contourRectangleBoundary a b c d) : z ≠ 0 :=
    contourBoundary_ne_interior ⟨ha, hb, hc, hd⟩ hz'
  have hgI : RectangleIntegrable g a b c d := rectangleIntegrable_of_continuousOn
    (fun z hz' => (hg z ⟨hz'.1, hz'.2.1⟩).continuousAt.continuousWithinAt)
  have hpI : RectangleIntegrable (fun z => f 0 * (z - 0)⁻¹) a b c d :=
    (rectangleIntegrable_sub_inv ⟨ha, hb, hc, hd⟩).const_mul _
  have he : rectangleBoundaryIntegral (fun z => f z / z) a b c d =
      rectangleBoundaryIntegral (fun z => g z + f 0 * (z - 0)⁻¹) a b c d := by
    apply rectangleBoundaryIntegral_congr
    intro z hz'
    dsimp [g]
    rw [dslope_of_ne f (hn z hz')]
    simp only [slope, smul_eq_mul, vsub_eq_sub, sub_zero]
    ring
  rw [he, rectangleBoundaryIntegral_add hgI hpI, rectangleBoundaryIntegral_eq_zero hg,
    zero_add, rectangleBoundaryIntegral_const_mul,
    rectangleBoundaryIntegral_sub_inv 0 a b c d ha hb hc hd]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityLocalizedPolynomial.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped BigOperators SchwartzMap FourierTransform

noncomputable def densityLocalizedPolynomial {ι : Type*} [Fintype ι]
    (W : 𝓢(ℝ, ℂ)) (h : ℝ) (hh : 0 < h) (a : ι → ℂ) (freq : ι → ℝ) : 𝓢(ℝ, ℂ) :=
  ∑ j, a j • (positiveDilate W h⁻¹ (inv_pos.mpr hh)).compSubConstCLM ℂ (freq j)

 theorem densityLocalizedPolynomial_apply {ι : Type*} [Fintype ι]
    (W : 𝓢(ℝ, ℂ)) (h : ℝ) (hh : 0 < h) (a : ι → ℂ) (freq : ι → ℝ) (x : ℝ) :
    densityLocalizedPolynomial W h hh a freq x =
      ∑ j, a j * W ((x - freq j) / h) := by
  simp only [densityLocalizedPolynomial, sum_apply, smul_apply,
    SchwartzMap.compSubConstCLM_apply, positiveDilate_apply, smul_eq_mul]
  congr 1
  funext j
  rw [div_eq_inv_mul]

 theorem densityLocalizedPolynomial_fourier {ι : Type*} [Fintype ι]
    (W : 𝓢(ℝ, ℂ)) (h : ℝ) (hh : 0 < h) (a : ι → ℂ) (freq : ι → ℝ) (t : ℝ) :
    𝓕 (densityLocalizedPolynomial W h hh a freq) t =
      (h : ℂ) * 𝓕 W (h * t) * ∑ j, a j * realAdditivePhase (-(freq j * t)) := by
  simp only [densityLocalizedPolynomial, FourierTransform.fourier_sum, FourierTransform.fourier_smul,
    sum_apply, smul_apply, quadratic_fourier_translate,
    positiveDilate_fourier, div_inv_eq_mul, smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm t h]
  push_cast
  rw [inv_inv]
  ring

 theorem densityLocalizedPolynomial_plancherel {ι : Type*} [Fintype ι]
    (W : 𝓢(ℝ, ℂ)) (h : ℝ) (hh : 0 < h) (a : ι → ℂ) (freq : ι → ℝ) :
    (∫ t : ℝ, h ^ 2 * ‖𝓕 W (h * t)‖ ^ 2 *
      ‖∑ j, a j * realAdditivePhase (-(freq j * t))‖ ^ 2) =
        ∫ x : ℝ, ‖∑ j, a j * W ((x - freq j) / h)‖ ^ 2 := by
  have H := SchwartzMap.integral_norm_sq_fourier (densityLocalizedPolynomial W h hh a freq)
  simpa only [densityLocalizedPolynomial_fourier, densityLocalizedPolynomial_apply,
    norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh] using H

 theorem density_localized_pointwise_bound {ι : Type*} [Fintype ι]
    (W : 𝓢(ℝ, ℂ)) (c h T : ℝ) (hc : 0 < c) (hh : 0 < h)
    (hwindow : h * T ≤ 1) (hW : ∀ t, |t| ≤ 1 → c ≤ ‖𝓕 W t‖)
    (a : ι → ℂ) (freq : ι → ℝ) (t : ℝ) (ht : |t| ≤ T) :
    h ^ 2 * c ^ 2 * ‖∑ j, a j * realAdditivePhase (-(freq j * t))‖ ^ 2 ≤
      ‖𝓕 (densityLocalizedPolynomial W h hh a freq) t‖ ^ 2 := by
  have ht' : |h * t| ≤ 1 := by
    rw [abs_mul, abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_left ht hh.le).trans hwindow
  have hw := hW (h * t) ht'
  rw [densityLocalizedPolynomial_fourier, norm_mul, norm_mul, mul_pow, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  gcongr

end Ostmann

end OAI

end
