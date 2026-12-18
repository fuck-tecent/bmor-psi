import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityWeightedCauchy
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensitySmoothedMean
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.SmoothActualZeroSum
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityKernelPacking
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DensityDivisorBlockSieve

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/RectangleVerticalLimit.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex Filter MeasureTheory
open scoped Topology Interval

 theorem rectangle_vertical_limit (f : ℂ → ℂ) (a b : ℝ)
    (ha : Integrable (fun u : ℝ => f ((a : ℂ) + u * I)))
    (hb : Integrable (fun u : ℝ => f ((b : ℂ) + u * I)))
    (ht : Tendsto (fun u : ℝ => ∫ x in a..b, f ((x : ℂ) + u * I)) atTop (𝓝 0))
    (hd : Tendsto (fun u : ℝ => ∫ x in a..b, f ((x : ℂ) + (-u) * I)) atTop (𝓝 0))
    (hz : ∀ᶠ T : ℝ in atTop, rectangleBoundaryIntegral f a b (-T) T = 0) :
    (∫ u : ℝ, f ((a : ℂ) + u * I)) = ∫ u : ℝ, f ((b : ℂ) + u * I) := by
  have hr := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hl := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hbd : Tendsto (fun T : ℝ => rectangleBoundaryIntegral f a b (-T) T) atTop
      (𝓝 (I * (∫ u : ℝ, f ((b : ℂ) + u * I)) - I * ∫ u : ℝ, f ((a : ℂ) + u * I))) := by
    simpa [rectangleBoundaryIntegral] using ((hd.sub ht).add (hr.const_mul I)).sub (hl.const_mul I)
  have hzero : Tendsto (fun T : ℝ => rectangleBoundaryIntegral f a b (-T) T) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm)
  have he := tendsto_nhds_unique hbd hzero
  exact (mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp he)).symm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDetectorHorizontal.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Filter Set
open scoped Topology Interval

 theorem densityDetector_high_bound (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (hs : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 1) (Y : ℝ) (hY : 1 ≤ Y)
    (x u : ℝ) (hx : 1 / 2 - s.re ≤ x) (hx2 : x ≤ 2) (hu : 1 ≤ |u|) :
    ‖densityDetectorIntegrand χ X s Y ((x : ℂ) + u * I)‖ ≤
      2 * (2 * ((χ.modulus : ℝ) + 1) * X * Y ^ 2 * (3 + |s.im|)) / |u| ^ 2 := by
  let K := 2 * ((χ.modulus : ℝ) + 1) * X * Y ^ 2 * (3 + |s.im|)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hup : 0 < |u| := by linarith
  have hn := densityDetector_numerator_bound χ X s hs hs1 Y hY x u hx hx2
  have hk := densityDetectorKernel_high_bound x u hup
  rw [densityDetectorIntegrand, norm_mul]
  calc
    _ ≤ (K * (1 + |u|)) * (|u| ^ 3)⁻¹ := mul_le_mul hn hk (norm_nonneg _) (by positivity)
    _ ≤ (K * (2 * |u|)) * (|u| ^ 3)⁻¹ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ hK
      linarith
    _ = 2 * K / |u| ^ 2 := by field_simp

 theorem densityDetector_horizontal_bound (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (hs : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 1) (Y : ℝ) (hY : 1 ≤ Y)
    (u : ℝ) (hu : 1 ≤ |u|) :
    ‖∫ x in (1 / 2 - s.re)..2, densityDetectorIntegrand χ X s Y ((x : ℂ) + u * I)‖ ≤
      (2 * (2 * ((χ.modulus : ℝ) + 1) * X * Y ^ 2 * (3 + |s.im|)) *
        |2 - (1 / 2 - s.re)|) / |u| ^ 2 := by
  have hab : 1 / 2 - s.re ≤ 2 := by linarith
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (fun x (hx : x ∈ Ι (1 / 2 - s.re) 2) => densityDetector_high_bound χ X s hs hs1 Y hY x u
      (by rw [uIoc_of_le hab] at hx; exact hx.1.le)
      (by rw [uIoc_of_le hab] at hx; exact hx.2) hu)
  convert h using 1
  ring

 theorem densityDetector_horizontal_tendsto (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (hs : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 1) (Y : ℝ) (hY : 1 ≤ Y) :
    Tendsto (fun u : ℝ => ∫ x in (1 / 2 - s.re)..2,
      densityDetectorIntegrand χ X s Y ((x : ℂ) + u * I)) atTop (𝓝 0) ∧
    Tendsto (fun u : ℝ => ∫ x in (1 / 2 - s.re)..2,
      densityDetectorIntegrand χ X s Y ((x : ℂ) + (-u) * I)) atTop (𝓝 0) := by
  let K := 2 * (2 * ((χ.modulus : ℝ) + 1) * X * Y ^ 2 * (3 + |s.im|)) * |2 - (1 / 2 - s.re)|
  have ht : Tendsto (fun u : ℝ => K / u ^ 2) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))).const_mul K
  constructor
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ ht
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    simpa only [abs_of_nonneg (by linarith : 0 ≤ u)] using
      densityDetector_horizontal_bound χ X s hs hs1 Y hY u (by rwa [abs_of_nonneg (by linarith)])
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ ht
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    have hb := densityDetector_horizontal_bound χ X s hs hs1 Y hY (-u)
      (by simpa only [abs_neg, abs_of_nonneg (by linarith : 0 ≤ u)] using hu)
    simpa only [abs_neg, abs_of_nonneg (by linarith : 0 ≤ u), Complex.ofReal_neg] using hb

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDetectorShift.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory Filter
open scoped Topology

 theorem densityDetector_right_integrable (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (hs : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 1) (Y : ℝ) (hY : 1 ≤ Y) :
    Integrable (fun u : ℝ => densityDetectorIntegrand χ X s Y (2 + u * I)) := by
  let K := 2 * ((χ.modulus : ℝ) + 1) * X * Y ^ 2 * (3 + |s.im|)
  have hg : Integrable (fun u : ℝ => (1 + |u|) ^ (-(2 : ℝ))) := by
    simpa only [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2))
  apply (hg.const_mul (K * 8)).mono'
  · exact (densityDetectorIntegrand_line_continuous χ X s Y (by linarith) 2
      (by norm_num) (by norm_num)).aestronglyMeasurable
  · filter_upwards with u
    have hn := densityDetector_numerator_bound χ X s hs hs1 Y hY 2 u (by linarith) le_rfl
    have hk := densityDetectorKernel_line_bound 2 u (by norm_num)
    rw [densityDetectorIntegrand, norm_mul]
    apply (mul_le_mul hn hk (norm_nonneg _) (by positivity)).trans_eq
    have he : (1 + |u|) * (1 + |u|) ^ (-(3 : ℝ)) = (1 + |u|) ^ (-(2 : ℝ)) := by
      rw [show -(2 : ℝ) = 1 + -(3 : ℝ) by ring,
        Real.rpow_add (by positivity : 0 < 1 + |u|), Real.rpow_one]
    calc
      _ = K * 8 * ((1 + |u|) * (1 + |u|) ^ (-(3 : ℝ))) := by dsimp [K]; ring
      _ = _ := by rw [he]

 theorem densityDetector_zero_contour_shift (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s.re ≤ 1) (hz : χ.L s = 0)
    (Y : ℝ) (hY : 1 ≤ Y) :
    (∫ u : ℝ, densityDetectorIntegrand χ X s Y (((1 / 2 - s.re : ℝ) : ℂ) + u * I)) =
      ∫ u : ℝ, densityDetectorIntegrand χ X s Y (2 + u * I) := by
  obtain ⟨ht, hd⟩ := densityDetector_horizontal_tendsto χ X s hs.le hs1 Y hY
  apply rectangle_vertical_limit _ _ _
    (densityDetector_left_integrable χ X s hs hs1 Y hY)
    (densityDetector_right_integrable χ X s hs.le hs1 Y hY) ht hd
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact densityDetector_rectangle_zero χ X s hz Y (by linarith) (1 / 2 - s.re) 2 (-T) T
    (by linarith) (by linarith) (by norm_num) (by linarith) hT

 theorem densityDetectorMean_at_zero (χ : PrimitiveComplexCharacter) (X : ℕ)
    (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s.re ≤ 1) (hz : χ.L s = 0)
    (Y : ℝ) (hY : 1 ≤ Y) :
    densityDetectorMean χ X s Y = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ u : ℝ,
      densityDetectorIntegrand χ X s Y (((1 / 2 - s.re : ℝ) : ℂ) + u * I) := by
  rw [densityDetectorMean_eq_integral χ X s (by linarith) Y (by linarith)]
  change _ * (∫ u : ℝ, densityDetectorIntegrand χ X s Y (2 + u * I)) = _
  rw [densityDetector_zero_contour_shift χ X s hs hs1 hz Y hY]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDetectorDichotomy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory
open scoped BigOperators

 theorem densityDetector_dichotomy (χ : PrimitiveComplexCharacter) (X : ℕ) (hX : 1 ≤ X)
    (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s.re ≤ 1) (hz : χ.L s = 0)
    (Y : ℝ) (hY : 4 ≤ Y) :
    (1 / 8 : ℝ) ≤ ‖∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => X < n),
      LSeries.term (densityDetectorCharacterCoefficient χ X) s n * densityDetectorWeight (n / Y)‖ ∨
    (1 / 8 : ℝ) ≤ ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ u : ℝ,
      densityDetectorIntegrand χ X s Y (((1 / 2 - s.re : ℝ) : ℂ) + u * I)‖ := by
  let P : ℂ := ∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => X < n),
    LSeries.term (densityDetectorCharacterCoefficient χ X) s n * densityDetectorWeight (n / Y)
  by_cases hp : (1 / 8 : ℝ) ≤ ‖P‖
  · exact Or.inl hp
  · right
    have hsplit := densityDetectorMean_split χ X hX s Y (by linarith)
    have he : densityDetectorWeight (1 / Y) = densityDetectorMean χ X s Y - P := by
      rw [hsplit]
      dsimp [P]
      ring
    have hn := norm_sub_le (densityDetectorMean χ X s Y) P
    rw [← he] at hn
    have hw : (1 / 4 : ℝ) ≤ ‖densityDetectorWeight (1 / Y)‖ :=
      (densityDetectorWeight_at_one_div Y hY).trans (Complex.re_le_norm _)
    have hm : (1 / 8 : ℝ) ≤ ‖densityDetectorMean χ X s Y‖ := by
      have hp' : ‖P‖ < 1 / 8 := lt_of_not_ge hp
      linarith
    rwa [densityDetectorMean_at_zero χ X s hs hs1 hz Y (by linarith)] at hm

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityCriticalDetector.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex MeasureTheory

noncomputable def densityCriticalProduct (χ : PrimitiveComplexCharacter) (X : ℕ)
    (t u : ℝ) : ℂ :=
  χ.L (densityVerticalPoint (1 / 2) (t + u)) *
    densityMollifier X χ.character (densityVerticalPoint (1 / 2) (t + u))

 theorem densityCriticalProduct_continuous (χ : PrimitiveComplexCharacter) (X : ℕ) (t : ℝ) :
    Continuous (densityCriticalProduct χ X t) := by
  have hL : Continuous χ.L := continuous_iff_continuousAt.mpr (fun z => (χ.L_analytic z).continuousAt)
  have hM : Continuous (densityMollifier X χ.character) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    simpa only [zero_add] using (densityMollifier_shift_analytic χ X 0 z).continuousAt
  exact (hL.mul hM).comp (by unfold densityVerticalPoint; fun_prop)

 theorem densityCriticalProduct_bound (χ : PrimitiveComplexCharacter) (X : ℕ) (t u : ℝ) :
    ‖densityCriticalProduct χ X t u‖ ≤
      (2 * ((χ.modulus : ℝ) + 1) * X * (3 + 2 * Real.pi * |t| + 2 * Real.pi)) *
        (1 + |u|) := by
  have hL := density_L_short_positive_bound χ (densityVerticalPoint (1 / 2) (t + u))
    (by simp [densityVerticalPoint]) (by norm_num [densityVerticalPoint])
  have hM := densityMollifier_norm_le χ X (densityVerticalPoint (1 / 2) (t + u))
    (by simp [densityVerticalPoint])
  have ha : |(densityVerticalPoint (1 / 2) (t + u)).im| ≤
      2 * Real.pi * (|t| + |u|) := by
    have him : (densityVerticalPoint (1 / 2) (t + u)).im = 2 * Real.pi * (t + u) := by
      simp [densityVerticalPoint]
    rw [him]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    exact mul_le_mul_of_nonneg_left (abs_add_le t u) (by positivity)
  have hb : 3 + |(densityVerticalPoint (1 / 2) (t + u)).im| ≤
      (3 + 2 * Real.pi * |t| + 2 * Real.pi) * (1 + |u|) := by
    nlinarith [Real.pi_pos, abs_nonneg t, abs_nonneg u,
      show 0 ≤ 2 * Real.pi * |t| * |u| by positivity]
  rw [densityCriticalProduct, norm_mul]
  apply (mul_le_mul hL hM (norm_nonneg _) (by positivity)).trans
  have h := mul_le_mul_of_nonneg_left hb
    (show 0 ≤ 2 * ((χ.modulus : ℝ) + 1) * X by positivity)
  convert h using 1 <;> ring

 theorem densityCriticalProduct_integrable (χ : PrimitiveComplexCharacter) (X : ℕ) (t : ℝ) :
    Integrable (fun u => densityCubicWeight u * ‖densityCriticalProduct χ X t u‖) := by
  let K := 2 * ((χ.modulus : ℝ) + 1) * X * (3 + 2 * Real.pi * |t| + 2 * Real.pi)
  have hg : Integrable (fun u : ℝ => (1 + |u|) ^ (-(2 : ℝ))) := by
    simpa only [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 2))
  apply (hg.const_mul K).mono'
  · exact ((by
      exact continuous_const.div ((continuous_const.add continuous_abs).pow 3)
        (fun u : ℝ => pow_ne_zero 3 (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg u)))) : Continuous densityCubicWeight).mul
      (densityCriticalProduct_continuous χ X t).norm).aestronglyMeasurable
  · filter_upwards with u
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (densityCubicWeight_nonneg _) (norm_nonneg _))]
    calc
      _ ≤ densityCubicWeight u * (K * (1 + |u|)) :=
        mul_le_mul_of_nonneg_left (densityCriticalProduct_bound χ X t u) (densityCubicWeight_nonneg u)
      _ = K * (1 + |u|) ^ (-(2 : ℝ)) := by
        rw [densityCubicWeight, Real.rpow_neg (by positivity), Real.rpow_ofNat]
        field_simp

 theorem densityCubicWeight_scaled (u : ℝ) :
    densityCubicWeight (2 * Real.pi * u) ≤ densityCubicWeight u := by
  unfold densityCubicWeight
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  nlinarith [Real.pi_gt_three, abs_nonneg u]

 theorem densityDetector_scaled_bound (χ : PrimitiveComplexCharacter) (X : ℕ)
    (β t : ℝ) (hβ : 1 / 2 < β) (hβ1 : β ≤ 1) (Y : ℝ) (hY : 1 ≤ Y) (u : ℝ) :
    ‖densityDetectorIntegrand χ X (densityVerticalPoint β t) Y
      (((1 / 2 - β : ℝ) : ℂ) + (2 * Real.pi * u : ℝ) * I)‖ ≤
      (16 * Y ^ (1 / 2 - β) / (β - 1 / 2)) *
        (densityCubicWeight u * ‖densityCriticalProduct χ X t u‖) := by
  have he : densityVerticalPoint β t + (((1 / 2 - β : ℝ) : ℂ) + (2 * Real.pi * u : ℝ) * I) =
      densityVerticalPoint (1 / 2) (t + u) := by
    unfold densityVerticalPoint
    push_cast
    ring
  have hk := densityDetectorKernel_left_bound (β - 1 / 2) (2 * Real.pi * u)
    (by linarith) (by linarith)
  rw [← Complex.ofReal_neg, show -(β - 1 / 2) = 1 / 2 - β by ring,
    ← densityCubicWeight_rpow] at hk
  have hk' := hk.trans (mul_le_mul_of_nonneg_left (densityCubicWeight_scaled u) (by positivity))
  rw [densityDetectorIntegrand, norm_mul, norm_mul, he,
    Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < Y)]
  simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
    sub_zero, add_zero]
  have hh := mul_le_mul_of_nonneg_left hk'
    (show 0 ≤ ‖densityCriticalProduct χ X t u‖ * Y ^ (1 / 2 - β) by positivity)
  convert hh using 1 <;> dsimp [densityCriticalProduct]
  ring

 theorem densityDetectorMean_at_zero_bound (χ : PrimitiveComplexCharacter) (X : ℕ)
    (β t : ℝ) (hβ : 1 / 2 < β) (hβ1 : β ≤ 1)
    (hz : χ.L (densityVerticalPoint β t) = 0) (Y : ℝ) (hY : 1 ≤ Y) :
    ‖densityDetectorMean χ X (densityVerticalPoint β t) Y‖ ≤
      (16 * Y ^ (1 / 2 - β) / (β - 1 / 2)) *
        ∫ u : ℝ, densityCubicWeight u * ‖densityCriticalProduct χ X t u‖ := by
  rw [densityDetectorMean_at_zero χ X _ (by simpa [densityVerticalPoint] using hβ)
    (by simpa [densityVerticalPoint] using hβ1) hz Y hY]
  have hre : (densityVerticalPoint β t).re = β := by simp [densityVerticalPoint]
  rw [hre]
  have hscale := density_fourier_integral_scale (fun u => densityDetectorIntegrand χ X
    (densityVerticalPoint β t) Y (((1 / 2 - β : ℝ) : ℂ) + u * I))
  have hconst : ((1 / (2 * Real.pi) : ℝ) : ℂ) = (2 * (Real.pi : ℂ))⁻¹ := by
    simp
  rw [hconst]
  change ‖(2 * (Real.pi : ℂ))⁻¹ * (∫ u : ℝ, densityDetectorIntegrand χ X
    (densityVerticalPoint β t) Y (((1 / 2 - β : ℝ) : ℂ) + u * I))‖ ≤ _
  rw [hscale]
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_const_mul]
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall (fun _ => norm_nonneg _)
  · exact (densityCriticalProduct_integrable χ X t).const_mul _
  · exact Filter.Eventually.of_forall (densityDetector_scaled_bound χ X β t hβ hβ1 Y hY)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityWeightedMollifier.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Set
open scoped BigOperators

 theorem density_weighted_mollifier_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ X Q : ℕ, 1 ≤ X → 1 ≤ Q → ∀ T : ℝ, 2 ≤ T →
      ∀ F : Finset PrimitiveComplexCharacter, (∀ χ ∈ F, χ.modulus ≤ Q) →
      Integrable (fun t => densityHeightWeight T t * ∑ χ ∈ F,
        ‖densityMollifier X χ.character (densityVerticalPoint (1 / 2) t)‖ ^ 2) ∧
      (∫ t, densityHeightWeight T t * ∑ χ ∈ F,
        ‖densityMollifier X χ.character (densityVerticalPoint (1 / 2) t)‖ ^ 2) ≤
          C * ((X : ℝ) + (Q : ℝ) ^ 2 * T) * (1 + Real.log X) := by
  obtain ⟨C, hC, hb⟩ := density_mollifier_primitive_mean
  refine ⟨C * densityHeightEnergyConstant 0, mul_pos hC (densityHeightEnergyConstant_pos 0), ?_⟩
  intro X Q hX hQ T hT F hF
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hl0 : 0 ≤ Real.log X := Real.log_nonneg hx
  let A := C * ((X : ℝ) + (Q : ℝ) ^ 2 * T) * (1 + Real.log X)
  have hfχ (χ : PrimitiveComplexCharacter) :
      Continuous (fun t => ‖densityMollifier X χ.character (densityVerticalPoint (1 / 2) t)‖ ^ 2) := by
    have h := density_mollifier_family_continuous {χ} X
    simpa using h
  have hball (j : ℕ) :
      (∫ t in densityHeightBall T j, ∑ χ ∈ F,
        ‖densityMollifier X χ.character (densityVerticalPoint (1 / 2) t)‖ ^ 2) ≤
          A * (2 : ℝ) ^ j * (j + 1 : ℝ) ^ 0 := by
    have hp : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hH : 1 ≤ (2 : ℝ) ^ j * T := by nlinarith
    have hh := hb X Q hQ ((2 : ℝ) ^ j * T) hH F hF
    rw [densityHeightBall, integral_finsetSum F (fun χ _ => (hfχ χ).continuousOn.integrableOn_Icc)]
    apply hh.trans
    have hsize : (X : ℝ) + (Q : ℝ) ^ 2 * ((2 : ℝ) ^ j * T) ≤
        ((X : ℝ) + (Q : ℝ) ^ 2 * T) * (2 : ℝ) ^ j := by
      have h := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg X : (0 : ℝ) ≤ X)
      nlinarith
    calc
      _ ≤ C * (((X : ℝ) + (Q : ℝ) ^ 2 * T) * (2 : ℝ) ^ j) * (1 + Real.log X) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize hC.le) (by positivity)
      _ = _ := by dsimp [A]; ring
  obtain ⟨hi, hm⟩ := density_weighted_moment
    (fun t => ∑ χ ∈ F, ‖densityMollifier X χ.character (densityVerticalPoint (1 / 2) t)‖ ^ 2)
    (density_mollifier_family_continuous F X) (fun _ => Finset.sum_nonneg (fun _ _ => by positivity))
    T (by linarith) A (by dsimp [A]; positivity) 0 hball
  refine ⟨hi, hm.trans_eq ?_⟩
  dsimp [A]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityPackedCharacterMoments.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped BigOperators Classical

 theorem density_packed_fourth_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 2 ≤ T →
      ∀ {ι : Type} (S : Finset ι) (c : ι → PrimitiveComplexCharacter) (t : ι → ℝ),
      (∀ i ∈ S, (c i).modulus ≤ Q) → (∀ i ∈ S, |t i| ≤ T) →
      (∀ i ∈ S, ∀ j ∈ S, c i = c j → i ≠ j → 1 ≤ |t i - t j|) →
      (∀ i ∈ S, Integrable (fun v => densityCubicWeight (v - t i) *
        ‖(c i).L (densityVerticalPoint (1 / 2) v)‖ ^ 4)) ∧
      (∑ i ∈ S, ∫ v, densityCubicWeight (v - t i) *
        ‖(c i).L (densityVerticalPoint (1 / 2) v)‖ ^ 4) ≤
          C * ((Q : ℝ) ^ 2 * T) * (Real.log ((Q : ℝ) * T)) ^ 6 := by
  obtain ⟨C, hC, hb⟩ := density_weighted_fourth_moment
  refine ⟨densityKernelPackingConstant * C, mul_pos densityKernelPackingConstant_pos hC, ?_⟩
  intro Q hQ T hT ι S c t hc ht hs
  have hF : ∀ χ ∈ S.image c, χ.modulus ≤ Q := by
    intro χ hχ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hχ
    exact hc i hi
  obtain ⟨hi, hm⟩ := hb Q hQ T hT (S.image c) hF
  obtain ⟨hpi, hpm⟩ := density_packed_moment S c t T (by linarith) ht hs
    (fun χ v => ‖χ.L (densityVerticalPoint (1 / 2) v)‖ ^ 4)
    (fun χ => by simpa using density_L_fourth_family_continuous {χ})
    (fun _ _ => by positivity) hi
  refine ⟨hpi, hpm.trans ?_⟩
  have h := mul_le_mul_of_nonneg_left hm densityKernelPackingConstant_pos.le
  convert h using 1; ring

 theorem density_packed_mollifier_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ X Q : ℕ, 1 ≤ X → 1 ≤ Q → ∀ T : ℝ, 2 ≤ T →
      ∀ {ι : Type} (S : Finset ι) (c : ι → PrimitiveComplexCharacter) (t : ι → ℝ),
      (∀ i ∈ S, (c i).modulus ≤ Q) → (∀ i ∈ S, |t i| ≤ T) →
      (∀ i ∈ S, ∀ j ∈ S, c i = c j → i ≠ j → 1 ≤ |t i - t j|) →
      (∀ i ∈ S, Integrable (fun v => densityCubicWeight (v - t i) *
        ‖densityMollifier X (c i).character (densityVerticalPoint (1 / 2) v)‖ ^ 2)) ∧
      (∑ i ∈ S, ∫ v, densityCubicWeight (v - t i) *
        ‖densityMollifier X (c i).character (densityVerticalPoint (1 / 2) v)‖ ^ 2) ≤
          C * ((X : ℝ) + (Q : ℝ) ^ 2 * T) * (1 + Real.log X) := by
  obtain ⟨C, hC, hb⟩ := density_weighted_mollifier_mean
  refine ⟨densityKernelPackingConstant * C, mul_pos densityKernelPackingConstant_pos hC, ?_⟩
  intro X Q hX hQ T hT ι S c t hc ht hs
  have hF : ∀ χ ∈ S.image c, χ.modulus ≤ Q := by
    intro χ hχ
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hχ
    exact hc i hi
  obtain ⟨hi, hm⟩ := hb X Q hX hQ T hT (S.image c) hF
  obtain ⟨hpi, hpm⟩ := density_packed_moment S c t T (by linarith) ht hs
    (fun χ v => ‖densityMollifier X χ.character (densityVerticalPoint (1 / 2) v)‖ ^ 2)
    (fun χ => by simpa using density_mollifier_family_continuous {χ} X)
    (fun _ _ => by positivity) hi
  refine ⟨hpi, hpm.trans ?_⟩
  have h := mul_le_mul_of_nonneg_left hm densityKernelPackingConstant_pos.le
  convert h using 1; ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityWeightedProductCauchy.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped BigOperators

 theorem density_product_cauchy (w f g : ℝ → ℝ)
    (hw : ∀ x, 0 ≤ w x)
    (hff : Integrable (fun x => w x * f x ^ 2))
    (hgg : Integrable (fun x => w x * g x ^ 2))
    (hfg : Integrable (fun x => w x * f x * g x)) :
    (∫ x, w x * f x * g x) ^ 2 ≤
      (∫ x, w x * f x ^ 2) * ∫ x, w x * g x ^ 2 := by
  let A := ∫ x, w x * f x ^ 2
  let B := ∫ x, w x * f x * g x
  let D := ∫ x, w x * g x ^ 2
  have hA : 0 ≤ A := integral_nonneg (fun x => mul_nonneg (hw x) (sq_nonneg _))
  have hq (t : ℝ) : 0 ≤ D - 2 * t * B + t ^ 2 * A := by
    have he : (fun x => w x * (g x - t * f x) ^ 2) =
        (fun x => (w x * g x ^ 2 - (2 * t) * (w x * f x * g x)) + t ^ 2 * (w x * f x ^ 2)) := by
      funext x
      ring
    have hh := integral_add (hgg.sub (hfg.const_mul (2 * t))) (hff.const_mul (t ^ 2))
    have hs := integral_sub hgg (hfg.const_mul (2 * t))
    simp only [Pi.sub_apply] at hh hs
    have hn : 0 ≤ ∫ x, w x * (g x - t * f x) ^ 2 :=
      integral_nonneg (fun x => mul_nonneg (hw x) (sq_nonneg _))
    rw [he, hh, hs, integral_const_mul, integral_const_mul] at hn
    exact hn
  change B ^ 2 ≤ A * D
  by_cases ha : 0 < A
  · have ht : (B / A) * A = B := div_mul_cancel₀ B ha.ne'
    have hh := hq (B / A)
    have hm := mul_nonneg ha.le hh
    have hs := congrArg (fun x : ℝ => x ^ 2) ht
    nlinarith
  · have ha0 : A = 0 := le_antisymm (le_of_not_gt ha) hA
    by_cases hb : B = 0
    · simp [ha0, hb]
    · have ht : ((D + 1) / (2 * B)) * (2 * B) = D + 1 :=
        div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hb)
      have hh := hq ((D + 1) / (2 * B))
      rw [ha0, mul_zero, add_zero] at hh
      nlinarith

 theorem density_finite_product_cauchy {ι : Type*} (S : Finset ι)
    (w f g : ι → ℝ → ℝ) (hw : ∀ i ∈ S, ∀ x, 0 ≤ w i x)
    (hff : ∀ i ∈ S, Integrable (fun x => w i x * f i x ^ 2))
    (hgg : ∀ i ∈ S, Integrable (fun x => w i x * g i x ^ 2))
    (hfg : ∀ i ∈ S, Integrable (fun x => w i x * f i x * g i x)) :
    (∑ i ∈ S, ∫ x, w i x * f i x * g i x) ^ 2 ≤
      (∑ i ∈ S, ∫ x, w i x * f i x ^ 2) *
        ∑ i ∈ S, ∫ x, w i x * g i x ^ 2 := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (fun i hi => integral_nonneg (fun x => mul_nonneg (hw i hi x) (sq_nonneg _)))
    (fun i hi => integral_nonneg (fun x => mul_nonneg (hw i hi x) (sq_nonneg _)))
  intro i hi
  exact density_product_cauchy (w i) (f i) (g i) (hw i hi) (hff i hi) (hgg i hi) (hfg i hi)

 theorem density_finite_product_fourth {ι : Type*} (S : Finset ι)
    (w f g : ι → ℝ → ℝ) (hw : ∀ i ∈ S, ∀ x, 0 ≤ w i x)
    (h0 : ∀ i ∈ S, Integrable (w i))
    (h2 : ∀ i ∈ S, Integrable (fun x => w i x * f i x ^ 2))
    (h4 : ∀ i ∈ S, Integrable (fun x => w i x * f i x ^ 4))
    (hg : ∀ i ∈ S, Integrable (fun x => w i x * g i x ^ 2))
    (hfg : ∀ i ∈ S, Integrable (fun x => w i x * f i x * g i x)) :
    (∑ i ∈ S, ∫ x, w i x * f i x * g i x) ^ 4 ≤
      (∑ i ∈ S, ∫ x, w i x) * (∑ i ∈ S, ∫ x, w i x * f i x ^ 4) *
        (∑ i ∈ S, ∫ x, w i x * g i x ^ 2) ^ 2 := by
  have hfirst := density_finite_product_cauchy S w f g hw h2 hg hfg
  have hsecond := density_finite_product_cauchy S w (fun _ _ => 1) (fun i x => f i x ^ 2) hw
    (fun i hi => by simpa using h0 i hi)
    (fun i hi => by simpa only [← pow_mul] using h4 i hi)
    (fun i hi => by simpa using h2 i hi)
  simp only [one_pow, mul_one, ← pow_mul] at hsecond
  calc
    _ = ((∑ i ∈ S, ∫ x, w i x * f i x * g i x) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ S, ∫ x, w i x * f i x ^ 2) *
        (∑ i ∈ S, ∫ x, w i x * g i x ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hfirst 2
    _ = (∑ i ∈ S, ∫ x, w i x * f i x ^ 2) ^ 2 *
        (∑ i ∈ S, ∫ x, w i x * g i x ^ 2) ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_right hsecond (sq_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityCubicIntegrability.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory

 theorem densityCubicWeight_continuous : Continuous densityCubicWeight := by
  unfold densityCubicWeight
  exact continuous_const.div ((continuous_const.add continuous_abs).pow 3)
    (fun u : ℝ => pow_ne_zero 3 (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg u))))

 theorem densityCubicWeight_integrable : Integrable densityCubicWeight := by
  have h : Integrable (fun v : ℝ => (1 + ‖v‖) ^ (-(3 : ℝ))) :=
    integrable_one_add_norm (E := ℝ) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 3)
  simpa only [Real.norm_eq_abs, ← densityCubicWeight_rpow] using h

 theorem densityCubicWeight_shift_integrable (t : ℝ) :
    Integrable (fun v => densityCubicWeight (v - t)) :=
  densityCubicWeight_integrable.comp_sub_right t

 theorem densityCubicWeight_shift_integral (t : ℝ) :
    (∫ v, densityCubicWeight (v - t)) = ∫ v, densityCubicWeight v :=
  integral_sub_right_eq_self densityCubicWeight t

 theorem density_cubic_mixed_integrable (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ v, 0 ≤ f v) (hg0 : ∀ v, 0 ≤ g v) (t : ℝ)
    (h4 : Integrable (fun v => densityCubicWeight (v - t) * f v ^ 4))
    (h2g : Integrable (fun v => densityCubicWeight (v - t) * g v ^ 2)) :
    Integrable (fun v => densityCubicWeight (v - t) * f v ^ 2) ∧
    Integrable (fun v => densityCubicWeight (v - t) * f v * g v) := by
  have hwc : Continuous (fun v => densityCubicWeight (v - t)) :=
    densityCubicWeight_continuous.comp (continuous_id.sub continuous_const)
  have h2 : Integrable (fun v => densityCubicWeight (v - t) * f v ^ 2) := by
    apply ((densityCubicWeight_shift_integrable t).add h4).mono'
      (hwc.mul (hf.pow 2)).aestronglyMeasurable
    filter_upwards with v
    change ‖densityCubicWeight (v - t) * f v ^ 2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (densityCubicWeight_nonneg _) (sq_nonneg _))]
    have h : f v ^ 2 ≤ 1 + f v ^ 4 := by nlinarith [sq_nonneg (f v ^ 2 - 1)]
    have hh := mul_le_mul_of_nonneg_left h (densityCubicWeight_nonneg (v - t))
    simpa only [mul_add, mul_one, Pi.add_apply] using hh
  refine ⟨h2, ?_⟩
  apply (h2.add h2g).mono' ((hwc.mul hf).mul hg).aestronglyMeasurable
  filter_upwards with v
  change ‖densityCubicWeight (v - t) * f v * g v‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (mul_nonneg (densityCubicWeight_nonneg _) (hf0 v)) (hg0 v))]
  have h : f v * g v ≤ f v ^ 2 + g v ^ 2 := by nlinarith [sq_nonneg (f v - g v)]
  have hh := mul_le_mul_of_nonneg_left h (densityCubicWeight_nonneg (v - t))
  simpa only [mul_add, mul_assoc, Pi.add_apply] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityPackedProduct.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped BigOperators Classical

 theorem density_packed_product_fourth :
    ∃ C : ℝ, 0 < C ∧ ∀ X Q : ℕ, 1 ≤ X → 1 ≤ Q → ∀ T : ℝ, 2 ≤ T →
      ∀ {ι : Type} (S : Finset ι) (c : ι → PrimitiveComplexCharacter) (t : ι → ℝ),
      (∀ i ∈ S, (c i).modulus ≤ Q) → (∀ i ∈ S, |t i| ≤ T) →
      (∀ i ∈ S, ∀ j ∈ S, c i = c j → i ≠ j → 1 ≤ |t i - t j|) →
      (∑ i ∈ S, ∫ v, densityCubicWeight (v - t i) *
        ‖(c i).L (densityVerticalPoint (1 / 2) v)‖ *
        ‖densityMollifier X (c i).character (densityVerticalPoint (1 / 2) v)‖) ^ 4 ≤
          C * S.card * ((Q : ℝ) ^ 2 * T) * ((X : ℝ) + (Q : ℝ) ^ 2 * T) ^ 2 *
            (Real.log ((Q : ℝ) * T)) ^ 6 * (1 + Real.log X) ^ 2 := by
  obtain ⟨C4, hC4, hfourth⟩ := density_packed_fourth_moment
  obtain ⟨C2, hC2, hsecond⟩ := density_packed_mollifier_mean
  let W0 := 1 + ∫ v, densityCubicWeight v
  have hW0 : 0 < W0 := by
    have hn : 0 ≤ ∫ v : ℝ, densityCubicWeight v :=
      integral_nonneg (fun v => densityCubicWeight_nonneg v)
    dsimp [W0]
    linarith
  refine ⟨W0 * C4 * C2 ^ 2, by positivity, ?_⟩
  intro X Q hX hQ T hT ι S c t hc ht hs
  obtain ⟨hi4, hb4⟩ := hfourth Q hQ T hT S c t hc ht hs
  obtain ⟨hiM, hbM⟩ := hsecond X Q hX hQ T hT S c t hc ht hs
  let f := fun i v => ‖(c i).L (densityVerticalPoint (1 / 2) v)‖
  let g := fun i v => ‖densityMollifier X (c i).character (densityVerticalPoint (1 / 2) v)‖
  let w := fun i v => densityCubicWeight (v - t i)
  have hfc (i : ι) : Continuous (f i) := by
    have hl : Continuous (c i).L := continuous_iff_continuousAt.mpr (fun z => ((c i).L_analytic z).continuousAt)
    exact (hl.comp (by unfold densityVerticalPoint; fun_prop)).norm
  have hgc (i : ι) : Continuous (g i) := by
    have hm : Continuous (densityMollifier X (c i).character) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      simpa only [zero_add] using (densityMollifier_shift_analytic (c i) X 0 z).continuousAt
    exact (hm.comp (by unfold densityVerticalPoint; fun_prop)).norm
  have hmixed (i : ι) (hi : i ∈ S) := density_cubic_mixed_integrable (f i) (g i)
    (hfc i) (hgc i) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (t i) (hi4 i hi) (hiM i hi)
  have hpow := density_finite_product_fourth S w f g
    (fun _ _ _ => densityCubicWeight_nonneg _)
    (fun i _ => densityCubicWeight_shift_integrable (t i))
    (fun i hi => (hmixed i hi).1) hi4 hiM (fun i hi => (hmixed i hi).2)
  have hweight : (∑ i ∈ S, ∫ v, w i v) ≤ (S.card : ℝ) * W0 := by
    dsimp [w]
    simp_rw [densityCubicWeight_shift_integral]
    simp only [Finset.sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    dsimp [W0]
    linarith
  have hf4non : 0 ≤ ∑ i ∈ S, ∫ v, w i v * f i v ^ 4 :=
    Finset.sum_nonneg (fun i _ => integral_nonneg (fun v => mul_nonneg (densityCubicWeight_nonneg _) (by positivity)))
  have hmnon : 0 ≤ ∑ i ∈ S, ∫ v, w i v * g i v ^ 2 :=
    Finset.sum_nonneg (fun i _ => integral_nonneg (fun v => mul_nonneg (densityCubicWeight_nonneg _) (sq_nonneg _)))
  have hWnon : 0 ≤ (S.card : ℝ) * W0 := by positivity
  have hWM := mul_le_mul hweight hb4 hf4non hWnon
  have hMsq := pow_le_pow_left₀ hmnon hbM 2
  apply hpow.trans
  calc
    _ ≤ ((S.card : ℝ) * W0) *
        (C4 * ((Q : ℝ) ^ 2 * T) * (Real.log ((Q : ℝ) * T)) ^ 6) *
        (C2 * ((X : ℝ) + (Q : ℝ) ^ 2 * T) * (1 + Real.log X)) ^ 2 :=
      mul_le_mul hWM hMsq (sq_nonneg _) (by positivity)
    _ = _ := by ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityCriticalMass.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory

noncomputable def densityCriticalMass (χ : PrimitiveComplexCharacter) (X : ℕ) (t : ℝ) : ℝ :=
  ∫ v, densityCubicWeight (v - t) * ‖χ.L (densityVerticalPoint (1 / 2) v)‖ *
    ‖densityMollifier X χ.character (densityVerticalPoint (1 / 2) v)‖

 theorem densityCriticalMass_nonneg (χ : PrimitiveComplexCharacter) (X : ℕ) (t : ℝ) :
    0 ≤ densityCriticalMass χ X t :=
  integral_nonneg (fun _ => mul_nonneg (mul_nonneg (densityCubicWeight_nonneg _) (norm_nonneg _)) (norm_nonneg _))

 theorem densityCriticalMass_eq (χ : PrimitiveComplexCharacter) (X : ℕ) (t : ℝ) :
    (∫ u, densityCubicWeight u * ‖densityCriticalProduct χ X t u‖) = densityCriticalMass χ X t := by
  have he := integral_add_right_eq_self (μ := volume)
    (fun v => densityCubicWeight (v - t) * ‖χ.L (densityVerticalPoint (1 / 2) v)‖ *
      ‖densityMollifier X χ.character (densityVerticalPoint (1 / 2) v)‖) t
  convert he using 1
  apply integral_congr_ae
  filter_upwards with u
  simp only [add_sub_cancel_right, densityCriticalProduct, norm_mul]
  rw [add_comm u t]
  ring
  rfl

 theorem densityDetector_uniform_mass_bound (χ : PrimitiveComplexCharacter) (X : ℕ)
    (σ β t : ℝ) (hσ : 1 / 2 < σ) (hβ : σ ≤ β) (hβ1 : β ≤ 1)
    (hz : χ.L (densityVerticalPoint β t) = 0) (Y : ℝ) (hY : 1 ≤ Y) :
    ‖densityDetectorMean χ X (densityVerticalPoint β t) Y‖ ≤
      (16 * Y ^ (1 / 2 - σ) / (σ - 1 / 2)) * densityCriticalMass χ X t := by
  have hm := densityDetectorMean_at_zero_bound χ X β t (hσ.trans_le hβ) hβ1 hz Y hY
  rw [densityCriticalMass_eq] at hm
  apply hm.trans
  apply mul_le_mul_of_nonneg_right _ (densityCriticalMass_nonneg χ X t)
  calc
    _ ≤ (16 * Y ^ (1 / 2 - σ)) / (β - 1 / 2) := by
      apply div_le_div_of_nonneg_right _ (by linarith)
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hY (by linarith)) (by norm_num)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityIntegralAlternative.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped BigOperators Classical

 theorem density_count_cube (R I K D : ℝ) (hR : 0 ≤ R) (hD : 0 ≤ D)
    (hlower : R ≤ K * I) (hfourth : I ^ 4 ≤ R * D) : R ^ 3 ≤ K ^ 4 * D := by
  by_cases hzero : R = 0
  · simpa only [hzero, zero_pow (by decide : (3 : ℕ) ≠ 0)] using
      mul_nonneg (by positivity : 0 ≤ K ^ 4) hD
  · have hpos : 0 < R := lt_of_le_of_ne hR (Ne.symm hzero)
    have hp := pow_le_pow_left₀ hR hlower 4
    rw [mul_pow] at hp
    have hu := mul_le_mul_of_nonneg_left hfourth (by positivity : 0 ≤ K ^ 4)
    have hh : R * R ^ 3 ≤ R * (K ^ 4 * D) := by nlinarith
    exact (mul_le_mul_iff_right₀ hpos).mp (by simpa only [mul_comm R] using hh)

 theorem density_integral_alternative_count :
    ∃ C : ℝ, 0 < C ∧ ∀ X Q : ℕ, 1 ≤ X → 1 ≤ Q → ∀ T σ Y : ℝ,
      2 ≤ T → 1 / 2 < σ → 1 ≤ Y →
      ∀ {ι : Type} (S : Finset ι) (c : ι → PrimitiveComplexCharacter) (β t : ι → ℝ),
      (∀ i ∈ S, (c i).modulus ≤ Q) → (∀ i ∈ S, |t i| ≤ T) →
      (∀ i ∈ S, ∀ j ∈ S, c i = c j → i ≠ j → 1 ≤ |t i - t j|) →
      (∀ i ∈ S, σ ≤ β i ∧ β i ≤ 1 ∧ (c i).L (densityVerticalPoint (β i) (t i)) = 0) →
      (∀ i ∈ S, (1 / 8 : ℝ) ≤ ‖densityDetectorMean (c i) X (densityVerticalPoint (β i) (t i)) Y‖) →
      (S.card : ℝ) ^ 3 ≤ C * (128 * Y ^ (1 / 2 - σ) / (σ - 1 / 2)) ^ 4 *
        ((Q : ℝ) ^ 2 * T) * ((X : ℝ) + (Q : ℝ) ^ 2 * T) ^ 2 *
        (Real.log ((Q : ℝ) * T)) ^ 6 * (1 + Real.log X) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := density_packed_product_fourth
  refine ⟨C, hC, ?_⟩
  intro X Q hX hQ T σ Y hT hσ hY ι S c β t hc ht hsep hz hlarge
  let I0 := ∑ i ∈ S, densityCriticalMass (c i) X (t i)
  let K := 128 * Y ^ (1 / 2 - σ) / (σ - 1 / 2)
  let D := C * ((Q : ℝ) ^ 2 * T) * ((X : ℝ) + (Q : ℝ) ^ 2 * T) ^ 2 *
    (Real.log ((Q : ℝ) * T)) ^ 6 * (1 + Real.log X) ^ 2
  have hlower : (S.card : ℝ) ≤ K * I0 := by
    have hsum : (∑ _i ∈ S, (1 / 8 : ℝ)) ≤
        ∑ i ∈ S, (16 * Y ^ (1 / 2 - σ) / (σ - 1 / 2)) * densityCriticalMass (c i) X (t i) := by
      apply Finset.sum_le_sum
      intro i hi
      exact (hlarge i hi).trans (densityDetector_uniform_mass_bound (c i) X σ (β i) (t i)
        hσ (hz i hi).1 (hz i hi).2.1 (hz i hi).2.2 Y hY)
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    have hh := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 8)
    convert hh using 1
    · ring
    · dsimp [K, I0]
      ring
  have hfourth : I0 ^ 4 ≤ (S.card : ℝ) * D := by
    have h := hb X Q hX hQ T hT S c t hc ht hsep
    change I0 ^ 4 ≤ _ at h
    convert h using 1
    dsimp [D]
    ring
  have hmain := density_count_cube (S.card : ℝ) I0 K D (Nat.cast_nonneg _) (by dsimp [D]; positivity)
    hlower hfourth
  convert hmain using 1
  dsimp [K, D]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityIntegralBalanced.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped BigOperators Classical

 theorem density_integral_alternative_balanced :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 1 ≤ Q → ∀ T σ : ℝ,
      2 ≤ T → 1 / 2 < σ → σ ≤ 1 →
      1 / Real.log ((Q : ℝ) ^ 2 * T) ≤ σ - 1 / 2 →
      ∃ X : ℕ, 1 ≤ X ∧ (Q : ℝ) ^ 2 * T ≤ X ∧
      ∀ {ι : Type} (S : Finset ι) (c : ι → PrimitiveComplexCharacter) (β t : ι → ℝ),
      (∀ i ∈ S, (c i).modulus ≤ Q) → (∀ i ∈ S, |t i| ≤ T) →
      (∀ i ∈ S, ∀ j ∈ S, c i = c j → i ≠ j → 1 ≤ |t i - t j|) →
      (∀ i ∈ S, σ ≤ β i ∧ β i ≤ 1 ∧ (c i).L (densityVerticalPoint (β i) (t i)) = 0) →
      (∀ i ∈ S, (1 / 8 : ℝ) ≤ ‖densityDetectorMean (c i) X (densityVerticalPoint (β i) (t i))
        (((Q : ℝ) ^ 2 * T) ^ densityBalanceExponent σ)‖) →
      (S.card : ℝ) ^ 3 ≤ C * (((Q : ℝ) ^ 2 * T) ^ densityTargetExponent σ) ^ 3 *
        (Real.log ((Q : ℝ) * T)) ^ 12 := by
  obtain ⟨C, hC, hb⟩ := density_integral_alternative_count
  refine ⟨C * 256 ^ 4 * 17 ^ 2 * 20 ^ 2, by positivity, ?_⟩
  intro Q hQ T σ hT hσ hσ1 hgap
  obtain ⟨X, hX, hXB, hsize, hlogX⟩ := density_detector_cutoff Q hQ T hT
  refine ⟨X, hX, hXB, ?_⟩
  intro ι S c β t hc ht hs hz hlarge
  let B := (Q : ℝ) ^ 2 * T
  let Y := B ^ densityBalanceExponent σ
  let L := Real.log ((Q : ℝ) * T)
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hB : 1 ≤ B := by dsimp [B]; nlinarith
  have hBp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hY : 1 ≤ Y := Real.one_le_rpow hB (le_trans zero_le_one (density_balance_at_least_one σ hσ.le hσ1))
  have hYp : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hL : 0 ≤ L := Real.log_nonneg (by nlinarith)
  have hXlog : 0 ≤ 1 + Real.log X := by
    have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
    have h := Real.log_nonneg hx
    linarith
  have hK : 128 * Y ^ (1 / 2 - σ) / (σ - 1 / 2) ≤
      256 * Y ^ (1 / 2 - σ) * L := by
    have h := density_away_inverse_gap Q hQ T σ hT hσ hgap
    have hm := mul_le_mul_of_nonneg_left h
      (show 0 ≤ 128 * Y ^ (1 / 2 - σ) by positivity)
    convert hm using 1
    · ring
    · dsimp [L]
      ring
  have hpow : (Y ^ (1 / 2 - σ)) ^ (4 : ℕ) = Y ^ (2 - 4 * σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hYp.le]
    congr 1
    ring
  have hK4 : (128 * Y ^ (1 / 2 - σ) / (σ - 1 / 2)) ^ 4 ≤
      256 ^ 4 * Y ^ (2 - 4 * σ) * L ^ 4 := by
    have h := pow_le_pow_left₀ (by positivity) hK 4
    simpa only [mul_pow, hpow] using h
  have hcount := hb X Q hX hQ T σ Y hT hσ hY S c β t hc ht hs hz hlarge
  apply hcount.trans
  calc
    _ ≤ C * (256 ^ 4 * Y ^ (2 - 4 * σ) * L ^ 4) * B * (17 * B) ^ 2 * L ^ 6 * (20 * L) ^ 2 := by
      gcongr
    _ = (C * 256 ^ 4 * 17 ^ 2 * 20 ^ 2) * (B ^ 3 * Y ^ (2 - 4 * σ)) * L ^ 12 := by ring
    _ = _ := by rw [density_balance_identity B σ hBp (by linarith)]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDetectorPolynomial.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Complex
open scoped BigOperators Classical

 theorem densityDetectorWeight_norm_le_one (x : ℝ) (hx : 0 ≤ x) : ‖densityDetectorWeight x‖ ≤ 1 := by
  by_cases h1 : 1 ≤ x
  · rw [densityDetectorWeight_zero x h1, norm_zero]
    norm_num
  · have hle : x ≤ 1 := le_of_not_ge h1
    rw [densityDetectorWeight_eq x hle, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ (1 - x) ^ 2 / 2)]
    nlinarith

noncomputable def densityPolynomialCoefficient (X : ℕ) (Y : ℝ) (n : ℕ) : ℂ :=
  if X < n then densityDetectorCoefficient X n * densityDetectorWeight (n / Y) else 0

 theorem densityPolynomialCoefficient_norm (X : ℕ) (Y : ℝ) (hY : 0 < Y) (n : ℕ) :
    ‖densityPolynomialCoefficient X Y n‖ ≤ n.divisors.card := by
  unfold densityPolynomialCoefficient
  split_ifs
  · rw [norm_mul]
    exact (mul_le_mul (densityDetectorCoefficient_norm X n)
      (densityDetectorWeight_norm_le_one (n / Y) (by positivity)) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  · simp

 theorem densityPolynomialCoefficient_below (X n : ℕ) (Y : ℝ) (hn : n ≤ X) :
    densityPolynomialCoefficient X Y n = 0 := by
  simp [densityPolynomialCoefficient, Nat.not_lt.mpr hn]

 theorem densityPolynomialCoefficient_above (X n : ℕ) (Y : ℝ) (hY : 0 < Y) (hn : Y ≤ n) :
    densityPolynomialCoefficient X Y n = 0 := by
  simp [densityPolynomialCoefficient, densityDetectorWeight_zero (n / Y)
    ((le_div_iff₀ hY).mpr (by simpa using hn))]

 theorem densityDetector_polynomial (χ : PrimitiveComplexCharacter) (X : ℕ) (Y β t : ℝ) :
    (∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => X < n),
      LSeries.term (densityDetectorCharacterCoefficient χ X) (densityVerticalPoint β t) n *
        densityDetectorWeight (n / Y)) =
      densityCharacterPolynomial (Finset.Icc 1 ⌊Y⌋₊)
        (densityVerticalCoeff (densityPolynomialCoefficient X Y) β) χ.character t := by
  rw [Finset.sum_filter]
  unfold densityCharacterPolynomial
  apply Finset.sum_congr rfl
  intro n hn
  have hnp : 0 < n := (Finset.mem_Icc.mp hn).1
  by_cases hX : X < n
  · rw [ite_eq_left hX, LSeries.term_of_ne_zero hnp.ne', densityDetectorCharacterCoefficient,
      density_vertical_term _ β t n hnp]
    unfold densityVerticalCoeff densityPolynomialCoefficient
    rw [ite_eq_left hX]
    ring
  · simp [hX, densityVerticalCoeff, densityPolynomialCoefficient]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDetectorBlocks.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

 theorem densityDetector_polynomial_extended (χ : PrimitiveComplexCharacter) (X N : ℕ)
    (Y : ℝ) (hY : 0 < Y) (hN : ⌊Y⌋₊ ≤ N) (β t : ℝ) :
    (∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => X < n),
      LSeries.term (densityDetectorCharacterCoefficient χ X) (densityVerticalPoint β t) n *
        densityDetectorWeight (n / Y)) =
      densityCharacterPolynomial (Finset.Icc 1 N)
        (densityVerticalCoeff (densityPolynomialCoefficient X Y) β) χ.character t := by
  rw [densityDetector_polynomial]
  unfold densityCharacterPolynomial
  apply Finset.sum_subset
  · intro n hn
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans hN⟩
  · intro n hn hn'
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hfloor : ⌊Y⌋₊ < n := by
      have hnnot : ¬ n ≤ ⌊Y⌋₊ := fun h => hn' (Finset.mem_Icc.mpr ⟨hn1, h⟩)
      omega
    have hyn : Y < n := (Nat.floor_lt hY.le).mp hfloor
    rw [densityVerticalCoeff, densityPolynomialCoefficient_above X n Y hY hyn.le]
    simp

 theorem densityDetector_polynomial_blocks (χ : PrimitiveComplexCharacter) (X J : ℕ)
    (hX : 1 ≤ X) (Y : ℝ) (hY : 0 < Y) (hcover : ⌊Y⌋₊ ≤ 2 ^ J * X) (β t : ℝ) :
    (∑ n ∈ (Finset.Icc 1 ⌊Y⌋₊).filter (fun n => X < n),
      LSeries.term (densityDetectorCharacterCoefficient χ X) (densityVerticalPoint β t) n *
        densityDetectorWeight (n / Y)) =
      ∑ j ∈ Finset.range J, densityCharacterPolynomial
        (Finset.Ioc (2 ^ j * X) (2 * (2 ^ j * X)))
        (densityVerticalCoeff (densityPolynomialCoefficient X Y) β) χ.character t := by
  rw [densityDetector_polynomial_extended χ X (2 ^ J * X) Y hY hcover]
  unfold densityCharacterPolynomial
  rw [density_dyadic_partition X J hX]
  have hhead : (∑ n ∈ Finset.Icc 1 X,
      densityVerticalCoeff (densityPolynomialCoefficient X Y) β n * χ.character (n : ZMod χ.modulus) *
        realAdditivePhase (-(Real.log n * t))) = 0 := by
    apply Finset.sum_eq_zero
    intro n hn
    rw [densityVerticalCoeff, densityPolynomialCoefficient_below X n Y (Finset.mem_Icc.mp hn).2]
    simp
  rw [hhead, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  rw [pow_succ]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/ZeroDensity/DensityDyadicBlockCost.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

 theorem density_dyadic_power_cost (m Y Q T σ : ℝ) (hm : 0 < m) (hmY : m ≤ Y)
    (hT : 1 ≤ T) (_hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
    ((2 * m + Q ^ 2 * (T + 1)) * (2 * m)) / m ^ (2 * σ) ≤
      4 * (Y ^ (2 - 2 * σ) + (Q ^ 2 * T) * m ^ (1 - 2 * σ)) := by
  have hq : Q ^ 2 * (T + 1) ≤ 2 * (Q ^ 2 * T) := by nlinarith [sq_nonneg Q]
  have hfirst := Real.rpow_le_rpow hm.le hmY (by linarith : 0 ≤ 2 - 2 * σ)
  have hpower2 : m ^ (2 - 2 * σ) = m ^ 2 / m ^ (2 * σ) := by
    rw [Real.rpow_sub hm, Real.rpow_two]
  have hpower1 : m ^ (1 - 2 * σ) = m / m ^ (2 * σ) := by
    rw [Real.rpow_sub hm, Real.rpow_one]
  calc
    _ ≤ (4 * (m + Q ^ 2 * T) * m) / m ^ (2 * σ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith
    _ = 4 * (m ^ (2 - 2 * σ) + (Q ^ 2 * T) * m ^ (1 - 2 * σ)) := by
      rw [hpower2, hpower1]
      ring
    _ ≤ _ := by gcongr

 theorem density_dyadic_log_cost (m Y : ℝ) (hm : 1 ≤ m) (hmY : m ≤ Y) :
    (2 + 64 * (Real.log (2 * m + 1)) ^ 2) * (2 + (Real.log (2 * m + 1)) ^ 2) *
      (1 + Real.log (2 * m)) ^ 3 ≤ 198 * (1 + Real.log (2 * Y + 1)) ^ 7 := by
  let L := 1 + Real.log (2 * Y + 1)
  have hY : 1 ≤ Y := hm.trans hmY
  have hlog : 0 ≤ Real.log (2 * Y + 1) := Real.log_nonneg (by linarith)
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have h1 : 0 ≤ Real.log (2 * m + 1) := Real.log_nonneg (by linarith)
  have h1L : Real.log (2 * m + 1) ≤ L := by
    have h := Real.log_le_log (by linarith : 0 < 2 * m + 1) (by linarith : 2 * m + 1 ≤ 2 * Y + 1)
    dsimp [L]
    linarith
  have hs : (Real.log (2 * m + 1)) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ h1 h1L 2
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have ha : 2 + 64 * (Real.log (2 * m + 1)) ^ 2 ≤ 66 * L ^ 2 := by nlinarith
  have hb : 2 + (Real.log (2 * m + 1)) ^ 2 ≤ 3 * L ^ 2 := by nlinarith
  have hc0 : 0 ≤ 1 + Real.log (2 * m) := by
    have h := Real.log_nonneg (by linarith : 1 ≤ 2 * m)
    linarith
  have hc : 1 + Real.log (2 * m) ≤ L := by
    dsimp [L]
    have h : Real.log (2 * m) ≤ Real.log (2 * Y + 1) :=
      Real.log_le_log (by linarith : 0 < 2 * m) (by linarith : 2 * m ≤ 2 * Y + 1)
    exact add_le_add le_rfl h
  calc
    _ ≤ (66 * L ^ 2) * (3 * L ^ 2) * L ^ 3 := by
      exact mul_le_mul (mul_le_mul ha hb (by positivity) (by positivity))
        (pow_le_pow_left₀ hc0 hc 3) (by positivity) (by positivity)
    _ = _ := by dsimp [L]; ring

 theorem density_dyadic_total_cost (C x m Y Q T σ : ℝ) (hC : 0 ≤ C)
    (hx : 1 ≤ x) (hxm : x ≤ m) (hmY : m ≤ Y) (hT : 1 ≤ T)
    (hσ : 1 / 2 ≤ σ) (hσ1 : σ ≤ 1) :
    C * (2 * m + Q ^ 2 * (T + 1)) *
      (2 + 64 * (Real.log (2 * m + 1)) ^ 2) * (2 + (Real.log (2 * m + 1)) ^ 2) *
      (2 * m * (1 + Real.log (2 * m)) ^ 3 / m ^ (2 * σ)) ≤
    (792 * C) * (1 + Real.log (2 * Y + 1)) ^ 7 *
      (Y ^ (2 - 2 * σ) + Q ^ 2 * T * x ^ (1 - 2 * σ)) := by
  have hm : 0 < m := by linarith
  have hlogY : 0 ≤ Real.log (2 * Y + 1) := Real.log_nonneg (by linarith)
  have hl := density_dyadic_log_cost m Y (hx.trans hxm) hmY
  have hp := density_dyadic_power_cost m Y Q T σ hm hmY hT hσ hσ1
  have hr := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < x) hxm (by linarith : 1 - 2 * σ ≤ 0)
  have hp' : ((2 * m + Q ^ 2 * (T + 1)) * (2 * m)) / m ^ (2 * σ) ≤
      4 * (Y ^ (2 - 2 * σ) + Q ^ 2 * T * x ^ (1 - 2 * σ)) := by
    apply hp.trans
    gcongr
  calc
    _ = C * ((2 + 64 * (Real.log (2 * m + 1)) ^ 2) * (2 + (Real.log (2 * m + 1)) ^ 2) *
      (1 + Real.log (2 * m)) ^ 3) * (((2 * m + Q ^ 2 * (T + 1)) * (2 * m)) / m ^ (2 * σ)) := by ring
    _ ≤ C * (198 * (1 + Real.log (2 * Y + 1)) ^ 7) *
        (4 * (Y ^ (2 - 2 * σ) + Q ^ 2 * T * x ^ (1 - 2 * σ))) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hl hC) hp' (by positivity) (by positivity)
    _ = _ := by ring

end Ostmann

end OAI

end
