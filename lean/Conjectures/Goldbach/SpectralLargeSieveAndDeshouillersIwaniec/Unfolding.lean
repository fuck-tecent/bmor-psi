import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.HypMeasure
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.PoincareSeries

/-!
# Unfolding (blueprint 3.12)

* `unfold_cosets` (gap_and_operator Lemma 1.3): for a 1-periodic `W` with finite coset-norm
  integral, the integral over `fdo` of the coset sum equals the integral over the strip.
* `lintegral_unfold_cosets`: the same for nonnegative extended-real functions (no hypothesis).
* `integral_strip_eq`: the strip integral in coordinates.
* `integral_poinc_mul_conj` (bilinear_norms B.1 step 2): pairing of a Poincare series with a
  bounded invariant function, unfolded to a one-dimensional integral.
* `integral_poinc_eq_zero` (gap_and_operator Lemma 2.5): Poincare series are orthogonal to 1.
* `sum_norm_sq_fcoef_le`: Bessel on each horizontal line.
* `strip_weight_le` (B.1 step 6): refolding a nonnegative weight, given the coset majorant
  `cosetMajorantStatement` as a hypothesis.
-/

namespace DISoft.SR

open MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups ComplexConjugate ENNReal
open Conjectures.QuadraticPrimes.LpfBaselineMatrices

/-! ## Periodicity and invariance -/

theorem int_vadd_inv_of_periodic {α : Type*} {W : ℍ → α}
    (hW : ∀ z : ℍ, W ((1 : ℝ) +ᵥ z) = W z) (k : ℤ) (z : ℍ) : W ((k : ℝ) +ᵥ z) = W z := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h : (((k + 1 : ℤ) : ℝ) +ᵥ z) = (1 : ℝ) +ᵥ ((k : ℝ) +ᵥ z) := by
      rw [vadd_vadd]
      push_cast
      rw [add_comm]
    rw [h, hW]
    simpa using ih
  | pred k ih =>
    have h : ((-(k : ℤ) : ℤ) : ℝ) +ᵥ z = (1 : ℝ) +ᵥ (((-(k : ℤ) - 1 : ℤ) : ℝ) +ᵥ z) := by
      rw [vadd_vadd]
      push_cast
      ring_nf
    rw [← ih, h, hW]

theorem unitTranslation_inv_of_periodic_gen {α : Type*} {W : ℍ → α}
    (hW : ∀ z : ℍ, W ((1 : ℝ) +ᵥ z) = W z) :
    ∀ u : unitTranslationSubgroup 1, ∀ z, W (u • z) = W z := by
  intro u z
  obtain ⟨k, rfl⟩ := (unitTranslationEquiv 1).surjective u
  have hAct : unitTranslationEquiv 1 k • z = (k : ℝ) +ᵥ z :=
    effective_unit_translation_pow_smul 1 k z
  rw [hAct]
  exact int_vadd_inv_of_periodic hW k z

theorem unitTranslation_inv_of_periodic {W : ℍ → ℂ} (hW : ∀ z : ℍ, W ((1 : ℝ) +ᵥ z) = W z) :
    ∀ u : unitTranslationSubgroup 1, ∀ z, W (u • z) = W z :=
  unitTranslation_inv_of_periodic_gen hW

theorem periodic_of_isModInv {u : ℍ → ℂ} (hu : IsModInv u) (z : ℍ) : u ((1 : ℝ) +ᵥ z) = u z := by
  rw [← UpperHalfPlane.modular_T_smul]
  exact hu _ z

theorem isModInv_gamma0 {u : ℍ → ℂ} (hu : IsModInv u) (g : effectiveGamma0 1) (z : ℍ) :
    u (g • z) = u z := by
  obtain ⟨A, hA⟩ := to_effective_modular_matrix_surjective (g : effectiveModularGroup)
  have h : g • z = A • z := by
    change ((g : effectiveModularGroup) • z) = _
    rw [← hA]
    rfl
  rw [h, hu]

theorem seed_periodic (m : ℕ) (s : ℂ) (z : ℍ) : seed m s ((1 : ℝ) +ᵥ z) = seed m s z := by
  have h := seed_translate m s (unitTranslationPower 1 1) z
  have h2 : unitTranslationPower 1 1 • z = (1 : ℝ) +ᵥ z := by
    change ((effectiveUnitTranslation 1) ^ (1 : ℤ)) • z = _
    rw [effective_unit_translation_pow_smul]
    simp
  rwa [h2] at h

theorem measurableSet_strip : MeasurableSet unitHorocycleStrip :=
  UpperHalfPlane.continuous_re.measurable measurableSet_Ico

/-! ## Lemma 1.3 -/

/-- Lemma 1.3. -/
theorem unfold_cosets {W : ℍ → ℂ} (hWm : MeasureTheory.StronglyMeasurable W)
    (hW : ∀ z : ℍ, W ((1 : ℝ) +ᵥ z) = W z)
    (hfin : ∫⁻ z in ModularGroup.fdo, ∑' r : CosetIdx, ‖W (r.out⁻¹ • z)‖ₑ < ⊤) :
    MeasureTheory.IntegrableOn W unitHorocycleStrip ∧
      ∫ z in ModularGroup.fdo, ∑' r : CosetIdx, W (r.out⁻¹ • z) =
        ∫ z in unitHorocycleStrip, W z :=
  gamma0_horocycle_unfold_of_finite_coset_norm 1 fdo_fundamental_gamma0_one hWm
    (unitTranslation_inv_of_periodic hW) hfin

theorem lintegral_unfold_cosets {W : ℍ → ℝ≥0∞} (hWm : Measurable W)
    (hW : ∀ z : ℍ, W ((1 : ℝ) +ᵥ z) = W z) :
    ∫⁻ z in ModularGroup.fdo, ∑' r : CosetIdx, W (r.out⁻¹ • z) =
      ∫⁻ z in unitHorocycleStrip, W z := by
  have hW' := unitTranslation_inv_of_periodic_gen hW
  let F := unitHorocycleStrip.indicator W
  have hFm : Measurable F := hWm.indicator measurableSet_strip
  have hper : ∀ z : ℍ, ∑' u : unitTranslationSubgroup 1, F (u • z) = W z := by
    intro z
    rw [← (unitTranslationEquiv 1).tsum_eq]
    rw [tsum_eq_single (-⌊z.re⌋)]
    · change unitHorocycleStrip.indicator W _ = W z
      rw [Set.indicator_of_mem ((unit_translation_equiv_mem_strip 1 _ z).mpr rfl), hW']
    · intro k hk
      exact Set.indicator_of_notMem
        (fun h => hk ((unit_translation_equiv_mem_strip 1 k z).mp h)) _
  have hcos : ∀ z : ℍ, ∑' g : effectiveGamma0 1, F (g • z) =
      ∑' r : CosetIdx, W (r.out⁻¹ • z) := by
    intro z
    let H := unitTranslationSubgroup 1
    let e := leftCosetPeriodizationEquiv H
    calc
      _ = ∑' p : CosetIdx × H, F (e p • z) := (e.tsum_eq (fun g => F (g • z))).symm
      _ = ∑' r : CosetIdx, ∑' u : H, F (e (r, u) • z) := tsum_prod'
      _ = _ := by
        apply tsum_congr
        intro r
        simp only [e, left_coset_periodization_equiv_apply, mul_smul]
        have h := (Equiv.inv H).tsum_eq (fun u : H => F (u • (r.out⁻¹ • z)))
        refine h.trans ?_
        exact hper (r.out⁻¹ • z)
  calc
    ∫⁻ z in ModularGroup.fdo, ∑' r : CosetIdx, W (r.out⁻¹ • z)
        = ∫⁻ z in ModularGroup.fdo, ∑' g : effectiveGamma0 1, F (g • z) :=
          lintegral_congr fun z => (hcos z).symm
    _ = ∑' g : effectiveGamma0 1, ∫⁻ z in ModularGroup.fdo, F (g • z) :=
          lintegral_tsum fun g => (hFm.comp (measurable_const_smul g)).aemeasurable
    _ = ∫⁻ z, F z := (fdo_fundamental_gamma0_one.lintegral_eq_tsum'' F).symm
    _ = ∫⁻ z in unitHorocycleStrip, W z := lintegral_indicator measurableSet_strip _

/-! ## The strip in coordinates -/

theorem integral_strip_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {G : ℍ → E} (hG : MeasureTheory.IntegrableOn G unitHorocycleStrip) :
    ∫ z in unitHorocycleStrip, G z
      = ∫ y in Set.Ioi (0 : ℝ), ((y ^ 2)⁻¹ : ℝ) • ∫ x in (0 : ℝ)..1, G (upperHalfPlaneAt (x, y)) := by
  have hI := (integrableOn_iff_euclid measurableSet_strip G).1 hG
  rw [setIntegral_eq_euclid measurableSet_strip, image_strip]
  rw [image_strip] at hI
  let Φ : ℝ × ℝ → E := fun p => ((p.2 ^ 2)⁻¹ : ℝ) • G (upperHalfPlaneAt p)
  have hR : (volume : Measure (ℝ × ℝ)).restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ioi 0) =
      ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)).prod
        ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ))) := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hI' : Integrable Φ (((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)).prod
      ((volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))) := by
    rw [← hR]
    exact hI
  change ∫ p, Φ p ∂((volume : Measure (ℝ × ℝ)).restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ioi 0)) = _
  rw [hR, integral_prod_symm Φ hI']
  refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
  simp only [Φ]
  rw [integral_smul, intervalIntegral.integral_of_le zero_le_one, integral_Ico_eq_integral_Ioc]

/-! ## Fourier coefficients and the unfolded pairing -/

noncomputable def fcoef (m : ℕ) (u : ℍ → ℂ) (y : ℝ) : ℂ :=
  ∫ x in (0 : ℝ)..1, u (upperHalfPlaneAt (x, y)) * Complex.exp (-(2 * Real.pi * Complex.I * m * x))

theorem horizontalEigenMode_eq_fcoef (m : ℕ) (u : ℍ → ℂ) (y : ℝ) :
    horizontalEigenMode (m : ℤ) (fun x y => u (upperHalfPlaneAt (x, y))) y = fcoef m u y := by
  unfold horizontalEigenMode fcoef
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  simp only [horizontalEigenPhase, horizontalEigenFrequency]
  rw [mul_comm]
  congr 2
  push_cast
  ring

theorem seed_continuous (m : ℕ) (s : ℂ) : Continuous (seed m s) :=
  damped_poincare_seed_continuous _ _ _

/-- B.1 step 2 / A.2 first line: unfolding against a bounded invariant function. -/
theorem integral_poinc_mul_conj {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) {u : ℍ → ℂ}
    (hum : MeasureTheory.StronglyMeasurable u) (hu : IsModInv u) {B : ℝ} (hB : ∀ z, ‖u z‖ ≤ B) :
    ∫ z, poinc m s z * conj (u z) ∂μF
      = ∫ y in Set.Ioi (0 : ℝ), (y : ℂ) ^ (s - 2) * (Real.exp (-2 * Real.pi * m * y) : ℂ) *
          conj (fcoef m u y) := by
  let W : ℍ → ℂ := fun z => seed m s z * conj (u z)
  have hWm : StronglyMeasurable W :=
    (seed_continuous m s).stronglyMeasurable.mul (Complex.continuous_conj.comp_stronglyMeasurable hum)
  have hWp : ∀ z : ℍ, W ((1 : ℝ) +ᵥ z) = W z := by
    intro z
    simp only [W, seed_periodic, periodic_of_isModInv hu z]
  obtain ⟨Bp, hBp⟩ := poinc_bdd hm (σ₀ := s.re) (σ₁ := s.re) hs
  have hT : ∀ z : ℍ, ∑' r : CosetIdx, ‖seed m s (r.out⁻¹ • z)‖ ≤ Bp :=
    fun z => (hBp s le_rfl le_rfl z).2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB UpperHalfPlane.I)
  have hpt : ∀ z : ℍ, ∑' r : CosetIdx, ‖W (r.out⁻¹ • z)‖ₑ ≤ ENNReal.ofReal (Bp * B) := by
    intro z
    have hS := (summable_norm_seed hm hs z).mul_right ‖u z‖
    have he : ∀ r : CosetIdx, ‖W (r.out⁻¹ • z)‖ₑ =
        ENNReal.ofReal (‖seed m s (r.out⁻¹ • z)‖ * ‖u z‖) := by
      intro r
      rw [← ofReal_norm]
      simp only [W, norm_mul, Complex.norm_conj, isModInv_gamma0 hu]
    simp only [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) hS,
      tsum_mul_right]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul (hT z) (hB z) (norm_nonneg _) ((tsum_nonneg fun _ => norm_nonneg _).trans (hT z)))
  have hfin : ∫⁻ z in ModularGroup.fdo, ∑' r : CosetIdx, ‖W (r.out⁻¹ • z)‖ₑ < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono hpt) ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top volume_fdo_lt_top
  obtain ⟨hInt, hEq⟩ := unfold_cosets hWm hWp hfin
  have hInt' : IntegrableOn (fun z => dampedPoincareSeed (m : ℤ) (2 * Real.pi * m) s z *
      star (u z)) unitHorocycleStrip := hInt
  have hFold := gamma0_strip_mellin_fold (m : ℤ) (2 * Real.pi * m) s u hInt'
  calc
    ∫ z, poinc m s z * conj (u z) ∂μF
        = ∫ z in ModularGroup.fdo, ∑' r : CosetIdx, W (r.out⁻¹ • z) := by
          refine integral_congr_ae (Filter.Eventually.of_forall (fun z => ?_))
          simp only [W, isModInv_gamma0 hu, poinc_eq_tsum]
          rw [tsum_mul_right]
    _ = ∫ z in unitHorocycleStrip, W z := hEq
    _ = _ := hFold
    _ = _ := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
          have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hy)
          rw [horizontalEigenMode_eq_fcoef, Complex.cpow_sub _ _ hy0, Complex.cpow_two,
            Complex.star_def]
          have hE : -(2 * Real.pi * (m : ℝ)) * y = -2 * Real.pi * m * y := by ring
          rw [hE]
          ring

theorem fcoef_one {m : ℕ} (hm : 1 ≤ m) (y : ℝ) : fcoef m (fun _ => 1) y = 0 := by
  set c : ℂ := -(2 * Real.pi * Complex.I * m) with hc
  have hc0 : c ≠ 0 := by
    have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hc, neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hm'
  have h1 : fcoef m (fun _ => 1) y = ∫ x in (0 : ℝ)..1, Complex.exp (c * x) := by
    unfold fcoef
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    simp only [one_mul, hc]
    congr 1
    ring
  rw [h1, integral_exp_mul_complex hc0]
  have he : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨-(m : ℤ), ?_⟩
    rw [hc]
    push_cast
    ring
  rw [he]
  simp

/-- Lemma 2.5. -/
theorem integral_poinc_eq_zero {m : ℕ} (hm : 1 ≤ m) {s : ℂ} (hs : 1 < s.re) :
    ∫ z, poinc m s z ∂μF = 0 := by
  have h := integral_poinc_mul_conj hm hs (u := fun _ => (1 : ℂ)) stronglyMeasurable_const
    (fun _ _ => rfl) (B := 1) (fun _ => by simp)
  simp only [map_one, mul_one, fcoef_one hm, map_zero, mul_zero, integral_zero] at h
  exact h

/-! ## Bessel on horizontal lines -/

theorem measurable_at_y (y : ℝ) : Measurable (fun x : ℝ => upperHalfPlaneAt (x, y)) :=
  upper_half_plane_at_measurable.comp (measurable_id.prodMk measurable_const)

/-- Bessel on each horizontal line (Mathlib `tsum_sq_fourierCoeffOn`). -/
theorem sum_norm_sq_fcoef_le {u : ℍ → ℂ} (hum : MeasureTheory.StronglyMeasurable u) {B : ℝ}
    (hB : ∀ z, ‖u z‖ ≤ B) (S : Finset ℕ) {y : ℝ} (hy : 0 < y) :
    ∑ m ∈ S, ‖fcoef m u y‖ ^ 2 ≤ ∫ x in (0 : ℝ)..1, ‖u (upperHalfPlaneAt (x, y))‖ ^ 2 := by
  have _hy := hy
  let f : ℝ → ℂ := fun x => u (upperHalfPlaneAt (x, y))
  have hfm : StronglyMeasurable f := hum.comp_measurable (measurable_at_y y)
  have hL2 : MemLp f 2 ((volume : Measure ℝ).restrict (Set.Ioc 0 1)) :=
    MemLp.of_bound hfm.aestronglyMeasurable B (Filter.Eventually.of_forall fun x => hB _)
  have hcoef : ∀ m : ℕ, fcoef m u y = fourierCoeffOn zero_lt_one f (m : ℤ) := by
    intro m
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul, fourier_coe_apply, smul_eq_mul, f]
    unfold fcoef
    refine intervalIntegral.integral_congr (fun x _ => ?_)
    rw [mul_comm]
    congr 2
    push_cast
    ring
  have hS := hasSum_sq_fourierCoeffOn zero_lt_one hL2
  calc
    ∑ m ∈ S, ‖fcoef m u y‖ ^ 2
        = ∑ n ∈ S.map Nat.castEmbedding, ‖fourierCoeffOn zero_lt_one f n‖ ^ 2 := by
          rw [Finset.sum_map]
          simp only [hcoef, Nat.castEmbedding_apply]
    _ ≤ ((1 : ℝ) - 0)⁻¹ • ∫ x in (0 : ℝ)..1, ‖f x‖ ^ 2 :=
          sum_le_hasSum _ (fun _ _ => by positivity) hS
    _ = ∫ x in (0 : ℝ)..1, ‖u (upperHalfPlaneAt (x, y))‖ ^ 2 := by
          simp only [sub_zero, inv_one, one_smul, f]

/-! ## B.1 step 6: refolding a nonnegative weight -/

/-- The coset majorant of B.1 step 6 (blueprint LatticeMajorant (b)), with constant `A`. -/
def cosetMajorantStatement (κ A : ℝ) : Prop :=
  ∀ z ∈ ModularGroup.fdo,
    Summable (fun r : CosetIdx => min 1 ((r.out⁻¹ • z).im) ^ (1 + κ)) ∧
      ∑' r : CosetIdx, min 1 ((r.out⁻¹ • z).im) ^ (1 + κ) ≤ A

theorem strip_weight_le_of_majorant {u : ℍ → ℂ} (hum : MeasureTheory.StronglyMeasurable u)
    (hu : IsModInv u) {B : ℝ} (hB : ∀ z, ‖u z‖ ≤ B) {κ A : ℝ} (hA : 0 ≤ A)
    (hmaj : cosetMajorantStatement κ A) :
    ∫ y in Set.Ioi (0 : ℝ), (min 1 y) ^ (1 + κ) / y ^ 2 * ∫ x in (0 : ℝ)..1, ‖u (upperHalfPlaneAt (x, y))‖ ^ 2
      ≤ A * ∫ z, ‖u z‖ ^ 2 ∂μF := by
  let ω : ℍ → ℝ := fun z => min 1 z.im ^ (1 + κ)
  have hω0 : ∀ z, 0 ≤ ω z := fun z => Real.rpow_nonneg (le_min zero_le_one z.im_pos.le) _
  have hωm : Measurable ω :=
    ((measurable_const.min UpperHalfPlane.continuous_im.measurable).pow_const _)
  let G : ℍ → ℝ := fun z => ω z * ‖u z‖ ^ 2
  have hG0 : ∀ z, 0 ≤ G z := fun z => mul_nonneg (hω0 z) (sq_nonneg _)
  have hGm : Measurable G := hωm.mul (hum.measurable.norm.pow_const 2)
  let w : ℍ → ℝ≥0∞ := fun z => ENNReal.ofReal (G z)
  have hwm : Measurable w := hGm.ennreal_ofReal
  have hwp : ∀ z : ℍ, w ((1 : ℝ) +ᵥ z) = w z := by
    intro z
    simp only [w, G, ω, UpperHalfPlane.vadd_im, periodic_of_isModInv hu z]
  have hU := lintegral_unfold_cosets hwm hwp
  -- the refolded integrand is bounded by `A * ‖u‖ ^ 2`
  have hpt : ∀ z ∈ ModularGroup.fdo, ∑' r : CosetIdx, w (r.out⁻¹ • z) ≤
      ENNReal.ofReal (A * ‖u z‖ ^ 2) := by
    intro z hz
    obtain ⟨hs, hle⟩ := hmaj z hz
    have he : ∀ r : CosetIdx, w (r.out⁻¹ • z) =
        ENNReal.ofReal (min 1 ((r.out⁻¹ • z).im) ^ (1 + κ) * ‖u z‖ ^ 2) := by
      intro r
      simp only [w, G, ω, isModInv_gamma0 hu]
    simp only [he]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => mul_nonneg (hω0 _) (sq_nonneg _))
      (hs.mul_right _), tsum_mul_right]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
  -- integrability of `‖u‖ ^ 2` on the fundamental domain
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB UpperHalfPlane.I)
  have hUi : Integrable (fun z => ‖u z‖ ^ 2) μF := by
    refine Integrable.of_bound (C := B ^ 2) (hum.measurable.norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hB z) 2
  have hBound : ∫⁻ z in unitHorocycleStrip, w z ≤
      ENNReal.ofReal A * ENNReal.ofReal (∫ z, ‖u z‖ ^ 2 ∂μF) := by
    rw [← hU, ofReal_integral_eq_lintegral_ofReal hUi
      (Filter.Eventually.of_forall fun z => sq_nonneg _), ← lintegral_const_mul _
      ((hum.measurable.norm.pow_const 2).ennreal_ofReal)]
    refine setLIntegral_mono' measurableSet_fdo (fun z hz => ?_)
    rw [← ENNReal.ofReal_mul hA]
    exact hpt z hz
  have hfin : ∫⁻ z in unitHorocycleStrip, w z < ⊤ :=
    lt_of_le_of_lt hBound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hGi : IntegrableOn G unitHorocycleStrip := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    change ∫⁻ z in unitHorocycleStrip, ‖G z‖ₑ < ⊤
    have he : ∀ z, ‖G z‖ₑ = w z := fun z => by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hG0 z)]
    simp only [he]
    exact hfin
  -- the left side is the strip integral of `G`
  have hL : ∫ y in Set.Ioi (0 : ℝ), (min 1 y) ^ (1 + κ) / y ^ 2 *
      ∫ x in (0 : ℝ)..1, ‖u (upperHalfPlaneAt (x, y))‖ ^ 2 = ∫ z in unitHorocycleStrip, G z := by
    rw [integral_strip_eq hGi]
    refine setIntegral_congr_fun measurableSet_Ioi (fun y hy => ?_)
    have hy' : 0 < y := hy
    have hin : ∫ x in (0 : ℝ)..1, G (upperHalfPlaneAt (x, y)) =
        min 1 y ^ (1 + κ) * ∫ x in (0 : ℝ)..1, ‖u (upperHalfPlaneAt (x, y))‖ ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun x _ => ?_)
      simp only [G, ω, upperHalfPlaneAt_im (p := (x, y)) hy']
    rw [hin, smul_eq_mul]
    ring
  rw [hL, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hG0)
    hGm.aestronglyMeasurable]
  have hI0 : 0 ≤ ∫ z, ‖u z‖ ^ 2 ∂μF := integral_nonneg fun z => sq_nonneg _
  calc (∫⁻ z in unitHorocycleStrip, ENNReal.ofReal (G z)).toReal
      ≤ (ENNReal.ofReal A * ENNReal.ofReal (∫ z, ‖u z‖ ^ 2 ∂μF)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hBound
    _ = A * ∫ z, ‖u z‖ ^ 2 ∂μF := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hA, ENNReal.toReal_ofReal hI0]

/-- B.1 step 6 (refolding a nonnegative weight). The coset majorant (blueprint LatticeMajorant (b))
is taken as the hypothesis `hmaj`. -/
theorem strip_weight_le {u : ℍ → ℂ} (hum : MeasureTheory.StronglyMeasurable u) (hu : IsModInv u)
    {B : ℝ} (hB : ∀ z, ‖u z‖ ≤ B) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/2)
    (hmaj : cosetMajorantStatement κ (9 / κ)) :
    ∫ y in Set.Ioi (0 : ℝ), (min 1 y) ^ (1 + κ) / y ^ 2 * ∫ x in (0 : ℝ)..1, ‖u (upperHalfPlaneAt (x, y))‖ ^ 2
      ≤ (9 / κ) * ∫ z, ‖u z‖ ^ 2 ∂μF := by
  have _h := hκ'
  exact strip_weight_le_of_majorant hum hu hB (by positivity) hmaj

end DISoft.SR
