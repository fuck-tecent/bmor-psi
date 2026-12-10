import Mathlib
import Conjectures.TwinPrimes.GouQualitativeRatiosSquareIntervals.DyadicCauchy

open Complex Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

namespace GouQualitativeRatiosSquareIntervals

open AnalyticNumberTheory.AnalyticTools.Gamma
open AnalyticNumberTheory.RiemannZeta

/-- Reusable continuity lemma for correlation integrals `τ ↦ ∫ x in max U (U-τ)..min (2U) (2U-τ), H τ x`. -/
lemma continuousOn_corr_general {H : ℝ → ℝ → ℂ} {U L : ℝ} (hL : 0 < L) (hLU : L ≤ U)
    (hH : ContinuousOn (fun p : ℝ × ℝ ↦ H p.1 p.2) (Set.Icc (-L) L ×ˢ Set.Icc U (2 * U))) :
    ContinuousOn
      (fun τ : ℝ ↦ ∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)), H τ x)
      (Set.Icc (-L) L) := by
  have hUpos : 0 < U := lt_of_lt_of_le hL hLU
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hH
  have hM_nn : 0 ≤ M := le_trans (norm_nonneg (H 0 U)) (hM (0, U) ⟨⟨by linarith, hL.le⟩, ⟨le_rfl, by linarith⟩⟩)
  have hpt_eq : ∀ τ ∈ Set.Icc (-L) L,
      (∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)), H τ x) =
      ∫ x : ℝ in Set.Ioc U (2 * U), if U - τ ≤ x ∧ x ≤ 2 * U - τ then H τ x else 0 := by
    intro τ hτ
    have hle : max U (U - τ) ≤ min (2 * U) (2 * U - τ) :=
      max_le (le_min (by linarith) (by linarith [hτ.2])) (le_min (by linarith [hτ.1]) (by linarith))
    rw [intervalIntegral.integral_of_le hle]
    conv_lhs => rw [← integral_Icc_eq_integral_Ioc]
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae ?_
    have hneU : ∀ᵐ x : ℝ ∂volume, x ≠ U := by rw [ae_iff]; simp
    filter_upwards [hneU] with x hxU
    by_cases h1 : x ∈ Set.Icc (max U (U - τ)) (min (2 * U) (2 * U - τ))
    · have hxgt : U < x := lt_of_le_of_ne (le_trans (le_max_left _ _) h1.1) hxU.symm
      have hxle : x ≤ 2 * U := h1.2.trans (min_le_left _ _)
      have hcond : U - τ ≤ x ∧ x ≤ 2 * U - τ :=
        ⟨le_trans (le_max_right _ _) h1.1, h1.2.trans (min_le_right _ _)⟩
      simp [Set.indicator, hxgt, hxle, h1, hcond]
    · simp only [Set.indicator_of_notMem h1]
      by_cases h2 : x ∈ Set.Ioc U (2 * U)
      · rw [Set.indicator_of_mem h2]
        have hnot : ¬ (U - τ ≤ x ∧ x ≤ 2 * U - τ) := fun hc' ↦
          h1 ⟨max_le h2.1.le hc'.1, le_min h2.2 hc'.2⟩
        simp only [hnot, ↓reduceIte]
      · rw [Set.indicator_of_notMem h2]
  refine ContinuousOn.congr ?_ hpt_eq
  intro τ₀ hτ₀
  refine MeasureTheory.continuousWithinAt_of_dominated (bound := fun _ ↦ M) ?_ ?_ ?_ ?_
  · refine Filter.eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ ?_
    have hc1 : ContinuousOn (H τ) (Set.Icc U (2 * U)) :=
      hH.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hτ, hx⟩
    have hm2 : AEStronglyMeasurable
        (Set.indicator (Set.Icc (U - τ) (2 * U - τ)) (H τ))
        (volume.restrict (Set.Ioc U (2 * U))) :=
      ((hc1.aestronglyMeasurable measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Icc
    refine hm2.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
    by_cases hc' : x ∈ Set.Icc (U - τ) (2 * U - τ)
    · simp only [Set.indicator_of_mem hc', hc'.1, hc'.2, and_self, ↓reduceIte]
    · simp only [Set.indicator_of_notMem hc', Set.mem_Icc.not.mp hc', ↓reduceIte]
  · refine Filter.eventually_of_mem self_mem_nhdsWithin fun τ hτ ↦ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    split_ifs
    · exact hM (τ, x) ⟨hτ, Set.Ioc_subset_Icc_self hx⟩
    · simp [hM_nn]
  · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  · have hne1 : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioc U (2 * U))), x ≠ U - τ₀ := by
      rw [ae_iff]; exact measure_mono_null (fun x hx ↦ hx) (by simp)
    have hne2 : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioc U (2 * U))), x ≠ 2 * U - τ₀ := by
      rw [ae_iff]; exact measure_mono_null (fun x hx ↦ hx) (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hne1, hne2] with x hx hx1 hx2
    by_cases hcond : U - τ₀ < x ∧ x < 2 * U - τ₀
    · have hev : ∀ᶠ τ in 𝓝[Set.Icc (-L) L] τ₀, U - τ ≤ x ∧ x ≤ 2 * U - τ := by
        have h1 : ∀ᶠ τ in 𝓝 τ₀, U - τ < x :=
          ((continuous_const (y := U)).sub continuous_id).continuousAt.eventually (isOpen_Iio.mem_nhds hcond.1)
        have h2 : ∀ᶠ τ in 𝓝 τ₀, x < 2 * U - τ :=
          ((continuous_const (y := 2 * U)).sub continuous_id).continuousAt.eventually (isOpen_Ioi.mem_nhds hcond.2)
        filter_upwards [nhdsWithin_le_nhds (h1.and h2)] with τ hτ
        exact ⟨hτ.1.le, hτ.2.le⟩
      have hc_in : ContinuousWithinAt (fun τ : ℝ ↦ H τ x) (Set.Icc (-L) L) τ₀ :=
        (hH.comp (continuousOn_id.prodMk continuousOn_const)
          fun τ hτ ↦ ⟨hτ, Set.Ioc_subset_Icc_self hx⟩) τ₀ hτ₀
      refine hc_in.congr_of_eventuallyEq ?_ (by simp [hcond.1.le, hcond.2.le])
      filter_upwards [hev] with τ hτ
      simp only [hτ.1, hτ.2, and_self, ↓reduceIte]
    · have hor : x < U - τ₀ ∨ 2 * U - τ₀ < x := by
        rcases lt_or_gt_of_ne hx1 with h1 | h1
        · exact Or.inl h1
        · rcases lt_or_gt_of_ne hx2 with h2 | h2
          · exact (hcond ⟨h1, h2⟩).elim
          · exact Or.inr h2
      have hev : ∀ᶠ τ in 𝓝[Set.Icc (-L) L] τ₀, ¬ (U - τ ≤ x ∧ x ≤ 2 * U - τ) := by
        rcases hor with hlt | hgt
        · have h1 : ∀ᶠ τ in 𝓝 τ₀, x < U - τ :=
            ((continuous_const (y := U)).sub continuous_id).continuousAt.eventually (isOpen_Ioi.mem_nhds hlt)
          filter_upwards [nhdsWithin_le_nhds h1] with τ hτ h'
          linarith [h'.1]
        · have h2 : ∀ᶠ τ in 𝓝 τ₀, 2 * U - τ < x :=
            ((continuous_const (y := 2 * U)).sub continuous_id).continuousAt.eventually (isOpen_Iio.mem_nhds hgt)
          filter_upwards [nhdsWithin_le_nhds h2] with τ hτ h'
          linarith [h'.2]
      have hnot : ¬ (U - τ₀ ≤ x ∧ x ≤ 2 * U - τ₀) := fun h' ↦ by rcases hor with h | h <;> linarith
      refine (continuousWithinAt_const (b := (0 : ℂ))).congr_of_eventuallyEq ?_ (by simp only [hnot, ↓reduceIte])
      filter_upwards [hev] with τ hτ
      simp only [hτ, ↓reduceIte]

/-- Continuity of `τ ↦ M1 δ τ` on `ℝ` for `δ > 0`. -/
lemma continuous_M1 {δ : ℝ} (hδ0 : 0 < δ) : Continuous (M1 δ) := by
  have hS1_sum : Summable (fun k : ℕ ↦ (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))) := by
    have hlog_bd : ∀ k : ℕ, 1 ≤ k → (Real.log (k : ℝ)) ^ 2 ≤ (4 / δ ^ 2) * (k : ℝ) ^ δ := by
      intro k hk
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have h1 : Real.log ((k : ℝ) ^ (δ / 2)) ≤ (k : ℝ) ^ (δ / 2) :=
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hkpos _)).trans (by linarith)
      rw [Real.log_rpow hkpos] at h1
      have h2 : Real.log (k : ℝ) ≤ (2 / δ) * (k : ℝ) ^ (δ / 2) := by
        have hδ2 : 0 < δ / 2 := by positivity
        have := (le_div_iff₀' hδ2).mpr h1
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using this
      have hnn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk)
      calc (Real.log (k : ℝ)) ^ 2 ≤ ((2 / δ) * (k : ℝ) ^ (δ / 2)) ^ 2 := pow_le_pow_left₀ hnn h2 2
        _ = (4 / δ ^ 2) * ((k : ℝ) ^ (δ / 2) * (k : ℝ) ^ (δ / 2)) := by ring
        _ = (4 / δ ^ 2) * (k : ℝ) ^ δ := by rw [← Real.rpow_add hkpos]; congr 2; ring
    refine ((summable_rpow_neg (by linarith : 1 < 1 + δ)).mul_left (4 / δ ^ 2)).of_nonneg_of_le
      (fun k ↦ mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg k) _)) fun k ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · simp; positivity
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
      have hlam : (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 :=
        pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_le_log 2
      calc (ArithmeticFunction.vonMangoldt k : ℝ) ^ 2 * (k : ℝ) ^ (-(1 + 2 * δ))
          ≤ ((4 / δ ^ 2) * (k : ℝ) ^ δ) * (k : ℝ) ^ (-(1 + 2 * δ)) :=
            mul_le_mul_of_nonneg_right (hlam.trans (hlog_bd k hkpos)) (by positivity)
        _ = (4 / δ ^ 2) * ((k : ℝ) ^ δ * (k : ℝ) ^ (-(1 + 2 * δ))) := by ring
        _ = (4 / δ ^ 2) * (k : ℝ) ^ (-(1 + δ)) := by
            rw [← Real.rpow_add (Nat.cast_pos.mpr hkpos)]; congr 2; ring
  refine continuous_tsum (fun k ↦ ?_) hS1_sum fun k τ ↦ ?_
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp [continuous_const]
    · exact continuous_const.mul
        ((continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).const_cpow
          (Or.inl (Nat.cast_ne_zero.mpr hk0)))
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hk0)]
      simp

/-- Continuity of `τ ↦ M2 δ τ` on `ℝ` for `0 < δ ≤ 1/50`. -/
lemma continuous_M2 {δ : ℝ} (hδ0 : 0 < δ) (_hδ50 : δ ≤ 1 / 50) : Continuous (M2 δ) := by
  have hc1 : Continuous (fun τ : ℝ ↦ riemannZeta (1 - 2 * (δ : ℂ) - (τ : ℂ) * I)) := by
    apply continuous_iff_continuousAt.mpr; intro τ
    have hne1 : 1 - 2 * (δ : ℂ) - (τ : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hline : Continuous (fun u : ℝ ↦ 1 - 2 * (δ : ℂ) - (u : ℂ) * I) :=
      continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)
    exact ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ 1 - 2 * (δ : ℂ) - (u : ℂ) * I)
      (differentiableAt_riemannZeta hne1).continuousAt (hline.continuousAt (x := τ))
  have hc2 : Continuous (fun τ : ℝ ↦ riemannZeta (1 + 2 * (δ : ℂ) + (τ : ℂ) * I)) := by
    apply continuous_iff_continuousAt.mpr; intro τ
    have hne1 : 1 + 2 * (δ : ℂ) + (τ : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hline : Continuous (fun u : ℝ ↦ 1 + 2 * (δ : ℂ) + (u : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ 1 + 2 * (δ : ℂ) + (u : ℂ) * I)
      (differentiableAt_riemannZeta hne1).continuousAt (hline.continuousAt (x := τ))
  have hc3 : Continuous (fun τ : ℝ ↦ Afn (-(δ : ℂ)) (-(δ : ℂ) - (τ : ℂ) * I) ((δ : ℂ) + (τ : ℂ) * I) (δ : ℂ)) := by
    let term : ℕ → ℝ → ℂ := fun p τ ↦
      if Nat.Prime p then
        (2 * Pfn p (((δ : ℂ) + (τ : ℂ) * I) + (δ : ℂ)) * Pfn p 0 -
          Pfn p 0 * Pfn p 0 - Pfn p (((δ : ℂ) + (τ : ℂ) * I) + (δ : ℂ)) * Pfn p (((δ : ℂ) + (τ : ℂ) * I) + (δ : ℂ))) /
          ((1 - Pfn p 0) * (1 - Pfn p 0))
      else 0
    have h1X (p : ℕ) (hp : p.Prime) : 1 / 2 ≤ ‖1 - Pfn p 0‖ := by
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hXn : ‖Pfn p 0‖ = (p : ℝ)⁻¹ := by rw [norm_Pfn_eq hp.pos]; simp [Real.rpow_neg_one]
      have := norm_sub_norm_le (1 : ℂ) (Pfn p 0)
      rw [norm_one, hXn] at this
      have : (p : ℝ)⁻¹ ≤ 1 / 2 := (inv_anti₀ two_pos hpR).trans_eq (by norm_num)
      linarith
    have hunif := hasProdUniformlyOn_one_add_of_le (a := term) (S := Set.univ)
      ((summable_rpow_neg (by norm_num : (1 : ℝ) < 2)).mul_left 16) fun p τ _ ↦ by
        dsimp [term]
        split_ifs with hp
        · have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          have hXn : ‖Pfn p 0‖ = (p : ℝ)⁻¹ := by rw [norm_Pfn_eq hp.pos]; simp [Real.rpow_neg_one]
          have hZn : ‖Pfn p (((δ : ℂ) + (τ : ℂ) * I) + (δ : ℂ))‖ ≤ (p : ℝ)⁻¹ := by
            rw [norm_Pfn_eq hp.pos]
            exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp; linarith)).trans_eq (Real.rpow_neg_one _)
          have hp2inv : (p : ℝ)⁻¹ * (p : ℝ)⁻¹ = (p : ℝ) ^ (-(2 : ℝ)) := by
            rw [← sq, inv_pow, Real.rpow_neg (Nat.cast_nonneg p),
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          set X := Pfn p 0
          set Zp := Pfn p (((δ : ℂ) + (τ : ℂ) * I) + (δ : ℂ))
          have hnum : ‖2 * Zp * X - X * X - Zp * Zp‖ ≤ 4 * (p : ℝ) ^ (-(2 : ℝ)) := by
            have h1' : ‖2 * Zp * X‖ ≤ 2 * (p : ℝ) ^ (-(2 : ℝ)) := by
              rw [norm_mul, norm_mul, Complex.norm_ofNat, hXn, ← hp2inv, mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hZn (by positivity)) (by norm_num)
            have h2' : ‖X * X‖ ≤ (p : ℝ) ^ (-(2 : ℝ)) := by rw [norm_mul, hXn, hp2inv]
            have h3' : ‖Zp * Zp‖ ≤ (p : ℝ) ^ (-(2 : ℝ)) := by
              rw [norm_mul, ← hp2inv]; exact mul_le_mul hZn hZn (norm_nonneg _) (by positivity)
            have ht1 := norm_sub_le (2 * Zp * X - X * X) (Zp * Zp)
            have ht2 := norm_sub_le (2 * Zp * X) (X * X)
            linarith
          rw [norm_div, norm_mul]
          calc _ ≤ (4 * (p : ℝ) ^ (-(2 : ℝ))) / ((1 / 2) * (1 / 2)) :=
                div_le_div₀ (by positivity) hnum (by norm_num)
                  (mul_le_mul (h1X p hp) (h1X p hp) (by norm_num) (norm_nonneg _))
            _ = 16 * (p : ℝ) ^ (-(2 : ℝ)) := by ring
        · simp only [norm_zero]; positivity
    have htc (p : ℕ) : Continuous (fun τ : ℝ ↦ 1 + term p τ) := by
      dsimp [term]; split_ifs with hp
      · have hpne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.pos.ne'
        have hZ : Continuous (fun τ : ℝ ↦ Pfn p (((δ : ℂ) + (τ : ℂ) * I) + (δ : ℂ))) := by
          unfold Pfn
          exact (continuous_const.sub ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).add
            continuous_const)).const_cpow (Or.inl hpne)
        exact continuous_const.add
          (((((continuous_const.mul hZ).mul continuous_const).sub continuous_const).sub (hZ.mul hZ)).div_const _)
      · simp only [add_zero]; exact continuous_const
    have hcont_prod : Continuous (fun τ : ℝ ↦ ∏' p : ℕ, (1 + term p τ)) := by
      have hfin : ∀ t : Finset ℕ, Continuous (fun τ : ℝ ↦ ∏ p ∈ t, (1 + term p τ)) := fun t ↦
        Finset.induction_on t continuous_const fun p s hps ih ↦ by
          simp only [Finset.prod_insert hps]; exact (htc p).mul ih
      exact continuousOn_univ.mp (hunif.tendstoUniformlyOn.continuousOn
        ((Eventually.of_forall fun t ↦ (hfin t).continuousOn).frequently))
    refine hcont_prod.congr fun τ ↦ ?_
    unfold Afn
    refine tprod_congr fun p ↦ ?_
    dsimp [term]
    split_ifs with hp
    · have h0a : (-(δ : ℂ) - (τ : ℂ) * I) + ((δ : ℂ) + (τ : ℂ) * I) = 0 := by ring
      have h0b : -(δ : ℂ) + (δ : ℂ) = 0 := by ring
      rw [h0a, h0b]
      have hne : 1 - Pfn p 0 ≠ 0 := by intro h; have := h1X p hp; rw [h, norm_zero] at this; linarith
      field_simp [hne]; ring
    · ring
  exact (hc1.mul hc2).mul hc3

/-- Elementary oscillatory power kernel `(x / (2π)) ^ (-2δ - iτ)`. -/
def powerOsc (δ τ x : ℝ) : ℂ :=
  ((x / (2 * Real.pi) : ℝ) : ℂ) ^ (-(((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I))

/-- Exact antiderivative `(2π)^(2δ+iτ) x^(1-2δ-iτ) / (1-2δ-iτ)` of `powerOsc δ τ`. -/
def powerOscPrim (δ τ x : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ)) ^ (((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I) *
    (x : ℂ) ^ (1 - (((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I)) /
    (1 - (((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I))

lemma hasDerivAt_powerOscPrim {δ τ x : ℝ} (hδ : δ ≤ 1 / 100) (hx : 0 < x) :
    HasDerivAt (powerOscPrim δ τ) (powerOsc δ τ x) x := by
  set w : ℂ := ((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I
  have h1mw_ne : 1 - w ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp [w] at this; linarith
  have hx_slit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx)
  have hd_cpow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (1 - w)) ((1 - w) * (x : ℂ) ^ ((1 - w) - 1)) x := by
    have h1 : HasDerivAt (fun z : ℂ ↦ z ^ (1 - w)) ((1 - w) * (x : ℂ) ^ ((1 - w) - 1) * 1) (x : ℂ) :=
      (hasDerivAt_id (x : ℂ)).cpow_const hx_slit
    exact h1.comp_ofReal.congr_deriv (mul_one _)
  have hd_scaled := (hd_cpow.const_mul ((2 * (Real.pi : ℂ)) ^ w)).div_const (1 - w)
  refine hd_scaled.congr_deriv ?_
  have hsub : (1 - w) - 1 = -w := by ring
  rw [hsub]
  have hcancel : (2 * (Real.pi : ℂ)) ^ w * ((1 - w) * (x : ℂ) ^ (-w)) / (1 - w) =
      (2 * (Real.pi : ℂ)) ^ w * (x : ℂ) ^ (-w) := by field_simp [h1mw_ne]
  rw [hcancel]
  unfold powerOsc
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')
  have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hdiv_ne : ((x / (2 * Real.pi) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos hx h2pi_pos).ne'
  rw [Complex.cpow_def_of_ne_zero h2pi_ne, Complex.cpow_def_of_ne_zero hx_ne,
    Complex.cpow_def_of_ne_zero hdiv_ne, ← Complex.exp_add]
  congr 1
  have hlog_div : Complex.log ((x / (2 * Real.pi) : ℝ) : ℂ) =
      Complex.log (x : ℂ) - Complex.log (2 * (Real.pi : ℂ)) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (div_pos hx h2pi_pos).le, ← Complex.ofReal_log hx.le,
      ← Complex.ofReal_log h2pi_pos.le, Real.log_div hx.ne' h2pi_pos.ne', Complex.ofReal_sub]
  rw [hlog_div]; ring

lemma continuousOn_powerOsc_joint {δ U L : ℝ} (hU : 0 < U) :
    ContinuousOn (fun p : ℝ × ℝ ↦ powerOsc δ p.1 p.2) (Set.Icc (-L) L ×ˢ Set.Icc U (2 * U)) := by
  intro p hp
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hx_pos : 0 < p.2 := lt_of_lt_of_le hU hp.2.1
  have hbase_slit : ((p.2 / (2 * Real.pi) : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Or.inl (by rw [Complex.ofReal_re]; exact div_pos hx_pos h2pi_pos)
  have hf : ContinuousAt (fun q : ℝ × ℝ ↦ ((q.2 / (2 * Real.pi) : ℝ) : ℂ)) p :=
    (Complex.continuous_ofReal.comp (continuous_snd.div_const (2 * Real.pi))).continuousAt
  have hg : ContinuousAt (fun q : ℝ × ℝ ↦ -(((2 * δ : ℝ) : ℂ) + (q.1 : ℂ) * I)) p :=
    (continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)).neg.continuousAt
  exact (hf.cpow hg hbase_slit).continuousWithinAt

set_option maxHeartbeats 400000 in
/-- Elementary IBP bound for `∫_a^b powerOsc δ τ x * B x dx`. -/
lemma norm_integral_powerOsc_mul_le {δ τ U a b M V : ℝ} {B B' : ℝ → ℂ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 100) (hU4 : 4 ≤ U) (hUa : U ≤ a) (hab : a ≤ b) (hb2U : b ≤ 2 * U)
    (hM : 0 ≤ M) (_hV : 0 ≤ V)
    (hBd : ∀ x ∈ Set.Icc U (2 * U), HasDerivAt B (B' x) x)
    (hB'c : ContinuousOn B' (Set.Icc U (2 * U)))
    (hBbd : ∀ x ∈ Set.Icc U (2 * U), ‖B x‖ ≤ M)
    (hVbd : (∫ x : ℝ in U..(2 * U), ‖B' x‖) ≤ V) :
    ‖∫ x : ℝ in a..b, powerOsc δ τ x * B x‖ ≤
      if |τ| ≤ 1 then 3 * U * M else (6 * U / |τ|) * (2 * M + V) := by
  have hUpos : 0 < U := by linarith
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have h2pi_pow : (2 * Real.pi) ^ (2 * δ) ≤ 3 := by
    have hlt9 : 2 * Real.pi ≤ 9 := by linarith [Real.pi_lt_four]
    calc (2 * Real.pi) ^ (2 * δ)
        ≤ (9 : ℝ) ^ (2 * δ) := Real.rpow_le_rpow h2pi_pos.le hlt9 (by positivity)
      _ ≤ (9 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 3 := by
          have : (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
          rw [this, ← Real.rpow_mul (by norm_num)]; norm_num
  have hnorm_osc (x : ℝ) (hx : x ∈ Set.Icc U (2 * U)) : ‖powerOsc δ τ x‖ ≤ 3 := by
    have hx_pos : 0 < x := by linarith [hx.1]
    have hdiv_pos : 0 < x / (2 * Real.pi) := div_pos hx_pos h2pi_pos
    unfold powerOsc
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hdiv_pos]
    have hre : (-(((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I)).re = -(2 * δ) := by simp
    rw [hre, Real.rpow_neg hdiv_pos.le, Real.div_rpow hx_pos.le h2pi_pos.le, inv_div]
    have hx_ge1 : (1 : ℝ) ≤ x ^ (2 * δ) := Real.one_le_rpow (by linarith [hx.1]) (by positivity)
    calc (2 * Real.pi) ^ (2 * δ) / x ^ (2 * δ)
        ≤ (2 * Real.pi) ^ (2 * δ) / 1 := div_le_div_of_nonneg_left (by positivity) zero_lt_one hx_ge1
      _ = (2 * Real.pi) ^ (2 * δ) := div_one _
      _ ≤ 3 := h2pi_pow
  by_cases hτ1 : |τ| ≤ 1
  · simp only [hτ1, ↓reduceIte]
    have hpt : ∀ x ∈ Set.uIoc a b, ‖powerOsc δ τ x * B x‖ ≤ 3 * M := by
      intro x hx; rw [Set.uIoc_of_le hab] at hx
      have hxU : x ∈ Set.Icc U (2 * U) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [norm_mul]
      exact mul_le_mul (hnorm_osc x hxU) (hBbd x hxU) (norm_nonneg _) (by norm_num)
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hni
    calc ‖∫ x : ℝ in a..b, powerOsc δ τ x * B x‖
        ≤ 3 * M * (b - a) := hni
      _ ≤ 3 * M * U := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 3 * U * M := by ring
  · simp only [hτ1, ↓reduceIte]
    push Not at hτ1
    have hτ_pos : 0 < |τ| := by linarith
    have hsub_ab : Set.Icc a b ⊆ Set.Icc U (2 * U) := Set.Icc_subset_Icc hUa hb2U
    have hnorm_prim (x : ℝ) (hx : x ∈ Set.Icc U (2 * U)) : ‖powerOscPrim δ τ x‖ ≤ 6 * U / |τ| := by
      have hx_pos : 0 < x := by linarith [hx.1]
      unfold powerOscPrim
      rw [norm_div, norm_mul,
        show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
      have hre1 : (((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I).re = 2 * δ := by simp
      have hre2 : (1 - (((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I)).re = 1 - 2 * δ := by simp
      rw [hre1, hre2]
      have hx_pow : x ^ (1 - 2 * δ) ≤ 2 * U := by
        calc x ^ (1 - 2 * δ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [hx.1]) (by linarith)
          _ = x := Real.rpow_one x
          _ ≤ 2 * U := hx.2
      have hden_ge : |τ| ≤ ‖1 - (((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I)‖ := by
        have him := Complex.abs_im_le_norm (1 - (((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I))
        simpa [abs_neg] using him
      calc (2 * Real.pi) ^ (2 * δ) * x ^ (1 - 2 * δ) / ‖1 - (((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I)‖
          ≤ (3 * (2 * U)) / |τ| :=
            div_le_div₀ (by positivity)
              (mul_le_mul h2pi_pow hx_pow (by positivity) (by norm_num)) hτ_pos hden_ge
        _ = 6 * U / |τ| := by ring
    have hd_prim : ∀ x ∈ Set.uIcc a b, HasDerivAt (powerOscPrim δ τ) (powerOsc δ τ x) x := by
      intro x hx; rw [Set.uIcc_of_le hab] at hx
      exact hasDerivAt_powerOscPrim hδ (by linarith [hx.1])
    have hd_B : ∀ x ∈ Set.uIcc a b, HasDerivAt B (B' x) x := fun x hx ↦
      hBd x (hsub_ab (by rwa [Set.uIcc_of_le hab] at hx))
    have hosc_c : ContinuousOn (powerOsc δ τ) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab]
      exact (continuousOn_powerOsc_joint (δ := δ) (U := U) (L := |τ|) hUpos).comp
        (continuousOn_const.prodMk continuousOn_id) fun x hx ↦
          ⟨⟨neg_abs_le τ, le_abs_self τ⟩, hsub_ab hx⟩
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd_prim hd_B
      hosc_c.intervalIntegrable ((hB'c.mono (by rw [Set.uIcc_of_le hab]; exact hsub_ab)).intervalIntegrable)
    have hstep : (∫ x : ℝ in a..b, powerOsc δ τ x * B x) =
        powerOscPrim δ τ b * B b - powerOscPrim δ τ a * B a - ∫ x : ℝ in a..b, powerOscPrim δ τ x * B' x := by
      linear_combination hibp
    rw [hstep]
    have hprim_c : ContinuousOn (powerOscPrim δ τ) (Set.Icc a b) := fun x hx ↦
      (hasDerivAt_powerOscPrim hδ (by linarith [hx.1])).continuousAt.continuousWithinAt
    have hrem_int : ‖∫ x : ℝ in a..b, powerOscPrim δ τ x * B' x‖ ≤ (6 * U / |τ|) * V := by
      have hni := intervalIntegral.norm_integral_le_integral_norm
        (μ := volume) (f := fun x : ℝ ↦ powerOscPrim δ τ x * B' x) hab
      have hle1 : (∫ x : ℝ in a..b, ‖powerOscPrim δ τ x * B' x‖) ≤
          ∫ x : ℝ in a..b, (6 * U / |τ|) * ‖B' x‖ := by
        refine intervalIntegral.integral_mono_on hab
          (((hprim_c.mul (hB'c.mono hsub_ab)).norm.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable)
          (((hB'c.mono hsub_ab).norm.mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable.const_mul _)
          fun x hx ↦ ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hnorm_prim x (hsub_ab hx)) (norm_nonneg _)
      have hle2 : (∫ x : ℝ in a..b, ‖B' x‖) ≤ ∫ x : ℝ in U..(2 * U), ‖B' x‖ := by
        have hint_U : IntervalIntegrable (fun x ↦ ‖B' x‖) volume U (2 * U) :=
          ((hB'c.norm.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable)
        have hi1 : IntervalIntegrable (fun x ↦ ‖B' x‖) volume U a :=
          hint_U.mono_set (by rw [Set.uIcc_of_le hUa, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc le_rfl (by linarith))
        have hi2 : IntervalIntegrable (fun x ↦ ‖B' x‖) volume a b :=
          hint_U.mono_set (by rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith)]; exact hsub_ab)
        have hi3 : IntervalIntegrable (fun x ↦ ‖B' x‖) volume b (2 * U) :=
          hint_U.mono_set (by rw [Set.uIcc_of_le hb2U, Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) le_rfl)
        have hsum : (∫ x in U..a, ‖B' x‖) + (∫ x in a..b, ‖B' x‖) + (∫ x in b..(2 * U), ‖B' x‖) =
            ∫ x in U..(2 * U), ‖B' x‖ := by
          rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
            intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
        have hnn1 : 0 ≤ ∫ x in U..a, ‖B' x‖ := intervalIntegral.integral_nonneg hUa fun _ _ ↦ norm_nonneg _
        have hnn3 : 0 ≤ ∫ x in b..(2 * U), ‖B' x‖ := intervalIntegral.integral_nonneg hb2U fun _ _ ↦ norm_nonneg _
        linarith
      calc ‖∫ x : ℝ in a..b, powerOscPrim δ τ x * B' x‖
          ≤ ∫ x : ℝ in a..b, ‖powerOscPrim δ τ x * B' x‖ := hni
        _ ≤ ∫ x : ℝ in a..b, (6 * U / |τ|) * ‖B' x‖ := hle1
        _ = (6 * U / |τ|) * ∫ x : ℝ in a..b, ‖B' x‖ := intervalIntegral.integral_const_mul _ _
        _ ≤ (6 * U / |τ|) * V := mul_le_mul_of_nonneg_left (hle2.trans hVbd) (by positivity)
    have ht1 := norm_sub_le (powerOscPrim δ τ b * B b - powerOscPrim δ τ a * B a)
      (∫ x : ℝ in a..b, powerOscPrim δ τ x * B' x)
    have ht2 := norm_sub_le (powerOscPrim δ τ b * B b) (powerOscPrim δ τ a * B a)
    have htb : ‖powerOscPrim δ τ b * B b‖ ≤ (6 * U / |τ|) * M := by
      rw [norm_mul]; exact mul_le_mul (hnorm_prim b ⟨hUa.trans hab, hb2U⟩) (hBbd b ⟨hUa.trans hab, hb2U⟩)
        (norm_nonneg _) (by positivity)
    have hta : ‖powerOscPrim δ τ a * B a‖ ≤ (6 * U / |τ|) * M := by
      rw [norm_mul]; exact mul_le_mul (hnorm_prim a ⟨hUa, hab.trans hb2U⟩) (hBbd a ⟨hUa, hab.trans hb2U⟩)
        (norm_nonneg _) (by positivity)
    have hsum_le : (6 * U / |τ|) * M + (6 * U / |τ|) * M + (6 * U / |τ|) * V =
        (6 * U / |τ|) * (2 * M + V) := by ring
    linarith only [ht1, ht2, htb, hta, hrem_int, hsum_le]

/-- Uniform-in-`δ` bound on `‖M2 δ τ‖`: `O(1 / (4δ² + τ²))` for `|τ| ≤ 1`, `O(|τ|^(1/4))` for `|τ| > 1`. -/
theorem norm_M2_qual_bound (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃δ τ : ℝ⦄, 0 < δ → δ ≤ 1 / 100 →
      ‖M2 δ τ‖ ≤ if |τ| ≤ 1 then C / (4 * δ ^ 2 + τ ^ 2) else C * |τ| ^ (1 / 4 : ℝ) := by
  obtain ⟨Cp, hCp, hbdp⟩ := norm_riemannZeta_near_one_le
  obtain ⟨Cζ, hCζ, hbdζ⟩ := norm_riemannZeta_bound_of_RH hRH (σ₀ := 3 / 4) (by norm_num)
    (η := 1 / 8) (by norm_num) (ε := 1 / 8) (by norm_num)
  obtain ⟨CA, hCA, hbdA⟩ := norm_Afn_second_bound
  set C : ℝ := max (Cp ^ 2 * CA) (3 * Cζ ^ 2 * CA)
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC, fun δ τ hδ0 hδ ↦ ?_⟩
  have hA : ‖Afn (-(δ : ℂ)) (-(δ : ℂ) - (τ : ℂ) * I) ((δ : ℂ) + (τ : ℂ) * I) (δ : ℂ)‖ ≤ CA := hbdA hδ0
  unfold M2
  rw [norm_mul, norm_mul]
  by_cases hτ1 : |τ| ≤ 1
  · simp only [hτ1, ↓reduceIte]
    set w : ℂ := ((2 * δ : ℝ) : ℂ) + (τ : ℂ) * I
    have hw_ne : w ≠ 0 := by intro h; have := congrArg Complex.re h; simp [w] at this; linarith
    have hw_norm_sq : ‖w‖ ^ 2 = 4 * δ ^ 2 + τ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [w]; ring
    have hw_le2 : ‖w‖ ≤ 2 := by
      have hτsq : τ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg τ]
      have hsq : ‖w‖ ^ 2 ≤ 2 ^ 2 := by rw [hw_norm_sq]; nlinarith
      exact le_of_sq_le_sq hsq (by norm_num)
    have hs1_eq : 1 - 2 * (δ : ℂ) - (τ : ℂ) * I = 1 - w := by dsimp [w]; push_cast; ring
    have hs2_eq : 1 + 2 * (δ : ℂ) + (τ : ℂ) * I = 1 + w := by dsimp [w]; push_cast; ring
    have h1 : ‖riemannZeta (1 - 2 * (δ : ℂ) - (τ : ℂ) * I)‖ ≤ Cp / ‖w‖ := by
      rw [hs1_eq]
      have h := hbdp (s := 1 - w) (by simp [Metric.mem_closedBall, hw_le2])
        (by intro h0; apply hw_ne; linear_combination -h0)
      simpa [sub_sub_cancel_left, norm_neg] using h
    have h2 : ‖riemannZeta (1 + 2 * (δ : ℂ) + (τ : ℂ) * I)‖ ≤ Cp / ‖w‖ := by
      rw [hs2_eq]
      have h := hbdp (s := 1 + w) (by simp [Metric.mem_closedBall, hw_le2])
        (by intro h0; apply hw_ne; linear_combination h0)
      simpa using h
    calc ‖riemannZeta (1 - 2 * (δ : ℂ) - (τ : ℂ) * I)‖ *
          ‖riemannZeta (1 + 2 * (δ : ℂ) + (τ : ℂ) * I)‖ *
          ‖Afn (-(δ : ℂ)) (-(δ : ℂ) - (τ : ℂ) * I) ((δ : ℂ) + (τ : ℂ) * I) (δ : ℂ)‖
        ≤ (Cp / ‖w‖) * (Cp / ‖w‖) * CA :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) hA (norm_nonneg _) (by positivity)
      _ = (Cp ^ 2 * CA) / ‖w‖ ^ 2 := by ring
      _ = (Cp ^ 2 * CA) / (4 * δ ^ 2 + τ ^ 2) := by rw [hw_norm_sq]
      _ ≤ C / (4 * δ ^ 2 + τ ^ 2) := div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
  · simp only [hτ1, ↓reduceIte]
    push Not at hτ1
    have h1 : ‖riemannZeta (1 - 2 * (δ : ℂ) - (τ : ℂ) * I)‖ ≤ Cζ * (|τ| + 2) ^ (1 / 8 : ℝ) := by
      have heq : 1 - 2 * (δ : ℂ) - (τ : ℂ) * I = ((1 - 2 * δ : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I := by push_cast; ring
      rw [heq]
      have h := hbdζ (σ := 1 - 2 * δ) (t := -τ) (by linarith) (Or.inl (by rw [abs_neg]; linarith))
      simpa [abs_neg] using h
    have h2 : ‖riemannZeta (1 + 2 * (δ : ℂ) + (τ : ℂ) * I)‖ ≤ Cζ * (|τ| + 2) ^ (1 / 8 : ℝ) := by
      have heq : 1 + 2 * (δ : ℂ) + (τ : ℂ) * I = ((1 + 2 * δ : ℝ) : ℂ) + (τ : ℂ) * I := by push_cast; ring
      rw [heq]
      exact hbdζ (σ := 1 + 2 * δ) (t := τ) (by linarith) (Or.inl hτ1.le)
    have hpow : (|τ| + 2) ^ (1 / 8 : ℝ) * (|τ| + 2) ^ (1 / 8 : ℝ) ≤ 3 * |τ| ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add (by linarith [abs_nonneg τ]), show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num]
      calc (|τ| + 2) ^ (1 / 4 : ℝ)
          ≤ (3 * |τ|) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ = (3 : ℝ) ^ (1 / 4 : ℝ) * |τ| ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) (abs_nonneg τ)
        _ ≤ 3 * |τ| ^ (1 / 4 : ℝ) := by
            have h3 : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 :=
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 3)
            exact mul_le_mul_of_nonneg_right h3 (by positivity)
    calc ‖riemannZeta (1 - 2 * (δ : ℂ) - (τ : ℂ) * I)‖ *
          ‖riemannZeta (1 + 2 * (δ : ℂ) + (τ : ℂ) * I)‖ *
          ‖Afn (-(δ : ℂ)) (-(δ : ℂ) - (τ : ℂ) * I) ((δ : ℂ) + (τ : ℂ) * I) (δ : ℂ)‖
        ≤ (Cζ * (|τ| + 2) ^ (1 / 8 : ℝ)) * (Cζ * (|τ| + 2) ^ (1 / 8 : ℝ)) * CA :=
          mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) hA (norm_nonneg _) (by positivity)
      _ = Cζ ^ 2 * CA * ((|τ| + 2) ^ (1 / 8 : ℝ) * (|τ| + 2) ^ (1 / 8 : ℝ)) := by ring
      _ ≤ Cζ ^ 2 * CA * (3 * |τ| ^ (1 / 4 : ℝ)) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (3 * Cζ ^ 2 * CA) * |τ| ^ (1 / 4 : ℝ) := by ring
      _ ≤ C * |τ| ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Explicit integral bound for the piecewise majorant `dom` on `[-L, L]`. -/
private lemma main2_dom_integrable_and_le {δ L A0 B0 : ℝ}
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 100) (hL1 : 1 ≤ L) (hA0 : 0 ≤ A0) (hB0 : 0 ≤ B0) :
    let dom : ℝ → ℝ := fun τ ↦ if |τ| ≤ 1 then A0 / (4 * δ ^ 2 + τ ^ 2) else B0 * |τ| ^ (-(3 / 4 : ℝ))
    IntervalIntegrable dom volume (-L) L ∧
    (∫ τ : ℝ in (-L)..L, dom τ) ≤ A0 * (2 / δ) + 8 * B0 * L ^ (1 / 4 : ℝ) := by
  intro dom
  have hdom_int_1 : IntervalIntegrable dom volume (-L) (-1) := by
    have hcont : ContinuousOn (fun τ : ℝ ↦ B0 * (-τ) ^ (-(3 / 4 : ℝ))) (Set.uIcc (-L) (-1)) := by
      rw [Set.uIcc_of_le (by linarith)]
      exact continuousOn_const.mul (continuousOn_neg.rpow_const fun τ hτ ↦ Or.inl (by linarith [hτ.2]))
    refine hcont.intervalIntegrable.congr_ae ?_
    have hne : ∀ᵐ τ : ℝ ∂volume, τ ≠ -1 := by rw [ae_iff]; simp
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hne] with τ hne1 hτ
    rw [Set.uIoc_of_le (by linarith)] at hτ
    have hlt : τ < -1 := lt_of_le_of_ne hτ.2 hne1
    have hneg : τ < 0 := by linarith
    have hnot : ¬ |τ| ≤ 1 := by rw [abs_of_neg hneg]; linarith
    dsimp [dom]; simp only [hnot, ↓reduceIte]; rw [abs_of_neg hneg]
  have hdom_int_2 : IntervalIntegrable dom volume (-1) 1 := by
    have hcont : ContinuousOn (fun τ : ℝ ↦ A0 / (4 * δ ^ 2 + τ ^ 2)) (Set.uIcc (-1) 1) :=
      continuousOn_const.div (continuousOn_const.add (continuousOn_id.pow 2))
        fun τ _ ↦ ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < 4) (pow_pos hδ0 2)) (sq_nonneg τ))
    refine hcont.intervalIntegrable.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with τ hτ
    rw [Set.uIoc_of_le (by norm_num)] at hτ
    dsimp [dom]; simp only [abs_le.mpr ⟨hτ.1.le, hτ.2⟩, ↓reduceIte]
  have hdom_int_3 : IntervalIntegrable dom volume 1 L := by
    have hcont : ContinuousOn (fun τ : ℝ ↦ B0 * τ ^ (-(3 / 4 : ℝ))) (Set.uIcc 1 L) := by
      rw [Set.uIcc_of_le (by linarith)]
      exact continuousOn_const.mul (continuousOn_id.rpow_const fun τ hτ ↦ Or.inl (by dsimp; linarith [hτ.1]))
    refine hcont.intervalIntegrable.congr_ae ?_
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
    filter_upwards with τ hτ
    rw [Set.uIoc_of_le (by linarith)] at hτ
    have hpos : 0 < τ := by linarith [hτ.1]
    have hnot : ¬ |τ| ≤ 1 := by rw [abs_of_pos hpos]; linarith [hτ.1]
    dsimp [dom]; simp only [hnot, ↓reduceIte]; rw [abs_of_pos hpos]
  have hdom_int : IntervalIntegrable dom volume (-L) L :=
    (hdom_int_1.trans hdom_int_2).trans hdom_int_3
  have hpiece2 : (∫ τ : ℝ in (-1 : ℝ)..1, dom τ) ≤ A0 * (2 / δ) := by
    have heq : (∫ τ : ℝ in (-1 : ℝ)..1, dom τ) = ∫ τ : ℝ in (-1 : ℝ)..1, A0 * (1 / (4 * δ ^ 2 + τ ^ 2)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with τ hτ
      rw [Set.uIoc_of_le (by norm_num)] at hτ
      dsimp [dom]; simp only [abs_le.mpr ⟨hτ.1.le, hτ.2⟩, ↓reduceIte]; ring
    rw [heq, intervalIntegral.integral_const_mul]
    let g : ℝ → ℝ := fun τ ↦ 1 / (4 * δ ^ 2 + τ ^ 2)
    have hg_cont : Continuous g :=
      continuous_const.div (continuous_const.add (continuous_id.pow 2))
        fun τ ↦ ne_of_gt (add_pos_of_pos_of_nonneg (mul_pos (by norm_num : (0 : ℝ) < 4) (pow_pos hδ0 2)) (sq_nonneg τ))
    have hmid : (∫ τ : ℝ in (-2 * δ)..(2 * δ), g τ) ≤ 1 / δ := by
      have hle := intervalIntegral.integral_mono_on (by linarith : -2 * δ ≤ 2 * δ)
        (hg_cont.intervalIntegrable _ _) (intervalIntegrable_const (c := 1 / (4 * δ ^ 2)) (μ := volume))
        fun τ _ ↦ by
          dsimp [g]
          exact one_div_le_one_div_of_le (by positivity) (by linarith [sq_nonneg τ])
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      have hval : (2 * δ - -(2 * δ)) * (1 / (4 * δ ^ 2)) = 1 / δ := by field_simp [hδ0.ne']; ring
      linarith
    have hright : (∫ τ : ℝ in (2 * δ)..(1 : ℝ), g τ) ≤ 1 / (2 * δ) := by
      have hinv_cont : ContinuousOn (fun τ : ℝ ↦ (τ ^ 2)⁻¹) (Set.uIcc (2 * δ) 1) := by
        rw [Set.uIcc_of_le (by linarith)]
        exact ((continuousOn_id.pow 2).inv₀ fun τ hτ ↦
          ne_of_gt (by dsimp; have hτp : 0 < τ := (by linarith [hτ.1]); exact pow_pos hτp 2))
      have hle := intervalIntegral.integral_mono_on (by linarith : 2 * δ ≤ 1)
        (hg_cont.intervalIntegrable _ _) (hinv_cont.intervalIntegrable (μ := volume))
        fun τ hτ ↦ by
          dsimp [g]; rw [one_div]
          have hτp : 0 < τ := by linarith [hτ.1]
          exact inv_anti₀ (pow_pos hτp 2) (by linarith [sq_nonneg δ])
      have hF_deriv : ∀ τ ∈ Set.uIcc (2 * δ) (1 : ℝ),
          HasDerivAt (fun t : ℝ ↦ -t⁻¹) (τ ^ 2)⁻¹ τ := by
        intro τ hτ
        rw [Set.uIcc_of_le (by linarith)] at hτ
        have hτ_ne : τ ≠ 0 := by linarith [hτ.1]
        exact ((hasDerivAt_inv hτ_ne).neg).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hinv_cont.intervalIntegrable] at hle
      have hsimp : -((1 : ℝ)⁻¹) - -((2 * δ)⁻¹) = 1 / (2 * δ) - 1 := by ring
      linarith
    have hleft : (∫ τ : ℝ in (-1 : ℝ)..(-2 * δ), g τ) ≤ 1 / (2 * δ) := by
      have hcomp := intervalIntegral.integral_comp_neg g (a := -1) (b := -2 * δ)
      have heven : ∀ τ : ℝ, g (-τ) = g τ := fun τ ↦ by dsimp [g]; ring
      simp_rw [heven, neg_neg] at hcomp
      have hneg2 : -(-2 * δ) = 2 * δ := by ring
      rw [hneg2] at hcomp
      rw [hcomp]
      exact hright
    have hsplit2 : (∫ τ : ℝ in (-1 : ℝ)..1, g τ) =
        (∫ τ : ℝ in (-1 : ℝ)..(-2 * δ), g τ) + (∫ τ : ℝ in (-2 * δ)..(2 * δ), g τ) +
        (∫ τ : ℝ in (2 * δ)..(1 : ℝ), g τ) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable (-1) (2 * δ))
            (hg_cont.intervalIntegrable (2 * δ) 1),
          ← intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable (-1) (-2 * δ))
            (hg_cont.intervalIntegrable (-2 * δ) (2 * δ))]
    have htot2 : (∫ τ : ℝ in (-1 : ℝ)..1, g τ) ≤ 2 / δ := by
      have : 1 / (2 * δ) + 1 / δ + 1 / (2 * δ) = 2 / δ := by field_simp [hδ0.ne']; ring
      linarith
    exact mul_le_mul_of_nonneg_left htot2 hA0
  have hpiece3 : (∫ τ : ℝ in (1 : ℝ)..L, dom τ) ≤ 4 * B0 * L ^ (1 / 4 : ℝ) := by
    have heq : (∫ τ : ℝ in (1 : ℝ)..L, dom τ) = ∫ τ : ℝ in (1 : ℝ)..L, B0 * τ ^ (-(3 / 4 : ℝ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with τ hτ
      rw [Set.uIoc_of_le hL1] at hτ
      have hpos : 0 < τ := by linarith [hτ.1]
      have hnot : ¬ |τ| ≤ 1 := by rw [abs_of_pos hpos]; linarith [hτ.1]
      dsimp [dom]; simp only [hnot, ↓reduceIte]; rw [abs_of_pos hpos]
    rw [heq, intervalIntegral.integral_const_mul]
    have hF_deriv : ∀ τ ∈ Set.uIcc (1 : ℝ) L,
        HasDerivAt (fun t : ℝ ↦ 4 * t ^ (1 / 4 : ℝ)) (τ ^ (-(3 / 4 : ℝ))) τ := by
      intro τ hτ
      rw [Set.uIcc_of_le hL1] at hτ
      have h1 := (Real.hasDerivAt_rpow_const (p := (1 / 4 : ℝ)) (Or.inl (by linarith [hτ.1] : τ ≠ 0))).const_mul 4
      refine h1.congr_deriv ?_
      have he : (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) := by norm_num
      rw [he]; ring
    have hint_f : IntervalIntegrable (fun τ : ℝ ↦ τ ^ (-(3 / 4 : ℝ))) volume 1 L := by
      have hc' : ContinuousOn (fun τ : ℝ ↦ τ ^ (-(3 / 4 : ℝ))) (Set.uIcc 1 L) := by
        rw [Set.uIcc_of_le hL1]
        exact continuousOn_id.rpow_const fun τ hτ ↦ Or.inl (by dsimp; linarith [hτ.1])
      exact hc'.intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_f, Real.one_rpow]
    have hle : 4 * L ^ (1 / 4 : ℝ) - 4 * 1 ≤ 4 * L ^ (1 / 4 : ℝ) := by linarith
    calc B0 * (4 * L ^ (1 / 4 : ℝ) - 4 * 1) ≤ B0 * (4 * L ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hle hB0
      _ = 4 * B0 * L ^ (1 / 4 : ℝ) := by ring
  have hpiece1 : (∫ τ : ℝ in (-L)..(-1 : ℝ), dom τ) ≤ 4 * B0 * L ^ (1 / 4 : ℝ) := by
    have hcomp := intervalIntegral.integral_comp_neg dom (a := -L) (b := -1)
    have heven : ∀ τ : ℝ, dom (-τ) = dom τ := fun τ ↦ by simp [dom, abs_neg]
    simp_rw [heven, neg_neg] at hcomp
    rw [hcomp]
    exact hpiece3
  have hsplit : (∫ τ : ℝ in (-L)..L, dom τ) =
      (∫ τ : ℝ in (-L)..(-1 : ℝ), dom τ) + (∫ τ : ℝ in (-1 : ℝ)..1, dom τ) + (∫ τ : ℝ in (1 : ℝ)..L, dom τ) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hdom_int_1.trans hdom_int_2) hdom_int_3,
      ← intervalIntegral.integral_add_adjacent_intervals hdom_int_1 hdom_int_2]
  exact ⟨hdom_int, by linarith⟩

/-- Uniform-in-`δ` bound on the `M2` oscillatory main-term contribution under RH. -/
theorem main2_bound_qual (hRH : RiemannHypothesis) :
    ∃ C2 : ℝ, 0 < C2 ∧
      ∀ ⦃δ U L c MΦ MΦ' : ℝ⦄ {Φ Φ' : ℝ → ℂ},
        0 < δ → δ ≤ 1 / 100 → 4 ≤ U → 1 ≤ L → L ≤ U / 2 → 0 < c → 0 ≤ MΦ → 0 ≤ MΦ' →
        (∀ t ∈ Set.Icc (U / 2) (3 * U), HasDerivAt Φ (Φ' t) t) →
        ContinuousOn Φ' (Set.Icc (U / 2) (3 * U)) →
        (∀ t ∈ Set.Icc (U / 2) (3 * U), ‖Φ t‖ ≤ MΦ) →
        (∀ t ∈ Set.Icc (U / 2) (3 * U), ‖Φ' t‖ ≤ MΦ') →
        ((U + L) / L) *
          ‖∫ τ : ℝ in (-L)..L, ((1 - |τ| / L : ℝ) : ℂ) * (c : ℂ) ^ ((τ : ℂ) * I) * M2 δ τ *
            ∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)),
              powerOsc δ τ x * (Φ (x + τ) * starRingEnd ℂ (Φ x))‖ ≤
        C2 * U ^ 2 * (1 / (δ * L) + L ^ (-(3 / 4 : ℝ))) * (MΦ ^ 2 + U * MΦ * MΦ') := by
  obtain ⟨CM2, hCM2, hbdM2⟩ := norm_M2_qual_bound hRH
  refine ⟨192 * CM2, by positivity, ?_⟩
  intro δ U L c MΦ MΦ' Φ Φ' hδ0 hδ hU4 hL1 hL_half hc hMΦ hMΦ' hΦd hΦ'c hΦbd hΦ'bd
  have hUpos : 0 < U := by linarith
  have hL_pos : 0 < L := by linarith
  set A0 : ℝ := 3 * CM2 * U * MΦ ^ 2
  set B0 : ℝ := 12 * CM2 * U * (MΦ ^ 2 + U * MΦ * MΦ')
  let dom : ℝ → ℝ := fun τ ↦ if |τ| ≤ 1 then A0 / (4 * δ ^ 2 + τ ^ 2) else B0 * |τ| ^ (-(3 / 4 : ℝ))
  have hdom_pt : ∀ τ ∈ Set.Ioc (-L) L,
      ‖((1 - |τ| / L : ℝ) : ℂ) * (c : ℂ) ^ ((τ : ℂ) * I) * M2 δ τ *
        ∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)),
          powerOsc δ τ x * (Φ (x + τ) * starRingEnd ℂ (Φ x))‖ ≤ dom τ := by
    intro τ hτ
    have hτabs : |τ| ≤ L := abs_le.mpr ⟨hτ.1.le, hτ.2⟩
    have hw : ‖((1 - |τ| / L : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one hL_pos]; exact hτabs)]
      have : 0 ≤ |τ| / L := div_nonneg (abs_nonneg τ) hL_pos.le
      linarith
    have hcn : ‖(c : ℂ) ^ ((τ : ℂ) * I)‖ = 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hc]; simp
    let B : ℝ → ℂ := fun x ↦ Φ (x + τ) * starRingEnd ℂ (Φ x)
    let B' : ℝ → ℂ := fun x ↦ Φ' (x + τ) * starRingEnd ℂ (Φ x) + Φ (x + τ) * starRingEnd ℂ (Φ' x)
    have hBd : ∀ x ∈ Set.Icc U (2 * U), HasDerivAt B (B' x) x := by
      intro x hx
      have hx1 : x ∈ Set.Icc (U / 2) (3 * U) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx2 : x + τ ∈ Set.Icc (U / 2) (3 * U) :=
        ⟨by linarith [hx.1, (abs_le.mp hτabs).1], by linarith [hx.2, (abs_le.mp hτabs).2]⟩
      have hd1 : HasDerivAt (fun y : ℝ ↦ Φ (y + τ)) (Φ' (x + τ)) x := by
        have hadd : HasDerivAt (fun y : ℝ ↦ y + τ) 1 x := (hasDerivAt_id x).add_const τ
        have h := (hΦd (x + τ) hx2).scomp x hadd
        simpa [Function.comp_def, one_smul] using h
      have hd2 : HasDerivAt (fun y : ℝ ↦ starRingEnd ℂ (Φ y)) (starRingEnd ℂ (Φ' x)) x :=
        Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hΦd x hx1)
      exact hd1.mul hd2
    have hB'c : ContinuousOn B' (Set.Icc U (2 * U)) := by
      have hΦc : ContinuousOn Φ (Set.Icc (U / 2) (3 * U)) := fun t ht ↦ (hΦd t ht).continuousAt.continuousWithinAt
      have hsub1 : Set.Icc U (2 * U) ⊆ Set.Icc (U / 2) (3 * U) := Set.Icc_subset_Icc (by linarith) (by linarith)
      have hmap : ∀ x ∈ Set.Icc U (2 * U), x + τ ∈ Set.Icc (U / 2) (3 * U) := fun x hx ↦
        ⟨by linarith [hx.1, (abs_le.mp hτabs).1], by linarith [hx.2, (abs_le.mp hτabs).2]⟩
      have hadd_c : Continuous (fun x : ℝ ↦ x + τ) := continuous_id.add continuous_const
      exact ((hΦ'c.comp hadd_c.continuousOn hmap).mul
          (Complex.continuous_conj.comp_continuousOn (hΦc.mono hsub1))).add
        ((hΦc.comp hadd_c.continuousOn hmap).mul
          (Complex.continuous_conj.comp_continuousOn (hΦ'c.mono hsub1)))
    have hBbd : ∀ x ∈ Set.Icc U (2 * U), ‖B x‖ ≤ MΦ ^ 2 := by
      intro x hx
      have hx1 : x ∈ Set.Icc (U / 2) (3 * U) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hx2 : x + τ ∈ Set.Icc (U / 2) (3 * U) :=
        ⟨by linarith [hx.1, (abs_le.mp hτabs).1], by linarith [hx.2, (abs_le.mp hτabs).2]⟩
      dsimp [B]; rw [norm_mul, RCLike.norm_conj, sq]
      exact mul_le_mul (hΦbd _ hx2) (hΦbd _ hx1) (norm_nonneg _) hMΦ
    have hVbd : (∫ x : ℝ in U..(2 * U), ‖B' x‖) ≤ 2 * U * MΦ * MΦ' := by
      have hpt' : ∀ x ∈ Set.Icc U (2 * U), ‖B' x‖ ≤ 2 * MΦ * MΦ' := by
        intro x hx
        have hx1 : x ∈ Set.Icc (U / 2) (3 * U) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hx2 : x + τ ∈ Set.Icc (U / 2) (3 * U) :=
          ⟨by linarith [hx.1, (abs_le.mp hτabs).1], by linarith [hx.2, (abs_le.mp hτabs).2]⟩
        dsimp [B']
        calc ‖Φ' (x + τ) * starRingEnd ℂ (Φ x) + Φ (x + τ) * starRingEnd ℂ (Φ' x)‖
            ≤ ‖Φ' (x + τ) * starRingEnd ℂ (Φ x)‖ + ‖Φ (x + τ) * starRingEnd ℂ (Φ' x)‖ := norm_add_le _ _
          _ = ‖Φ' (x + τ)‖ * ‖Φ x‖ + ‖Φ (x + τ)‖ * ‖Φ' x‖ := by
              rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
          _ ≤ MΦ' * MΦ + MΦ * MΦ' :=
              (add_le_add (mul_le_mul (hΦ'bd _ hx2) (hΦbd _ hx1) (norm_nonneg _) hMΦ')
                (mul_le_mul (hΦbd _ hx2) (hΦ'bd _ hx1) (norm_nonneg _) hMΦ))
          _ = 2 * MΦ * MΦ' := by ring
      have hle := intervalIntegral.integral_mono_on (by linarith : U ≤ 2 * U)
        ((hB'c.norm.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable)
        (intervalIntegrable_const (μ := volume)) hpt'
      rw [intervalIntegral.integral_const, smul_eq_mul, show 2 * U - U = U by ring] at hle
      linarith
    have hle_ab : max U (U - τ) ≤ min (2 * U) (2 * U - τ) :=
      max_le (le_min (by linarith) (by linarith [hτ.2])) (le_min (by linarith [hτ.1]) (by linarith))
    have hosc_bd := norm_integral_powerOsc_mul_le (τ := τ) hδ0 hδ hU4 (le_max_left _ _) hle_ab (min_le_left _ _)
      (sq_nonneg MΦ) (by positivity) hBd hB'c hBbd hVbd
    have hM2_bd := hbdM2 (τ := τ) hδ0 hδ
    rw [norm_mul, norm_mul, norm_mul, hcn, mul_one]
    dsimp [dom]
    by_cases hτ1 : |τ| ≤ 1
    · simp only [hτ1, ↓reduceIte] at hosc_bd hM2_bd ⊢
      calc ‖((1 - |τ| / L : ℝ) : ℂ)‖ * ‖M2 δ τ‖ *
            ‖∫ x in (max U (U - τ))..(min (2 * U) (2 * U - τ)), powerOsc δ τ x * B x‖
          ≤ 1 * (CM2 / (4 * δ ^ 2 + τ ^ 2)) * (3 * U * MΦ ^ 2) :=
            mul_le_mul (mul_le_mul hw hM2_bd (norm_nonneg _) zero_le_one) hosc_bd (norm_nonneg _) (by positivity)
        _ = A0 / (4 * δ ^ 2 + τ ^ 2) := by dsimp [A0]; ring
    · simp only [hτ1, ↓reduceIte] at hosc_bd hM2_bd ⊢
      have hτpos : 0 < |τ| := by linarith [not_le.mp hτ1]
      have hrpow_div : |τ| ^ (1 / 4 : ℝ) / |τ| = |τ| ^ (-(3 / 4 : ℝ)) := by
        conv_lhs => rhs; rw [show |τ| = |τ| ^ (1 : ℝ) from (Real.rpow_one _).symm]
        rw [← Real.rpow_sub hτpos]; congr 1; norm_num
      calc ‖((1 - |τ| / L : ℝ) : ℂ)‖ * ‖M2 δ τ‖ *
            ‖∫ x in (max U (U - τ))..(min (2 * U) (2 * U - τ)), powerOsc δ τ x * B x‖
          ≤ 1 * (CM2 * |τ| ^ (1 / 4 : ℝ)) * ((6 * U / |τ|) * (2 * MΦ ^ 2 + 2 * U * MΦ * MΦ')) :=
            mul_le_mul (mul_le_mul hw hM2_bd (norm_nonneg _) zero_le_one) hosc_bd (norm_nonneg _) (by positivity)
        _ = B0 * (|τ| ^ (1 / 4 : ℝ) / |τ|) := by dsimp [B0]; ring
        _ = B0 * |τ| ^ (-(3 / 4 : ℝ)) := by rw [hrpow_div]
  -- Integrability and explicit upper bound on ∫_{-L}^L dom τ
  have hA0_nn : 0 ≤ A0 := by dsimp [A0]; positivity
  have hB0_nn : 0 ≤ B0 := by dsimp [B0]; positivity
  have hdom_all := main2_dom_integrable_and_le hδ0 hδ hL1 hA0_nn hB0_nn
  have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -L ≤ L)
    (ae_of_all _ hdom_pt) hdom_all.1
  have hdom_total : (∫ τ : ℝ in (-L)..L, dom τ) ≤
      96 * CM2 * U * (1 / δ + L ^ (1 / 4 : ℝ)) * (MΦ ^ 2 + U * MΦ * MΦ') := by
    have hA_le : A0 * (2 / δ) ≤ 96 * CM2 * U * (1 / δ) * (MΦ ^ 2 + U * MΦ * MΦ') := by
      have h1 : 0 ≤ CM2 * U * (1 / δ) := by positivity
      have h2 : MΦ ^ 2 ≤ MΦ ^ 2 + U * MΦ * MΦ' := by linarith [show 0 ≤ U * MΦ * MΦ' by positivity]
      calc A0 * (2 / δ) = 6 * (CM2 * U * (1 / δ)) * MΦ ^ 2 := by dsimp [A0]; ring
        _ ≤ 96 * (CM2 * U * (1 / δ)) * (MΦ ^ 2 + U * MΦ * MΦ') := by nlinarith
        _ = 96 * CM2 * U * (1 / δ) * (MΦ ^ 2 + U * MΦ * MΦ') := by ring
    have hB_le : 8 * B0 * L ^ (1 / 4 : ℝ) = 96 * CM2 * U * L ^ (1 / 4 : ℝ) * (MΦ ^ 2 + U * MΦ * MΦ') := by
      dsimp [B0]; ring
    linarith [hdom_all.2]
  have hpref : (U + L) / L ≤ 2 * U / L := div_le_div_of_nonneg_right (by linarith) hL_pos.le
  have hLpow : L ^ (1 / 4 : ℝ) / L = L ^ (-(3 / 4 : ℝ)) := by
    conv_lhs => rhs; rw [show L = L ^ (1 : ℝ) from (Real.rpow_one L).symm]
    rw [← Real.rpow_sub hL_pos]; congr 1; norm_num
  calc ((U + L) / L) *
        ‖∫ τ : ℝ in (-L)..L, ((1 - |τ| / L : ℝ) : ℂ) * (c : ℂ) ^ ((τ : ℂ) * I) * M2 δ τ *
          ∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)),
            powerOsc δ τ x * (Φ (x + τ) * starRingEnd ℂ (Φ x))‖
      ≤ (2 * U / L) * (96 * CM2 * U * (1 / δ + L ^ (1 / 4 : ℝ)) * (MΦ ^ 2 + U * MΦ * MΦ')) :=
        mul_le_mul hpref (hnorm_le.trans hdom_total) (norm_nonneg _) (by positivity)
    _ = 192 * CM2 * U ^ 2 * (1 / (δ * L) + L ^ (1 / 4 : ℝ) / L) * (MΦ ^ 2 + U * MΦ * MΦ') := by
        field_simp [hL_pos.ne', hδ0.ne']; ring
    _ = 192 * CM2 * U ^ 2 * (1 / (δ * L) + L ^ (-(3 / 4 : ℝ))) * (MΦ ^ 2 + U * MΦ * MΦ') := by
        rw [hLpow]

private lemma continuous_negLogDerivZeta_line (hRH : RiemannHypothesis) {δ : ℝ} (hδ0 : 0 < δ) (hδ100 : δ ≤ 1 / 100) :
    Continuous (fun t : ℝ ↦ negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)) ∧
    Continuous (fun t : ℝ ↦ negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) - (t : ℂ) * I)) := by
  have hc1 : Continuous (fun t : ℝ ↦ negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)) := by
    apply continuous_iff_continuousAt.mpr; intro t
    have hre : 1 / 2 < (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I).re := by simp; linarith
    have hne1 : ((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hline : Continuous (fun u : ℝ ↦ ((1 / 2 + δ : ℝ) : ℂ) + (u : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact ContinuousAt.comp (g := negLogDerivZeta) (f := fun u : ℝ ↦ ((1 / 2 + δ : ℝ) : ℂ) + (u : ℂ) * I)
      (differentiableAt_negLogDerivZeta hRH hre hne1).continuousAt (hline.continuousAt (x := t))
  have hc2 : Continuous (fun t : ℝ ↦ negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) - (t : ℂ) * I)) := by
    have heq : (fun t : ℝ ↦ negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) - (t : ℂ) * I)) =
        fun t : ℝ ↦ starRingEnd ℂ (negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)) := by
      ext t
      have hne1 : ((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      have hconj : starRingEnd ℂ (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) = ((1 / 2 + δ : ℝ) : ℂ) - (t : ℂ) * I := by
        simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [← hconj, negLogDerivZeta_conj hne1]
    rw [heq]; exact Complex.continuous_conj.comp hc1
  exact ⟨hc1, hc2⟩

set_option maxHeartbeats 400000 in
/-- Pointwise IBP bound on the qualitative Ratios error contribution `I_err τ` for a fixed shift `τ`. -/
private lemma dyadic_Ierr_pt_le (hRH : RiemannHypothesis)
    {δ U L c ε MΦ MΦ' τ : ℝ} {Φ Φ' : ℝ → ℂ}
    (hδ0 : 0 < δ) (hδ100 : δ ≤ 1 / 100) (hUpos : 0 < U) (hL_pos : 0 < L)
    (hL_half : L ≤ U / 2) (hc : 0 < c) (hε : 0 < ε) (hMΦ : 0 ≤ MΦ) (hMΦ' : 0 ≤ MΦ')
    (hτabs : |τ| ≤ L)
    (hΦd : ∀ t ∈ Set.Icc (U / 2) (3 * U), HasDerivAt Φ (Φ' t) t)
    (hΦ'c : ContinuousOn Φ' (Set.Icc (U / 2) (3 * U)))
    (hΦbd : ∀ t ∈ Set.Icc (U / 2) (3 * U), ‖Φ t‖ ≤ MΦ)
    (hΦ'bd : ∀ t ∈ Set.Icc (U / 2) (3 * U), ‖Φ' t‖ ≤ MΦ')
    (hRat_x : ∀ x ∈ Set.Icc U (2 * U),
      ‖(∫ u : ℝ in (0 : ℝ)..x,
          negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + ((u + τ : ℝ) : ℂ) * I) *
          negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) - (u : ℂ) * I)) -
        (x : ℂ) * M1 δ τ - M2 δ τ * powerOscPrim δ τ x‖ ≤ ε * x) :
    ‖((1 - |τ| / L : ℝ) : ℂ) *
        (∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)),
          (negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + ((x + τ : ℝ) : ℂ) * I) *
            (c : ℂ) ^ (((x + τ : ℝ) : ℂ) * I) * Φ (x + τ)) *
          starRingEnd ℂ (negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (x : ℂ) * I) *
            (c : ℂ) ^ ((x : ℂ) * I) * Φ x)) -
      ((1 - |τ| / L : ℝ) : ℂ) * (c : ℂ) ^ ((τ : ℂ) * I) * M1 δ τ *
        (∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)), Φ (x + τ) * starRingEnd ℂ (Φ x)) -
      ((1 - |τ| / L : ℝ) : ℂ) * (c : ℂ) ^ ((τ : ℂ) * I) * M2 δ τ *
        (∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)),
          powerOsc δ τ x * (Φ (x + τ) * starRingEnd ℂ (Φ x)))‖ ≤
      (2 * ε * U) * (2 * MΦ ^ 2 + 2 * U * MΦ * MΦ') := by
  let σ : ℝ := 1 / 2 + δ
  let F : ℝ → ℂ := fun t ↦ negLogDerivZeta ((σ : ℂ) + (t : ℂ) * I) * (c : ℂ) ^ ((t : ℂ) * I) * Φ t
  let B : ℝ → ℂ := fun x ↦ Φ (x + τ) * starRingEnd ℂ (Φ x)
  change ‖((1 - |τ| / L : ℝ) : ℂ) * (∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)), F (x + τ) * starRingEnd ℂ (F x)) -
      ((1 - |τ| / L : ℝ) : ℂ) * (c : ℂ) ^ ((τ : ℂ) * I) * M1 δ τ *
        (∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)), B x) -
      ((1 - |τ| / L : ℝ) : ℂ) * (c : ℂ) ^ ((τ : ℂ) * I) * M2 δ τ *
        (∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)), powerOsc δ τ x * B x)‖ ≤
      (2 * ε * U) * (2 * MΦ ^ 2 + 2 * U * MΦ * MΦ')
  have hΦc_all : ContinuousOn Φ (Set.Icc (U / 2) (3 * U)) := fun t ht ↦ (hΦd t ht).continuousAt.continuousWithinAt
  have hsub_U : Set.Icc U (2 * U) ⊆ Set.Icc (U / 2) (3 * U) := Set.Icc_subset_Icc (by linarith) (by linarith)
  have hZ_cont : Continuous (fun t : ℝ ↦ negLogDerivZeta ((σ : ℂ) + (t : ℂ) * I)) :=
    (continuous_negLogDerivZeta_line hRH hδ0 hδ100).1
  have hZ_neg_cont : Continuous (fun t : ℝ ↦ negLogDerivZeta ((σ : ℂ) - (t : ℂ) * I)) :=
    (continuous_negLogDerivZeta_line hRH hδ0 hδ100).2
  have hle_ab : max U (U - τ) ≤ min (2 * U) (2 * U - τ) :=
    max_le (le_min (by linarith) (by linarith [(abs_le.mp hτabs).2]))
      (le_min (by linarith [(abs_le.mp hτabs).1]) (by linarith))
  set a_τ : ℝ := max U (U - τ)
  set b_τ : ℝ := min (2 * U) (2 * U - τ)
  have hsub_ab : Set.Icc a_τ b_τ ⊆ Set.Icc U (2 * U) := Set.Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  let B' : ℝ → ℂ := fun x ↦ Φ' (x + τ) * starRingEnd ℂ (Φ x) + Φ (x + τ) * starRingEnd ℂ (Φ' x)
  let E : ℝ → ℂ := fun x ↦
    (∫ u : ℝ in (0 : ℝ)..x,
        negLogDerivZeta ((σ : ℂ) + ((u + τ : ℝ) : ℂ) * I) * negLogDerivZeta ((σ : ℂ) - (u : ℂ) * I)) -
      (x : ℂ) * M1 δ τ - M2 δ τ * powerOscPrim δ τ x
  have hF_fac (x : ℝ) : F (x + τ) * starRingEnd ℂ (F x) =
      (c : ℂ) ^ ((τ : ℂ) * I) *
        (negLogDerivZeta ((σ : ℂ) + ((x + τ : ℝ) : ℂ) * I) * negLogDerivZeta ((σ : ℂ) - (x : ℂ) * I)) *
        B x := by
    have hne1 : (σ : ℂ) + (x : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp [σ] at this; linarith
    have hconjZ : starRingEnd ℂ (negLogDerivZeta ((σ : ℂ) + (x : ℂ) * I)) =
        negLogDerivZeta ((σ : ℂ) - (x : ℂ) * I) := by
      have h : starRingEnd ℂ ((σ : ℂ) + (x : ℂ) * I) = (σ : ℂ) - (x : ℂ) * I := by
        simp [Complex.conj_ofReal, sub_eq_add_neg]
      rw [← h, negLogDerivZeta_conj hne1]
    have hconjC : starRingEnd ℂ ((c : ℂ) ^ ((x : ℂ) * I)) = (c : ℂ) ^ (-(x : ℂ) * I) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne'),
        ← Complex.exp_conj, map_mul, map_mul, ← Complex.ofReal_log hc.le,
        Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
      congr 1; ring
    have hmulC : (c : ℂ) ^ (((x + τ : ℝ) : ℂ) * I) * (c : ℂ) ^ (-(x : ℂ) * I) = (c : ℂ) ^ ((τ : ℂ) * I) := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hc.ne')]
      congr 1; push_cast; ring
    dsimp [F, B]
    rw [map_mul, map_mul, hconjZ, hconjC]
    calc negLogDerivZeta ((σ : ℂ) + ((x + τ : ℝ) : ℂ) * I) * (c : ℂ) ^ (((x + τ : ℝ) : ℂ) * I) * Φ (x + τ) *
          (negLogDerivZeta ((σ : ℂ) - (x : ℂ) * I) * (c : ℂ) ^ (-(x : ℂ) * I) * starRingEnd ℂ (Φ x))
        = ((c : ℂ) ^ (((x + τ : ℝ) : ℂ) * I) * (c : ℂ) ^ (-(x : ℂ) * I)) *
            (negLogDerivZeta ((σ : ℂ) + ((x + τ : ℝ) : ℂ) * I) * negLogDerivZeta ((σ : ℂ) - (x : ℂ) * I)) *
            (Φ (x + τ) * starRingEnd ℂ (Φ x)) := by ring
      _ = (c : ℂ) ^ ((τ : ℂ) * I) *
            (negLogDerivZeta ((σ : ℂ) + ((x + τ : ℝ) : ℂ) * I) * negLogDerivZeta ((σ : ℂ) - (x : ℂ) * I)) *
            (Φ (x + τ) * starRingEnd ℂ (Φ x)) := by rw [hmulC]
  have hpc_ab : ContinuousOn (powerOsc δ τ) (Set.uIcc a_τ b_τ) :=
    (continuousOn_powerOsc_joint (δ := δ) (U := U) (L := L) hUpos).comp
      ((continuousOn_const.prodMk continuousOn_id) : ContinuousOn _ (Set.uIcc a_τ b_τ))
      fun x hx ↦ ⟨abs_le.mp hτabs, hsub_ab (by rwa [Set.uIcc_of_le hle_ab] at hx)⟩
  have hE'_cont_ab : ContinuousOn (fun x : ℝ ↦
      negLogDerivZeta ((σ : ℂ) + ((x + τ : ℝ) : ℂ) * I) * negLogDerivZeta ((σ : ℂ) - (x : ℂ) * I) -
        M1 δ τ - M2 δ τ * powerOsc δ τ x) (Set.uIcc a_τ b_τ) := by
    have hc_z1 : Continuous (fun x : ℝ ↦ negLogDerivZeta ((σ : ℂ) + ((x + τ : ℝ) : ℂ) * I)) :=
      hZ_cont.comp (continuous_id.add continuous_const)
    exact (((hc_z1.mul hZ_neg_cont).continuousOn).sub continuousOn_const).sub (continuousOn_const.mul hpc_ab)
  have hEd : ∀ x ∈ Set.uIcc a_τ b_τ,
      HasDerivAt E
        (negLogDerivZeta ((σ : ℂ) + ((x + τ : ℝ) : ℂ) * I) * negLogDerivZeta ((σ : ℂ) - (x : ℂ) * I) -
          M1 δ τ - M2 δ τ * powerOsc δ τ x) x := by
    intro x hx
    rw [Set.uIcc_of_le hle_ab] at hx
    have hc1 : Continuous (fun u : ℝ ↦
        negLogDerivZeta ((σ : ℂ) + ((u + τ : ℝ) : ℂ) * I) * negLogDerivZeta ((σ : ℂ) - (u : ℂ) * I)) :=
      (hZ_cont.comp (continuous_id.add continuous_const)).mul hZ_neg_cont
    have hd1 := intervalIntegral.integral_hasDerivAt_right (hc1.intervalIntegrable 0 x)
      (hc1.stronglyMeasurableAtFilter volume (𝓝 x)) hc1.continuousAt
    have hd2 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * M1 δ τ) (M1 δ τ) x := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const (M1 δ τ)
    have hd3 := (hasDerivAt_powerOscPrim (τ := τ) (x := x) hδ100 (by linarith [(hsub_ab hx).1])).const_mul (M2 δ τ)
    exact (hd1.fun_sub hd2).fun_sub hd3
  have hBd : ∀ x ∈ Set.uIcc a_τ b_τ, HasDerivAt B (B' x) x := by
    intro x hx
    rw [Set.uIcc_of_le hle_ab] at hx
    have hxU := hsub_ab hx
    have hx1 : x ∈ Set.Icc (U / 2) (3 * U) := hsub_U hxU
    have hx2 : x + τ ∈ Set.Icc (U / 2) (3 * U) :=
      ⟨by linarith [hxU.1, (abs_le.mp hτabs).1], by linarith [hxU.2, (abs_le.mp hτabs).2]⟩
    have hd1 : HasDerivAt (fun y : ℝ ↦ Φ (y + τ)) (Φ' (x + τ)) x := by
      have hadd : HasDerivAt (fun y : ℝ ↦ y + τ) 1 x := (hasDerivAt_id x).add_const τ
      have h := (hΦd (x + τ) hx2).scomp x hadd
      simpa [Function.comp_def, one_smul] using h
    have hd2 : HasDerivAt (fun y : ℝ ↦ starRingEnd ℂ (Φ y)) (starRingEnd ℂ (Φ' x)) x :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x (hΦd x hx1)
    exact hd1.mul hd2
  have hB'c_ab : ContinuousOn B' (Set.uIcc a_τ b_τ) := by
    rw [Set.uIcc_of_le hle_ab]
    have hmap : ∀ x ∈ Set.Icc a_τ b_τ, x + τ ∈ Set.Icc (U / 2) (3 * U) := fun x hx ↦
      ⟨by linarith [(hsub_ab hx).1, (abs_le.mp hτabs).1], by linarith [(hsub_ab hx).2, (abs_le.mp hτabs).2]⟩
    have hadd_c : Continuous (fun x : ℝ ↦ x + τ) := continuous_id.add continuous_const
    exact ((hΦ'c.comp hadd_c.continuousOn hmap).mul
        (Complex.continuous_conj.comp_continuousOn (hΦc_all.mono (hsub_ab.trans hsub_U)))).add
      ((hΦc_all.comp hadd_c.continuousOn hmap).mul
        (Complex.continuous_conj.comp_continuousOn (hΦ'c.mono (hsub_ab.trans hsub_U))))
  have hBc_ab : ContinuousOn B (Set.uIcc a_τ b_τ) := fun x hx ↦ (hBd x hx).continuousAt.continuousWithinAt
  have hIerr_eq :
      ((1 - |τ| / L : ℝ) : ℂ) * (∫ x : ℝ in a_τ..b_τ, F (x + τ) * starRingEnd ℂ (F x)) -
      ((1 - |τ| / L : ℝ) : ℂ) * (c : ℂ) ^ ((τ : ℂ) * I) * M1 δ τ * (∫ x : ℝ in a_τ..b_τ, B x) -
      ((1 - |τ| / L : ℝ) : ℂ) * (c : ℂ) ^ ((τ : ℂ) * I) * M2 δ τ * (∫ x : ℝ in a_τ..b_τ, powerOsc δ τ x * B x) =
      ((1 - |τ| / L : ℝ) : ℂ) * (c : ℂ) ^ ((τ : ℂ) * I) *
        (E b_τ * B b_τ - E a_τ * B a_τ - ∫ x : ℝ in a_τ..b_τ, E x * B' x) := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hEd hBd
      hE'_cont_ab.intervalIntegrable hB'c_ab.intervalIntegrable
    have hstep : (∫ x : ℝ in a_τ..b_τ,
        (negLogDerivZeta ((σ : ℂ) + ((x + τ : ℝ) : ℂ) * I) * negLogDerivZeta ((σ : ℂ) - (x : ℂ) * I) -
          M1 δ τ - M2 δ τ * powerOsc δ τ x) * B x) =
        E b_τ * B b_τ - E a_τ * B a_τ - ∫ x : ℝ in a_τ..b_τ, E x * B' x := by
      linear_combination hibp
    have hLHS_r : (∫ x : ℝ in a_τ..b_τ, F (x + τ) * starRingEnd ℂ (F x)) =
        (c : ℂ) ^ ((τ : ℂ) * I) * ∫ x : ℝ in a_τ..b_τ,
          (negLogDerivZeta ((σ : ℂ) + ((x + τ : ℝ) : ℂ) * I) * negLogDerivZeta ((σ : ℂ) - (x : ℂ) * I)) * B x := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x _ ↦ by rw [hF_fac x]; ring
    have hzc_ab : ContinuousOn (fun x : ℝ ↦
        negLogDerivZeta ((σ : ℂ) + ((x + τ : ℝ) : ℂ) * I) * negLogDerivZeta ((σ : ℂ) - (x : ℂ) * I))
        (Set.uIcc a_τ b_τ) :=
      ((hZ_cont.comp (continuous_id.add continuous_const)).mul hZ_neg_cont).continuousOn
    have hsub_int : (∫ x : ℝ in a_τ..b_τ,
          (negLogDerivZeta ((σ : ℂ) + ((x + τ : ℝ) : ℂ) * I) * negLogDerivZeta ((σ : ℂ) - (x : ℂ) * I) -
            M1 δ τ - M2 δ τ * powerOsc δ τ x) * B x) =
        (∫ x : ℝ in a_τ..b_τ,
          (negLogDerivZeta ((σ : ℂ) + ((x + τ : ℝ) : ℂ) * I) * negLogDerivZeta ((σ : ℂ) - (x : ℂ) * I)) * B x) -
        M1 δ τ * (∫ x : ℝ in a_τ..b_τ, B x) -
        M2 δ τ * (∫ x : ℝ in a_τ..b_τ, powerOsc δ τ x * B x) := by
      have hpt : ∀ x : ℝ, (negLogDerivZeta ((σ : ℂ) + ((x + τ : ℝ) : ℂ) * I) *
            negLogDerivZeta ((σ : ℂ) - (x : ℂ) * I) - M1 δ τ - M2 δ τ * powerOsc δ τ x) * B x =
          (negLogDerivZeta ((σ : ℂ) + ((x + τ : ℝ) : ℂ) * I) *
            negLogDerivZeta ((σ : ℂ) - (x : ℂ) * I)) * B x -
          M1 δ τ * B x - M2 δ τ * (powerOsc δ τ x * B x) := fun x ↦ by ring
      have hi_z : IntervalIntegrable (fun x : ℝ ↦
            negLogDerivZeta ((σ : ℂ) + ((x + τ : ℝ) : ℂ) * I) * negLogDerivZeta ((σ : ℂ) - (x : ℂ) * I) * B x)
            volume a_τ b_τ := (hzc_ab.mul hBc_ab).intervalIntegrable
      have hi_1 : IntervalIntegrable (fun x : ℝ ↦ M1 δ τ * B x) volume a_τ b_τ :=
        hBc_ab.intervalIntegrable.const_mul _
      have hi_p : IntervalIntegrable (fun x : ℝ ↦ M2 δ τ * (powerOsc δ τ x * B x)) volume a_τ b_τ :=
        (hpc_ab.mul hBc_ab).intervalIntegrable.const_mul _
      simp_rw [hpt]
      rw [intervalIntegral.integral_sub (hi_z.sub hi_1) hi_p,
          intervalIntegral.integral_sub hi_z hi_1,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hLHS_r, ← hstep, hsub_int]; ring
  have hE_bd : ∀ x ∈ Set.Icc a_τ b_τ, ‖E x‖ ≤ 2 * ε * U := fun x hx ↦ by
    have hxU := hsub_ab hx
    calc ‖E x‖ ≤ ε * x := hRat_x x hxU
      _ ≤ ε * (2 * U) := mul_le_mul_of_nonneg_left hxU.2 hε.le
      _ = 2 * ε * U := by ring
  have hB_bd : ∀ x ∈ Set.Icc a_τ b_τ, ‖B x‖ ≤ MΦ ^ 2 := fun x hx ↦ by
    have hxU := hsub_ab hx
    dsimp [B]; rw [norm_mul, RCLike.norm_conj, sq]
    exact mul_le_mul (hΦbd _ ⟨by linarith [hxU.1, (abs_le.mp hτabs).1], by linarith [hxU.2, (abs_le.mp hτabs).2]⟩)
      (hΦbd _ (hsub_U hxU)) (norm_nonneg _) hMΦ
  have hB'_bd : ∀ x ∈ Set.Icc a_τ b_τ, ‖B' x‖ ≤ 2 * MΦ * MΦ' := fun x hx ↦ by
    have hxU := hsub_ab hx
    have hx2 : x + τ ∈ Set.Icc (U / 2) (3 * U) :=
      ⟨by linarith [hxU.1, (abs_le.mp hτabs).1], by linarith [hxU.2, (abs_le.mp hτabs).2]⟩
    dsimp [B']
    calc ‖Φ' (x + τ) * starRingEnd ℂ (Φ x) + Φ (x + τ) * starRingEnd ℂ (Φ' x)‖
        ≤ ‖Φ' (x + τ) * starRingEnd ℂ (Φ x)‖ + ‖Φ (x + τ) * starRingEnd ℂ (Φ' x)‖ := norm_add_le _ _
      _ = ‖Φ' (x + τ)‖ * ‖Φ x‖ + ‖Φ (x + τ)‖ * ‖Φ' x‖ := by
          rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj]
      _ ≤ MΦ' * MΦ + MΦ * MΦ' :=
          (add_le_add (mul_le_mul (hΦ'bd _ hx2) (hΦbd _ (hsub_U hxU)) (norm_nonneg _) hMΦ')
            (mul_le_mul (hΦbd _ hx2) (hΦ'bd _ (hsub_U hxU)) (norm_nonneg _) hMΦ))
      _ = 2 * MΦ * MΦ' := by ring
  set ME : ℝ := 2 * ε * U
  have hME_nn : 0 ≤ ME := by dsimp [ME]; positivity
  have hrem_int : ‖∫ x : ℝ in a_τ..b_τ, E x * B' x‖ ≤ ME * (2 * U * MΦ * MΦ') := by
    have hpt' : ∀ x ∈ Set.uIoc a_τ b_τ, ‖E x * B' x‖ ≤ ME * (2 * MΦ * MΦ') := by
      intro x hx; rw [Set.uIoc_of_le hle_ab] at hx
      rw [norm_mul]
      exact mul_le_mul (hE_bd x ⟨hx.1.le, hx.2⟩) (hB'_bd x ⟨hx.1.le, hx.2⟩) (norm_nonneg _) hME_nn
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt'
    rw [abs_of_nonneg (sub_nonneg.mpr hle_ab)] at hni
    have hlen : b_τ - a_τ ≤ U := by
      have h1 : b_τ ≤ 2 * U := min_le_left _ _
      have h2 : U ≤ a_τ := le_max_left _ _
      linarith
    calc ‖∫ x : ℝ in a_τ..b_τ, E x * B' x‖
        ≤ ME * (2 * MΦ * MΦ') * (b_τ - a_τ) := hni
      _ ≤ ME * (2 * MΦ * MΦ') * U := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = ME * (2 * U * MΦ * MΦ') := by ring
  have hw : ‖((1 - |τ| / L : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by rw [sub_nonneg, div_le_one hL_pos]; exact hτabs)]
    have : 0 ≤ |τ| / L := div_nonneg (abs_nonneg τ) hL_pos.le
    linarith
  have hcn : ‖(c : ℂ) ^ ((τ : ℂ) * I)‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hc]; simp
  rw [hIerr_eq, norm_mul, norm_mul, hcn, mul_one]
  have htri : ‖E b_τ * B b_τ - E a_τ * B a_τ - ∫ x : ℝ in a_τ..b_τ, E x * B' x‖ ≤
      ME * (2 * MΦ ^ 2 + 2 * U * MΦ * MΦ') := by
    have ht1 := norm_sub_le (E b_τ * B b_τ - E a_τ * B a_τ) (∫ x : ℝ in a_τ..b_τ, E x * B' x)
    have ht2 := norm_sub_le (E b_τ * B b_τ) (E a_τ * B a_τ)
    have htb : ‖E b_τ * B b_τ‖ ≤ ME * MΦ ^ 2 := by
      rw [norm_mul]; exact mul_le_mul (hE_bd b_τ ⟨hle_ab, le_rfl⟩) (hB_bd b_τ ⟨hle_ab, le_rfl⟩) (norm_nonneg _) hME_nn
    have hta : ‖E a_τ * B a_τ‖ ≤ ME * MΦ ^ 2 := by
      rw [norm_mul]; exact mul_le_mul (hE_bd a_τ ⟨le_rfl, hle_ab⟩) (hB_bd a_τ ⟨le_rfl, hle_ab⟩) (norm_nonneg _) hME_nn
    linarith only [ht1, ht2, htb, hta, hrem_int]
  calc ‖((1 - |τ| / L : ℝ) : ℂ)‖ * ‖E b_τ * B b_τ - E a_τ * B a_τ - ∫ x : ℝ in a_τ..b_τ, E x * B' x‖
      ≤ 1 * (ME * (2 * MΦ ^ 2 + 2 * U * MΦ * MΦ')) := mul_le_mul hw htri (norm_nonneg _) zero_le_one
    _ = ME * (2 * MΦ ^ 2 + 2 * U * MΦ * MΦ') := one_mul _

/-- Master dyadic block bound for the qualitative Ratios conjecture (with constant `C` independent of `A, ε`). -/
theorem dyadic_block_bound_qual (hRat : QualRatiosHyp) (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃A ε : ℝ⦄, 0 < A → 0 < ε →
      ∃ Q₀ : ℝ, Real.exp 10000 ≤ Q₀ ∧
        ∀ ⦃δ U L c MΦ MΦ' : ℝ⦄ {Φ Φ' : ℝ → ℂ},
          Q₀ ≤ U → 1 / Real.log U ≤ δ → δ ≤ 8 / Real.log (2 * U) →
          1 ≤ L → L ≤ U / 2 → L ≤ A * Real.log U →
          16 ≤ c → 2 * L ≤ c ^ (1 / 4 : ℝ) → 0 ≤ MΦ → 0 ≤ MΦ' →
          (∀ t ∈ Set.Icc (U / 2) (3 * U), HasDerivAt Φ (Φ' t) t) →
          ContinuousOn Φ' (Set.Icc (U / 2) (3 * U)) →
          (∀ t ∈ Set.Icc (U / 2) (3 * U), ‖Φ t‖ ≤ MΦ) →
          (∀ t ∈ Set.Icc (U / 2) (3 * U), ‖Φ' t‖ ≤ MΦ') →
          ‖∫ t : ℝ in U..(2 * U),
              negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
              (c : ℂ) ^ ((t : ℂ) * I) * Φ t‖ ^ 2 ≤
            C * U ^ 2 *
              ((Real.log (2 * c) / L + 1 / (δ ^ 2 * L ^ 2)) * (MΦ + L * MΦ') ^ 2 +
               (1 / (δ * L) + L ^ (-(3 / 4 : ℝ)) + ε) * (MΦ ^ 2 + U * MΦ * MΦ')) := by
  obtain ⟨C1, hC1, hM1⟩ := main1_bound_qual hRH
  obtain ⟨C2, hC2, hM2⟩ := main2_bound_qual hRH
  set C : ℝ := max C1 (max C2 16)
  have hC : 0 < C := lt_of_lt_of_le hC1 (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro A ε hA hε
  obtain ⟨Q₀, hQ₀_ge, hRatD⟩ := qual_ratios_logDeriv_asymp hRat hRH hA hε
  refine ⟨Q₀, hQ₀_ge, ?_⟩
  intro δ U L c MΦ MΦ' Φ Φ' hU hδ_lo hδ_hi hL1 hL_half hLA hc16 h2Lc4 hMΦ hMΦ' hΦd hΦ'c hΦbd hΦ'bd
  have hU_exp : Real.exp 10000 ≤ U := hQ₀_ge.trans hU
  have hlogU_ge : (10000 : ℝ) ≤ Real.log U := by
    calc (10000 : ℝ) = Real.log (Real.exp 10000) := (Real.log_exp _).symm
      _ ≤ Real.log U := Real.log_le_log (Real.exp_pos _) hU_exp
  have hU4 : 4 ≤ U := by
    have h1 := Real.add_one_le_exp (10000 : ℝ); linarith
  have hUpos : 0 < U := by linarith
  have hlogU_pos : 0 < Real.log U := by linarith
  have hlog2U_ge : Real.log U ≤ Real.log (2 * U) := Real.log_le_log hUpos (by linarith)
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ100 : δ ≤ 1 / 100 := by
    calc δ ≤ 8 / Real.log (2 * U) := hδ_hi
      _ ≤ 8 / 10000 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (hlogU_ge.trans hlog2U_ge)
      _ ≤ 1 / 100 := by norm_num
  have hL_pos : 0 < L := by linarith
  have hLU : L ≤ U := by linarith
  have hc : 0 < c := by linarith
  set σ : ℝ := 1 / 2 + δ
  let F : ℝ → ℂ := fun t ↦ negLogDerivZeta ((σ : ℂ) + (t : ℂ) * I) * (c : ℂ) ^ ((t : ℂ) * I) * Φ t
  have hΦc_all : ContinuousOn Φ (Set.Icc (U / 2) (3 * U)) := fun t ht ↦ (hΦd t ht).continuousAt.continuousWithinAt
  have hsub_U : Set.Icc U (2 * U) ⊆ Set.Icc (U / 2) (3 * U) := Set.Icc_subset_Icc (by linarith) (by linarith)
  have hZ_cont : Continuous (fun t : ℝ ↦ negLogDerivZeta ((σ : ℂ) + (t : ℂ) * I)) :=
    (continuous_negLogDerivZeta_line hRH hδ0 hδ100).1
  have hF_cont : ContinuousOn F (Set.Icc U (2 * U)) :=
    (hZ_cont.continuousOn.mul
      ((Complex.continuous_ofReal.mul continuous_const).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hc.ne'))).continuousOn).mul (hΦc_all.mono hsub_U)
  -- Step 1: Continuous-shift Cauchy–Schwarz
  let B : ℝ → ℝ → ℂ := fun τ x ↦ Φ (x + τ) * starRingEnd ℂ (Φ x)
  let I_LHS : ℝ → ℂ := fun τ ↦
    ((1 - |τ| / L : ℝ) : ℂ) *
      ∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)), F (x + τ) * starRingEnd ℂ (F x)
  let I_1 : ℝ → ℂ := fun τ ↦
    ((1 - |τ| / L : ℝ) : ℂ) * (c : ℂ) ^ ((τ : ℂ) * I) * M1 δ τ *
      ∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)), B τ x
  let I_2 : ℝ → ℂ := fun τ ↦
    ((1 - |τ| / L : ℝ) : ℂ) * (c : ℂ) ^ ((τ : ℂ) * I) * M2 δ τ *
      ∫ x : ℝ in (max U (U - τ))..(min (2 * U) (2 * U - τ)), powerOsc δ τ x * B τ x
  let I_err : ℝ → ℂ := fun τ ↦ I_LHS τ - I_1 τ - I_2 τ
  have hcs1 := norm_integral_sq_le_window_avg hL_pos hLU hF_cont
  have hcs2 := window_avg_norm_sq_eq hL_pos hLU hF_cont
  rw [hcs2] at hcs1
  have hcs : ‖∫ t : ℝ in U..(2 * U), F t‖ ^ 2 ≤
      ((U + L) / L) * (∫ τ : ℝ in (-L)..L, I_LHS τ).re := by
    have hcoeff : ∀ y : ℝ, ((U + L) / L ^ 2) * (L * y) = ((U + L) / L) * y := fun y ↦ by
      field_simp [hL_pos.ne']
    rw [hcoeff] at hcs1
    exact hcs1
  have hB_joint : ContinuousOn (fun p : ℝ × ℝ ↦ B p.1 p.2) (Set.Icc (-L) L ×ˢ Set.Icc U (2 * U)) := by
    have hmap : ∀ p ∈ Set.Icc (-L) L ×ˢ Set.Icc U (2 * U), p.2 + p.1 ∈ Set.Icc (U / 2) (3 * U) :=
      fun p hp ↦ ⟨by linarith [hp.1.1, hp.2.1], by linarith [hp.1.2, hp.2.2]⟩
    have hadd_p : Continuous (fun p : ℝ × ℝ ↦ p.2 + p.1) := continuous_snd.add continuous_fst
    exact (hΦc_all.comp hadd_p.continuousOn hmap).mul
      (Complex.continuous_conj.comp_continuousOn (hΦc_all.comp continuous_snd.continuousOn
        fun p hp ↦ hsub_U hp.2))
  have hP_joint : ContinuousOn (fun p : ℝ × ℝ ↦ powerOsc δ p.1 p.2) (Set.Icc (-L) L ×ˢ Set.Icc U (2 * U)) :=
    continuousOn_powerOsc_joint hUpos
  have hF_joint : ContinuousOn (fun p : ℝ × ℝ ↦ F (p.2 + p.1) * starRingEnd ℂ (F p.2))
      (Set.Icc (-L) L ×ˢ Set.Icc U (2 * U)) := by
    have hF_all : ContinuousOn F (Set.Icc (U / 2) (3 * U)) :=
      (hZ_cont.continuousOn.mul
        ((Complex.continuous_ofReal.mul continuous_const).const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr hc.ne'))).continuousOn).mul hΦc_all
    have hmap : ∀ p ∈ Set.Icc (-L) L ×ˢ Set.Icc U (2 * U), p.2 + p.1 ∈ Set.Icc (U / 2) (3 * U) :=
      fun p hp ↦ ⟨by linarith [hp.1.1, hp.2.1], by linarith [hp.1.2, hp.2.2]⟩
    have hadd_p : Continuous (fun p : ℝ × ℝ ↦ p.2 + p.1) := continuous_snd.add continuous_fst
    exact (hF_all.comp hadd_p.continuousOn hmap).mul
      (Complex.continuous_conj.comp_continuousOn (hF_all.comp continuous_snd.continuousOn
        fun p hp ↦ hsub_U hp.2))
  have hwt_c : Continuous (fun τ : ℝ ↦ ((1 - |τ| / L : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub (continuous_abs.div_const L))
  have hcp_c : Continuous (fun τ : ℝ ↦ (c : ℂ) ^ ((τ : ℂ) * I)) :=
    (Complex.continuous_ofReal.mul continuous_const).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hc.ne'))
  have hILHS_c : ContinuousOn I_LHS (Set.Icc (-L) L) :=
    hwt_c.continuousOn.mul
      (continuousOn_corr_general (H := fun τ x ↦ F (x + τ) * starRingEnd ℂ (F x)) hL_pos hLU hF_joint)
  have hILHS_int : IntervalIntegrable I_LHS volume (-L) L :=
    (hILHS_c.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have hI1_c : ContinuousOn I_1 (Set.Icc (-L) L) :=
    ((hwt_c.mul hcp_c).mul (continuous_M1 hδ0)).continuousOn.mul
      (continuousOn_corr_general (H := B) hL_pos hLU hB_joint)
  have hI1_int : IntervalIntegrable I_1 volume (-L) L :=
    (hI1_c.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have hPB_joint : ContinuousOn (fun p : ℝ × ℝ ↦ powerOsc δ p.1 p.2 * B p.1 p.2)
      (Set.Icc (-L) L ×ˢ Set.Icc U (2 * U)) := hP_joint.mul hB_joint
  have hI2_c : ContinuousOn I_2 (Set.Icc (-L) L) :=
    ((hwt_c.mul hcp_c).mul (continuous_M2 hδ0 (by linarith))).continuousOn.mul
      (continuousOn_corr_general (H := fun τ x ↦ powerOsc δ τ x * B τ x) hL_pos hLU hPB_joint)
  have hI2_int : IntervalIntegrable I_2 volume (-L) L :=
    (hI2_c.mono (by rw [Set.uIcc_of_le (by linarith)])).intervalIntegrable
  have hIerr_int : IntervalIntegrable I_err volume (-L) L := (hILHS_int.sub hI1_int).sub hI2_int
  have hsplit_int : (∫ τ : ℝ in (-L)..L, I_LHS τ) =
      (∫ τ : ℝ in (-L)..L, I_1 τ) + (∫ τ : ℝ in (-L)..L, I_2 τ) + (∫ τ : ℝ in (-L)..L, I_err τ) := by
    have hpt : ∀ τ : ℝ, I_LHS τ = I_1 τ + I_2 τ + I_err τ := fun τ ↦ by dsimp [I_err]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_add (hI1_int.add hI2_int) hIerr_int,
      intervalIntegral.integral_add hI1_int hI2_int]
  -- Step 3: Pointwise IBP bound on ‖I_err τ‖
  have hIerr_pt : ∀ τ ∈ Set.uIoc (-L) L,
      ‖I_err τ‖ ≤ (2 * ε * U) * (2 * MΦ ^ 2 + 2 * U * MΦ * MΦ') := by
    intro τ hτ
    rw [Set.uIoc_of_le (by linarith)] at hτ
    have hτabs : |τ| ≤ L := abs_le.mpr ⟨hτ.1.le, hτ.2⟩
    have hRat_x : ∀ x ∈ Set.Icc U (2 * U),
        ‖(∫ u : ℝ in (0 : ℝ)..x,
            negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + ((u + τ : ℝ) : ℂ) * I) *
            negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) - (u : ℂ) * I)) -
          (x : ℂ) * M1 δ τ - M2 δ τ * powerOscPrim δ τ x‖ ≤ ε * x := by
      intro x hxU
      have hlog_lo : Real.log U ≤ Real.log x := Real.log_le_log hUpos hxU.1
      have hlog_hi : Real.log x ≤ Real.log (2 * U) := Real.log_le_log (lt_of_lt_of_le hUpos hxU.1) hxU.2
      have hδ_lo_x : 1 / Real.log x ≤ δ :=
        (one_div_le_one_div_of_le hlogU_pos hlog_lo).trans hδ_lo
      have hδ_hi_x : δ ≤ 8 / Real.log x :=
        hδ_hi.trans (div_le_div_of_nonneg_left (by norm_num) (lt_of_lt_of_le hlogU_pos hlog_lo) hlog_hi)
      have hτx : |τ| ≤ A * Real.log x :=
        (hτabs.trans hLA).trans (mul_le_mul_of_nonneg_left hlog_lo hA.le)
      unfold powerOscPrim
      exact hRatD x (hU.trans hxU.1) δ τ hδ_lo_x hδ_hi_x hτx
    have hbd_err := dyadic_Ierr_pt_le hRH hδ0 hδ100 hUpos hL_pos hL_half hc hε hMΦ hMΦ'
      hτabs hΦd hΦ'c hΦbd hΦ'bd hRat_x
    dsimp only [I_err, I_LHS, I_1, I_2, F, B, σ]
    exact hbd_err
  -- Step 4: Combine all three bounds
  have herr_total : ((U + L) / L) * ‖∫ τ : ℝ in (-L)..L, I_err τ‖ ≤
      16 * U ^ 2 * ε * (MΦ ^ 2 + U * MΦ * MΦ') := by
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const hIerr_pt
    rw [show L - -L = 2 * L by ring, abs_of_pos (by positivity)] at hni
    have hUL : U + L ≤ 2 * U := by linarith
    calc ((U + L) / L) * ‖∫ τ : ℝ in (-L)..L, I_err τ‖
        ≤ ((U + L) / L) * ((2 * ε * U) * (2 * MΦ ^ 2 + 2 * U * MΦ * MΦ') * (2 * L)) :=
          mul_le_mul_of_nonneg_left hni (by positivity)
      _ = (U + L) * (8 * ε * U * (MΦ ^ 2 + U * MΦ * MΦ')) := by field_simp [hL_pos.ne']; ring
      _ ≤ (2 * U) * (8 * ε * U * (MΦ ^ 2 + U * MΦ * MΦ')) :=
          mul_le_mul_of_nonneg_right hUL (by positivity)
      _ = 16 * U ^ 2 * ε * (MΦ ^ 2 + U * MΦ * MΦ') := by ring
  have hm1_bd := hM1 hδ0 (by linarith : δ ≤ 1 / 2) hL1 hLU hc16 h2Lc4 hMΦ hMΦ'
    (fun t ht ↦ hΦd t (hsub_U ht)) (hΦ'c.mono hsub_U)
    (fun t ht ↦ hΦbd t (hsub_U ht)) (fun t ht ↦ hΦ'bd t (hsub_U ht))
  have hm2_bd := hM2 hδ0 hδ100 hU4 hL1 hL_half hc hMΦ hMΦ' hΦd hΦ'c hΦbd hΦ'bd
  have hre_split : (∫ τ : ℝ in (-L)..L, I_LHS τ).re ≤
      (∫ τ : ℝ in (-L)..L, I_1 τ).re + ‖∫ τ : ℝ in (-L)..L, I_2 τ‖ + ‖∫ τ : ℝ in (-L)..L, I_err τ‖ := by
    rw [hsplit_int, Complex.add_re, Complex.add_re]
    exact add_le_add (add_le_add le_rfl (Complex.re_le_norm _)) (Complex.re_le_norm _)
  have hmul := mul_le_mul_of_nonneg_left hre_split (by positivity : 0 ≤ (U + L) / L)
  rw [mul_add, mul_add] at hmul
  have hle1 : C1 ≤ C := le_max_left _ _
  have hle2 : C2 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hle3 : (16 : ℝ) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hlog2c_nn : 0 ≤ Real.log (2 * c) := Real.log_nonneg (by linarith)
  have ht1_nn : 0 ≤ U ^ 2 * (Real.log (2 * c) / L + 1 / (δ ^ 2 * L ^ 2)) * (MΦ + L * MΦ') ^ 2 := by positivity
  have ht2_nn : 0 ≤ U ^ 2 * (1 / (δ * L) + L ^ (-(3 / 4 : ℝ))) * (MΦ ^ 2 + U * MΦ * MΦ') := by positivity
  have ht3_nn : 0 ≤ U ^ 2 * ε * (MΦ ^ 2 + U * MΦ * MΦ') := by positivity
  have hterm_comb : ((U + L) / L) * (∫ τ : ℝ in (-L)..L, I_1 τ).re +
      ((U + L) / L) * ‖∫ τ : ℝ in (-L)..L, I_2 τ‖ +
      ((U + L) / L) * ‖∫ τ : ℝ in (-L)..L, I_err τ‖ ≤
      C1 * (U ^ 2 * (Real.log (2 * c) / L + 1 / (δ ^ 2 * L ^ 2)) * (MΦ + L * MΦ') ^ 2) +
      C2 * (U ^ 2 * (1 / (δ * L) + L ^ (-(3 / 4 : ℝ))) * (MΦ ^ 2 + U * MΦ * MΦ')) +
      16 * (U ^ 2 * ε * (MΦ ^ 2 + U * MΦ * MΦ')) := by
    have hm1' : ((U + L) / L) * (∫ τ : ℝ in (-L)..L, I_1 τ).re ≤
        C1 * (U ^ 2 * (Real.log (2 * c) / L + 1 / (δ ^ 2 * L ^ 2)) * (MΦ + L * MΦ') ^ 2) :=
      hm1_bd.trans_eq (by ring)
    have hm2' : ((U + L) / L) * ‖∫ τ : ℝ in (-L)..L, I_2 τ‖ ≤
        C2 * (U ^ 2 * (1 / (δ * L) + L ^ (-(3 / 4 : ℝ))) * (MΦ ^ 2 + U * MΦ * MΦ')) :=
      hm2_bd.trans_eq (by ring)
    have herr' : ((U + L) / L) * ‖∫ τ : ℝ in (-L)..L, I_err τ‖ ≤
        16 * (U ^ 2 * ε * (MΦ ^ 2 + U * MΦ * MΦ')) :=
      herr_total.trans_eq (by ring)
    exact add_le_add (add_le_add hm1' hm2') herr'
  calc ‖∫ t : ℝ in U..(2 * U), F t‖ ^ 2
      ≤ ((U + L) / L) * (∫ τ : ℝ in (-L)..L, I_LHS τ).re := hcs
    _ ≤ ((U + L) / L) * (∫ τ : ℝ in (-L)..L, I_1 τ).re +
        ((U + L) / L) * ‖∫ τ : ℝ in (-L)..L, I_2 τ‖ +
        ((U + L) / L) * ‖∫ τ : ℝ in (-L)..L, I_err τ‖ := hmul
    _ ≤ C1 * (U ^ 2 * (Real.log (2 * c) / L + 1 / (δ ^ 2 * L ^ 2)) * (MΦ + L * MΦ') ^ 2) +
        C2 * (U ^ 2 * (1 / (δ * L) + L ^ (-(3 / 4 : ℝ))) * (MΦ ^ 2 + U * MΦ * MΦ')) +
        16 * (U ^ 2 * ε * (MΦ ^ 2 + U * MΦ * MΦ')) := hterm_comb
    _ ≤ C * (U ^ 2 * (Real.log (2 * c) / L + 1 / (δ ^ 2 * L ^ 2)) * (MΦ + L * MΦ') ^ 2) +
        C * (U ^ 2 * (1 / (δ * L) + L ^ (-(3 / 4 : ℝ))) * (MΦ ^ 2 + U * MΦ * MΦ')) +
        C * (U ^ 2 * ε * (MΦ ^ 2 + U * MΦ * MΦ')) :=
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hle1 ht1_nn)
          (mul_le_mul_of_nonneg_right hle2 ht2_nn)) (mul_le_mul_of_nonneg_right hle3 ht3_nn))
    _ = C * U ^ 2 *
          ((Real.log (2 * c) / L + 1 / (δ ^ 2 * L ^ 2)) * (MΦ + L * MΦ') ^ 2 +
           (1 / (δ * L) + L ^ (-(3 / 4 : ℝ)) + ε) * (MΦ ^ 2 + U * MΦ * MΦ')) := by ring

end GouQualitativeRatiosSquareIntervals
