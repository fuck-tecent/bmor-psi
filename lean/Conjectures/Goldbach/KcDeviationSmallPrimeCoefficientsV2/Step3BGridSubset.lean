import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.Step3BElementary
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.Step3MajorGlobal
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.Step3HighGrid
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.TranslatedGrid
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.EnergySharp
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.ShiftCorrCore
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.ShiftCorrStrips

/-!
# Step 3B-2: Grid Comparison Assembly (`step3_trapezoid_comparison_l2`)

Combines:
- `Step3BElementary` (`P_sum_to_fourier_err`, `P_sum_pointwise_le`, `diag_f_sum_le`,
  `abs_S_Bk_sub_Btot_Sq_le`, `sum_Icc_singular_sq_mul_sigmaZ_le`),
- `Step3MajorGlobal` (`arcModel_eq_Jlow_add_Jhigh`, `Jlow_sub_Jglobal_l2_le`,
  `Jglobal_conv_trapKernel`, `Jglobal_sq_fourier_coeff_err`, `Jglobal_wheel_fourier_coeff_err`),
- `Step3HighGrid` (`Jhigh_translated_grid_l2`),
- `TranslatedGrid` (`translated_grid_l2`),
- `EnergySharp` (`mangoldt_series_energy_sharp`, `arcModel_energy_sharp`,
  `conv_l2_norm_sq_le`, `sobolev_grid_conv_bound`, `integral_mul_sq_le`),
to prove the full Step 3 trapezoid-weighted `L^2` comparison theorem `step3_trapezoid_comparison_l2`.
-/

namespace KcDeviationSpcV2

open scoped BigOperators
open Finset Complex Real MeasureTheory ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle AddCircle KcDeviation KcDev.SingularWheel

noncomputable section

/-! ### 1. Elementary Helpers: Log/Power Bound, Boundedness, and `L^2` Energies -/

lemma continuous_finset_sum_circle {ι : Type*} (s : Finset ι)
    {f : ι → AddCircle (1 : ℝ) → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_circle {ι : Type*} (s : Finset ι)
    (f : ι → AddCircle (1 : ℝ) → ℂ) (hf : ∀ i ∈ s, Integrable (f i) haarAddCircle) :
    Integrable (fun x : AddCircle (1 : ℝ) => ∑ i ∈ s, f i x) haarAddCircle := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun x : AddCircle (1 : ℝ) => ∑ i ∈ insert a s, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x := by ext x; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_circle {ι : Type*} (s : Finset ι)
    (f : ι → AddCircle (1 : ℝ) → ℂ) (hf : ∀ i ∈ s, Integrable (f i) haarAddCircle) :
    ∫ x : AddCircle (1 : ℝ), (∑ i ∈ s, f i x) ∂haarAddCircle =
      ∑ i ∈ s, ∫ x : AddCircle (1 : ℝ), f i x ∂haarAddCircle := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun x : AddCircle (1 : ℝ) => ∑ i ∈ insert a s, f i x) =
        fun x => f a x + ∑ i ∈ s, f i x := by ext x; exact Finset.sum_insert ha
    have hs_int := integrable_finset_sum_circle s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [hsum, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s)) hs_int,
      Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

lemma log_le_rpow_div {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Real.log x ≤ x ^ c / c := by
  have h1 : c * Real.log x = Real.log (x ^ c) := (Real.log_rpow hx c).symm
  have h2 : Real.log (x ^ c) ≤ x ^ c - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx c)
  rw [le_div_iff₀ hc]
  linarith

private lemma exists_bound_of_continuous_circle {f : AddCircle (1 : ℝ) → ℂ} (hf : Continuous f) :
    ∃ M : ℝ, ∀ x : AddCircle (1 : ℝ), ‖f x‖ ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun x => hC x (Set.mem_univ x)⟩

private lemma arcModel_norm_le {H : ℝ} (hH : 3 ≤ H) (x : AddCircle (1 : ℝ)) :
    ‖arcModel H (arcQ H) (arcQ H) (majorProfile H) x‖ ≤ H := by
  have hH0 : 0 < H := by linarith
  have hQ0 : (0 : ℝ) ≤ (arcQ H : ℝ) := Nat.cast_nonneg _
  have hsmall := two_mul_arcQ_sq_lt hH
  by_cases hmem : ∃ i ∈ majorArcIndices (arcQ H), |arcCoordinate i x| ≤ arcWidth H (arcQ H) i.1
  · obtain ⟨i, hi, hm⟩ := hmem
    rw [arcModel_eq_of_mem (majorProfile H) hH0 hQ0 hsmall x hi hm]
    unfold majorProfile
    rw [norm_div, norm_div]
    have hμ : ‖((moebius i.1 : ℤ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast (by
        have h1 := abs_moebius_le_one (n := i.1)
        exact h1 : |moebius i.1| ≤ 1)
    have hφ1 : (1 : ℝ) ≤ (i.1.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (mem_majorArcIndices.mp hi).1
    have hφnorm : ‖((i.1.totient : ℕ) : ℂ)‖ = (i.1.totient : ℝ) := by
      rw [Complex.norm_natCast]
    have hcoeff : ‖((moebius i.1 : ℤ) : ℂ)‖ / ‖((i.1.totient : ℕ) : ℂ)‖ ≤ 1 := by
      rw [hφnorm]
      exact (div_le_one (by linarith)).mpr (hμ.trans hφ1)
    have hre : H⁻¹ ≤ ‖((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I‖ := by
      have h1 := Complex.abs_re_le_norm (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I)
      have hr : (((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I).re = H⁻¹ := by
        simp [Complex.mul_re]
      rw [hr, abs_of_pos (inv_pos.mpr hH0)] at h1
      exact h1
    have hden_pos : 0 < ‖((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I‖ :=
      lt_of_lt_of_le (inv_pos.mpr hH0) hre
    have hinv : 1 / ‖((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I‖ ≤ H := by
      rw [div_le_iff₀ hden_pos]
      calc (1 : ℝ) = H * H⁻¹ := by field_simp [hH0.ne']
        _ ≤ H * ‖((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I‖ :=
          mul_le_mul_of_nonneg_left hre hH0.le
    calc (‖((moebius i.1 : ℤ) : ℂ)‖ / ‖((i.1.totient : ℕ) : ℂ)‖) /
          ‖((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I‖
        ≤ 1 / ‖((H⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (arcCoordinate i x : ℂ) * Complex.I‖ :=
          div_le_div_of_nonneg_right hcoeff hden_pos.le
      _ ≤ H := hinv
  · push Not at hmem
    unfold arcModel
    rw [Finset.sum_eq_zero fun i hi => by unfold arcTerm; rw [ite_eq_right (not_le.mpr (hmem i hi))]]
    rw [norm_zero]; exact hH0.le

private lemma Jlow_norm_le_arcModel {H : ℝ} (hH : 3 ≤ H) {Q0 : ℕ} (hQ0 : Q0 ≤ arcQ H)
    (x : AddCircle (1 : ℝ)) :
    ‖Jlow H Q0 x‖ ≤ ‖arcModel H (arcQ H) (arcQ H) (majorProfile H) x‖ := by
  have hH0 : 0 < H := by linarith
  have hQ_nn : (0 : ℝ) ≤ (arcQ H : ℝ) := Nat.cast_nonneg _
  have hsmall := two_mul_arcQ_sq_lt hH
  by_cases hex : ∃ i ∈ majorArcIndices Q0, |arcCoordinate i x| ≤ arcWidth H (arcQ H) i.1
  · obtain ⟨i, hi, hwi⟩ := hex
    have hiQ : i ∈ majorArcIndices (arcQ H) := by
      obtain ⟨h1, h2, h3, h4⟩ := mem_majorArcIndices.mp hi
      exact mem_majorArcIndices.mpr ⟨h1, h2.trans hQ0, h3, h4⟩
    have hother_lo : ∀ j ∈ majorArcIndices Q0, j ≠ i →
        arcTerm H (arcQ H) (majorProfile H) j x = 0 := fun j hj hne => by
      have hjQ : j ∈ majorArcIndices (arcQ H) := by
        obtain ⟨h1, h2, h3, h4⟩ := mem_majorArcIndices.mp hj
        exact mem_majorArcIndices.mpr ⟨h1, h2.trans hQ0, h3, h4⟩
      have hnot : ¬ |arcCoordinate j x| ≤ arcWidth H (arcQ H) j.1 := fun hwj =>
        hne (unique_arc_of_equal_lifts hH0 hQ_nn hsmall hjQ hiQ hwj hwi
          ((lift_arcCoordinate j x).trans (lift_arcCoordinate i x).symm))
      unfold arcTerm; exact ite_eq_right hnot
    have hJlow_eq : Jlow H Q0 x = arcTerm H (arcQ H) (majorProfile H) i x := by
      unfold Jlow
      exact Finset.sum_eq_single_of_mem i hi hother_lo
    have harc_eq : arcModel H (arcQ H) (arcQ H) (majorProfile H) x =
        arcTerm H (arcQ H) (majorProfile H) i x := by
      rw [arcModel_eq_of_mem (majorProfile H) hH0 hQ_nn hsmall x hiQ hwi]
      unfold arcTerm; exact (ite_eq_left hwi).symm
    rw [hJlow_eq, harc_eq]
  · push Not at hex
    have hzero : Jlow H Q0 x = 0 := by
      unfold Jlow
      exact Finset.sum_eq_zero fun i hi => by
        unfold arcTerm; exact ite_eq_right (not_le.mpr (hex i hi))
    rw [hzero, norm_zero]
    exact norm_nonneg _

private lemma continuous_Jglobal {H : ℝ} (hH : 0 < H) (Q0 : ℕ) :
    Continuous (Jglobal H Q0) := by
  unfold Jglobal
  exact continuous_finset_sum_circle _ fun i _ => continuous_const.mul
    ((series_continuous (G0_summable hH)).comp (continuous_id.sub continuous_const))

private lemma WPhi_l2_le {z B a1 b1 L : ℕ} {h : ℝ} (hz : 2 ≤ z) (hB : 0 < B)
    (hh : 1 ≤ h) (hb1 : (b1 : ℝ) ≤ h) (hVb_le : (VMod z B : ℝ) ≤ h) :
    let WPhi : AddCircle (1 : ℝ) → ℂ := fun x =>
      ∑ p ∈ Finset.Ioc a1 b1, ((trapWeight a1 b1 L p * wheelWeight z B p : ℝ) : ℂ) * fourier (p : ℤ) x
    ∫ x : AddCircle (1 : ℝ), ‖WPhi x‖ ^ 2 ∂haarAddCircle ≤
      2 * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * h * (z : ℝ) := by
  intro WPhi
  have hparseval : ∫ x : AddCircle (1 : ℝ), ‖WPhi x‖ ^ 2 ∂haarAddCircle =
      ∑ p ∈ Finset.Ioc a1 b1, (trapWeight a1 b1 L p * wheelWeight z B p) ^ 2 := by
    have hc := trig_poly_sq_fourier_coeff (fun p => trapWeight a1 b1 L p * wheelWeight z B p) a1 b1 0
    have h0 : ∀ x : AddCircle (1 : ℝ), fourier (-(0 : ℤ)) x = 1 := fun x => by simp
    simp only [Nat.cast_zero, h0, mul_one, add_zero] at hc
    have hW_int : Integrable (fun x : AddCircle (1 : ℝ) => ‖WPhi x‖ ^ 2) haarAddCircle :=
      ((continuous_finset_sum_circle (f := fun p x => ((trapWeight a1 b1 L p * wheelWeight z B p : ℝ) : ℂ) * fourier (p : ℤ) x) _
        (fun p _ => continuous_const.mul (fourier (p : ℤ)).continuous)).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcomm : ((∫ x : AddCircle (1 : ℝ), ‖WPhi x‖ ^ 2 ∂haarAddCircle : ℝ) : ℂ) =
        ∫ x : AddCircle (1 : ℝ), ((‖WPhi x‖ ^ 2 : ℝ) : ℂ) ∂haarAddCircle :=
      (Complex.ofRealCLM.integral_comp_comm hW_int).symm
    have hreal := Complex.ofReal_injective (hcomm.trans hc)
    rw [hreal]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [ite_eq_left (Finset.mem_Ioc.mp hp).2, sq]
  rw [hparseval]
  set Vb := VMod z B
  have hVb_pos : 0 < Vb := VMod_pos z B
  have hVbR : (0 : ℝ) < (Vb : ℝ) := by exact_mod_cast hVb_pos
  have hVbtot : (0 : ℝ) < (Vb.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hVb_pos
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hBtot : (0 : ℝ) < (B.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hB
  have hpt (p : ℕ) : (trapWeight a1 b1 L p * wheelWeight z B p) ^ 2 ≤
      if Nat.Coprime p Vb then (wheelCoeff z B) ^ 2 else 0 := by
    unfold wheelWeight
    dsimp only [Vb]
    split_ifs with hcop
    · rw [mul_pow]
      have ht2 : (trapWeight a1 b1 L p) ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (trapWeight_nonneg a1 b1 L p) (trapWeight_le_one a1 b1 L p) 2
      exact (mul_le_mul_of_nonneg_right ht2 (sq_nonneg _)).trans (by rw [one_mul])
    · rw [mul_zero, zero_pow two_ne_zero]
  have hsub : (Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p Vb) ⊆
      (Finset.Ioc 0 (0 + b1)).filter (fun p => Nat.Coprime p Vb) := by
    intro p hp
    obtain ⟨hpI, hcop⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpa, hpb⟩ := Finset.mem_Ioc.mp hpI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hcop⟩
  have hcard_nat : ((Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p Vb)).card ≤
      (b1 / Vb + 1) * Vb.totient :=
    (Finset.card_le_card hsub).trans (card_Ioc_coprime_le_blocks hVb_pos)
  have hcard : (((Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p Vb)).card : ℝ) ≤
      (h / (Vb : ℝ) + 1) * (Vb.totient : ℝ) := by
    have h1 : (((Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p Vb)).card : ℝ) ≤
        ((b1 / Vb : ℕ) + 1 : ℝ) * (Vb.totient : ℝ) := by exact_mod_cast hcard_nat
    have hdiv : ((b1 / Vb : ℕ) : ℝ) ≤ h / (Vb : ℝ) := by
      rw [le_div_iff₀ hVbR]
      have hnat : (b1 / Vb) * Vb ≤ b1 := Nat.div_mul_le_self b1 Vb
      exact (by exact_mod_cast hnat : ((b1 / Vb : ℕ) : ℝ) * (Vb : ℝ) ≤ (b1 : ℝ)).trans hb1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) hVbtot.le)
  have hrat : (Vb : ℝ) / (Vb.totient : ℝ) ≤ (z : ℝ) := VMod_div_totient_le hz
  calc ∑ p ∈ Finset.Ioc a1 b1, (trapWeight a1 b1 L p * wheelWeight z B p) ^ 2
      ≤ ∑ p ∈ Finset.Ioc a1 b1, if Nat.Coprime p Vb then (wheelCoeff z B) ^ 2 else 0 :=
        Finset.sum_le_sum fun p _ => hpt p
    _ = (((Finset.Ioc a1 b1).filter (fun p => Nat.Coprime p Vb)).card : ℝ) * (wheelCoeff z B) ^ 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((h / (Vb : ℝ) + 1) * (Vb.totient : ℝ)) * (wheelCoeff z B) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (h + (Vb : ℝ)) * ((Vb : ℝ) / (Vb.totient : ℝ)) := by
        unfold wheelCoeff
        have hVbR' : (VMod z B : ℝ) ≠ 0 := hVbR.ne'
        have hVbtot' : ((VMod z B).totient : ℝ) ≠ 0 := hVbtot.ne'
        dsimp only [Vb]
        field_simp [hBR.ne', hBtot.ne', hVbR', hVbtot']
    _ ≤ ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (2 * h) * (z : ℝ) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)) hrat
          (by positivity) (by positivity)
    _ = 2 * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * h * (z : ℝ) := by ring

/-! ### 2. Combined Energy Integral and Fourier Subset Comparison -/

private lemma L2_energy_combo_le {C_J : ℝ} (hCJ : 0 < C_J)
    (harcE : ∀ (H : ℝ), 3 ≤ H →
      ∫ x : AddCircle (1 : ℝ), ‖arcModel H (arcQ H) (arcQ H) (majorProfile H) x‖ ^ 2 ∂haarAddCircle ≤
        C_J * H * Real.log (3 * H))
    {z B Q0 a1 b1 L : ℕ} {h Lam : ℝ}
    (hz : 2 ≤ z) (hB : 0 < B) (hh : 9 ≤ h)
    (hQ0_pos : 1 ≤ Q0) (hQ0_le : Q0 ≤ arcQ (2 * h))
    (hQ0_rpow : (Q0 : ℝ) ≤ (2 * h) ^ (1 / 16 : ℝ))
    (hVb_le : (VMod z B : ℝ) ≤ h)
    (hb1 : (b1 : ℝ) ≤ h)
    (hz_le : (z : ℝ) ≤ Lam) (hLam_ge : 1 ≤ Lam)
    (hK1 : ∫ θ : AddCircle (1 : ℝ), ‖trapKernel (2 * h) a1 b1 L θ‖ ∂haarAddCircle ≤ 25 * Lam) :
    let H := 2 * h
    let FPhi : AddCircle (1 : ℝ) → ℂ := fun x =>
      ∫ θ : AddCircle (1 : ℝ), positiveFrequencySeries (mangoldtWeight H) (x - θ) * trapKernel H a1 b1 L θ ∂haarAddCircle
    let JgPhi : AddCircle (1 : ℝ) → ℂ := fun x =>
      ∫ θ : AddCircle (1 : ℝ), Jglobal H Q0 (x - θ) * trapKernel H a1 b1 L θ ∂haarAddCircle
    let WPhi : AddCircle (1 : ℝ) → ℂ := fun x =>
      ∑ p ∈ Finset.Ioc a1 b1, ((trapWeight a1 b1 L p * wheelWeight z B p : ℝ) : ℂ) * fourier (p : ℤ) x
    ∫ x : AddCircle (1 : ℝ), (‖FPhi x‖ + ‖JgPhi x‖ + 2 * ‖WPhi x‖) ^ 2 ∂haarAddCircle ≤
      (1875 * (400 + 2 * C_J + 1000008) + 12) *
        ((B : ℝ) / (B.totient : ℝ)) ^ 2 * Lam ^ 2 * H * Real.log (3 * H) := by
  intro H FPhi JgPhi WPhi
  have hH3 : 3 ≤ H := by dsimp only [H]; linarith
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  have hlog3H_ge1 : 1 ≤ Real.log (3 * H) := by
    have h9 : Real.exp 1 ≤ 3 * H := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h9; rwa [Real.log_exp] at this
  have hBrat_ge1 : (1 : ℝ) ≤ (B : ℝ) / (B.totient : ℝ) :=
    (one_le_div (by exact_mod_cast Nat.totient_pos.mpr hB)).mpr (by exact_mod_cast Nat.totient_le B)
  have hFPhi_cont : Continuous FPhi := by
    have hEq : FPhi = fun x : AddCircle (1 : ℝ) =>
        ∑ p ∈ Finset.Ioc a1 b1, ((vonMangoldt p * trapWeight a1 b1 L p : ℝ) : ℂ) * fourier (p : ℤ) x :=
      funext (conv_mangoldt_trapKernel hH1 a1 b1 L)
    rw [hEq]
    exact continuous_finset_sum_circle _ fun p _ => continuous_const.mul (fourier (p : ℤ)).continuous
  have hJgPhi_cont : Continuous JgPhi := by
    have hEq : JgPhi = fun x : AddCircle (1 : ℝ) =>
        ∑ p ∈ Finset.Ioc a1 b1, ((trapWeight a1 b1 L p : ℝ) : ℂ) * cQ0 Q0 p * fourier (p : ℤ) x :=
      funext (Jglobal_conv_trapKernel hH1 Q0 a1 b1 L)
    rw [hEq]
    exact continuous_finset_sum_circle _ fun p _ => continuous_const.mul (fourier (p : ℤ)).continuous
  have hWPhi_cont : Continuous WPhi :=
    continuous_finset_sum_circle _ fun p _ => continuous_const.mul (fourier (p : ℤ)).continuous
  have hint_F : Integrable (fun x : AddCircle (1 : ℝ) => ‖FPhi x‖ ^ 2) haarAddCircle :=
    (hFPhi_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_J : Integrable (fun x : AddCircle (1 : ℝ) => ‖JgPhi x‖ ^ 2) haarAddCircle :=
    (hJgPhi_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_W : Integrable (fun x : AddCircle (1 : ℝ) => ‖WPhi x‖ ^ 2) haarAddCircle :=
    (hWPhi_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_lhs : Integrable (fun x : AddCircle (1 : ℝ) => (‖FPhi x‖ + ‖JgPhi x‖ + 2 * ‖WPhi x‖) ^ 2) haarAddCircle :=
    (((hFPhi_cont.norm.add hJgPhi_cont.norm).add (continuous_const.mul hWPhi_cont.norm)).pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hK_cont : Continuous (trapKernel H a1 b1 L) := continuous_trapKernel H a1 b1 L
  obtain ⟨MK, hMK⟩ := exists_bound_of_continuous_circle hK_cont
  have hK1_nn : 0 ≤ ∫ θ : AddCircle (1 : ℝ), ‖trapKernel H a1 b1 L θ‖ ∂haarAddCircle :=
    MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  have hK1_sq : (∫ θ : AddCircle (1 : ℝ), ‖trapKernel H a1 b1 L θ‖ ∂haarAddCircle) ^ 2 ≤ 625 * Lam ^ 2 := by
    have hsq := pow_le_pow_left₀ hK1_nn hK1 2
    linarith [show (25 * Lam) ^ 2 = 625 * Lam ^ 2 by ring]
  -- (1) FPhi L2 bound
  have hF_l2 : ∫ x : AddCircle (1 : ℝ), ‖FPhi x‖ ^ 2 ∂haarAddCircle ≤
      625 * Lam ^ 2 * (400 * H * Real.log (3 * H)) := by
    have hF_cont : Continuous (positiveFrequencySeries (mangoldtWeight H)) :=
      series_continuous (mangoldtWeight_summable hH1)
    obtain ⟨MF, hMF⟩ := exists_bound_of_continuous_circle hF_cont
    have hconv := conv_l2_norm_sq_le hF_cont.measurable hK_cont.measurable hMF hMK
    have hm := mangoldt_series_energy_sharp hH3
    have hm_nn : 0 ≤ ∫ x : AddCircle (1 : ℝ), ‖positiveFrequencySeries (mangoldtWeight H) x‖ ^ 2 ∂haarAddCircle :=
      MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    exact hconv.trans (mul_le_mul hK1_sq hm hm_nn (by positivity))
  -- (2) JgPhi L2 bound
  have hJg_l2 : ∫ x : AddCircle (1 : ℝ), ‖JgPhi x‖ ^ 2 ∂haarAddCircle ≤
      625 * Lam ^ 2 * ((2 * C_J + 1000008) * H * Real.log (3 * H)) := by
    have hJg_cont : Continuous (Jglobal H Q0) := continuous_Jglobal hH0 Q0
    obtain ⟨MJ, hMJ⟩ := exists_bound_of_continuous_circle hJg_cont
    have hconv := conv_l2_norm_sq_le hJg_cont.measurable hK_cont.measurable hMJ hMK
    -- Bound ∫ ‖Jglobal‖^2 via 2 ∫ ‖Jlow‖^2 + 2 ∫ ‖Jlow - Jglobal‖^2
    have hJlow_meas : Measurable (Jlow H Q0) := by
      unfold Jlow; exact measurable_arcModel_majorProfile hH0 (arcQ H) Q0
    have harc_meas : Measurable (arcModel H (arcQ H) (arcQ H) (majorProfile H)) :=
      measurable_arcModel_majorProfile hH0 (arcQ H) (arcQ H)
    have hint_Jlow : Integrable (fun x : AddCircle (1 : ℝ) => ‖Jlow H Q0 x‖ ^ 2) haarAddCircle :=
      (integrable_const (H ^ 2)).mono' (hJlow_meas.norm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) ((Jlow_norm_le_arcModel hH3 hQ0_le x).trans (arcModel_norm_le hH3 x)) 2)
    have hint_arc : Integrable (fun x : AddCircle (1 : ℝ) => ‖arcModel H (arcQ H) (arcQ H) (majorProfile H) x‖ ^ 2) haarAddCircle :=
      (integrable_const (H ^ 2)).mono' (harc_meas.norm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (arcModel_norm_le hH3 x) 2)
    have hint_diff : Integrable (fun x : AddCircle (1 : ℝ) => ‖Jlow H Q0 x - Jglobal H Q0 x‖ ^ 2) haarAddCircle :=
      (integrable_const ((H + MJ) ^ 2)).mono' ((hJlow_meas.sub hJg_cont.measurable).norm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 : ‖Jlow H Q0 x - Jglobal H Q0 x‖ ≤ H + MJ := by
            calc ‖Jlow H Q0 x - Jglobal H Q0 x‖ ≤ ‖Jlow H Q0 x‖ + ‖Jglobal H Q0 x‖ := norm_sub_le _ _
              _ ≤ H + MJ := add_le_add ((Jlow_norm_le_arcModel hH3 hQ0_le x).trans (arcModel_norm_le hH3 x)) (hMJ x)
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2)
    have hint_Jg : Integrable (fun x : AddCircle (1 : ℝ) => ‖Jglobal H Q0 x‖ ^ 2) haarAddCircle :=
      (hJg_cont.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hpt_Jg (x : AddCircle (1 : ℝ)) :
        ‖Jglobal H Q0 x‖ ^ 2 ≤ 2 * ‖Jlow H Q0 x‖ ^ 2 + 2 * ‖Jlow H Q0 x - Jglobal H Q0 x‖ ^ 2 := by
      have h1 : ‖Jglobal H Q0 x‖ ≤ ‖Jlow H Q0 x‖ + ‖Jlow H Q0 x - Jglobal H Q0 x‖ := by
        have hEq : Jglobal H Q0 x = Jlow H Q0 x - (Jlow H Q0 x - Jglobal H Q0 x) := by ring
        conv_lhs => rw [hEq]
        exact norm_sub_le _ _
      nlinarith [norm_nonneg (Jglobal H Q0 x), norm_nonneg (Jlow H Q0 x),
        norm_nonneg (Jlow H Q0 x - Jglobal H Q0 x), sq_nonneg (‖Jlow H Q0 x‖ - ‖Jlow H Q0 x - Jglobal H Q0 x‖)]
    have hJlow_le_arc : ∫ x : AddCircle (1 : ℝ), ‖Jlow H Q0 x‖ ^ 2 ∂haarAddCircle ≤ C_J * H * Real.log (3 * H) := by
      calc ∫ x : AddCircle (1 : ℝ), ‖Jlow H Q0 x‖ ^ 2 ∂haarAddCircle
          ≤ ∫ x : AddCircle (1 : ℝ), ‖arcModel H (arcQ H) (arcQ H) (majorProfile H) x‖ ^ 2 ∂haarAddCircle :=
            MeasureTheory.integral_mono hint_Jlow hint_arc fun x =>
              pow_le_pow_left₀ (norm_nonneg _) (Jlow_norm_le_arcModel hH3 hQ0_le x) 2
        _ ≤ C_J * H * Real.log (3 * H) := harcE H hH3
    have hdiff_le : ∫ x : AddCircle (1 : ℝ), ‖Jlow H Q0 x - Jglobal H Q0 x‖ ^ 2 ∂haarAddCircle ≤
        500004 * H * Real.log (3 * H) := by
      have h1 := Jlow_sub_Jglobal_l2_le hH3 hQ0_pos hQ0_le
      have hQ3 : (Q0 : ℝ) ^ 3 * Real.sqrt H ≤ H := by
        have hq3 : (Q0 : ℝ) ^ 3 ≤ H ^ (3 / 16 : ℝ) := by
          calc (Q0 : ℝ) ^ 3 ≤ (H ^ (1 / 16 : ℝ)) ^ (3 : ℕ) :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) hQ0_rpow 3
            _ = H ^ (3 / 16 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le]; norm_num
        calc (Q0 : ℝ) ^ 3 * Real.sqrt H ≤ H ^ (3 / 16 : ℝ) * H ^ (1 / 2 : ℝ) := by
              rw [Real.sqrt_eq_rpow]; exact mul_le_mul_of_nonneg_right hq3 (Real.rpow_nonneg hH0.le _)
          _ = H ^ (11 / 16 : ℝ) := by rw [← Real.rpow_add hH0]; norm_num
          _ ≤ H ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
          _ = H := Real.rpow_one H
      have hH_le : H ≤ H * Real.log (3 * H) := by nlinarith
      calc ∫ x : AddCircle (1 : ℝ), ‖Jlow H Q0 x - Jglobal H Q0 x‖ ^ 2 ∂haarAddCircle
          ≤ 500004 * ((Q0 : ℝ) ^ 3 * Real.sqrt H) := by linarith
        _ ≤ 500004 * H := mul_le_mul_of_nonneg_left hQ3 (by norm_num)
        _ ≤ 500004 * (H * Real.log (3 * H)) := mul_le_mul_of_nonneg_left hH_le (by norm_num)
        _ = 500004 * H * Real.log (3 * H) := by ring
    have hJg_raw : ∫ x : AddCircle (1 : ℝ), ‖Jglobal H Q0 x‖ ^ 2 ∂haarAddCircle ≤
        (2 * C_J + 1000008) * H * Real.log (3 * H) := by
      have hm := MeasureTheory.integral_mono hint_Jg ((hint_Jlow.const_mul 2).add (hint_diff.const_mul 2)) hpt_Jg
      dsimp only [Pi.add_apply] at hm
      rw [MeasureTheory.integral_add (hint_Jlow.const_mul 2) (hint_diff.const_mul 2),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hm
      linarith
    have hJg_nn : 0 ≤ ∫ x : AddCircle (1 : ℝ), ‖Jglobal H Q0 x‖ ^ 2 ∂haarAddCircle :=
      MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    exact hconv.trans (mul_le_mul hK1_sq hJg_raw hJg_nn (by positivity))
  -- (3) WPhi L2 bound
  have hW_l2 : ∫ x : AddCircle (1 : ℝ), ‖WPhi x‖ ^ 2 ∂haarAddCircle ≤
      ((B : ℝ) / (B.totient : ℝ)) ^ 2 * Lam ^ 2 * H * Real.log (3 * H) := by
    have h1 := WPhi_l2_le (a1 := a1) (b1 := b1) (L := L) hz hB (by linarith) hb1 hVb_le
    have hz_sq : (z : ℝ) ≤ Lam ^ 2 := by nlinarith
    have h2 : 2 * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * h * (z : ℝ) =
        ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (z : ℝ) * H := by dsimp only [H]; ring
    have h3 : ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (z : ℝ) * H ≤
        ((B : ℝ) / (B.totient : ℝ)) ^ 2 * Lam ^ 2 * H :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_sq (sq_nonneg _)) hH0.le
    have h4 : ((B : ℝ) / (B.totient : ℝ)) ^ 2 * Lam ^ 2 * H ≤
        ((B : ℝ) / (B.totient : ℝ)) ^ 2 * Lam ^ 2 * H * Real.log (3 * H) := by
      have : 0 ≤ ((B : ℝ) / (B.totient : ℝ)) ^ 2 * Lam ^ 2 * H := by positivity
      nlinarith
    exact h1.trans (by linarith)
  -- Combine via (a + b + 2c)^2 ≤ 3a^2 + 3b^2 + 12c^2
  have hpt (x : AddCircle (1 : ℝ)) :
      (‖FPhi x‖ + ‖JgPhi x‖ + 2 * ‖WPhi x‖) ^ 2 ≤
      3 * ‖FPhi x‖ ^ 2 + 3 * ‖JgPhi x‖ ^ 2 + 12 * ‖WPhi x‖ ^ 2 := by
    nlinarith [sq_nonneg (‖FPhi x‖ - ‖JgPhi x‖), sq_nonneg (‖FPhi x‖ - 2 * ‖WPhi x‖),
      sq_nonneg (‖JgPhi x‖ - 2 * ‖WPhi x‖)]
  have hm := MeasureTheory.integral_mono hint_lhs
    (((hint_F.const_mul 3).add (hint_J.const_mul 3)).add (hint_W.const_mul 12)) hpt
  dsimp only [Pi.add_apply] at hm
  have hint_FJ : Integrable (fun x : AddCircle (1 : ℝ) => 3 * ‖FPhi x‖ ^ 2 + 3 * ‖JgPhi x‖ ^ 2) haarAddCircle :=
    (hint_F.const_mul 3).add (hint_J.const_mul 3)
  rw [MeasureTheory.integral_add hint_FJ (hint_W.const_mul 12),
    MeasureTheory.integral_add (hint_F.const_mul 3) (hint_J.const_mul 3),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hm
  have hB2_ge1 : (1 : ℝ) ≤ ((B : ℝ) / (B.totient : ℝ)) ^ 2 := by nlinarith
  have hbase_nn : 0 ≤ Lam ^ 2 * H * Real.log (3 * H) := by positivity
  have hFJ_mul : (1875 * (400 + 2 * C_J + 1000008)) * (Lam ^ 2 * H * Real.log (3 * H)) ≤
      (1875 * (400 + 2 * C_J + 1000008)) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * Lam ^ 2 * H * Real.log (3 * H) := by
    have : 0 ≤ 1875 * (400 + 2 * C_J + 1000008) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hB2_ge1 hbase_nn]
  linarith

set_option maxHeartbeats 800000 in
/-- Subset Fourier comparison bound: for any `S ⊆ (Icc 1 (P / B)).filter Even`, bounds the summed
Fourier difference integral `‖∑ k ∈ S, I_diff(k)‖` via Cauchy-Schwarz and the translated grid bounds. -/
theorem fourier_diff_subset_le
    {C_tr C_hi C_J : ℝ} (hCtr : 0 < C_tr) (hChi : 0 < C_hi) (hCJ : 0 < C_J)
    (htr : ∀ (H : ℝ) (k : ℕ) (hg β : ℝ), 3 ≤ H → 1 ≤ k → (k : ℝ) ≤ hg → hg ≤ H →
      ∑ j ∈ Finset.range k,
        ∫ t in -(1 / hg)..(1 / hg),
          ‖circleDiscrepancy H ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
        C_tr * H * Real.sqrt ((k : ℝ) / hg) * (Real.log (3 * H)) ^ 2)
    (hhi_grid : ∀ (H : ℝ) (Q0 k : ℕ) (hg β : ℝ),
      3 ≤ H → 1 ≤ Q0 → Q0 ≤ arcQ H → 1 ≤ k →
      (k : ℝ) ≤ hg → H / 8 ≤ hg → hg ≤ H →
      ∑ j ∈ Finset.range k,
        ∫ t in -(1 / hg)..(1 / hg),
          ‖Jhigh H Q0 ((β + (j : ℝ) / (k : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
        C_hi * H * ((Real.log (3 * H)) ^ 4 * (k : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ) +
          (k : ℝ) * (Real.log (3 * H)) ^ 3 / H))
    (harcE : ∀ (H : ℝ), 3 ≤ H →
      ∫ x : AddCircle (1 : ℝ), ‖arcModel H (arcQ H) (arcQ H) (majorProfile H) x‖ ^ 2 ∂haarAddCircle ≤
        C_J * H * Real.log (3 * H))
    {z B P Q0 a1 b1 L : ℕ} {h psi0 Lam : ℝ}
    (hz : 2 ≤ z) (hB : 0 < B) (hh : 9 ≤ h)
    (hP : P = Nat.floor h) (hb1 : b1 ≤ P)
    (hpsi0_ge : Real.exp 4000 ≤ psi0)
    (hLam_def : Lam = Real.log (2 + psi0))
    (hLam_le_log : Lam ≤ Real.log (3 * h))
    (hz_le : (z : ℝ) ≤ Lam)
    (hT_ge4 : 4 ≤ h / (B : ℝ))
    (hpsi0_T : psi0 * (Real.log (3 * h)) ^ 3 ≤ Real.sqrt (h / (B : ℝ)))
    (hQ0_pos : 1 ≤ Q0) (hQ0_le : Q0 ≤ arcQ (2 * h))
    (hQ0_lo : (2 * h) ^ (1 / 16 : ℝ) / 2 ≤ (Q0 : ℝ))
    (hQ0_hi : (Q0 : ℝ) ≤ (2 * h) ^ (1 / 16 : ℝ))
    (hVb_le : (VMod z B : ℝ) ≤ h)
    (hK1 : ∫ θ : AddCircle (1 : ℝ), ‖trapKernel (2 * h) a1 b1 L θ‖ ∂haarAddCircle ≤ 25 * Lam)
    (S : Finset ℕ) (hS_sub : S ⊆ (Finset.Icc 1 (P / B)).filter Even) :
    let H := 2 * h
    let T := h / (B : ℝ)
    let FPhi : AddCircle (1 : ℝ) → ℂ := fun x =>
      ∫ θ : AddCircle (1 : ℝ), positiveFrequencySeries (mangoldtWeight H) (x - θ) * trapKernel H a1 b1 L θ ∂haarAddCircle
    let JgPhi : AddCircle (1 : ℝ) → ℂ := fun x =>
      ∫ θ : AddCircle (1 : ℝ), Jglobal H Q0 (x - θ) * trapKernel H a1 b1 L θ ∂haarAddCircle
    let WPhi : AddCircle (1 : ℝ) → ℂ := fun x =>
      ∑ p ∈ Finset.Ioc a1 b1, ((trapWeight a1 b1 L p * wheelWeight z B p : ℝ) : ℂ) * fourier (p : ℤ) x
    let g_diff : AddCircle (1 : ℝ) → ℂ := fun x =>
      (((‖FPhi x‖ ^ 2 : ℝ) : ℂ) - ((‖JgPhi x‖ ^ 2 : ℝ) : ℂ)) -
      WPhi x * starRingEnd ℂ (FPhi x - JgPhi x) -
      (FPhi x - JgPhi x) * starRingEnd ℂ (WPhi x)
    let C_I : ℝ :=
      52500 * C_tr * (16 * (8 : ℝ) ^ 8) +
      26250 * C_hi * (Real.sqrt 2 * 3 * (832 : ℝ) ^ 13 + 32 * (8 : ℝ) ^ 8) +
      937507500 * (3 * (32 : ℝ) ^ 9)
    let C_E : ℝ := 1875 * (400 + 2 * C_J + 1000008) + 12
    ‖∑ k ∈ S, ∫ x : AddCircle (1 : ℝ), g_diff x * fourier (-((B * k : ℕ) : ℤ)) x ∂haarAddCircle‖ ≤
      2 * Real.sqrt (C_I * C_E) * ((B : ℝ) / (B.totient : ℝ)) * h * T / Lam ^ 2 := by
  intro H T FPhi JgPhi WPhi g_diff C_I C_E
  have hH3 : 3 ≤ H := by dsimp only [H]; linarith
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hT_pos : 0 < T := by linarith
  have hpsi0_pos : 0 < psi0 := lt_of_lt_of_le (Real.exp_pos 4000) hpsi0_ge
  have hpsi0_ge2 : 2 ≤ psi0 := by
    have h1 : (2 : ℝ) ≤ Real.exp 4000 := by
      have := Real.add_one_le_exp (4000 : ℝ); linarith
    linarith
  have hLam_ge4000 : 4000 ≤ Lam := by
    rw [hLam_def]
    have h1 : Real.exp 4000 ≤ 2 + psi0 := by linarith
    have h2 := Real.log_le_log (Real.exp_pos 4000) h1
    rwa [Real.log_exp] at h2
  have hLam_pos : 0 < Lam := by linarith
  have hLam_ge1 : 1 ≤ Lam := by linarith
  have hlog3h_ge1 : 1 ≤ Real.log (3 * h) := by
    have h1 : Real.exp 1 ≤ 3 * h := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at h2
  have hlog3H_le : Real.log (3 * H) ≤ 2 * Real.log (3 * h) := by
    have h1 : 3 * H ≤ (3 * h) ^ 2 := by dsimp only [H]; nlinarith
    have h2 := Real.log_le_log (by linarith) h1
    rwa [Real.log_pow, Nat.cast_ofNat] at h2
  have hlog3H_ge1 : 1 ≤ Real.log (3 * H) := by
    have h1 : Real.exp 1 ≤ 3 * H := by linarith [Real.exp_one_lt_d9]
    have h2 := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at h2
  have hLam_le_log3H : Lam ≤ Real.log (3 * H) :=
    hLam_le_log.trans (Real.log_le_log (by linarith) (by dsimp only [H]; linarith))
  have hLam8_le : Lam ^ 8 ≤ 2 * (8 : ℝ) ^ 8 * psi0 := by
    rw [hLam_def]
    have h1 := log_le_rpow_div (c := 1 / 8) (x := 2 + psi0) (by norm_num) (by linarith)
    have h2 : Real.log (2 + psi0) ≤ 8 * (2 + psi0) ^ (1 / 8 : ℝ) := by linarith
    have hlog_nn : 0 ≤ Real.log (2 + psi0) := Real.log_nonneg (by linarith)
    have hpow := pow_le_pow_left₀ hlog_nn h2 8
    rw [mul_pow, ← Real.rpow_natCast ((2 + psi0) ^ (1 / 8 : ℝ)), ← Real.rpow_mul (by linarith)] at hpow
    norm_num at hpow
    linarith
  have hP_le_h : (P : ℝ) ≤ h := hP ▸ Nat.floor_le (by linarith)
  have hb1_le_h : (b1 : ℝ) ≤ h := (by exact_mod_cast hb1 : (b1 : ℝ) ≤ (P : ℝ)).trans hP_le_h
  -- Continuity of FPhi, JgPhi, WPhi, g_diff
  have hFPhi_cont : Continuous FPhi := by
    have hEq : FPhi = fun x : AddCircle (1 : ℝ) =>
        ∑ p ∈ Finset.Ioc a1 b1, ((vonMangoldt p * trapWeight a1 b1 L p : ℝ) : ℂ) * fourier (p : ℤ) x :=
      funext (conv_mangoldt_trapKernel hH1 a1 b1 L)
    rw [hEq]; exact continuous_finset_sum_circle _ fun p _ => continuous_const.mul (fourier (p : ℤ)).continuous
  have hJgPhi_cont : Continuous JgPhi := by
    have hEq : JgPhi = fun x : AddCircle (1 : ℝ) =>
        ∑ p ∈ Finset.Ioc a1 b1, ((trapWeight a1 b1 L p : ℝ) : ℂ) * cQ0 Q0 p * fourier (p : ℤ) x :=
      funext (Jglobal_conv_trapKernel hH1 Q0 a1 b1 L)
    rw [hEq]; exact continuous_finset_sum_circle _ fun p _ => continuous_const.mul (fourier (p : ℤ)).continuous
  have hWPhi_cont : Continuous WPhi :=
    continuous_finset_sum_circle _ fun p _ => continuous_const.mul (fourier (p : ℤ)).continuous
  have hg_cont : Continuous g_diff := by
    dsimp only [g_diff]
    have h1 := (Complex.continuous_ofReal.comp (hFPhi_cont.norm.pow 2)).sub
      (Complex.continuous_ofReal.comp (hJgPhi_cont.norm.pow 2))
    have h2 := hWPhi_cont.mul (Complex.continuous_conj.comp (hFPhi_cont.sub hJgPhi_cont))
    have h3 := (hFPhi_cont.sub hJgPhi_cont).mul (Complex.continuous_conj.comp hWPhi_cont)
    exact (h1.sub h2).sub h3
  -- Build B_d = S.image (B * ·) and TB(x) = ∑ n ∈ B_d, fourier (-n) x
  let B_d : Finset ℕ := S.image (fun k => B * k)
  let TB : AddCircle (1 : ℝ) → ℂ := fun x => ∑ n ∈ B_d, fourier (-(n : ℤ)) x
  have hTB_cont : Continuous TB :=
    continuous_finset_sum_circle _ fun n _ => (fourier (-(n : ℤ))).continuous
  have hTB_eq (x : AddCircle (1 : ℝ)) :
      ∑ k ∈ S, fourier (-((B * k : ℕ) : ℤ)) x = TB x := by
    dsimp only [TB, B_d]
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hB h)]
  have hsum_int :
      (∑ k ∈ S, ∫ x : AddCircle (1 : ℝ), g_diff x * fourier (-((B * k : ℕ) : ℤ)) x ∂haarAddCircle) =
      ∫ x : AddCircle (1 : ℝ), g_diff x * TB x ∂haarAddCircle := by
    rw [← integral_finset_sum_circle S (fun k x => g_diff x * fourier (-((B * k : ℕ) : ℤ)) x) fun k _ =>
      (hg_cont.mul (fourier (-((B * k : ℕ) : ℤ))).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [← Finset.mul_sum, hTB_eq]
  -- Pointwise norm bound on g_diff
  let ΔPhi : AddCircle (1 : ℝ) → ℂ := fun x => FPhi x - JgPhi x
  have hΔPhi_cont : Continuous ΔPhi := hFPhi_cont.sub hJgPhi_cont
  have hg_norm (x : AddCircle (1 : ℝ)) :
      ‖g_diff x‖ ≤ ‖ΔPhi x‖ * (‖FPhi x‖ + ‖JgPhi x‖ + 2 * ‖WPhi x‖) := by
    have halg : g_diff x =
        ΔPhi x * starRingEnd ℂ (FPhi x - WPhi x) + (JgPhi x - WPhi x) * starRingEnd ℂ (ΔPhi x) := by
      dsimp only [g_diff, ΔPhi]
      have hFsq : ((‖FPhi x‖ ^ 2 : ℝ) : ℂ) = FPhi x * starRingEnd ℂ (FPhi x) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hJsq : ((‖JgPhi x‖ ^ 2 : ℝ) : ℂ) = JgPhi x * starRingEnd ℂ (JgPhi x) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [hFsq, hJsq, map_sub, map_sub]
      ring
    rw [halg]
    have h1 : ‖FPhi x - WPhi x‖ ≤ ‖FPhi x‖ + ‖WPhi x‖ := norm_sub_le _ _
    have h2 : ‖JgPhi x - WPhi x‖ ≤ ‖JgPhi x‖ + ‖WPhi x‖ := norm_sub_le _ _
    calc ‖ΔPhi x * starRingEnd ℂ (FPhi x - WPhi x) + (JgPhi x - WPhi x) * starRingEnd ℂ (ΔPhi x)‖
        ≤ ‖ΔPhi x * starRingEnd ℂ (FPhi x - WPhi x)‖ + ‖(JgPhi x - WPhi x) * starRingEnd ℂ (ΔPhi x)‖ :=
          norm_add_le _ _
      _ = ‖ΔPhi x‖ * ‖FPhi x - WPhi x‖ + ‖JgPhi x - WPhi x‖ * ‖ΔPhi x‖ := by
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj]
      _ = ‖ΔPhi x‖ * (‖FPhi x - WPhi x‖ + ‖JgPhi x - WPhi x‖) := by ring
      _ ≤ ‖ΔPhi x‖ * (‖FPhi x‖ + ‖JgPhi x‖ + 2 * ‖WPhi x‖) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  -- Apply Cauchy-Schwarz
  let fCS : AddCircle (1 : ℝ) → ℝ := fun x => ‖ΔPhi x‖ * ‖TB x‖
  let gCS : AddCircle (1 : ℝ) → ℝ := fun x => ‖FPhi x‖ + ‖JgPhi x‖ + 2 * ‖WPhi x‖
  have hfCS_cont : Continuous fCS := hΔPhi_cont.norm.mul hTB_cont.norm
  have hgCS_cont : Continuous gCS := (hFPhi_cont.norm.add hJgPhi_cont.norm).add (continuous_const.mul hWPhi_cont.norm)
  have hCS_norm :
      ‖∫ x : AddCircle (1 : ℝ), g_diff x * TB x ∂haarAddCircle‖ ≤
      ∫ x : AddCircle (1 : ℝ), fCS x * gCS x ∂haarAddCircle := by
    calc ‖∫ x : AddCircle (1 : ℝ), g_diff x * TB x ∂haarAddCircle‖
        ≤ ∫ x : AddCircle (1 : ℝ), ‖g_diff x * TB x‖ ∂haarAddCircle :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ x : AddCircle (1 : ℝ), fCS x * gCS x ∂haarAddCircle := by
          refine MeasureTheory.integral_mono
            ((hg_cont.mul hTB_cont).norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            ((hfCS_cont.mul hgCS_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            fun x => ?_
          dsimp only [fCS, gCS]
          rw [norm_mul]
          have h1 := mul_le_mul_of_nonneg_right (hg_norm x) (norm_nonneg (TB x))
          linarith
  have hCS_sq : (∫ x : AddCircle (1 : ℝ), fCS x * gCS x ∂haarAddCircle) ^ 2 ≤
      (∫ x : AddCircle (1 : ℝ), (fCS x) ^ 2 ∂haarAddCircle) *
      (∫ x : AddCircle (1 : ℝ), (gCS x) ^ 2 ∂haarAddCircle) :=
    integral_mul_sq_le
      (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun _ => by dsimp only [gCS]; positivity)
      ((hfCS_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hgCS_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hfCS_cont.mul hgCS_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  -- Energy factor bound
  have hIE : ∫ x : AddCircle (1 : ℝ), (gCS x) ^ 2 ∂haarAddCircle ≤
      C_E * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * Lam ^ 2 * H * Real.log (3 * H) :=
    L2_energy_combo_le hCJ harcE hz hB hh hQ0_pos hQ0_le hQ0_hi hVb_le hb1_le_h hz_le hLam_ge1 hK1
  -- Decompose ΔPhi = D1_Φ + D2_Φ + D3_Φ
  let K_Φ := trapKernel H a1 b1 L
  have hK_cont : Continuous K_Φ := continuous_trapKernel H a1 b1 L
  obtain ⟨MK, hMK⟩ := exists_bound_of_continuous_circle hK_cont
  have hK1_nn : 0 ≤ ∫ θ : AddCircle (1 : ℝ), ‖K_Φ θ‖ ∂haarAddCircle :=
    MeasureTheory.integral_nonneg fun _ => norm_nonneg _
  have hK1_sq : (∫ θ : AddCircle (1 : ℝ), ‖K_Φ θ‖ ∂haarAddCircle) ^ 2 ≤ 625 * Lam ^ 2 := by
    have hsq := pow_le_pow_left₀ hK1_nn hK1 2
    linarith [show (25 * Lam) ^ 2 = 625 * Lam ^ 2 by ring]
  let D1 : AddCircle (1 : ℝ) → ℂ := circleDiscrepancy H
  let D2 : AddCircle (1 : ℝ) → ℂ := Jhigh H Q0
  let D3 : AddCircle (1 : ℝ) → ℂ := fun x => Jlow H Q0 x - Jglobal H Q0 x
  let D1Phi : AddCircle (1 : ℝ) → ℂ := fun x => ∫ θ : AddCircle (1 : ℝ), D1 (x - θ) * K_Φ θ ∂haarAddCircle
  let D2Phi : AddCircle (1 : ℝ) → ℂ := fun x => ∫ θ : AddCircle (1 : ℝ), D2 (x - θ) * K_Φ θ ∂haarAddCircle
  let D3Phi : AddCircle (1 : ℝ) → ℂ := fun x => ∫ θ : AddCircle (1 : ℝ), D3 (x - θ) * K_Φ θ ∂haarAddCircle
  -- Measurability & boundedness of D1, D2, D3
  have hFH_cont : Continuous (positiveFrequencySeries (mangoldtWeight H)) :=
    series_continuous (mangoldtWeight_summable hH1)
  obtain ⟨MF, hMF⟩ := exists_bound_of_continuous_circle hFH_cont
  have hJg_cont : Continuous (Jglobal H Q0) := continuous_Jglobal hH0 Q0
  obtain ⟨MJ, hMJ⟩ := exists_bound_of_continuous_circle hJg_cont
  have harc_meas : Measurable (arcModel H (arcQ H) (arcQ H) (majorProfile H)) :=
    measurable_arcModel_majorProfile hH0 (arcQ H) (arcQ H)
  have hJlow_meas : Measurable (Jlow H Q0) := by
    unfold Jlow; exact measurable_arcModel_majorProfile hH0 (arcQ H) Q0
  have hD1_meas : Measurable D1 := by
    unfold D1 circleDiscrepancy; exact hFH_cont.measurable.sub harc_meas
  have hD2_eq (x : AddCircle (1 : ℝ)) : D2 x = arcModel H (arcQ H) (arcQ H) (majorProfile H) x - Jlow H Q0 x := by
    have := arcModel_eq_Jlow_add_Jhigh hQ0_le x
    dsimp only [D2]; linear_combination -this
  have hD2_meas : Measurable D2 := by
    have : D2 = fun x => arcModel H (arcQ H) (arcQ H) (majorProfile H) x - Jlow H Q0 x := funext hD2_eq
    rw [this]; exact harc_meas.sub hJlow_meas
  have hD3_meas : Measurable D3 := hJlow_meas.sub hJg_cont.measurable
  have hMD1 : ∀ x : AddCircle (1 : ℝ), ‖D1 x‖ ≤ MF + H := fun x => by
    unfold D1 circleDiscrepancy
    exact (norm_sub_le _ _).trans (add_le_add (hMF x) (arcModel_norm_le hH3 x))
  have hMD2 : ∀ x : AddCircle (1 : ℝ), ‖D2 x‖ ≤ 2 * H := fun x => by
    rw [hD2_eq]
    have h1 := arcModel_norm_le hH3 x
    have h2 := (Jlow_norm_le_arcModel hH3 hQ0_le x).trans h1
    exact (norm_sub_le _ _).trans (by linarith)
  have hMD3 : ∀ x : AddCircle (1 : ℝ), ‖D3 x‖ ≤ H + MJ := fun x => by
    dsimp only [D3]
    exact (norm_sub_le _ _).trans (add_le_add ((Jlow_norm_le_arcModel hH3 hQ0_le x).trans (arcModel_norm_le hH3 x)) (hMJ x))
  have hD_int_each (D : AddCircle (1 : ℝ) → ℂ) (M : ℝ) (hDm : Measurable D) (hDM : ∀ x, ‖D x‖ ≤ M)
      (x : AddCircle (1 : ℝ)) : Integrable (fun θ : AddCircle (1 : ℝ) => D (x - θ) * K_Φ θ) haarAddCircle := by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hDM 0)
    have hMK0 : 0 ≤ MK := (norm_nonneg _).trans (hMK 0)
    refine (integrable_const (M * MK)).mono'
      (((hDm.comp (measurable_const.sub measurable_id)).mul hK_cont.measurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun θ => by
        rw [norm_mul]; exact mul_le_mul (hDM _) (hMK _) (norm_nonneg _) hM0)
  have hΔ_split (x : AddCircle (1 : ℝ)) : ΔPhi x = D1Phi x + D2Phi x + D3Phi x := by
    have hpt (θ : AddCircle (1 : ℝ)) :
        positiveFrequencySeries (mangoldtWeight H) (x - θ) * K_Φ θ - Jglobal H Q0 (x - θ) * K_Φ θ =
        D1 (x - θ) * K_Φ θ + D2 (x - θ) * K_Φ θ + D3 (x - θ) * K_Φ θ := by
      have h1 : positiveFrequencySeries (mangoldtWeight H) (x - θ) - Jglobal H Q0 (x - θ) =
          D1 (x - θ) + D2 (x - θ) + D3 (x - θ) := by
        dsimp only [D1, D2, D3, circleDiscrepancy]
        have := arcModel_eq_Jlow_add_Jhigh hQ0_le (x - θ)
        linear_combination this
      linear_combination h1 * K_Φ θ
    dsimp only [ΔPhi, FPhi, JgPhi, D1Phi, D2Phi, D3Phi]
    have hF_int : Integrable (fun θ : AddCircle (1 : ℝ) => positiveFrequencySeries (mangoldtWeight H) (x - θ) * K_Φ θ) haarAddCircle :=
      hD_int_each _ MF hFH_cont.measurable hMF x
    have hJ_int : Integrable (fun θ : AddCircle (1 : ℝ) => Jglobal H Q0 (x - θ) * K_Φ θ) haarAddCircle :=
      hD_int_each _ MJ hJg_cont.measurable hMJ x
    have h12_int : Integrable (fun θ : AddCircle (1 : ℝ) => D1 (x - θ) * K_Φ θ + D2 (x - θ) * K_Φ θ) haarAddCircle :=
      (hD_int_each D1 _ hD1_meas hMD1 x).add (hD_int_each D2 _ hD2_meas hMD2 x)
    rw [← MeasureTheory.integral_sub hF_int hJ_int,
      ← MeasureTheory.integral_add (hD_int_each D1 _ hD1_meas hMD1 x) (hD_int_each D2 _ hD2_meas hMD2 x),
      ← MeasureTheory.integral_add h12_int (hD_int_each D3 _ hD3_meas hMD3 x)]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hpt)
  -- Integrability of ‖DjPhi x‖^2 * ‖TB x‖^2
  have hconv_meas_bd (D : AddCircle (1 : ℝ) → ℂ) (M : ℝ) (hDm : Measurable D) (hDM : ∀ x, ‖D x‖ ≤ M) :
      Integrable (fun x : AddCircle (1 : ℝ) =>
        ‖∫ θ : AddCircle (1 : ℝ), D (x - θ) * K_Φ θ ∂haarAddCircle‖ ^ 2 * ‖TB x‖ ^ 2) haarAddCircle := by
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hDM 0)
    have hMK0 : 0 ≤ MK := (norm_nonneg _).trans (hMK 0)
    have hm : Measurable (fun x : AddCircle (1 : ℝ) =>
        ∫ θ : AddCircle (1 : ℝ), D (x - θ) * K_Φ θ ∂haarAddCircle) :=
      ((hDm.comp (measurable_fst.sub measurable_snd)).mul (hK_cont.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right.measurable
    obtain ⟨MTB, hMTB⟩ := exists_bound_of_continuous_circle hTB_cont
    have hMTB0 : 0 ≤ MTB := (norm_nonneg _).trans (hMTB 0)
    refine (integrable_const ((M * MK) ^ 2 * MTB ^ 2)).mono'
      (((hm.norm.pow_const 2).mul (hTB_cont.measurable.norm.pow_const 2)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : ‖∫ θ : AddCircle (1 : ℝ), D (x - θ) * K_Φ θ ∂haarAddCircle‖ ≤ M * MK := by
      calc ‖∫ θ : AddCircle (1 : ℝ), D (x - θ) * K_Φ θ ∂haarAddCircle‖
          ≤ ∫ θ : AddCircle (1 : ℝ), ‖D (x - θ) * K_Φ θ‖ ∂haarAddCircle :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ _θ : AddCircle (1 : ℝ), (M * MK) ∂haarAddCircle :=
            MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun θ => by
                dsimp only; rw [norm_mul]; exact mul_le_mul (hDM _) (hMK _) (norm_nonneg _) hM0)
        _ = M * MK := by simp
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) (hMTB x) 2)
      (sq_nonneg _) (sq_nonneg _)
  have hI_split :
      ∫ x : AddCircle (1 : ℝ), (fCS x) ^ 2 ∂haarAddCircle ≤
      3 * ∫ x : AddCircle (1 : ℝ), ‖D1Phi x‖ ^ 2 * ‖TB x‖ ^ 2 ∂haarAddCircle +
      3 * ∫ x : AddCircle (1 : ℝ), ‖D2Phi x‖ ^ 2 * ‖TB x‖ ^ 2 ∂haarAddCircle +
      3 * ∫ x : AddCircle (1 : ℝ), ‖D3Phi x‖ ^ 2 * ‖TB x‖ ^ 2 ∂haarAddCircle := by
    have h1 := hconv_meas_bd D1 _ hD1_meas hMD1
    have h2 := hconv_meas_bd D2 _ hD2_meas hMD2
    have h3 := hconv_meas_bd D3 _ hD3_meas hMD3
    have hpt (x : AddCircle (1 : ℝ)) :
        (fCS x) ^ 2 ≤ 3 * (‖D1Phi x‖ ^ 2 * ‖TB x‖ ^ 2) +
          3 * (‖D2Phi x‖ ^ 2 * ‖TB x‖ ^ 2) + 3 * (‖D3Phi x‖ ^ 2 * ‖TB x‖ ^ 2) := by
      dsimp only [fCS]
      rw [mul_pow, hΔ_split x]
      have hn : ‖D1Phi x + D2Phi x + D3Phi x‖ ≤ ‖D1Phi x‖ + ‖D2Phi x‖ + ‖D3Phi x‖ :=
        (norm_add_le (D1Phi x + D2Phi x) (D3Phi x)).trans (add_le_add_left (norm_add_le (D1Phi x) (D2Phi x)) _)
      have hsq : ‖D1Phi x + D2Phi x + D3Phi x‖ ^ 2 ≤ 3 * ‖D1Phi x‖ ^ 2 + 3 * ‖D2Phi x‖ ^ 2 + 3 * ‖D3Phi x‖ ^ 2 := by
        have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hn 2
        nlinarith [sq_nonneg (‖D1Phi x‖ - ‖D2Phi x‖), sq_nonneg (‖D1Phi x‖ - ‖D3Phi x‖),
          sq_nonneg (‖D2Phi x‖ - ‖D3Phi x‖)]
      have := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖TB x‖)
      linarith
    have hm := MeasureTheory.integral_mono
      ((hfCS_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (((h1.const_mul 3).add (h2.const_mul 3)).add (h3.const_mul 3)) hpt
    dsimp only [Pi.add_apply, Pi.pow_apply] at hm
    have h12 : Integrable (fun x : AddCircle (1 : ℝ) =>
        3 * (‖D1Phi x‖ ^ 2 * ‖TB x‖ ^ 2) + 3 * (‖D2Phi x‖ ^ 2 * ‖TB x‖ ^ 2)) haarAddCircle :=
      (h1.const_mul 3).add (h2.const_mul 3)
    rw [MeasureTheory.integral_add h12 (h3.const_mul 3),
      MeasureTheory.integral_add (h1.const_mul 3) (h2.const_mul 3),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at hm
    exact hm
  -- Grid parameters for sobolev_grid_conv_bound
  let k_step : ℕ := 2 * B
  let m' : ℕ := P / (2 * B) + 2
  let n0 : ℕ := 0
  let n1 : ℕ := (m' - 1) * k_step
  let h_grid : ℝ := ((n1 - n0 : ℕ) : ℝ)
  have hk_step_pos : 1 ≤ k_step := by dsimp only [k_step]; omega
  have hm'_ge2 : 2 ≤ m' := Nat.le_add_left 2 (P / (2 * B))
  have hh_def : h_grid = ((n1 - n0 : ℕ) : ℝ) := rfl
  have hh_eq : h_grid = ((m' - 1 : ℕ) : ℝ) * (k_step : ℝ) := by
    dsimp only [h_grid, n1, n0]; rw [Nat.sub_zero, Nat.cast_mul]
  have hk_le_h : (k_step : ℝ) ≤ h_grid := by
    rw [hh_eq]
    have h1 : (1 : ℝ) ≤ ((m' - 1 : ℕ) : ℝ) := by exact_mod_cast (by dsimp only [m']; omega : 1 ≤ m' - 1)
    nlinarith [Nat.cast_nonneg (α := ℝ) k_step]
  have hge_n0 : ∀ n ∈ B_d, n0 ≤ n := fun _ _ => Nat.zero_le _
  have hle_n1 : ∀ n ∈ B_d, n ≤ n1 := fun n hn => by
    rcases Finset.mem_image.mp hn with ⟨k, hkS, rfl⟩
    obtain ⟨hkI, hkeven⟩ := Finset.mem_filter.mp (hS_sub hkS)
    obtain ⟨r, rfl⟩ := hkeven
    have hkr : 2 * r ≤ P / B := by have := (Finset.mem_Icc.mp hkI).2; omega
    have hr_le : r ≤ P / (2 * B) := by
      have h1 : B * (2 * r) ≤ P := (Nat.mul_le_mul_left B hkr).trans (Nat.mul_div_le P B)
      have h2 : r * (2 * B) ≤ P := by linarith
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 * B)).mpr h2
    dsimp only [n1, m', k_step]
    have hm1 : P / (2 * B) + 2 - 1 = P / (2 * B) + 1 := by omega
    rw [hm1]
    have : B * (r + r) = r * (2 * B) := by ring
    rw [this]
    exact Nat.mul_le_mul_right (2 * B) (by omega)
  have hdvd_step : ∀ n ∈ B_d, k_step ∣ (n - n0) := fun n hn => by
    rcases Finset.mem_image.mp hn with ⟨k, hkS, rfl⟩
    obtain ⟨_, hkeven⟩ := Finset.mem_filter.mp (hS_sub hkS)
    obtain ⟨r, rfl⟩ := hkeven
    dsimp only [n0, k_step]
    refine ⟨r, ?_⟩
    rw [Nat.sub_zero]; ring
  have hh_grid_lo : h / 2 ≤ h_grid := by
    have hgt : P < n1 := by
      dsimp only [n1, m', k_step]
      have hm1 : P / (2 * B) + 2 - 1 = P / (2 * B) + 1 := by omega
      rw [hm1]
      have hdm := Nat.div_add_mod P (2 * B)
      have hmod := Nat.mod_lt P (by omega : 0 < 2 * B)
      nlinarith
    have hP_gt : h - 1 < (P : ℝ) := by rw [hP]; exact Nat.sub_one_lt_floor h
    have hn1R : (P : ℝ) < h_grid := by dsimp only [h_grid, n0]; rw [Nat.sub_zero]; exact_mod_cast hgt
    linarith
  have hh_grid_H8 : H / 8 ≤ h_grid := by dsimp only [H]; linarith
  have hh_grid_hi : h_grid ≤ H := by
    have hn1_le : n1 ≤ P + 2 * B := by
      dsimp only [n1, m', k_step]
      have hm1 : P / (2 * B) + 2 - 1 = P / (2 * B) + 1 := by omega
      rw [hm1]
      have h1 : P / (2 * B) * (2 * B) ≤ P := Nat.div_mul_le_self P (2 * B)
      linarith
    have hn1R : h_grid ≤ (P : ℝ) + 2 * (B : ℝ) := by
      dsimp only [h_grid, n0]; rw [Nat.sub_zero]; exact_mod_cast hn1_le
    have h2B_le : 2 * (B : ℝ) ≤ h := by
      have : 4 * (B : ℝ) ≤ h := (le_div_iff₀ hBR).mp hT_ge4
      linarith
    dsimp only [H]; linarith
  have hm'_le_T : (m' : ℝ) ≤ T := by
    have hdiv : ((P / (2 * B) : ℕ) : ℝ) ≤ T / 2 := by
      have h1 : (P / (2 * B) : ℕ) * (2 * B) ≤ P := Nat.div_mul_le_self P (2 * B)
      have h2 : ((P / (2 * B) : ℕ) : ℝ) * (2 * (B : ℝ)) ≤ h :=
        (by exact_mod_cast h1 : ((P / (2 * B) : ℕ) : ℝ) * (2 * (B : ℝ)) ≤ (P : ℝ)).trans hP_le_h
      dsimp only [T]
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2)]
      rw [le_div_iff₀ hBR]
      linarith
    have hmR : (m' : ℝ) = ((P / (2 * B) : ℕ) : ℝ) + 2 := by dsimp only [m']; push_cast; ring
    linarith
  have hBd_card_le_T : (B_d.card : ℝ) ≤ T := by
    have h1 : B_d.card ≤ P / B := by
      calc B_d.card ≤ S.card := Finset.card_image_le
        _ ≤ ((Finset.Icc 1 (P / B)).filter Even).card := Finset.card_le_card hS_sub
        _ ≤ (Finset.Icc 1 (P / B)).card := Finset.card_filter_le _ _
        _ = P / B := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel (P / B) 1
    have h2 : ((P / B : ℕ) : ℝ) ≤ T := by
      dsimp only [T]; rw [le_div_iff₀ hBR]
      exact (by exact_mod_cast Nat.div_mul_le_self P B : ((P / B : ℕ) : ℝ) * (B : ℝ) ≤ (P : ℝ)).trans hP_le_h
    exact (by exact_mod_cast h1 : (B_d.card : ℝ) ≤ ((P / B : ℕ) : ℝ)).trans h2
  have hk_div_hgrid : (k_step : ℝ) / h_grid ≤ 4 / T := by
    have hhg_pos : 0 < h_grid := by linarith
    have hkR : (k_step : ℝ) = 2 * (B : ℝ) := by dsimp only [k_step]; push_cast; ring
    rw [hkR, div_le_div_iff₀ hhg_pos hT_pos]
    dsimp only [T]
    have hBT : (B : ℝ) * (h / (B : ℝ)) = h := mul_div_cancel₀ h hBR.ne'
    nlinarith
  -- (I1) circleDiscrepancy H via sobolev_grid_conv_bound + translated_grid_l2
  have hI1 : ∫ x : AddCircle (1 : ℝ), ‖D1Phi x‖ ^ 2 * ‖TB x‖ ^ 2 ∂haarAddCircle ≤
      17500 * C_tr * (16 * (8 : ℝ) ^ 8) * H * T ^ 2 / (Lam ^ 6 * Real.log (3 * H)) := by
    set M1 := C_tr * H * Real.sqrt ((k_step : ℝ) / h_grid) * (Real.log (3 * H)) ^ 2
    have hsob := sobolev_grid_conv_bound (D := D1) (K := K_Φ) (B' := B_d)
      hk_step_pos hm'_ge2 hh_def hh_eq hk_le_h (by positivity : 0 ≤ M1)
      hge_n0 hle_n1 hdvd_step hD1_meas hK_cont.measurable hMD1 hMK
      (fun β => htr H k_step h_grid β hH3 hk_step_pos hk_le_h hh_grid_hi)
    have hsqrt_k : Real.sqrt ((k_step : ℝ) / h_grid) ≤ 2 / Real.sqrt T := by
      calc Real.sqrt ((k_step : ℝ) / h_grid) ≤ Real.sqrt (4 / T) := Real.sqrt_le_sqrt hk_div_hgrid
        _ = 2 / Real.sqrt T := by rw [Real.sqrt_div (by norm_num), show Real.sqrt 4 = 2 by norm_num]
    have hM1_le : M1 ≤ 2 * C_tr * H * (Real.log (3 * H)) ^ 2 / Real.sqrt T := by
      dsimp only [M1]
      have h1 := mul_le_mul_of_nonneg_left hsqrt_k (by positivity : 0 ≤ C_tr * H)
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (Real.log (3 * H)))
      linarith [show C_tr * H * (2 / Real.sqrt T) * (Real.log (3 * H)) ^ 2 =
        2 * C_tr * H * (Real.log (3 * H)) ^ 2 / Real.sqrt T by ring]
    have hprod_mB : (m' : ℝ) * (B_d.card : ℝ) ≤ T ^ 2 := by
      rw [sq]; exact mul_le_mul hm'_le_T hBd_card_le_T (Nat.cast_nonneg _) hT_pos.le
    have hLamlog_le : Lam ^ 8 * (Real.log (3 * H)) ^ 3 ≤ 16 * (8 : ℝ) ^ 8 * Real.sqrt T := by
      have hlog3 : (Real.log (3 * H)) ^ 3 ≤ 8 * (Real.log (3 * h)) ^ 3 := by
        have h1 := pow_le_pow_left₀ (by linarith) hlog3H_le 3
        linarith [show (2 * Real.log (3 * h)) ^ 3 = 8 * (Real.log (3 * h)) ^ 3 by ring]
      calc Lam ^ 8 * (Real.log (3 * H)) ^ 3
          ≤ (2 * (8 : ℝ) ^ 8 * psi0) * (8 * (Real.log (3 * h)) ^ 3) :=
            mul_le_mul hLam8_le hlog3 (by positivity) (by positivity)
        _ = 16 * (8 : ℝ) ^ 8 * (psi0 * (Real.log (3 * h)) ^ 3) := by ring
        _ ≤ 16 * (8 : ℝ) ^ 8 * Real.sqrt T :=
            mul_le_mul_of_nonneg_left hpsi0_T (by positivity)
    have hratio : Lam ^ 2 * (Real.log (3 * H)) ^ 2 / Real.sqrt T ≤
        (16 * (8 : ℝ) ^ 8) / (Lam ^ 6 * Real.log (3 * H)) := by
      rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hT_pos) (by positivity)]
      calc Lam ^ 2 * (Real.log (3 * H)) ^ 2 * (Lam ^ 6 * Real.log (3 * H))
          = Lam ^ 8 * (Real.log (3 * H)) ^ 3 := by ring
        _ ≤ 16 * (8 : ℝ) ^ 8 * Real.sqrt T := hLamlog_le
    calc ∫ x : AddCircle (1 : ℝ), ‖D1Phi x‖ ^ 2 * ‖TB x‖ ^ 2 ∂haarAddCircle
        ≤ (∫ θ : AddCircle (1 : ℝ), ‖K_Φ θ‖ ∂haarAddCircle) ^ 2 * (14 * M1 * (m' : ℝ) * (B_d.card : ℝ)) := hsob
      _ ≤ (625 * Lam ^ 2) * (14 * (2 * C_tr * H * (Real.log (3 * H)) ^ 2 / Real.sqrt T) * T ^ 2) := by
          refine mul_le_mul hK1_sq ?_ (by positivity) (by positivity)
          have h1 : 14 * M1 * (m' : ℝ) * (B_d.card : ℝ) = (14 * M1) * ((m' : ℝ) * (B_d.card : ℝ)) := by ring
          rw [h1]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hM1_le (by norm_num)) hprod_mB (by positivity) (by positivity)
      _ = 17500 * C_tr * H * T ^ 2 * (Lam ^ 2 * (Real.log (3 * H)) ^ 2 / Real.sqrt T) := by ring
      _ ≤ 17500 * C_tr * H * T ^ 2 * ((16 * (8 : ℝ) ^ 8) / (Lam ^ 6 * Real.log (3 * H))) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 17500 * C_tr * (16 * (8 : ℝ) ^ 8) * H * T ^ 2 / (Lam ^ 6 * Real.log (3 * H)) := by ring
  -- (I2) Jhigh H Q0 via sobolev_grid_conv_bound + Jhigh_translated_grid_l2
  have hI2 : ∫ x : AddCircle (1 : ℝ), ‖D2Phi x‖ ^ 2 * ‖TB x‖ ^ 2 ∂haarAddCircle ≤
      8750 * C_hi * (Real.sqrt 2 * 3 * (832 : ℝ) ^ 13 + 32 * (8 : ℝ) ^ 8) * H * T ^ 2 /
        (Lam ^ 6 * Real.log (3 * H)) := by
    set M2 := C_hi * H * ((Real.log (3 * H)) ^ 4 * (k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ) +
      (k_step : ℝ) * (Real.log (3 * H)) ^ 3 / H)
    have hsob := sobolev_grid_conv_bound (D := D2) (K := K_Φ) (B' := B_d)
      hk_step_pos hm'_ge2 hh_def hh_eq hk_le_h (by positivity : 0 ≤ M2)
      hge_n0 hle_n1 hdvd_step hD2_meas hK_cont.measurable hMD2 hMK
      (fun β => hhi_grid H Q0 k_step h_grid β hH3 hQ0_pos hQ0_le hk_step_pos hk_le_h hh_grid_H8 hh_grid_hi)
    have hprod_mB : (m' : ℝ) * (B_d.card : ℝ) ≤ T ^ 2 := by
      rw [sq]; exact mul_le_mul hm'_le_T hBd_card_le_T (Nat.cast_nonneg _) hT_pos.le
    -- First bracket term: (log 3H)^4 * k_step^(1/64) / √Q0 * (Lam^8 * log 3H) ≤ √2 * 3 * 832^13
    have hbr1 : Lam ^ 8 * (Real.log (3 * H)) ^ 5 * (k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ) ≤
        Real.sqrt 2 * 3 * (832 : ℝ) ^ 13 := by
      have hk_le_H : (k_step : ℝ) ≤ H := hk_le_h.trans hh_grid_hi
      have hk164 : (k_step : ℝ) ^ (1 / 64 : ℝ) ≤ H ^ (1 / 64 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hk_le_H (by norm_num)
      have hQ0_sqrt : H ^ (1 / 32 : ℝ) / Real.sqrt 2 ≤ Real.sqrt (Q0 : ℝ) := by
        have h1 : Real.sqrt (H ^ (1 / 16 : ℝ) / 2) ≤ Real.sqrt (Q0 : ℝ) := Real.sqrt_le_sqrt hQ0_lo
        rw [Real.sqrt_div (Real.rpow_nonneg hH0.le _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hH0.le] at h1
        norm_num at h1; exact h1
      have hratio_Q : (k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ) ≤ Real.sqrt 2 * H ^ (-(1 / 64 : ℝ)) := by
        have hQ0R : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast hQ0_pos
        calc (k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ)
            ≤ H ^ (1 / 64 : ℝ) / (H ^ (1 / 32 : ℝ) / Real.sqrt 2) :=
              div_le_div₀ (Real.rpow_nonneg hH0.le _) hk164 (by positivity) hQ0_sqrt
          _ = Real.sqrt 2 * (H ^ (1 / 64 : ℝ) / H ^ (1 / 32 : ℝ)) := by
              rw [div_div_eq_mul_div, mul_comm, mul_div_assoc]
          _ = Real.sqrt 2 * H ^ (-(1 / 64 : ℝ)) := by rw [← Real.rpow_sub hH0]; norm_num
      have hlog13 : (Real.log (3 * H)) ^ 13 ≤ 3 * (832 : ℝ) ^ 13 * H ^ (1 / 64 : ℝ) := by
        have h1 := log_le_rpow_div (c := 1 / 832) (x := 3 * H) (by norm_num) (by linarith)
        have h2 : Real.log (3 * H) ≤ 832 * (3 * H) ^ (1 / 832 : ℝ) := by linarith
        have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log (3 * H)) h2 13
        rw [mul_pow, ← Real.rpow_natCast ((3 * H) ^ (1 / 832 : ℝ)), ← Real.rpow_mul (by linarith),
          show (1 / 832 : ℝ) * ((13 : ℕ) : ℝ) = 1 / 64 by norm_num] at hpow
        have h3r : (3 * H) ^ (1 / 64 : ℝ) = (3 : ℝ) ^ (1 / 64 : ℝ) * H ^ (1 / 64 : ℝ) :=
          Real.mul_rpow (by norm_num) hH0.le
        have h3le : (3 : ℝ) ^ (1 / 64 : ℝ) ≤ 3 := by
          calc (3 : ℝ) ^ (1 / 64 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one 3
        rw [h3r] at hpow
        have h4 := mul_le_mul_of_nonneg_right h3le (Real.rpow_nonneg hH0.le (1 / 64 : ℝ))
        calc (Real.log (3 * H)) ^ 13
            ≤ (832 : ℝ) ^ 13 * ((3 : ℝ) ^ (1 / 64 : ℝ) * H ^ (1 / 64 : ℝ)) := hpow
          _ ≤ (832 : ℝ) ^ 13 * (3 * H ^ (1 / 64 : ℝ)) :=
              mul_le_mul_of_nonneg_left h4 (by positivity)
          _ = 3 * (832 : ℝ) ^ 13 * H ^ (1 / 64 : ℝ) := by ring
      have hLam8log5 : Lam ^ 8 * (Real.log (3 * H)) ^ 5 ≤ (Real.log (3 * H)) ^ 13 := by
        have h8 := pow_le_pow_left₀ hLam_pos.le hLam_le_log3H 8
        calc Lam ^ 8 * (Real.log (3 * H)) ^ 5 ≤ (Real.log (3 * H)) ^ 8 * (Real.log (3 * H)) ^ 5 :=
              mul_le_mul_of_nonneg_right h8 (by positivity)
          _ = (Real.log (3 * H)) ^ 13 := by ring
      calc Lam ^ 8 * (Real.log (3 * H)) ^ 5 * (k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ)
          = (Lam ^ 8 * (Real.log (3 * H)) ^ 5) * ((k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ)) := by ring
        _ ≤ (3 * (832 : ℝ) ^ 13 * H ^ (1 / 64 : ℝ)) * (Real.sqrt 2 * H ^ (-(1 / 64 : ℝ))) :=
            mul_le_mul (hLam8log5.trans hlog13) hratio_Q (by positivity) (by positivity)
        _ = Real.sqrt 2 * 3 * (832 : ℝ) ^ 13 * (H ^ (1 / 64 : ℝ) * H ^ (-(1 / 64 : ℝ))) := by ring
        _ = Real.sqrt 2 * 3 * (832 : ℝ) ^ 13 := by
            rw [← Real.rpow_add hH0]; norm_num
    -- Second bracket term: (k_step * (log 3H)^3 / H) * (Lam^8 * log 3H) ≤ 32 * 8^8
    have hbr2 : Lam ^ 8 * (Real.log (3 * H)) ^ 4 * (k_step : ℝ) / H ≤ 32 * (8 : ℝ) ^ 8 := by
      have hkH : (k_step : ℝ) / H = 1 / T := by
        dsimp only [k_step, H, T]; push_cast; field_simp [hBR.ne', (by linarith only [hh] : h ≠ 0)]
      have hlog4 : (Real.log (3 * H)) ^ 4 ≤ 16 * (Real.log (3 * h)) ^ 4 := by
        have h1 := pow_le_pow_left₀ (by linarith only [hlog3H_ge1]) hlog3H_le 4
        linarith only [h1, show (2 * Real.log (3 * h)) ^ 4 = 16 * (Real.log (3 * h)) ^ 4 by ring]
      have hlog1_le_sqrtT : Real.log (3 * h) ≤ Real.sqrt T := by
        have h1 : Real.log (3 * h) ≤ (Real.log (3 * h)) ^ 3 := by
          nlinarith only [hlog3h_ge1, sq_nonneg (Real.log (3 * h) - 1)]
        have h2 : (Real.log (3 * h)) ^ 3 ≤ psi0 * (Real.log (3 * h)) ^ 3 := by
          nlinarith only [hpsi0_ge2, pow_pos (by linarith only [hlog3h_ge1] : 0 < Real.log (3 * h)) 3]
        exact (h1.trans h2).trans hpsi0_T
      have hpsi_log4 : psi0 * (Real.log (3 * h)) ^ 4 ≤ T := by
        calc psi0 * (Real.log (3 * h)) ^ 4
            = (psi0 * (Real.log (3 * h)) ^ 3) * Real.log (3 * h) := by ring
          _ ≤ Real.sqrt T * Real.sqrt T := mul_le_mul hpsi0_T hlog1_le_sqrtT (by linarith only [hlog3h_ge1]) (Real.sqrt_nonneg T)
          _ = T := Real.mul_self_sqrt hT_pos.le
      calc Lam ^ 8 * (Real.log (3 * H)) ^ 4 * (k_step : ℝ) / H
          = (Lam ^ 8 * (Real.log (3 * H)) ^ 4) * ((k_step : ℝ) / H) := by ring
        _ = Lam ^ 8 * (Real.log (3 * H)) ^ 4 / T := by rw [hkH]; ring
        _ ≤ (2 * (8 : ℝ) ^ 8 * psi0) * (16 * (Real.log (3 * h)) ^ 4) / T := by
            refine div_le_div_of_nonneg_right
              (mul_le_mul hLam8_le hlog4 (by positivity) (by positivity)) hT_pos.le
        _ = 32 * (8 : ℝ) ^ 8 * (psi0 * (Real.log (3 * h)) ^ 4) / T := by ring
        _ ≤ 32 * (8 : ℝ) ^ 8 * T / T :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpsi_log4 (by positivity)) hT_pos.le
        _ = 32 * (8 : ℝ) ^ 8 := by field_simp [hT_pos.ne']
    have hM2_le : Lam ^ 2 * M2 ≤
        C_hi * H * (Real.sqrt 2 * 3 * (832 : ℝ) ^ 13 + 32 * (8 : ℝ) ^ 8) / (Lam ^ 6 * Real.log (3 * H)) := by
      have hden_pos : 0 < Lam ^ 6 * Real.log (3 * H) := by positivity
      rw [le_div_iff₀ hden_pos]
      dsimp only [M2]
      have hlhs : Lam ^ 2 * (C_hi * H * ((Real.log (3 * H)) ^ 4 * (k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ) +
            (k_step : ℝ) * (Real.log (3 * H)) ^ 3 / H)) * (Lam ^ 6 * Real.log (3 * H)) =
          C_hi * H * (Lam ^ 8 * (Real.log (3 * H)) ^ 5 * (k_step : ℝ) ^ (1 / 64 : ℝ) / Real.sqrt (Q0 : ℝ) +
            Lam ^ 8 * (Real.log (3 * H)) ^ 4 * (k_step : ℝ) / H) := by ring
      rw [hlhs]
      exact mul_le_mul_of_nonneg_left (add_le_add hbr1 hbr2) (by positivity)
    calc ∫ x : AddCircle (1 : ℝ), ‖D2Phi x‖ ^ 2 * ‖TB x‖ ^ 2 ∂haarAddCircle
        ≤ (∫ θ : AddCircle (1 : ℝ), ‖K_Φ θ‖ ∂haarAddCircle) ^ 2 * (14 * M2 * (m' : ℝ) * (B_d.card : ℝ)) := hsob
      _ ≤ (625 * Lam ^ 2) * (14 * M2 * T ^ 2) := by
          refine mul_le_mul hK1_sq ?_ (by positivity) (by positivity)
          have h1 : 14 * M2 * (m' : ℝ) * (B_d.card : ℝ) = (14 * M2) * ((m' : ℝ) * (B_d.card : ℝ)) := by ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left hprod_mB (by positivity)
      _ = 8750 * T ^ 2 * (Lam ^ 2 * M2) := by ring
      _ ≤ 8750 * T ^ 2 * (C_hi * H * (Real.sqrt 2 * 3 * (832 : ℝ) ^ 13 + 32 * (8 : ℝ) ^ 8) /
            (Lam ^ 6 * Real.log (3 * H))) :=
          mul_le_mul_of_nonneg_left hM2_le (by positivity)
      _ = 8750 * C_hi * (Real.sqrt 2 * 3 * (832 : ℝ) ^ 13 + 32 * (8 : ℝ) ^ 8) * H * T ^ 2 /
            (Lam ^ 6 * Real.log (3 * H)) := by ring
  -- (I3) Jlow - Jglobal via pointwise ‖TB x‖^2 ≤ T^2 and conv_l2_norm_sq_le
  have hI3 : ∫ x : AddCircle (1 : ℝ), ‖D3Phi x‖ ^ 2 * ‖TB x‖ ^ 2 ∂haarAddCircle ≤
      312502500 * (3 * (32 : ℝ) ^ 9) * H * T ^ 2 / (Lam ^ 6 * Real.log (3 * H)) := by
    have hTB_sq (x : AddCircle (1 : ℝ)) : ‖TB x‖ ^ 2 ≤ T ^ 2 := by
      have h1 : ‖TB x‖ ≤ (B_d.card : ℝ) := by
        dsimp only [TB]
        calc ‖∑ n ∈ B_d, fourier (-(n : ℤ)) x‖ ≤ ∑ n ∈ B_d, ‖fourier (-(n : ℤ)) x‖ := norm_sum_le _ _
          _ = (B_d.card : ℝ) := by simp
      exact pow_le_pow_left₀ (norm_nonneg _) (h1.trans hBd_card_le_T) 2
    have hD3Phi_int : Integrable (fun x : AddCircle (1 : ℝ) => ‖D3Phi x‖ ^ 2) haarAddCircle := by
      have hm : Measurable D3Phi :=
        ((hD3_meas.comp (measurable_fst.sub measurable_snd)).mul (hK_cont.measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right.measurable
      have hM3_nn : 0 ≤ H + MJ := (norm_nonneg _).trans (hMD3 0)
      have hMK_nn : 0 ≤ MK := (norm_nonneg _).trans (hMK 0)
      refine (integrable_const (((H + MJ) * MK) ^ 2)).mono' (hm.norm.pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : ‖D3Phi x‖ ≤ (H + MJ) * MK := by
        calc ‖D3Phi x‖ ≤ ∫ θ : AddCircle (1 : ℝ), ‖D3 (x - θ) * K_Φ θ‖ ∂haarAddCircle :=
              MeasureTheory.norm_integral_le_integral_norm _
          _ ≤ ∫ _θ : AddCircle (1 : ℝ), ((H + MJ) * MK) ∂haarAddCircle :=
              MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
                (integrable_const _) (Filter.Eventually.of_forall fun θ => by
                  dsimp only; rw [norm_mul]; exact mul_le_mul (hMD3 _) (hMK _) (norm_nonneg _) hM3_nn)
          _ = (H + MJ) * MK := by simp
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hconv3 := conv_l2_norm_sq_le hD3_meas hK_cont.measurable hMD3 hMK
    have hdiff3 := Jlow_sub_Jglobal_l2_le hH3 hQ0_pos hQ0_le
    have hQ3 : (Q0 : ℝ) ^ 3 * Real.sqrt H ≤ H ^ (11 / 16 : ℝ) := by
      have hq3 : (Q0 : ℝ) ^ 3 ≤ H ^ (3 / 16 : ℝ) := by
        calc (Q0 : ℝ) ^ 3 ≤ (H ^ (1 / 16 : ℝ)) ^ (3 : ℕ) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hQ0_hi 3
          _ = H ^ (3 / 16 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le]; norm_num
      calc (Q0 : ℝ) ^ 3 * Real.sqrt H ≤ H ^ (3 / 16 : ℝ) * H ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow]; exact mul_le_mul_of_nonneg_right hq3 (Real.rpow_nonneg hH0.le _)
        _ = H ^ (11 / 16 : ℝ) := by rw [← Real.rpow_add hH0]; norm_num
    have hlog9 : Lam ^ 8 * Real.log (3 * H) ≤ 3 * (32 : ℝ) ^ 9 * H ^ (5 / 16 : ℝ) := by
      have h1 := log_le_rpow_div (c := 1 / 32) (x := 3 * H) (by norm_num) (by linarith only [hH0])
      have h2 : Real.log (3 * H) ≤ 32 * (3 * H) ^ (1 / 32 : ℝ) := by linarith only [h1]
      have hpow := pow_le_pow_left₀ (by linarith only [hlog3H_ge1] : 0 ≤ Real.log (3 * H)) h2 9
      rw [mul_pow, ← Real.rpow_natCast ((3 * H) ^ (1 / 32 : ℝ)), ← Real.rpow_mul (by linarith only [hH0]),
        show (1 / 32 : ℝ) * ((9 : ℕ) : ℝ) = 9 / 32 by norm_num] at hpow
      have h3r : (3 * H) ^ (9 / 32 : ℝ) = (3 : ℝ) ^ (9 / 32 : ℝ) * H ^ (9 / 32 : ℝ) :=
        Real.mul_rpow (by norm_num) hH0.le
      have h3le : (3 : ℝ) ^ (9 / 32 : ℝ) ≤ 3 := by
        calc (3 : ℝ) ^ (9 / 32 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 3 := Real.rpow_one 3
      have hHle : H ^ (9 / 32 : ℝ) ≤ H ^ (5 / 16 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
      rw [h3r] at hpow
      have h8 := pow_le_pow_left₀ hLam_pos.le hLam_le_log3H 8
      have h9 : Lam ^ 8 * Real.log (3 * H) ≤ (Real.log (3 * H)) ^ 9 := by
        calc Lam ^ 8 * Real.log (3 * H) ≤ (Real.log (3 * H)) ^ 8 * Real.log (3 * H) :=
              mul_le_mul_of_nonneg_right h8 (by linarith only [hlog3H_ge1])
          _ = (Real.log (3 * H)) ^ 9 := by ring
      have hprod := mul_le_mul h3le hHle (Real.rpow_nonneg hH0.le _) (by norm_num)
      calc Lam ^ 8 * Real.log (3 * H)
          ≤ (Real.log (3 * H)) ^ 9 := h9
        _ ≤ (32 : ℝ) ^ 9 * ((3 : ℝ) ^ (9 / 32 : ℝ) * H ^ (9 / 32 : ℝ)) := hpow
        _ ≤ (32 : ℝ) ^ 9 * (3 * H ^ (5 / 16 : ℝ)) := mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = 3 * (32 : ℝ) ^ 9 * H ^ (5 / 16 : ℝ) := by ring
    have hH11 : Lam ^ 2 * H ^ (11 / 16 : ℝ) ≤ 3 * (32 : ℝ) ^ 9 * H / (Lam ^ 6 * Real.log (3 * H)) := by
      rw [le_div_iff₀ (by positivity : 0 < Lam ^ 6 * Real.log (3 * H))]
      calc Lam ^ 2 * H ^ (11 / 16 : ℝ) * (Lam ^ 6 * Real.log (3 * H))
          = (Lam ^ 8 * Real.log (3 * H)) * H ^ (11 / 16 : ℝ) := by ring
        _ ≤ (3 * (32 : ℝ) ^ 9 * H ^ (5 / 16 : ℝ)) * H ^ (11 / 16 : ℝ) :=
            mul_le_mul_of_nonneg_right hlog9 (Real.rpow_nonneg hH0.le _)
        _ = 3 * (32 : ℝ) ^ 9 * (H ^ (5 / 16 : ℝ) * H ^ (11 / 16 : ℝ)) := by ring
        _ = 3 * (32 : ℝ) ^ 9 * H := by rw [← Real.rpow_add hH0]; norm_num
    have hmono := MeasureTheory.integral_mono (hconv_meas_bd D3 _ hD3_meas hMD3) (hD3Phi_int.mul_const (T ^ 2))
      fun x => mul_le_mul_of_nonneg_left (hTB_sq x) (sq_nonneg _)
    rw [MeasureTheory.integral_mul_const] at hmono
    have hD3_l2_nn : 0 ≤ ∫ x : AddCircle (1 : ℝ), ‖D3 x‖ ^ 2 ∂haarAddCircle :=
      MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    calc ∫ x : AddCircle (1 : ℝ), ‖D3Phi x‖ ^ 2 * ‖TB x‖ ^ 2 ∂haarAddCircle
        ≤ (∫ x : AddCircle (1 : ℝ), ‖D3Phi x‖ ^ 2 ∂haarAddCircle) * T ^ 2 := hmono
      _ ≤ ((625 * Lam ^ 2) * (500004 * H ^ (11 / 16 : ℝ))) * T ^ 2 := by
          refine mul_le_mul_of_nonneg_right (hconv3.trans ?_) (sq_nonneg T)
          refine mul_le_mul hK1_sq (hdiff3.trans ?_) hD3_l2_nn (by positivity)
          have : 500004 * (Q0 : ℝ) ^ 3 * Real.sqrt H = 500004 * ((Q0 : ℝ) ^ 3 * Real.sqrt H) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hQ3 (by norm_num)
      _ = 312502500 * T ^ 2 * (Lam ^ 2 * H ^ (11 / 16 : ℝ)) := by ring
      _ ≤ 312502500 * T ^ 2 * (3 * (32 : ℝ) ^ 9 * H / (Lam ^ 6 * Real.log (3 * H))) :=
          mul_le_mul_of_nonneg_left hH11 (by positivity)
      _ = 312502500 * (3 * (32 : ℝ) ^ 9) * H * T ^ 2 / (Lam ^ 6 * Real.log (3 * H)) := by ring
  -- Combine I1, I2, I3 and take square root
  have hIΔ : ∫ x : AddCircle (1 : ℝ), (fCS x) ^ 2 ∂haarAddCircle ≤
      C_I * H * T ^ 2 / (Lam ^ 6 * Real.log (3 * H)) := by
    calc ∫ x : AddCircle (1 : ℝ), (fCS x) ^ 2 ∂haarAddCircle
        ≤ 3 * ∫ x : AddCircle (1 : ℝ), ‖D1Phi x‖ ^ 2 * ‖TB x‖ ^ 2 ∂haarAddCircle +
          3 * ∫ x : AddCircle (1 : ℝ), ‖D2Phi x‖ ^ 2 * ‖TB x‖ ^ 2 ∂haarAddCircle +
          3 * ∫ x : AddCircle (1 : ℝ), ‖D3Phi x‖ ^ 2 * ‖TB x‖ ^ 2 ∂haarAddCircle := hI_split
      _ ≤ 3 * (17500 * C_tr * (16 * (8 : ℝ) ^ 8) * H * T ^ 2 / (Lam ^ 6 * Real.log (3 * H))) +
          3 * (8750 * C_hi * (Real.sqrt 2 * 3 * (832 : ℝ) ^ 13 + 32 * (8 : ℝ) ^ 8) * H * T ^ 2 / (Lam ^ 6 * Real.log (3 * H))) +
          3 * (312502500 * (3 * (32 : ℝ) ^ 9) * H * T ^ 2 / (Lam ^ 6 * Real.log (3 * H))) :=
          (add_le_add) (add_le_add (mul_le_mul_of_nonneg_left hI1 (by norm_num))
            (mul_le_mul_of_nonneg_left hI2 (by norm_num)))
            (mul_le_mul_of_nonneg_left hI3 (by norm_num))
      _ = C_I * H * T ^ 2 / (Lam ^ 6 * Real.log (3 * H)) := by dsimp only [C_I]; ring
  have hCS_prod :
      (∫ x : AddCircle (1 : ℝ), fCS x * gCS x ∂haarAddCircle) ^ 2 ≤
      (2 * Real.sqrt (C_I * C_E) * ((B : ℝ) / (B.totient : ℝ)) * h * T / Lam ^ 2) ^ 2 := by
    have h1 : (∫ x : AddCircle (1 : ℝ), (fCS x) ^ 2 ∂haarAddCircle) *
        (∫ x : AddCircle (1 : ℝ), (gCS x) ^ 2 ∂haarAddCircle) ≤
        (C_I * H * T ^ 2 / (Lam ^ 6 * Real.log (3 * H))) *
        (C_E * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * Lam ^ 2 * H * Real.log (3 * H)) :=
      mul_le_mul hIΔ hIE (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) (by positivity)
    have h2 : (C_I * H * T ^ 2 / (Lam ^ 6 * Real.log (3 * H))) *
        (C_E * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * Lam ^ 2 * H * Real.log (3 * H)) =
        (2 * Real.sqrt (C_I * C_E) * ((B : ℝ) / (B.totient : ℝ)) * h * T / Lam ^ 2) ^ 2 := by
      have hCI_nn : 0 ≤ C_I := by dsimp only [C_I]; positivity
      have hCE_nn : 0 ≤ C_E := by dsimp only [C_E]; positivity
      have hsq : Real.sqrt (C_I * C_E) ^ 2 = C_I * C_E := Real.sq_sqrt (mul_nonneg hCI_nn hCE_nn)
      have hlog_ne : Real.log (3 * H) ≠ 0 := by linarith only [hlog3H_ge1]
      have hpow_rhs : (2 * Real.sqrt (C_I * C_E) * ((B : ℝ) / (B.totient : ℝ)) * h * T / Lam ^ 2) ^ 2 =
          4 * (Real.sqrt (C_I * C_E) ^ 2) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * h ^ 2 * T ^ 2 / Lam ^ 4 := by ring
      rw [hpow_rhs, hsq]
      have hlog_cancel : Real.log (3 * H) / Real.log (3 * H) = 1 := div_self hlog_ne
      have hLam_cancel : Lam ^ 2 / Lam ^ 6 = 1 / Lam ^ 4 := by field_simp [hLam_pos.ne']
      calc (C_I * H * T ^ 2 / (Lam ^ 6 * Real.log (3 * H))) *
            (C_E * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * Lam ^ 2 * H * Real.log (3 * H))
          = C_I * C_E * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * H ^ 2 * T ^ 2 *
              (Lam ^ 2 / Lam ^ 6) * (Real.log (3 * H) / Real.log (3 * H)) := by ring
        _ = C_I * C_E * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (2 * h) ^ 2 * T ^ 2 * (1 / Lam ^ 4) * 1 := by
              rw [hLam_cancel, hlog_cancel]
        _ = 4 * (C_I * C_E) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * h ^ 2 * T ^ 2 / Lam ^ 4 := by ring
    exact hCS_sq.trans (h1.trans h2.le)
  have hRHS_nn : 0 ≤ 2 * Real.sqrt (C_I * C_E) * ((B : ℝ) / (B.totient : ℝ)) * h * T / Lam ^ 2 := by
    have hCI_nn : 0 ≤ C_I := by dsimp only [C_I]; positivity
    have hCE_nn : 0 ≤ C_E := by dsimp only [C_E]; positivity
    positivity
  have hfinal : ∫ x : AddCircle (1 : ℝ), fCS x * gCS x ∂haarAddCircle ≤
      2 * Real.sqrt (C_I * C_E) * ((B : ℝ) / (B.totient : ℝ)) * h * T / Lam ^ 2 := by
    have h_nn : 0 ≤ ∫ x : AddCircle (1 : ℝ), fCS x * gCS x ∂haarAddCircle :=
      MeasureTheory.integral_nonneg fun x => mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (by dsimp only [gCS]; positivity)
    have := Real.sqrt_le_sqrt hCS_prod
    rwa [Real.sqrt_sq h_nn, Real.sqrt_sq hRHS_nn] at this
  rw [hsum_int]
  exact hCS_norm.trans hfinal

end
end KcDeviationSpcV2
