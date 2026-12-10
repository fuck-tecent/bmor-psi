import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationWindowPowerManyPairs.Explicit

/-!
Smooth-window circle method under GRH for short windows of length W = M^beta
(beta > 11/20, covering 5/8 < beta < 1) along shifted prime powers M +- 2 r^d.
-/

open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase unitMean coefficient)
open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount
open SingleN2sSelberg
open scoped BigOperators Classical

noncomputable section

namespace KcWPM


-- =========================================================================
-- Section 5: Major-arc main term and singular series lower bound
-- =========================================================================

lemma coef_WΦ_sq (M n : ℕ) (W : ℝ) :
    (∫ α in (0 : ℝ)..1, WΦ M W α ^ 2 * phase (-((n : ℝ) * α))) = ((RΦ M W n : ℝ) : ℂ) := by
  classical
  have key : ∀ α : ℝ, WΦ M W α ^ 2 * phase (-((n : ℝ) * α)) =
      ∑ m₁ ∈ winI M W, ∑ m₂ ∈ winI M W,
        (((bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * KcNPS.w m₁) *
          (bumpW ((M : ℝ) / 2) W (m₂ : ℝ) * KcNPS.w m₂) : ℝ) : ℂ) *
        phase (((((m₁ : ℤ) + (m₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * α) := by
    intro α
    unfold WΦ
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    have harg : ((((m₁ : ℤ) + (m₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * α =
        (m₁ : ℝ) * α + ((m₂ : ℝ) * α + (-((n : ℝ) * α))) := by push_cast; ring
    rw [harg, phase_add, phase_add]
    push_cast; ring
  simp_rw [key]
  have hi1 : ∀ m₁ ∈ winI M W,
      IntervalIntegrable (fun α : ℝ => ∑ m₂ ∈ winI M W,
        (((bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * KcNPS.w m₁) *
          (bumpW ((M : ℝ) / 2) W (m₂ : ℝ) * KcNPS.w m₂) : ℝ) : ℂ) *
        phase (((((m₁ : ℤ) + (m₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * α)) volume 0 1 := fun m₁ _ =>
    (continuous_finsetSum _ fun m₂ _ => continuous_const.mul (KcNPS.coef_phase_cont _)).intervalIntegrable
      (μ := volume) 0 1
  rw [intervalIntegral.integral_finsetSum hi1]
  rw [show ((RΦ M W n : ℝ) : ℂ) = ∑ m₁ ∈ winI M W, ∑ m₂ ∈ winI M W,
      ((if m₁ + m₂ = n then
        (bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * KcNPS.w m₁) *
        (bumpW ((M : ℝ) / 2) W (m₂ : ℝ) * KcNPS.w m₂) else 0 : ℝ) : ℂ) by
    unfold RΦ; simp only [Complex.ofReal_sum]]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  have hi2 : ∀ m₂ ∈ winI M W,
      IntervalIntegrable (fun α : ℝ =>
        (((bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * KcNPS.w m₁) *
          (bumpW ((M : ℝ) / 2) W (m₂ : ℝ) * KcNPS.w m₂) : ℝ) : ℂ) *
        phase (((((m₁ : ℤ) + (m₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * α)) volume 0 1 := fun m₂ _ =>
    (continuous_const.mul (KcNPS.coef_phase_cont _)).intervalIntegrable (μ := volume) 0 1
  rw [intervalIntegral.integral_finsetSum hi2]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [intervalIntegral.integral_const_mul, KcNPS.coef_int]
  have hiff : ((m₁ : ℤ) + (m₂ : ℤ) - (n : ℤ) = 0) ↔ m₁ + m₂ = n := by omega
  by_cases h : m₁ + m₂ = n
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, mul_one]
  · rw [ite_eq_right (fun h0 => h (hiff.mp h0)), ite_eq_right h, mul_zero]; simp

lemma int_VΦ_sq_full (M n : ℕ) (W : ℝ) :
    (∫ η in (-(1 / 2 : ℝ))..(1 / 2), VΦ M W η ^ 2 * phase (-((n : ℝ) * η))) =
      ((convΦ M W n : ℝ) : ℂ) := by
  classical
  have key : ∀ η : ℝ, VΦ M W η ^ 2 * phase (-((n : ℝ) * η)) =
      ∑ m₁ ∈ winI M W, ∑ m₂ ∈ winI M W,
        ((bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * bumpW ((M : ℝ) / 2) W (m₂ : ℝ) : ℝ) : ℂ) *
        phase (((((m₁ : ℤ) + (m₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * η) := by
    intro η
    unfold VΦ
    rw [sq, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    have harg : ((((m₁ : ℤ) + (m₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * η =
        (m₁ : ℝ) * η + ((m₂ : ℝ) * η + (-((n : ℝ) * η))) := by push_cast; ring
    rw [harg, phase_add, phase_add]
    push_cast; ring
  simp_rw [key]
  have hi1 : ∀ m₁ ∈ winI M W,
      IntervalIntegrable (fun η : ℝ => ∑ m₂ ∈ winI M W,
        ((bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * bumpW ((M : ℝ) / 2) W (m₂ : ℝ) : ℝ) : ℂ) *
        phase (((((m₁ : ℤ) + (m₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * η)) volume (-(1 / 2)) (1 / 2) := fun m₁ _ =>
    (continuous_finsetSum _ fun m₂ _ => continuous_const.mul (KcNPS.coef_phase_cont _)).intervalIntegrable
      (μ := volume) _ _
  rw [intervalIntegral.integral_finsetSum hi1]
  rw [show ((convΦ M W n : ℝ) : ℂ) = ∑ m₁ ∈ winI M W, ∑ m₂ ∈ winI M W,
      ((if m₁ + m₂ = n then
        bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * bumpW ((M : ℝ) / 2) W (m₂ : ℝ) else 0 : ℝ) : ℂ) by
    unfold convΦ; simp only [Complex.ofReal_sum]]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  have hi2 : ∀ m₂ ∈ winI M W,
      IntervalIntegrable (fun η : ℝ =>
        ((bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * bumpW ((M : ℝ) / 2) W (m₂ : ℝ) : ℝ) : ℂ) *
        phase (((((m₁ : ℤ) + (m₂ : ℤ) - (n : ℤ) : ℤ) : ℝ)) * η)) volume (-(1 / 2)) (1 / 2) := fun m₂ _ =>
    (continuous_const.mul (KcNPS.coef_phase_cont _)).intervalIntegrable (μ := volume) _ _
  rw [intervalIntegral.integral_finsetSum hi2]
  refine Finset.sum_congr rfl fun m₂ _ => ?_
  rw [intervalIntegral.integral_const_mul, KcNPS.kern_harmonic]
  have hiff : ((m₁ : ℤ) + (m₂ : ℤ) - (n : ℤ) = 0) ↔ m₁ + m₂ = n := by omega
  by_cases h : m₁ + m₂ = n
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, mul_one]
  · rw [ite_eq_right (fun h0 => h (hiff.mp h0)), ite_eq_right h, mul_zero]; simp

lemma int_VΦ_sq_close {M n : ℕ} (hMeven : Even M) {W τ : ℝ} (hW : 1 ≤ W)
    (hWM : W + 2 ≤ (M : ℝ) / 2) (hτ0 : 0 < τ) (hτ2 : τ ≤ 1 / 2) :
    ‖(∫ η in (-τ)..τ, VΦ M W η ^ 2 * phase (-((n : ℝ) * η))) - ((convΦ M W n : ℝ) : ℂ)‖ ≤
      128 / τ := by
  let f : ℝ → ℂ := fun η => VΦ M W η ^ 2 * phase (-((n : ℝ) * η))
  have hf_cont : Continuous f := ((VΦ_continuous M W).pow 2).mul (KcNPS.assembly_phi_cont _)
  have hfull : (∫ η in (-(1 / 2 : ℝ))..(1 / 2), f η) = ((convΦ M W n : ℝ) : ℂ) :=
    int_VΦ_sq_full M n W
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) (-(1 / 2)) (-τ))
    (hf_cont.intervalIntegrable (μ := volume) (-τ) τ)
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) (-(1 / 2)) τ)
    (hf_cont.intervalIntegrable (μ := volume) τ (1 / 2))
  have hdiff : (∫ η in (-τ)..τ, f η) - ((convΦ M W n : ℝ) : ℂ) =
      -((∫ η in (-(1 / 2 : ℝ))..(-τ), f η) + (∫ η in τ..(1 / 2), f η)) := by
    rw [← hfull, ← hsp2, ← hsp1]; ring
  rw [hdiff, norm_neg]
  have htail_pos : ‖∫ η in τ..(1 / 2), f η‖ ≤ 64 / τ := by
    have hint_inv : IntervalIntegrable (fun η : ℝ => 64 / η ^ 2) volume τ (1 / 2) := by
      refine (ContinuousOn.div continuousOn_const (continuousOn_id.pow 2) fun η hη => ?_).intervalIntegrable_of_Icc hτ2
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hτ0 hη.1))
    have h1 := intervalIntegral.norm_integral_le_integral_norm hτ2 (μ := volume) (f := f)
    have h2 : (∫ η in τ..(1 / 2), ‖f η‖) ≤ ∫ η in τ..(1 / 2), 64 / η ^ 2 := by
      refine intervalIntegral.integral_mono_on hτ2
        (hf_cont.norm.intervalIntegrable (μ := volume) τ (1 / 2)) hint_inv fun η hη => ?_
      have hηpos : 0 < η := lt_of_lt_of_le hτ0 hη.1
      have hηabs : |η| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hη.2⟩
      dsimp only [f]
      rw [norm_mul, norm_pow, norm_phase, mul_one]
      have hdec := norm_VΦ_decay hMeven hW hWM hηpos.ne' hηabs
      rw [abs_of_pos hηpos] at hdec
      calc ‖VΦ M W η‖ ^ 2 ≤ (8 / η) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdec 2
        _ = 64 / η ^ 2 := by ring
    have hftc : (∫ η in τ..(1 / 2), 64 / η ^ 2) = 64 / τ - 128 := by
      have hderiv : ∀ η ∈ Set.uIcc τ (1 / 2),
          HasDerivAt (fun u : ℝ => -(64 / u)) (64 / η ^ 2) η := by
        intro η hη
        rw [Set.uIcc_of_le hτ2] at hη
        have hηne : η ≠ 0 := (lt_of_lt_of_le hτ0 hη.1).ne'
        have hinv := (hasDerivAt_inv hηne).const_mul (64 : ℝ)
        have hneg := hinv.neg
        refine (hneg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
          change -(64 / u) = -(64 * u⁻¹); ring)).congr_deriv ?_
        field_simp [hηne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv]
      ring
    linarith
  have htail_neg : ‖∫ η in (-(1 / 2 : ℝ))..(-τ), f η‖ ≤ 64 / τ := by
    have hcomp := intervalIntegral.integral_comp_neg (a := τ) (b := 1 / 2) f
    have hrew : (∫ η in (-(1 / 2 : ℝ))..(-τ), f η) = ∫ η in τ..(1 / 2), f (-η) := hcomp.symm
    rw [hrew]
    have hint_inv : IntervalIntegrable (fun η : ℝ => 64 / η ^ 2) volume τ (1 / 2) := by
      refine (ContinuousOn.div continuousOn_const (continuousOn_id.pow 2) fun η hη => ?_).intervalIntegrable_of_Icc hτ2
      exact pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le hτ0 hη.1))
    have h1 := intervalIntegral.norm_integral_le_integral_norm hτ2 (μ := volume) (f := fun η => f (-η))
    have h2 : (∫ η in τ..(1 / 2), ‖f (-η)‖) ≤ ∫ η in τ..(1 / 2), 64 / η ^ 2 := by
      refine intervalIntegral.integral_mono_on hτ2
        ((hf_cont.comp continuous_neg).norm.intervalIntegrable (μ := volume) τ (1 / 2)) hint_inv fun η hη => ?_
      have hηpos : 0 < η := lt_of_lt_of_le hτ0 hη.1
      have hηabs : |-η| ≤ 1 / 2 := by rw [abs_neg, abs_of_pos hηpos]; exact hη.2
      dsimp only [f]
      rw [norm_mul, norm_pow, norm_phase, mul_one]
      have hdec := norm_VΦ_decay hMeven hW hWM (neg_ne_zero.mpr hηpos.ne') hηabs
      rw [abs_neg, abs_of_pos hηpos] at hdec
      calc ‖VΦ M W (-η)‖ ^ 2 ≤ (8 / η) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdec 2
        _ = 64 / η ^ 2 := by ring
    have hftc : (∫ η in τ..(1 / 2), 64 / η ^ 2) = 64 / τ - 128 := by
      have hderiv : ∀ η ∈ Set.uIcc τ (1 / 2),
          HasDerivAt (fun u : ℝ => -(64 / u)) (64 / η ^ 2) η := by
        intro η hη
        rw [Set.uIcc_of_le hτ2] at hη
        have hηne : η ≠ 0 := (lt_of_lt_of_le hτ0 hη.1).ne'
        have hneg := ((hasDerivAt_inv hηne).const_mul (64 : ℝ)).neg
        refine (hneg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => by
          change -(64 / u) = -(64 * u⁻¹); ring)).congr_deriv ?_
        field_simp [hηne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv]
      ring
    linarith
  have htri := norm_add_le (∫ η in (-(1 / 2 : ℝ))..(-τ), f η) (∫ η in τ..(1 / 2), f η)
  have hadd : 64 / τ + 64 / τ = 128 / τ := by ring
  linarith only [htri, htail_pos, htail_neg, hadd]

/-- Major-arc Fourier coefficient of QmodΦ ^ 2: arcs are disjoint so cross terms vanish. -/
lemma coef_QmodΦ_sq (M Q n : ℕ) (W τ : ℝ) (hQ : 1 ≤ Q) (hτ : 0 < τ)
    (hsep : 2 * τ * (Q : ℝ) ^ 2 < 1) :
    (∫ α in (0 : ℝ)..1, QmodΦ M W Q τ α ^ 2 * phase (-((n : ℝ) * α))) =
      KcNPS.Tr Q n * ∫ η in (-τ)..τ, VΦ M W η ^ 2 * phase (-((n : ℝ) * η)) := by
  have hτ2 : τ < 1 / 2 := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hQ)
    nlinarith
  let ψ : ℝ → ℂ := fun η => if KcNPS.dZ η ≤ τ then VΦ M W η ^ 2 * phase (-((n : ℝ) * η)) else 0
  have hψ_per : Function.Periodic ψ 1 := by
    intro η
    dsimp only [ψ]
    have h1 : KcNPS.dZ (η + 1) = KcNPS.dZ η := by
      simpa using KcNPS.arcsplit_dZ_add_int η 1
    have h2 : VΦ M W (η + 1) = VΦ M W η := by simpa using VΦ_add_int M W η 1
    have h3 : phase (-((n : ℝ) * (η + 1))) = phase (-((n : ℝ) * η)) := by
      rw [show -((n : ℝ) * (η + 1)) = -((n : ℝ) * η) + ((-n : ℤ) : ℝ) by push_cast; ring,
        KcNPS.arcsplit_phase_add_int]
    rw [h1, h2, h3]
  have hψ_ii : ∀ a b : ℝ, IntervalIntegrable ψ volume a b := by
    intro a b
    have heq : ψ = Set.indicator {η : ℝ | KcNPS.dZ η ≤ τ} (fun η => VΦ M W η ^ 2 * phase (-((n : ℝ) * η))) := by
      funext η; dsimp only [ψ]; by_cases h : KcNPS.dZ η ≤ τ <;> simp [Set.indicator, h]
    rw [heq]
    have hm : MeasurableSet {η : ℝ | KcNPS.dZ η ≤ τ} :=
      measurableSet_le KcNPS.arcsplit_dZ_meas measurable_const
    have hc : IntervalIntegrable (fun η : ℝ => VΦ M W η ^ 2 * phase (-((n : ℝ) * η))) volume a b := by
      have hcont : Continuous (fun η : ℝ => VΦ M W η ^ 2 * phase (-((n : ℝ) * η))) :=
        ((VΦ_continuous M W).pow 2).mul (KcNPS.assembly_phi_cont (n : ℝ))
      exact hcont.intervalIntegrable (μ := volume) a b
    exact ⟨hc.1.indicator hm, hc.2.indicator hm⟩
  have hψ_int : ∀ c : ℝ, (∫ α in (0 : ℝ)..1, ψ (α - c)) =
      ∫ η in (-τ)..τ, VΦ M W η ^ 2 * phase (-((n : ℝ) * η)) := by
    intro c
    rw [intervalIntegral.integral_comp_sub_right, show (1 : ℝ) - c = (0 - c) + 1 by ring,
      hψ_per.intervalIntegral_add_eq (0 - c) (-(1 / 2)), show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hψ_ii (-(1 / 2)) (-τ)) (hψ_ii (-τ) (1 / 2)),
      ← intervalIntegral.integral_add_adjacent_intervals (hψ_ii (-τ) τ) (hψ_ii τ (1 / 2))]
    have hzero : ∀ x : ℝ, x ∈ Set.Ioc τ (1 / 2) → ψ x = 0 ∧ ψ (-x) = 0 := by
      intro x hx
      have hx1 : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
      have hnot : ¬ KcNPS.dZ x ≤ τ := by
        intro h
        have := KcNPS.arcsplit_dZ_small hτ2 hx1 h
        rw [abs_of_pos (by linarith [hx.1])] at this
        linarith [hx.1]
      exact ⟨by dsimp only [ψ]; rw [ite_eq_right hnot],
        by dsimp only [ψ]; rw [KcNPS.arcsplit_dZ_neg, ite_eq_right hnot]⟩
    have hR : (∫ η in τ..(1 / 2), ψ η) = 0 := by
      apply intervalIntegral.integral_zero_ae
      refine Filter.Eventually.of_forall fun x hx => ?_
      rw [Set.uIoc_of_le (by linarith)] at hx; exact (hzero x hx).1
    have hL : (∫ η in (-(1 / 2 : ℝ))..(-τ), ψ η) = 0 := by
      rw [← intervalIntegral.integral_comp_neg]
      apply intervalIntegral.integral_zero_ae
      refine Filter.Eventually.of_forall fun x hx => ?_
      rw [Set.uIoc_of_le (by linarith)] at hx; exact (hzero x hx).2
    have hM : (∫ η in (-τ)..τ, ψ η) = ∫ η in (-τ)..τ, VΦ M W η ^ 2 * phase (-((n : ℝ) * η)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (by linarith)] at hx
      have hdx : KcNPS.dZ x ≤ τ := (KcNPS.arcsplit_dZ_le x 0).trans (by simpa using abs_le.mpr ⟨hx.1, hx.2⟩)
      dsimp only [ψ]; rw [ite_eq_left hdx]
    rw [hR, hL, hM]; ring
  have hpt : ∀ α : ℝ, QmodΦ M W Q τ α ^ 2 * phase (-((n : ℝ) * α)) =
      ∑ q ∈ Finset.Icc 1 Q, ∑ a ∈ (Finset.range q).filter (fun a => a.Coprime q),
        (unitMean q a ^ 2 * phase (-(n : ℝ) * ((a : ℝ) / q))) * ψ (α - (a : ℝ) / q) := by
    intro α
    rw [sq]
    conv_lhs => rw [show QmodΦ M W Q τ α * QmodΦ M W Q τ α =
      QmodΦ M W Q τ α * KcNPS.arcSum Q τ α (VΦ M W) from rfl]
    unfold KcNPS.arcSum
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    dsimp only [ψ]
    by_cases h : KcNPS.dZ (α - (a : ℝ) / q) ≤ τ
    · obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
      obtain ⟨hal, hac⟩ := Finset.mem_filter.mp ha
      have hpin : QmodΦ M W Q τ α = unitMean q a * VΦ M W (α - (a : ℝ) / q) :=
        KcNPS.majorP_arcSum_single (VΦ M W) hsep hq1 hqQ (Finset.mem_range.mp hal) hac h
      rw [ite_eq_left h, ite_eq_left h, hpin]
      have hph : phase (-((n : ℝ) * α)) =
          phase (-(n : ℝ) * ((a : ℝ) / q)) * phase (-((n : ℝ) * (α - (a : ℝ) / q))) := by
        rw [← phase_add]; congr 1; ring
      rw [hph]; ring
    · rw [ite_eq_right h, ite_eq_right h]; simp
  have hii_shift : ∀ c : ℝ, IntervalIntegrable (fun α => ψ (α - c)) volume 0 1 := fun c => by
    have := (hψ_ii (0 - c) (1 - c)).comp_sub_right c
    simpa using this
  rw [intervalIntegral.integral_congr fun α _ => hpt α]
  rw [intervalIntegral.integral_finsetSum fun q _ => by
    have h := IntervalIntegrable.sum ((Finset.range q).filter (fun a => a.Coprime q))
      (fun a _ => (hii_shift ((a : ℝ) / q)).const_mul
        (unitMean q a ^ 2 * phase (-(n : ℝ) * ((a : ℝ) / q))))
    rw [Finset.sum_fn] at h; exact h]
  unfold KcNPS.Tr
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [intervalIntegral.integral_finsetSum fun a _ => (hii_shift _).const_mul _]
  rw [← Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.sum_centers_eq_coefficient q n,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [intervalIntegral.integral_const_mul, hψ_int]

lemma two_mul_C2_ge : (21 / 20 : ℝ) ≤ 2 * KcNPS.C2 := by
  rw [KcNPS.singbasic_C2_eq]
  have h := KcSq.kC2P_mul_le_kC2 9 (by norm_num)
  have h9 : KcSq.kC2P 9 = (3 / 4 : ℝ) * (15 / 16) * (35 / 36) := by
    unfold KcSq.kC2P
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, KcSq.kTwin]
    have hp0 : ¬ Nat.Prime 0 := by norm_num
    have hp1 : ¬ Nat.Prime 1 := by norm_num
    have hp3 : Nat.Prime 3 := by norm_num
    have hp4 : ¬ Nat.Prime 4 := by norm_num
    have hp5 : Nat.Prime 5 := by norm_num
    have hp6 : ¬ Nat.Prime 6 := by norm_num
    have hp7 : Nat.Prime 7 := by norm_num
    have hp8 : ¬ Nat.Prime 8 := by norm_num
    have hp9 : ¬ Nat.Prime 9 := by norm_num
    simp only [hp0, hp1, hp3, hp4, hp5, hp6, hp7, hp8, hp9]
    norm_num
  rw [h9] at h
  norm_num at h
  linarith

lemma maintermΦ_close (β : ℝ) (hβ1 : 11 / 20 < β) (hβ2 : β < 1) :
    ∃ M₀ : ℝ, 32 ≤ M₀ ∧ ∀ (M n : ℕ), Even M → Even n → M₀ ≤ (M : ℝ) →
      |(n : ℝ) - (M : ℝ)| ≤ (M : ℝ) ^ β / 16 →
      ‖(∫ α in (0 : ℝ)..1, QmodΦ M ((M : ℝ) ^ β) (KcNPS.Q0 M) (KcNPS.τ0 M ((M : ℝ) ^ β)) α ^ 2 *
          phase (-((n : ℝ) * α))) - ((KcNPS.S n * convΦ M ((M : ℝ) ^ β) n : ℝ) : ℂ)‖ ≤
        (M : ℝ) ^ β * (M : ℝ) ^ (-(1 / 1000 : ℝ)) := by
  obtain ⟨C1, hC1, hSle⟩ := KcNPS.S_le
  obtain ⟨C2', hC2', hT⟩ := KcNPS.sing_trunc
  have h3β : (0 : ℝ) < β - 3 / 200 := by linarith
  have h1mβ : (0 : ℝ) < 1 - β := by linarith
  have ev_all : ∀ᶠ m : ℝ in atTop,
      100 ≤ m ∧
      (10 : ℝ) ≤ m ^ (1 - β) ∧
      (4 : ℝ) ≤ m ^ (β - 3 / 200) ∧
      (4 : ℝ) ≤ m ^ (1 / 200 : ℝ) ∧
      (256 * (2 * C1 + 1) : ℝ) ≤ m ^ (3 / 1000 : ℝ) ∧
      (24 * C2' : ℝ) ≤ m ^ (1 / 2000 : ℝ) := by
    filter_upwards
      [eventually_ge_atTop (100 : ℝ),
       eventually_const_le_rpow 10 h1mβ,
       eventually_const_le_rpow 4 h3β,
       eventually_const_le_rpow 4 (by norm_num : (0 : ℝ) < 1 / 200),
       eventually_const_le_rpow (256 * (2 * C1 + 1)) (by norm_num : (0 : ℝ) < 3 / 1000),
       eventually_const_le_rpow (24 * C2') (by norm_num : (0 : ℝ) < 1 / 2000)]
      with m h1 h2 h3 h4 h5 h6
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp ev_all
  refine ⟨max M0 100, by linarith [le_max_right M0 100], fun M n hMeven hneven hM hn_close => ?_⟩
  set m : ℝ := (M : ℝ)
  obtain ⟨hm100, hm1β, hm3β, hm200, hbig1, hbig2⟩ := hM0 m (le_trans (le_max_left _ _) hM)
  have hm0 : 0 < m := by linarith
  have hm1 : 1 ≤ m := by linarith
  set W : ℝ := m ^ β
  have hWpos : 0 < W := Real.rpow_pos_of_pos hm0 β
  have hW1 : 1 ≤ W := Real.one_le_rpow hm1 (by linarith)
  have hWx : W ≤ m / 10 := by
    have hmul : W * m ^ (1 - β) = m := by
      dsimp only [W]; rw [← Real.rpow_add hm0, add_sub_cancel, Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left hm1β hWpos.le]
  have hWM : W + 2 ≤ m / 2 := by linarith
  set Q : ℕ := KcNPS.Q0 M
  set τ : ℝ := KcNPS.τ0 M W
  have hQ_ge1 : 1 ≤ Q := by dsimp only [Q, KcNPS.Q0]; exact Nat.le_floor (by push_cast; linarith)
  have hQ_le : (Q : ℝ) ≤ m ^ (1 / 200 : ℝ) := Nat.floor_le (by positivity)
  have hQ_ge_half : m ^ (1 / 200 : ℝ) / 2 ≤ (Q : ℝ) := by
    have hlt : m ^ (1 / 200 : ℝ) < (Q : ℝ) + 1 := Nat.lt_floor_add_one (m ^ (1 / 200 : ℝ))
    linarith
  have hτ_pos : 0 < τ := by dsimp only [τ, KcNPS.τ0]; positivity
  have hsep : 2 * τ * (Q : ℝ) ^ 2 < 1 := by
    have hQ2 : (Q : ℝ) ^ 2 ≤ m ^ (1 / 100 : ℝ) := by
      calc (Q : ℝ) ^ 2 ≤ (m ^ (1 / 200 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 2
        _ = m ^ (1 / 100 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]; norm_num
    have hnum : 2 * m ^ (1 / 200 : ℝ) * m ^ (1 / 100 : ℝ) = 2 * m ^ (3 / 200 : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hm0]; norm_num
    have hdiv : m ^ (3 / 200 : ℝ) / W = (m ^ (β - 3 / 200))⁻¹ := by
      dsimp only [W]; rw [← Real.rpow_sub hm0, ← Real.rpow_neg hm0.le]; congr 1; ring
    dsimp only [τ, KcNPS.τ0]
    calc 2 * (m ^ (1 / 200 : ℝ) / W) * (Q : ℝ) ^ 2
        ≤ 2 * (m ^ (1 / 200 : ℝ) / W) * m ^ (1 / 100 : ℝ) := by gcongr
      _ = 2 * (m ^ (3 / 200 : ℝ) / W) := by
          rw [show 2 * (m ^ (1 / 200 : ℝ) / W) * m ^ (1 / 100 : ℝ) =
            (2 * m ^ (1 / 200 : ℝ) * m ^ (1 / 100 : ℝ)) / W by ring, hnum]; ring
      _ = 2 * (m ^ (β - 3 / 200))⁻¹ := by rw [hdiv]
      _ < 1 := by rw [mul_inv_lt_iff₀ (by positivity), one_mul]; linarith
  have hτ2 : τ ≤ 1 / 2 := by
    have hQ2 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hQ_ge1)
    nlinarith
  have hn_bounds : m / 2 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * m := by
    have := abs_le.mp hn_close; exact ⟨by linarith, by linarith⟩
  have hn2 : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ (n : ℝ) by linarith)
  rw [coef_QmodΦ_sq M Q n W τ hQ_ge1 hτ_pos hsep]
  set I := ∫ η in (-τ)..τ, VΦ M W η ^ 2 * phase (-((n : ℝ) * η))
  have hI_close : ‖I - ((convΦ M W n : ℝ) : ℂ)‖ ≤ 128 * W * m ^ (-(1 / 200 : ℝ)) := by
    refine (int_VΦ_sq_close hMeven hW1 hWM hτ_pos hτ2).trans_eq ?_
    dsimp only [τ, KcNPS.τ0, m]
    rw [Real.rpow_neg (by linarith : (0 : ℝ) ≤ (M : ℝ))]; field_simp [hWpos.ne']
  have hn_pow : (n : ℝ) ^ (1 / 1000 : ℝ) ≤ 2 * m ^ (1 / 1000 : ℝ) := by
    calc (n : ℝ) ^ (1 / 1000 : ℝ) ≤ (2 * m) ^ (1 / 1000 : ℝ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hn_bounds.2 (by norm_num)
      _ = (2 : ℝ) ^ (1 / 1000 : ℝ) * m ^ (1 / 1000 : ℝ) := Real.mul_rpow (by norm_num) hm0.le
      _ ≤ 2 * m ^ (1 / 1000 : ℝ) := by
          gcongr
          calc (2 : ℝ) ^ (1 / 1000 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one 2
  have hsqQ : m ^ (1 / 400 : ℝ) / 2 ≤ Real.sqrt (Q : ℝ) := by
    have h1 : Real.sqrt (m ^ (1 / 200 : ℝ) / 2) ≤ Real.sqrt (Q : ℝ) := Real.sqrt_le_sqrt hQ_ge_half
    have h2 : m ^ (1 / 400 : ℝ) / 2 ≤ Real.sqrt (m ^ (1 / 200 : ℝ) / 2) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hm0.le,
        show (1 / 200 : ℝ) * (1 / 2) = 1 / 400 by norm_num]
      apply div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by norm_num))
      have : Real.sqrt 2 ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
      have h4 : Real.sqrt 4 = 2 := by norm_num
      linarith
    linarith
  have hTr_close : ‖KcNPS.Tr Q n - ((KcNPS.S n : ℝ) : ℂ)‖ ≤ m ^ (-(1 / 1000 : ℝ)) / 6 := by
    have h1 := hT n Q hn2 hneven hQ_ge1
    refine h1.trans ?_
    have hsqQ_pos : 0 < Real.sqrt (Q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hQ_ge1)
    calc C2' * (n : ℝ) ^ (1 / 1000 : ℝ) / Real.sqrt (Q : ℝ)
        ≤ C2' * (2 * m ^ (1 / 1000 : ℝ)) / (m ^ (1 / 400 : ℝ) / 2) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hn_pow hC2'.le) (by positivity) hsqQ
      _ = (4 * C2') * m ^ (-(3 / 2000 : ℝ)) := by
          rw [show C2' * (2 * m ^ (1 / 1000 : ℝ)) / (m ^ (1 / 400 : ℝ) / 2) =
            (4 * C2') * (m ^ (1 / 1000 : ℝ) / m ^ (1 / 400 : ℝ)) by ring, ← Real.rpow_sub hm0]
          congr 2; norm_num
      _ ≤ (m ^ (1 / 2000 : ℝ) / 6) * m ^ (-(3 / 2000 : ℝ)) := by
          have : 4 * C2' ≤ m ^ (1 / 2000 : ℝ) / 6 := by linarith
          gcongr
      _ = m ^ (-(1 / 1000 : ℝ)) / 6 := by
          rw [div_mul_eq_mul_div, ← Real.rpow_add hm0]; congr 2; norm_num
  have hS0 : 0 ≤ KcNPS.S n := le_trans (by linarith [KcNPS.C2_pos]) (KcNPS.S_ge n)
  have hS_le : KcNPS.S n ≤ 2 * C1 * m ^ (1 / 1000 : ℝ) := by
    refine (hSle n (by omega)).trans ?_
    calc C1 * (n : ℝ) ^ (1 / 1000 : ℝ) ≤ C1 * (2 * m ^ (1 / 1000 : ℝ)) :=
          mul_le_mul_of_nonneg_left hn_pow hC1.le
      _ = 2 * C1 * m ^ (1 / 1000 : ℝ) := by ring
  have hTr_norm : ‖KcNPS.Tr Q n‖ ≤ (2 * C1 + 1) * m ^ (1 / 1000 : ℝ) := by
    have hm_neg1 : m ^ (-(1 / 1000 : ℝ)) / 6 ≤ 1 := by
      have : m ^ (-(1 / 1000 : ℝ)) ≤ 1 :=
        (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : -(1 / 1000 : ℝ) ≤ 0)).trans_eq (Real.rpow_zero m)
      linarith
    have hsplit : KcNPS.Tr Q n = ((KcNPS.S n : ℝ) : ℂ) + (KcNPS.Tr Q n - ((KcNPS.S n : ℝ) : ℂ)) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hS0]
    have h1m : (1 : ℝ) ≤ m ^ (1 / 1000 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
    nlinarith
  have hconv_le : |convΦ M W n| ≤ 3 * W := by
    have hnn : 0 ≤ convΦ M W n := by
      unfold convΦ
      refine Finset.sum_nonneg fun m₁ _ => Finset.sum_nonneg fun m₂ _ => ?_
      split_ifs
      · exact mul_nonneg (bump_nonneg _) (bump_nonneg _)
      · exact le_rfl
    rw [abs_of_nonneg hnn]
    unfold convΦ
    calc ∑ m₁ ∈ winI M W, ∑ m₂ ∈ winI M W,
            (if m₁ + m₂ = n then bumpW (m / 2) W (m₁ : ℝ) * bumpW (m / 2) W (m₂ : ℝ) else 0)
        ≤ ∑ m₁ ∈ winI M W, (1 : ℝ) := by
          refine Finset.sum_le_sum fun m₁ _ => ?_
          by_cases hle : m₁ ≤ n
          · by_cases hmem : n - m₁ ∈ winI M W
            · rw [Finset.sum_eq_single (n - m₁)]
              · rw [ite_eq_left (Nat.add_sub_of_le hle)]
                exact (mul_le_mul (bump_le_one _) (bump_le_one _) (bump_nonneg _) zero_le_one).trans_eq (one_mul 1)
              · intro m₂ _ hne; rw [ite_eq_right (by omega)]
              · intro habs; exact absurd hmem habs
            · rw [Finset.sum_eq_zero]
              · exact zero_le_one
              · intro m₂ hm₂
                rw [ite_eq_right (fun heq => hmem (by convert hm₂ using 1; omega))]
          · rw [Finset.sum_eq_zero]
            · exact zero_le_one
            · intro m₂ _; rw [ite_eq_right (by omega)]
      _ = ((winI M W).card : ℝ) := by simp
      _ ≤ 3 * W := by
          unfold winI; rw [Nat.card_Icc]
          have hc : M / 2 + ⌊W⌋₊ + 1 - (M / 2 - ⌊W⌋₊) ≤ 2 * ⌊W⌋₊ + 1 := by omega
          have hcr : ((M / 2 + ⌊W⌋₊ + 1 - (M / 2 - ⌊W⌋₊) : ℕ) : ℝ) ≤ 2 * (⌊W⌋₊ : ℝ) + 1 := by exact_mod_cast hc
          linarith [Nat.floor_le hWpos.le]
  have hdecomp : KcNPS.Tr Q n * I - ((KcNPS.S n * convΦ M W n : ℝ) : ℂ) =
      KcNPS.Tr Q n * (I - ((convΦ M W n : ℝ) : ℂ)) +
      (KcNPS.Tr Q n - ((KcNPS.S n : ℝ) : ℂ)) * ((convΦ M W n : ℝ) : ℂ) := by push_cast; ring
  rw [hdecomp]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hP1 : ‖KcNPS.Tr Q n‖ * ‖I - ((convΦ M W n : ℝ) : ℂ)‖ ≤ W * m ^ (-(1 / 1000 : ℝ)) / 2 := by
    calc ‖KcNPS.Tr Q n‖ * ‖I - ((convΦ M W n : ℝ) : ℂ)‖
        ≤ ((2 * C1 + 1) * m ^ (1 / 1000 : ℝ)) * (128 * W * m ^ (-(1 / 200 : ℝ))) :=
          mul_le_mul hTr_norm hI_close (norm_nonneg _) (by positivity)
      _ = (256 * (2 * C1 + 1)) * (m ^ (1 / 1000 : ℝ) * m ^ (-(1 / 200 : ℝ))) * W / 2 := by ring
      _ ≤ m ^ (3 / 1000 : ℝ) * (m ^ (1 / 1000 : ℝ) * m ^ (-(1 / 200 : ℝ))) * W / 2 := by gcongr
      _ = W * m ^ (-(1 / 1000 : ℝ)) / 2 := by
          rw [← Real.rpow_add hm0, ← Real.rpow_add hm0]
          have : (3 / 1000 : ℝ) + (1 / 1000 + -(1 / 200)) = -(1 / 1000) := by norm_num
          rw [this]; ring
  have hP2 : ‖KcNPS.Tr Q n - ((KcNPS.S n : ℝ) : ℂ)‖ * |convΦ M W n| ≤ W * m ^ (-(1 / 1000 : ℝ)) / 2 := by
    calc ‖KcNPS.Tr Q n - ((KcNPS.S n : ℝ) : ℂ)‖ * |convΦ M W n|
        ≤ (m ^ (-(1 / 1000 : ℝ)) / 6) * (3 * W) :=
          mul_le_mul hTr_close hconv_le (abs_nonneg _) (by positivity)
      _ = W * m ^ (-(1 / 1000 : ℝ)) / 2 := by ring
  linarith

-- =========================================================================
-- Section 6: Dualization for both signs, prs.card lower bound, main theorem
-- =========================================================================

def Kplus (M d : ℕ) (B : Finset ℕ) (α : ℝ) : ℂ :=
  ∑ r ∈ B, phase (-(((M + 2 * r ^ d : ℕ) : ℝ) * α))

lemma Kplus_cont (M d : ℕ) (B : Finset ℕ) : Continuous (Kplus M d B) := by
  unfold Kplus phase; fun_prop

lemma norm_Kplus_eq_norm_Kfun (M d : ℕ) (B : Finset ℕ) (hB : ∀ r ∈ B, 2 * r ^ d ≤ M) (α : ℝ) :
    ‖Kplus M d B α‖ = ‖KcNPS.Kfun M d B α‖ := by
  rw [KcNPS.energy_norm_K M d B hB α]
  have h1 : Kplus M d B α = phase (-((M : ℝ) * α)) *
      ∑ r ∈ B, phase (-((r ^ d : ℕ) : ℝ) * (2 * α)) := by
    unfold Kplus
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← phase_add]
    congr 1; push_cast; ring
  rw [h1, norm_mul, norm_phase, one_mul]

lemma sum_devΦ_eq_integral (M d : ℕ) (W : ℝ) (B : Finset ℕ) (plus : Bool) :
    (∫ α in (0 : ℝ)..1, DΦ M W α * (if plus then Kplus M d B α else KcNPS.Kfun M d B α)) =
      ∑ r ∈ B,
        (((RΦ M W (if plus then M + 2 * r ^ d else M - 2 * r ^ d) : ℝ) : ℂ) -
          ∫ α in (0 : ℝ)..1,
            QmodΦ M W (KcNPS.Q0 M) (KcNPS.τ0 M W) α ^ 2 *
              phase (-(((if plus then M + 2 * r ^ d else M - 2 * r ^ d : ℕ) : ℝ) * α))) := by
  classical
  have expand : ∀ α : ℝ,
      DΦ M W α * (if plus then Kplus M d B α else KcNPS.Kfun M d B α) =
      ∑ r ∈ B,
        (WΦ M W α ^ 2 * phase (-(((if plus then M + 2 * r ^ d else M - 2 * r ^ d : ℕ) : ℝ) * α)) -
         QmodΦ M W (KcNPS.Q0 M) (KcNPS.τ0 M W) α ^ 2 *
           phase (-(((if plus then M + 2 * r ^ d else M - 2 * r ^ d : ℕ) : ℝ) * α))) := by
    intro α
    cases plus <;> simp only [Bool.false_eq_true, ↓reduceIte, Kplus, KcNPS.Kfun, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun r _ => by unfold DΦ; ring
    · refine Finset.sum_congr rfl fun r _ => by unfold DΦ; ring
  have hQ_bdd : ∃ C : ℝ, ∀ α : ℝ, ‖QmodΦ M W (KcNPS.Q0 M) (KcNPS.τ0 M W) α ^ 2‖ ≤ C := by
    obtain ⟨C1, hC1⟩ := KcNPS.assembly_arcSum_bdd (KcNPS.Q0 M) (KcNPS.τ0 M W) (VΦ M W)
      ((winI M W).card : ℝ) fun η => by
        unfold VΦ
        calc ‖∑ m ∈ winI M W, (bumpW ((M : ℝ) / 2) W (m : ℝ) : ℂ) * phase ((m : ℝ) * η)‖
            ≤ ∑ m ∈ winI M W, ‖(bumpW ((M : ℝ) / 2) W (m : ℝ) : ℂ) * phase ((m : ℝ) * η)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _m ∈ winI M W, (1 : ℝ) := Finset.sum_le_sum fun m _ => by
              rw [norm_mul, norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
              exact abs_bump_le_one _
          _ = ((winI M W).card : ℝ) := by simp
    refine ⟨C1 ^ 2, fun α => ?_⟩
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC1 α) 2
  obtain ⟨CQ, hCQ⟩ := hQ_bdd
  have hQ_ii : IntervalIntegrable (fun α => QmodΦ M W (KcNPS.Q0 M) (KcNPS.τ0 M W) α ^ 2) volume 0 1 :=
    KcNPS.assembly_ii_bdd _ ((QmodΦ_measurable M _ W _).pow_const 2) CQ hCQ 0 1
  have i1 : ∀ r : ℕ, IntervalIntegrable
      (fun α => WΦ M W α ^ 2 * phase (-(((if plus then M + 2 * r ^ d else M - 2 * r ^ d : ℕ) : ℝ) * α)))
      volume 0 1 := fun r =>
    (((WΦ_continuous M W).pow 2).mul (KcNPS.assembly_phi_cont _)).intervalIntegrable (μ := volume) 0 1
  have i2 : ∀ r : ℕ, IntervalIntegrable
      (fun α => QmodΦ M W (KcNPS.Q0 M) (KcNPS.τ0 M W) α ^ 2 *
        phase (-(((if plus then M + 2 * r ^ d else M - 2 * r ^ d : ℕ) : ℝ) * α)))
      volume 0 1 := fun r =>
    hQ_ii.mul_continuousOn (KcNPS.assembly_phi_cont _).continuousOn
  rw [intervalIntegral.integral_congr fun α _ => expand α,
    intervalIntegral.integral_finsetSum fun r _ => (i1 r).sub (i2 r)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [intervalIntegral.integral_sub (i1 r) (i2 r), coef_WΦ_sq]

lemma RΦ_le_pair_card {M n : ℕ} (hMeven : Even M) {W : ℝ} (hW : 1 ≤ W) (hWM : W + 2 ≤ (M : ℝ) / 2)
    (hnM : n ≤ 2 * M) (hM2 : 2 ≤ M) :
    RΦ M W n ≤ (Real.log (3 * (M : ℝ))) ^ 2 *
      (((Finset.range (n + 1)).filter (fun p : ℕ =>
        Nat.Prime p ∧ |(p : ℝ) - (M : ℝ) / 2| ≤ W ∧ Nat.Prime (n - p) ∧
        |((n - p : ℕ) : ℝ) - (M : ℝ) / 2| ≤ W)).card : ℝ) := by
  have hMhalf : ((M / 2 : ℕ) : ℝ) = (M : ℝ) / 2 := by
    obtain ⟨k, rfl⟩ := hMeven
    have : (k + k) / 2 = k := by omega
    rw [this]; push_cast; ring
  have hF_le : (⌊W⌋₊ : ℝ) ≤ W := Nat.floor_le (by linarith)
  have hM2F : ⌊W⌋₊ ≤ M / 2 := by
    have : (⌊W⌋₊ : ℝ) ≤ ((M / 2 : ℕ) : ℝ) := by rw [hMhalf]; linarith
    exact_mod_cast this
  have hmem_abs : ∀ m ∈ winI M W, |(m : ℝ) - (M : ℝ) / 2| ≤ W := by
    intro m hm
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hm
    have h1r : ((M / 2 - ⌊W⌋₊ : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    have h2r : (m : ℝ) ≤ ((M / 2 + ⌊W⌋₊ : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Nat.cast_sub hM2F, hMhalf] at h1r
    rw [Nat.cast_add, hMhalf] at h2r
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  set Pset := (Finset.range (n + 1)).filter (fun p : ℕ =>
    Nat.Prime p ∧ |(p : ℝ) - (M : ℝ) / 2| ≤ W ∧ Nat.Prime (n - p) ∧
    |((n - p : ℕ) : ℝ) - (M : ℝ) / 2| ≤ W)
  have hlog_pos : 0 ≤ Real.log (3 * (M : ℝ)) := by
    have h2M : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    exact Real.log_nonneg (by linarith)
  have hterm_le : ∀ m₁ ∈ winI M W,
      (∑ m₂ ∈ winI M W, if m₁ + m₂ = n then
        (bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * KcNPS.w m₁) *
        (bumpW ((M : ℝ) / 2) W (m₂ : ℝ) * KcNPS.w m₂) else 0) ≤
      if m₁ ∈ Pset then (Real.log (3 * (M : ℝ))) ^ 2 else 0 := by
    intro m₁ hm₁
    by_cases hle : m₁ ≤ n
    · by_cases hmem2 : n - m₁ ∈ winI M W
      · rw [Finset.sum_eq_single (n - m₁)]
        · rw [ite_eq_left (Nat.add_sub_of_le hle)]
          by_cases hpr : Nat.Prime m₁ ∧ Nat.Prime (n - m₁)
          · have hm1_P : m₁ ∈ Pset := Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), hpr.1, hmem_abs m₁ hm₁, hpr.2, hmem_abs (n - m₁) hmem2⟩
            rw [ite_eq_left hm1_P]
            have hw1 : bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * KcNPS.w m₁ ≤ Real.log (3 * (M : ℝ)) := by
              unfold KcNPS.w; rw [ite_eq_left hpr.1]
              have hl : Real.log (m₁ : ℝ) ≤ Real.log (3 * (M : ℝ)) :=
                Real.log_le_log (by exact_mod_cast hpr.1.pos) (by exact_mod_cast (by omega : m₁ ≤ 3 * M))
              exact (mul_le_of_le_one_left (Real.log_nonneg (by exact_mod_cast hpr.1.one_lt.le))
                (bump_le_one _)).trans hl
            have hw2 : bumpW ((M : ℝ) / 2) W ((n - m₁ : ℕ) : ℝ) * KcNPS.w (n - m₁) ≤ Real.log (3 * (M : ℝ)) := by
              unfold KcNPS.w; rw [ite_eq_left hpr.2]
              have hl : Real.log ((n - m₁ : ℕ) : ℝ) ≤ Real.log (3 * (M : ℝ)) :=
                Real.log_le_log (by exact_mod_cast hpr.2.pos) (by exact_mod_cast (by omega : n - m₁ ≤ 3 * M))
              exact (mul_le_of_le_one_left (Real.log_nonneg (by exact_mod_cast hpr.2.one_lt.le))
                (bump_le_one _)).trans hl
            have hnn1 : 0 ≤ bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * KcNPS.w m₁ :=
              mul_nonneg (bump_nonneg _) (KcNPS.reduce_w_nonneg m₁)
            have hnn2 : 0 ≤ bumpW ((M : ℝ) / 2) W ((n - m₁ : ℕ) : ℝ) * KcNPS.w (n - m₁) :=
              mul_nonneg (bump_nonneg _) (KcNPS.reduce_w_nonneg (n - m₁))
            calc _ ≤ Real.log (3 * (M : ℝ)) * Real.log (3 * (M : ℝ)) := mul_le_mul hw1 hw2 hnn2 hlog_pos
              _ = (Real.log (3 * (M : ℝ))) ^ 2 := (sq _).symm
          · have hzero : (bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * KcNPS.w m₁) *
                (bumpW ((M : ℝ) / 2) W ((n - m₁ : ℕ) : ℝ) * KcNPS.w (n - m₁)) = 0 := by
              by_cases hp1 : Nat.Prime m₁
              · have hp2 : ¬ Nat.Prime (n - m₁) := fun h => hpr ⟨hp1, h⟩
                unfold KcNPS.w; rw [ite_eq_right hp2]; simp
              · unfold KcNPS.w; rw [ite_eq_right hp1]; simp
            rw [hzero]; split_ifs <;> positivity
        · intro m₂ _ hne; rw [ite_eq_right (by omega)]
        · intro habs; exact absurd hmem2 habs
      · rw [Finset.sum_eq_zero]
        · split_ifs <;> positivity
        · intro m₂ hm₂
          rw [ite_eq_right (fun heq => hmem2 (by convert hm₂ using 1; omega))]
    · rw [Finset.sum_eq_zero]
      · split_ifs <;> positivity
      · intro m₂ _; rw [ite_eq_right (by omega)]
  unfold RΦ
  calc ∑ m₁ ∈ winI M W, ∑ m₂ ∈ winI M W,
          (if m₁ + m₂ = n then
            (bumpW ((M : ℝ) / 2) W (m₁ : ℝ) * KcNPS.w m₁) *
            (bumpW ((M : ℝ) / 2) W (m₂ : ℝ) * KcNPS.w m₂) else 0)
      ≤ ∑ m₁ ∈ winI M W, (if m₁ ∈ Pset then (Real.log (3 * (M : ℝ))) ^ 2 else 0) :=
        Finset.sum_le_sum hterm_le
    _ = ∑ _m₁ ∈ (winI M W).filter (fun m => m ∈ Pset), (Real.log (3 * (M : ℝ))) ^ 2 := by
        rw [Finset.sum_filter]
    _ = (((winI M W).filter (fun m => m ∈ Pset)).card : ℝ) * (Real.log (3 * (M : ℝ))) ^ 2 := by simp
    _ ≤ (Pset.card : ℝ) * (Real.log (3 * (M : ℝ))) ^ 2 := by
        gcongr
        exact fun m hm => (Finset.mem_filter.mp hm).2
    _ = (Real.log (3 * (M : ℝ))) ^ 2 * (Pset.card : ℝ) := mul_comm _ _

set_option maxHeartbeats 1200000 in
/-- Core power-saving exception bound for ANY d ≥ 2, 11/20 < β < 1, shiftPow ≥ 5. -/
theorem window_power_many_pairs_core (d : ℕ) (hd : 2 ≤ d) (β : ℝ) (hβ1 : 11 / 20 < β) (hβ2 : β < 1)
    (shiftPow : ℕ) (hshift : 5 ≤ shiftPow) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ M₀ : ℝ, 32 ≤ M₀ ∧ ∀ (M : ℕ), Even M → M₀ ≤ (M : ℝ) →
      let ℓ := Real.log (3 * (M : ℝ))
      let W := (M : ℝ) ^ β
      let Y := ((2 : ℝ) ^ (-(d : ℝ) - (shiftPow : ℝ)) * W) ^ (1 / (d : ℝ))
      let prs := KcNPS.prs Y
      let good := fun (r : ℕ) => ∀ (n : ℕ), (n = M - 2 * r ^ d ∨ n = M + 2 * r ^ d) →
        W / ℓ ^ 2 < (((Finset.range (n + 1)).filter (fun p : ℕ =>
          Nat.Prime p ∧ |(p : ℝ) - (M : ℝ) / 2| ≤ W ∧ Nat.Prime (n - p) ∧
          |((n - p : ℕ) : ℝ) - (M : ℝ) / 2| ≤ W)).card : ℝ)
      ((prs.filter (fun r : ℕ => ¬ good r)).card : ℝ) ≤ Y * (M : ℝ) ^ (-κ) := by
  classical
  obtain ⟨j, hj, hEj⟩ := KcNPS.energyK d hd
  obtain ⟨Cu, hCu, hEu⟩ := hEj (1 / 2400) (by norm_num)
  obtain ⟨ML, hML32, hL1⟩ := L1DΦ β hβ1 hβ2
  obtain ⟨MD, hMD32, hsupD⟩ := supDΦ β hβ1 hβ2
  obtain ⟨Mm, hMm32, hmain⟩ := maintermΦ_close β hβ1 hβ2
  set p : ℕ := 2 * j - 1
  have hp2 : 2 * j = p + 1 := by omega
  have hpj : ((p + 1 : ℕ) : ℝ) = 2 * (j : ℝ) := by rw [← hp2]; push_cast; ring
  set κ : ℝ := 1 / (4800 * (j : ℝ))
  have hκpos : 0 < κ := by dsimp only [κ]; positivity
  set Kconst : ℝ := 2 * (120 : ℝ) ^ p * Cu * (2 : ℝ) ^ (d + shiftPow) *
      (3 : ℝ) ^ (p + 1) * (3 : ℝ) ^ (1 / 2400 : ℝ) * (8 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (p + 1)
  have hKpos : 0 < Kconst := by dsimp only [Kconst]; positivity
  have h1mβ : (0 : ℝ) < 1 - β := by linarith
  have ev_neg : ∀ᶠ m : ℝ in atTop, m ^ (-(1 / 1000 : ℝ)) ≤ 1 / 8 := by
    have h := (tendsto_order.1 (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 1000))).2
      (1 / 8) (by norm_num)
    filter_upwards [h] with m hm; exact hm.le
  have ev_clean : ∀ᶠ m : ℝ in atTop,
      max (max ML MD) (max Mm 1000) ≤ m ∧
      (10 : ℝ) ≤ m ^ (1 - β) ∧
      (100 : ℝ) ≤ m ^ β ∧
      m ^ (-(1 / 1000 : ℝ)) ≤ 1 / 8 ∧
      Kconst * (Real.log m + 1) ^ (2 * p) ≤ m ^ (1 / 1200 : ℝ) := by
    filter_upwards
      [eventually_ge_atTop (max (max ML MD) (max Mm 1000)),
       eventually_const_le_rpow 10 h1mβ,
       eventually_const_le_rpow 100 (by linarith : (0 : ℝ) < β),
       ev_neg,
       eventually_log_pow_le_rpow Kconst (2 * p) (by norm_num : (0 : ℝ) < 1 / 1200)]
      with m h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp ev_clean
  refine ⟨κ, hκpos, max M0 1000, by linarith [le_max_right M0 1000], fun M hMeven hM => ?_⟩
  dsimp only
  set m : ℝ := (M : ℝ)
  obtain ⟨hm_max, hm1β, hmW100, hm1000, hKlog⟩ := hM0 m (le_trans (le_max_left _ _) hM)
  have hmML : ML ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm_max
  have hmMD : MD ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm_max
  have hmMm : Mm ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm_max
  have hm1000_ge : 1000 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm_max
  have hm0 : 0 < m := by linarith
  have hm1 : 1 ≤ m := by linarith
  have hM2 : 2 ≤ M := Nat.cast_le.mp (show ((2 : ℕ) : ℝ) ≤ (M : ℝ) by push_cast; dsimp only [m] at *; linarith)
  have hLpos : 0 < Real.log m := Real.log_pos (by linarith)
  set W : ℝ := m ^ β
  have hWpos : 0 < W := by linarith
  have hW1 : 1 ≤ W := by linarith
  have hWx : W ≤ m / 10 := by
    have hmul : W * m ^ (1 - β) = m := by
      dsimp only [W]; rw [← Real.rpow_add hm0, add_sub_cancel, Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_left hm1β hWpos.le]
  have hWM : W + 2 ≤ m / 2 := by linarith
  set Y : ℝ := ((2 : ℝ) ^ (-(d : ℝ) - (shiftPow : ℝ)) * W) ^ (1 / (d : ℝ))
  have hY0 : 0 ≤ Y := Real.rpow_nonneg (by positivity) _
  have hYd : Y ^ d * (2 : ℝ) ^ (d + shiftPow) = W := by
    have hc : (2 : ℝ) ^ (-(d : ℝ) - (shiftPow : ℝ)) * (2 : ℝ) ^ (d + shiftPow) = 1 := by
      have : -(d : ℝ) - (shiftPow : ℝ) = -((d + shiftPow : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]
      exact inv_mul_cancel₀ (by positivity)
    dsimp only [Y]
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    calc (2 : ℝ) ^ (-(d : ℝ) - (shiftPow : ℝ)) * W * (2 : ℝ) ^ (d + shiftPow)
        = ((2 : ℝ) ^ (-(d : ℝ) - (shiftPow : ℝ)) * (2 : ℝ) ^ (d + shiftPow)) * W := by ring
      _ = W := by rw [hc, one_mul]
  -- Bound the bad set for each sign (plus = false: M - 2 r^d; plus = true: M + 2 r^d)
  have hbad_sign : ∀ (plus : Bool),
      (((KcNPS.prs Y).filter (fun r => RΦ M W (if plus then M + 2 * r ^ d else M - 2 * r ^ d) ≤ W)).card : ℝ) ≤
        Y * m ^ (-κ) / 2 := by
    intro plus
    set B : Finset ℕ := (KcNPS.prs Y).filter (fun r =>
      RΦ M W (if plus then M + 2 * r ^ d else M - 2 * r ^ d) ≤ W)
    by_contra hN
    push Not at hN
    have hne : B.Nonempty := by
      rw [← Finset.card_pos]
      have : (0 : ℝ) < (B.card : ℝ) := lt_of_le_of_lt (by positivity) hN
      exact_mod_cast this
    obtain ⟨r0, hr0⟩ := hne
    have hmemB : ∀ r ∈ B, r ∈ Finset.Icc 1 ⌊2 * Y⌋₊ ∧ (r : ℝ) ≤ 2 * Y ∧ r.Prime ∧
        RΦ M W (if plus then M + 2 * r ^ d else M - 2 * r ^ d) ≤ W := by
      intro r hr
      have h1 := Finset.mem_filter.mp hr
      have h2 := Finset.mem_filter.mp h1.1
      exact ⟨h2.1, h2.2.2.1, h2.2.2.2, h1.2⟩
    have hY1 : 1 ≤ Y := by
      obtain ⟨_, h2, hpr, _⟩ := hmemB r0 hr0
      have : (2 : ℝ) ≤ r0 := by exact_mod_cast hpr.two_le
      linarith
    have hYM : Y ≤ m := by
      have a1 : Y ≤ Y ^ d := le_self_pow₀ hY1 (by omega)
      have a2 : (1 : ℝ) ≤ (2 : ℝ) ^ (d + shiftPow) := one_le_pow₀ (by norm_num)
      have a3 : Y ^ d ≤ Y ^ d * (2 : ℝ) ^ (d + shiftPow) := le_mul_of_one_le_right (by positivity) a2
      linarith
    have h2rd : ∀ r ∈ B, 2 * (r : ℝ) ^ d ≤ W / 16 ∧ 2 * r ^ d ≤ M := by
      intro r hr
      obtain ⟨_, hrY, _, _⟩ := hmemB r hr
      have hrd : (r : ℝ) ^ d ≤ (2 : ℝ) ^ d * Y ^ d := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hrY d
      have h2s : (32 : ℝ) ≤ (2 : ℝ) ^ shiftPow := by
        calc (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ shiftPow := pow_le_pow_right₀ (by norm_num) hshift
      have hW_ge : 32 * ((2 : ℝ) ^ d * Y ^ d) ≤ W := by
        rw [← hYd, pow_add]
        have : Y ^ d * ((2 : ℝ) ^ d * (2 : ℝ) ^ shiftPow) = (2 : ℝ) ^ shiftPow * ((2 : ℝ) ^ d * Y ^ d) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right h2s (by positivity)
      have h16 : 2 * (r : ℝ) ^ d ≤ W / 16 := by linarith
      have hMle : 2 * r ^ d ≤ M := by
        have hcast : ((2 * r ^ d : ℕ) : ℝ) ≤ (M : ℝ) := by push_cast; dsimp only [m] at *; linarith
        exact Nat.cast_le.mp hcast
      exact ⟨h16, hMle⟩
    -- Per-r lower bound: W / 8 ≤ -(RΦ - main_int.re)
    have hlow : ∀ r ∈ B, W / 8 ≤
        (∫ α in (0 : ℝ)..1, QmodΦ M W (KcNPS.Q0 M) (KcNPS.τ0 M W) α ^ 2 *
          phase (-(((if plus then M + 2 * r ^ d else M - 2 * r ^ d : ℕ) : ℝ) * α))).re -
        RΦ M W (if plus then M + 2 * r ^ d else M - 2 * r ^ d) := by
      intro r hr
      set n : ℕ := if plus then M + 2 * r ^ d else M - 2 * r ^ d
      have hRle : RΦ M W n ≤ W := (hmemB r hr).2.2.2
      have h2r := h2rd r hr
      have hn_even : Even n := by
        cases plus
        · dsimp only [n]; exact (Nat.even_sub h2r.2).2 (iff_of_true hMeven (even_two_mul _))
        · dsimp only [n]; exact hMeven.add (even_two_mul _)
      have hn_close : |(n : ℝ) - m| ≤ W / 16 := by
        cases plus
        · dsimp only [n]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [Nat.cast_sub h2r.2]; push_cast
          rw [show (M : ℝ) - 2 * (r : ℝ) ^ d - m = -(2 * (r : ℝ) ^ d) by dsimp only [m]; ring,
            abs_neg, abs_of_nonneg (by positivity)]
          exact h2r.1
        · dsimp only [n]; simp only [↓reduceIte]; push_cast
          rw [show (M : ℝ) + 2 * (r : ℝ) ^ d - m = 2 * (r : ℝ) ^ d by dsimp only [m]; ring,
            abs_of_nonneg (by positivity)]
          exact h2r.1
      have hconv := convΦ_ge hMeven (by linarith) hWM hn_close
      have hSge : (21 / 20 : ℝ) ≤ KcNPS.S n := le_trans two_mul_C2_ge (KcNPS.S_ge n)
      have hSconv : (5 / 4 : ℝ) * W ≤ KcNPS.S n * convΦ M W n := by
        have h1 : (21 / 20 : ℝ) * ((5 / 4 : ℝ) * W - 1) ≤ KcNPS.S n * convΦ M W n :=
          mul_le_mul hSge hconv (by linarith) (by positivity)
        linarith
      have hmt := hmain M n hMeven hn_even hmMm hn_close
      have hre := (Complex.abs_re_le_norm _).trans hmt
      have hre_eq : ((∫ α in (0 : ℝ)..1, QmodΦ M W (KcNPS.Q0 M) (KcNPS.τ0 M W) α ^ 2 *
          phase (-((n : ℝ) * α))) - ((KcNPS.S n * convΦ M W n : ℝ) : ℂ)).re =
          (∫ α in (0 : ℝ)..1, QmodΦ M W (KcNPS.Q0 M) (KcNPS.τ0 M W) α ^ 2 *
          phase (-((n : ℝ) * α))).re - KcNPS.S n * convΦ M W n := by
        simp [Complex.sub_re]
      rw [hre_eq] at hre
      have hsm : W * m ^ (-(1 / 1000 : ℝ)) ≤ W / 8 := by
        have := mul_le_mul_of_nonneg_left hm1000 hWpos.le; linarith
      have hab := abs_le.mp (hre.trans hsm)
      linarith
    -- Dualize over B against K = if plus then Kplus else Kfun
    have hsum1 := Finset.card_nsmul_le_sum B _ (W / 8) hlow
    rw [nsmul_eq_mul] at hsum1
    let Kpoly : ℝ → ℂ := fun α => if plus then Kplus M d B α else KcNPS.Kfun M d B α
    have hre_sum : (∑ r ∈ B,
        ((∫ α in (0 : ℝ)..1, QmodΦ M W (KcNPS.Q0 M) (KcNPS.τ0 M W) α ^ 2 *
          phase (-(((if plus then M + 2 * r ^ d else M - 2 * r ^ d : ℕ) : ℝ) * α))).re -
        RΦ M W (if plus then M + 2 * r ^ d else M - 2 * r ^ d))) =
        ((-1 : ℂ) * ∫ α in (0 : ℝ)..1, DΦ M W α * Kpoly α).re := by
      rw [sum_devΦ_eq_integral M d W B plus, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun r _ => by simp [Complex.sub_re]
    have hnorm_dual : ((-1 : ℂ) * ∫ α in (0 : ℝ)..1, DΦ M W α * Kpoly α).re ≤
        ∫ α in (0 : ℝ)..1, ‖DΦ M W α‖ * ‖Kpoly α‖ := by
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_neg, norm_one, one_mul]
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq ?_)
      simp only [norm_mul]
    have hb_le : (B.card : ℝ) * (W / 8) ≤ ∫ α in (0 : ℝ)..1, ‖DΦ M W α‖ * ‖Kpoly α‖ := by linarith
    have hK_cont : Continuous Kpoly := by
      cases plus
      · exact KcNPS.assembly_K_cont M d B
      · exact Kplus_cont M d B
    have hDii : IntervalIntegrable (DΦ M W) volume 0 1 :=
      KcNPS.assembly_ii_bdd _ (DΦ_measurable M W) _ (fun α => hsupD M α hMeven hmMD) 0 1
    have hDn : IntervalIntegrable (fun α => ‖DΦ M W α‖) volume 0 1 := hDii.norm
    have hDK : IntervalIntegrable (fun α => ‖DΦ M W α‖ * ‖Kpoly α‖) volume 0 1 :=
      hDn.mul_continuousOn hK_cont.norm.continuousOn
    have hKp : IntervalIntegrable (fun α => ‖Kpoly α‖ ^ (p + 1)) volume 0 1 :=
      (hK_cont.norm.pow _).intervalIntegrable (μ := volume) 0 1
    have hpt_y : ∀ l : ℝ, 0 < l →
        (∫ α in (0 : ℝ)..1, ‖DΦ M W α‖ * ‖Kpoly α‖) * l ^ p ≤
          l ^ (p + 1) * (∫ α in (0 : ℝ)..1, ‖DΦ M W α‖) +
            W ^ 2 * m ^ (-(1 / 600 : ℝ)) * ∫ α in (0 : ℝ)..1, ‖Kpoly α‖ ^ (p + 1) := by
      intro l hl
      rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hDn.const_mul _) (hKp.const_mul _)]
      refine intervalIntegral.integral_mono_on zero_le_one (hDK.mul_const _)
        ((hDn.const_mul _).add (hKp.const_mul _)) fun α _ => ?_
      have y := KcNPS.assembly_young_pt (p + 1) (by omega) ‖Kpoly α‖ l (norm_nonneg _) hl
      rw [Nat.add_sub_cancel] at y
      have hD := hsupD M α hMeven hmMD
      have hK0 : 0 ≤ ‖Kpoly α‖ ^ (p + 1) := pow_nonneg (norm_nonneg _) _
      calc ‖DΦ M W α‖ * ‖Kpoly α‖ * l ^ p = ‖DΦ M W α‖ * (‖Kpoly α‖ * l ^ p) := by ring
        _ ≤ ‖DΦ M W α‖ * (l ^ (p + 1) + ‖Kpoly α‖ ^ (p + 1)) :=
            mul_le_mul_of_nonneg_left y (norm_nonneg _)
        _ = l ^ (p + 1) * ‖DΦ M W α‖ + ‖DΦ M W α‖ * ‖Kpoly α‖ ^ (p + 1) := by ring
        _ ≤ l ^ (p + 1) * ‖DΦ M W α‖ + W ^ 2 * m ^ (-(1 / 600 : ℝ)) * ‖Kpoly α‖ ^ (p + 1) := by
            have := mul_le_mul_of_nonneg_right hD hK0; linarith
    have hL1b := hL1 M hMeven hmML
    have hsubI : B ⊆ Finset.Icc 1 ⌊2 * Y⌋₊ := fun r hr => (hmemB r hr).1
    have hEb_Kfun := hEu M ⌊2 * Y⌋₊ B hsubI (fun r hr => (h2rd r hr).2)
    have hEb : (∫ α in (0 : ℝ)..1, ‖Kpoly α‖ ^ (p + 1)) ≤
        Cu * ((⌊2 * Y⌋₊ : ℝ) + 1) ^ ((2 * (j : ℝ)) - d + 1 / 2400) := by
      have hcongr : (∫ α in (0 : ℝ)..1, ‖Kpoly α‖ ^ (p + 1)) =
          ∫ α in (0 : ℝ)..1, ‖KcNPS.Kfun M d B α‖ ^ (2 * j) := by
        rw [hp2]
        refine intervalIntegral.integral_congr fun α _ => ?_
        cases plus
        · rfl
        · dsimp only [Kpoly]; simp only [↓reduceIte]
          rw [norm_Kplus_eq_norm_Kfun M d B (fun r hr => (h2rd r hr).2) α]
      rw [hcongr]; exact hEb_Kfun
    set Z : ℝ := (⌊2 * Y⌋₊ : ℝ) + 1
    have hZpos : 0 < Z := by dsimp only [Z]; positivity
    have hZle : Z ≤ 3 * Y := by dsimp only [Z]; linarith [Nat.floor_le (show 0 ≤ 2 * Y by positivity)]
    have hapos : 0 < 60 * W * Real.log m ^ 2 := by positivity
    have hSD0 : 0 ≤ W ^ 2 * m ^ (-(1 / 600 : ℝ)) := by positivity
    have hRHS_nn : 0 ≤ W ^ 2 * m ^ (-(1 / 600 : ℝ)) * (Cu * Z ^ ((2 * (j : ℝ)) - d + 1 / 2400)) :=
      mul_nonneg hSD0 (mul_nonneg hCu.le (Real.rpow_nonneg hZpos.le _))
    have hyg := KcNPS.young_absorb j hj ((B.card : ℝ) * (W / 8)) (60 * W * Real.log m ^ 2)
      (W ^ 2 * m ^ (-(1 / 600 : ℝ)) * (Cu * Z ^ ((2 * (j : ℝ)) - d + 1 / 2400)))
      (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hWpos.le (by norm_num))) hapos hRHS_nn fun l hl => by
        rw [hp2]
        calc (B.card : ℝ) * (W / 8) * l ^ p
            ≤ (∫ α in (0 : ℝ)..1, ‖DΦ M W α‖ * ‖Kpoly α‖) * l ^ p :=
              mul_le_mul_of_nonneg_right hb_le (pow_nonneg hl.le _)
          _ ≤ _ := hpt_y l hl
          _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hL1b (pow_nonneg hl.le _))
              (mul_le_mul_of_nonneg_left hEb hSD0)
    rw [hp2] at hyg
    -- Algebraic contradiction from hyg and hN: B.card > Y * m^(-κ) / 2
    have hZge : Y ≤ Z := by
      dsimp only [Z]
      have := Nat.lt_floor_add_one (2 * Y)
      linarith
    have hZpow : Z ^ ((2 * (j : ℝ)) - d + 1 / 2400) ≤
        (3 : ℝ) ^ (p + 1) * (3 : ℝ) ^ (1 / 2400 : ℝ) * Y ^ (p + 1) *
        (2 : ℝ) ^ (d + shiftPow) / W * m ^ (1 / 2400 : ℝ) := by
      have hsplit : Z ^ ((2 * (j : ℝ)) - d + 1 / 2400) =
          Z ^ (2 * (j : ℝ) + 1 / 2400) / Z ^ (d : ℝ) := by
        rw [← Real.rpow_sub hZpos]; congr 1; ring
      rw [hsplit]
      have hnum : Z ^ (2 * (j : ℝ) + 1 / 2400) ≤
          (3 : ℝ) ^ (p + 1) * (3 : ℝ) ^ (1 / 2400 : ℝ) * Y ^ (p + 1) * m ^ (1 / 2400 : ℝ) := by
        have hpos_e : 0 ≤ 2 * (j : ℝ) + 1 / 2400 := by positivity
        calc Z ^ (2 * (j : ℝ) + 1 / 2400)
            ≤ (3 * Y) ^ (2 * (j : ℝ) + 1 / 2400) := Real.rpow_le_rpow hZpos.le hZle hpos_e
          _ = (3 * Y) ^ (2 * (j : ℝ)) * (3 * Y) ^ (1 / 2400 : ℝ) := Real.rpow_add (by positivity) _ _
          _ = (3 * Y) ^ (p + 1) * ((3 : ℝ) ^ (1 / 2400 : ℝ) * Y ^ (1 / 2400 : ℝ)) := by
              rw [← hpj, Real.rpow_natCast, Real.mul_rpow (by norm_num) hY0]
          _ ≤ (3 * Y) ^ (p + 1) * ((3 : ℝ) ^ (1 / 2400 : ℝ) * m ^ (1 / 2400 : ℝ)) := by
              have : Y ^ (1 / 2400 : ℝ) ≤ m ^ (1 / 2400 : ℝ) :=
                Real.rpow_le_rpow hY0 hYM (by norm_num)
              gcongr
          _ = (3 : ℝ) ^ (p + 1) * (3 : ℝ) ^ (1 / 2400 : ℝ) * Y ^ (p + 1) * m ^ (1 / 2400 : ℝ) := by
              rw [mul_pow]; ring
      have hden : Y ^ d ≤ Z ^ (d : ℝ) := by
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ hY0 hZge d
      have hYd_pos : 0 < Y ^ d := pow_pos (by linarith) d
      calc Z ^ (2 * (j : ℝ) + 1 / 2400) / Z ^ (d : ℝ)
          ≤ ((3 : ℝ) ^ (p + 1) * (3 : ℝ) ^ (1 / 2400 : ℝ) * Y ^ (p + 1) * m ^ (1 / 2400 : ℝ)) / Y ^ d :=
            div_le_div₀ (by positivity) hnum hYd_pos hden
        _ = (3 : ℝ) ^ (p + 1) * (3 : ℝ) ^ (1 / 2400 : ℝ) * Y ^ (p + 1) *
              (2 : ℝ) ^ (d + shiftPow) / W * m ^ (1 / 2400 : ℝ) := by
            rw [← hYd]
            have h2pos : (0 : ℝ) < (2 : ℝ) ^ (d + shiftPow) := by positivity
            field_simp [hYd_pos.ne', h2pos.ne']
    -- Plug hZpow into hyg and cancel W ^ (p + 1) and Y ^ (p + 1)
    have hlog_le : Real.log m ≤ Real.log m + 1 := by linarith
    have hlog2p : (Real.log m ^ 2) ^ p ≤ (Real.log m + 1) ^ (2 * p) := by
      rw [← pow_mul]
      exact pow_le_pow_left₀ hLpos.le hlog_le (2 * p)
    have h_hyg_rhs : 2 * (2 * (60 * W * Real.log m ^ 2)) ^ p *
        (W ^ 2 * m ^ (-(1 / 600 : ℝ)) * (Cu * Z ^ ((2 * (j : ℝ)) - d + 1 / 2400))) ≤
        W ^ (p + 1) * Y ^ (p + 1) * (Kconst * (Real.log m + 1) ^ (2 * p)) *
          m ^ (-(1 / 800 : ℝ)) / ((8 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (p + 1)) := by
      have h1 : 2 * (2 * (60 * W * Real.log m ^ 2)) ^ p *
          (W ^ 2 * m ^ (-(1 / 600 : ℝ)) * (Cu * Z ^ ((2 * (j : ℝ)) - d + 1 / 2400))) ≤
          2 * (120 * W * Real.log m ^ 2) ^ p *
          (W ^ 2 * m ^ (-(1 / 600 : ℝ)) * (Cu * ((3 : ℝ) ^ (p + 1) * (3 : ℝ) ^ (1 / 2400 : ℝ) *
            Y ^ (p + 1) * (2 : ℝ) ^ (d + shiftPow) / W * m ^ (1 / 2400 : ℝ)))) := by
        have he120 : 2 * (60 * W * Real.log m ^ 2) = 120 * W * Real.log m ^ 2 := by ring
        rw [he120]
        gcongr
      refine h1.trans ?_
      have hpow_m : m ^ (-(1 / 600 : ℝ)) * m ^ (1 / 2400 : ℝ) = m ^ (-(1 / 800 : ℝ)) := by
        rw [← Real.rpow_add hm0]; congr 1; norm_num
      have hrew : 2 * (120 * W * Real.log m ^ 2) ^ p *
          (W ^ 2 * m ^ (-(1 / 600 : ℝ)) * (Cu * ((3 : ℝ) ^ (p + 1) * (3 : ℝ) ^ (1 / 2400 : ℝ) *
            Y ^ (p + 1) * (2 : ℝ) ^ (d + shiftPow) / W * m ^ (1 / 2400 : ℝ)))) =
          W ^ (p + 1) * Y ^ (p + 1) * (Kconst * (Real.log m ^ 2) ^ p) *
            (m ^ (-(1 / 600 : ℝ)) * m ^ (1 / 2400 : ℝ)) / ((8 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (p + 1)) := by
        dsimp only [Kconst]
        rw [mul_pow, mul_pow, pow_succ W p]
        field_simp [hWpos.ne']
      rw [hrew, hpow_m]
      gcongr
    have h_hyg_rhs2 : W ^ (p + 1) * Y ^ (p + 1) * (Kconst * (Real.log m + 1) ^ (2 * p)) *
        m ^ (-(1 / 800 : ℝ)) / ((8 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (p + 1)) ≤
        W ^ (p + 1) * Y ^ (p + 1) * m ^ (-(1 / 2400 : ℝ)) / ((8 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (p + 1)) := by
      have h1 : (Kconst * (Real.log m + 1) ^ (2 * p)) * m ^ (-(1 / 800 : ℝ)) ≤ m ^ (-(1 / 2400 : ℝ)) := by
        calc (Kconst * (Real.log m + 1) ^ (2 * p)) * m ^ (-(1 / 800 : ℝ))
            ≤ m ^ (1 / 1200 : ℝ) * m ^ (-(1 / 800 : ℝ)) :=
              mul_le_mul_of_nonneg_right hKlog (by positivity)
          _ = m ^ (-(1 / 2400 : ℝ)) := by rw [← Real.rpow_add hm0]; congr 1; norm_num
      have h2 : W ^ (p + 1) * Y ^ (p + 1) * (Kconst * (Real.log m + 1) ^ (2 * p)) *
          m ^ (-(1 / 800 : ℝ)) =
          W ^ (p + 1) * Y ^ (p + 1) * ((Kconst * (Real.log m + 1) ^ (2 * p)) * m ^ (-(1 / 800 : ℝ))) := by ring
      rw [h2]
      gcongr
    have h_hyg_lhs : (Y * m ^ (-κ) / 2) ^ (p + 1) * (W / 8) ^ (p + 1) <
        ((B.card : ℝ) * (W / 8)) ^ (p + 1) := by
      rw [← mul_pow]
      have hmul_lt : Y * m ^ (-κ) / 2 * (W / 8) < (B.card : ℝ) * (W / 8) :=
        mul_lt_mul_of_pos_right hN (by positivity)
      exact pow_lt_pow_left₀ hmul_lt (by positivity) (by omega)
    have h_lhs_eq : (Y * m ^ (-κ) / 2) ^ (p + 1) * (W / 8) ^ (p + 1) =
        W ^ (p + 1) * Y ^ (p + 1) * m ^ (-(1 / 2400 : ℝ)) / ((8 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (p + 1)) := by
      have hm_κ : (m ^ (-κ)) ^ (p + 1) = m ^ (-(1 / 2400 : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le, hpj]
        congr 1
        dsimp only [κ]
        have hjne : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
        field_simp [hjne]; ring
      rw [div_pow, mul_pow, div_pow, hm_κ]; ring
    have hcontra : (Y * m ^ (-κ) / 2) ^ (p + 1) * (W / 8) ^ (p + 1) <
        (Y * m ^ (-κ) / 2) ^ (p + 1) * (W / 8) ^ (p + 1) :=
      calc (Y * m ^ (-κ) / 2) ^ (p + 1) * (W / 8) ^ (p + 1)
          < ((B.card : ℝ) * (W / 8)) ^ (p + 1) := h_hyg_lhs
        _ ≤ 2 * (2 * (60 * W * Real.log m ^ 2)) ^ p *
            (W ^ 2 * m ^ (-(1 / 600 : ℝ)) * (Cu * Z ^ ((2 * (j : ℝ)) - d + 1 / 2400))) := hyg
        _ ≤ W ^ (p + 1) * Y ^ (p + 1) * (Kconst * (Real.log m + 1) ^ (2 * p)) *
            m ^ (-(1 / 800 : ℝ)) / ((8 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (p + 1)) := h_hyg_rhs
        _ ≤ W ^ (p + 1) * Y ^ (p + 1) * m ^ (-(1 / 2400 : ℝ)) /
            ((8 : ℝ) ^ (p + 1) * (2 : ℝ) ^ (p + 1)) := h_hyg_rhs2
        _ = (Y * m ^ (-κ) / 2) ^ (p + 1) * (W / 8) ^ (p + 1) := h_lhs_eq.symm
    exact lt_irrefl _ hcontra
  -- Combine both signs and connect RΦ M W n > W to good r
  have hsub_bad : (KcNPS.prs Y).filter (fun r => ¬ ∀ (n : ℕ), (n = M - 2 * r ^ d ∨ n = M + 2 * r ^ d) →
      W / (Real.log (3 * m)) ^ 2 < (((Finset.range (n + 1)).filter (fun p : ℕ =>
        Nat.Prime p ∧ |(p : ℝ) - m / 2| ≤ W ∧ Nat.Prime (n - p) ∧
        |((n - p : ℕ) : ℝ) - m / 2| ≤ W)).card : ℝ)) ⊆
      ((KcNPS.prs Y).filter (fun r => RΦ M W (M - 2 * r ^ d) ≤ W)) ∪
      ((KcNPS.prs Y).filter (fun r => RΦ M W (M + 2 * r ^ d) ≤ W)) := by
    intro r hr
    obtain ⟨hrprs, hnotgood⟩ := Finset.mem_filter.mp hr
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra hboth
    push Not at hboth
    have hgt_m : W < RΦ M W (M - 2 * r ^ d) := hboth.1 hrprs
    have hgt_p : W < RΦ M W (M + 2 * r ^ d) := hboth.2 hrprs
    apply hnotgood
    intro n hn
    have hrY : (r : ℝ) ≤ 2 * Y := (Finset.mem_filter.mp hrprs).2.2.1
    have h2rd_le : 2 * (r : ℝ) ^ d ≤ W := by
      have hrd : (r : ℝ) ^ d ≤ (2 : ℝ) ^ d * Y ^ d := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hrY d
      have h2s : (2 : ℝ) ≤ (2 : ℝ) ^ shiftPow := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ shiftPow := pow_le_pow_right₀ (by norm_num) (by omega)
      have hW_ge : 2 * ((2 : ℝ) ^ d * Y ^ d) ≤ W := by
        rw [← hYd, pow_add]
        have : Y ^ d * ((2 : ℝ) ^ d * (2 : ℝ) ^ shiftPow) = (2 : ℝ) ^ shiftPow * ((2 : ℝ) ^ d * Y ^ d) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right h2s (by positivity)
      linarith
    have hnM : n ≤ 2 * M := by
      rcases hn with rfl | rfl
      · omega
      · have : ((M + 2 * r ^ d : ℕ) : ℝ) ≤ ((2 * M : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
    have hRgt : W < RΦ M W n := by
      rcases hn with rfl | rfl
      · exact hgt_m
      · exact hgt_p
    have hRle := RΦ_le_pair_card hMeven hW1 hWM hnM hM2
    have hℓpos : 0 < Real.log (3 * m) := Real.log_pos (by linarith)
    rw [div_lt_iff₀ (pow_pos hℓpos 2)]
    linarith
  have hcard_le : (((KcNPS.prs Y).filter (fun r => ¬ ∀ (n : ℕ), (n = M - 2 * r ^ d ∨ n = M + 2 * r ^ d) →
      W / (Real.log (3 * m)) ^ 2 < (((Finset.range (n + 1)).filter (fun p : ℕ =>
        Nat.Prime p ∧ |(p : ℝ) - m / 2| ≤ W ∧ Nat.Prime (n - p) ∧
        |((n - p : ℕ) : ℝ) - m / 2| ≤ W)).card : ℝ))).card : ℝ) ≤
      (((KcNPS.prs Y).filter (fun r => RΦ M W (M - 2 * r ^ d) ≤ W)).card : ℝ) +
      (((KcNPS.prs Y).filter (fun r => RΦ M W (M + 2 * r ^ d) ≤ W)).card : ℝ) := by
    have h1 := (Finset.card_le_card hsub_bad).trans (Finset.card_union_le _ _)
    exact_mod_cast h1
  have hbF := hbad_sign false
  have hbT := hbad_sign true
  simp only [Bool.false_eq_true, ↓reduceIte] at hbF
  simp only [↓reduceIte] at hbT
  linarith

/-- Lower bound on the number of primes in the interval (Y, 2Y] from GrhProgressionError at q = 1, a = 1. -/
theorem prs_card_lower_bound :
    ∃ Y₀ : ℝ, 4 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → Y / (2 * Real.log (2 * Y)) ≤ ((KcNPS.prs Y).card : ℝ) := by
  obtain ⟨Cg, hCg, hGrh⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  have ev_Y : ∀ᶠ Y : ℝ in atTop,
      4 ≤ Y ∧
      16 * (Cg + 2) * (Real.log Y + 1) ^ 2 ≤ Y ^ (1 / 4 : ℝ) ∧
      (4 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
    filter_upwards
      [eventually_ge_atTop (4 : ℝ),
       eventually_log_pow_le_rpow (16 * (Cg + 2)) 2 (by norm_num : (0 : ℝ) < 1 / 4),
       eventually_const_le_rpow 4 (by norm_num : (0 : ℝ) < 1 / 4)]
      with Y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨Y1, hY1⟩ := Filter.eventually_atTop.mp ev_Y
  refine ⟨max Y1 4, le_max_right _ _, fun Y hY => ?_⟩
  obtain ⟨hY4, hlogY, hY14⟩ := hY1 Y (le_trans (le_max_left _ _) hY)
  have hYpos : 0 < Y := by linarith
  have hY1' : 1 ≤ Y := by linarith
  set X₁ : ℕ := ⌊Y⌋₊
  set X₂ : ℕ := ⌊2 * Y⌋₊
  have hX1_ge : 2 ≤ X₁ := Nat.le_floor (by push_cast; linarith)
  have hX2_ge : 2 ≤ X₂ := Nat.le_floor (by push_cast; linarith)
  have hX1_le_X2 : X₁ ≤ X₂ := Nat.floor_mono (by linarith)
  -- Helper: |∑ k ∈ range (X+1), KcNPS.w k - X| ≤ (Cg + 2) * √X * (log(2X))^2
  have htheta_err : ∀ X : ℕ, 2 ≤ X →
      |(∑ k ∈ Finset.range (X + 1), KcNPS.w k) - (X : ℝ)| ≤
        (Cg + 2) * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
    intro X hX
    have hX1r : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
    have hX2r : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hg := hGrh 1 1 X one_pos (Nat.coprime_one_left 1) hX
    simp only [Nat.mod_one, Finset.filter_true, Nat.totient_one, Nat.cast_one, div_one, mul_one] at hg
    have hpp := KcSq.primepower_np_sum X
    have hpp_le := Chebyshev.psi_sub_theta_le hX1r
    have hpp_nn : 0 ≤ ∑ k ∈ Finset.range (X + 1), (ArithmeticFunction.vonMangoldt k - KcNPS.w k) :=
      Finset.sum_nonneg fun k _ => sub_nonneg.mpr (KcSq.primepower_kW_le k)
    have hsplit : (∑ k ∈ Finset.range (X + 1), KcNPS.w k) - (X : ℝ) =
        ((∑ k ∈ Finset.range (X + 1), ArithmeticFunction.vonMangoldt k) - (X : ℝ)) -
        (∑ k ∈ Finset.range (X + 1), (ArithmeticFunction.vonMangoldt k - KcNPS.w k)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hsplit]
    have hlog_ge1 : 1 ≤ Real.log (2 * (X : ℝ)) := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
    have hlogX_le : Real.log (X : ℝ) ≤ (Real.log (2 * (X : ℝ))) ^ 2 := by
      have h1 : Real.log (X : ℝ) ≤ Real.log (2 * (X : ℝ)) := Real.log_le_log (by linarith) (by linarith)
      nlinarith
    have h2 : |∑ k ∈ Finset.range (X + 1), (ArithmeticFunction.vonMangoldt k - KcNPS.w k)| ≤
        2 * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by
      rw [abs_of_nonneg hpp_nn]
      change ∑ k ∈ Finset.range (X + 1), (ArithmeticFunction.vonMangoldt k - KcSq.kW k) ≤ _
      rw [hpp]
      exact hpp_le.trans (mul_le_mul_of_nonneg_left hlogX_le (by positivity))
    calc _ ≤ |(∑ k ∈ Finset.range (X + 1), ArithmeticFunction.vonMangoldt k) - (X : ℝ)| +
          |∑ k ∈ Finset.range (X + 1), (ArithmeticFunction.vonMangoldt k - KcNPS.w k)| := abs_sub _ _
      _ ≤ Cg * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 +
          2 * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := add_le_add hg h2
      _ = (Cg + 2) * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := by ring
  have he1 := htheta_err X₁ hX1_ge
  have he2 := htheta_err X₂ hX2_ge
  -- Difference of w sums equals ∑ p ∈ prs Y, log p
  have hdiff_eq : (∑ k ∈ Finset.range (X₂ + 1), KcNPS.w k) - (∑ k ∈ Finset.range (X₁ + 1), KcNPS.w k) =
      ∑ p ∈ KcNPS.prs Y, Real.log (p : ℝ) := by
    have hsub : Finset.range (X₁ + 1) ⊆ Finset.range (X₂ + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    have hfilt_eq : ((Finset.range (X₂ + 1) \ Finset.range (X₁ + 1)).filter Nat.Prime) = KcNPS.prs Y := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range, KcNPS.prs, Finset.mem_Icc]
      constructor
      · intro ⟨⟨h2, h1⟩, hpr⟩
        have hr1 : 1 ≤ r := hpr.one_lt.le
        have hr2 : r ≤ X₂ := by omega
        have hrX1 : X₁ < r := by omega
        have hYlt : Y < (r : ℝ) := (Nat.floor_lt hYpos.le).mp hrX1
        have hr2Y : (r : ℝ) ≤ 2 * Y := (Nat.cast_le.mpr hr2).trans (Nat.floor_le (by positivity))
        exact ⟨⟨hr1, hr2⟩, hYlt, hr2Y, hpr⟩
      · intro ⟨⟨_, hr2⟩, hYlt, _, hpr⟩
        have hrX1 : X₁ < r := (Nat.floor_lt hYpos.le).mpr hYlt
        exact ⟨⟨by omega, by omega⟩, hpr⟩
    calc ∑ k ∈ Finset.range (X₂ + 1) \ Finset.range (X₁ + 1), KcNPS.w k
        = ∑ k ∈ (Finset.range (X₂ + 1) \ Finset.range (X₁ + 1)).filter Nat.Prime, Real.log (k : ℝ) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ => rfl
      _ = ∑ p ∈ KcNPS.prs Y, Real.log (p : ℝ) := by rw [hfilt_eq]
  -- Upper bound on ∑ p ∈ prs Y, log p ≤ card * log (2Y)
  have hup : ∑ p ∈ KcNPS.prs Y, Real.log (p : ℝ) ≤ ((KcNPS.prs Y).card : ℝ) * Real.log (2 * Y) := by
    calc ∑ p ∈ KcNPS.prs Y, Real.log (p : ℝ)
        ≤ ∑ _p ∈ KcNPS.prs Y, Real.log (2 * Y) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have h := (Finset.mem_filter.mp hp).2
          exact Real.log_le_log (by exact_mod_cast h.2.2.pos) h.2.1
      _ = ((KcNPS.prs Y).card : ℝ) * Real.log (2 * Y) := by simp
  -- Lower bound on ∑ p ∈ prs Y, log p ≥ Y / 2
  have hX1_le : (X₁ : ℝ) ≤ Y := Nat.floor_le hYpos.le
  have hX2_le : (X₂ : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
  have hX2_gt : 2 * Y - 1 < (X₂ : ℝ) := by have := Nat.lt_floor_add_one (2 * Y); linarith
  have hX_err_le : ∀ X : ℕ, 2 ≤ X → (X : ℝ) ≤ 2 * Y →
      (Cg + 2) * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 ≤ Y / 8 := by
    intro X hX hX2Y
    have hsq : Real.sqrt (X : ℝ) ≤ 2 * Y ^ (1 / 2 : ℝ) := by
      calc Real.sqrt (X : ℝ) ≤ Real.sqrt (4 * Y) := Real.sqrt_le_sqrt (by linarith)
        _ = 2 * Real.sqrt Y := by rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by norm_num]
        _ = 2 * Y ^ (1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow]
    have hlog4 : Real.log (2 * (X : ℝ)) ≤ 2 * (Real.log Y + 1) := by
      have h1 : Real.log (2 * (X : ℝ)) ≤ Real.log (4 * Y) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * X)) (by linarith)
      have h2 : Real.log (4 * Y) = Real.log 4 + Real.log Y := Real.log_mul (by norm_num) hYpos.ne'
      have h4 : Real.log 4 ≤ 2 := by
        have h4e : (4 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (1 : ℝ)
          rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
        exact (Real.log_le_iff_le_exp (by norm_num)).mpr h4e
      linarith [Real.log_nonneg hY1']
    have hlog0 : 0 ≤ Real.log (2 * (X : ℝ)) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * X))
    calc (Cg + 2) * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2
        ≤ (Cg + 2) * (2 * Y ^ (1 / 2 : ℝ)) * (2 * (Real.log Y + 1)) ^ 2 := by gcongr
      _ = (16 * (Cg + 2) * (Real.log Y + 1) ^ 2) * Y ^ (1 / 2 : ℝ) / 2 := by ring
      _ ≤ Y ^ (1 / 4 : ℝ) * Y ^ (1 / 2 : ℝ) / 2 := by gcongr
      _ = Y ^ (3 / 4 : ℝ) / 2 := by rw [← Real.rpow_add hYpos]; congr 2; norm_num
      _ ≤ Y / 8 := by
          have hmul : Y ^ (3 / 4 : ℝ) * Y ^ (1 / 4 : ℝ) = Y := by
            rw [← Real.rpow_add hYpos]; norm_num
          nlinarith [mul_le_mul_of_nonneg_left hY14 (show 0 ≤ Y ^ (3 / 4 : ℝ) by positivity)]
  have hb1 := (abs_le.mp (he1.trans (hX_err_le X₁ hX1_ge (by linarith)))).2
  have hb2 := (abs_le.mp (he2.trans (hX_err_le X₂ hX2_ge hX2_le))).1
  have hlow : Y / 2 ≤ ∑ p ∈ KcNPS.prs Y, Real.log (p : ℝ) := by
    rw [← hdiff_eq]; linarith
  have hlog2Y_pos : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [hlow, hup]

end KcWPM

theorem Conjectures.Goldbach.KcDeviationWindowPowerManyPairs : (by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; let twin := fun p : ℕ => if Nat.Prime p ∧ 2 < p then 1 - 1/((p : ℝ)-1)^2 else 1; let C2 := ∏' p : ℕ, twin p; let S := fun n : ℕ => 2 * C2 * ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ)-1)/((p : ℝ)-2); ∀ (d : ℕ), 2 ≤ d → ∀ (β : ℝ), 5/8 < β → β < 1 → ∃ C : ℝ, 1 ≤ C ∧ ∀ (M : ℕ), Even M → C ≤ (M : ℝ) → let ℓ := Real.log (3 * (M : ℝ)); let W := (M : ℝ) ^ β; let Y := ((2 : ℝ) ^ (-(d : ℝ) - 5) * W) ^ (1 / (d : ℝ)); let prs := (Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r); let good := fun (r : ℕ) => ∀ (n : ℕ), (n = M - 2 * r ^ d ∨ n = M + 2 * r ^ d) → (M : ℝ) ^ β / ℓ ^ 2 < (((Finset.range (n + 1)).filter (fun p : ℕ => Nat.Prime p ∧ |(p : ℝ) - (M : ℝ) / 2| ≤ W ∧ Nat.Prime (n - p) ∧ |((n - p : ℕ) : ℝ) - (M : ℝ) / 2| ≤ W)).card : ℝ); ((prs.filter (fun r : ℕ => ¬ good r)).card : ℝ) ≤ C * (prs.card : ℝ) / ℓ) := by
  classical
  dsimp only
  intro d hd β hβ1 hβ2
  obtain ⟨κ, hκ, M₀, hM₀32, hcore⟩ := KcWPM.window_power_many_pairs_core d hd β (by linarith) hβ2 5 le_rfl
  obtain ⟨Y₀, hY₀4, hprs⟩ := KcWPM.prs_card_lower_bound
  have ev_M : ∀ᶠ m : ℝ in atTop,
      M₀ ≤ m ∧
      (32 : ℝ) ≤ m ∧
      Y₀ ^ d * (2 : ℝ) ^ (d + 5) ≤ m ^ β ∧
      (4 : ℝ) * (Real.log (3 * m) + 1) ^ 2 ≤ m ^ κ := by
    have hlog3 : ∀ᶠ m : ℝ in atTop, (4 : ℝ) * (Real.log (3 * m) + 1) ^ 2 ≤ m ^ κ := by
      filter_upwards [KcWPM.eventually_log_pow_le_rpow 16 2 hκ, eventually_ge_atTop (3 : ℝ)] with m hm hm3
      have h3m : Real.log (3 * m) + 1 ≤ 2 * (Real.log m + 1) := by
        rw [Real.log_mul (by norm_num) (by linarith)]
        have h3 : Real.log 3 ≤ Real.log m := Real.log_le_log (by norm_num) hm3
        linarith
      have h0 : 0 ≤ Real.log (3 * m) + 1 := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ 3 * m by linarith)]
      calc 4 * (Real.log (3 * m) + 1) ^ 2 ≤ 4 * (2 * (Real.log m + 1)) ^ 2 := by gcongr
        _ = 16 * (Real.log m + 1) ^ 2 := by ring
        _ ≤ m ^ κ := hm
    filter_upwards
      [eventually_ge_atTop M₀,
       eventually_ge_atTop (32 : ℝ),
       KcWPM.eventually_const_le_rpow (Y₀ ^ d * (2 : ℝ) ^ (d + 5)) (by linarith : (0 : ℝ) < β),
       hlog3]
      with m h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨C0, hC0⟩ := Filter.eventually_atTop.mp ev_M
  refine ⟨max C0 32, by linarith [le_max_right C0 32], fun M hMeven hM => ?_⟩
  set m : ℝ := (M : ℝ)
  obtain ⟨hmM0, hm32, hmY0, hmlog⟩ := hC0 m (le_trans (le_max_left _ _) hM)
  have hm0 : 0 < m := by linarith
  have hC1 : 1 ≤ max C0 32 := by linarith [le_max_right C0 32]
  set ℓ : ℝ := Real.log (3 * m)
  set W : ℝ := m ^ β
  set Y : ℝ := ((2 : ℝ) ^ (-(d : ℝ) - 5) * W) ^ (1 / (d : ℝ))
  have hcoreM := hcore M hMeven hmM0
  dsimp only at hcoreM
  have hYd : Y ^ d * (2 : ℝ) ^ (d + 5) = W := by
    have hc : (2 : ℝ) ^ (-(d : ℝ) - (5 : ℝ)) * (2 : ℝ) ^ (d + 5) = 1 := by
      have : -(d : ℝ) - (5 : ℝ) = -((d + 5 : ℕ) : ℝ) := by push_cast; ring
      rw [this, Real.rpow_neg (by norm_num), Real.rpow_natCast]
      exact inv_mul_cancel₀ (by positivity)
    dsimp only [Y]
    rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    calc (2 : ℝ) ^ (-(d : ℝ) - 5) * W * (2 : ℝ) ^ (d + 5)
        = ((2 : ℝ) ^ (-(d : ℝ) - 5) * (2 : ℝ) ^ (d + 5)) * W := by ring
      _ = W := by rw [hc, one_mul]
  have hY_ge_Y0 : Y₀ ≤ Y := by
    have hpow : Y₀ ^ d ≤ Y ^ d := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (d + 5) := by positivity
      have hmul : Y₀ ^ d * (2 : ℝ) ^ (d + 5) ≤ Y ^ d * (2 : ℝ) ^ (d + 5) := by
        rw [hYd]; exact hmY0
      exact le_of_mul_le_mul_right hmul h2pos
    exact le_of_pow_le_pow_left₀ (by omega) (Real.rpow_nonneg (by positivity) _) hpow
  have hprs_low := hprs Y hY_ge_Y0
  have hYpos : 0 < Y := by linarith
  have h2Y_le_3m : 2 * Y ≤ 3 * m := by
    have hY1 : 1 ≤ Y := by linarith
    have h1 : Y ≤ Y ^ d := le_self_pow₀ hY1 (by omega)
    have hW_le_m : W ≤ m :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hβ2.le).trans_eq (Real.rpow_one m)
    have h2 : 2 * Y ^ d ≤ W := by
      rw [← hYd]
      have : (2 : ℝ) ≤ (2 : ℝ) ^ (d + 5) := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := by norm_num
          _ ≤ (2 : ℝ) ^ (d + 5) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith [pow_nonneg hYpos.le d]
    linarith
  have hlog2Y_le : Real.log (2 * Y) ≤ ℓ := Real.log_le_log (by positivity) h2Y_le_3m
  have hlog2Y_pos : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  have hℓpos : 0 < ℓ := lt_of_lt_of_le hlog2Y_pos hlog2Y_le
  have hprs_ℓ : Y / (2 * ℓ) ≤ ((KcNPS.prs Y).card : ℝ) := by
    refine le_trans ?_ hprs_low
    exact div_le_div_of_nonneg_left hYpos.le (by positivity) (by linarith)
  have hmk : m ^ (-κ) ≤ 1 / (2 * ℓ ^ 2) := by
    rw [Real.rpow_neg hm0.le, inv_eq_one_div]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have h1 : 2 * ℓ ^ 2 ≤ 4 * (ℓ + 1) ^ 2 := by nlinarith [hℓpos]
    exact h1.trans hmlog
  have hfinal : Y * m ^ (-κ) ≤ max C0 32 * ((KcNPS.prs Y).card : ℝ) / ℓ := by
    calc Y * m ^ (-κ) ≤ Y * (1 / (2 * ℓ ^ 2)) := mul_le_mul_of_nonneg_left hmk hYpos.le
      _ = (Y / (2 * ℓ)) / ℓ := by field_simp [hℓpos.ne']
      _ ≤ ((KcNPS.prs Y).card : ℝ) / ℓ := div_le_div_of_nonneg_right hprs_ℓ hℓpos.le
      _ ≤ max C0 32 * ((KcNPS.prs Y).card : ℝ) / ℓ := by
          apply div_le_div_of_nonneg_right _ hℓpos.le
          exact le_mul_of_one_le_left (Nat.cast_nonneg _) hC1
  exact hcoreM.trans hfinal
-- Re-submit after CI v4 worker error (1796746005)
