import Conjectures.Goldbach.KcDeviationSqrtLogExistenceV2.Archive.Explicit

/- Window Fourier identities from KcDeviationWindowPowerManyPairs, caciniep. -/

open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase unitMean coefficient)
open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount
open SingleN2sSelberg
open scoped BigOperators Classical

noncomputable section

open KcWPM

namespace KcSqrtLogWindow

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

end KcSqrtLogWindow
