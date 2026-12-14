import Mathlib
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.Common

open MeasureTheory Complex
open scoped FourierTransform SchwartzMap Real

namespace SwitchSqrt

/-- Canonical smooth compactly supported bump function on R:
equals 1 on [1, 2], takes values in [0, 1], and vanishes outside (1/2, 5/2). -/
noncomputable def smoothBump : ContDiffBump (3 / 2 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Real-valued smooth bump function. -/
noncomputable def bumpFun (x : ℝ) : ℝ := smoothBump x

/-- Complex-valued smooth bump function. -/
noncomputable def bumpC (x : ℝ) : ℂ := (bumpFun x : ℂ)

lemma bumpFun_nonneg (x : ℝ) : 0 ≤ bumpFun x := smoothBump.nonneg

lemma bumpFun_le_one (x : ℝ) : bumpFun x ≤ 1 := smoothBump.le_one

lemma bumpFun_eq_one {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : bumpFun x = 1 := by
  apply smoothBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq]
  change |x - 3 / 2| ≤ 1 / 2
  rw [abs_le]
  constructor <;> linarith

lemma bumpFun_eq_zero_of_le {x : ℝ} (hx : x ≤ 1 / 2) : bumpFun x = 0 := by
  apply smoothBump.zero_of_le_dist
  rw [Real.dist_eq]
  change (1 : ℝ) ≤ |x - 3 / 2|
  rw [abs_of_nonpos (by linarith)]
  linarith

lemma bumpFun_eq_zero_of_ge {x : ℝ} (hx : 5 / 2 ≤ x) : bumpFun x = 0 := by
  apply smoothBump.zero_of_le_dist
  rw [Real.dist_eq]
  change (1 : ℝ) ≤ |x - 3 / 2|
  rw [abs_of_nonneg (by linarith)]
  linarith

lemma bumpFun_contDiff : ContDiff ℝ (⊤ : ℕ∞) bumpFun := smoothBump.contDiff

lemma bumpFun_hasCompactSupport : HasCompactSupport bumpFun := smoothBump.hasCompactSupport

lemma bumpC_contDiff : ContDiff ℝ (⊤ : ℕ∞) bumpC :=
  Complex.ofRealCLM.contDiff.comp bumpFun_contDiff

lemma bumpC_hasCompactSupport : HasCompactSupport bumpC :=
  bumpFun_hasCompactSupport.comp_left Complex.ofReal_zero

/-- Smooth bump viewed as a Schwartz function in S(R, C). -/
noncomputable def bumpSchwartz : 𝓢(ℝ, ℂ) :=
  bumpC_hasCompactSupport.toSchwartzMap bumpC_contDiff

@[simp]
lemma bumpSchwartz_apply (x : ℝ) : (bumpSchwartz x : ℂ) = bumpC x := rfl

/-- Fourier transform of bumpC: bumpHat(xi) = integral eC(-u * xi) * bumpC(u) du. -/
noncomputable def bumpHat (ξ : ℝ) : ℂ := 𝓕 bumpC ξ

/-- Schwartz-space Fourier transform of bumpSchwartz. -/
noncomputable def bumpHatSchwartz : 𝓢(ℝ, ℂ) := 𝓕 bumpSchwartz

lemma bumpHatSchwartz_apply (ξ : ℝ) : (bumpHatSchwartz ξ : ℂ) = bumpHat ξ := rfl

lemma fourier_real_eq_eC (f : ℝ → ℂ) (ξ : ℝ) :
    𝓕 f ξ = ∫ u : ℝ, eC (-(u * ξ)) * f u := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with u
  rw [smul_eq_mul]
  unfold eC
  congr 2
  push_cast
  ring

lemma fourierInv_real_eq_eC (g : ℝ → ℂ) (x : ℝ) :
    𝓕⁻ g x = ∫ ξ : ℝ, eC (ξ * x) * g ξ := by
  rw [Real.fourierInv_eq_fourier_neg, fourier_real_eq_eC]
  apply integral_congr_ae
  filter_upwards with ξ
  congr 2
  ring

/-- bumpHat(0) is a real number c0 in [1, 2]. -/
lemma bumpHat_zero_real : ∃ c₀ : ℝ, 1 ≤ c₀ ∧ c₀ ≤ 2 ∧ bumpHat 0 = (c₀ : ℂ) := by
  have hint : Integrable bumpFun :=
    bumpFun_contDiff.continuous.integrable_of_hasCompactSupport bumpFun_hasCompactSupport
  have h0 : bumpHat 0 = Complex.ofReal (∫ u : ℝ, bumpFun u) := by
    unfold bumpHat
    rw [fourier_real_eq_eC]
    have h1 : (∫ u : ℝ, eC (-(u * 0)) * bumpC u) = ∫ u : ℝ, Complex.ofRealCLM (bumpFun u) := by
      apply integral_congr_ae
      filter_upwards with u
      simp [eC_zero, bumpC]
    rw [h1, Complex.ofRealCLM.integral_comp_comm hint]
    rfl
  have hlo : (1 : ℝ) ≤ ∫ u : ℝ, bumpFun u := by
    have hIcc : ∫ u in Set.Icc (1 : ℝ) 2, (1 : ℝ) ≤ ∫ u in Set.Icc (1 : ℝ) 2, bumpFun u := by
      apply setIntegral_mono_on (integrableOn_const (by simp)) hint.integrableOn measurableSet_Icc
      intro u hu
      rw [bumpFun_eq_one hu.1 hu.2]
    have hsub : ∫ u in Set.Icc (1 : ℝ) 2, bumpFun u ≤ ∫ u : ℝ, bumpFun u :=
      setIntegral_le_integral hint (Filter.Eventually.of_forall bumpFun_nonneg)
    have hval : ∫ u in Set.Icc (1 : ℝ) 2, (1 : ℝ) = 1 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    linarith
  have hhi : ∫ u : ℝ, bumpFun u ≤ 2 := by
    have hsupp : ∫ u : ℝ, bumpFun u = ∫ u in Set.Icc (1 / 2 : ℝ) (5 / 2), bumpFun u := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro u hu
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
      rcases hu with hlt | hgt
      · exact bumpFun_eq_zero_of_le hlt.le
      · exact bumpFun_eq_zero_of_ge hgt.le
    rw [hsupp]
    have hle : ∫ u in Set.Icc (1 / 2 : ℝ) (5 / 2), bumpFun u ≤
        ∫ u in Set.Icc (1 / 2 : ℝ) (5 / 2), (1 : ℝ) := by
      apply setIntegral_mono_on hint.integrableOn (integrableOn_const (by simp)) measurableSet_Icc
      intro u _
      exact bumpFun_le_one u
    have hval : ∫ u in Set.Icc (1 / 2 : ℝ) (5 / 2), (1 : ℝ) = 2 := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc,
        ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    linarith
  exact ⟨∫ u : ℝ, bumpFun u, hlo, hhi, h0⟩

/-- Arbitrary polynomial decay of bumpHat(xi): ||bumpHat xi|| <= C / (1 + |xi|)^N. -/
lemma bumpHat_decay (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, ‖bumpHat ξ‖ ≤ C / (1 + |ξ|) ^ N := by
  obtain ⟨C₀, hC₀, h0⟩ := bumpHatSchwartz.decay 0 N
  obtain ⟨C₁, hC₁, h1⟩ := bumpHatSchwartz.decay N 0
  obtain ⟨C₂, hC₂, h2⟩ := bumpHatSchwartz.decay 0 0
  refine ⟨(2 : ℝ) ^ N * (C₁ + C₂), by positivity, ?_⟩
  intro ξ
  have hpos : (0 : ℝ) < (1 + |ξ|) ^ N := by positivity
  rw [le_div_iff₀ hpos]
  have hb0 : ‖bumpHat ξ‖ ≤ C₂ := by
    have := h2 ξ
    simpa [bumpHatSchwartz_apply, norm_iteratedFDeriv_zero] using this
  have hbN : |ξ| ^ N * ‖bumpHat ξ‖ ≤ C₁ := by
    have := h1 ξ
    simpa [bumpHatSchwartz_apply, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using this
  by_cases hle : |ξ| ≤ 1
  · have h1N : (1 + |ξ|) ^ N ≤ (2 : ℝ) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith) N
    calc ‖bumpHat ξ‖ * (1 + |ξ|) ^ N
        ≤ C₂ * (2 : ℝ) ^ N := mul_le_mul hb0 h1N (by positivity) hC₂.le
      _ ≤ (2 : ℝ) ^ N * (C₁ + C₂) := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N]
  · have hgt : 1 < |ξ| := lt_of_not_ge hle
    have h1N : (1 + |ξ|) ^ N ≤ (2 * |ξ|) ^ N :=
      pow_le_pow_left₀ (by positivity) (by linarith) N
    calc ‖bumpHat ξ‖ * (1 + |ξ|) ^ N
        ≤ ‖bumpHat ξ‖ * (2 * |ξ|) ^ N := mul_le_mul_of_nonneg_left h1N (norm_nonneg _)
      _ = (2 : ℝ) ^ N * (|ξ| ^ N * ‖bumpHat ξ‖) := by rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ N * C₁ := mul_le_mul_of_nonneg_left hbN (by positivity)
      _ ≤ (2 : ℝ) ^ N * (C₁ + C₂) := by nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) N]

/-- Uniform C^2 derivative bounds for bumpHat. -/
lemma bumpHat_deriv_bounds :
    ∃ M : ℝ, 0 < M ∧ ContDiff ℝ 2 bumpHat ∧
      (∀ ξ : ℝ, ‖bumpHat ξ‖ ≤ M) ∧
      (∀ ξ : ℝ, ‖deriv bumpHat ξ‖ ≤ M) ∧
      (∀ ξ : ℝ, ‖deriv (deriv bumpHat) ξ‖ ≤ M) := by
  have hcd : ContDiff ℝ 2 bumpHat :=
    (bumpHatSchwartz.smooth 2).of_le le_rfl
  obtain ⟨C₀, hC₀, h0⟩ := bumpHatSchwartz.decay 0 0
  obtain ⟨C₁, hC₁, h1⟩ := bumpHatSchwartz.decay 0 1
  obtain ⟨C₂, hC₂, h2⟩ := bumpHatSchwartz.decay 0 2
  refine ⟨max C₀ (max C₁ C₂), by positivity, hcd, ?_, ?_, ?_⟩
  · intro ξ
    have := h0 ξ
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  · intro ξ
    have := h1 ξ
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_one] at this
    exact this.trans ((le_max_left _ _).trans (le_max_right _ _))
  · intro ξ
    have := h2 ξ
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_succ] at this
    exact this.trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Uniform C^2 derivative bounds for bumpFun. -/
lemma bumpFun_deriv_bounds :
    ∃ M : ℝ, 0 < M ∧ ContDiff ℝ 2 bumpFun ∧
      (∀ x : ℝ, |deriv bumpFun x| ≤ M) ∧
      (∀ x : ℝ, |deriv (deriv bumpFun) x| ≤ M) := by
  let sR : 𝓢(ℝ, ℝ) := bumpFun_hasCompactSupport.toSchwartzMap bumpFun_contDiff
  have hcd : ContDiff ℝ 2 bumpFun := bumpFun_contDiff.of_le (by simp)
  obtain ⟨C₁, hC₁, h1⟩ := sR.decay 0 1
  obtain ⟨C₂, hC₂, h2⟩ := sR.decay 0 2
  refine ⟨max C₁ C₂, by positivity, hcd, ?_, ?_⟩
  · intro x
    have := h1 x
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_one, Real.norm_eq_abs] at this
    exact this.trans (le_max_left _ _)
  · intro x
    have := h2 x
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_succ, Real.norm_eq_abs] at this
    exact this.trans (le_max_right _ _)

/-- Poisson summation for bumpC along an arithmetic progression a + d*m (m in Z),
shifted by R0 and scaled by L > 0. -/
theorem poisson_ap_bump (d : ℕ) (hd : 1 ≤ d) (a : ℤ) (R₀ L : ℝ) (hL : 0 < L) :
    (∑' m : ℤ, bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L)) =
      ((L / (d : ℝ) : ℝ) : ℂ) *
        ∑' h : ℤ, bumpHat ((h : ℝ) * L / (d : ℝ)) *
          eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ)) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let gFun (t : ℝ) : ℂ := bumpC (((d : ℝ) * t - R₀) / L)
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) gFun := by
    have haff : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => ((d : ℝ) * t - R₀) / L) := by fun_prop
    exact bumpC_contDiff.comp haff
  have hg_cs : HasCompactSupport gFun := by
    have heq : gFun = bumpC ∘ (fun t : ℝ => ((d : ℝ) / L) * t + (-R₀ / L)) := by
      ext t; dsimp [gFun]; congr 1; ring
    rw [heq]
    have hslope : (d : ℝ) / L ≠ 0 := by positivity
    exact (bumpC_hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-R₀ / L))).comp_homeomorph
      (Homeomorph.mulLeft₀ ((d : ℝ) / L) hslope)
  let gS : 𝓢(ℝ, ℂ) := hg_cs.toSchwartzMap hg_cd
  have hpois := SchwartzMap.tsum_eq_tsum_fourier gS ((a : ℝ) / (d : ℝ))
  have hlhs : (∑' m : ℤ, (gS ((a : ℝ) / (d : ℝ) + (m : ℝ)) : ℂ)) =
      ∑' m : ℤ, bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L) := by
    congr 1; ext m
    change bumpC (((d : ℝ) * ((a : ℝ) / (d : ℝ) + (m : ℝ)) - R₀) / L) = _
    congr 1
    field_simp [hdpos.ne']
  have hF_eval : ∀ h : ℤ,
      ((𝓕 gS) (h : ℝ) : ℂ) * fourier h (((a : ℝ) / (d : ℝ) : ℝ) : UnitAddCircle) =
        ((L / (d : ℝ) : ℝ) : ℂ) *
          (bumpHat ((h : ℝ) * L / (d : ℝ)) * eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))) := by
    intro h
    have hF1 : ((𝓕 gS) (h : ℝ) : ℂ) =
        ((L / (d : ℝ) : ℝ) : ℂ) * eC (-((h : ℝ) * R₀) / (d : ℝ)) *
          bumpHat ((h : ℝ) * L / (d : ℝ)) := by
      change 𝓕 gFun (h : ℝ) = _
      rw [fourier_real_eq_eC]
      -- Substitute u = (d * t - R0) / L, i.e., t = (L / d) * u + R0 / d.
      let phi (u : ℝ) : ℂ := eC (-(((L / (d : ℝ)) * u + R₀ / (d : ℝ)) * (h : ℝ))) * bumpC u
      have hsub1 : (∫ t : ℝ, phi (((d : ℝ) / L) * t + (-R₀ / L))) =
          |((d : ℝ) / L)⁻¹| • ∫ u : ℝ, phi u := by
        have hm := Measure.integral_comp_mul_left (fun v : ℝ => phi (v + (-R₀ / L))) ((d : ℝ) / L)
        have ha := integral_add_right_eq_self (μ := volume) phi (-R₀ / L)
        simpa [ha] using hm
      have hsimp : (fun t : ℝ => phi (((d : ℝ) / L) * t + (-R₀ / L))) =
          fun t : ℝ => eC (-(t * (h : ℝ))) * gFun t := by
        ext t
        dsimp only [phi, gFun]
        have h1 : (L / (d : ℝ)) * (((d : ℝ) / L) * t + (-R₀ / L)) + R₀ / (d : ℝ) = t := by
          field_simp [hdpos.ne', hL.ne']
          ring
        have h2 : ((d : ℝ) / L) * t + (-R₀ / L) = ((d : ℝ) * t - R₀) / L := by
          field_simp [hL.ne']
          ring
        rw [h1, h2]
      rw [hsimp] at hsub1
      rw [hsub1]
      have habs : |((d : ℝ) / L)⁻¹| = L / (d : ℝ) := by
        rw [inv_div, abs_of_pos (by positivity)]
      rw [habs, Complex.real_smul]
      have hfactor : (∫ u : ℝ, phi u) =
          eC (-((h : ℝ) * R₀) / (d : ℝ)) * bumpHat ((h : ℝ) * L / (d : ℝ)) := by
        dsimp only [phi]
        unfold bumpHat
        rw [fourier_real_eq_eC, ← integral_const_mul]
        apply integral_congr_ae
        filter_upwards with u
        rw [← mul_assoc, ← eC_add]
        congr 2
        ring
      rw [hfactor]
      ring
    have hfour : fourier h (((a : ℝ) / (d : ℝ) : ℝ) : UnitAddCircle) =
        eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)) := by
      rw [fourier_coe_apply]
      unfold eC
      congr 1
      push_cast
      ring
    rw [hF1, hfour]
    have he : eC (-((h : ℝ) * R₀) / (d : ℝ)) * eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)) =
        eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ)) := by
      rw [← eC_add]; congr 1; ring
    calc ((L / (d : ℝ) : ℝ) : ℂ) * eC (-((h : ℝ) * R₀) / (d : ℝ)) *
            bumpHat ((h : ℝ) * L / (d : ℝ)) * eC (((h : ℝ) * (a : ℝ)) / (d : ℝ))
        = ((L / (d : ℝ) : ℝ) : ℂ) * (bumpHat ((h : ℝ) * L / (d : ℝ)) *
            (eC (-((h : ℝ) * R₀) / (d : ℝ)) * eC (((h : ℝ) * (a : ℝ)) / (d : ℝ)))) := by ring
      _ = ((L / (d : ℝ) : ℝ) : ℂ) *
            (bumpHat ((h : ℝ) * L / (d : ℝ)) * eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))) := by
          rw [he]
  rw [hlhs] at hpois
  simp_rw [hF_eval] at hpois
  rw [tsum_mul_left] at hpois
  exact hpois

/-- Telescoping tail bound for sum_{k >= M+1} 1 / k^60 <= 1 / M^59 for all M >= 1. -/
private lemma tsum_inv_pow60_tail (M : ℕ) (hM : 1 ≤ M) :
    (∑' k : ℕ, if M < k then (1 : ℝ) / (k : ℝ) ^ 60 else 0) ≤ 1 / (M : ℝ) ^ 59 := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have htelesc : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, if M < k then (1 : ℝ) / (k : ℝ) ^ 60 else 0) ≤ 1 / (M : ℝ) ^ 59 := by
    intro N
    by_cases hNM : N ≤ M + 1
    · have hz : ∑ k ∈ Finset.range N, (if M < k then (1 : ℝ) / (k : ℝ) ^ 60 else 0) = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        have : k < N := Finset.mem_range.mp hk
        simp [show ¬ M < k by omega]
      rw [hz]; positivity
    · have hfilt : ∑ k ∈ Finset.range N, (if M < k then (1 : ℝ) / (k : ℝ) ^ 60 else 0) =
          ∑ k ∈ Finset.Ico (M + 1) N, (1 : ℝ) / (k : ℝ) ^ 60 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt]
      calc ∑ k ∈ Finset.Ico (M + 1) N, (1 : ℝ) / (k : ℝ) ^ 60
          ≤ ∑ k ∈ Finset.Ico (M + 1) N,
              (1 / (M : ℝ) ^ 58) * ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) := by
            apply Finset.sum_le_sum
            intro k hk
            have hk1 : M + 1 ≤ k := (Finset.mem_Ico.mp hk).1
            have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
            have hkm1pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
            have hkm1_eq : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
              have : 1 ≤ k := by omega
              rw [Nat.cast_sub this, Nat.cast_one]
            have hdiff : (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ) =
                1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
              rw [hkm1_eq]
              field_simp [hkpos.ne', (show (k : ℝ) - 1 ≠ 0 by linarith)]
              ring
            rw [hdiff, one_div_mul_one_div]
            apply one_div_le_one_div_of_le (by positivity)
            have hMk : (M : ℝ) ^ 58 ≤ (k : ℝ) ^ 58 :=
              pow_le_pow_left₀ hMpos.le (by exact_mod_cast (show M ≤ k by omega)) 58
            have hkm1k : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
            have hprod : ((k - 1 : ℕ) : ℝ) * (k : ℝ) ≤ (k : ℝ) ^ 2 := by
              rw [sq]; exact mul_le_mul_of_nonneg_right hkm1k hkpos.le
            calc (M : ℝ) ^ 58 * (((k - 1 : ℕ) : ℝ) * (k : ℝ))
                ≤ (k : ℝ) ^ 58 * (k : ℝ) ^ 2 := mul_le_mul hMk hprod (by positivity) (by positivity)
              _ = (k : ℝ) ^ 60 := by ring
        _ = (1 / (M : ℝ) ^ 58) *
              ∑ k ∈ Finset.Ico (M + 1) N, ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) := by
            rw [← Finset.mul_sum]
        _ = (1 / (M : ℝ) ^ 58) * ((1 : ℝ) / (M : ℝ) - (1 : ℝ) / ((N - 1 : ℕ) : ℝ)) := by
            congr 1
            have hshift : ∑ k ∈ Finset.Ico (M + 1) N,
                  ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) =
                ∑ j ∈ Finset.Ico M (N - 1),
                  ((1 : ℝ) / (j : ℝ) - (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
              refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
              · intro k hk; simp only [Finset.mem_Ico] at hk ⊢; omega
              · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Ico] at hk₁ hk₂; omega
              · intro j hj; simp only [Finset.mem_Ico] at hj
                exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
              · intro k hk; simp only [Finset.mem_Ico] at hk
                have : k - 1 + 1 = k := by omega
                rw [this]
            rw [hshift]
            have htel := Finset.sum_Ico_sub (fun j : ℕ => -(1 : ℝ) / (j : ℝ)) (by omega : M ≤ N - 1)
            have hrew : ∑ j ∈ Finset.Ico M (N - 1), ((1 : ℝ) / (j : ℝ) - (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) =
                ∑ j ∈ Finset.Ico M (N - 1), (-(1 : ℝ) / ((j + 1 : ℕ) : ℝ) - -(1 : ℝ) / (j : ℝ)) := by
              apply Finset.sum_congr rfl; intro j _; ring
            rw [hrew, htel]; ring
        _ ≤ (1 / (M : ℝ) ^ 58) * (1 / (M : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have : (0 : ℝ) ≤ 1 / ((N - 1 : ℕ) : ℝ) := by positivity
            linarith
        _ = 1 / (M : ℝ) ^ 59 := by rw [one_div_mul_one_div]; ring
  have hsum : Summable (fun k : ℕ => if M < k then (1 : ℝ) / (k : ℝ) ^ 60 else 0) := by
    refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => ?_) (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 60))
    split_ifs
    · exact le_rfl
    · positivity
  exact Real.tsum_le_of_sum_range_le (fun k => by split_ifs <;> positivity) htelesc

private lemma tsum_int_tail_pow60_le (M : ℕ) (hM : 1 ≤ M) (K : ℝ) (hK : 0 ≤ K)
    (g : ℤ → ℝ) (hg_nn : ∀ h, 0 ≤ g h) (hg_sum : Summable g)
    (hg_bd : ∀ h : ℤ, h ≠ 0 → g h ≤ K * (1 / (h.natAbs : ℝ) ^ 60)) :
    (∑' h : {x : ℤ // x ∉ Finset.Icc (-(M : ℤ)) (M : ℤ)}, g h) ≤
      2 * K * (1 / (M : ℝ) ^ 59) := by
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hiff : ∀ h : ℤ, h ∉ S ↔ M < h.natAbs := by
    intro h; simp only [S, Finset.mem_Icc]; omega
  have hsub_eq : (∑' h : {x : ℤ // x ∉ S}, g h) = ∑' h : ℤ, if M < h.natAbs then g h else 0 := by
    have h1 : (∑' h : ({x : ℤ | x ∉ S} : Set ℤ), g h) =
        ∑' h : ℤ, ({x : ℤ | x ∉ S} : Set ℤ).indicator g h :=
      tsum_subtype {x : ℤ | x ∉ S} g
    refine h1.trans ?_
    congr 1; ext h
    simp only [Set.indicator, Set.mem_ofPred_eq, hiff]
  rw [hsub_eq]
  let f : ℤ → ℝ := fun h => if M < h.natAbs then g h else 0
  have hsum_ind : Summable f :=
    Summable.of_nonneg_of_le
      (fun h => by dsimp only [f]; by_cases hlt : M < h.natAbs <;> simp [hlt, hg_nn h])
      (fun h => by dsimp only [f]; by_cases hlt : M < h.natAbs <;> simp [hlt, hg_nn h]) hg_sum
  have hpos_f : Summable (fun n : ℕ => f (n : ℤ)) :=
    (summable_int_iff_summable_nat_and_neg.mp hsum_ind).1
  have hneg_f0 : Summable (fun n : ℕ => f (-(n : ℤ))) :=
    (summable_int_iff_summable_nat_and_neg.mp hsum_ind).2
  have hneg_f : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) :=
    (summable_nat_add_iff 1).mpr hneg_f0
  have hint_nat : (∑' h : ℤ, f h) =
      (∑' n : ℕ, if M < n then g (n : ℤ) else 0) +
      (∑' n : ℕ, if M < n + 1 then g (-((n + 1 : ℕ) : ℤ)) else 0) := by
    rw [tsum_of_nat_of_neg_add_one (f := f) hpos_f hneg_f]
    have h1 : (fun n : ℕ => f (n : ℤ)) = (fun n : ℕ => if M < n then g (n : ℤ) else 0) := by
      ext n; simp only [f, Int.natAbs_natCast]
    have h2 : (fun n : ℕ => f (-((n : ℤ) + 1))) =
        (fun n : ℕ => if M < n + 1 then g (-((n + 1 : ℕ) : ℤ)) else 0) := by
      ext n
      have heq : -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [heq]; simp only [f, Int.natAbs_neg, Int.natAbs_natCast]
    rw [h1, h2]
  change (∑' h : ℤ, f h) ≤ _
  rw [hint_nat]
  have hpos_s : Summable (fun n : ℕ => if M < n then g (n : ℤ) else 0) := by
    simpa [f] using hpos_f
  have hneg_s0 : Summable (fun n : ℕ => if M < n then g (-(n : ℤ)) else 0) := by
    simpa [f] using hneg_f0
  have hsm_r : Summable (fun n : ℕ => K * (if M < n then (1 : ℝ) / (n : ℝ) ^ 60 else 0)) :=
    (Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
      (fun n => by
        by_cases hlt : M < n
        · simp [hlt]
        · simp only [hlt, ↓reduceIte]
          positivity)
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 60))).mul_left K
  have hpos_bd : (∑' n : ℕ, if M < n then g (n : ℤ) else 0) ≤ K * (1 / (M : ℝ) ^ 59) := by
    have hle : ∀ n : ℕ, (if M < n then g (n : ℤ) else 0) ≤
        K * (if M < n then (1 : ℝ) / (n : ℝ) ^ 60 else 0) := by
      intro n
      by_cases hMn : M < n
      · simp only [hMn, ↓reduceIte]; simpa using hg_bd (n : ℤ) (by omega)
      · simp [hMn]
    calc (∑' n : ℕ, if M < n then g (n : ℤ) else 0)
        ≤ ∑' n : ℕ, K * (if M < n then (1 : ℝ) / (n : ℝ) ^ 60 else 0) :=
          Summable.tsum_le_tsum hle hpos_s hsm_r
      _ = K * ∑' n : ℕ, if M < n then (1 : ℝ) / (n : ℝ) ^ 60 else 0 := tsum_mul_left
      _ ≤ K * (1 / (M : ℝ) ^ 59) := mul_le_mul_of_nonneg_left (tsum_inv_pow60_tail M hM) hK
  have hneg_bd : (∑' n : ℕ, if M < n + 1 then g (-((n + 1 : ℕ) : ℤ)) else 0) ≤
      K * (1 / (M : ℝ) ^ 59) := by
    have h0 : (if M < 0 then g (-((0 : ℕ) : ℤ)) else 0) = 0 := by simp
    have hshift : (∑' n : ℕ, if M < n + 1 then g (-((n + 1 : ℕ) : ℤ)) else 0) =
        ∑' k : ℕ, if M < k then g (-(k : ℤ)) else 0 := by
      rw [hneg_s0.tsum_eq_zero_add, h0, zero_add]
    rw [hshift]
    have hle : ∀ k : ℕ, (if M < k then g (-(k : ℤ)) else 0) ≤
        K * (if M < k then (1 : ℝ) / (k : ℝ) ^ 60 else 0) := by
      intro k
      by_cases hMk : M < k
      · simp only [hMk, ↓reduceIte]; simpa using hg_bd (-(k : ℤ)) (by omega)
      · simp [hMk]
    calc (∑' k : ℕ, if M < k then g (-(k : ℤ)) else 0)
        ≤ ∑' k : ℕ, K * (if M < k then (1 : ℝ) / (k : ℝ) ^ 60 else 0) :=
          Summable.tsum_le_tsum hle hneg_s0 hsm_r
      _ = K * ∑' k : ℕ, if M < k then (1 : ℝ) / (k : ℝ) ^ 60 else 0 := tsum_mul_left
      _ ≤ K * (1 / (M : ℝ) ^ 59) := mul_le_mul_of_nonneg_left (tsum_inv_pow60_tail M hM) hK
  linarith

/-- Truncated Poisson summation for bumpC along an arithmetic progression with explicit M-cutoff
and O((d / (M * L))^59) tail error. -/
theorem poisson_ap_bump_trunc :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ), 1 ≤ d → ∀ (a : ℤ) (R₀ L : ℝ), 0 < L → ∀ (M : ℕ), 1 ≤ M →
      ‖(∑' m : ℤ, bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L)) -
        ((L / (d : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
            bumpHat ((h : ℝ) * L / (d : ℝ)) * eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))‖ ≤
        C * ((d : ℝ) / ((M : ℝ) * L)) ^ 59 := by
  obtain ⟨C₆₀, hC₆₀, hdec⟩ := bumpHat_decay 60
  refine ⟨2 * C₆₀, by positivity, ?_⟩
  intro d hd a R₀ L hL M hM
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  rw [poisson_ap_bump d hd a R₀ L hL]
  let f (h : ℤ) : ℂ := bumpHat ((h : ℝ) * L / (d : ℝ)) * eC (((h : ℝ) * ((a : ℝ) - R₀)) / (d : ℝ))
  have hf_bd : ∀ h : ℤ, h ≠ 0 → ‖f h‖ ≤ C₆₀ * ((d : ℝ) / L) ^ 60 * (1 / (h.natAbs : ℝ) ^ 60) := by
    intro h hh
    dsimp only [f]
    rw [norm_mul, norm_eC, mul_one]
    have h1 := hdec ((h : ℝ) * L / (d : ℝ))
    have habs : |(h : ℝ) * L / (d : ℝ)| = (h.natAbs : ℝ) * (L / (d : ℝ)) := by
      rw [abs_div, abs_mul, abs_of_pos hL, abs_of_pos hdpos, ← Int.cast_abs, Int.abs_eq_natAbs,
        Int.cast_natCast]
      ring
    have hpos_h : (0 : ℝ) < (h.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hh
    have hden_le : ((h.natAbs : ℝ) * (L / (d : ℝ))) ^ 60 ≤ (1 + |(h : ℝ) * L / (d : ℝ)|) ^ 60 := by
      rw [habs]
      exact pow_le_pow_left₀ (by positivity) (by linarith) 60
    calc ‖bumpHat ((h : ℝ) * L / (d : ℝ))‖
        ≤ C₆₀ / (1 + |(h : ℝ) * L / (d : ℝ)|) ^ 60 := h1
      _ ≤ C₆₀ / ((h.natAbs : ℝ) * (L / (d : ℝ))) ^ 60 :=
          div_le_div_of_nonneg_left hC₆₀.le (by positivity) hden_le
      _ = C₆₀ * ((d : ℝ) / L) ^ 60 * (1 / (h.natAbs : ℝ) ^ 60) := by
          rw [mul_pow, div_pow]
          field_simp [hpos_h.ne', hL.ne', hdpos.ne']
  have hf_sum : Summable (fun h : ℤ => ‖f h‖) := by
    have hnat : Summable (fun n : ℕ => C₆₀ * ((d : ℝ) / L) ^ 60 * (1 / (n : ℝ) ^ 60)) :=
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 60)).mul_left _
    rw [summable_int_iff_summable_nat_and_neg]
    constructor
    · refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => C₆₀ * ((d : ℝ) / L) ^ 60 * (1 / (n : ℝ) ^ 60)) hnat ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      simpa using hf_bd (n : ℤ) (by omega)
    · refine Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ => C₆₀ * ((d : ℝ) / L) ^ 60 * (1 / (n : ℝ) ^ 60)) hnat ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      simpa using hf_bd (-(n : ℤ)) (by omega)
  have hf_summable : Summable f := hf_sum.of_norm
  let S : Finset ℤ := Finset.Icc (-(M : ℤ)) (M : ℤ)
  have hsplit := hf_summable.sum_add_tsum_compl (s := S)
  have hsub : (∑' h : ℤ, f h) - ∑ h ∈ S, f h = ∑' h : {x : ℤ // x ∉ S}, f h := by
    linear_combination -hsplit
  rw [← mul_sub, hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have htail_norm : ‖∑' h : {x : ℤ // x ∉ S}, f h‖ ≤
      2 * (C₆₀ * ((d : ℝ) / L) ^ 60) * (1 / (M : ℝ) ^ 59) :=
    (norm_tsum_le_tsum_norm (hf_sum.subtype (· ∉ S))).trans
      (tsum_int_tail_pow60_le M hM (C₆₀ * ((d : ℝ) / L) ^ 60) (by positivity)
        (fun h => ‖f h‖) (fun _ => norm_nonneg _) hf_sum hf_bd)
  calc (L / (d : ℝ)) * ‖∑' h : {x : ℤ // x ∉ S}, f h‖
      ≤ (L / (d : ℝ)) * (2 * (C₆₀ * ((d : ℝ) / L) ^ 60) * (1 / (M : ℝ) ^ 59)) :=
        mul_le_mul_of_nonneg_left htail_norm (by positivity)
    _ = 2 * C₆₀ * ((d : ℝ) / ((M : ℝ) * L)) ^ 59 := by
        rw [div_pow, div_pow, mul_pow]
        field_simp [hdpos.ne', hL.ne', hMpos.ne']

/-- Finite-sum form of the AP bump sum: for R0 >= 0, a in [0, d), and N >= R0 + 3*L,
the tsum over m in Z equals the finite sum over r in Icc 1 N with r mod d = a. -/
lemma finset_ap_bump_eq_tsum (d a N : ℕ) (hd : 1 ≤ d) (ha : a < d)
    (R₀ L : ℝ) (hR₀ : 0 ≤ R₀) (hL : 0 < L) (hN : R₀ + 3 * L ≤ (N : ℝ)) :
    (∑ r ∈ (Finset.Icc 1 N).filter (fun r => r % d = a), bumpC (((r : ℝ) - R₀) / L)) =
      ∑' m : ℤ, bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L) := by
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  let S : Finset ℤ := Finset.Icc 0 (N : ℤ)
  have hzero : ∀ m : ℤ, m ∉ S → bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L) = 0 := by
    intro m hm
    unfold bumpC
    rw [Complex.ofReal_eq_zero]
    simp only [S, Finset.mem_Icc, not_and_or, not_le] at hm
    rcases hm with hlt | hgt
    · apply bumpFun_eq_zero_of_le
      have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      have ha_lt : (a : ℝ) < (d : ℝ) := by exact_mod_cast ha
      have hnum : (a : ℝ) + (d : ℝ) * (m : ℝ) - R₀ ≤ 0 := by nlinarith
      rw [div_le_iff₀ hL]; linarith
    · apply bumpFun_eq_zero_of_ge
      have hmN : (N : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (show (N : ℤ) + 1 ≤ m by omega)
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hnum : 5 / 2 * L ≤ (a : ℝ) + (d : ℝ) * (m : ℝ) - R₀ := by
        have : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
        nlinarith
      rw [le_div_iff₀ hL]; linarith
  rw [tsum_eq_sum hzero]
  -- Match nonzero terms in S with r = a + d * m in Icc 1 N, r % d = a.
  have hfilt : ∑ m ∈ S, bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L) =
      ∑ m ∈ S.filter (fun m => 1 ≤ a + d * m.toNat ∧ a + d * m.toNat ≤ N),
        bumpC (((a : ℝ) + (d : ℝ) * (m : ℝ) - R₀) / L) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m hm
    have hm0 : 0 ≤ m := (Finset.mem_Icc.mp hm).1
    have hcoe : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
    by_cases hc : 1 ≤ a + d * m.toNat ∧ a + d * m.toNat ≤ N
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      unfold bumpC; rw [Complex.ofReal_eq_zero]
      rw [not_and_or, not_le, not_le] at hc
      rcases hc with hlt | hgt
      · apply bumpFun_eq_zero_of_le
        have h0 : a + d * m.toNat = 0 := by omega
        have h0R : (a : ℝ) + (d : ℝ) * (m : ℝ) = 0 := by
          have : (a : ℤ) + (d : ℤ) * m = 0 := by
            rw [← hcoe]; exact_mod_cast h0
          exact_mod_cast this
        rw [h0R, zero_sub, div_le_iff₀ hL]; linarith
      · apply bumpFun_eq_zero_of_ge
        have hgtR : (N : ℝ) + 1 ≤ (a : ℝ) + (d : ℝ) * (m : ℝ) := by
          have h1 : N + 1 ≤ a + d * m.toNat := by omega
          have : (N : ℤ) + 1 ≤ (a : ℤ) + (d : ℤ) * m := by
            rw [← hcoe]; exact_mod_cast h1
          exact_mod_cast this
        rw [le_div_iff₀ hL]; linarith
  rw [hfilt]
  refine Finset.sum_bij (fun r _ => ((r / d : ℕ) : ℤ)) ?_ ?_ ?_ ?_
  · intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).1
    have hrN : r ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1).2
    have hrmod : r % d = a := (Finset.mem_filter.mp hr).2
    have hdiv_le : r / d ≤ N := (Nat.div_le_self r d).trans hrN
    have hreq : a + d * (r / d) = r := by
      have hdm := Nat.div_add_mod r d
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by exact_mod_cast hdiv_le⟩, ?_⟩
    rw [Int.toNat_natCast, hreq]
    exact ⟨hr1, hrN⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    have h1 : r₁ % d = a := (Finset.mem_filter.mp hr₁).2
    have h2 : r₂ % d = a := (Finset.mem_filter.mp hr₂).2
    have hd_eq : r₁ / d = r₂ / d := by exact_mod_cast heq
    have hdm1 := Nat.div_add_mod r₁ d
    have hdm2 := Nat.div_add_mod r₂ d
    rw [← hdm1, ← hdm2, hd_eq, h1, h2]
  · intro m hm
    have hm0 : 0 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hcond := (Finset.mem_filter.mp hm).2
    let r : ℕ := a + d * m.toNat
    have hmod : r % d = a := by
      dsimp only [r]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    have hdiv : r / d = m.toNat := by
      dsimp only [r]
      rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
    refine ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hcond, hmod⟩, ?_⟩
    rw [hdiv, Int.toNat_of_nonneg hm0]
  · intro r hr
    have hrmod : r % d = a := (Finset.mem_filter.mp hr).2
    have hreq : (r : ℝ) = (a : ℝ) + (d : ℝ) * ((r / d : ℕ) : ℝ) := by
      have := Nat.div_add_mod r d
      have hnat : r = a + d * (r / d) := by omega
      exact_mod_cast hnat
    congr 1
    rw [Int.cast_natCast, hreq]

/-- Smooth weight kernel F_{alpha, beta}(u) = (bumpFun(u) / u) * bumpHat(alpha / u) * eC(-beta / u).
Vanishes outside (1/2, 5/2), C^2 everywhere on R, used for both V^{Err1} Abel summation
and W^{Err1} 1D Fourier separation. -/
noncomputable def weightKernel (α β u : ℝ) : ℂ :=
  ((bumpFun u / u : ℝ) : ℂ) * bumpHat (α / u) * eC (-β / u)

lemma weightKernel_eq_zero_of_le {α β u : ℝ} (hu : u ≤ 1 / 2) :
    weightKernel α β u = 0 := by
  unfold weightKernel
  rw [bumpFun_eq_zero_of_le hu, zero_div, Complex.ofReal_zero, zero_mul, zero_mul]

lemma weightKernel_eq_zero_of_ge {α β u : ℝ} (hu : 5 / 2 ≤ u) :
    weightKernel α β u = 0 := by
  unfold weightKernel
  rw [bumpFun_eq_zero_of_ge hu, zero_div, Complex.ofReal_zero, zero_mul, zero_mul]

lemma weightKernel_contDiff (α β : ℝ) : ContDiff ℝ 2 (weightKernel α β) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  by_cases hu : u < 1 / 2
  · have hev : weightKernel α β =ᶠ[nhds u] (fun _ => (0 : ℂ)) := by
      filter_upwards [Iio_mem_nhds hu] with x hx
      exact weightKernel_eq_zero_of_le hx.le
    exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hev
  · have hu0 : u ≠ 0 := by linarith
    obtain ⟨_, _, hcd_hat, _, _, _⟩ := bumpHat_deriv_bounds
    obtain ⟨_, _, hcd_bump, _, _⟩ := bumpFun_deriv_bounds
    have h1 : ContDiffAt ℝ 2 (fun x : ℝ => ((bumpFun x / x : ℝ) : ℂ)) u := by
      have hdiv : ContDiffAt ℝ 2 (fun x : ℝ => bumpFun x / x) u :=
        hcd_bump.contDiffAt.div contDiffAt_id hu0
      exact Complex.ofRealCLM.contDiff.contDiffAt.comp u hdiv
    have h2 : ContDiffAt ℝ 2 (fun x : ℝ => bumpHat (α / x)) u :=
      hcd_hat.contDiffAt.comp u (contDiffAt_const.div contDiffAt_id hu0)
    have h3 : ContDiffAt ℝ 2 (fun x : ℝ => eC (-β / x)) u := by
      unfold eC
      have hexp : ContDiffAt ℝ 2 (fun x : ℝ => ((2 * Real.pi * (-β / x) : ℝ) : ℂ) * Complex.I) u := by
        have hr : ContDiffAt ℝ 2 (fun x : ℝ => 2 * Real.pi * (-β / x)) u :=
          contDiffAt_const.mul (contDiffAt_const.div contDiffAt_id hu0)
        exact (Complex.ofRealCLM.contDiff.contDiffAt.comp u hr).mul contDiffAt_const
      exact Complex.contDiff_exp.contDiffAt.comp u hexp
    exact (h1.mul h2).mul h3

private lemma weightKernel_deriv_bounds_Icc
    {Mh Mb : ℝ} (hMh : 0 < Mh) (hMb : 0 < Mb)
    (hcd_hat : ContDiff ℝ 2 bumpHat) (hhat0 : ∀ ξ : ℝ, ‖bumpHat ξ‖ ≤ Mh)
    (hhat1 : ∀ ξ : ℝ, ‖deriv bumpHat ξ‖ ≤ Mh) (hhat2 : ∀ ξ : ℝ, ‖deriv (deriv bumpHat) ξ‖ ≤ Mh)
    (hcd_bump : ContDiff ℝ 2 bumpFun) (hbump1 : ∀ x : ℝ, |deriv bumpFun x| ≤ Mb)
    (hbump2 : ∀ x : ℝ, |deriv (deriv bumpFun) x| ≤ Mb)
    (α β u : ℝ) (hu_lo : 1 / 2 ≤ u) :
    ‖weightKernel α β u‖ ≤ 2 * Mh ∧
    ‖deriv (weightKernel α β) u‖ ≤
      (2 * (Mb + 2) * Mh + 8 * Mh + 16 * Real.pi * Mh) * (1 + |α| + |β|) ∧
    ‖deriv (deriv (weightKernel α β)) u‖ ≤
      (2 * (Mb + 4 * Mb + 16) * Mh + 2 * (2 * (Mb + 2)) * (4 * Mh + 8 * Real.pi * Mh) +
        2 * (16 * Mh + 16 * Mh + 64 * Real.pi * Mh + (64 * Real.pi ^ 2 + 32 * Real.pi) * Mh)) *
      (1 + |α| + |β|) ^ 2 := by
  have hu_pos : 0 < u := by linarith
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hinv_le : 1 / u ≤ 2 := by rw [div_le_iff₀ hu_pos]; linarith
  let f1 (x : ℝ) : ℂ := ((bumpFun x / x : ℝ) : ℂ)
  let f2 (x : ℝ) : ℂ := bumpHat (α / x)
  let f3 (x : ℝ) : ℂ := eC (-β / x)
  have hf1_d1 : ∀ x : ℝ, 1 / 4 < x →
      HasDerivAt f1 (((deriv bumpFun x * x - bumpFun x) / x ^ 2 : ℝ) : ℂ) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    have hdb : HasDerivAt bumpFun (deriv bumpFun x) x :=
      (hcd_bump.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hdR : HasDerivAt (fun y : ℝ => bumpFun y / y) ((deriv bumpFun x * x - bumpFun x) / x ^ 2) x := by
      simpa [mul_one] using hdb.fun_div (hasDerivAt_id x) hx0
    exact hdR.ofReal_comp
  have hf1_d2 : ∀ x : ℝ, 1 / 4 < x →
      HasDerivAt (deriv f1)
        (((deriv (deriv bumpFun) x * x ^ 2 - 2 * deriv bumpFun x * x + 2 * bumpFun x) / x ^ 3 : ℝ) : ℂ) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    have hev : deriv f1 =ᶠ[nhds x] fun y => (((deriv bumpFun y * y - bumpFun y) / y ^ 2 : ℝ) : ℂ) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (hf1_d1 y (Set.mem_Ioi.mp hy)).deriv
    have hdb1 : HasDerivAt bumpFun (deriv bumpFun x) x :=
      (hcd_bump.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hdb2 : HasDerivAt (deriv bumpFun) (deriv (deriv bumpFun) x) x :=
      ((hcd_bump.deriv' (n := 1)).differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hnum : HasDerivAt (fun y : ℝ => deriv bumpFun y * y - bumpFun y) (deriv (deriv bumpFun) x * x) x := by
      have h1 := (hdb2.fun_mul (hasDerivAt_id x)).fun_sub hdb1
      exact h1.congr_deriv (by simp only [id]; ring)
    have hden : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have hq : HasDerivAt (fun y : ℝ => (deriv bumpFun y * y - bumpFun y) / y ^ 2)
        ((deriv (deriv bumpFun) x * x ^ 2 - 2 * deriv bumpFun x * x + 2 * bumpFun x) / x ^ 3) x := by
      refine (hnum.fun_div hden (pow_ne_zero 2 hx0)).congr_deriv ?_
      field_simp [hx0]; ring
    exact hq.ofReal_comp.congr_of_eventuallyEq hev
  have hf2_d1 : ∀ x : ℝ, 1 / 4 < x →
      HasDerivAt f2 (((-α / x ^ 2 : ℝ) : ℂ) * deriv bumpHat (α / x)) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    have hdiv : HasDerivAt (fun y : ℝ => α / y) (-α / x ^ 2) x := by
      simpa [zero_mul, zero_sub, mul_one] using (hasDerivAt_const x α).fun_div (hasDerivAt_id x) hx0
    have hhat : HasDerivAt bumpHat (deriv bumpHat (α / x)) (α / x) :=
      (hcd_hat.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun y : ℝ => bumpHat (α / y))
        ((-α / x ^ 2) • deriv bumpHat (α / x)) x :=
      hhat.scomp x hdiv
    simpa [f2, Complex.real_smul] using hcomp
  have hf2_d2 : ∀ x : ℝ, 1 / 4 < x →
      HasDerivAt (deriv f2)
        ((((2 * α / x ^ 3 : ℝ) : ℂ) * deriv bumpHat (α / x)) +
          (((α ^ 2 / x ^ 4 : ℝ) : ℂ) * deriv (deriv bumpHat) (α / x))) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    have hev : deriv f2 =ᶠ[nhds x] fun y => (((-α / y ^ 2 : ℝ) : ℂ) * deriv bumpHat (α / y)) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (hf2_d1 y (Set.mem_Ioi.mp hy)).deriv
    have hdiv : HasDerivAt (fun y : ℝ => α / y) (-α / x ^ 2) x := by
      simpa [zero_mul, zero_sub, mul_one] using (hasDerivAt_const x α).fun_div (hasDerivAt_id x) hx0
    have hden : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have hcoef : HasDerivAt (fun y : ℝ => ((-α / y ^ 2 : ℝ) : ℂ)) (((2 * α / x ^ 3 : ℝ) : ℂ)) x := by
      have hr : HasDerivAt (fun y : ℝ => -α / y ^ 2) (2 * α / x ^ 3) x := by
        refine ((hasDerivAt_const x (-α)).fun_div hden (pow_ne_zero 2 hx0)).congr_deriv ?_
        field_simp [hx0]; ring
      exact hr.ofReal_comp
    have hdh : HasDerivAt (deriv bumpHat) (deriv (deriv bumpHat) (α / x)) (α / x) :=
      ((hcd_hat.deriv' (n := 1)).differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun y : ℝ => deriv bumpHat (α / y))
        ((-α / x ^ 2) • deriv (deriv bumpHat) (α / x)) x :=
      hdh.scomp x hdiv
    refine ((hcoef.fun_mul hcomp).congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [Complex.real_smul]; push_cast; ring
  have hf3_d1 : ∀ x : ℝ, 1 / 4 < x →
      HasDerivAt f3 ((((2 * Real.pi * β / x ^ 2 : ℝ) : ℂ) * Complex.I) * f3 x) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    have hr : HasDerivAt (fun y : ℝ => 2 * Real.pi * (-β / y)) (2 * Real.pi * β / x ^ 2) x := by
      have hdiv : HasDerivAt (fun y : ℝ => -β / y) (β / x ^ 2) x :=
        ((hasDerivAt_const x (-β)).fun_div (hasDerivAt_id x) hx0).congr_deriv (by simp [id])
      exact (hdiv.const_mul (2 * Real.pi)).congr_deriv (by ring)
    have harg : HasDerivAt (fun y : ℝ => ((2 * Real.pi * (-β / y) : ℝ) : ℂ) * Complex.I)
        (((2 * Real.pi * β / x ^ 2 : ℝ) : ℂ) * Complex.I) x :=
      hr.ofReal_comp.mul_const Complex.I
    simpa [f3, eC, mul_comm] using harg.cexp
  have hf3_d2 : ∀ x : ℝ, 1 / 4 < x →
      HasDerivAt (deriv f3)
        ((((-4 * Real.pi * β / x ^ 3 : ℝ) : ℂ) * Complex.I +
          (((2 * Real.pi * β / x ^ 2 : ℝ) : ℂ) * Complex.I) ^ 2) * f3 x) x := by
    intro x hx
    have hx0 : x ≠ 0 := by linarith
    have hev : deriv f3 =ᶠ[nhds x] fun y => ((((2 * Real.pi * β / y ^ 2 : ℝ) : ℂ) * Complex.I) * f3 y) := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (hf3_d1 y (Set.mem_Ioi.mp hy)).deriv
    have hden : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    have hcoef : HasDerivAt (fun y : ℝ => (((2 * Real.pi * β / y ^ 2 : ℝ) : ℂ) * Complex.I))
        (((-4 * Real.pi * β / x ^ 3 : ℝ) : ℂ) * Complex.I) x := by
      have hr : HasDerivAt (fun y : ℝ => 2 * Real.pi * β / y ^ 2) (-4 * Real.pi * β / x ^ 3) x := by
        refine ((hasDerivAt_const x (2 * Real.pi * β)).fun_div hden (pow_ne_zero 2 hx0)).congr_deriv ?_
        field_simp [hx0]; ring
      exact hr.ofReal_comp.mul_const Complex.I
    refine ((hcoef.fun_mul (hf3_d1 x hx)).congr_of_eventuallyEq hev).congr_deriv ?_
    ring
  have hf1_0 : ‖f1 u‖ ≤ 2 := by
    dsimp only [f1]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (bumpFun_nonneg u),
      abs_of_pos hu_pos, div_le_iff₀ hu_pos]
    linarith [bumpFun_le_one u]
  have hf1_1 : ‖deriv f1 u‖ ≤ 2 * (Mb + 2) := by
    rw [(hf1_d1 u (by linarith)).deriv, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (sq_pos_of_pos hu_pos)]
    have hnum : |deriv bumpFun u * u - bumpFun u| ≤ Mb * u + 1 := by
      calc |deriv bumpFun u * u - bumpFun u|
          ≤ |deriv bumpFun u * u| + |bumpFun u| := abs_sub _ _
        _ = |deriv bumpFun u| * u + bumpFun u := by
            rw [abs_mul, abs_of_pos hu_pos, abs_of_nonneg (bumpFun_nonneg u)]
        _ ≤ Mb * u + 1 := add_le_add (mul_le_mul_of_nonneg_right (hbump1 u) hu_pos.le) (bumpFun_le_one u)
    have hsq : (1 / u) ^ 2 ≤ 4 := by
      calc (1 / u) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le 2
        _ = 4 := by norm_num
    calc |deriv bumpFun u * u - bumpFun u| / u ^ 2
        ≤ (Mb * u + 1) / u ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg u)
      _ = Mb * (1 / u) + (1 / u) ^ 2 := by field_simp [hu_ne]
      _ ≤ Mb * 2 + 4 := add_le_add (mul_le_mul_of_nonneg_left hinv_le hMb.le) hsq
      _ = 2 * (Mb + 2) := by ring
  have hf1_2 : ‖deriv (deriv f1) u‖ ≤ 2 * (Mb + 4 * Mb + 16) := by
    rw [(hf1_d2 u (by linarith)).deriv, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (pow_pos hu_pos 3)]
    have hnum : |deriv (deriv bumpFun) u * u ^ 2 - 2 * deriv bumpFun u * u + 2 * bumpFun u| ≤
        Mb * u ^ 2 + 2 * Mb * u + 2 := by
      have htri1 := abs_add_le (deriv (deriv bumpFun) u * u ^ 2 - 2 * deriv bumpFun u * u) (2 * bumpFun u)
      have htri2 := abs_sub (deriv (deriv bumpFun) u * u ^ 2) (2 * deriv bumpFun u * u)
      have ha1 : |deriv (deriv bumpFun) u * u ^ 2| ≤ Mb * u ^ 2 := by
        rw [abs_mul, abs_of_pos (sq_pos_of_pos hu_pos)]
        exact mul_le_mul_of_nonneg_right (hbump2 u) (sq_nonneg u)
      have ha2 : |2 * deriv bumpFun u * u| ≤ 2 * Mb * u := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hu_pos]
        have := hbump1 u; nlinarith
      have ha3 : |2 * bumpFun u| ≤ 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (bumpFun_nonneg u)]
        linarith [bumpFun_le_one u]
      linarith
    have h2 : (1 / u) ^ 2 ≤ 4 := by
      calc (1 / u) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le 2
        _ = 4 := by norm_num
    have h3 : (1 / u) ^ 3 ≤ 8 := by
      calc (1 / u) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by positivity) hinv_le 3
        _ = 8 := by norm_num
    calc |deriv (deriv bumpFun) u * u ^ 2 - 2 * deriv bumpFun u * u + 2 * bumpFun u| / u ^ 3
        ≤ (Mb * u ^ 2 + 2 * Mb * u + 2) / u ^ 3 := div_le_div_of_nonneg_right hnum (by positivity)
      _ = Mb * (1 / u) + 2 * Mb * (1 / u) ^ 2 + 2 * (1 / u) ^ 3 := by field_simp [hu_ne]
      _ ≤ Mb * 2 + 2 * Mb * 4 + 2 * 8 := by
          exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hinv_le hMb.le)
            (mul_le_mul_of_nonneg_left h2 (by positivity))) (by linarith)
      _ ≤ 2 * (Mb + 4 * Mb + 16) := by linarith
  have hf2_0 : ‖f2 u‖ ≤ Mh := hhat0 (α / u)
  have hf2_1 : ‖deriv f2 u‖ ≤ 4 * Mh * |α| := by
    rw [(hf2_d1 u (by linarith)).deriv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_neg, abs_of_pos (sq_pos_of_pos hu_pos)]
    have h2 : (1 / u) ^ 2 ≤ 4 := by
      calc (1 / u) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le 2
        _ = 4 := by norm_num
    have hinv2 : |α| / u ^ 2 ≤ 4 * |α| := by
      rw [show |α| / u ^ 2 = |α| * (1 / u) ^ 2 by ring]
      exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg α)).trans_eq (by ring)
    exact (mul_le_mul hinv2 (hhat1 _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have hf2_2 : ‖deriv (deriv f2) u‖ ≤ 16 * Mh * |α| + 16 * Mh * |α| ^ 2 := by
    rw [(hf2_d2 u (by linarith)).deriv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have h3 : (1 / u) ^ 3 ≤ 8 := by
      calc (1 / u) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by positivity) hinv_le 3
        _ = 8 := by norm_num
    have h4 : (1 / u) ^ 4 ≤ 16 := by
      calc (1 / u) ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by positivity) hinv_le 4
        _ = 16 := by norm_num
    have h1 : |2 * α / u ^ 3| * ‖deriv bumpHat (α / u)‖ ≤ 16 * Mh * |α| := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (pow_pos hu_pos 3)]
      have hle : 2 * |α| / u ^ 3 ≤ 16 * |α| := by
        rw [show 2 * |α| / u ^ 3 = (2 * |α|) * (1 / u) ^ 3 by ring]
        exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)
      exact (mul_le_mul hle (hhat1 _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h2 : |α ^ 2 / u ^ 4| * ‖deriv (deriv bumpHat) (α / u)‖ ≤ 16 * Mh * |α| ^ 2 := by
      rw [abs_div, abs_pow, abs_of_pos (pow_pos hu_pos 4)]
      have hle : |α| ^ 2 / u ^ 4 ≤ 16 * |α| ^ 2 := by
        rw [show |α| ^ 2 / u ^ 4 = |α| ^ 2 * (1 / u) ^ 4 by ring]
        exact (mul_le_mul_of_nonneg_left h4 (sq_nonneg |α|)).trans_eq (by ring)
      exact (mul_le_mul hle (hhat2 _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact add_le_add h1 h2
  have hf3_0 : ‖f3 u‖ = 1 := norm_eC _
  have hf3_1 : ‖deriv f3 u‖ ≤ 8 * Real.pi * |β| := by
    rw [(hf3_d1 u (by linarith)).deriv, norm_mul, norm_mul, Complex.norm_I, mul_one, hf3_0, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos, abs_of_pos (sq_pos_of_pos hu_pos)]
    have h2 : (1 / u) ^ 2 ≤ 4 := by
      calc (1 / u) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le 2
        _ = 4 := by norm_num
    rw [show 2 * Real.pi * |β| / u ^ 2 = (2 * Real.pi * |β|) * (1 / u) ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring)
  have hf3_2 : ‖deriv (deriv f3) u‖ ≤ (32 * Real.pi) * |β| + (64 * Real.pi ^ 2) * |β| ^ 2 := by
    rw [(hf3_d2 u (by linarith)).deriv, norm_mul, hf3_0, mul_one]
    refine (norm_add_le _ _).trans ?_
    have h2' : (1 / u) ^ 2 ≤ 4 := by
      calc (1 / u) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) hinv_le 2
        _ = 4 := by norm_num
    have h3 : (1 / u) ^ 3 ≤ 8 := by
      calc (1 / u) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by positivity) hinv_le 3
        _ = 8 := by norm_num
    have h1 : ‖(((-4 * Real.pi * β / u ^ 3 : ℝ) : ℂ) * Complex.I)‖ ≤ 32 * Real.pi * |β| := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
        abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos Real.pi_pos,
        abs_of_pos (pow_pos hu_pos 3)]
      rw [show 4 * Real.pi * |β| / u ^ 3 = (4 * Real.pi * |β|) * (1 / u) ^ 3 by ring]
      exact (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq (by ring)
    have h2 : ‖(((2 * Real.pi * β / u ^ 2 : ℝ) : ℂ) * Complex.I) ^ 2‖ ≤ 64 * Real.pi ^ 2 * |β| ^ 2 := by
      rw [norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
        abs_of_pos (sq_pos_of_pos hu_pos)]
      have hle : 2 * Real.pi * |β| / u ^ 2 ≤ 8 * Real.pi * |β| := by
        rw [show 2 * Real.pi * |β| / u ^ 2 = (2 * Real.pi * |β|) * (1 / u) ^ 2 by ring]
        exact (mul_le_mul_of_nonneg_left h2' (by positivity)).trans_eq (by ring)
      calc (2 * Real.pi * |β| / u ^ 2) ^ 2
          ≤ (8 * Real.pi * |β|) ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
        _ = 64 * Real.pi ^ 2 * |β| ^ 2 := by ring
    exact add_le_add h1 h2
  let g (x : ℝ) : ℂ := f2 x * f3 x
  have hg_d1 : ∀ x : ℝ, 1 / 4 < x →
      HasDerivAt g (deriv f2 x * f3 x + f2 x * deriv f3 x) x := by
    intro x hx
    have d2 := hf2_d1 x hx
    have d3 := hf3_d1 x hx
    simpa [g, d2.deriv, d3.deriv] using d2.fun_mul d3
  have hg_d2 : ∀ x : ℝ, 1 / 4 < x →
      HasDerivAt (deriv g)
        (deriv (deriv f2) x * f3 x + 2 * (deriv f2 x * deriv f3 x) + f2 x * deriv (deriv f3) x) x := by
    intro x hx
    have hev : deriv g =ᶠ[nhds x] fun y => deriv f2 y * f3 y + f2 y * deriv f3 y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (hg_d1 y (Set.mem_Ioi.mp hy)).deriv
    have d2 := hf2_d1 x hx
    have d3 := hf3_d1 x hx
    have dd2 := hf2_d2 x hx
    have dd3 := hf3_d2 x hx
    have hsum := (dd2.fun_mul d3).fun_add (d2.fun_mul dd3)
    refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [d2.deriv, d3.deriv, dd2.deriv, dd3.deriv]; ring
  have hF_eq : weightKernel α β = fun x => f1 x * g x := by
    ext x; dsimp only [weightKernel, f1, g, f2, f3]; ring
  have hF_d1 : ∀ x : ℝ, 1 / 4 < x →
      HasDerivAt (weightKernel α β) (deriv f1 x * g x + f1 x * deriv g x) x := by
    intro x hx
    rw [hF_eq]
    have d1 := hf1_d1 x hx
    have dg := hg_d1 x hx
    simpa [d1.deriv, dg.deriv] using d1.fun_mul dg
  have hF_d2 : ∀ x : ℝ, 1 / 4 < x →
      HasDerivAt (deriv (weightKernel α β))
        (deriv (deriv f1) x * g x + 2 * (deriv f1 x * deriv g x) + f1 x * deriv (deriv g) x) x := by
    intro x hx
    have hev : deriv (weightKernel α β) =ᶠ[nhds x] fun y => deriv f1 y * g y + f1 y * deriv g y := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact (hF_d1 y (Set.mem_Ioi.mp hy)).deriv
    have d1 := hf1_d1 x hx
    have dg := hg_d1 x hx
    have dd1 := hf1_d2 x hx
    have ddg := hg_d2 x hx
    have hsum := (dd1.fun_mul dg).fun_add (d1.fun_mul ddg)
    refine (hsum.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [d1.deriv, dg.deriv, dd1.deriv, ddg.deriv]; ring
  set S : ℝ := 1 + |α| + |β|
  have hS1 : 1 ≤ S := by dsimp [S]; linarith [abs_nonneg α, abs_nonneg β]
  have hαS : |α| ≤ S := by dsimp [S]; linarith [abs_nonneg β]
  have hβS : |β| ≤ S := by dsimp [S]; linarith [abs_nonneg α]
  have hS_le_sq : S ≤ S ^ 2 := by rw [sq]; exact le_mul_of_one_le_right (by linarith) hS1
  have h1_le_sq : 1 ≤ S ^ 2 := hS1.trans hS_le_sq
  have hg_0 : ‖g u‖ ≤ Mh := by
    dsimp only [g]; rw [norm_mul, hf3_0, mul_one]; exact hf2_0
  have hg_1 : ‖deriv g u‖ ≤ (4 * Mh + 8 * Real.pi * Mh) * S := by
    rw [(hg_d1 u (by linarith)).deriv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, hf3_0, mul_one]
    have ht1 : ‖deriv f2 u‖ ≤ 4 * Mh * S :=
      hf2_1.trans (mul_le_mul_of_nonneg_left hαS (by positivity))
    have ht2 : ‖f2 u‖ * ‖deriv f3 u‖ ≤ 8 * Real.pi * Mh * S := by
      calc ‖f2 u‖ * ‖deriv f3 u‖
          ≤ Mh * (8 * Real.pi * |β|) := mul_le_mul hf2_0 hf3_1 (norm_nonneg _) hMh.le
        _ = (8 * Real.pi * Mh) * |β| := by ring
        _ ≤ (8 * Real.pi * Mh) * S := mul_le_mul_of_nonneg_left hβS (by positivity)
    exact (add_le_add ht1 ht2).trans_eq (by ring)
  have hg_2 : ‖deriv (deriv g) u‖ ≤
      (16 * Mh + 16 * Mh + 64 * Real.pi * Mh +
        (64 * Real.pi ^ 2 + 32 * Real.pi) * Mh) * S ^ 2 := by
    rw [(hg_d2 u (by linarith)).deriv]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, hf3_0, mul_one]
    have hαsq : |α| ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (abs_nonneg α) hαS 2
    have hβsq : |β| ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (abs_nonneg β) hβS 2
    have hα1 : |α| ≤ S ^ 2 := hαS.trans hS_le_sq
    have hβ1 : |β| ≤ S ^ 2 := hβS.trans hS_le_sq
    have hαβ : |α| * |β| ≤ S ^ 2 := by
      simpa [sq] using mul_le_mul hαS hβS (abs_nonneg β) (by linarith)
    have ht1 : ‖deriv (deriv f2) u‖ ≤ (16 * Mh + 16 * Mh) * S ^ 2 := by
      refine hf2_2.trans ?_
      exact (add_le_add (mul_le_mul_of_nonneg_left hα1 (by positivity))
        (mul_le_mul_of_nonneg_left hαsq (by positivity))).trans_eq (by ring)
    have ht2 : 2 * (‖deriv f2 u‖ * ‖deriv f3 u‖) ≤ 64 * Real.pi * Mh * S ^ 2 := by
      calc 2 * (‖deriv f2 u‖ * ‖deriv f3 u‖)
          ≤ 2 * ((4 * Mh * |α|) * (8 * Real.pi * |β|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hf2_1 hf3_1 (norm_nonneg _) (by positivity)) (by norm_num)
        _ = (64 * Real.pi * Mh) * (|α| * |β|) := by ring
        _ ≤ (64 * Real.pi * Mh) * S ^ 2 := mul_le_mul_of_nonneg_left hαβ (by positivity)
    have ht3 : ‖f2 u‖ * ‖deriv (deriv f3) u‖ ≤ (64 * Real.pi ^ 2 + 32 * Real.pi) * Mh * S ^ 2 := by
      calc ‖f2 u‖ * ‖deriv (deriv f3) u‖
          ≤ Mh * ((32 * Real.pi) * |β| + (64 * Real.pi ^ 2) * |β| ^ 2) :=
            mul_le_mul hf2_0 hf3_2 (norm_nonneg _) hMh.le
        _ ≤ Mh * ((32 * Real.pi) * S ^ 2 + (64 * Real.pi ^ 2) * S ^ 2) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (mul_le_mul_of_nonneg_left hβ1 (by positivity))
              (mul_le_mul_of_nonneg_left hβsq (by positivity))) hMh.le
        _ = (64 * Real.pi ^ 2 + 32 * Real.pi) * Mh * S ^ 2 := by ring
    exact (add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring)
  refine ⟨?_, ?_, ?_⟩
  · rw [hF_eq, norm_mul]
    exact mul_le_mul hf1_0 hg_0 (norm_nonneg _) (by norm_num)
  · rw [(hF_d1 u (by linarith)).deriv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (deriv f1 u) (g u), norm_mul (f1 u) (deriv g u)]
    have ht1 : ‖deriv f1 u‖ * ‖g u‖ ≤ (2 * (Mb + 2) * Mh) * S := by
      calc ‖deriv f1 u‖ * ‖g u‖
          ≤ (2 * (Mb + 2)) * Mh := mul_le_mul hf1_1 hg_0 (norm_nonneg _) (by positivity)
        _ ≤ (2 * (Mb + 2) * Mh) * S := le_mul_of_one_le_right (by positivity) hS1
    have ht2 : ‖f1 u‖ * ‖deriv g u‖ ≤ 2 * ((4 * Mh + 8 * Real.pi * Mh) * S) :=
      mul_le_mul hf1_0 hg_1 (norm_nonneg _) (by norm_num)
    exact (add_le_add ht1 ht2).trans_eq (by ring)
  · rw [(hF_d2 u (by linarith)).deriv]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    rw [norm_mul (deriv (deriv f1) u) (g u), norm_mul (2 : ℂ), norm_mul (deriv f1 u) (deriv g u),
      norm_mul (f1 u) (deriv (deriv g) u), Complex.norm_ofNat]
    have ht1 : ‖deriv (deriv f1) u‖ * ‖g u‖ ≤ (2 * (Mb + 4 * Mb + 16) * Mh) * S ^ 2 := by
      calc ‖deriv (deriv f1) u‖ * ‖g u‖
          ≤ (2 * (Mb + 4 * Mb + 16)) * Mh := mul_le_mul hf1_2 hg_0 (norm_nonneg _) (by positivity)
        _ ≤ (2 * (Mb + 4 * Mb + 16) * Mh) * S ^ 2 := le_mul_of_one_le_right (by positivity) h1_le_sq
    have ht2 : 2 * (‖deriv f1 u‖ * ‖deriv g u‖) ≤
        (2 * (2 * (Mb + 2)) * (4 * Mh + 8 * Real.pi * Mh)) * S ^ 2 := by
      calc 2 * (‖deriv f1 u‖ * ‖deriv g u‖)
          ≤ 2 * ((2 * (Mb + 2)) * ((4 * Mh + 8 * Real.pi * Mh) * S)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hf1_1 hg_1 (norm_nonneg _) (by positivity)) (by norm_num)
        _ = (2 * (2 * (Mb + 2)) * (4 * Mh + 8 * Real.pi * Mh)) * S := by ring
        _ ≤ (2 * (2 * (Mb + 2)) * (4 * Mh + 8 * Real.pi * Mh)) * S ^ 2 :=
            mul_le_mul_of_nonneg_left hS_le_sq (by positivity)
    have ht3 : ‖f1 u‖ * ‖deriv (deriv g) u‖ ≤
        (2 * (16 * Mh + 16 * Mh + 64 * Real.pi * Mh +
          (64 * Real.pi ^ 2 + 32 * Real.pi) * Mh)) * S ^ 2 :=
      (mul_le_mul hf1_0 hg_2 (norm_nonneg _) (by norm_num)).trans_eq (by ring)
    exact (add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring)

/-- C^0, C^1, C^2 uniform bounds for weightKernel(alpha, beta) in terms of (1 + |alpha| + |beta|). -/
lemma weightKernel_deriv_bounds :
    ∃ C₀ C₁ C₂ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ (α β u : ℝ),
        ‖weightKernel α β u‖ ≤ C₀ ∧
        ‖deriv (weightKernel α β) u‖ ≤ C₁ * (1 + |α| + |β|) ∧
        ‖deriv (deriv (weightKernel α β)) u‖ ≤ C₂ * (1 + |α| + |β|) ^ 2 := by
  obtain ⟨Mh, hMh, hcd_hat, hhat0, hhat1, hhat2⟩ := bumpHat_deriv_bounds
  obtain ⟨Mb, hMb, hcd_bump, hbump1, hbump2⟩ := bumpFun_deriv_bounds
  let C₀ : ℝ := 2 * Mh
  let K₁ : ℝ := 2 * (Mb + 2) * Mh + 8 * Mh + 16 * Real.pi * Mh
  let K₂ : ℝ := 2 * (Mb + 4 * Mb + 16) * Mh + 2 * (2 * (Mb + 2)) * (4 * Mh + 8 * Real.pi * Mh) +
    2 * (16 * Mh + 16 * Mh + 64 * Real.pi * Mh + (64 * Real.pi ^ 2 + 32 * Real.pi) * Mh)
  refine ⟨C₀, K₁, K₂, by positivity, by positivity, by positivity, ?_⟩
  intro α β u
  by_cases hlow : u < 1 / 2
  · have hev : weightKernel α β =ᶠ[nhds u] (fun _ => (0 : ℂ)) := by
      filter_upwards [Iio_mem_nhds hlow] with x hx
      exact weightKernel_eq_zero_of_le (Set.mem_Iio.mp hx).le
    have h0 : weightKernel α β u = 0 := weightKernel_eq_zero_of_le hlow.le
    have h1 : deriv (weightKernel α β) u = 0 := by rw [hev.deriv_eq]; simp
    have h2 : deriv (deriv (weightKernel α β)) u = 0 := by
      have hev1 : deriv (weightKernel α β) =ᶠ[nhds u] (fun _ => (0 : ℂ)) := by
        filter_upwards [Iio_mem_nhds hlow] with x hx
        have hevx : weightKernel α β =ᶠ[nhds x] (fun _ => (0 : ℂ)) := by
          filter_upwards [Iio_mem_nhds (Set.mem_Iio.mp hx)] with y hy
          exact weightKernel_eq_zero_of_le (Set.mem_Iio.mp hy).le
        rw [hevx.deriv_eq]; simp
      rw [hev1.deriv_eq]; simp
    refine ⟨?_, ?_, ?_⟩
    · rw [h0, norm_zero]; positivity
    · rw [h1, norm_zero]; positivity
    · rw [h2, norm_zero]; positivity
  by_cases hhi : 5 / 2 < u
  · have hev : weightKernel α β =ᶠ[nhds u] (fun _ => (0 : ℂ)) := by
      filter_upwards [Ioi_mem_nhds hhi] with x hx
      exact weightKernel_eq_zero_of_ge (Set.mem_Ioi.mp hx).le
    have h0 : weightKernel α β u = 0 := weightKernel_eq_zero_of_ge hhi.le
    have h1 : deriv (weightKernel α β) u = 0 := by rw [hev.deriv_eq]; simp
    have h2 : deriv (deriv (weightKernel α β)) u = 0 := by
      have hev1 : deriv (weightKernel α β) =ᶠ[nhds u] (fun _ => (0 : ℂ)) := by
        filter_upwards [Ioi_mem_nhds hhi] with x hx
        have hevx : weightKernel α β =ᶠ[nhds x] (fun _ => (0 : ℂ)) := by
          filter_upwards [Ioi_mem_nhds (Set.mem_Ioi.mp hx)] with y hy
          exact weightKernel_eq_zero_of_ge (Set.mem_Ioi.mp hy).le
        rw [hevx.deriv_eq]; simp
      rw [hev1.deriv_eq]; simp
    refine ⟨?_, ?_, ?_⟩
    · rw [h0, norm_zero]; positivity
    · rw [h1, norm_zero]; positivity
    · rw [h2, norm_zero]; positivity
  exact weightKernel_deriv_bounds_Icc hMh hMb hcd_hat hhat0 hhat1 hhat2
    hcd_bump hbump1 hbump2 α β u (le_of_not_gt hlow)

/-- Mean value bound for weightKernel along step h:
||weightKernel a b (u + h) - weightKernel a b u|| <= C1 * (1 + |a| + |b|) * |h|. -/
lemma weightKernel_lipschitz :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (α β u v : ℝ),
      ‖weightKernel α β v - weightKernel α β u‖ ≤ C₁ * (1 + |α| + |β|) * |v - u| := by
  obtain ⟨_, C₁, _, _, hC₁, _, hbd⟩ := weightKernel_deriv_bounds
  refine ⟨C₁, hC₁, ?_⟩
  intro α β u v
  have hdiff : Differentiable ℝ (weightKernel α β) :=
    (weightKernel_contDiff α β).differentiable (by norm_num)
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ)
    (fun x _ => hdiff x)
    (fun x _ => (hbd α β x).2.1)
    convex_univ (Set.mem_univ u) (Set.mem_univ v)
  simpa [Real.norm_eq_abs] using hlip

/-- Pointwise integrable Fourier majorant M(xi) = 1 if |xi| <= 1 else 1 / xi^2. -/
noncomputable def fourierMajorant (ξ : ℝ) : ℝ :=
  if |ξ| ≤ 1 then 1 else 1 / ξ ^ 2

lemma fourierMajorant_pos (ξ : ℝ) : 0 < fourierMajorant ξ := by
  unfold fourierMajorant
  split_ifs with h
  · norm_num
  · have hne : ξ ≠ 0 := by intro hz; rw [hz, abs_zero] at h; linarith
    positivity

lemma fourierMajorant_integrable_and_integral :
    Integrable fourierMajorant ∧ ∫ ξ : ℝ, fourierMajorant ξ = 4 := by
  let g1 (ξ : ℝ) : ℝ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ)) ξ
  let g2 (ξ : ℝ) : ℝ := Set.indicator (Set.Ioi (1 : ℝ)) (fun x => x ^ (-2 : ℝ)) ξ
  let g3 (ξ : ℝ) : ℝ := Set.indicator (Set.Iio (-1 : ℝ)) (fun x => (-x) ^ (-2 : ℝ)) ξ
  have h1 : Integrable g1 :=
    IntegrableOn.integrable_indicator (integrableOn_const (by simp : volume (Set.Icc (-1 : ℝ) 1) ≠ ⊤))
      measurableSet_Icc
  have h2 : Integrable g2 :=
    (integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) (by norm_num)).integrable_indicator
      measurableSet_Ioi
  have h3 : Integrable g3 := by
    refine h2.comp_neg.congr ?_
    filter_upwards with x
    have hiff : (1 < -x) ↔ (x < -1) := by constructor <;> intro h <;> linarith
    simp [g2, g3, Set.indicator, Set.mem_Iio, Set.mem_Ioi, hiff]
  have heq : ∀ ξ : ℝ, fourierMajorant ξ = g1 ξ + g2 ξ + g3 ξ := by
    intro ξ
    dsimp only [fourierMajorant, g1, g2, g3]
    by_cases h1le : |ξ| ≤ 1
    · have hmem : ξ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp h1le
      have hno1 : ξ ∉ Set.Ioi (1 : ℝ) := by simp [Set.mem_Ioi]; linarith [hmem.2]
      have hno2 : ξ ∉ Set.Iio (-1 : ℝ) := by simp [Set.mem_Iio]; linarith [hmem.1]
      simp [h1le, hmem, hno1, hno2]
    · have hgt : 1 < |ξ| := lt_of_not_ge h1le
      have hno0 : ξ ∉ Set.Icc (-1 : ℝ) 1 := fun hm => h1le (abs_le.mpr hm)
      rcases lt_or_gt_of_ne (show ξ ≠ 0 by intro hz; rw [hz, abs_zero] at hgt; linarith) with hneg | hpos
      · have hm2 : ξ ∈ Set.Iio (-1 : ℝ) := by rw [abs_of_neg hneg] at hgt; simp [Set.mem_Iio]; linarith
        have hno1 : ξ ∉ Set.Ioi (1 : ℝ) := by simp [Set.mem_Ioi]; linarith
        simp only [h1le, ↓reduceIte, Set.indicator_of_notMem hno0, Set.indicator_of_notMem hno1,
          Set.indicator_of_mem hm2, zero_add]
        rw [Real.rpow_neg (by linarith), Real.rpow_two, neg_sq, one_div]
      · have hm1 : ξ ∈ Set.Ioi (1 : ℝ) := by rw [abs_of_pos hpos] at hgt; exact hgt
        have hno2 : ξ ∉ Set.Iio (-1 : ℝ) := by simp [Set.mem_Iio]; linarith
        simp only [h1le, ↓reduceIte, Set.indicator_of_notMem hno0, Set.indicator_of_mem hm1,
          Set.indicator_of_notMem hno2, zero_add, add_zero]
        rw [Real.rpow_neg hpos.le, Real.rpow_two, one_div]
  have hint : Integrable fourierMajorant :=
    ((h1.add h2).add h3).congr (Filter.Eventually.of_forall fun ξ => (heq ξ).symm)
  refine ⟨hint, ?_⟩
  have hIeq : (∫ ξ : ℝ, fourierMajorant ξ) = (∫ ξ : ℝ, g1 ξ) + (∫ ξ : ℝ, g2 ξ) + (∫ ξ : ℝ, g3 ξ) := by
    have h12 : Integrable (fun ξ : ℝ => g1 ξ + g2 ξ) := h1.add h2
    rw [← integral_add h1 h2, ← integral_add h12 h3]
    exact integral_congr_ae (Filter.Eventually.of_forall heq)
  rw [hIeq]
  have hI1 : ∫ ξ : ℝ, g1 ξ = 2 := by
    dsimp only [g1]
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real_def,
      Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hI2 : ∫ ξ : ℝ, g2 ξ = 1 := by
    dsimp only [g2]
    rw [integral_indicator measurableSet_Ioi,
      integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)]
    norm_num
  have hI3 : ∫ ξ : ℝ, g3 ξ = 1 := by
    have hneg := Measure.integral_comp_mul_left g2 (-1 : ℝ)
    simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_mul, one_mul] at hneg
    have hcongr : ∫ ξ : ℝ, g3 ξ = ∫ ξ : ℝ, g2 (-ξ) := by
      apply integral_congr_ae; filter_upwards with x
      have hiff : (1 < -x) ↔ (x < -1) := by constructor <;> intro h <;> linarith
      simp [g2, g3, Set.indicator, Set.mem_Iio, Set.mem_Ioi, hiff]
    rw [hcongr, hneg, hI2]
  linarith

/-- 1D Fourier inversion, L^1 Fourier norm bound, and pointwise majorant for weightKernel(alpha, beta). -/
theorem weightKernel_fourier_separation :
    ∃ C : ℝ, 0 < C ∧ ∀ (α β : ℝ),
      Integrable (𝓕 (weightKernel α β)) ∧
      (∫ ξ : ℝ, ‖𝓕 (weightKernel α β) ξ‖) ≤ C * (1 + |α| + |β|) ^ 2 ∧
      (∀ ξ : ℝ, ‖𝓕 (weightKernel α β) ξ‖ ≤ C * (1 + |α| + |β|) ^ 2 * fourierMajorant ξ) ∧
      (∀ u : ℝ, weightKernel α β u = ∫ ξ : ℝ, 𝓕 (weightKernel α β) ξ * eC (ξ * u)) := by
  obtain ⟨C₀, _, C₂, hC₀, _, hC₂, hbd⟩ := weightKernel_deriv_bounds
  refine ⟨6 * C₀ + 3 * C₂, by positivity, ?_⟩
  intro α β
  let F := weightKernel α β
  have hF_cd : ContDiff ℝ 2 F := weightKernel_contDiff α β
  have hF_cont : Continuous F := hF_cd.continuous
  have hF_supp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 3 → F x = 0 := by
    intro x hx
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hlt | hgt
    · exact weightKernel_eq_zero_of_le (by linarith)
    · exact weightKernel_eq_zero_of_ge (by linarith)
  have hF_cs : HasCompactSupport F :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun x hx => by
      by_contra hnot; exact hx (hF_supp x hnot))
  have hF_int : Integrable F := hF_cont.integrable_of_hasCompactSupport hF_cs
  -- Fourier transform equals interval integral over [0, 3].
  have hFhat_int : ∀ ξ : ℝ, 𝓕 F ξ = ∫ u in (0 : ℝ)..3, eC (-(u * ξ)) * F u := by
    intro ξ
    rw [fourier_real_eq_eC, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 3)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Ioc 0 3)]
    intro x hx
    have hnot : x ∉ Set.Icc (0 : ℝ) 3 ∨ x = 0 := by
      simp only [Set.mem_Ioc, Set.mem_Icc] at hx ⊢
      by_cases hx0 : x = 0
      · right; exact hx0
      · left; intro ⟨h1, h2⟩; exact hx ⟨lt_of_le_of_ne h1 (Ne.symm hx0), h2⟩
    rcases hnot with hnot | rfl
    · rw [hF_supp x hnot, mul_zero]
    · dsimp only [F]; rw [weightKernel_eq_zero_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_zero]
  -- Bound 1: ||Fhat xi|| <= 3 * C0 for all xi.
  have hbd_small : ∀ ξ : ℝ, ‖𝓕 F ξ‖ ≤ 3 * C₀ := by
    intro ξ
    rw [hFhat_int ξ]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 3)
      (C := C₀) (f := fun u => eC (-(u * ξ)) * F u) (fun u _ => by
        rw [norm_mul, norm_eC, one_mul]; exact (hbd α β u).1)
    simpa [abs_of_pos (by norm_num : (0 : ℝ) < 3 - 0)] using hle.trans_eq (by ring)
  -- Bound 2: ||Fhat xi|| <= 3 * C2 * (1 + |alpha| + |beta|)^2 / (4 * pi^2 * xi^2) for xi != 0.
  have hbd_large : ∀ ξ : ℝ, ξ ≠ 0 →
      ‖𝓕 F ξ‖ ≤ 3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2 * ξ ^ 2) := by
    intro ξ hξ
    rw [hFhat_int ξ]
    let c : ℂ := ((-2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
    have hc_ne : c ≠ 0 := by
      dsimp only [c]
      apply mul_ne_zero _ Complex.I_ne_zero
      rw [Complex.ofReal_ne_zero]
      exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_pos.ne') hξ
    have hev_deriv : ∀ u : ℝ, HasDerivAt (fun x : ℝ => (1 / c) * eC (-(x * ξ))) (eC (-(u * ξ))) u := by
      intro u
      have hr : HasDerivAt (fun x : ℝ => 2 * Real.pi * (-(x * ξ))) (-2 * Real.pi * ξ) u := by
        have h1 : HasDerivAt (fun x : ℝ => -(x * ξ)) (-ξ) u := by
          simpa using ((hasDerivAt_id u).mul_const ξ).fun_neg
        exact (h1.const_mul (2 * Real.pi)).congr_deriv (by ring)
      have harg : HasDerivAt (fun x : ℝ => ((2 * Real.pi * (-(x * ξ)) : ℝ) : ℂ) * Complex.I) c u :=
        hr.ofReal_comp.mul_const Complex.I
      have hexp := harg.cexp.const_mul (1 / c)
      refine hexp.congr_deriv ?_
      unfold eC
      field_simp [hc_ne]
    have hF0 : F 0 = 0 := weightKernel_eq_zero_of_le (by norm_num)
    have hF3 : F 3 = 0 := weightKernel_eq_zero_of_ge (by norm_num)
    have hdF0 : deriv F 0 = 0 := by
      have hev : F =ᶠ[nhds (0 : ℝ)] (fun _ => (0 : ℂ)) := by
        filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
        exact weightKernel_eq_zero_of_le (Set.mem_Iio.mp hx).le
      rw [hev.deriv_eq]; simp
    have hdF3 : deriv F 3 = 0 := by
      have hev : F =ᶠ[nhds (3 : ℝ)] (fun _ => (0 : ℂ)) := by
        filter_upwards [Ioi_mem_nhds (by norm_num : (5 / 2 : ℝ) < 3)] with x hx
        exact weightKernel_eq_zero_of_ge (Set.mem_Ioi.mp hx).le
      rw [hev.deriv_eq]; simp
    have hF_d1 : ∀ x ∈ Set.uIcc (0 : ℝ) 3, HasDerivAt F (deriv F x) x := fun x _ =>
      (hF_cd.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hF_cd1 : ContDiff ℝ 1 (deriv F) := hF_cd.deriv' (n := 1)
    have hF_d2 : ∀ x ∈ Set.uIcc (0 : ℝ) 3, HasDerivAt (deriv F) (deriv (deriv F) x) x := fun x _ =>
      (hF_cd1.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hd1_cont : Continuous (deriv F) := hF_cd1.continuous
    have hd2_cont : Continuous (deriv (deriv F)) := (hF_cd1.deriv' (n := 0)).continuous
    have heC_cont : Continuous (fun u : ℝ => eC (-(u * ξ))) := by
      unfold eC; fun_prop
    -- First integration by parts:
    have hibp1 : (∫ u in (0 : ℝ)..3, eC (-(u * ξ)) * F u) =
        -(1 / c) * ∫ u in (0 : ℝ)..3, eC (-(u * ξ)) * deriv F u := by
      have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := F) (u' := deriv F)
        (v := fun x => (1 / c) * eC (-(x * ξ))) (v' := fun x => eC (-(x * ξ)))
        hF_d1 (fun x _ => hev_deriv x)
        (hd1_cont.intervalIntegrable 0 3) (heC_cont.intervalIntegrable 0 3)
      rw [hF3, hF0, zero_mul, zero_mul, sub_zero, zero_sub] at h1
      have hcomm : (∫ u in (0 : ℝ)..3, eC (-(u * ξ)) * F u) =
          ∫ u in (0 : ℝ)..3, F u * eC (-(u * ξ)) := by
        apply intervalIntegral.integral_congr; intro u _; ring
      rw [hcomm, h1]
      have hpull : (∫ u in (0 : ℝ)..3, deriv F u * ((1 / c) * eC (-(u * ξ)))) =
          (1 / c) * ∫ u in (0 : ℝ)..3, eC (-(u * ξ)) * deriv F u := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr; intro u _; ring
      rw [hpull]; ring
    -- Second integration by parts:
    have hibp2 : (∫ u in (0 : ℝ)..3, eC (-(u * ξ)) * deriv F u) =
        -(1 / c) * ∫ u in (0 : ℝ)..3, eC (-(u * ξ)) * deriv (deriv F) u := by
      have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (u := deriv F) (u' := deriv (deriv F))
        (v := fun x => (1 / c) * eC (-(x * ξ))) (v' := fun x => eC (-(x * ξ)))
        hF_d2 (fun x _ => hev_deriv x)
        (hd2_cont.intervalIntegrable 0 3) (heC_cont.intervalIntegrable 0 3)
      rw [hdF3, hdF0, zero_mul, zero_mul, sub_zero, zero_sub] at h2
      have hcomm : (∫ u in (0 : ℝ)..3, eC (-(u * ξ)) * deriv F u) =
          ∫ u in (0 : ℝ)..3, deriv F u * eC (-(u * ξ)) := by
        apply intervalIntegral.integral_congr; intro u _; ring
      rw [hcomm, h2]
      have hpull : (∫ u in (0 : ℝ)..3, deriv (deriv F) u * ((1 / c) * eC (-(u * ξ)))) =
          (1 / c) * ∫ u in (0 : ℝ)..3, eC (-(u * ξ)) * deriv (deriv F) u := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr; intro u _; ring
      rw [hpull]; ring
    rw [hibp1, hibp2, norm_mul, norm_mul, norm_neg]
    have hcnorm : ‖(1 : ℂ) / c‖ = 1 / (2 * Real.pi * |ξ|) := by
      rw [one_div, norm_inv, one_div]
      dsimp only [c]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]
    rw [hcnorm]
    have hint_le : ‖∫ u in (0 : ℝ)..3, eC (-(u * ξ)) * deriv (deriv F) u‖ ≤
        3 * (C₂ * (1 + |α| + |β|) ^ 2) := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 3)
        (C := C₂ * (1 + |α| + |β|) ^ 2) (f := fun u => eC (-(u * ξ)) * deriv (deriv F) u)
        (fun u _ => by rw [norm_mul, norm_eC, one_mul]; exact (hbd α β u).2.2)
      simpa [abs_of_pos (by norm_num : (0 : ℝ) < 3 - 0)] using hle.trans_eq (by ring)
    calc (1 / (2 * Real.pi * |ξ|)) * ((1 / (2 * Real.pi * |ξ|)) *
            ‖∫ u in (0 : ℝ)..3, eC (-(u * ξ)) * deriv (deriv F) u‖)
        ≤ (1 / (2 * Real.pi * |ξ|)) * ((1 / (2 * Real.pi * |ξ|)) * (3 * (C₂ * (1 + |α| + |β|) ^ 2))) := by
          apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hint_le (by positivity)) (by positivity)
      _ = 3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2 * ξ ^ 2) := by
          rw [← sq_abs ξ]
          field_simp [Real.pi_pos.ne', (abs_pos.mpr hξ).ne']
          ring
  -- Majorize ||Fhat xi|| by an explicit integrable function M_dom(xi) on R:
  let dom (ξ : ℝ) : ℝ :=
    if |ξ| ≤ 1 then 3 * C₀ else 3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2 * ξ ^ 2)
  have hdom_le : ∀ ξ : ℝ, ‖𝓕 F ξ‖ ≤ dom ξ := by
    intro ξ
    dsimp only [dom]
    split_ifs with h
    · exact hbd_small ξ
    · have hne : ξ ≠ 0 := by intro hz; rw [hz, abs_zero] at h; linarith
      exact hbd_large ξ hne
  have hdom_split :
      let g1 (ξ : ℝ) : ℝ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => 3 * C₀) ξ
      let g2 (ξ : ℝ) : ℝ := Set.indicator (Set.Ioi (1 : ℝ))
        (fun x => (3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2)) * (x ^ (-2 : ℝ))) ξ
      let g3 (ξ : ℝ) : ℝ := Set.indicator (Set.Iio (-1 : ℝ))
        (fun x => (3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2)) * ((-x) ^ (-2 : ℝ))) ξ
      Integrable g1 ∧ Integrable g2 ∧ Integrable g3 ∧ ∀ ξ : ℝ, dom ξ = g1 ξ + g2 ξ + g3 ξ := by
    have h1 : Integrable (fun ξ : ℝ => Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => 3 * C₀) ξ) :=
      IntegrableOn.integrable_indicator (integrableOn_const (by simp : volume (Set.Icc (-1 : ℝ) 1) ≠ ⊤))
        measurableSet_Icc
    have h2 : Integrable (fun ξ : ℝ => Set.indicator (Set.Ioi (1 : ℝ))
        (fun x => (3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2)) * (x ^ (-2 : ℝ))) ξ) := by
      have hi : IntegrableOn (fun x : ℝ => (3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2)) * (x ^ (-2 : ℝ)))
          (Set.Ioi (1 : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (a := -2) (c := 1) (by norm_num) (by norm_num)).const_mul _
      exact hi.integrable_indicator measurableSet_Ioi
    have h3 : Integrable (fun ξ : ℝ => Set.indicator (Set.Iio (-1 : ℝ))
        (fun x => (3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2)) * ((-x) ^ (-2 : ℝ))) ξ) := by
      refine h2.comp_neg.congr ?_
      filter_upwards with x
      have hiff : (1 < -x) ↔ (x < -1) := by constructor <;> intro h <;> linarith
      simp [Set.indicator, Set.mem_Iio, Set.mem_Ioi, hiff]
    refine ⟨h1, h2, h3, ?_⟩
    intro ξ
    dsimp only [dom]
    by_cases h1le : |ξ| ≤ 1
    · have hmem : ξ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp h1le
      have hno1 : ξ ∉ Set.Ioi (1 : ℝ) := by simp [Set.mem_Ioi]; linarith [hmem.2]
      have hno2 : ξ ∉ Set.Iio (-1 : ℝ) := by simp [Set.mem_Iio]; linarith [hmem.1]
      simp [h1le, hmem, hno1, hno2]
    · have hgt : 1 < |ξ| := lt_of_not_ge h1le
      have hno0 : ξ ∉ Set.Icc (-1 : ℝ) 1 := fun hm => h1le (abs_le.mpr hm)
      rcases lt_or_gt_of_ne (show ξ ≠ 0 by intro hz; rw [hz, abs_zero] at hgt; linarith) with hneg | hpos
      · have hm2 : ξ ∈ Set.Iio (-1 : ℝ) := by rw [abs_of_neg hneg] at hgt; simp [Set.mem_Iio]; linarith
        have hno1 : ξ ∉ Set.Ioi (1 : ℝ) := by simp [Set.mem_Ioi]; linarith
        simp only [h1le, ↓reduceIte, Set.indicator_of_notMem hno0, Set.indicator_of_notMem hno1,
          Set.indicator_of_mem hm2, zero_add]
        have hpow : (-ξ) ^ (-2 : ℝ) = 1 / ξ ^ 2 := by
          rw [Real.rpow_neg (by linarith), Real.rpow_two, neg_sq, one_div]
        rw [hpow]; ring
      · have hm1 : ξ ∈ Set.Ioi (1 : ℝ) := by rw [abs_of_pos hpos] at hgt; exact hgt
        have hno2 : ξ ∉ Set.Iio (-1 : ℝ) := by simp [Set.mem_Iio]; linarith
        simp only [h1le, ↓reduceIte, Set.indicator_of_notMem hno0, Set.indicator_of_mem hm1,
          Set.indicator_of_notMem hno2, zero_add, add_zero]
        have hpow : ξ ^ (-2 : ℝ) = 1 / ξ ^ 2 := by
          rw [Real.rpow_neg hpos.le, Real.rpow_two, one_div]
        rw [hpow]; ring
  obtain ⟨h1, h2, h3, hdom_eq⟩ := hdom_split
  have hdom_int : Integrable dom := by
    refine ((h1.add h2).add h3).congr ?_
    filter_upwards with ξ
    exact (hdom_eq ξ).symm
  have hFhat_cont : Continuous (𝓕 F) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hF_int
  have hFhat_integrable : Integrable (𝓕 F) :=
    hdom_int.mono' hFhat_cont.aestronglyMeasurable (Filter.Eventually.of_forall hdom_le)
  have hdom_integral : (∫ ξ : ℝ, dom ξ) ≤ (6 * C₀ + 3 * C₂) * (1 + |α| + |β|) ^ 2 := by
    have hEq : (∫ ξ : ℝ, dom ξ) =
        (∫ ξ : ℝ, Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => 3 * C₀) ξ) +
        (∫ ξ : ℝ, Set.indicator (Set.Ioi (1 : ℝ))
          (fun x => (3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2)) * (x ^ (-2 : ℝ))) ξ) +
        (∫ ξ : ℝ, Set.indicator (Set.Iio (-1 : ℝ))
          (fun x => (3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2)) * ((-x) ^ (-2 : ℝ))) ξ) := by
      have h12 : Integrable (fun ξ : ℝ =>
          Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => 3 * C₀) ξ +
          Set.indicator (Set.Ioi (1 : ℝ))
            (fun x => (3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2)) * (x ^ (-2 : ℝ))) ξ) :=
        h1.add h2
      rw [← integral_add h1 h2, ← integral_add h12 h3]
      apply integral_congr_ae
      filter_upwards with ξ
      exact hdom_eq ξ
    rw [hEq]
    have hI1 : (∫ ξ : ℝ, Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => 3 * C₀) ξ) = 6 * C₀ := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real_def,
        Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      norm_num; ring
    have hI2 : (∫ ξ : ℝ, Set.indicator (Set.Ioi (1 : ℝ))
          (fun x => (3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2)) * (x ^ (-2 : ℝ))) ξ) =
        3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2) := by
      rw [integral_indicator measurableSet_Ioi, integral_const_mul,
        integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)]
      norm_num
    have hI3 : (∫ ξ : ℝ, Set.indicator (Set.Iio (-1 : ℝ))
          (fun x => (3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2)) * ((-x) ^ (-2 : ℝ))) ξ) =
        3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2) := by
      have hneg := Measure.integral_comp_mul_left
        (fun ξ : ℝ => Set.indicator (Set.Ioi (1 : ℝ))
          (fun x => (3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2)) * (x ^ (-2 : ℝ))) ξ) (-1 : ℝ)
      simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_mul, one_mul] at hneg
      have hcongr : (∫ ξ : ℝ, Set.indicator (Set.Iio (-1 : ℝ))
            (fun x => (3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2)) * ((-x) ^ (-2 : ℝ))) ξ) =
          ∫ ξ : ℝ, Set.indicator (Set.Ioi (1 : ℝ))
            (fun x => (3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2)) * (x ^ (-2 : ℝ))) (-ξ) := by
        apply integral_congr_ae; filter_upwards with x
        have hiff : (1 < -x) ↔ (x < -1) := by constructor <;> intro h <;> linarith
        simp [Set.indicator, Set.mem_Iio, Set.mem_Ioi, hiff]
      rw [hcongr, hneg, hI2]
    rw [hI1, hI2, hI3]
    have hSsq : (1 : ℝ) ≤ (1 + |α| + |β|) ^ 2 := by
      have : (1 : ℝ) ≤ 1 + |α| + |β| := by linarith [abs_nonneg α, abs_nonneg β]
      nlinarith
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hdiv_le : 3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2) ≤
        3 / 2 * C₂ * (1 + |α| + |β|) ^ 2 := by
      have hden : (2 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith
      calc 3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2)
          ≤ 3 * C₂ * (1 + |α| + |β|) ^ 2 / 2 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
        _ = 3 / 2 * C₂ * (1 + |α| + |β|) ^ 2 := by ring
    nlinarith
  have hnorm_le : (∫ ξ : ℝ, ‖𝓕 F ξ‖) ≤ (6 * C₀ + 3 * C₂) * (1 + |α| + |β|) ^ 2 :=
    (integral_mono hFhat_integrable.norm hdom_int hdom_le).trans hdom_integral
  have hpt_le : ∀ ξ : ℝ, ‖𝓕 F ξ‖ ≤ (6 * C₀ + 3 * C₂) * (1 + |α| + |β|) ^ 2 * fourierMajorant ξ := by
    intro ξ
    refine (hdom_le ξ).trans ?_
    dsimp only [dom, fourierMajorant]
    have hSsq : (1 : ℝ) ≤ (1 + |α| + |β|) ^ 2 := by
      have : (1 : ℝ) ≤ 1 + |α| + |β| := by linarith [abs_nonneg α, abs_nonneg β]
      nlinarith
    split_ifs with h1le
    · rw [mul_one]
      have h1 : 3 * C₀ ≤ 6 * C₀ + 3 * C₂ := by linarith
      exact h1.trans (le_mul_of_one_le_right (by positivity) hSsq)
    · have hpi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by
        have := Real.pi_gt_three; nlinarith
      have hcoef : 3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2) ≤
          (6 * C₀ + 3 * C₂) * (1 + |α| + |β|) ^ 2 := by
        calc 3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2)
            ≤ 3 * C₂ * (1 + |α| + |β|) ^ 2 / 1 :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi
          _ = 3 * C₂ * (1 + |α| + |β|) ^ 2 := div_one _
          _ ≤ (6 * C₀ + 3 * C₂) * (1 + |α| + |β|) ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc 3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2 * ξ ^ 2)
          = (3 * C₂ * (1 + |α| + |β|) ^ 2 / (4 * Real.pi ^ 2)) * (1 / ξ ^ 2) := by ring
        _ ≤ (6 * C₀ + 3 * C₂) * (1 + |α| + |β|) ^ 2 * (1 / ξ ^ 2) :=
            mul_le_mul_of_nonneg_right hcoef (by positivity)
  refine ⟨hFhat_integrable, hnorm_le, hpt_le, ?_⟩
  intro u
  have hinv := hF_cont.fourierInv_fourier_eq hF_int hFhat_integrable
  have hval := congrFun hinv u
  change F u = _
  rw [← hval, fourierInv_real_eq_eC]
  apply integral_congr_ae
  filter_upwards with ξ
  ring

end SwitchSqrt
