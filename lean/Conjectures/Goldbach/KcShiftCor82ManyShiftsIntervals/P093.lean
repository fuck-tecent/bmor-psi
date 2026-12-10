import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P013
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P017
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P044
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P062
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P082

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Lem41E.
Source SHA256 0c766511079a7514a817de961bee6581b1f5721b65321d690daa927ba6c806d9; Git blob 82a0e8a58e712e8714f8f5e289b823966834228f.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! Lemma 4.1, part E: decay and integrability of the transform, inversion, the change of
variables `τ ↦ ((τ₁ + τ₂)/(2π), (τ₁ - τ₂)/(4π))`, and `Lem41Stmt`. -/

namespace KcShiftTII.L41

open Complex MeasureTheory FourierTransform

theorem hcs_of_supp (f : ℝ → ℂ) (lo hi : ℝ) (h : ∀ t, f t ≠ 0 → lo ≤ t ∧ t ≤ hi) :
    HasCompactSupport f :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport f)
    (closure_minimal (fun t ht => h t ht) isClosed_Icc)

theorem sq_le_two_mul (x : ℝ) : 1 + x ^ 2 ≤ 2 * (1 + |x| ^ 8) := by
  have h := abs_nonneg x
  rw [← sq_abs]
  rcases le_total |x| 1 with h1 | h1
  · have : |x| ^ 2 ≤ 1 := pow_le_one₀ h h1
    nlinarith [pow_nonneg h 8]
  · have : |x| ^ 2 ≤ |x| ^ 8 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith

theorem sq_sq_le (x : ℝ) : (1 + x ^ 2) ^ 2 ≤ 4 * (1 + |x| ^ 8) := by
  have h := abs_nonneg x
  rw [show x ^ 2 = |x| ^ 2 from (sq_abs x).symm]
  rcases le_total |x| 1 with h1 | h1
  · have a : |x| ^ 2 ≤ 1 := pow_le_one₀ h h1
    have b : 0 ≤ |x| ^ 2 := by positivity
    nlinarith [pow_nonneg h 8]
  · have a : |x| ^ 2 ≤ |x| ^ 8 := pow_le_pow_right₀ h1 (by norm_num)
    have b : |x| ^ 4 ≤ |x| ^ 8 := pow_le_pow_right₀ h1 (by norm_num)
    have e : (1 + |x| ^ 2) ^ 2 = 1 + 2 * |x| ^ 2 + |x| ^ 4 := by ring
    rw [e]
    linarith [pow_nonneg h 8]

theorem integrable_of_decay (f : ℝ → ℂ) (hf : Continuous f) (c : ℝ)
    (h : ∀ x, (1 + |x| ^ 8) * ‖f x‖ ≤ c) : Integrable f := by
  refine (integrable_inv_one_add_sq.const_mul (2 * c)).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun x => ?_))
  have h1 := sq_le_two_mul x
  have h2 := h x
  have hp : 0 < 1 + x ^ 2 := by positivity
  have hn := norm_nonneg (f x)
  rw [← div_eq_mul_inv, le_div_iff₀ hp]
  nlinarith

/-- One-dimensional inversion in the normalisation `e(x) = exp(2πix)`. -/
theorem inv1 (f : ℝ → ℂ) (hf : Integrable f) (hc : Continuous f) (hF : Integrable (𝓕 f))
    (v : ℝ) : ∫ w, Complex.exp (↑(2 * Real.pi * w * v) * I) * 𝓕 f w = f v := by
  have h := hf.fourierInv_fourier_eq hF hc.continuousAt (v := v)
  rw [← h, Real.fourierInv_eq']
  simp only [smul_eq_mul]
  congr 1
  ext w
  congr 3
  simp [mul_comm] <;> ring

/-- The linear change of variables. -/
noncomputable def Mlin (a b : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
  LinearMap.prod (a • LinearMap.fst ℝ ℝ ℝ + a • LinearMap.snd ℝ ℝ ℝ)
    (b • LinearMap.fst ℝ ℝ ℝ - b • LinearMap.snd ℝ ℝ ℝ)

theorem det_Mlin (a b : ℝ) : LinearMap.det (Mlin a b) = -(2 * a * b) := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Mlin]
  ring

theorem Mlin_apply (a b : ℝ) (τ : ℝ × ℝ) :
    Mlin a b τ = (a * τ.1 + a * τ.2, b * τ.1 - b * τ.2) := by
  simp [Mlin]

theorem Mlin_meas (a b : ℝ) : Measurable (Mlin a b) :=
  (LinearMap.continuous_of_finiteDimensional (Mlin a b)).measurable

theorem map_Mlin (a b : ℝ) (hab : a * b ≠ 0) :
    Measure.map (Mlin a b) (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal |(2 * a * b)⁻¹| • (volume : Measure (ℝ × ℝ)) := by
  have hdet : LinearMap.det (Mlin a b) ≠ 0 := by
    rw [det_Mlin]; intro h; apply hab; linarith
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (ℝ × ℝ))) hdet,
    det_Mlin, inv_neg, abs_neg]

theorem integral_comp_Mlin (a b : ℝ) (hab : a * b ≠ 0) (G : ℝ × ℝ → ℂ) (hG : Continuous G) :
    ∫ τ, G (Mlin a b τ) = ((|(2 * a * b)⁻¹| : ℝ) : ℂ) * ∫ p, G p := by
  rw [← integral_map (Mlin_meas a b).aemeasurable hG.aestronglyMeasurable, map_Mlin a b hab,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), Complex.real_smul]

theorem integrable_comp_Mlin (a b : ℝ) (hab : a * b ≠ 0) (G : ℝ × ℝ → ℂ) (hG : Continuous G)
    (hi : Integrable G) : Integrable (fun τ => G (Mlin a b τ)) := by
  have := (integrable_map_measure (μ := (volume : Measure (ℝ × ℝ))) hG.aestronglyMeasurable
    (Mlin_meas a b).aemeasurable).mp (by rw [map_Mlin a b hab]; exact hi.smul_measure ENNReal.ofReal_ne_top)
  exact this

theorem pow8_le (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (1 + α) ^ 4 * (1 + β) ^ 4 ≤ 2 ^ 8 * (1 + α ^ 8 + β ^ 8) := by
  set m := max α β with hm
  have hαm : α ≤ m := le_max_left _ _
  have hβm : β ≤ m := le_max_right _ _
  have hm0 : 0 ≤ m := le_trans hα hαm
  have h1 : (1 + α) * (1 + β) ≤ (1 + m) ^ 2 := by nlinarith
  have h2 : (1 + α) ^ 4 * (1 + β) ^ 4 ≤ (1 + m) ^ 8 := by
    rw [← mul_pow, show (1 + m) ^ 8 = ((1 + m) ^ 2) ^ 4 by ring]
    exact pow_le_pow_left₀ (by positivity) h1 4
  have h3 : m ^ 8 ≤ α ^ 8 + β ^ 8 := by
    rcases max_choice α β with h | h
    · rw [hm, h]; nlinarith [pow_nonneg hβ 8]
    · rw [hm, h]; nlinarith [pow_nonneg hα 8]
  refine le_trans h2 ?_
  rcases le_total m 1 with hm1 | hm1
  · have : (1 + m) ^ 8 ≤ 2 ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
    nlinarith [pow_nonneg hα 8, pow_nonneg hβ 8]
  · have : (1 + m) ^ 8 ≤ (2 * m) ^ 8 := pow_le_pow_left₀ (by positivity) (by linarith) 8
    rw [mul_pow] at this
    nlinarith

section

variable {ψ ρ : ℝ → ℝ} (Ξ lamv : ℝ)

theorem sliceS_contDiff (hψ : IsCutoff ψ) (hρ : IsRho ρ) (d : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun s => kk ψ ρ Ξ lamv (s, d)) := by
  have e : (fun s => kk ψ ρ Ξ lamv (s, d)) = slice ψ ρ lamv
      (fun s => Ξ * (Real.exp (s + d / 2) - Real.exp (s - d / 2)))
      (fun s => Real.exp (s + d / 2)) (fun s => Real.exp (s - d / 2)) := rfl
  rw [e]
  exact slice_contDiff ψ ρ hψ.1 hρ.1 lamv _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)

theorem sliceD_contDiff (hψ : IsCutoff ψ) (hρ : IsRho ρ) (s : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun d => kk ψ ρ Ξ lamv (s, d)) := by
  have e : (fun d => kk ψ ρ Ξ lamv (s, d)) = slice ψ ρ lamv
      (fun d => Ξ * (Real.exp (s + d / 2) - Real.exp (s - d / 2)))
      (fun d => Real.exp (s + d / 2)) (fun d => Real.exp (s - d / 2)) := by
    funext d; rfl
  rw [e]
  exact slice_contDiff ψ ρ hψ.1 hρ.1 lamv _ _ _ (by fun_prop) (by fun_prop) (by fun_prop)

variable (Mψ Mρ : ℝ)

theorem gS_decay (hψ : IsCutoff ψ) (hρ : IsRho ρ) (hMψ : 0 ≤ Mψ) (hMρ : 0 ≤ Mρ)
    (hψb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ψ u‖ ≤ Mψ)
    (hρb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ρ u‖ ≤ Mρ) (hΞ : 10 ≤ |Ξ|) (ξ d : ℝ) :
    (1 + |ξ| ^ 8) * ‖gS ψ ρ Ξ lamv ξ d‖ ≤
      5 * (1 + ((2 * Real.pi) ^ 8)⁻¹ * (Cst Mψ Mρ * (110 * (1 + |lamv|)) ^ 8)) := by
  rw [gS_eq]
  have h := fourier_decay (fun s => kk ψ ρ Ξ lamv (s, d)) (sliceS_contDiff Ξ lamv hψ hρ d) (-1) 4
    (by norm_num) (fun s h => by
      obtain ⟨a1, a2, -⟩ := kk_supp ψ ρ hψ hρ Ξ lamv hΞ _ h; exact ⟨a1, a2⟩)
    (fun s => norm_kk_le ψ ρ hψ hρ Ξ lamv _) _
    (kk_s8 ψ ρ Ξ lamv hψ hρ Mψ Mρ hMψ hMρ hψb hρb d) ξ
  rw [show (4 : ℝ) - -1 = 5 by norm_num] at h
  exact h

theorem gD_decay (hψ : IsCutoff ψ) (hρ : IsRho ρ) (hMψ : 0 ≤ Mψ) (hMρ : 0 ≤ Mρ)
    (hψb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ψ u‖ ≤ Mψ)
    (hρb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ρ u‖ ≤ Mρ) (hΞ : 10 ≤ |Ξ|) (s η : ℝ) :
    (1 + |η| ^ 8) * ‖gD ψ ρ Ξ lamv s η‖ ≤
      20 / |Ξ| * (1 + ((2 * Real.pi) ^ 8)⁻¹ * (Cst Mψ Mρ * (600 * (1 + |lamv|) * |Ξ|) ^ 8)) := by
  rw [gD_eq]
  have hΞ0 : 0 < |Ξ| := by linarith
  have h := fourier_decay (fun d => kk ψ ρ Ξ lamv (s, d)) (sliceD_contDiff Ξ lamv hψ hρ s)
    (-(10 / |Ξ|)) (10 / |Ξ|) (by have : 0 < 10 / |Ξ| := by positivity
                                 linarith) (fun d h => by
      obtain ⟨-, -, a3⟩ := kk_supp ψ ρ hψ hρ Ξ lamv hΞ _ h; exact abs_le.mp a3)
    (fun d => norm_kk_le ψ ρ hψ hρ Ξ lamv _) _
    (kk_d8 ψ ρ Ξ lamv hψ hρ Mψ Mρ hMψ hMρ hψb hρb hΞ s) η
  rw [show 10 / |Ξ| - -(10 / |Ξ|) = 20 / |Ξ| by ring] at h
  exact h

theorem Phi_bound0 (hψ : IsCutoff ψ) (hρ : IsRho ρ) (hΞ : 10 ≤ |Ξ|) (p : ℝ × ℝ) :
    ‖Phi ψ ρ Ξ lamv p‖ ≤ 100 / |Ξ| := by
  have hΞ0 : 0 < |Ξ| := by linarith
  rw [Phi_eq_gS Ξ lamv hψ hρ hΞ p]
  refine le_trans (Real.norm_fourier_le_integral_norm _ _) ?_
  have h := integral_norm_le_of_supp (fun d => gS ψ ρ Ξ lamv p.1 d) (-(10 / |Ξ|)) (10 / |Ξ|) 5
    (by have : 0 < 10 / |Ξ| := by positivity
        linarith) (fun d h => gS_supp Ξ lamv hψ hρ hΞ p.1 d h)
    (fun d => norm_gS_le Ξ lamv hψ hρ hΞ p.1 d)
  refine le_trans h (le_of_eq ?_)
  ring

theorem Phi_bound1 (hψ : IsCutoff ψ) (hρ : IsRho ρ) (hMψ : 0 ≤ Mψ) (hMρ : 0 ≤ Mρ)
    (hψb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ψ u‖ ≤ Mψ)
    (hρb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ρ u‖ ≤ Mρ) (hΞ : 10 ≤ |Ξ|) (p : ℝ × ℝ) :
    (1 + |p.1| ^ 8) * ‖Phi ψ ρ Ξ lamv p‖ ≤
      20 / |Ξ| * (5 * (1 + ((2 * Real.pi) ^ 8)⁻¹ * (Cst Mψ Mρ * (110 * (1 + |lamv|)) ^ 8))) := by
  have hΞ0 : 0 < |Ξ| := by linarith
  set c := 5 * (1 + ((2 * Real.pi) ^ 8)⁻¹ * (Cst Mψ Mρ * (110 * (1 + |lamv|)) ^ 8)) with hc
  have hpos : 0 < 1 + |p.1| ^ 8 := by positivity
  have hg : ∀ d, ‖gS ψ ρ Ξ lamv p.1 d‖ ≤ c / (1 + |p.1| ^ 8) := by
    intro d
    rw [le_div_iff₀ hpos, mul_comm]
    exact gS_decay Ξ lamv Mψ Mρ hψ hρ hMψ hMρ hψb hρb hΞ p.1 d
  rw [Phi_eq_gS Ξ lamv hψ hρ hΞ p]
  have h1 := Real.norm_fourier_le_integral_norm (fun d => gS ψ ρ Ξ lamv p.1 d) p.2
  have h2 := integral_norm_le_of_supp (fun d => gS ψ ρ Ξ lamv p.1 d) (-(10 / |Ξ|)) (10 / |Ξ|)
    (c / (1 + |p.1| ^ 8)) (by have : 0 < 10 / |Ξ| := by positivity
                              linarith) (fun d h => gS_supp Ξ lamv hψ hρ hΞ p.1 d h) hg
  have h3 : ‖𝓕 (fun d => gS ψ ρ Ξ lamv p.1 d) p.2‖ ≤ c / (1 + |p.1| ^ 8) * (20 / |Ξ|) := by
    refine le_trans h1 (le_trans h2 (le_of_eq ?_)); ring
  calc (1 + |p.1| ^ 8) * ‖𝓕 (fun d => gS ψ ρ Ξ lamv p.1 d) p.2‖ ≤
      (1 + |p.1| ^ 8) * (c / (1 + |p.1| ^ 8) * (20 / |Ξ|)) :=
        mul_le_mul_of_nonneg_left h3 hpos.le
    _ = 20 / |Ξ| * c := by field_simp

theorem Phi_bound2 (hψ : IsCutoff ψ) (hρ : IsRho ρ) (hMψ : 0 ≤ Mψ) (hMρ : 0 ≤ Mρ)
    (hψb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ψ u‖ ≤ Mψ)
    (hρb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ρ u‖ ≤ Mρ) (hΞ : 10 ≤ |Ξ|) (p : ℝ × ℝ) :
    (1 + |p.2| ^ 8) * ‖Phi ψ ρ Ξ lamv p‖ ≤
      5 * (20 / |Ξ| * (1 + ((2 * Real.pi) ^ 8)⁻¹ *
        (Cst Mψ Mρ * (600 * (1 + |lamv|) * |Ξ|) ^ 8))) := by
  set c := 20 / |Ξ| * (1 + ((2 * Real.pi) ^ 8)⁻¹ *
    (Cst Mψ Mρ * (600 * (1 + |lamv|) * |Ξ|) ^ 8)) with hc
  have hpos : 0 < 1 + |p.2| ^ 8 := by positivity
  have hg : ∀ s, ‖gD ψ ρ Ξ lamv s p.2‖ ≤ c / (1 + |p.2| ^ 8) := by
    intro s
    rw [le_div_iff₀ hpos, mul_comm]
    exact gD_decay Ξ lamv Mψ Mρ hψ hρ hMψ hMρ hψb hρb hΞ s p.2
  rw [Phi_eq_gD Ξ lamv hψ hρ hΞ p]
  have h1 := Real.norm_fourier_le_integral_norm (fun s => gD ψ ρ Ξ lamv s p.2) p.1
  have h2 := integral_norm_le_of_supp (fun s => gD ψ ρ Ξ lamv s p.2) (-1) 4
    (c / (1 + |p.2| ^ 8)) (by norm_num) (fun s h => gD_supp Ξ lamv hψ hρ hΞ s p.2 h) hg
  have h3 : ‖𝓕 (fun s => gD ψ ρ Ξ lamv s p.2) p.1‖ ≤ c / (1 + |p.2| ^ 8) * 5 := by
    refine le_trans h1 (le_trans h2 (le_of_eq ?_)); ring
  calc (1 + |p.2| ^ 8) * ‖𝓕 (fun s => gD ψ ρ Ξ lamv s p.2) p.1‖ ≤
      (1 + |p.2| ^ 8) * (c / (1 + |p.2| ^ 8) * 5) := mul_le_mul_of_nonneg_left h3 hpos.le
    _ = 5 * c := by field_simp

theorem Phi_cont (hψ : IsCutoff ψ) (hρ : IsRho ρ) (hΞ : 10 ≤ |Ξ|) :
    Continuous (Phi ψ ρ Ξ lamv) := by
  have hk := kk_cont ψ ρ Ξ lamv hψ.1.continuous hρ.1.continuous
  apply continuous_of_dominated (bound := fun q => ‖kk ψ ρ Ξ lamv q‖)
  · intro p
    exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      continuous_const)).smul hk).aestronglyMeasurable
  · intro p
    exact Filter.Eventually.of_forall (fun q => by rw [norm_phase])
  · exact (kk_integrable Ξ lamv hψ hρ hΞ).norm
  · refine Filter.Eventually.of_forall (fun q => ?_)
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      continuous_const)).smul continuous_const

theorem Phi_integrable (hψ : IsCutoff ψ) (hρ : IsRho ρ) (hMψ : 0 ≤ Mψ) (hMρ : 0 ≤ Mρ)
    (hψb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ψ u‖ ≤ Mψ)
    (hρb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ρ u‖ ≤ Mρ) (hΞ : 10 ≤ |Ξ|) :
    Integrable (Phi ψ ρ Ξ lamv) := by
  set A := 20 / |Ξ| * (5 * (1 + ((2 * Real.pi) ^ 8)⁻¹ * (Cst Mψ Mρ * (110 * (1 + |lamv|)) ^ 8)))
  set B := 5 * (20 / |Ξ| * (1 + ((2 * Real.pi) ^ 8)⁻¹ *
    (Cst Mψ Mρ * (600 * (1 + |lamv|) * |Ξ|) ^ 8)))
  have hΞ0 : 0 < |Ξ| := by linarith
  have hC := Cst_nonneg hMψ hMρ
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hI : Integrable (fun z : ℝ × ℝ => (1 + z.1 ^ 2)⁻¹ * (1 + z.2 ^ 2)⁻¹)
      ((volume : Measure ℝ).prod volume) :=
    integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq
  rw [← Measure.volume_eq_prod] at hI
  refine (hI.const_mul (4 * (A + B))).mono' (Phi_cont Ξ lamv hψ hρ hΞ).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p => ?_))
  have b1 := Phi_bound1 Ξ lamv Mψ Mρ hψ hρ hMψ hMρ hψb hρb hΞ p
  have b2 := Phi_bound2 Ξ lamv Mψ Mρ hψ hρ hMψ hMρ hψb hρb hΞ p
  have q1 := sq_sq_le p.1
  have q2 := sq_sq_le p.2
  have u0 : 0 < 1 + p.1 ^ 2 := by positivity
  have v0 : 0 < 1 + p.2 ^ 2 := by positivity
  have hn := norm_nonneg (Phi ψ ρ Ξ lamv p)
  rw [show 4 * (A + B) * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) =
    4 * (A + B) / ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)) by field_simp, le_div_iff₀ (by positivity)]
  rcases le_total (1 + p.1 ^ 2) (1 + p.2 ^ 2) with h | h
  · have : (1 + p.1 ^ 2) * (1 + p.2 ^ 2) ≤ (1 + p.2 ^ 2) ^ 2 := by nlinarith
    have : ‖Phi ψ ρ Ξ lamv p‖ * ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)) ≤
        ‖Phi ψ ρ Ξ lamv p‖ * (4 * (1 + |p.2| ^ 8)) :=
      mul_le_mul_of_nonneg_left (le_trans this q2) hn
    nlinarith
  · have : (1 + p.1 ^ 2) * (1 + p.2 ^ 2) ≤ (1 + p.1 ^ 2) ^ 2 := by nlinarith
    have : ‖Phi ψ ρ Ξ lamv p‖ * ((1 + p.1 ^ 2) * (1 + p.2 ^ 2)) ≤
        ‖Phi ψ ρ Ξ lamv p‖ * (4 * (1 + |p.1| ^ 8)) :=
      mul_le_mul_of_nonneg_left (le_trans this q1) hn
    nlinarith

theorem Phi_inversion (hψ : IsCutoff ψ) (hρ : IsRho ρ) (hMψ : 0 ≤ Mψ) (hMρ : 0 ≤ Mρ)
    (hψb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ψ u‖ ≤ Mψ)
    (hρb : ∀ i ≤ 8, ∀ u, ‖iteratedFDeriv ℝ i ρ u‖ ≤ Mρ) (hΞ : 10 ≤ |Ξ|) (s₀ d₀ : ℝ) :
    ∫ p : ℝ × ℝ, Complex.exp (↑(2 * Real.pi * (p.1 * s₀ + p.2 * d₀)) * I) * Phi ψ ρ Ξ lamv p =
      kk ψ ρ Ξ lamv (s₀, d₀) := by
  have hcont := Phi_cont Ξ lamv hψ hρ hΞ
  have hint : Integrable (fun p : ℝ × ℝ =>
      Complex.exp (↑(2 * Real.pi * (p.1 * s₀ + p.2 * d₀)) * I) * Phi ψ ρ Ξ lamv p) := by
    refine (Phi_integrable Ξ lamv Mψ Mρ hψ hρ hMψ hMρ hψb hρb hΞ).norm.mono' ?_
      (Filter.Eventually.of_forall (fun p => ?_))
    · have hlin : Continuous (fun p : ℝ × ℝ => 2 * Real.pi * (p.1 * s₀ + p.2 * d₀)) :=
        continuous_const.mul ((continuous_fst.mul continuous_const).add
          (continuous_snd.mul continuous_const))
      exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hlin).mul
        continuous_const)).mul hcont).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  have hgc := gS_cont Ξ lamv hψ hρ hΞ
  have inner : ∀ p₁ : ℝ, ∫ p₂ : ℝ, Complex.exp (↑(2 * Real.pi * (p₁ * s₀ + p₂ * d₀)) * I) *
      Phi ψ ρ Ξ lamv (p₁, p₂) =
      Complex.exp (↑(2 * Real.pi * p₁ * s₀) * I) * gS ψ ρ Ξ lamv p₁ d₀ := by
    intro p₁
    have hp1 : Continuous (fun d : ℝ => (p₁, d)) := continuous_const.prodMk continuous_id
    have hgc1 : Continuous (fun d => gS ψ ρ Ξ lamv p₁ d) :=
      (hgc.comp hp1).congr (fun d => by simp only [Function.comp_apply])
    have hcont1 : Continuous (fun η => Phi ψ ρ Ξ lamv (p₁, η)) :=
      (hcont.comp hp1).congr (fun d => by simp only [Function.comp_apply])
    have hf : Integrable (fun d => gS ψ ρ Ξ lamv p₁ d) :=
      hgc1.integrable_of_hasCompactSupport
        (hcs_of_supp _ _ _ (fun d h => gS_supp Ξ lamv hψ hρ hΞ p₁ d h))
    have hF : Integrable (𝓕 (fun d => gS ψ ρ Ξ lamv p₁ d)) := by
      have e : 𝓕 (fun d => gS ψ ρ Ξ lamv p₁ d) = fun η => Phi ψ ρ Ξ lamv (p₁, η) := by
        funext η; rw [Phi_eq_gS Ξ lamv hψ hρ hΞ (p₁, η)]
      rw [e]
      exact integrable_of_decay _ hcont1 _
        (fun η => Phi_bound2 Ξ lamv Mψ Mρ hψ hρ hMψ hMρ hψb hρb hΞ (p₁, η))
    have h := inv1 (fun d => gS ψ ρ Ξ lamv p₁ d) hf hgc1 hF d₀
    rw [← h, ← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall (fun η => ?_)
    simp only
    rw [Phi_eq_gS Ξ lamv hψ hρ hΞ (p₁, η), ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [inner]
  have hk := kk_cont ψ ρ Ξ lamv hψ.1.continuous hρ.1.continuous
  have hd0 : Continuous (fun s : ℝ => (s, d₀)) := continuous_id.prodMk continuous_const
  have hk1 : Continuous (fun s => kk ψ ρ Ξ lamv (s, d₀)) :=
    (hk.comp hd0).congr (fun d => by simp only [Function.comp_apply])
  have hgc2 : Continuous (fun ξ => gS ψ ρ Ξ lamv ξ d₀) :=
    (hgc.comp hd0).congr (fun d => by simp only [Function.comp_apply])
  have hf : Integrable (fun s => kk ψ ρ Ξ lamv (s, d₀)) :=
    hk1.integrable_of_hasCompactSupport
      (hcs_of_supp _ (-1) 4 (fun s h => by
        obtain ⟨a1, a2, -⟩ := kk_supp ψ ρ hψ hρ Ξ lamv hΞ _ h; exact ⟨a1, a2⟩))
  have hF : Integrable (𝓕 (fun s => kk ψ ρ Ξ lamv (s, d₀))) := by
    have e : 𝓕 (fun s => kk ψ ρ Ξ lamv (s, d₀)) = fun ξ => gS ψ ρ Ξ lamv ξ d₀ := by
      funext ξ; rw [gS_eq]
    rw [e]
    exact integrable_of_decay _ hgc2 _
      (fun ξ => gS_decay Ξ lamv Mψ Mρ hψ hρ hMψ hMρ hψb hρb hΞ ξ d₀)
  have h := inv1 (fun s => kk ψ ρ Ξ lamv (s, d₀)) hf hk1 hF s₀
  rw [← h]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun ξ => ?_)
  simp only
  rw [gS_eq]

end

end KcShiftTII.L41

end SourcePart001

