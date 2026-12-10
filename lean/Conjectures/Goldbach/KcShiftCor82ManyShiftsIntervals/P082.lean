import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P013
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P017
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P044
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P062

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.TypeII.F.Lem41D.
Source SHA256 d7c19a0c2864c6a7e90715a863842f89a02aae7e5c3ab7564847fe94afd221b4; Git blob 92f3ee3ebe2c5443b77339171bd3ad43e7a52444.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-! Lemma 4.1, part D: the one-variable and full Fourier transforms of `k`, their supports,
continuity, decay and the two-dimensional inversion formula. -/

namespace KcShiftTII.L41

open Complex MeasureTheory FourierTransform

section

variable (ψ ρ : ℝ → ℝ) (Ξ lamv : ℝ)

theorem kk_cont (hψ : Continuous ψ) (hρ : Continuous ρ) : Continuous (kk ψ ρ Ξ lamv) := by
  have hG : Continuous fun q : ℝ × ℝ => Ξ * (Real.exp (q.1 + q.2 / 2) - Real.exp (q.1 - q.2 / 2)) :=
    by fun_prop
  have h1 : Continuous fun q : ℝ × ℝ =>
      (ψ (Ξ * (Real.exp (q.1 + q.2 / 2) - Real.exp (q.1 - q.2 / 2))) *
        ρ (Real.exp (q.1 + q.2 / 2)) * ρ (Real.exp (q.1 - q.2 / 2)) : ℝ) :=
    ((hψ.comp hG).mul (hρ.comp (by fun_prop))).mul (hρ.comp (by fun_prop))
  have h2 : Continuous fun q : ℝ × ℝ =>
      ee (lamv * (Ξ * (Real.exp (q.1 + q.2 / 2) - Real.exp (q.1 - q.2 / 2)))) := by
    unfold ee
    exact Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_const.mul hG)))
  exact (Complex.continuous_ofReal.comp h1).mul h2

/-- Dominated continuity of a parametric integral over `[lo, hi]` with integrand at most `1`. -/
theorem cont_param (F : ℝ × ℝ → ℝ → ℂ) (lo hi : ℝ)
    (hF : ∀ s, Continuous fun x => F x s) (hm : ∀ x, Continuous (F x))
    (hb : ∀ x s, ‖F x s‖ ≤ 1) (hz : ∀ x s, F x s ≠ 0 → lo ≤ s ∧ s ≤ hi) :
    Continuous fun x => ∫ s, F x s := by
  apply continuous_of_dominated (bound := Set.indicator (Set.Icc lo hi) (fun _ => (1 : ℝ)))
  · intro x; exact (hm x).aestronglyMeasurable
  · intro x
    refine Filter.Eventually.of_forall (fun s => ?_)
    by_cases hs : s ∈ Set.Icc lo hi
    · rw [Set.indicator_of_mem hs]; exact hb x s
    · rw [Set.indicator_of_notMem hs]
      have : F x s = 0 := by
        by_contra h; exact hs (hz x s h)
      rw [this, norm_zero]
  · exact (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).integrable_indicator
      measurableSet_Icc
  · exact Filter.Eventually.of_forall (fun s => hF s)

/-- The transform in `s`. -/
noncomputable def gS (ξ d : ℝ) : ℂ :=
  ∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * ξ) * I) • kk ψ ρ Ξ lamv (s, d)

/-- The transform in `d`. -/
noncomputable def gD (s η : ℝ) : ℂ :=
  ∫ d : ℝ, Complex.exp (↑(-2 * Real.pi * d * η) * I) • kk ψ ρ Ξ lamv (s, d)

/-- The two-dimensional transform. -/
noncomputable def Phi (p : ℝ × ℝ) : ℂ :=
  ∫ q : ℝ × ℝ, Complex.exp (↑(-2 * Real.pi * (q.1 * p.1 + q.2 * p.2)) * I) • kk ψ ρ Ξ lamv q

theorem gS_eq (ξ d : ℝ) : gS ψ ρ Ξ lamv ξ d = 𝓕 (fun s => kk ψ ρ Ξ lamv (s, d)) ξ :=
  (Real.fourier_real_eq_integral_exp_smul _ _).symm

theorem gD_eq (s η : ℝ) : gD ψ ρ Ξ lamv s η = 𝓕 (fun d => kk ψ ρ Ξ lamv (s, d)) η :=
  (Real.fourier_real_eq_integral_exp_smul _ _).symm

theorem norm_phase (x : ℝ) (z : ℂ) : ‖Complex.exp (↑x * I) • z‖ = ‖z‖ := by
  rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

variable {ψ ρ}

theorem kk_hasCompactSupport (hψ : IsCutoff ψ) (hρ : IsRho ρ) (hΞ : 10 ≤ |Ξ|) :
    HasCompactSupport (kk ψ ρ Ξ lamv) := by
  have hsub : tsupport (kk ψ ρ Ξ lamv) ⊆ Set.Icc (-1 : ℝ) 4 ×ˢ Set.Icc (-(10 / |Ξ|)) (10 / |Ξ|) := by
    apply closure_minimal _ (isClosed_Icc.prod isClosed_Icc)
    intro q hq
    obtain ⟨a1, a2, a3⟩ := kk_supp ψ ρ hψ hρ Ξ lamv hΞ q hq
    exact ⟨⟨a1, a2⟩, abs_le.mp a3⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (isClosed_tsupport _) hsub

theorem kk_integrable (hψ : IsCutoff ψ) (hρ : IsRho ρ) (hΞ : 10 ≤ |Ξ|) :
    Integrable (kk ψ ρ Ξ lamv) :=
  (kk_cont ψ ρ Ξ lamv hψ.1.continuous hρ.1.continuous).integrable_of_hasCompactSupport
    (kk_hasCompactSupport Ξ lamv hψ hρ hΞ)

theorem phase_kk_integrable (hψ : IsCutoff ψ) (hρ : IsRho ρ) (hΞ : 10 ≤ |Ξ|) (p : ℝ × ℝ) :
    Integrable (fun q : ℝ × ℝ =>
      Complex.exp (↑(-2 * Real.pi * (q.1 * p.1 + q.2 * p.2)) * I) • kk ψ ρ Ξ lamv q) := by
  refine (kk_integrable Ξ lamv hψ hρ hΞ).norm.mono' ?_ (Filter.Eventually.of_forall (fun q => ?_))
  · apply Continuous.aestronglyMeasurable
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      continuous_const)).smul (kk_cont ψ ρ Ξ lamv hψ.1.continuous hρ.1.continuous)
  · rw [norm_phase]

theorem Phi_eq_gS (hψ : IsCutoff ψ) (hρ : IsRho ρ) (hΞ : 10 ≤ |Ξ|) (p : ℝ × ℝ) :
    Phi ψ ρ Ξ lamv p = 𝓕 (fun d => gS ψ ρ Ξ lamv p.1 d) p.2 := by
  have hI := phase_kk_integrable Ξ lamv hψ hρ hΞ p
  rw [MeasureTheory.Measure.volume_eq_prod] at hI
  rw [Real.fourier_real_eq_integral_exp_smul, Phi, MeasureTheory.Measure.volume_eq_prod,
    integral_prod_symm _ hI]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun d => ?_)
  simp only [gS, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun s => ?_)
  simp only
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem Phi_eq_gD (hψ : IsCutoff ψ) (hρ : IsRho ρ) (hΞ : 10 ≤ |Ξ|) (p : ℝ × ℝ) :
    Phi ψ ρ Ξ lamv p = 𝓕 (fun s => gD ψ ρ Ξ lamv s p.2) p.1 := by
  have hI := phase_kk_integrable Ξ lamv hψ hρ hΞ p
  rw [MeasureTheory.Measure.volume_eq_prod] at hI
  rw [Real.fourier_real_eq_integral_exp_smul, Phi, MeasureTheory.Measure.volume_eq_prod,
    integral_prod _ hI]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun s => ?_)
  simp only [gD, smul_eq_mul]
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun d => ?_)
  simp only
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

theorem gS_cont (hψ : IsCutoff ψ) (hρ : IsRho ρ) (hΞ : 10 ≤ |Ξ|) :
    Continuous fun x : ℝ × ℝ => gS ψ ρ Ξ lamv x.1 x.2 := by
  have hk := kk_cont ψ ρ Ξ lamv hψ.1.continuous hρ.1.continuous
  unfold gS
  refine cont_param (fun x s => Complex.exp (↑(-2 * Real.pi * s * x.1) * I) • kk ψ ρ Ξ lamv (s, x.2))
    (-1) 4 ?_ ?_ ?_ ?_
  · intro s
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      continuous_const)).smul (hk.comp (by fun_prop))
  · intro x
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      continuous_const)).smul (hk.comp (by fun_prop))
  · intro x s; rw [norm_phase]; exact norm_kk_le ψ ρ hψ hρ Ξ lamv _
  · intro x s h
    have h' : kk ψ ρ Ξ lamv (s, x.2) ≠ 0 := fun h0 => h (by rw [h0, smul_zero])
    obtain ⟨a1, a2, -⟩ := kk_supp ψ ρ hψ hρ Ξ lamv hΞ _ h'
    exact ⟨a1, a2⟩

theorem gD_cont (hψ : IsCutoff ψ) (hρ : IsRho ρ) (hΞ : 10 ≤ |Ξ|) :
    Continuous fun x : ℝ × ℝ => gD ψ ρ Ξ lamv x.1 x.2 := by
  have hk := kk_cont ψ ρ Ξ lamv hψ.1.continuous hρ.1.continuous
  unfold gD
  refine cont_param (fun x d => Complex.exp (↑(-2 * Real.pi * d * x.2) * I) • kk ψ ρ Ξ lamv (x.1, d))
    (-(10 / |Ξ|)) (10 / |Ξ|) ?_ ?_ ?_ ?_
  · intro d
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      continuous_const)).smul (hk.comp (by fun_prop))
  · intro x
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (by fun_prop)).mul
      continuous_const)).smul (hk.comp (by fun_prop))
  · intro x s; rw [norm_phase]; exact norm_kk_le ψ ρ hψ hρ Ξ lamv _
  · intro x d h
    have h' : kk ψ ρ Ξ lamv (x.1, d) ≠ 0 := fun h0 => h (by rw [h0, smul_zero])
    obtain ⟨-, -, a3⟩ := kk_supp ψ ρ hψ hρ Ξ lamv hΞ _ h'
    exact abs_le.mp a3

theorem gS_supp (hψ : IsCutoff ψ) (hρ : IsRho ρ) (hΞ : 10 ≤ |Ξ|) (ξ d : ℝ)
    (h : gS ψ ρ Ξ lamv ξ d ≠ 0) : -(10 / |Ξ|) ≤ d ∧ d ≤ 10 / |Ξ| := by
  by_contra hc
  apply h
  unfold gS
  have : ∀ s, kk ψ ρ Ξ lamv (s, d) = 0 := by
    intro s; by_contra h0
    obtain ⟨-, -, a3⟩ := kk_supp ψ ρ hψ hρ Ξ lamv hΞ _ h0
    exact hc (abs_le.mp a3)
  simp [this]

theorem gD_supp (hψ : IsCutoff ψ) (hρ : IsRho ρ) (hΞ : 10 ≤ |Ξ|) (s η : ℝ)
    (h : gD ψ ρ Ξ lamv s η ≠ 0) : -1 ≤ s ∧ s ≤ 4 := by
  by_contra hc
  apply h
  unfold gD
  have : ∀ d, kk ψ ρ Ξ lamv (s, d) = 0 := by
    intro d; by_contra h0
    obtain ⟨a1, a2, -⟩ := kk_supp ψ ρ hψ hρ Ξ lamv hΞ _ h0
    exact hc ⟨a1, a2⟩
  simp [this]

theorem norm_gS_le (hψ : IsCutoff ψ) (hρ : IsRho ρ) (hΞ : 10 ≤ |Ξ|) (ξ d : ℝ) :
    ‖gS ψ ρ Ξ lamv ξ d‖ ≤ 5 := by
  unfold gS
  refine le_trans (norm_integral_le_integral_norm _) ?_
  have := integral_norm_le_of_supp
    (fun s => Complex.exp (↑(-2 * Real.pi * s * ξ) * I) • kk ψ ρ Ξ lamv (s, d)) (-1) 4 1
    (by norm_num) (fun s h => by
      have h' : kk ψ ρ Ξ lamv (s, d) ≠ 0 := fun h0 => h (by rw [h0, smul_zero])
      obtain ⟨a1, a2, -⟩ := kk_supp ψ ρ hψ hρ Ξ lamv hΞ _ h'
      exact ⟨a1, a2⟩)
    (fun s => by rw [norm_phase]; exact norm_kk_le ψ ρ hψ hρ Ξ lamv _)
  linarith

end

end KcShiftTII.L41

end SourcePart001

