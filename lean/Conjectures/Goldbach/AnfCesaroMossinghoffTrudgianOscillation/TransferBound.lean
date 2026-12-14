import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Basic

/-!
Absolute Mellin mass on approaching the critical line. The one-sided estimate for
`D` controls one sign of the integrand. The residue at the real point then controls
the other sign after integration.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace CesOsc.Transfer

def kernel (f : ℝ → ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ (z - 1) * (f t : ℂ)

theorem kernel_norm (f : ℝ → ℝ) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    ‖kernel f z t‖ = t ^ (z.re - 1) * |f t| := by
  rw [kernel, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
    Real.norm_eq_abs, Complex.sub_re, Complex.one_re]

theorem real_part (u h : ℝ) : (rho u + (h : ℂ)).re = 1 / 2 + h := by
  simp [rho]

theorem mass_eq (u h : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖kernel D (rho u + (h : ℂ)) t‖ = t ^ (h - 1 / 2) * |D t| := by
  rw [kernel_norm _ _ ht, real_part, show (1:ℝ) / 2 + h - 1 = h - 1 / 2 by ring]

theorem weight_integrable {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ (r - 1)) (Ioc 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact intervalIntegral.intervalIntegrable_rpow' (by linarith)

theorem weight_integral {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioc (0 : ℝ) 1, t ^ (r - 1)) = 1 / r := by
  rw [← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.one_rpow, Real.zero_rpow hr.ne', sub_zero]

/-- The weight is at least one, so a bound on a compact subinterval can be absorbed
into an estimate valid near the left endpoint. -/
theorem global_bound {f g : ℝ → ℝ} {C : ℝ}
    (hf : ContinuousOn f (Ioi 0)) (hg : ∀ t ∈ Ioc (0 : ℝ) 1, 1 ≤ g t)
    (hC : 0 < C) (he : ∀ᶠ t : ℝ in 𝓝[>] 0, f t ≤ C * g t) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Ioc (0 : ℝ) 1, f t ≤ B * g t := by
  obtain ⟨r, hr, he'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hsub : Icc r (1 : ℝ) ⊆ Ioi 0 := fun _ ht => (mem_Ioi.mp hr).trans_le ht.1
  obtain ⟨A, hA⟩ := isCompact_Icc.bddAbove_image (hf.mono hsub)
  have hB := hC.trans_le (le_max_left C A)
  refine ⟨max C A, hB, fun t ht => ?_⟩
  have hgt := hg t ht
  rcases lt_or_ge t r with h | h
  · have hft : f t ≤ C * g t := he' ⟨ht.1, h⟩
    exact hft.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hgt))
  · have hft : f t ≤ A := hA ⟨t, ⟨h, ht.2⟩, rfl⟩
    exact (hft.trans (le_max_right C A)).trans (le_mul_of_one_le_right hB.le hgt)

theorem global_D {s : ℝ} (hl : lowerD s) (hd : ContinuousOn D (Ioi 0)) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, s * D t ≤ C * t ^ (-(1 : ℝ) / 2) := by
  obtain ⟨C, hC, he⟩ := hl
  exact global_bound (continuousOn_const.mul hd)
    (fun _ ht => Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (by norm_num)) hC he

private theorem kernel_real (h : ℝ) {t : ℝ} (ht : 0 < t) :
    (kernel D (rho 0 + (h : ℂ)) t).re = t ^ (h - 1 / 2) * D t := by
  have e : rho 0 + (h : ℂ) - 1 = ((h - 1 / 2 : ℝ) : ℂ) := by
    simp [rho]
    ring
  rw [kernel, e, ← Complex.ofReal_cpow ht.le, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem mass_pointwise {s C t : ℝ} (h : ℝ) (ht : 0 < t)
    (hs : s = 1 ∨ s = -1) (hC : 0 < C)
    (htD : s * D t ≤ C * t ^ (-(1 : ℝ) / 2)) :
    t ^ (h - 1 / 2) * |D t| ≤
      2 * C * t ^ (h - 1) - s * (kernel D (rho 0 + (h : ℂ)) t).re := by
  have ha : |D t| ≤ 2 * (C * t ^ (-(1 : ℝ) / 2)) - s * D t := by
    have hpos : 0 ≤ C * t ^ (-(1 : ℝ) / 2) := by positivity
    rcases hs with rfl | rfl <;> apply abs_le.mpr <;> constructor <;> linarith
  rw [kernel_real h ht]
  calc
    _ ≤ t ^ (h - 1 / 2) * (2 * (C * t ^ (-(1 : ℝ) / 2)) - s * D t) :=
      mul_le_mul_of_nonneg_left ha (Real.rpow_nonneg ht.le _)
    _ = _ := by
      rw [show h - 1 = h - 1 / 2 + -(1 : ℝ) / 2 by ring, Real.rpow_add ht]
      ring


private theorem mass_integral {s C h : ℝ} (hh : 0 < h)
    (hs : s = 1 ∨ s = -1) (hC : 0 < C)
    (hbd : ∀ t ∈ Ioc (0 : ℝ) 1, s * D t ≤ C * t ^ (-(1 : ℝ) / 2))
    (hi : good01 D (rho 0 + (h : ℂ))) :
    h * (∫ t in Ioc (0 : ℝ) 1, t ^ (h - 1 / 2) * |D t|) ≤
      2 * C - s * ((h : ℂ) * mell01 D (rho 0 + (h : ℂ))).re := by
  let F := kernel D (rho 0 + (h : ℂ))
  have hF : IntegrableOn F (Ioc 0 1) := hi
  have hm : IntegrableOn (fun t : ℝ => t ^ (h - 1 / 2) * |D t|) (Ioc 0 1) :=
    IntegrableOn.congr_fun hF.norm (fun _ ht => mass_eq 0 h ht.1) measurableSet_Ioc
  have hr : IntegrableOn (fun t => (F t).re) (Ioc 0 1) := hF.re
  have he : (∫ t in Ioc (0 : ℝ) 1, (F t).re) = (mell01 D (rho 0 + (h : ℂ))).re :=
    integral_re hF
  have hpow := (weight_integrable hh).const_mul (2 * C)
  have hsF := hr.const_mul s
  have heq := setIntegral_mono_on hm (hpow.sub hsF) measurableSet_Ioc
    (fun t ht => mass_pointwise h ht.1 hs hC (hbd t ht))
  change _ ≤ ∫ t in Ioc (0 : ℝ) 1, 2 * C * t ^ (h - 1) - s * (F t).re at heq
  rw [integral_sub hpow hsF, integral_const_mul, integral_const_mul, weight_integral hh, he] at heq
  refine (mul_le_mul_of_nonneg_left heq hh.le).trans_eq ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  field_simp

/-- A bounded real-axis residue and one-sided control suffice to bound the
rescaled absolute mass. In our application this residue is zero. -/
theorem mass_bounded {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hl : lowerD s) (hd : ContinuousOn D (Ioi 0))
    (hgood : ∀ z : ℂ, 1 / 2 < z.re → good01 D z)
    (hzero : Tendsto (fun h : ℝ => (h : ℂ) * mell01 D (rho 0 + h))
      (𝓝[>] 0) (𝓝 0)) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ h : ℝ in 𝓝[>] 0,
      h * (∫ t in Ioc (0 : ℝ) 1, t ^ (h - 1 / 2) * |D t|) ≤ B := by
  obtain ⟨C, hC, hbd⟩ := global_D hl hd
  refine ⟨2 * C + 1, by positivity, ?_⟩
  have he := (tendsto_zero_iff_norm_tendsto_zero.mp hzero).eventually_lt_const zero_lt_one
  filter_upwards [self_mem_nhdsWithin, he] with h hh hsmall
  have hh' : 0 < h := hh
  have hi := hgood (rho 0 + h) (by rw [real_part]; linarith)
  refine (mass_integral hh' hs hC hbd hi).trans ?_
  have hr := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hsmall)
  rcases hs with rfl | rfl <;> linarith

end CesOsc.Transfer
