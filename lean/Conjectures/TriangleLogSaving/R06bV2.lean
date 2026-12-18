import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory FourierTransform Filter
open scoped SchwartzMap FourierTransform

set_option maxHeartbeats 1400000 in
theorem Conjectures.TriangleLogSaving.R06bV2 : (∀ (Φ Ψ : ℝ → ℝ) (G : ℝ → ℂ) (L : ℝ),
  StrictMono Φ →
  (∀ τ : ℝ, Ψ (Φ τ) = τ) →
  (∀ u : ℝ, Φ (Ψ u) = u) →
  (∀ order : ℕ, ContDiff ℝ order Φ) →
  (∀ order : ℕ, ContDiff ℝ order Ψ) →
  (∀ order : ℕ, ContDiff ℝ order G) →
  HasCompactSupport G →
  let F : ℝ → ℂ := fun u =>
    G (Ψ (Real.pi / 2 + Real.pi * u)) *
      Complex.exp (Complex.I * (L : ℂ) *
        (Ψ (Real.pi / 2 + Real.pi * u) : ℂ))
  let Im : ℤ → ℂ := fun m =>
    (1 / (Real.pi : ℂ)) * (-1 : ℂ) ^ m *
      ∫ τ : ℝ, G τ * ((deriv Φ τ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((L * τ - 2 * (m : ℝ) * Φ τ : ℝ) : ℂ))
  (∀ m : ℤ,
    (∫ s : ℝ, F s * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ))) = Im m) ∧
  Summable (fun m : ℤ => ‖Im m‖) ∧
  (∑' k : ℤ, F (k : ℝ)) = ∑' m : ℤ, Im m) := by
  intro Φ Ψ G L hΦ hleft hright hΦd hΨ hG hK F Im
  have hsmooth : ∀ n : ℕ, ContDiff ℝ n F := by
    intro order
    have ha : ContDiff ℝ order (fun x : ℝ => Real.pi / 2 + Real.pi * x) :=
      contDiff_const.add (contDiff_const.mul contDiff_id)
    have hb := (hΨ order).comp ha
    have hc : ContDiff ℝ order (fun u : ℝ =>
        (Ψ (Real.pi / 2 + Real.pi * u) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hb
    exact ((hG order).comp hb).mul ((contDiff_const.mul hc).cexp)
  have hcompact : HasCompactSupport F := by
    obtain ⟨a, ha⟩ := hK.isCompact.bddBelow
    obtain ⟨b, hb⟩ := hK.isCompact.bddAbove
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc
      (a := (Φ a - Real.pi / 2) / Real.pi) (b := (Φ b - Real.pi / 2) / Real.pi))
    intro x hx
    have h : Ψ (Real.pi / 2 + Real.pi * x) ∈ tsupport G := by
      apply subset_closure
      change G (Ψ (Real.pi / 2 + Real.pi * x)) ≠ 0
      intro he
      apply hx
      dsimp [F]
      rw [he, zero_mul]
    have h₁ := hΦ.monotone (ha h)
    have h₂ := hΦ.monotone (hb h)
    rw [hright] at h₁ h₂
    exact ⟨(div_le_iff₀ Real.pi_pos).mpr (by linarith),
      (le_div_iff₀ Real.pi_pos).mpr (by linarith)⟩
  let p : ℝ → ℝ := fun t => (Φ t - Real.pi / 2) / Real.pi
  have hp : ∀ t, Real.pi / 2 + Real.pi * p t = Φ t := by
    intro t
    dsimp [p]
    field_simp [Real.pi_ne_zero]
    ring
  have hsurj : Function.Surjective p := by
    intro y
    refine ⟨Ψ (Real.pi / 2 + Real.pi * y), ?_⟩
    unfold p
    rw [hright]
    field_simp [Real.pi_ne_zero]
    ring
  have hmono : MonotoneOn p Set.univ := by
    intro a _ b _ hab
    exact div_le_div_of_nonneg_right (sub_le_sub (hΦ.monotone hab) (le_refl (Real.pi/2))) Real.pi_pos.le
  have hderiv : ∀ x ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt p (deriv Φ x / Real.pi) Set.univ x := by
    intro x _
    have hφ := ((hΦd 1).differentiable (by simp) x).hasDerivAt
    exact ((hφ.sub_const (Real.pi/2)).div_const Real.pi).hasDerivWithinAt
  have hi (m : ℤ) :
      (∫ s : ℝ, F s * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ))) = Im m := by
    have hu := integral_image_eq_integral_deriv_smul_of_monotoneOn
      MeasurableSet.univ hderiv hmono
      (fun s => F s * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ)))
    rw [Set.image_univ, hsurj.range_eq, setIntegral_univ, setIntegral_univ] at hu
    rw [hu]
    unfold Im
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    dsimp only [F]
    rw [hp t, hleft, Complex.real_smul, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
    rw [mul_assoc (G t), ← Complex.exp_add]
    have hphase : Complex.I * (L : ℂ) * (t : ℂ) +
        -2 * Real.pi * Complex.I * (m : ℂ) * (p t : ℂ) =
        (m : ℂ) * (Real.pi * Complex.I) +
          Complex.I * ((L * t - 2 * (m : ℝ) * Φ t : ℝ) : ℂ) := by
      unfold p
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
      ring
    rw [hphase, Complex.exp_add, Complex.ofReal_div]
    ring
  let f := hcompact.toSchwartzMap (contDiff_infty.mpr hsmooth)
  have hF (m : ℤ) : 𝓕 f (m : ℝ) = Im m := by
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, ← hi m]
    apply integral_congr_ae
    filter_upwards with x
    change Complex.exp _ • F x = _
    rw [smul_eq_mul, mul_comm]
    congr 2
    push_cast
    ring
  refine ⟨hi, ?_, ?_⟩
  · have hsum : Summable (fun m : ℤ => 𝓕 f (m : ℝ)) := by
      apply summable_of_isBigO (Real.summable_abs_int_rpow (show (1 : ℝ) < 2 by norm_num))
      exact ((𝓕 f).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite
    simpa only [hF] using hsum.norm
  · have hpois := f.tsum_eq_tsum_fourier 0
    simpa [hF, show (⇑f) = F from rfl] using hpois

