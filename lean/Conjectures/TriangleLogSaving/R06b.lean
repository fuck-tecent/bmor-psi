import Mathlib
import Mathlib.Analysis.Fourier.PoissonSummation

lemma r06bSmoothSupport : (∀ (Φ Ψ : ℝ → ℝ) (G : ℝ → ℂ) (L : ℝ),
  StrictMono Φ →
  (∀ τ : ℝ, Ψ (Φ τ) = τ) →
  (∀ u : ℝ, Φ (Ψ u) = u) →
  ContDiff ℝ ⊤ Ψ →
  ContDiff ℝ ⊤ G →
  HasCompactSupport G →
  let F : ℝ → ℂ := fun u =>
    G (Ψ (Real.pi / 2 + Real.pi * u)) *
      Complex.exp (Complex.I * (L : ℂ) *
        (Ψ (Real.pi / 2 + Real.pi * u) : ℂ))
  ContDiff ℝ ⊤ F ∧ HasCompactSupport F) := by
  intro Φ Ψ G L hmono hleft hright hΨ hG hsupp
  dsimp only
  let e : ℝ ≃o ℝ := {
    toEquiv := {
      toFun := Φ
      invFun := Ψ
      left_inv := hleft
      right_inv := hright }
    map_rel_iff' := hmono.le_iff_le }
  let a : ℝ ≃ₜ ℝ :=
    (Homeomorph.smulOfNeZero Real.pi (ne_of_gt Real.pi_pos)).trans
      (Homeomorph.addLeft (Real.pi / 2))
  have hs : HasCompactSupport (fun u => G (Ψ (Real.pi / 2 + Real.pi * u))) := by
    simpa [Function.comp_def, a, e, Homeomorph.trans_apply, smul_eq_mul] using hsupp.comp_homeomorph (a.trans e.toHomeomorph.symm)
  refine ⟨?_, hs.mul_right⟩
  · have hc : ContDiff ℝ ⊤ (fun u => (Ψ (Real.pi / 2 + Real.pi * u) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hΨ.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
    fun_prop

lemma r06bPhase (L t p : ℝ) (m : ℤ) :
    Complex.exp (Complex.I * (L : ℂ) * (t : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (((p - Real.pi / 2) / Real.pi : ℝ) : ℂ)) =
      (-1 : ℂ) ^ m * Complex.exp (Complex.I * ((L * t - 2 * (m : ℝ) * p : ℝ) : ℂ)) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← Complex.exp_add]
  have harg : Complex.I * (L : ℂ) * (t : ℂ) +
      -2 * Real.pi * Complex.I * (m : ℂ) * (((p - Real.pi / 2) / Real.pi : ℝ) : ℂ) =
      (m : ℂ) * ((Real.pi : ℂ) * Complex.I) +
        Complex.I * ((L * t - 2 * (m : ℝ) * p : ℝ) : ℂ) := by
    push_cast
    field_simp
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]

lemma r06bFourierIntegral (Φ Ψ : ℝ → ℝ) (G : ℝ → ℂ) (L : ℝ)
    (hmono : StrictMono Φ) (hleft : ∀ t, Ψ (Φ t) = t)
    (hright : ∀ u, Φ (Ψ u) = u) (hΦ : ContDiff ℝ ⊤ Φ) :
    let F : ℝ → ℂ := fun u => G (Ψ (Real.pi / 2 + Real.pi * u)) *
      Complex.exp (Complex.I * (L : ℂ) * (Ψ (Real.pi / 2 + Real.pi * u) : ℂ))
    ∀ m : ℤ, (∫ s : ℝ, F s * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ))) =
      (1 / (Real.pi : ℂ)) * (-1 : ℂ) ^ m *
        ∫ t : ℝ, G t * ((deriv Φ t : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((L * t - 2 * (m : ℝ) * Φ t : ℝ) : ℂ)) := by
  intro F m
  let φ : ℝ → ℝ := fun t => (Φ t - Real.pi / 2) / Real.pi
  let g : ℝ → ℂ := fun s => F s * Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ))
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsurj : Function.Surjective φ := by
    intro u
    refine ⟨Ψ (Real.pi / 2 + Real.pi * u), ?_⟩
    dsimp [φ]
    rw [hright]
    field_simp
    ring
  have hderiv : ∀ t ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt φ (deriv Φ t / Real.pi) Set.univ t := by
    intro t _
    have h : HasDerivAt Φ (deriv Φ t) t :=
      (hΦ.differentiable (by simp)).differentiableAt.hasDerivAt
    exact ((h.sub_const (Real.pi / 2)).div_const Real.pi).hasDerivWithinAt
  have hmon : MonotoneOn φ Set.univ := by
    intro a _ b _ hab
    exact (div_le_div_iff_of_pos_right Real.pi_pos).mpr (sub_le_sub_right (hmono.monotone hab) _)
  have hchange := MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn
    (f := φ) (f' := fun t => deriv Φ t / Real.pi) MeasurableSet.univ hderiv hmon g
  rw [Set.image_univ, hsurj.range_eq, MeasureTheory.setIntegral_univ,
    MeasureTheory.setIntegral_univ] at hchange
  change (∫ s, g s) = _
  rw [hchange, ← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with t
  have hparam : Real.pi / 2 + Real.pi * φ t = Φ t := by
    dsimp [φ]
    field_simp
    ring
  dsimp [g, F]
  rw [hparam, hleft]
  change ((deriv Φ t / Real.pi : ℝ) : ℂ) *
    (G t * Complex.exp (Complex.I * (L : ℂ) * (t : ℂ)) *
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (φ t : ℂ))) = _
  calc
    _ = ((deriv Φ t / Real.pi : ℝ) : ℂ) * G t *
        (Complex.exp (Complex.I * (L : ℂ) * (t : ℂ)) *
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (φ t : ℂ))) := by ring
    _ = _ := by
      rw [show φ t = (Φ t - Real.pi / 2) / Real.pi from rfl, r06bPhase]
      push_cast
      ring

open scoped FourierTransform SchwartzMap
open Filter Asymptotics

lemma r06bPoisson (F : ℝ → ℂ) (hF : ContDiff ℝ ⊤ F) (hC : HasCompactSupport F) :
    let J : ℤ → ℂ := fun m => ∫ s : ℝ, F s *
      Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ))
    Summable (fun m : ℤ => ‖J m‖) ∧ (∑' k : ℤ, F (k : ℝ)) = ∑' m : ℤ, J m := by
  intro J
  let f : SchwartzMap ℝ ℂ := hC.toSchwartzMap (hF.of_le le_top)
  have hfourier (m : ℤ) : 𝓕 f (m : ℝ) = J m := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with s
    change Complex.exp ((↑(-2 * Real.pi * inner ℝ s (m : ℝ)) : ℂ) * Complex.I) * F s = _
    have hi : inner ℝ s (m : ℝ) = s * (m : ℝ) := by simp [inner, mul_comm]
    rw [hi]
    push_cast
    rw [mul_comm _ (F s)]
    congr 2
    ring
  have hsum : Summable (fun m : ℤ => ‖𝓕 f (m : ℝ)‖) := by
    exact summable_of_isBigO (Real.summable_abs_int_rpow (by norm_num : (1 : ℝ) < 2))
      ((((𝓕 f).isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite).norm_left)
  refine ⟨by simpa only [hfourier] using hsum, ?_⟩
  have hpois := SchwartzMap.tsum_eq_tsum_fourier f 0
  change (∑' n : ℤ, F (0 + (n : ℝ))) = _ at hpois
  simpa only [zero_add, AddCircle.coe_zero, fourier_eval_zero, mul_one, hfourier] using hpois

theorem Conjectures.TriangleLogSaving.R06b : (∀ (Φ Ψ : ℝ → ℝ) (G : ℝ → ℂ) (L : ℝ),
  StrictMono Φ →
  (∀ τ : ℝ, Ψ (Φ τ) = τ) →
  (∀ u : ℝ, Φ (Ψ u) = u) →
  ContDiff ℝ ⊤ Φ →
  ContDiff ℝ ⊤ Ψ →
  ContDiff ℝ ⊤ G →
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
  intro Φ Ψ G L hmono hleft hright hΦ hΨ hG hC F Im
  have hs := r06bSmoothSupport Φ Ψ G L hmono hleft hright hΨ hG hC
  change ContDiff ℝ ⊤ F ∧ HasCompactSupport F at hs
  have heq (m : ℤ) : (∫ s : ℝ, F s * Complex.exp
      (-2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ))) = Im m :=
    r06bFourierIntegral Φ Ψ G L hmono hleft hright hΦ m
  have hp := r06bPoisson F hs.1 hs.2
  change Summable (fun m : ℤ => ‖∫ s : ℝ, F s * Complex.exp
    (-2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ))‖) ∧
    (∑' k : ℤ, F (k : ℝ)) = ∑' m : ℤ, ∫ s : ℝ, F s * Complex.exp
      (-2 * Real.pi * Complex.I * (m : ℂ) * (s : ℂ)) at hp
  exact ⟨heq, by simpa only [heq] using hp⟩
