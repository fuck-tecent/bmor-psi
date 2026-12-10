import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.MellinAux1
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.Tools
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.GRHBounds

/-!
Helpers for the MELLIN family, part 2: the Mellin transform of `exp(-δ t)` for complex `δ`,
Mellin inversion on `Re s = 2`, the Dirichlet series of `-L'/L`, and the shift of the line to
`Re s = 1/2 + η` (`Psi_mellin`). The first half follows the verified community module
`GrhGoldbachExceptionDensity` (`exp_hasMellin_right`, `smoothedTwist_eq_right_integral`),
re-proved here because that module is not among the modules this proof depends on.
-/

namespace GouB2

open Complex Real Filter Set MeasureTheory ArithmeticFunction DirichletCharacter
open scoped Topology

/-- The kernel `Γ(s) δ^(-s)`. -/
noncomputable def mel_gk (δ s : ℂ) : ℂ := Complex.Gamma s * δ ^ (-s)

theorem mel_gammaLaplace_integrable (k : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-(c * t))) (Ioi 0) := by
  simpa only [Real.rpow_one, Real.rpow_natCast, neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (k : ℝ)) (b := c)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) zero_lt_one hc)

/-- Complex Laplace scaling of the Gamma integral on `Re s = 2`, by holomorphic continuation in
the Laplace parameter. -/
theorem mel_exp_hasMellin {s z : ℂ} (hs : s.re = 2) (hz : 0 < z.re) :
    mellin (fun t : ℝ => Complex.exp (-(z * t))) s = Complex.Gamma s * z ^ (-s) := by
  let F := fun (w : ℂ) (t : ℝ) => (t : ℂ) ^ (s - 1) * Complex.exp (-(w * t))
  let D := fun (w : ℂ) (t : ℝ) => (t : ℂ) ^ (s - 1) * Complex.exp (-(w * t)) * (-(t : ℂ))
  let U := {w : ℂ | 0 < w.re}
  have hU : IsOpen U := continuous_re.isOpen_preimage (Ioi (0 : ℝ)) isOpen_Ioi
  have hnorm (w : ℂ) (t : ℝ) (ht : 0 < t) : ‖F w t‖ = t * Real.exp (-(w.re * t)) := by
    simp only [F, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, sub_re, hs, one_re,
      Complex.norm_exp, neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    norm_num
  have hmeas (w : ℂ) : Measurable (F w) := by dsimp [F]; fun_prop
  have hInt (w : ℂ) (hw : 0 < w.re) : IntegrableOn (F w) (Ioi 0) := by
    apply (mel_gammaLaplace_integrable 1 hw).mono' (hmeas w).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    simp [hnorm w t ht]
  have hAnal : AnalyticOnNhd ℂ (fun w => ∫ t in Ioi 0, F w t) U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    have hw' : 0 < w.re := hw
    have hm := (continuous_re.isOpen_preimage (Ioi (w.re / 2)) isOpen_Ioi).mem_nhds
      (show w.re / 2 < w.re by linarith)
    have hd (w : ℂ) (t : ℝ) : HasDerivAt (fun v => F v t) (D w t) w := by
      simpa [F, D, mul_assoc] using
        ((((hasDerivAt_id w).mul_const (t : ℂ)).neg.cexp).const_mul ((t : ℂ) ^ (s - 1)))
    have hDb : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∀ u ∈ {v : ℂ | w.re / 2 < v.re},
        ‖D u t‖ ≤ t ^ 2 * Real.exp (-(w.re / 2 * t)) := by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht u hu
      change ‖F u t * -(t : ℂ)‖ ≤ _
      rw [norm_mul, hnorm u t ht, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
      have he := Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hu.le ht.le))
      calc
        _ = t ^ 2 * Real.exp (-(u.re * t)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left he (sq_nonneg _)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hm
      (Eventually.of_forall (fun v => (hmeas v).aestronglyMeasurable)) (hInt w hw')
      (show AEStronglyMeasurable (D w) (volume.restrict (Ioi 0)) by dsimp [D]; fun_prop)
      hDb (mel_gammaLaplace_integrable 2 (half_pos hw'))
      (Eventually.of_forall (fun t u _ => hd u t))).2.differentiableAt.differentiableWithinAt
  have hRight : AnalyticOnNhd ℂ (fun w : ℂ => Complex.Gamma s * w ^ (-s)) U := by
    intro w hw
    exact analyticAt_const.mul (analyticAt_id.cpow analyticAt_const (Or.inl hw))
  have hreal {v : ℝ} (hv : 0 < v) :
      (∫ t in Ioi (0 : ℝ), F (v : ℂ) t) = Complex.Gamma s * (v : ℂ) ^ (-s) := by
    dsimp only [F]
    rw [integral_cpow_mul_exp_neg_mul_Ioi (by rw [hs]; norm_num) hv, one_div,
      inv_cpow_ofReal_nonneg hv.le, cpow_neg, mul_comm]
  have hfreq : ∃ᶠ w : ℂ in 𝓝[≠] (1 : ℂ), (∫ t in Ioi (0 : ℝ), F w t) =
      Complex.Gamma s * w ^ (-s) := by
    have hreal' : ∃ᶠ v : ℝ in 𝓝[≠] (1 : ℝ), 0 < v :=
      (show ∀ᶠ v : ℝ in 𝓝[≠] (1 : ℝ), 0 < v from
        nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one)).frequently
    rw [frequently_iff_seq_forall] at hreal' ⊢
    obtain ⟨v, hv, h⟩ := hreal'
    refine ⟨fun n => (v n : ℂ), ?_, fun n => hreal (h n)⟩
    rw [tendsto_nhdsWithin_iff] at hv ⊢
    exact ⟨by simpa using tendsto_ofReal_iff.mpr hv.1, by simpa using hv.2⟩
  exact hAnal.eqOn_of_preconnected_of_frequently_eq hRight
    (convex_halfSpace_re_gt 0).isPreconnected (show (1 : ℂ) ∈ U by simp [U]) hfreq hz

/-- The kernel on a strip, with the dependence on `δ` explicit. -/
theorem mel_gk_bound (σ₁ σ₂ : ℝ) (h : 0 < σ₁) (h2 : σ₂ ≤ 5 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ : ℂ), 0 < δ.re → ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ →
      ‖mel_gk δ z‖ ≤ C * ‖δ‖ ^ (-z.re) *
        ((1 + |z.im|) ^ 2 * Real.exp (-((Real.pi / 2 - |Complex.arg δ|) * |z.im|))) := by
  obtain ⟨C, hC, hG⟩ := mel_gamma_strip σ₁ σ₂ h h2
  refine ⟨C, hC, fun δ hδ z hz1 hz2 => ?_⟩
  have h1 := hG z hz1 hz2
  have h3 := mel_norm_cpow_le hδ z
  have hsplit : Real.exp (-((Real.pi / 2 - |Complex.arg δ|) * |z.im|)) =
      Real.exp (-(Real.pi / 2) * |z.im|) * Real.exp (|Complex.arg δ| * |z.im|) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold mel_gk
  rw [norm_mul, hsplit]
  calc ‖Complex.Gamma z‖ * ‖δ ^ (-z)‖
      ≤ (C * (1 + |z.im|) ^ 2 * Real.exp (-(Real.pi / 2) * |z.im|)) *
          (‖δ‖ ^ (-z.re) * Real.exp (|Complex.arg δ| * |z.im|)) :=
        mul_le_mul h1 h3 (norm_nonneg _) (by positivity)
    _ = C * ‖δ‖ ^ (-z.re) * ((1 + |z.im|) ^ 2 *
          (Real.exp (-(Real.pi / 2) * |z.im|) * Real.exp (|Complex.arg δ| * |z.im|))) := by ring

theorem mel_re_pos_ne_zero {δ : ℂ} (hδ : 0 < δ.re) : δ ≠ 0 := by
  intro h
  rw [h] at hδ
  simp at hδ

theorem mel_gk_differentiableAt {δ z : ℂ} (hδ : δ ≠ 0) (hz : 0 < z.re) :
    DifferentiableAt ℂ (mel_gk δ) z := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ => -w) z := differentiableAt_id.neg
  have h2 : DifferentiableAt ℂ (fun w : ℂ => δ ^ (-w)) z := h1.const_cpow (Or.inl hδ)
  unfold mel_gk
  exact (mel_gamma_differentiableAt hz).mul h2

theorem mel_gk_continuous (σ : ℝ) (h : 0 < σ) (δ : ℂ) (hδ : δ ≠ 0) :
    Continuous (fun t : ℝ => mel_gk δ (vln σ t)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact ((mel_gk_differentiableAt hδ (z := vln σ t) (by rw [vln_re]; exact h)).continuousAt).comp_of_eq
    (continuous_vln σ).continuousAt rfl

theorem mel_gk_integrable (σ : ℝ) (h : 0 < σ) (h2 : σ ≤ 5 / 2) (δ : ℂ) (hδ : 0 < δ.re) :
    Integrable (fun t : ℝ => mel_gk δ (vln σ t)) := by
  obtain ⟨C, hC, hb⟩ := mel_gk_bound σ σ h h2
  have ha : 0 < Real.pi / 2 - |Complex.arg δ| := by linarith [mel_abs_arg_lt hδ]
  refine ((mel_g_integrable 2 _ ha).const_mul (C * ‖δ‖ ^ (-σ))).mono'
    (mel_gk_continuous σ h δ (mel_re_pos_ne_zero hδ)).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  have h3 := hb δ hδ (vln σ t) (by rw [vln_re]) (by rw [vln_re])
  rw [vln_re, vln_im] at h3
  exact h3

theorem mel_exp_inversion {z : ℂ} (hz : 0 < z.re) {v : ℝ} (hv : 0 < v) :
    mellinInv 2 (mel_gk z) v = Complex.exp (-(z * v)) := by
  let f := fun t : ℝ => Complex.exp (-(z * t))
  have hr (t : ℝ) : mellin f (vln 2 t) = mel_gk z (vln 2 t) :=
    mel_exp_hasMellin (by rw [vln_re]) hz
  have hInt : MellinConvergent f 2 := by
    apply (mel_gammaLaplace_integrable 1 hz).mono'
    · dsimp [f]; fun_prop
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
    norm_num [f, smul_eq_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]
    rw [abs_of_pos ht]
  have hvInt : VerticalIntegrable (mellin f) 2 := by
    change Integrable (fun t : ℝ => mellin f (vln 2 t))
    simp_rw [hr]
    exact mel_gk_integrable 2 (by norm_num) (by norm_num) z hz
  have hh := mellinInv_mellin_eq 2 f hv hInt hvInt (by dsimp [f]; fun_prop)
  unfold mellinInv at hh ⊢
  simpa only [show ∀ t : ℝ, mellin f (((2 : ℝ) : ℂ) + (t : ℂ) * I) =
    mel_gk z (((2 : ℝ) : ℂ) + (t : ℂ) * I) from hr] using hh

/-- `Ψ(χ, δ)` as a Mellin integral on the line `Re s = 2`. -/
theorem mel_psi_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {z : ℂ} (hz : 0 < z.re) :
    Psi χ z = (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, (-LD χ (vln 2 t)) * mel_gk z (vln 2 t) := by
  let a := fun n : ℕ => χ (n : ZMod q) * (vonMangoldt n : ℂ)
  have ha₀ : a 0 = 0 := by simp [a]
  have ha : LSeriesSummable a 2 := LSeriesSummable_twist_vonMangoldt χ (by norm_num)
  let F := fun (n : ℕ) (t : ℝ) => LSeries.term a (vln 2 t) n * mel_gk z (vln 2 t)
  let b := fun n : ℕ => ‖LSeries.term a 2 n‖
  have hV := mel_gk_integrable 2 (by norm_num) (by norm_num) z hz
  have hnorm (n : ℕ) (t : ℝ) : ‖F n t‖ = b n * ‖mel_gk z (vln 2 t)‖ := by
    simp [F, b, LSeries.norm_term_eq, vln]
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) := by
    apply AEStronglyMeasurable.mul _ hV.aestronglyMeasurable
    apply Measurable.aestronglyMeasurable
    simp only [LSeries.term_def₀ ha₀, vln]
    fun_prop
  have hi (n : ℕ) : Integrable (F n) := by
    apply (hV.norm.const_mul (b n)).mono' (hmeas n)
    exact Eventually.of_forall fun t => (hnorm n t).le
  have hs : Summable (fun n => ∫ t : ℝ, ‖F n t‖) := by
    simp_rw [hnorm, integral_const_mul]
    exact ha.norm.mul_right _
  have hsum (t : ℝ) : (∑' n, F n t) = (-LD χ (vln 2 t)) * mel_gk z (vln 2 t) := by
    rw [show (∑' n, F n t) = _ from tsum_mul_right]
    change LSeries a (vln 2 t) * _ = _
    have ht : 1 < (vln 2 t).re := by rw [vln_re]; norm_num
    rw [LD, deriv_LFunction_eq_deriv_LSeries χ ht, LFunction_eq_LSeries χ ht,
      ← neg_div, ← LSeries_twist_vonMangoldt_eq χ ht]
    rfl
  have hsingle (n : ℕ) :
      (1 / (2 * Real.pi) : ℝ) • (∫ t : ℝ, F n t) = a n * Complex.exp (-(z * n)) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F, ha₀]
    have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have he (t : ℝ) : F n t = a n * (((n : ℝ) : ℂ) ^ (-vln 2 t) * mel_gk z (vln 2 t)) := by
      simp only [F, LSeries.term_def₀ ha₀, Complex.ofReal_natCast, Complex.cpow_neg]
      ring
    have h := mel_exp_inversion hz hp
    rw [← ofReal_natCast, ← h]
    unfold mellinInv
    simp_rw [he]
    rw [integral_const_mul, mul_smul_comm]
    rfl
  have h := (hasSum_integral_of_summable_integral_norm hi hs).const_smul (1 / (2 * Real.pi) : ℝ)
  simp_rw [hsingle, hsum] at h
  rw [← h.tsum_eq]
  unfold Psi
  refine tsum_congr fun n => ?_
  simp only [a]
  ring

end GouB2
