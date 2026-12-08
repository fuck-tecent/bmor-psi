import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.Goldbach.FiniteSingularProductLower
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Goldbach.KcDeviationAdditiveStructure.P0
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B1
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B2
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B4
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B3a
import Conjectures.Goldbach.KcDeviationAdditiveStructure.B3b

namespace KCDevAdd

open Complex Real Finset MeasureTheory Set Filter ArithmeticFunction DirichletCharacter
open scoped BigOperators Topology Interval Classical

/-! ### Reusable algebraic, sum, integral, and bump helpers for B3 -/

lemma b3_exp_poly_integral_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => (1 + x) ^ 2 * Real.exp (-2 * c * x)) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi (0 : ℝ), (1 + x) ^ 2 * Real.exp (-2 * c * x)) ≤ (1 + 2 / c) ^ 2 / c := by
  have hstep : ∀ x : ℝ, 0 ≤ x →
      (1 + x) ^ 2 * Real.exp (-2 * c * x) ≤ (1 + 2 / c) ^ 2 * Real.exp (-c * x) := by
    intro x hx
    have h1 : 1 + x ≤ (1 + 2 / c) * Real.exp (c * x / 2) := by
      have hex := Real.add_one_le_exp (c * x / 2)
      have h1e : 1 ≤ Real.exp (c * x / 2) := Real.one_le_exp (by positivity)
      have heq : x = (2 / c) * (c * x / 2) := by field_simp [hc.ne']
      nlinarith [div_pos (show (0 : ℝ) < 2 by norm_num) hc]
    have h2 : (1 + x) ^ 2 ≤ (1 + 2 / c) ^ 2 * Real.exp (c * x) := by
      have h := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, show 2 * (c * x / 2) = c * x by ring] at h
      exact h
    have he2 : Real.exp (-2 * c * x) = Real.exp (-(c * x)) * Real.exp (-(c * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [he2, show -c * x = -(c * x) by ring]
    calc
      (1 + x) ^ 2 * (Real.exp (-(c * x)) * Real.exp (-(c * x)))
          ≤ ((1 + 2 / c) ^ 2 * Real.exp (c * x)) * (Real.exp (-(c * x)) * Real.exp (-(c * x))) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (1 + 2 / c) ^ 2 * Real.exp (-(c * x)) := by
            rw [mul_assoc, ← mul_assoc (Real.exp (c * x)), ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hexp_int : IntegrableOn (fun x : ℝ => Real.exp (-c * x)) (Set.Ioi 0) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0
  have hexp_val : (∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * x)) = c⁻¹ := by
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0]; simp [div_eq_mul_inv]
  have hcont : Continuous (fun x : ℝ => (1 + x) ^ 2 * Real.exp (-2 * c * x)) := by fun_prop
  have hint : IntegrableOn (fun x : ℝ => (1 + x) ^ 2 * Real.exp (-2 * c * x)) (Set.Ioi 0) := by
    refine (hexp_int.const_mul ((1 + 2 / c) ^ 2)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hstep x (le_of_lt hx)
  refine ⟨hint, ?_⟩
  have hle : (∫ x in Set.Ioi (0 : ℝ), (1 + x) ^ 2 * Real.exp (-2 * c * x)) ≤
      ∫ x in Set.Ioi (0 : ℝ), (1 + 2 / c) ^ 2 * Real.exp (-c * x) := by
    apply setIntegral_mono_on hint (hexp_int.const_mul _) measurableSet_Ioi
    intro x hx; exact hstep x (le_of_lt hx)
  rw [integral_const_mul, hexp_val, div_eq_mul_inv] at hle
  exact hle

lemma b3_inv_one_add_sq_interval_le (a b0 b1 : ℝ) (_h01 : b0 ≤ b1) :
    (∫ b in b0..b1, (1 : ℝ) / (1 + (a - b) ^ 2)) ≤ Real.pi := by
  have heq : (fun b : ℝ => (1 : ℝ) / (1 + (a - b) ^ 2)) = fun b => (1 + (b - a) ^ 2)⁻¹ := by
    funext b; rw [one_div]; congr 2; ring
  rw [heq]
  have hderiv : ∀ x ∈ Set.uIcc b0 b1,
      HasDerivAt (fun b : ℝ => Real.arctan (b - a)) ((1 + (x - a) ^ 2)⁻¹) x := fun x _ => by
    have h1 := (Real.hasDerivAt_arctan (x - a)).comp x ((hasDerivAt_id' x).sub_const a)
    have hval : (1 + (x - a) ^ 2)⁻¹ = (1 + (x - a) ^ 2)⁻¹ * 1 := (mul_one _).symm
    rw [hval]
    simpa only [Function.comp_def, one_div] using h1
  have hcont : Continuous (fun b : ℝ => (1 + (b - a) ^ 2)⁻¹) :=
    Continuous.inv₀ (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
      (fun b => (by positivity : (0 : ℝ) < 1 + (b - a) ^ 2).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have h1 := Real.arctan_lt_pi_div_two (b1 - a)
  have h2 := Real.neg_pi_div_two_lt_arctan (b0 - a)
  linarith

lemma b3_integrL_comp_continuousOn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N : ℝ} (hN : 0 < N) {α : Type*} [TopologicalSpace α] {s : Set α}
    {f g : α → ℝ} (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x =>
      Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (g x : ℂ) * I) *
        GoldbachDensity.gammaKernel (wLap N (f x)) (((9 / 20 : ℝ) : ℂ) + (g x : ℂ) * I)) s := by
  have h1 : ContinuousOn (fun x => Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (g x : ℂ) * I)) s :=
    (Goldbach.contourLog_continuous_left χ LFunction_eq_zero_re).comp_continuousOn hg
  have harg : ContinuousOn (fun x => ((9 / 20 : ℝ) : ℂ) + (g x : ℂ) * I) s :=
    continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn hg).mul continuousOn_const)
  have hgam : ContinuousOn (fun x => Complex.Gamma (((9 / 20 : ℝ) : ℂ) + (g x : ℂ) * I)) s := by
    intro x hx
    exact (Complex.differentiableAt_Gamma _ (fun m h => by
      have := congrArg Complex.re h; simp at this; linarith)).continuousAt.comp_continuousWithinAt (harg x hx)
  have hcp : ContinuousOn (fun x => (wLap N (f x)) ^ (-(((9 / 20 : ℝ) : ℂ) + (g x : ℂ) * I))) s := by
    intro x hx
    have hw_re : 0 < (wLap N (f x)).re := by rw [b3_wLap_re]; exact inv_pos.mpr hN
    exact ContinuousWithinAt.cpow ((b3_wLap_continuous N).comp_continuousOn hf x hx)
      (harg.neg x hx) (Or.inl hw_re)
  exact h1.mul (hgam.mul hcp)

lemma b3_integrL_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N : ℝ} (hN : 0 < N) :
    Continuous (fun p : ℝ × ℝ =>
      Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (p.2 : ℂ) * I) *
        GoldbachDensity.gammaKernel (wLap N p.1) (((9 / 20 : ℝ) : ℂ) + (p.2 : ℂ) * I)) := by
  have h1 : Continuous (fun p : ℝ × ℝ => Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (p.2 : ℂ) * I)) :=
    (Goldbach.contourLog_continuous_left χ LFunction_eq_zero_re).comp continuous_snd
  have hg : Continuous (fun p : ℝ × ℝ => Complex.Gamma (((9 / 20 : ℝ) : ℂ) + (p.2 : ℂ) * I)) := by
    rw [continuous_iff_continuousAt]; intro p
    exact (Complex.differentiableAt_Gamma _ (fun m h => by
      have := congrArg Complex.re h; simp at this; linarith)).continuousAt.comp
      (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousAt
  have hcp : Continuous (fun p : ℝ × ℝ => (wLap N p.1) ^ (-(((9 / 20 : ℝ) : ℂ) + (p.2 : ℂ) * I))) :=
    b3_wLap_cpow_line_continuous (σ := 9 / 20) hN
  exact h1.mul (hg.mul hcp)

lemma b3_integrL_local_dom {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N A : ℝ} (hN : 0 < N) (hA : 0 < A)
    (hbLeft : ∀ τ : ℝ, ‖Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤ A * Goldbach.logHeight q τ)
    {M0 : ℝ} (hM0 : 0 ≤ M0) :
    let B0 : ℝ := Real.Gamma (9 / 20) / Real.Gamma (1 / 2) * Real.sqrt (2 * Real.pi)
    let c0 : ℝ := N⁻¹ / (N⁻¹ + 2 * Real.pi * M0)
    let T0 : ℝ := max 1 (1 / c0)
    (∀ u τ : ℝ, |u| ≤ M0 →
      ‖Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) *
        GoldbachDensity.gammaKernel (wLap N u) (((9 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖ ≤
        (A * B0 * N ^ (9 / 20 : ℝ) * (Real.log (2 * (q : ℝ) * (2 + T0)) + 2)) *
          Real.exp (-|τ| / (2 * T0))) ∧
    Integrable (fun τ : ℝ =>
      (A * B0 * N ^ (9 / 20 : ℝ) * (Real.log (2 * (q : ℝ) * (2 + T0)) + 2)) *
        Real.exp (-|τ| / (2 * T0))) := by
  intro B0 c0 T0
  have hB0 : 0 < B0 := by
    dsimp [B0]
    have hg1 : 0 < Real.Gamma (9 / 20) := Real.Gamma_pos_of_pos (by norm_num)
    have hg2 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_neZero q
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hT0 : 1 ≤ T0 := le_max_left _ _
  have hT0_pos : 0 < T0 := by linarith
  constructor
  · intro u τ hu
    have hre : (wLap N u).re = N⁻¹ := b3_wLap_re N u
    have hz_pos : 0 < (wLap N u).re := by rw [hre]; exact inv_pos.mpr hN
    have hnorm_lo : N⁻¹ ≤ ‖wLap N u‖ := by have := Complex.re_le_norm (wLap N u); rwa [hre] at this
    have hnorm_hi : ‖wLap N u‖ ≤ N⁻¹ + 2 * Real.pi * M0 := by
      have h := norm_sub_le ((N⁻¹ : ℝ) : ℂ) (2 * (Real.pi : ℂ) * (u : ℂ) * I)
      change ‖wLap N u‖ ≤ _ at h
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hN), norm_mul,
        Complex.norm_ofNat, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one] at h
      nlinarith [Real.pi_pos]
    have hcz_ge : c0 ≤ (wLap N u).re / ‖wLap N u‖ := by
      rw [hre]; exact div_le_div_of_nonneg_left (inv_pos.mpr hN).le (lt_of_lt_of_le (inv_pos.mpr hN) hnorm_lo) hnorm_hi
    have hpow_le : ‖wLap N u‖ ^ (-(9 / 20) : ℝ) ≤ N ^ (9 / 20 : ℝ) := by
      rw [Real.rpow_neg (by positivity)]
      have h1 : (N⁻¹) ^ (9 / 20 : ℝ) ≤ ‖wLap N u‖ ^ (9 / 20 : ℝ) :=
        Real.rpow_le_rpow (inv_pos.mpr hN).le hnorm_lo (by norm_num)
      refine (inv_anti₀ (Real.rpow_pos_of_pos (inv_pos.mpr hN) _) h1).trans_eq ?_
      rw [Real.inv_rpow hN.le, inv_inv]
    let s : ℂ := ((9 / 20 : ℝ) : ℂ) + (τ : ℂ) * I
    have hsre : s.re = 9 / 20 := by simp [s]
    have hsim : s.im = τ := by simp [s]
    have hker := GoldbachDensity.gammaKernel_damping (z := wLap N u) (s := s) (B := B0) hz_pos hB0.le
      (by rw [hsim]; exact gamma_nine_twentieths_decay τ)
    rw [hsre, hsim] at hker
    have hlog_nn : 0 ≤ Goldbach.logHeight q τ := zero_le_one.trans (Goldbach.logHeight_ge_one q τ)
    have hc_le : -((wLap N u).re / ‖wLap N u‖) * |τ| ≤ -|τ| / T0 := by
      have h1 : 1 / T0 ≤ c0 := (div_le_iff₀ hT0_pos).mpr (by
        have := (div_le_iff₀ hc0).mp (le_max_right 1 (1 / c0)); linarith)
      rw [neg_div]; nlinarith [abs_nonneg τ, show |τ| / T0 = (1 / T0) * |τ| by ring]
    have hdamp := GoldbachDensity.laplace_log_damp (q := 2 * (q : ℝ)) (by linarith) hT0 (abs_nonneg τ)
    rw [norm_mul]
    calc
      ‖Goldbach.contourLog χ s‖ * ‖GoldbachDensity.gammaKernel (wLap N u) s‖
          ≤ (A * Goldbach.logHeight q τ) * (B0 * ‖wLap N u‖ ^ (-(9 / 20) : ℝ) * Real.exp (-((wLap N u).re / ‖wLap N u‖) * |τ|)) :=
            mul_le_mul (hbLeft τ) hker (norm_nonneg _) (mul_nonneg hA.le hlog_nn)
      _ ≤ (A * B0 * N ^ (9 / 20 : ℝ)) * (Real.log (2 * (q : ℝ) * (2 + |τ|)) * Real.exp (-|τ| / T0)) := by
            have h1 := Real.exp_le_exp.mpr hc_le
            have h2 : (A * Goldbach.logHeight q τ) * (B0 * ‖wLap N u‖ ^ (-(9 / 20) : ℝ) *
                Real.exp (-((wLap N u).re / ‖wLap N u‖) * |τ|)) =
                (A * B0 * ‖wLap N u‖ ^ (-(9 / 20) : ℝ)) * (Goldbach.logHeight q τ *
                  Real.exp (-((wLap N u).re / ‖wLap N u‖) * |τ|)) := by ring
            rw [h2]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by positivity))
              (mul_le_mul_of_nonneg_left h1 hlog_nn) (by positivity) (by positivity)
      _ ≤ (A * B0 * N ^ (9 / 20 : ℝ)) * ((Real.log (2 * (q : ℝ) * (2 + T0)) + 2) * Real.exp (-|τ| / (2 * T0))) :=
            mul_le_mul_of_nonneg_left hdamp (by positivity)
      _ = _ := by ring
  · have hmass := GoldbachDensity.damped_abs_mass hT0_pos
    have hexp_int : Integrable (fun τ : ℝ => Real.exp (-|τ| / (2 * T0))) := by
      by_contra h; rw [integral_undef h] at hmass; linarith
    exact hexp_int.const_mul _

lemma b3_LChar_continuous {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N : ℝ} (hN : 0 < N) : Continuous (fun u : ℝ => LChar χ (wLap N u)) := by
  obtain ⟨A, _, hA, _, hBounds⟩ :=
    Goldbach.dirichlet_contour_bounds LFunction_eq_zero_re Goldbach.uniform_dirichlet_log_control
  have hintegrL_cont := b3_integrL_continuous χ hN
  rw [continuous_iff_continuousAt]; intro u0
  have hdom := b3_integrL_local_dom χ hN hA (hBounds q χ).1 (show (0 : ℝ) ≤ |u0| + 1 by positivity)
  have hcont_int : ContinuousAt (fun u : ℝ => ∫ τ : ℝ,
      Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) *
        GoldbachDensity.gammaKernel (wLap N u) (((9 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)) u0 := by
    refine continuousAt_of_dominated ?_ ?_ hdom.2 ?_
    · exact Eventually.of_forall fun u =>
        (hintegrL_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · filter_upwards [Icc_mem_nhds (show u0 - 1 < u0 by linarith) (show u0 < u0 + 1 by linarith)] with u hu
      exact Eventually.of_forall fun τ =>
        hdom.1 u τ (abs_le.mpr ⟨by linarith [hu.1, neg_abs_le u0], by linarith [hu.2, le_abs_self u0]⟩)
    · exact Eventually.of_forall fun τ =>
        (hintegrL_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
  exact hcont_int.const_smul (1 / (2 * Real.pi) : ℝ)

set_option maxHeartbeats 4000000 in
lemma b3_LChar_l2_bound :
    ∃ CL : ℝ, 0 < CL ∧ ∀ (N ξ : ℝ) (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      9 ≤ N → (q : ℝ) ≤ N → 0 < ξ → ξ ≤ 1 / 2 →
      (∫ u : ℝ in (-ξ)..ξ, ‖LChar χ (wLap N u)‖ ^ 2) ≤ CL * N * ξ * (LVal N) ^ 2 := by
  obtain ⟨A, _, hA, _, hBounds⟩ :=
    Goldbach.dirichlet_contour_bounds LFunction_eq_zero_re Goldbach.uniform_dirichlet_log_control
  obtain ⟨CK, cK, hCK, hcK, hKer⟩ := crossKernel_bound
  let B0 : ℝ := Real.Gamma (9 / 20) / Real.Gamma (1 / 2) * Real.sqrt (2 * Real.pi)
  have hB0 : 0 < B0 := by
    dsimp [B0]
    have hg1 : 0 < Real.Gamma (9 / 20) := Real.Gamma_pos_of_pos (by norm_num)
    have hg2 : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    positivity
  let I_cent : ℝ := 2 * ((1 + 2 / (1 / 14 : ℝ)) ^ 2 / (1 / 14 : ℝ))
  let I_opp : ℝ := (1 + 2 / (Real.pi / 4)) ^ 2 / (Real.pi / 4)
  let C_cent : ℝ := (1 / (2 * Real.pi)) * A * B0 * 3 * I_cent
  let C_opp : ℝ := (1 / (2 * Real.pi)) * A * B0 * 3 * I_opp
  let C_same : ℝ := (1 / (2 * Real.pi)) ^ 2 * (2 * B0 ^ 2 * CK) * Real.pi * (3 * A) ^ 2 *
    ((1 + 2 / cK) ^ 2 / cK)
  let C0 : ℝ := max (C_cent ^ 2) (4 * C_opp ^ 2 + 4 * C_same) + 1
  refine ⟨6 * C0, by dsimp [C0]; positivity, ?_⟩
  intro N ξ q _ χ hN hqN hξ0 hξhalf
  have hN0 : 0 < N := by linarith
  have hq_pos : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_neZero q
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_neZero q
  have hbLeft := (hBounds q χ).1
  have hL_nn : 0 ≤ LVal N := le_trans (by norm_num) (b3_LVal_ge_two hN)
  let integrL : ℝ → ℝ → ℂ := fun u τ =>
    Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (τ : ℂ) * I) *
      GoldbachDensity.gammaKernel (wLap N u) (((9 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)
  have hintegrL_cont : Continuous (Function.uncurry integrL) := b3_integrL_continuous χ hN0
  have hL_cont_fn : Continuous (fun u : ℝ => LChar χ (wLap N u)) := b3_LChar_continuous χ hN0
  have hL_cont : Continuous (fun u : ℝ => ‖LChar χ (wLap N u)‖ ^ 2) := (hL_cont_fn.norm).pow 2
  refine b3_dyadic_cover_bound (N := N) (ξ := ξ) (C := C0) hN hξ0 hξhalf (by dsimp [C0]; positivity)
    (fun u => ‖LChar χ (wLap N u)‖ ^ 2) (fun _ => sq_nonneg _) hL_cont ?_ ?_
  · -- Central region |u| ≤ N⁻¹
    intro u hu
    have hang := b3_wLap_angle_central hN0 hu
    have hz_pos : 0 < (wLap N u).re := by rw [b3_wLap_re]; exact inv_pos.mpr hN0
    have hpow_le : ‖wLap N u‖ ^ (-(9 / 20) : ℝ) ≤ Real.sqrt N := by
      have h1 : ‖wLap N u‖ ^ (-(9 / 20) : ℝ) ≤ N ^ (9 / 20 : ℝ) := by
        rw [Real.rpow_neg (by positivity)]
        refine (inv_anti₀ (Real.rpow_pos_of_pos (inv_pos.mpr hN0) _)
          (Real.rpow_le_rpow (inv_pos.mpr hN0).le hang.1 (by norm_num))).trans_eq ?_
        rw [Real.inv_rpow hN0.le, inv_inv]
      have h2 : N ^ (9 / 20 : ℝ) ≤ Real.sqrt N := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      exact h1.trans h2
    have hpt : ∀ τ : ℝ, ‖integrL u τ‖ ≤
        (A * B0 * Real.sqrt N * 3 * LVal N) * ((1 + |τ|) ^ 2 * Real.exp (-2 * (1 / 14 : ℝ) * |τ|)) := by
      intro τ
      let s : ℂ := ((9 / 20 : ℝ) : ℂ) + (τ : ℂ) * I
      have hsre : s.re = 9 / 20 := by simp [s]
      have hsim : s.im = τ := by simp [s]
      have hker := GoldbachDensity.gammaKernel_damping (z := wLap N u) (s := s) (B := B0) hz_pos hB0.le
        (by rw [hsim]; exact gamma_nine_twentieths_decay τ)
      rw [hsre, hsim] at hker
      have hlog := b3_log_shift_bound hN hqN le_rfl (by linarith) (abs_nonneg τ)
      rw [div_one] at hlog
      have h1sq : 1 + |τ| ≤ (1 + |τ|) ^ 2 := by nlinarith [abs_nonneg τ]
      have hexp : Real.exp (-((wLap N u).re / ‖wLap N u‖) * |τ|) ≤ Real.exp (-2 * (1 / 14 : ℝ) * |τ|) :=
        Real.exp_le_exp.mpr (by nlinarith [hang.2, abs_nonneg τ])
      dsimp only [integrL]; rw [norm_mul]
      calc
        ‖Goldbach.contourLog χ s‖ * ‖GoldbachDensity.gammaKernel (wLap N u) s‖
            ≤ (A * Real.log (2 * (q : ℝ) * (2 + |τ|))) *
                (B0 * ‖wLap N u‖ ^ (-(9 / 20) : ℝ) * Real.exp (-((wLap N u).re / ‖wLap N u‖) * |τ|)) :=
              mul_le_mul (hbLeft τ) hker (norm_nonneg _) (mul_nonneg hA.le (zero_le_one.trans (Goldbach.logHeight_ge_one q τ)))
        _ ≤ (A * (3 * (1 + |τ|) * LVal N)) * (B0 * Real.sqrt N * Real.exp (-2 * (1 / 14 : ℝ) * |τ|)) := by gcongr
        _ ≤ (A * (3 * (1 + |τ|) ^ 2 * LVal N)) * (B0 * Real.sqrt N * Real.exp (-2 * (1 / 14 : ℝ) * |τ|)) := by gcongr
        _ = _ := by ring
    have hexp_ioi := b3_exp_poly_integral_Ioi (c := 1 / 14) (by norm_num)
    have hfull_int : Integrable (fun τ : ℝ => (1 + |τ|) ^ 2 * Real.exp (-2 * (1 / 14 : ℝ) * |τ|)) ∧
        (∫ τ : ℝ, (1 + |τ|) ^ 2 * Real.exp (-2 * (1 / 14 : ℝ) * |τ|)) ≤ I_cent := by
      have hioi_eq : IntegrableOn (fun τ : ℝ => (1 + |τ|) ^ 2 * Real.exp (-2 * (1 / 14 : ℝ) * |τ|)) (Set.Ioi 0) :=
        hexp_ioi.1.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
      have hiio_eq : IntegrableOn (fun τ : ℝ => (1 + |τ|) ^ 2 * Real.exp (-2 * (1 / 14 : ℝ) * |τ|)) (Set.Iic 0) := by
        rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
        let m : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
        rw [m.integrableOn_map_iff]
        simp_rw [Function.comp_def, abs_neg, Set.neg_preimage, Set.neg_Iic, neg_zero]
        exact (integrableOn_Ici_iff_integrableOn_Ioi).mpr hioi_eq
      have hint_all : Integrable (fun τ : ℝ => (1 + |τ|) ^ 2 * Real.exp (-2 * (1 / 14 : ℝ) * |τ|)) := by
        rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
        exact hiio_eq.union hioi_eq
      refine ⟨hint_all, ?_⟩
      have heq_abs : (∫ τ : ℝ, (1 + |τ|) ^ 2 * Real.exp (-2 * (1 / 14 : ℝ) * |τ|)) =
          2 * ∫ x in Set.Ioi (0 : ℝ), (1 + x) ^ 2 * Real.exp (-2 * (1 / 14 : ℝ) * x) :=
        integral_comp_abs (f := fun x : ℝ => (1 + x) ^ 2 * Real.exp (-2 * (1 / 14 : ℝ) * x))
      rw [heq_abs]
      dsimp [I_cent]
      linarith [hexp_ioi.2]
    have hL_bd : ‖LChar χ (wLap N u)‖ ≤ C_cent * Real.sqrt N * LVal N := by
      unfold LChar
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have hint_norm : ‖∫ τ : ℝ, integrL u τ‖ ≤
          ∫ τ : ℝ, (A * B0 * Real.sqrt N * 3 * LVal N) * ((1 + |τ|) ^ 2 * Real.exp (-2 * (1 / 14 : ℝ) * |τ|)) :=
        (norm_integral_le_integral_norm _).trans
          (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
            (hfull_int.1.const_mul _) (Eventually.of_forall hpt))
      rw [integral_const_mul] at hint_norm
      calc
        (1 / (2 * Real.pi)) * ‖∫ τ : ℝ, integrL u τ‖
            ≤ (1 / (2 * Real.pi)) * ((A * B0 * Real.sqrt N * 3 * LVal N) *
                ∫ τ : ℝ, (1 + |τ|) ^ 2 * Real.exp (-2 * (1 / 14 : ℝ) * |τ|)) :=
              mul_le_mul_of_nonneg_left hint_norm (by positivity)
        _ ≤ (1 / (2 * Real.pi)) * ((A * B0 * Real.sqrt N * 3 * LVal N) * I_cent) := by
              gcongr; exact hfull_int.2
        _ = C_cent * Real.sqrt N * LVal N := by dsimp [C_cent]; ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hL_bd 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hN0.le] at hsq
    have hC0 : C_cent ^ 2 ≤ C0 := le_trans (le_max_left _ _) (by dsimp [C0]; linarith)
    have hNL : 0 ≤ N * (LVal N) ^ 2 := by positivity
    nlinarith
  · -- Dyadic band U ∈ [N⁻¹, 1/2]
    intro U hU_lo hU_hi
    have hU0 : 0 < U := lt_of_lt_of_le (inv_pos.mpr hN0) hU_lo
    let T : ℝ := N * U
    have hTU : T = N * U := rfl
    have hT : 1 ≤ T := by
      have := mul_le_mul_of_nonneg_left hU_lo hN0.le
      rwa [mul_inv_cancel₀ hN0.ne'] at this
    have hTN : T ≤ N := by dsimp [T]; nlinarith
    have hT0 : 0 < T := by linarith
    let Lpos : ℝ → ℂ := fun u => (1 / (2 * Real.pi) : ℝ) • ∫ τ in Set.Ioi (0 : ℝ), integrL u τ
    let Lneg : ℝ → ℂ := fun u => (1 / (2 * Real.pi) : ℝ) • ∫ τ in Set.Iic (0 : ℝ), integrL u τ
    have hL_split : ∀ u : ℝ, LChar χ (wLap N u) = Lpos u + Lneg u := by
      intro u
      have hdom := b3_integrL_local_dom χ hN0 hA hbLeft (abs_nonneg u)
      have hint : Integrable (fun τ => integrL u τ) :=
        hdom.2.mono' (hintegrL_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          (Eventually.of_forall fun τ => hdom.1 u τ le_rfl)
      dsimp only [LChar, Lpos, Lneg]
      rw [← smul_add, add_comm, ← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint.integrableOn hint.integrableOn, Set.Iic_union_Ioi, setIntegral_univ]
    have hLpos_cont : Continuous Lpos := by
      rw [continuous_iff_continuousAt]; intro u0
      have hdom := b3_integrL_local_dom χ hN0 hA hbLeft (show (0 : ℝ) ≤ |u0| + 1 by positivity)
      have hcont_i : ContinuousAt (fun u : ℝ => ∫ τ in Set.Ioi (0 : ℝ), integrL u τ) u0 := by
        refine continuousAt_of_dominated (μ := volume.restrict (Set.Ioi (0 : ℝ))) ?_ ?_ hdom.2.integrableOn ?_
        · exact Eventually.of_forall fun u =>
            (hintegrL_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · filter_upwards [Icc_mem_nhds (show u0 - 1 < u0 by linarith) (show u0 < u0 + 1 by linarith)] with u hu
          exact Eventually.of_forall fun τ =>
            hdom.1 u τ (abs_le.mpr ⟨by linarith [hu.1, neg_abs_le u0], by linarith [hu.2, le_abs_self u0]⟩)
        · exact Eventually.of_forall fun τ =>
            (hintegrL_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
      exact hcont_i.const_smul (1 / (2 * Real.pi) : ℝ)
    have hLneg_cont : Continuous Lneg := by
      rw [continuous_iff_continuousAt]; intro u0
      have hdom := b3_integrL_local_dom χ hN0 hA hbLeft (show (0 : ℝ) ≤ |u0| + 1 by positivity)
      have hcont_i : ContinuousAt (fun u : ℝ => ∫ τ in Set.Iic (0 : ℝ), integrL u τ) u0 := by
        refine continuousAt_of_dominated (μ := volume.restrict (Set.Iic (0 : ℝ))) ?_ ?_ hdom.2.integrableOn ?_
        · exact Eventually.of_forall fun u =>
            (hintegrL_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        · filter_upwards [Icc_mem_nhds (show u0 - 1 < u0 by linarith) (show u0 < u0 + 1 by linarith)] with u hu
          exact Eventually.of_forall fun τ =>
            hdom.1 u τ (abs_le.mpr ⟨by linarith [hu.1, neg_abs_le u0], by linarith [hu.2, le_abs_self u0]⟩)
        · exact Eventually.of_forall fun τ =>
            (hintegrL_cont.comp (continuous_id.prodMk continuous_const)).continuousAt
      exact hcont_i.const_smul (1 / (2 * Real.pi) : ℝ)
    have hrpow_920_sq : ((2 * Real.pi * U) ^ (-(9 / 20) : ℝ)) ^ 2 = (2 * Real.pi * U) ^ (-(9 / 10) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hU10 : U * (2 * Real.pi * U) ^ (-(9 / 10) : ℝ) ≤ 1 := by
      have h1 : (2 * Real.pi * U) ^ (-(9 / 10) : ℝ) = (2 * Real.pi) ^ (-(9 / 10) : ℝ) * U ^ (-(9 / 10) : ℝ) :=
        Real.mul_rpow (by positivity) hU0.le
      rw [h1]
      have h2 : U * U ^ (-(9 / 10) : ℝ) = U ^ (1 / 10 : ℝ) := by
        calc
          U * U ^ (-(9 / 10) : ℝ) = U ^ (1 : ℝ) * U ^ (-(9 / 10) : ℝ) := by rw [Real.rpow_one]
          _ = U ^ ((1 : ℝ) + -(9 / 10)) := (Real.rpow_add hU0 _ _).symm
          _ = U ^ (1 / 10 : ℝ) := by norm_num
      have h3 : U ^ (1 / 10 : ℝ) ≤ 1 := Real.rpow_le_one hU0.le (by linarith) (by norm_num)
      have h4 : (2 * Real.pi) ^ (-(9 / 10) : ℝ) ≤ 1 := by
        rw [Real.rpow_neg (by positivity)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by norm_num))
      calc
        U * ((2 * Real.pi) ^ (-(9 / 10) : ℝ) * U ^ (-(9 / 10) : ℝ))
            = (2 * Real.pi) ^ (-(9 / 10) : ℝ) * (U * U ^ (-(9 / 10) : ℝ)) := by ring
        _ = (2 * Real.pi) ^ (-(9 / 10) : ℝ) * U ^ (1 / 10 : ℝ) := by rw [h2]
        _ ≤ 1 * 1 := mul_le_mul h4 h3 (by positivity) zero_le_one
        _ = 1 := one_mul 1
    -- Opposite-sign half on [U, 2U]: Lpos
    have h_opp_pos : (∫ u in U..(2 * U), ‖Lpos u‖ ^ 2) ≤ C_opp ^ 2 * T * (LVal N) ^ 2 := by
      have hexp_opp := b3_exp_poly_integral_Ioi (c := Real.pi / 4) (by positivity)
      have hpt : ∀ u ∈ Set.Icc U (2 * U),
          ‖Lpos u‖ ^ 2 ≤ C_opp ^ 2 * (2 * Real.pi * U) ^ (-(9 / 10) : ℝ) * (LVal N) ^ 2 := by
        intro u hu
        have hu0 : 0 < u := lt_of_lt_of_le hU0 hu.1
        have hz_pos : 0 < (wLap N u).re := by rw [b3_wLap_re]; exact inv_pos.mpr hN0
        have harg_neg : (wLap N u).arg < 0 := by rw [Complex.arg_neg_iff, b3_wLap_im]; nlinarith [Real.pi_pos]
        have hnorm_ge : 2 * Real.pi * U ≤ ‖wLap N u‖ := by
          have h1 := Complex.abs_im_le_norm (wLap N u)
          rw [b3_wLap_im, abs_neg, abs_of_pos (by positivity)] at h1; nlinarith [hu.1, Real.pi_pos]
        have hpow_le : ‖wLap N u‖ ^ (-(9 / 20) : ℝ) ≤ (2 * Real.pi * U) ^ (-(9 / 20) : ℝ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) hnorm_ge (by norm_num))
        have hbd_tau : ∀ τ ∈ Set.Ioi (0 : ℝ), ‖integrL u τ‖ ≤
            (A * B0 * (2 * Real.pi * U) ^ (-(9 / 20) : ℝ) * 3 * LVal N) *
              ((1 + τ) ^ 2 * Real.exp (-2 * (Real.pi / 4) * τ)) := by
          intro τ hτ
          have hτ0 : 0 ≤ τ := le_of_lt hτ
          have hcp : ‖(wLap N u) ^ (-(((9 / 20 : ℝ) : ℂ) + (τ : ℂ) * I))‖ ≤ ‖wLap N u‖ ^ (-(9 / 20) : ℝ) :=
            b3_cpow_norm_opp hz_pos (mul_nonpos_of_nonneg_of_nonpos hτ0 harg_neg.le)
          have hgam := gamma_nine_twentieths_decay τ
          rw [abs_of_nonneg hτ0] at hgam
          have hlog := b3_log_shift_bound hN hqN le_rfl (by linarith) hτ0
          rw [div_one] at hlog
          have h1sq : 1 + τ ≤ (1 + τ) ^ 2 := by nlinarith
          dsimp only [integrL]; rw [norm_mul, GoldbachDensity.gammaKernel, norm_mul]
          calc
            ‖Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖ *
                (‖Complex.Gamma (((9 / 20 : ℝ) : ℂ) + (τ : ℂ) * I)‖ *
                  ‖(wLap N u) ^ (-(((9 / 20 : ℝ) : ℂ) + (τ : ℂ) * I))‖)
                ≤ (A * Real.log (2 * (q : ℝ) * (2 + τ))) *
                    ((B0 * Real.exp (-Real.pi * τ / 2)) * (2 * Real.pi * U) ^ (-(9 / 20) : ℝ)) := by
                  have hld := hbLeft τ
                  have hlh : Goldbach.logHeight q τ = Real.log (2 * (q : ℝ) * (2 + τ)) := by
                    simp [Goldbach.logHeight, abs_of_nonneg hτ0]
                  rw [hlh] at hld
                  exact mul_le_mul hld (mul_le_mul hgam (hcp.trans hpow_le) (norm_nonneg _) (by positivity))
                    (by positivity) (mul_nonneg hA.le (Real.log_nonneg (by nlinarith)))
            _ ≤ (A * (3 * (1 + τ) ^ 2 * LVal N)) *
                  ((B0 * Real.exp (-2 * (Real.pi / 4) * τ)) * (2 * Real.pi * U) ^ (-(9 / 20) : ℝ)) := by
                  rw [show -2 * (Real.pi / 4) * τ = -Real.pi * τ / 2 by ring]
                  gcongr; exact hlog.trans (by gcongr)
            _ = _ := by ring
        have hL_norm : ‖Lpos u‖ ≤ C_opp * (2 * Real.pi * U) ^ (-(9 / 20) : ℝ) * LVal N := by
          dsimp only [Lpos]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have h1 : ‖∫ τ in Set.Ioi (0 : ℝ), integrL u τ‖ ≤
              ∫ τ in Set.Ioi (0 : ℝ), (A * B0 * (2 * Real.pi * U) ^ (-(9 / 20) : ℝ) * 3 * LVal N) *
                ((1 + τ) ^ 2 * Real.exp (-2 * (Real.pi / 4) * τ)) :=
            (norm_integral_le_integral_norm _).trans
              (setIntegral_mono_on (by
                have hdom := b3_integrL_local_dom χ hN0 hA hbLeft (abs_nonneg u)
                exact (hdom.2.mono' (hintegrL_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
                  (Eventually.of_forall fun τ => hdom.1 u τ le_rfl)).norm.integrableOn)
                (hexp_opp.1.const_mul _) measurableSet_Ioi hbd_tau)
          rw [integral_const_mul] at h1
          calc
            (1 / (2 * Real.pi)) * ‖∫ τ in Set.Ioi (0 : ℝ), integrL u τ‖
                ≤ (1 / (2 * Real.pi)) * ((A * B0 * (2 * Real.pi * U) ^ (-(9 / 20) : ℝ) * 3 * LVal N) * I_opp) := by
                  refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
                  exact mul_le_mul_of_nonneg_left hexp_opp.2 (by positivity)
            _ = C_opp * (2 * Real.pi * U) ^ (-(9 / 20) : ℝ) * LVal N := by dsimp [C_opp]; ring
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hL_norm 2
        rw [mul_pow, mul_pow, hrpow_920_sq] at hsq
        exact hsq
      have hLpos_sq_c : Continuous (fun u : ℝ => ‖Lpos u‖ ^ 2) := (hLpos_cont.norm).pow 2
      have hmono := intervalIntegral.integral_mono_on (by linarith : U ≤ 2 * U)
        (hLpos_sq_c.intervalIntegrable U (2 * U) (μ := volume)) intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hcalc : (2 * U - U) * (C_opp ^ 2 * (2 * Real.pi * U) ^ (-(9 / 10) : ℝ) * (LVal N) ^ 2) =
          (U * (2 * Real.pi * U) ^ (-(9 / 10) : ℝ)) * (C_opp ^ 2 * (LVal N) ^ 2) := by ring
      rw [hcalc] at hmono
      have hnn : 0 ≤ C_opp ^ 2 * (LVal N) ^ 2 := by positivity
      nlinarith
    -- Opposite-sign half on [-2U, -U]: Lneg
    have h_opp_neg : (∫ u in (-(2 * U))..(-U), ‖Lneg u‖ ^ 2) ≤ C_opp ^ 2 * T * (LVal N) ^ 2 := by
      have hexp_opp := b3_exp_poly_integral_Ioi (c := Real.pi / 4) (by positivity)
      have hpt : ∀ u ∈ Set.Icc (-(2 * U)) (-U),
          ‖Lneg u‖ ^ 2 ≤ C_opp ^ 2 * (2 * Real.pi * U) ^ (-(9 / 10) : ℝ) * (LVal N) ^ 2 := by
        intro u hu
        have hu0 : u < 0 := lt_of_le_of_lt hu.2 (neg_lt_zero.mpr hU0)
        have hz_pos : 0 < (wLap N u).re := by rw [b3_wLap_re]; exact inv_pos.mpr hN0
        have harg_nn : 0 ≤ (wLap N u).arg := by rw [Complex.arg_nonneg_iff, b3_wLap_im]; nlinarith [Real.pi_pos]
        have hnorm_ge : 2 * Real.pi * U ≤ ‖wLap N u‖ := by
          have h1 := Complex.abs_im_le_norm (wLap N u)
          rw [b3_wLap_im, abs_of_pos (by nlinarith [Real.pi_pos])] at h1; nlinarith [hu.2, Real.pi_pos]
        have hpow_le : ‖wLap N u‖ ^ (-(9 / 20) : ℝ) ≤ (2 * Real.pi * U) ^ (-(9 / 20) : ℝ) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
            (Real.rpow_le_rpow (by positivity) hnorm_ge (by norm_num))
        have hbd_tau : ∀ τ ∈ Set.Ioi (0 : ℝ), ‖integrL u (-τ)‖ ≤
            (A * B0 * (2 * Real.pi * U) ^ (-(9 / 20) : ℝ) * 3 * LVal N) *
              ((1 + τ) ^ 2 * Real.exp (-2 * (Real.pi / 4) * τ)) := by
          intro τ hτ
          have hτ0 : 0 ≤ τ := le_of_lt hτ
          have hcp : ‖(wLap N u) ^ (-(((9 / 20 : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I))‖ ≤ ‖wLap N u‖ ^ (-(9 / 20) : ℝ) :=
            b3_cpow_norm_opp hz_pos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ0) harg_nn)
          have hgam := gamma_nine_twentieths_decay (-τ)
          rw [abs_neg, abs_of_nonneg hτ0] at hgam
          have hlog := b3_log_shift_bound hN hqN le_rfl (by linarith) hτ0
          rw [div_one] at hlog
          have h1sq : 1 + τ ≤ (1 + τ) ^ 2 := by nlinarith
          dsimp only [integrL]; rw [norm_mul, GoldbachDensity.gammaKernel, norm_mul]
          calc
            ‖Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I)‖ *
                (‖Complex.Gamma (((9 / 20 : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I)‖ *
                  ‖(wLap N u) ^ (-(((9 / 20 : ℝ) : ℂ) + ((-τ : ℝ) : ℂ) * I))‖)
                ≤ (A * Real.log (2 * (q : ℝ) * (2 + τ))) *
                    ((B0 * Real.exp (-Real.pi * τ / 2)) * (2 * Real.pi * U) ^ (-(9 / 20) : ℝ)) := by
                  have hld := hbLeft (-τ)
                  have hlh : Goldbach.logHeight q (-τ) = Real.log (2 * (q : ℝ) * (2 + τ)) := by
                    simp [Goldbach.logHeight, abs_neg, abs_of_nonneg hτ0]
                  rw [hlh] at hld
                  exact mul_le_mul hld (mul_le_mul hgam (hcp.trans hpow_le) (norm_nonneg _) (by positivity))
                    (by positivity) (mul_nonneg hA.le (Real.log_nonneg (by nlinarith)))
            _ ≤ (A * (3 * (1 + τ) ^ 2 * LVal N)) *
                  ((B0 * Real.exp (-2 * (Real.pi / 4) * τ)) * (2 * Real.pi * U) ^ (-(9 / 20) : ℝ)) := by
                  rw [show -2 * (Real.pi / 4) * τ = -Real.pi * τ / 2 by ring]
                  gcongr; exact hlog.trans (by gcongr)
            _ = _ := by ring
        have hL_norm : ‖Lneg u‖ ≤ C_opp * (2 * Real.pi * U) ^ (-(9 / 20) : ℝ) * LVal N := by
          dsimp only [Lneg]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have hflip_iic : (∫ τ in Set.Iic (0 : ℝ), integrL u τ) = ∫ τ in Set.Ioi (0 : ℝ), integrL u (-τ) := by
            simpa only [neg_zero] using (integral_comp_neg_Ioi (0 : ℝ) (fun τ => integrL u τ)).symm
          rw [hflip_iic]
          have h1 : ‖∫ τ in Set.Ioi (0 : ℝ), integrL u (-τ)‖ ≤
              ∫ τ in Set.Ioi (0 : ℝ), (A * B0 * (2 * Real.pi * U) ^ (-(9 / 20) : ℝ) * 3 * LVal N) *
                ((1 + τ) ^ 2 * Real.exp (-2 * (Real.pi / 4) * τ)) :=
            (norm_integral_le_integral_norm _).trans
              (setIntegral_mono_on (by
                have hdom := b3_integrL_local_dom χ hN0 hA hbLeft (abs_nonneg u)
                have hint := hdom.2.mono' (hintegrL_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
                  (Eventually.of_forall fun τ => hdom.1 u τ le_rfl)
                exact hint.comp_neg.norm.integrableOn)
                (hexp_opp.1.const_mul _) measurableSet_Ioi hbd_tau)
          rw [integral_const_mul] at h1
          calc
            (1 / (2 * Real.pi)) * ‖∫ τ in Set.Ioi (0 : ℝ), integrL u (-τ)‖
                ≤ (1 / (2 * Real.pi)) * ((A * B0 * (2 * Real.pi * U) ^ (-(9 / 20) : ℝ) * 3 * LVal N) * I_opp) := by
                  refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
                  exact mul_le_mul_of_nonneg_left hexp_opp.2 (by positivity)
            _ = C_opp * (2 * Real.pi * U) ^ (-(9 / 20) : ℝ) * LVal N := by dsimp [C_opp]; ring
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hL_norm 2
        rw [mul_pow, mul_pow, hrpow_920_sq] at hsq
        exact hsq
      have hLneg_sq_c : Continuous (fun u : ℝ => ‖Lneg u‖ ^ 2) := (hLneg_cont.norm).pow 2
      have hmono := intervalIntegral.integral_mono_on (by linarith : -(2 * U) ≤ -U)
        (hLneg_sq_c.intervalIntegrable (-(2 * U)) (-U) (μ := volume)) intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hcalc : (-U - -(2 * U)) * (C_opp ^ 2 * (2 * Real.pi * U) ^ (-(9 / 10) : ℝ) * (LVal N) ^ 2) =
          (U * (2 * Real.pi * U) ^ (-(9 / 10) : ℝ)) * (C_opp ^ 2 * (LVal N) ^ 2) := by ring
      rw [hcalc] at hmono
      have hnn : 0 ≤ C_opp ^ 2 * (LVal N) ^ 2 := by positivity
      nlinarith
    -- Same-sign continuous Fubini + Young helpers
    have hlo_le_hi : Real.log (53 / 100 : ℝ) ≤ Real.log (3 : ℝ) :=
      Real.log_le_log (by norm_num) (by norm_num)
    have h2piU_10 : (2 * Real.pi * U) ^ (1 / 10 : ℝ) ≤ 2 := by
      have h1 : 2 * Real.pi * U ≤ 4 := by nlinarith [Real.pi_lt_d2]
      calc
        (2 * Real.pi * U) ^ (1 / 10 : ℝ) ≤ (4 : ℝ) ^ (1 / 10 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h1 (by norm_num)
        _ ≤ (4 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
    obtain ⟨hU_of_cont, hU_of_mem, hwt_nn, hwt_le, hwt_cont⟩ := b3_uOf_and_wt_props hN0 hU0 hTU hT
    let wt : ℝ → ℝ := fun t => kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t)
    let mL : ℝ → ℝ := fun a => 3 * A * (1 + a / T) * LVal N * Real.exp (-cK * a / T)
    have hmL_cont : Continuous mL := by dsimp [mL]; fun_prop
    have hcont_mL2 : Continuous (Function.uncurry fun a b : ℝ => mL a * mL b / (1 + (a - b) ^ 2)) :=
      Continuous.div ((hmL_cont.comp continuous_fst).mul (hmL_cont.comp continuous_snd))
        (continuous_const.add ((continuous_fst.sub continuous_snd).pow 2))
        (fun p => (by positivity : (0 : ℝ) < 1 + (p.1 - p.2) ^ 2).ne')
    have hYoung_double : ∀ M : ℕ,
        (∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ), mL a * mL b / (1 + (a - b) ^ 2)) ≤
          Real.pi * (3 * A) ^ 2 * ((1 + 2 / cK) ^ 2 / cK) * T * (LVal N) ^ 2 := by
      intro M
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hcont_a : Continuous (Function.uncurry fun a b : ℝ => (mL a) ^ 2 / (1 + (a - b) ^ 2)) :=
        Continuous.div ((hmL_cont.comp continuous_fst).pow 2)
          (continuous_const.add ((continuous_fst.sub continuous_snd).pow 2))
          (fun p => (by positivity : (0 : ℝ) < 1 + (p.1 - p.2) ^ 2).ne')
      have hcont_b : Continuous (Function.uncurry fun a b : ℝ => (mL b) ^ 2 / (1 + (a - b) ^ 2)) :=
        Continuous.div ((hmL_cont.comp continuous_snd).pow 2)
          (continuous_const.add ((continuous_fst.sub continuous_snd).pow 2))
          (fun p => (by positivity : (0 : ℝ) < 1 + (p.1 - p.2) ^ 2).ne')
      have hstep1 :
          (∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ), mL a * mL b / (1 + (a - b) ^ 2)) ≤
          (1 / 2) * (∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ), (mL a) ^ 2 / (1 + (a - b) ^ 2)) +
          (1 / 2) * (∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ), (mL b) ^ 2 / (1 + (a - b) ^ 2)) := by
        have hin : ∀ a ∈ Set.Icc (0 : ℝ) (M : ℝ),
            (∫ b in (0 : ℝ)..(M : ℝ), mL a * mL b / (1 + (a - b) ^ 2)) ≤
              (1 / 2) * (∫ b in (0 : ℝ)..(M : ℝ), (mL a) ^ 2 / (1 + (a - b) ^ 2)) +
              (1 / 2) * (∫ b in (0 : ℝ)..(M : ℝ), (mL b) ^ 2 / (1 + (a - b) ^ 2)) := by
          intro a _
          have hden_c : Continuous (fun b : ℝ => 1 + (a - b) ^ 2) :=
            continuous_const.add ((continuous_const.sub continuous_id).pow 2)
          have hden_ne : ∀ b : ℝ, 1 + (a - b) ^ 2 ≠ 0 := fun b => (by positivity : (0 : ℝ) < 1 + (a - b) ^ 2).ne'
          have ha_c : Continuous (fun b : ℝ => (1 / 2 : ℝ) * ((mL a) ^ 2 / (1 + (a - b) ^ 2))) :=
            continuous_const.mul (continuous_const.div hden_c hden_ne)
          have hb_c : Continuous (fun b : ℝ => (1 / 2 : ℝ) * ((mL b) ^ 2 / (1 + (a - b) ^ 2))) :=
            continuous_const.mul ((hmL_cont.pow 2).div hden_c hden_ne)
          have h2_c : Continuous (fun b : ℝ => mL a * mL b / (1 + (a - b) ^ 2)) :=
            (continuous_const.mul hmL_cont).div hden_c hden_ne
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add (ha_c.intervalIntegrable _ _) (hb_c.intervalIntegrable _ _)]
          apply intervalIntegral.integral_mono_on hM0 (h2_c.intervalIntegrable _ _)
            ((ha_c.add hb_c).intervalIntegrable _ _)
          intro b _
          have h1 : mL a * mL b ≤ (1 / 2) * (mL a) ^ 2 + (1 / 2) * (mL b) ^ 2 := by
            nlinarith [sq_nonneg (mL a - mL b)]
          have hden : 0 < 1 + (a - b) ^ 2 := by positivity
          have h2 := div_le_div_of_nonneg_right h1 hden.le
          rw [add_div] at h2
          exact h2.trans_eq (by dsimp only [Pi.add_apply]; ring)
        have hc1 : Continuous (fun a : ℝ => ∫ b in (0 : ℝ)..(M : ℝ), mL a * mL b / (1 + (a - b) ^ 2)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_mL2 0 (M : ℝ)
        have hc2 : Continuous (fun a : ℝ => ∫ b in (0 : ℝ)..(M : ℝ), (mL a) ^ 2 / (1 + (a - b) ^ 2)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_a 0 (M : ℝ)
        have hc3 : Continuous (fun a : ℝ => ∫ b in (0 : ℝ)..(M : ℝ), (mL b) ^ 2 / (1 + (a - b) ^ 2)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_b 0 (M : ℝ)
        have hc2_half : Continuous (fun a : ℝ => (1 / 2 : ℝ) * ∫ b in (0 : ℝ)..(M : ℝ), (mL a) ^ 2 / (1 + (a - b) ^ 2)) :=
          continuous_const.mul hc2
        have hc3_half : Continuous (fun a : ℝ => (1 / 2 : ℝ) * ∫ b in (0 : ℝ)..(M : ℝ), (mL b) ^ 2 / (1 + (a - b) ^ 2)) :=
          continuous_const.mul hc3
        have hc23 : Continuous (fun a : ℝ =>
            (1 / 2 : ℝ) * (∫ b in (0 : ℝ)..(M : ℝ), (mL a) ^ 2 / (1 + (a - b) ^ 2)) +
            (1 / 2 : ℝ) * (∫ b in (0 : ℝ)..(M : ℝ), (mL b) ^ 2 / (1 + (a - b) ^ 2))) :=
          hc2_half.add hc3_half
        have hmo := intervalIntegral.integral_mono_on hM0
          (hc1.intervalIntegrable (0 : ℝ) (M : ℝ) (μ := volume))
          (hc23.intervalIntegrable (0 : ℝ) (M : ℝ) (μ := volume)) hin
        rw [intervalIntegral.integral_add (hc2_half.intervalIntegrable (0 : ℝ) (M : ℝ) (μ := volume))
          (hc3_half.intervalIntegrable (0 : ℝ) (M : ℝ) (μ := volume)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmo
        exact hmo
      have hsymm :
          (∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ), (mL b) ^ 2 / (1 + (a - b) ^ 2)) =
          (∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ), (mL a) ^ 2 / (1 + (a - b) ^ 2)) := by
        have hint_b : Integrable (Function.uncurry fun a b : ℝ => (mL b) ^ 2 / (1 + (a - b) ^ 2))
            ((volume.restrict (Set.Ioc (0 : ℝ) (M : ℝ))).prod (volume.restrict (Set.Ioc (0 : ℝ) (M : ℝ)))) := by
          rw [Measure.prod_restrict]
          change IntegrableOn (Function.uncurry fun a b : ℝ => (mL b) ^ 2 / (1 + (a - b) ^ 2))
            (Set.Ioc (0 : ℝ) (M : ℝ) ×ˢ Set.Ioc (0 : ℝ) (M : ℝ)) volume
          exact hcont_b.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) |>.mono_set
            (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
        rw [b3_intervalIntegral_swap hM0 hM0 _ hint_b]
        apply intervalIntegral.integral_congr; intro b _
        apply intervalIntegral.integral_congr; intro a _
        congr 2; ring
      have hsingle :
          (∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ), (mL a) ^ 2 / (1 + (a - b) ^ 2)) ≤
            Real.pi * ∫ a in (0 : ℝ)..(M : ℝ), (mL a) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        have hc_lhs : Continuous (fun a : ℝ => ∫ b in (0 : ℝ)..(M : ℝ), (mL a) ^ 2 / (1 + (a - b) ^ 2)) :=
          intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcont_a 0 (M : ℝ)
        apply intervalIntegral.integral_mono_on hM0 (hc_lhs.intervalIntegrable _ _)
          (((hmL_cont.pow 2).const_mul Real.pi).intervalIntegrable _ _)
        intro a _
        have hpull : (∫ b in (0 : ℝ)..(M : ℝ), (mL a) ^ 2 / (1 + (a - b) ^ 2)) =
            (mL a) ^ 2 * ∫ b in (0 : ℝ)..(M : ℝ), (1 : ℝ) / (1 + (a - b) ^ 2) := by
          rw [← intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr; intro b _; ring
        rw [hpull, mul_comm Real.pi]
        exact mul_le_mul_of_nonneg_left (b3_inv_one_add_sq_interval_le a 0 (M : ℝ) hM0) (sq_nonneg _)
      have hmL_int : (∫ a in (0 : ℝ)..(M : ℝ), (mL a) ^ 2) ≤
          (3 * A) ^ 2 * ((1 + 2 / cK) ^ 2 / cK) * T * (LVal N) ^ 2 := by
        have heq_m : ∀ a : ℝ, (mL a) ^ 2 =
            ((3 * A * LVal N) ^ 2) * ((1 + a / T) ^ 2 * Real.exp (-2 * cK * (a / T))) := by
          intro a; dsimp [mL]
          have he : (Real.exp (-cK * a / T)) ^ 2 = Real.exp (-2 * cK * (a / T)) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
          calc
            (3 * A * (1 + a / T) * LVal N * Real.exp (-cK * a / T)) ^ 2
                = (3 * A * LVal N) ^ 2 * ((1 + a / T) ^ 2 * (Real.exp (-cK * a / T)) ^ 2) := by ring
            _ = _ := by rw [he]
        simp_rw [heq_m, intervalIntegral.integral_const_mul]
        have hch : (∫ a in (0 : ℝ)..(M : ℝ), (1 + a / T) ^ 2 * Real.exp (-2 * cK * (a / T))) =
            T * ∫ x in (0 : ℝ)..((M : ℝ) / T), (1 + x) ^ 2 * Real.exp (-2 * cK * x) := by
          have h := intervalIntegral.integral_comp_div
            (f := fun x : ℝ => (1 + x) ^ 2 * Real.exp (-2 * cK * x)) (a := 0) (b := (M : ℝ)) hT0.ne'
          simpa only [zero_div, smul_eq_mul] using h
        rw [hch]
        have hexp_ioi := b3_exp_poly_integral_Ioi hcK
        have hle_ioi : (∫ x in (0 : ℝ)..((M : ℝ) / T), (1 + x) ^ 2 * Real.exp (-2 * cK * x)) ≤
            ∫ x in Set.Ioi (0 : ℝ), (1 + x) ^ 2 * Real.exp (-2 * cK * x) := by
          rw [intervalIntegral.integral_of_le (by positivity)]
          exact setIntegral_mono_set hexp_ioi.1 (Eventually.of_forall fun _ => by positivity)
            (Eventually.of_forall fun x hx => hx.1)
        calc
          (3 * A * LVal N) ^ 2 * (T * ∫ x in (0 : ℝ)..((M : ℝ) / T), (1 + x) ^ 2 * Real.exp (-2 * cK * x))
              ≤ (3 * A * LVal N) ^ 2 * (T * ((1 + 2 / cK) ^ 2 / cK)) := by
                gcongr; exact hle_ioi.trans hexp_ioi.2
          _ = _ := by ring
      calc
        (∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ), mL a * mL b / (1 + (a - b) ^ 2))
            ≤ Real.pi * ∫ a in (0 : ℝ)..(M : ℝ), (mL a) ^ 2 := by linarith [hstep1, hsymm, hsingle]
        _ ≤ Real.pi * ((3 * A) ^ 2 * ((1 + 2 / cK) ^ 2 / cK) * T * (LVal N) ^ 2) :=
              mul_le_mul_of_nonneg_left hmL_int Real.pi_pos.le
        _ = _ := by ring
    -- Same-sign half on [U, 2U]: Lneg
    have h_same_pos : (∫ u in U..(2 * U), ‖Lneg u‖ ^ 2) ≤ C_same * T * (LVal N) ^ 2 := by
      refine (dyadic_u_to_t_bound hU0 hT (fun u => ‖Lneg u‖ ^ 2)
        (fun _ => sq_nonneg _) ((hLneg_cont.norm).pow 2).continuousOn).trans ?_
      let trunc : ℕ → ℝ → ℂ := fun M t =>
        (1 / (2 * Real.pi) : ℝ) • ∫ a in (0 : ℝ)..(M : ℝ), integrL (uOf U T t) (-a)
      have htrunc_bd : ∀ M : ℕ,
          (∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖trunc M t‖ ^ 2) ≤
            C_same * T * (LVal N) ^ 2 := by
        intro M
        have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        let K_ab : ℝ → ℝ → ℝ → ℂ := fun t a b =>
          ((wt t : ℝ) : ℂ) * (integrL (uOf U T t) (-a) * starRingEnd ℂ (integrL (uOf U T t) (-b)))
        let box : Set (ℝ × ℝ × ℝ) :=
          Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)) ×ˢ (Set.Icc (0 : ℝ) (M : ℝ) ×ˢ Set.Icc (0 : ℝ) (M : ℝ))
        have hK_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => K_ab p.1 p.2.1 p.2.2) box := by
          have hwt3 : ContinuousOn (fun p : ℝ × ℝ × ℝ => ((wt p.1 : ℝ) : ℂ)) box :=
            (Complex.continuous_ofReal.comp_continuousOn hwt_cont).comp continuousOn_fst (fun p hp => hp.1)
          have hu3 : ContinuousOn (fun p : ℝ × ℝ × ℝ => uOf U T p.1) box :=
            hU_of_cont.comp continuousOn_fst (fun p hp => hp.1)
          have h1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => integrL (uOf U T p.1) (-p.2.1)) box :=
            b3_integrL_comp_continuousOn χ hN0 hu3 (continuous_fst.comp continuous_snd).neg.continuousOn
          have h2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => starRingEnd ℂ (integrL (uOf U T p.1) (-p.2.2))) box :=
            Complex.continuous_conj.comp_continuousOn
              (b3_integrL_comp_continuousOn χ hN0 hu3 (continuous_snd.comp continuous_snd).neg.continuousOn)
          exact hwt3.mul (h1.mul h2)
        have hK_int_t : ∀ t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)),
            ((wt t : ℝ) : ℂ) * (trunc M t * starRingEnd ℂ (trunc M t)) =
              (((1 / (2 * Real.pi)) ^ 2 : ℝ) : ℂ) *
                ∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ), K_ab t a b := by
          intro t _
          dsimp only [trunc, K_ab]
          rw [Complex.real_smul, map_mul, Complex.conj_ofReal]
          have hconj_int : starRingEnd ℂ (∫ a in (0 : ℝ)..(M : ℝ), integrL (uOf U T t) (-a)) =
              ∫ b in (0 : ℝ)..(M : ℝ), starRingEnd ℂ (integrL (uOf U T t) (-b)) :=
            (Complex.conjLIE.toLinearIsometry.intervalIntegral_comp_comm (fun a => integrL (uOf U T t) (-a))).symm
          rw [hconj_int]
          have hprod_int :
              ((wt t : ℝ) : ℂ) *
                ((∫ a in (0 : ℝ)..(M : ℝ), integrL (uOf U T t) (-a)) *
                  (∫ b in (0 : ℝ)..(M : ℝ), starRingEnd ℂ (integrL (uOf U T t) (-b)))) =
              ∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ),
                ((wt t : ℝ) : ℂ) * (integrL (uOf U T t) (-a) * starRingEnd ℂ (integrL (uOf U T t) (-b))) := by
            simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
          rw [← hprod_int]; push_cast; ring
        have hLHS_nn : 0 ≤ ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖trunc M t‖ ^ 2 :=
          intervalIntegral.integral_nonneg hlo_le_hi (fun t ht => mul_nonneg (hwt_nn t ht) (sq_nonneg _))
        have hLHS_C : (∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖trunc M t‖ ^ 2) =
            (1 / (2 * Real.pi)) ^ 2 *
              ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                ∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ), K_ab t a b‖ := by
          have h1 : ((∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖trunc M t‖ ^ 2 : ℝ) : ℂ) =
              (((1 / (2 * Real.pi)) ^ 2 : ℝ) : ℂ) *
                ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                  ∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ), K_ab t a b := by
            rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
            apply intervalIntegral.integral_congr
            intro t ht
            dsimp only
            rw [Set.uIcc_of_le hlo_le_hi] at ht
            rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', hK_int_t t ht]
          have h2 := congrArg norm h1
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLHS_nn,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h2
          exact h2
        have hinner_bd : ∀ a ∈ Set.Icc (0 : ℝ) (M : ℝ), ∀ b ∈ Set.Icc (0 : ℝ) (M : ℝ),
            ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), K_ab t a b‖ ≤
              (2 * B0 ^ 2 * CK) * (mL a * mL b / (1 + (a - b) ^ 2)) := by
          intro a ha b hb
          have ha0 : 0 ≤ a := ha.1; have hb0 : 0 ≤ b := hb.1
          have hfactor_K : ∀ t : ℝ, K_ab t a b =
              ((Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + ((-a : ℝ) : ℂ) * I) *
                starRingEnd ℂ (Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I))) *
                (Complex.Gamma (((9 / 20 : ℝ) : ℂ) + ((-a : ℝ) : ℂ) * I) *
                starRingEnd ℂ (Complex.Gamma (((9 / 20 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I)))) *
              (((wt t : ℝ) : ℂ) *
                ((wLap N (uOf U T t)) ^ (-(((9 / 20 : ℝ) : ℂ) + ((-a : ℝ) : ℂ) * I)) *
                  starRingEnd ℂ ((wLap N (uOf U T t)) ^ (-(((9 / 20 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I))))) := by
            intro t; dsimp only [K_ab, integrL, GoldbachDensity.gammaKernel]; simp only [map_mul]; ring
          simp_rw [hfactor_K, intervalIntegral.integral_const_mul]
          have hpair := b3_same_sign_pair_pos (σ := 9 / 20) hN0 hU0 hTU hT ha0 hb0
          rw [show (1 - 2 * (9 / 20 : ℝ)) = 1 / 10 by norm_num] at hpair
          have hpair_norm : ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
              ((wt t : ℝ) : ℂ) * ((wLap N (uOf U T t)) ^ (-(((9 / 20 : ℝ) : ℂ) + ((-a : ℝ) : ℂ) * I)) *
                starRingEnd ℂ ((wLap N (uOf U T t)) ^ (-(((9 / 20 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I))))‖ ≤
              2 * Real.exp (Real.pi * (a + b) / 2) * (CK * Real.exp (-cK * (a + b) / T) / (1 + (a - b) ^ 2)) := by
            change ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
              ((kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) : ℝ) : ℂ) * _‖ ≤ _
            rw [hpair, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by positivity), Complex.norm_exp_ofReal_mul_I, mul_one]
            have hker := hKer (1 / 10) T a b (by norm_num) (by norm_num) hT ha0 hb0
            have h1 : (2 * Real.pi * U) ^ (1 / 10 : ℝ) * Real.exp (Real.pi * (a + b) / 2) ≤
                2 * Real.exp (Real.pi * (a + b) / 2) :=
              mul_le_mul_of_nonneg_right h2piU_10 (Real.exp_pos _).le
            exact mul_le_mul h1 hker (norm_nonneg _) (by positivity)
          have hgam1 : ‖Complex.Gamma (((9 / 20 : ℝ) : ℂ) + ((-a : ℝ) : ℂ) * I)‖ ≤ B0 * Real.exp (-Real.pi * a / 2) := by
            have h := gamma_nine_twentieths_decay (-a); rwa [abs_neg, abs_of_nonneg ha0] at h
          have hgam2 : ‖Complex.Gamma (((9 / 20 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I)‖ ≤ B0 * Real.exp (-Real.pi * b / 2) := by
            have h := gamma_nine_twentieths_decay (-b); rwa [abs_neg, abs_of_nonneg hb0] at h
          have hld1 : ‖Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + ((-a : ℝ) : ℂ) * I)‖ ≤ 3 * A * (1 + a / T) * LVal N := by
            have h1 := hbLeft (-a)
            have hlh : Goldbach.logHeight q (-a) = Real.log (2 * (q : ℝ) * (2 + a)) := by
              simp [Goldbach.logHeight, abs_neg, abs_of_nonneg ha0]
            rw [hlh] at h1
            exact h1.trans ((mul_le_mul_of_nonneg_left (b3_log_shift_bound hN hqN hT hTN ha0) hA.le).trans_eq (by ring))
          have hld2 : ‖Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I)‖ ≤ 3 * A * (1 + b / T) * LVal N := by
            have h1 := hbLeft (-b)
            have hlh : Goldbach.logHeight q (-b) = Real.log (2 * (q : ℝ) * (2 + b)) := by
              simp [Goldbach.logHeight, abs_neg, abs_of_nonneg hb0]
            rw [hlh] at h1
            exact h1.trans ((mul_le_mul_of_nonneg_left (b3_log_shift_bound hN hqN hT hTN hb0) hA.le).trans_eq (by ring))
          have hgam_cancel : (B0 * Real.exp (-Real.pi * a / 2)) * (B0 * Real.exp (-Real.pi * b / 2)) *
              Real.exp (Real.pi * (a + b) / 2) = B0 ^ 2 := by
            have he : Real.exp (-Real.pi * a / 2) * Real.exp (-Real.pi * b / 2) *
                Real.exp (Real.pi * (a + b) / 2) = 1 := by
              rw [← Real.exp_add, ← Real.exp_add]; convert Real.exp_zero using 2; ring
            calc
              (B0 * Real.exp (-Real.pi * a / 2)) * (B0 * Real.exp (-Real.pi * b / 2)) * Real.exp (Real.pi * (a + b) / 2)
                  = B0 ^ 2 * (Real.exp (-Real.pi * a / 2) * Real.exp (-Real.pi * b / 2) * Real.exp (Real.pi * (a + b) / 2)) := by ring
              _ = B0 ^ 2 * 1 := by rw [he]
              _ = B0 ^ 2 := mul_one _
          have hexp_split : Real.exp (-cK * (a + b) / T) = Real.exp (-cK * a / T) * Real.exp (-cK * b / T) := by
            rw [← Real.exp_add]; congr 1; ring
          simp only [norm_mul, Complex.norm_conj]
          calc
            ‖Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + ((-a : ℝ) : ℂ) * I)‖ *
                ‖Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I)‖ *
                (‖Complex.Gamma (((9 / 20 : ℝ) : ℂ) + ((-a : ℝ) : ℂ) * I)‖ *
                  ‖Complex.Gamma (((9 / 20 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I)‖) *
                ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                  ((wt t : ℝ) : ℂ) * ((wLap N (uOf U T t)) ^ (-(((9 / 20 : ℝ) : ℂ) + ((-a : ℝ) : ℂ) * I)) *
                    starRingEnd ℂ ((wLap N (uOf U T t)) ^ (-(((9 / 20 : ℝ) : ℂ) + ((-b : ℝ) : ℂ) * I))))‖
                ≤ ((3 * A * (1 + a / T) * LVal N) * (3 * A * (1 + b / T) * LVal N)) *
                    ((B0 * Real.exp (-Real.pi * a / 2)) * (B0 * Real.exp (-Real.pi * b / 2))) *
                    (2 * Real.exp (Real.pi * (a + b) / 2) * (CK * Real.exp (-cK * (a + b) / T) / (1 + (a - b) ^ 2))) := by
                  gcongr
            _ = ((3 * A * (1 + a / T) * LVal N) * (3 * A * (1 + b / T) * LVal N)) *
                  (2 * ((B0 * Real.exp (-Real.pi * a / 2)) * (B0 * Real.exp (-Real.pi * b / 2)) *
                    Real.exp (Real.pi * (a + b) / 2))) *
                  (CK * (Real.exp (-cK * a / T) * Real.exp (-cK * b / T)) / (1 + (a - b) ^ 2)) := by
                  rw [hexp_split]; ring
            _ = (2 * B0 ^ 2 * CK) * (mL a * mL b / (1 + (a - b) ^ 2)) := by
                  rw [hgam_cancel]; dsimp [mL]; ring
        have hnorm_double := b3_triple_fubini_norm_bound hlo_le_hi hM0 K_ab hK_cont
          (fun a b => (2 * B0 ^ 2 * CK) * (mL a * mL b / (1 + (a - b) ^ 2)))
          (hcont_mL2.const_mul _) hinner_bd
        simp_rw [intervalIntegral.integral_const_mul] at hnorm_double
        rw [hLHS_C]
        calc
          (1 / (2 * Real.pi)) ^ 2 * ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
              ∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ), K_ab t a b‖
              ≤ (1 / (2 * Real.pi)) ^ 2 * ((2 * B0 ^ 2 * CK) *
                  ∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ), mL a * mL b / (1 + (a - b) ^ 2)) :=
                mul_le_mul_of_nonneg_left hnorm_double (sq_nonneg _)
          _ ≤ (1 / (2 * Real.pi)) ^ 2 * ((2 * B0 ^ 2 * CK) *
                (Real.pi * (3 * A) ^ 2 * ((1 + 2 / cK) ^ 2 / cK) * T * (LVal N) ^ 2)) := by
                gcongr; exact hYoung_double M
          _ = C_same * T * (LVal N) ^ 2 := by dsimp [C_same]; ring
      have hdom_U := b3_integrL_local_dom χ hN0 hA hbLeft (by positivity : 0 ≤ 3 * U)
      let c_U : ℝ := N⁻¹ / (N⁻¹ + 2 * Real.pi * (3 * U))
      let T_U : ℝ := max 1 (1 / c_U)
      let B_unif : ℝ := (1 / (2 * Real.pi)) *
        ∫ τ : ℝ, (A * B0 * N ^ (9 / 20 : ℝ) * (Real.log (2 * (q : ℝ) * (2 + T_U)) + 2)) *
          Real.exp (-|τ| / (2 * T_U))
      have htrunc_norm : ∀ M : ℕ, ∀ t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)),
          ‖trunc M t‖ ≤ B_unif := by
        intro M t ht
        have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        dsimp only [trunc]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hM0 (f := fun a => integrL (uOf U T t) (-a))
        have h2 : (∫ a in (0 : ℝ)..(M : ℝ), ‖integrL (uOf U T t) (-a)‖) ≤
            ∫ a in (0 : ℝ)..(M : ℝ), (A * B0 * N ^ (9 / 20 : ℝ) * (Real.log (2 * (q : ℝ) * (2 + T_U)) + 2)) *
              Real.exp (-|a| / (2 * T_U)) := by
          apply intervalIntegral.integral_mono_on hM0
            (((hintegrL_cont.comp (continuous_const.prodMk continuous_neg)).norm).intervalIntegrable _ _)
            (hdom_U.2.intervalIntegrable)
          intro a _
          have h := hdom_U.1 (uOf U T t) (-a) (hU_of_mem t ht)
          rwa [abs_neg] at h
        refine (h1.trans h2).trans ?_
        rw [intervalIntegral.integral_of_le hM0]
        exact setIntegral_le_integral hdom_U.2 (Eventually.of_forall fun τ => by
          have hT_U1 : 1 ≤ T_U := le_max_left _ _
          have : 0 ≤ Real.log (2 * (q : ℝ) * (2 + T_U)) + 2 := by
            have := Real.log_nonneg (show 1 ≤ 2 * (q : ℝ) * (2 + T_U) by nlinarith); linarith
          positivity)
      have htrunc_tendsto : ∀ t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)),
          Tendsto (fun M : ℕ => wt t * ‖trunc M t‖ ^ 2) atTop (𝓝 (wt t * ‖Lneg (uOf U T t)‖ ^ 2)) := by
        intro t ht
        have hflip : Lneg (uOf U T t) = (1 / (2 * Real.pi) : ℝ) • ∫ a in Set.Ioi (0 : ℝ), integrL (uOf U T t) (-a) := by
          dsimp only [Lneg]
          rw [show (∫ τ in Set.Iic (0 : ℝ), integrL (uOf U T t) τ) =
              ∫ a in Set.Ioi (0 : ℝ), integrL (uOf U T t) (-a) by
            simpa only [neg_zero] using (integral_comp_neg_Ioi (0 : ℝ) (fun τ => integrL (uOf U T t) τ)).symm]
        have hint_a : IntegrableOn (fun a => integrL (uOf U T t) (-a)) (Set.Ioi 0) := by
          have hmeas_a : AEStronglyMeasurable (fun a : ℝ => integrL (uOf U T t) (-a)) volume :=
            (hintegrL_cont.comp ((continuous_const (y := uOf U T t)).prodMk continuous_neg)).aestronglyMeasurable
          have h := hdom_U.2.mono' hmeas_a (Eventually.of_forall fun a => by
            have hd := hdom_U.1 (uOf U T t) (-a) (hU_of_mem t ht)
            rwa [abs_neg] at hd)
          exact h.integrableOn
        have ht1 : Tendsto (fun M : ℕ => ∫ a in (0 : ℝ)..(M : ℝ), integrL (uOf U T t) (-a))
            atTop (𝓝 (∫ a in Set.Ioi (0 : ℝ), integrL (uOf U T t) (-a))) :=
          (intervalIntegral_tendsto_integral_Ioi 0 hint_a tendsto_id).comp tendsto_natCast_atTop_atTop
        have ht2 : Tendsto (fun M : ℕ => trunc M t) atTop (𝓝 (Lneg (uOf U T t))) := by
          rw [hflip]; exact ht1.const_smul (1 / (2 * Real.pi) : ℝ)
        exact tendsto_const_nhds.mul ((ht2.norm).pow 2)
      have hlim : Tendsto (fun M : ℕ => ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖trunc M t‖ ^ 2)
          atTop (𝓝 (∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖Lneg (uOf U T t)‖ ^ 2)) := by
        apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 6 * Real.pi * U * B_unif ^ 2)
        · refine Eventually.of_forall fun M => ?_
          have htc : ContinuousOn (fun t => trunc M t) (Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) := by
            dsimp only [trunc]
            have hneg_c : Continuous (Function.uncurry fun u a : ℝ => integrL u (-a)) := by
              rw [← continuousOn_univ]
              exact b3_integrL_comp_continuousOn χ hN0 continuous_fst.continuousOn continuous_snd.neg.continuousOn
            have hpc : Continuous (fun u : ℝ => ∫ a in (0 : ℝ)..(M : ℝ), integrL u (-a)) :=
              intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hneg_c 0 (M : ℝ)
            exact ((continuous_const (y := (1 / (2 * Real.pi) : ℝ))).smul hpc).comp_continuousOn hU_of_cont
          have hpc := hwt_cont.mul ((htc.norm).pow 2)
          exact (hpc.mono (by rw [Set.uIoc_of_le hlo_le_hi]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
        · refine Eventually.of_forall fun M => Eventually.of_forall fun t ht => ?_
          rw [Set.uIoc_of_le hlo_le_hi] at ht
          have ht' := Set.Ioc_subset_Icc_self ht
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hwt_nn t ht') (sq_nonneg _))]
          exact mul_le_mul (hwt_le t ht') (pow_le_pow_left₀ (norm_nonneg _) (htrunc_norm M t ht') 2)
            (sq_nonneg _) (by positivity)
        · exact intervalIntegrable_const
        · refine Eventually.of_forall fun t ht => ?_
          rw [Set.uIoc_of_le hlo_le_hi] at ht
          exact htrunc_tendsto t (Set.Ioc_subset_Icc_self ht)
      have heq_goal :
          (∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
            kappaBump t * ‖Lneg (uOf U T t)‖ ^ 2 * (2 * Real.pi * U * Real.exp t * hJac T t)) =
          ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖Lneg (uOf U T t)‖ ^ 2 := by
        apply intervalIntegral.integral_congr; intro t _; dsimp [wt]; ring
      rw [heq_goal]
      exact le_of_tendsto hlim (Eventually.of_forall htrunc_bd)
    -- Same-sign half on [-2U, -U]: Lpos
    have h_same_neg : (∫ u in (-(2 * U))..(-U), ‖Lpos u‖ ^ 2) ≤ C_same * T * (LVal N) ^ 2 := by
      have hflip : (∫ u in (-(2 * U))..(-U), ‖Lpos u‖ ^ 2) = ∫ u in U..(2 * U), ‖Lpos (-u)‖ ^ 2 :=
        (intervalIntegral.integral_comp_neg (f := fun u : ℝ => ‖Lpos u‖ ^ 2) (a := U) (b := 2 * U)).symm
      rw [hflip]
      refine (dyadic_u_to_t_bound hU0 hT (fun u => ‖Lpos (-u)‖ ^ 2)
        (fun _ => sq_nonneg _) (((hLpos_cont.comp continuous_neg).norm).pow 2).continuousOn).trans ?_
      let trunc : ℕ → ℝ → ℂ := fun M t =>
        (1 / (2 * Real.pi) : ℝ) • ∫ a in (0 : ℝ)..(M : ℝ), integrL (-(uOf U T t)) a
      have htrunc_bd : ∀ M : ℕ,
          (∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖trunc M t‖ ^ 2) ≤
            C_same * T * (LVal N) ^ 2 := by
        intro M
        have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        let K_ab : ℝ → ℝ → ℝ → ℂ := fun t a b =>
          ((wt t : ℝ) : ℂ) * (integrL (-(uOf U T t)) a * starRingEnd ℂ (integrL (-(uOf U T t)) b))
        let box : Set (ℝ × ℝ × ℝ) :=
          Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)) ×ˢ (Set.Icc (0 : ℝ) (M : ℝ) ×ˢ Set.Icc (0 : ℝ) (M : ℝ))
        have hK_cont : ContinuousOn (fun p : ℝ × ℝ × ℝ => K_ab p.1 p.2.1 p.2.2) box := by
          have hwt3 : ContinuousOn (fun p : ℝ × ℝ × ℝ => ((wt p.1 : ℝ) : ℂ)) box :=
            (Complex.continuous_ofReal.comp_continuousOn hwt_cont).comp continuousOn_fst (fun p hp => hp.1)
          have hu3 : ContinuousOn (fun p : ℝ × ℝ × ℝ => -(uOf U T p.1)) box :=
            hU_of_cont.neg.comp continuousOn_fst (fun p hp => hp.1)
          have h1 : ContinuousOn (fun p : ℝ × ℝ × ℝ => integrL (-(uOf U T p.1)) p.2.1) box :=
            b3_integrL_comp_continuousOn χ hN0 hu3 (continuous_fst.comp continuous_snd).continuousOn
          have h2 : ContinuousOn (fun p : ℝ × ℝ × ℝ => starRingEnd ℂ (integrL (-(uOf U T p.1)) p.2.2)) box :=
            Complex.continuous_conj.comp_continuousOn
              (b3_integrL_comp_continuousOn χ hN0 hu3 (continuous_snd.comp continuous_snd).continuousOn)
          exact hwt3.mul (h1.mul h2)
        have hK_int_t : ∀ t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)),
            ((wt t : ℝ) : ℂ) * (trunc M t * starRingEnd ℂ (trunc M t)) =
              (((1 / (2 * Real.pi)) ^ 2 : ℝ) : ℂ) *
                ∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ), K_ab t a b := by
          intro t _
          dsimp only [trunc, K_ab]
          rw [Complex.real_smul, map_mul, Complex.conj_ofReal]
          have hconj_int : starRingEnd ℂ (∫ a in (0 : ℝ)..(M : ℝ), integrL (-(uOf U T t)) a) =
              ∫ b in (0 : ℝ)..(M : ℝ), starRingEnd ℂ (integrL (-(uOf U T t)) b) :=
            (Complex.conjLIE.toLinearIsometry.intervalIntegral_comp_comm (fun a => integrL (-(uOf U T t)) a)).symm
          rw [hconj_int]
          have hprod_int :
              ((wt t : ℝ) : ℂ) *
                ((∫ a in (0 : ℝ)..(M : ℝ), integrL (-(uOf U T t)) a) *
                  (∫ b in (0 : ℝ)..(M : ℝ), starRingEnd ℂ (integrL (-(uOf U T t)) b))) =
              ∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ),
                ((wt t : ℝ) : ℂ) * (integrL (-(uOf U T t)) a * starRingEnd ℂ (integrL (-(uOf U T t)) b)) := by
            simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
          rw [← hprod_int]; push_cast; ring
        have hLHS_nn : 0 ≤ ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖trunc M t‖ ^ 2 :=
          intervalIntegral.integral_nonneg hlo_le_hi (fun t ht => mul_nonneg (hwt_nn t ht) (sq_nonneg _))
        have hLHS_C : (∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖trunc M t‖ ^ 2) =
            (1 / (2 * Real.pi)) ^ 2 *
              ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                ∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ), K_ab t a b‖ := by
          have h1 : ((∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖trunc M t‖ ^ 2 : ℝ) : ℂ) =
              (((1 / (2 * Real.pi)) ^ 2 : ℝ) : ℂ) *
                ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                  ∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ), K_ab t a b := by
            rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
            apply intervalIntegral.integral_congr
            intro t ht
            dsimp only
            rw [Set.uIcc_of_le hlo_le_hi] at ht
            rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', hK_int_t t ht]
          have h2 := congrArg norm h1
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hLHS_nn,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h2
          exact h2
        have hinner_bd : ∀ a ∈ Set.Icc (0 : ℝ) (M : ℝ), ∀ b ∈ Set.Icc (0 : ℝ) (M : ℝ),
            ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), K_ab t a b‖ ≤
              (2 * B0 ^ 2 * CK) * (mL a * mL b / (1 + (a - b) ^ 2)) := by
          intro a ha b hb
          have ha0 : 0 ≤ a := ha.1; have hb0 : 0 ≤ b := hb.1
          have hfactor_K : ∀ t : ℝ, K_ab t a b =
              ((Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (a : ℂ) * I) *
                starRingEnd ℂ (Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (b : ℂ) * I))) *
                (Complex.Gamma (((9 / 20 : ℝ) : ℂ) + (a : ℂ) * I) *
                starRingEnd ℂ (Complex.Gamma (((9 / 20 : ℝ) : ℂ) + (b : ℂ) * I)))) *
              (((wt t : ℝ) : ℂ) *
                ((wLap N (-(uOf U T t))) ^ (-(((9 / 20 : ℝ) : ℂ) + (a : ℂ) * I)) *
                  starRingEnd ℂ ((wLap N (-(uOf U T t))) ^ (-(((9 / 20 : ℝ) : ℂ) + (b : ℂ) * I))))) := by
            intro t; dsimp only [K_ab, integrL, GoldbachDensity.gammaKernel]; simp only [map_mul]; ring
          simp_rw [hfactor_K, intervalIntegral.integral_const_mul]
          have hpair := b3_same_sign_pair_neg (σ := 9 / 20) hN0 hU0 hTU hT ha0 hb0
          rw [show (1 - 2 * (9 / 20 : ℝ)) = 1 / 10 by norm_num] at hpair
          have hpair_norm : ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
              ((wt t : ℝ) : ℂ) * ((wLap N (-(uOf U T t))) ^ (-(((9 / 20 : ℝ) : ℂ) + (a : ℂ) * I)) *
                starRingEnd ℂ ((wLap N (-(uOf U T t))) ^ (-(((9 / 20 : ℝ) : ℂ) + (b : ℂ) * I))))‖ ≤
              2 * Real.exp (Real.pi * (a + b) / 2) * (CK * Real.exp (-cK * (a + b) / T) / (1 + (a - b) ^ 2)) := by
            change ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
              ((kappaBump t * (2 * Real.pi * U * Real.exp t * hJac T t) : ℝ) : ℂ) * _‖ ≤ _
            rw [hpair, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (by positivity), Complex.norm_exp_ofReal_mul_I, mul_one]
            have hker := hKer (1 / 10) T b a (by norm_num) (by norm_num) hT hb0 ha0
            rw [show b + a = a + b by ring, show (b - a) ^ 2 = (a - b) ^ 2 by ring] at hker
            have h1 : (2 * Real.pi * U) ^ (1 / 10 : ℝ) * Real.exp (Real.pi * (a + b) / 2) ≤
                2 * Real.exp (Real.pi * (a + b) / 2) :=
              mul_le_mul_of_nonneg_right h2piU_10 (Real.exp_pos _).le
            exact mul_le_mul h1 hker (norm_nonneg _) (by positivity)
          have hgam1 : ‖Complex.Gamma (((9 / 20 : ℝ) : ℂ) + (a : ℂ) * I)‖ ≤ B0 * Real.exp (-Real.pi * a / 2) := by
            have h := gamma_nine_twentieths_decay a; rwa [abs_of_nonneg ha0] at h
          have hgam2 : ‖Complex.Gamma (((9 / 20 : ℝ) : ℂ) + (b : ℂ) * I)‖ ≤ B0 * Real.exp (-Real.pi * b / 2) := by
            have h := gamma_nine_twentieths_decay b; rwa [abs_of_nonneg hb0] at h
          have hld1 : ‖Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (a : ℂ) * I)‖ ≤ 3 * A * (1 + a / T) * LVal N := by
            have h1 := hbLeft a
            have hlh : Goldbach.logHeight q a = Real.log (2 * (q : ℝ) * (2 + a)) := by
              simp [Goldbach.logHeight, abs_of_nonneg ha0]
            rw [hlh] at h1
            exact h1.trans ((mul_le_mul_of_nonneg_left (b3_log_shift_bound hN hqN hT hTN ha0) hA.le).trans_eq (by ring))
          have hld2 : ‖Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (b : ℂ) * I)‖ ≤ 3 * A * (1 + b / T) * LVal N := by
            have h1 := hbLeft b
            have hlh : Goldbach.logHeight q b = Real.log (2 * (q : ℝ) * (2 + b)) := by
              simp [Goldbach.logHeight, abs_of_nonneg hb0]
            rw [hlh] at h1
            exact h1.trans ((mul_le_mul_of_nonneg_left (b3_log_shift_bound hN hqN hT hTN hb0) hA.le).trans_eq (by ring))
          have hgam_cancel : (B0 * Real.exp (-Real.pi * a / 2)) * (B0 * Real.exp (-Real.pi * b / 2)) *
              Real.exp (Real.pi * (a + b) / 2) = B0 ^ 2 := by
            have he : Real.exp (-Real.pi * a / 2) * Real.exp (-Real.pi * b / 2) *
                Real.exp (Real.pi * (a + b) / 2) = 1 := by
              rw [← Real.exp_add, ← Real.exp_add]; convert Real.exp_zero using 2; ring
            calc
              (B0 * Real.exp (-Real.pi * a / 2)) * (B0 * Real.exp (-Real.pi * b / 2)) * Real.exp (Real.pi * (a + b) / 2)
                  = B0 ^ 2 * (Real.exp (-Real.pi * a / 2) * Real.exp (-Real.pi * b / 2) * Real.exp (Real.pi * (a + b) / 2)) := by ring
              _ = B0 ^ 2 * 1 := by rw [he]
              _ = B0 ^ 2 := mul_one _
          have hexp_split : Real.exp (-cK * (a + b) / T) = Real.exp (-cK * a / T) * Real.exp (-cK * b / T) := by
            rw [← Real.exp_add]; congr 1; ring
          simp only [norm_mul, Complex.norm_conj]
          calc
            ‖Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (a : ℂ) * I)‖ *
                ‖Goldbach.contourLog χ (((9 / 20 : ℝ) : ℂ) + (b : ℂ) * I)‖ *
                (‖Complex.Gamma (((9 / 20 : ℝ) : ℂ) + (a : ℂ) * I)‖ *
                  ‖Complex.Gamma (((9 / 20 : ℝ) : ℂ) + (b : ℂ) * I)‖) *
                ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
                  ((wt t : ℝ) : ℂ) * ((wLap N (-(uOf U T t))) ^ (-(((9 / 20 : ℝ) : ℂ) + (a : ℂ) * I)) *
                    starRingEnd ℂ ((wLap N (-(uOf U T t))) ^ (-(((9 / 20 : ℝ) : ℂ) + (b : ℂ) * I))))‖
                ≤ ((3 * A * (1 + a / T) * LVal N) * (3 * A * (1 + b / T) * LVal N)) *
                    ((B0 * Real.exp (-Real.pi * a / 2)) * (B0 * Real.exp (-Real.pi * b / 2))) *
                    (2 * Real.exp (Real.pi * (a + b) / 2) * (CK * Real.exp (-cK * (a + b) / T) / (1 + (a - b) ^ 2))) := by
                  gcongr
            _ = ((3 * A * (1 + a / T) * LVal N) * (3 * A * (1 + b / T) * LVal N)) *
                  (2 * ((B0 * Real.exp (-Real.pi * a / 2)) * (B0 * Real.exp (-Real.pi * b / 2)) *
                    Real.exp (Real.pi * (a + b) / 2))) *
                  (CK * (Real.exp (-cK * a / T) * Real.exp (-cK * b / T)) / (1 + (a - b) ^ 2)) := by
                  rw [hexp_split]; ring
            _ = (2 * B0 ^ 2 * CK) * (mL a * mL b / (1 + (a - b) ^ 2)) := by
                  rw [hgam_cancel]; dsimp [mL]; ring
        have hnorm_double := b3_triple_fubini_norm_bound hlo_le_hi hM0 K_ab hK_cont
          (fun a b => (2 * B0 ^ 2 * CK) * (mL a * mL b / (1 + (a - b) ^ 2)))
          (hcont_mL2.const_mul _) hinner_bd
        simp_rw [intervalIntegral.integral_const_mul] at hnorm_double
        rw [hLHS_C]
        calc
          (1 / (2 * Real.pi)) ^ 2 * ‖∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
              ∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ), K_ab t a b‖
              ≤ (1 / (2 * Real.pi)) ^ 2 * ((2 * B0 ^ 2 * CK) *
                  ∫ a in (0 : ℝ)..(M : ℝ), ∫ b in (0 : ℝ)..(M : ℝ), mL a * mL b / (1 + (a - b) ^ 2)) :=
                mul_le_mul_of_nonneg_left hnorm_double (sq_nonneg _)
          _ ≤ (1 / (2 * Real.pi)) ^ 2 * ((2 * B0 ^ 2 * CK) *
                (Real.pi * (3 * A) ^ 2 * ((1 + 2 / cK) ^ 2 / cK) * T * (LVal N) ^ 2)) := by
                gcongr; exact hYoung_double M
          _ = C_same * T * (LVal N) ^ 2 := by dsimp [C_same]; ring
      have hdom_U := b3_integrL_local_dom χ hN0 hA hbLeft (by positivity : 0 ≤ 3 * U)
      let c_U : ℝ := N⁻¹ / (N⁻¹ + 2 * Real.pi * (3 * U))
      let T_U : ℝ := max 1 (1 / c_U)
      let B_unif : ℝ := (1 / (2 * Real.pi)) *
        ∫ τ : ℝ, (A * B0 * N ^ (9 / 20 : ℝ) * (Real.log (2 * (q : ℝ) * (2 + T_U)) + 2)) *
          Real.exp (-|τ| / (2 * T_U))
      have htrunc_norm : ∀ M : ℕ, ∀ t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)),
          ‖trunc M t‖ ≤ B_unif := by
        intro M t ht
        have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        dsimp only [trunc]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hM0 (f := fun a => integrL (-(uOf U T t)) a)
        have h2 : (∫ a in (0 : ℝ)..(M : ℝ), ‖integrL (-(uOf U T t)) a‖) ≤
            ∫ a in (0 : ℝ)..(M : ℝ), (A * B0 * N ^ (9 / 20 : ℝ) * (Real.log (2 * (q : ℝ) * (2 + T_U)) + 2)) *
              Real.exp (-|a| / (2 * T_U)) := by
          apply intervalIntegral.integral_mono_on hM0
            (((hintegrL_cont.comp (continuous_const.prodMk continuous_id)).norm).intervalIntegrable _ _)
            (hdom_U.2.intervalIntegrable)
          intro a _
          exact hdom_U.1 (-(uOf U T t)) a (by rw [abs_neg]; exact hU_of_mem t ht)
        refine (h1.trans h2).trans ?_
        rw [intervalIntegral.integral_of_le hM0]
        exact setIntegral_le_integral hdom_U.2 (Eventually.of_forall fun τ => by
          have hT_U1 : 1 ≤ T_U := le_max_left _ _
          have : 0 ≤ Real.log (2 * (q : ℝ) * (2 + T_U)) + 2 := by
            have := Real.log_nonneg (show 1 ≤ 2 * (q : ℝ) * (2 + T_U) by nlinarith); linarith
          positivity)
      have htrunc_tendsto : ∀ t ∈ Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ)),
          Tendsto (fun M : ℕ => wt t * ‖trunc M t‖ ^ 2) atTop (𝓝 (wt t * ‖Lpos (-(uOf U T t))‖ ^ 2)) := by
        intro t ht
        have hint_a : IntegrableOn (fun a => integrL (-(uOf U T t)) a) (Set.Ioi 0) := by
          have hmeas_a : AEStronglyMeasurable (fun a : ℝ => integrL (-(uOf U T t)) a) volume :=
            (hintegrL_cont.comp ((continuous_const (y := -(uOf U T t))).prodMk continuous_id)).aestronglyMeasurable
          have h := hdom_U.2.mono' hmeas_a
            (Eventually.of_forall fun a => hdom_U.1 (-(uOf U T t)) a (by rw [abs_neg]; exact hU_of_mem t ht))
          exact h.integrableOn
        have ht1 : Tendsto (fun M : ℕ => ∫ a in (0 : ℝ)..(M : ℝ), integrL (-(uOf U T t)) a)
            atTop (𝓝 (∫ a in Set.Ioi (0 : ℝ), integrL (-(uOf U T t)) a)) :=
          (intervalIntegral_tendsto_integral_Ioi 0 hint_a tendsto_id).comp tendsto_natCast_atTop_atTop
        have ht2 : Tendsto (fun M : ℕ => trunc M t) atTop (𝓝 (Lpos (-(uOf U T t)))) :=
          ht1.const_smul (1 / (2 * Real.pi) : ℝ)
        exact tendsto_const_nhds.mul ((ht2.norm).pow 2)
      have hlim : Tendsto (fun M : ℕ => ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖trunc M t‖ ^ 2)
          atTop (𝓝 (∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖Lpos (-(uOf U T t))‖ ^ 2)) := by
        apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 6 * Real.pi * U * B_unif ^ 2)
        · refine Eventually.of_forall fun M => ?_
          have htc : ContinuousOn (fun t => trunc M t) (Set.Icc (Real.log (53 / 100 : ℝ)) (Real.log (3 : ℝ))) := by
            dsimp only [trunc]
            have hpc : Continuous (fun u : ℝ => ∫ a in (0 : ℝ)..(M : ℝ), integrL u a) :=
              intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hintegrL_cont 0 (M : ℝ)
            exact ((continuous_const (y := (1 / (2 * Real.pi) : ℝ))).smul hpc).comp_continuousOn hU_of_cont.neg
          have hpc := hwt_cont.mul ((htc.norm).pow 2)
          exact (hpc.mono (by rw [Set.uIoc_of_le hlo_le_hi]; exact Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_uIoc
        · refine Eventually.of_forall fun M => Eventually.of_forall fun t ht => ?_
          rw [Set.uIoc_of_le hlo_le_hi] at ht
          have ht' := Set.Ioc_subset_Icc_self ht
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hwt_nn t ht') (sq_nonneg _))]
          exact mul_le_mul (hwt_le t ht') (pow_le_pow_left₀ (norm_nonneg _) (htrunc_norm M t ht') 2)
            (sq_nonneg _) (by positivity)
        · exact intervalIntegrable_const
        · refine Eventually.of_forall fun t ht => ?_
          rw [Set.uIoc_of_le hlo_le_hi] at ht
          exact htrunc_tendsto t (Set.Ioc_subset_Icc_self ht)
      have heq_goal :
          (∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)),
            kappaBump t * ‖Lpos (-(uOf U T t))‖ ^ 2 * (2 * Real.pi * U * Real.exp t * hJac T t)) =
          ∫ t in (Real.log (53 / 100 : ℝ))..(Real.log (3 : ℝ)), wt t * ‖Lpos (-(uOf U T t))‖ ^ 2 := by
        apply intervalIntegral.integral_congr; intro t _; dsimp [wt]; ring
      rw [heq_goal]
      exact le_of_tendsto hlim (Eventually.of_forall htrunc_bd)
    -- Combine positive and negative dyadic bands
    have hLp2 : Continuous (fun u : ℝ => 2 * ‖Lpos u‖ ^ 2) :=
      continuous_const.mul ((hLpos_cont.norm).pow 2)
    have hLn2 : Continuous (fun u : ℝ => 2 * ‖Lneg u‖ ^ 2) :=
      continuous_const.mul ((hLneg_cont.norm).pow 2)
    have hband_pos : (∫ u in U..(2 * U), ‖LChar χ (wLap N u)‖ ^ 2) ≤
        2 * (C_opp ^ 2 + C_same) * T * (LVal N) ^ 2 := by
      have hle : (∫ u in U..(2 * U), ‖LChar χ (wLap N u)‖ ^ 2) ≤
          ∫ u in U..(2 * U), (2 * ‖Lpos u‖ ^ 2 + 2 * ‖Lneg u‖ ^ 2) := by
        apply intervalIntegral.integral_mono_on (by linarith) (hL_cont.intervalIntegrable U (2 * U) (μ := volume))
          ((hLp2.add hLn2).intervalIntegrable U (2 * U) (μ := volume))
        intro u _; rw [hL_split u]; exact b3_two_sq_add _ _
      rw [intervalIntegral.integral_add (hLp2.intervalIntegrable U (2 * U) (μ := volume))
        (hLn2.intervalIntegrable U (2 * U) (μ := volume)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
      linarith [h_opp_pos, h_same_pos]
    have hband_neg : (∫ u in (-(2 * U))..(-U), ‖LChar χ (wLap N u)‖ ^ 2) ≤
        2 * (C_opp ^ 2 + C_same) * T * (LVal N) ^ 2 := by
      have hle : (∫ u in (-(2 * U))..(-U), ‖LChar χ (wLap N u)‖ ^ 2) ≤
          ∫ u in (-(2 * U))..(-U), (2 * ‖Lpos u‖ ^ 2 + 2 * ‖Lneg u‖ ^ 2) := by
        apply intervalIntegral.integral_mono_on (by linarith) (hL_cont.intervalIntegrable (-(2 * U)) (-U) (μ := volume))
          ((hLp2.add hLn2).intervalIntegrable (-(2 * U)) (-U) (μ := volume))
        intro u _; rw [hL_split u]; exact b3_two_sq_add _ _
      rw [intervalIntegral.integral_add (hLp2.intervalIntegrable (-(2 * U)) (-U) (μ := volume))
        (hLn2.intervalIntegrable (-(2 * U)) (-U) (μ := volume)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
      linarith [h_opp_neg, h_same_neg]
    have hC0 : 4 * C_opp ^ 2 + 4 * C_same ≤ C0 := le_trans (le_max_right _ _) (by dsimp [C0]; linarith)
    have hTL : 0 ≤ T * (LVal N) ^ 2 := by positivity
    have hC0_mul : (4 * C_opp ^ 2 + 4 * C_same) * (T * (LVal N) ^ 2) ≤ C0 * (T * (LVal N) ^ 2) :=
      mul_le_mul_of_nonneg_right hC0 hTL
    change (∫ u in U..(2 * U), ‖LChar χ (wLap N u)‖ ^ 2) +
        (∫ u in (-(2 * U))..(-U), ‖LChar χ (wLap N u)‖ ^ 2) ≤ C0 * T * (LVal N) ^ 2
    linarith [hband_pos, hband_neg, hC0_mul]

/-! ### Exact Parseval mod q and Lemma 5 (`lemma5_rational_grid_variance`) -/


end KCDevAdd
