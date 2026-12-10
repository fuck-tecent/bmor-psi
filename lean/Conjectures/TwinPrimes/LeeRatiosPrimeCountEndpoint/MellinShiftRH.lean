import Mathlib
import Main
import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import Conjectures.TwinPrimes.LeeRatiosPrimeCountEndpoint.PolyMellin

open Complex Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

namespace LeeRatiosPrimeCountEndpoint

/-! ### Mellin contour shift under RH (`P_x = Q_x + R_x`) and pole/mixed estimates -/

/-- Under the Riemann Hypothesis from `Main`, every zero of `riemannZeta` in the critical strip
lies on `Re ρ = 1/2`. -/
lemma rh_critical_line {ρ : ℂ} (h0 : 0 < ρ.re) (h1 : ρ.re < 1) (hz : riemannZeta ρ = 0) :
    ρ.re = 1 / 2 := by
  have hnontriv : ¬∃ n : ℕ, ρ = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have hre : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hne1 : ρ ≠ 1 := by
    intro h; rw [h, Complex.one_re] at h1; exact lt_irrefl _ h1
  exact riemannHypothesis ρ hz hnontriv hne1

/-- Under RH, `riemannZeta` has no zeros in `Re s > 1/2` (away from `s = 1`). -/
lemma riemannZeta_ne_zero_of_half_lt_re {s : ℂ} (hre : 1 / 2 < s.re) (_hne : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  intro hz
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  · push Not at h1
    have hhalf := rh_critical_line (by linarith) h1 hz
    linarith

/-- Explicit constant for the `logDeriv riemannZeta` bound on `9/16 ≤ Re s ≤ 2` away from `s = 1`. -/
def C_LD : ℝ :=
  11 * (1440 + (1440 * Real.log 48 + 16) / Real.log (47 / 46)) + (16 / 7) / Real.log 2

lemma C_LD_pos : 0 < C_LD := by
  unfold C_LD
  have h1 : 0 < Real.log (47 / 46 : ℝ) := Real.log_pos (by norm_num)
  have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h3 : 0 ≤ Real.log (48 : ℝ) := Real.log_nonneg (by norm_num)
  positivity

/-- Uniform bound for `‖logDeriv riemannZeta s‖` on `9/16 ≤ Re s ≤ 2` with `7/16 ≤ ‖s - 1‖`. -/
lemma norm_logDeriv_riemannZeta_strip_of_dist {s : ℂ} (h0 : 9 / 16 ≤ s.re) (h1 : s.re ≤ 2)
    (hd : 7 / 16 ≤ ‖s - 1‖) :
    ‖logDeriv riemannZeta s‖ ≤ C_LD * Real.log (2 + |s.im|) := by
  have hsne : s ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hd; norm_num at hd
  have hsep : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → (1 / 16 : ℝ) ≤ ‖s - ρ‖ := by
    intro ρ hρ0 hρ1 hρz
    have hhalf := rh_critical_line hρ0 hρ1 hρz
    have hre := Complex.abs_re_le_norm (s - ρ)
    rw [Complex.sub_re, hhalf, abs_of_pos (by linarith)] at hre
    linarith
  have hmain := GoldbachDensityProgression.zeta_logDeriv_of_zero_separation s (by linarith) h1 hsne
    (by norm_num : (0 : ℝ) < 1 / 16) hsep
  have hinv : ‖s - 1‖⁻¹ ≤ 16 / 7 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 16) hd
    norm_num at this
    exact this
  have hlog2 : Real.log 2 ≤ Real.log (2 + |s.im|) :=
    Real.log_le_log (by norm_num) (le_add_of_nonneg_right (abs_nonneg _))
  have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hterm2 : ‖s - 1‖⁻¹ ≤ ((16 / 7) / Real.log 2) * Real.log (2 + |s.im|) := by
    calc ‖s - 1‖⁻¹ ≤ 16 / 7 := hinv
      _ = ((16 / 7) / Real.log 2) * Real.log 2 := by field_simp [hlog2_pos.ne']
      _ ≤ ((16 / 7) / Real.log 2) * Real.log (2 + |s.im|) :=
        mul_le_mul_of_nonneg_left hlog2 (by positivity)
  have h16 : (1 : ℝ) / (1 / 16) = 16 := by norm_num
  rw [h16] at hmain
  unfold C_LD
  linarith

lemma norm_logDeriv_riemannZeta_re_eq_nine_sixteenths {s : ℂ} (hs : s.re = 9 / 16) :
    ‖logDeriv riemannZeta s‖ ≤ C_LD * Real.log (2 + |s.im|) := by
  refine norm_logDeriv_riemannZeta_strip_of_dist (by linarith) (by linarith) ?_
  have h := Complex.abs_re_le_norm (s - 1)
  rw [Complex.sub_re, Complex.one_re, hs] at h
  norm_num at h
  exact h

lemma norm_logDeriv_riemannZeta_horizontal {s : ℂ} (h0 : 9 / 16 ≤ s.re) (h1 : s.re ≤ 2)
    (him : 1 ≤ |s.im|) :
    ‖logDeriv riemannZeta s‖ ≤ C_LD * Real.log (2 + |s.im|) := by
  refine norm_logDeriv_riemannZeta_strip_of_dist h0 h1 ?_
  have h := Complex.abs_im_le_norm (s - 1)
  rw [Complex.sub_im, Complex.one_im, sub_zero] at h
  linarith

lemma norm_logDeriv_riemannZeta_re_eq_two {s : ℂ} (hs : s.re = 2) :
    ‖logDeriv riemannZeta s‖ ≤ C_LD * Real.log (2 + |s.im|) := by
  refine norm_logDeriv_riemannZeta_strip_of_dist (by linarith) (by linarith) ?_
  have h := Complex.abs_re_le_norm (s - 1)
  rw [Complex.sub_re, Complex.one_re, hs] at h
  norm_num at h
  linarith

lemma analyticAt_logDeriv_riemannZeta {s : ℂ} (hre : 1 / 2 < s.re) (hne : s ≠ 1) :
    AnalyticAt ℂ (logDeriv riemannZeta) s := by
  have han : AnalyticOnNhd ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
    (show DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) from fun w hw =>
      (differentiableAt_riemannZeta hw).differentiableWithinAt).analyticOnNhd isOpen_compl_singleton
  have hζ : AnalyticAt ℂ riemannZeta s := han s hne
  have hnz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_half_lt_re hre hne
  have heq : logDeriv riemannZeta = fun z => deriv riemannZeta z / riemannZeta z := by
    ext z; exact logDeriv_apply riemannZeta z
  rw [heq]
  exact hζ.deriv.div hζ hnz

lemma neg_logDeriv_riemannZeta_eq_LSeries {s : ℂ} (hs : 1 < s.re) :
    -logDeriv riemannZeta s = LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
  have h1 := DirichletCharacter.LSeries_twist_vonMangoldt_eq (1 : DirichletCharacter ℂ 1) hs
  have h2 := DirichletCharacter.deriv_LFunction_eq_deriv_LSeries (1 : DirichletCharacter ℂ 1) hs
  have h3 := DirichletCharacter.LFunction_eq_LSeries (1 : DirichletCharacter ℂ 1) hs
  have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) = riemannZeta :=
    DirichletCharacter.LFunction_modOne_eq
  rw [hL] at h2 h3
  have htwist : ((fun n : ℕ => (1 : DirichletCharacter ℂ 1) (n : ZMod 1)) *
        fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) =
      fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ) := by
    funext n
    have hu : IsUnit (n : ZMod 1) := isUnit_of_subsingleton _
    simp [Pi.mul_apply]
  rw [htwist] at h1
  rw [logDeriv_apply, h2, h3, ← neg_div, ← h1]

/-! #### Definitions of `Qfun` and `Rfun` -/

/-- Shifted vertical contour integral `Q_x(t)` on `Re s = 1/16`. -/
def Qfun (M : ℕ) (lam x t : ℝ) : ℂ :=
  -(1 / (2 * Real.pi : ℂ)) *
    ∫ τ : ℝ, logDeriv riemannZeta ((9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I) *
      (x : ℂ) ^ ((1 / 16 : ℂ) + (τ : ℂ) * I) * mellinW M lam ((1 / 16 : ℂ) + (τ : ℂ) * I)

/-- Pole residue `R_x(t) = x^{1/2 - it} ℳW(1/2 - it)` at `s = 1/2 - it`. -/
def Rfun (M : ℕ) (lam x t : ℝ) : ℂ :=
  (x : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I) * mellinW M lam ((1 / 2 : ℂ) - (t : ℂ) * I)

/-! #### Elementary logarithmic and decay helpers -/

lemma log_two_add_abs_add_le (a b : ℝ) :
    Real.log (2 + |a + b|) ≤ (2 / Real.log 2) * Real.log (2 + |a|) * Real.log (2 + |b|) := by
  have ha : Real.log 2 ≤ Real.log (2 + |a|) :=
    Real.log_le_log (by norm_num) (le_add_of_nonneg_right (abs_nonneg a))
  have hb : Real.log 2 ≤ Real.log (2 + |b|) :=
    Real.log_le_log (by norm_num) (le_add_of_nonneg_right (abs_nonneg b))
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hprod : 2 + |a + b| ≤ (2 + |a|) * (2 + |b|) := by
    have htri : |a + b| ≤ |a| + |b| := abs_add_le a b
    nlinarith [abs_nonneg a, abs_nonneg b]
  have hlog : Real.log (2 + |a + b|) ≤ Real.log (2 + |a|) + Real.log (2 + |b|) := by
    calc Real.log (2 + |a + b|) ≤ Real.log ((2 + |a|) * (2 + |b|)) :=
          Real.log_le_log (by positivity) hprod
      _ = Real.log (2 + |a|) + Real.log (2 + |b|) :=
          Real.log_mul (by positivity) (by positivity)
  have h1 : Real.log (2 + |a|) ≤ (1 / Real.log 2) * Real.log (2 + |a|) * Real.log (2 + |b|) := by
    calc Real.log (2 + |a|) = (1 / Real.log 2) * Real.log (2 + |a|) * Real.log 2 := by
          field_simp [hl2.ne']
      _ ≤ (1 / Real.log 2) * Real.log (2 + |a|) * Real.log (2 + |b|) := by
          apply mul_le_mul_of_nonneg_left hb
          exact mul_nonneg (by positivity) (hl2.le.trans ha)
  have h2 : Real.log (2 + |b|) ≤ (1 / Real.log 2) * Real.log (2 + |a|) * Real.log (2 + |b|) := by
    calc Real.log (2 + |b|) = (1 / Real.log 2) * Real.log 2 * Real.log (2 + |b|) := by
          field_simp [hl2.ne']
      _ ≤ (1 / Real.log 2) * Real.log (2 + |a|) * Real.log (2 + |b|) := by
          refine mul_le_mul_of_nonneg_right ?_ (hl2.le.trans hb)
          exact mul_le_mul_of_nonneg_left ha (by positivity)
  have hsum : (1 / Real.log 2) * Real.log (2 + |a|) * Real.log (2 + |b|) +
      (1 / Real.log 2) * Real.log (2 + |a|) * Real.log (2 + |b|) =
      (2 / Real.log 2) * Real.log (2 + |a|) * Real.log (2 + |b|) := by ring
  linarith

lemma log_two_add_le_one_add {u : ℝ} (hu : 0 ≤ u) : Real.log (2 + u) ≤ 1 + u := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 2 + u)
  linarith

lemma one_add_abs_div_pow_le {M : ℕ} (hM : 3 ≤ M) (τ : ℝ) :
    (1 + |τ|) / (1 + |τ|) ^ M ≤ 2 * (1 + τ ^ 2)⁻¹ := by
  have hpos : (0 : ℝ) < 1 + |τ| := by positivity
  have hge1 : (1 : ℝ) ≤ 1 + |τ| := le_add_of_nonneg_right (abs_nonneg τ)
  have hpow : (1 + |τ|) ^ 3 ≤ (1 + |τ|) ^ M := pow_le_pow_right₀ hge1 hM
  have hsq : 1 + τ ^ 2 ≤ 2 * (1 + |τ|) ^ 2 := by
    rw [← sq_abs τ]; nlinarith [abs_nonneg τ]
  rw [div_le_iff₀ (pow_pos hpos M)]
  have h2 : (1 + |τ|) * (1 + τ ^ 2) ≤ 2 * (1 + |τ|) ^ M := by
    calc (1 + |τ|) * (1 + τ ^ 2) ≤ (1 + |τ|) * (2 * (1 + |τ|) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hpos.le
      _ = 2 * (1 + |τ|) ^ 3 := by ring
      _ ≤ 2 * (1 + |τ|) ^ M := by linarith
  calc 1 + |τ| = (1 + |τ|) * (1 + τ ^ 2) * (1 + τ ^ 2)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    _ ≤ (2 * (1 + |τ|) ^ M) * (1 + τ ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 * (1 + τ ^ 2)⁻¹ * (1 + |τ|) ^ M := by ring

lemma integrable_inv_one_add_abs_pow {M : ℕ} (hM : 2 ≤ M) :
    Integrable (fun τ : ℝ => (1 + |τ|)⁻¹ ^ M) volume := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono'
    (((continuous_const.add continuous_abs).inv₀
      (fun τ => (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg τ)).ne')).pow M).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_pow]
  have hge1 : (1 : ℝ) ≤ 1 + |τ| := le_add_of_nonneg_right (abs_nonneg τ)
  have h2 : (1 + |τ|) ^ 2 ≤ (1 + |τ|) ^ M := pow_le_pow_right₀ hge1 hM
  have hsq : 1 + τ ^ 2 ≤ 2 * (1 + |τ|) ^ 2 := by rw [← sq_abs τ]; nlinarith [abs_nonneg τ]
  rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
  calc (1 : ℝ) = (1 + τ ^ 2) * (1 + τ ^ 2)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
    _ ≤ (2 * (1 + |τ|) ^ M) * (1 + τ ^ 2)⁻¹ := by
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2 * (1 + τ ^ 2)⁻¹ * (1 + |τ|) ^ M := by ring

/-! #### Right-line Dirichlet expansion for `Pfun` -/

lemma Pfun_eq_right_integral {M : ℕ} (hM : 3 ≤ M) {lam x : ℝ} (hlam : 1 < lam) (hx : 0 < x) (t : ℝ) :
    Pfun M lam x t = (1 / (2 * Real.pi : ℂ)) *
      ∫ τ : ℝ, (-logDeriv riemannZeta ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I)) *
        (x : ℂ) ^ ((3 / 2 : ℂ) + (τ : ℂ) * I) * mellinW M lam ((3 / 2 : ℂ) + (τ : ℂ) * I) := by
  have hM1 : 1 ≤ M := by omega
  have hM2 : 2 ≤ M := by omega
  let a : ℕ → ℂ := fun n => (ArithmeticFunction.vonMangoldt n : ℂ)
  let G (τ : ℝ) : ℂ := (x : ℂ) ^ ((3 / 2 : ℂ) + (τ : ℂ) * I) * mellinW M lam ((3 / 2 : ℂ) + (τ : ℂ) * I)
  let F (n : ℕ) (τ : ℝ) : ℂ :=
    LSeries.term a ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I) n * G τ
  obtain ⟨C_M, hCM, hbdM⟩ := norm_mellinW_le M hlam (3 / 2) (3 / 2)
  have hG_norm (τ : ℝ) : ‖G τ‖ ≤ x ^ (3 / 2 : ℝ) * C_M * (1 + |τ|)⁻¹ ^ M := by
    dsimp only [G]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have hre : ((3 / 2 : ℂ) + (τ : ℂ) * I).re = 3 / 2 := by simp
    have him : ((3 / 2 : ℂ) + (τ : ℂ) * I).im = τ := by simp
    rw [hre]
    have hm := hbdM ((3 / 2 : ℂ) + (τ : ℂ) * I) (by simp [hre]) (by simp [hre])
    rw [him] at hm
    have hm' : ‖mellinW M lam ((3 / 2 : ℂ) + (τ : ℂ) * I)‖ ≤ C_M * (1 + |τ|)⁻¹ ^ M := by
      rw [inv_pow, ← div_eq_mul_inv]; exact hm
    calc x ^ (3 / 2 : ℝ) * ‖mellinW M lam ((3 / 2 : ℂ) + (τ : ℂ) * I)‖
        ≤ x ^ (3 / 2 : ℝ) * (C_M * (1 + |τ|)⁻¹ ^ M) :=
          mul_le_mul_of_nonneg_left hm' (by positivity)
      _ = x ^ (3 / 2 : ℝ) * C_M * (1 + |τ|)⁻¹ ^ M := by ring
  have hG_cont : Continuous G := by
    have h1 : Continuous (fun τ : ℝ => (x : ℂ) ^ ((3 / 2 : ℂ) + (τ : ℂ) * I)) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    have h2 : Continuous (fun τ : ℝ => mellinW M lam ((3 / 2 : ℂ) + (τ : ℂ) * I)) :=
      (differentiable_mellinW hM1 hlam).continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    exact h1.mul h2
  have hG_int : Integrable (fun τ : ℝ => ‖G τ‖) volume := by
    refine ((integrable_inv_one_add_abs_pow hM2).const_mul (x ^ (3 / 2 : ℝ) * C_M)).mono'
      hG_cont.norm.aestronglyMeasurable (Filter.Eventually.of_forall fun τ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    calc ‖G τ‖ ≤ x ^ (3 / 2 : ℝ) * C_M * (1 + |τ|)⁻¹ ^ M := hG_norm τ
      _ = x ^ (3 / 2 : ℝ) * C_M * (1 + |τ|)⁻¹ ^ M := rfl
  have hF_norm (n : ℕ) (τ : ℝ) : ‖F n τ‖ = ‖LSeries.term a 2 n‖ * ‖G τ‖ := by
    dsimp only [F]
    rw [norm_mul]
    have ht_eq : ‖LSeries.term a ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I) n‖ = ‖LSeries.term a 2 n‖ := by
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        simp only [LSeries.term, hn, ↓reduceIte, norm_div, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hn0]
        have hre1 : ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I).re = 2 := by simp
        have hre2 : (2 : ℂ).re = 2 := by simp
        rw [hre1, hre2]
    rw [ht_eq]
  have hF_int (n : ℕ) : Integrable (F n) volume := by
    have hmeas : AEStronglyMeasurable (F n) volume := by
      dsimp only [F]
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]; exact aestronglyMeasurable_const
      · have hcont : Continuous (fun τ : ℝ => LSeries.term a ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I) n) := by
          have heq : (fun τ : ℝ => LSeries.term a ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I) n) =
              fun τ : ℝ => a n / (n : ℂ) ^ ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I) := by
            ext τ; simp [LSeries.term, hn]
          rw [heq]
          refine continuous_const.div ?_ (fun τ => Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn)))
          exact (continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const)).const_cpow
            (Or.inl (Nat.cast_ne_zero.mpr hn))
        exact (hcont.mul hG_cont).aestronglyMeasurable
    refine (hG_int.const_mul ‖LSeries.term a 2 n‖).mono' hmeas (Filter.Eventually.of_forall fun τ => ?_)
    rw [hF_norm n τ]
  have hF_sum : Summable (fun n : ℕ => ∫ τ : ℝ, ‖F n τ‖) := by
    have heq : (fun n : ℕ => ∫ τ : ℝ, ‖F n τ‖) = fun n => ‖LSeries.term a 2 n‖ * (∫ τ : ℝ, ‖G τ‖) := by
      ext n; simp_rw [hF_norm n, integral_const_mul]
    rw [heq]
    exact (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := 2) (by norm_num)).norm.mul_right _
  have hswap := (MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum).mul_left
    (1 / (2 * Real.pi : ℂ))
  have hpointwise (τ : ℝ) : (∑' n : ℕ, F n τ) =
      (-logDeriv riemannZeta ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I)) * G τ := by
    dsimp only [F]
    rw [tsum_mul_right]
    congr 1
    exact (neg_logDeriv_riemannZeta_eq_LSeries (by simp)).symm
  have hterm_eval (n : ℕ) : (1 / (2 * Real.pi : ℂ)) * ∫ τ : ℝ, F n τ =
      if n = 0 then 0 else ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I) * (polyW M lam ((n : ℝ) / x) : ℂ) := by
    by_cases hn : n = 0
    · subst hn; simp [F, LSeries.term]
    · simp only [hn, ↓reduceIte]
      have hn0 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn0.ne'
      have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
      have hfactor : (fun τ : ℝ => F n τ) = fun τ : ℝ =>
          (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I)) *
            (mellinW M lam ((3 / 2 : ℂ) + (τ : ℂ) * I) *
              (((n : ℝ) / x : ℝ) : ℂ) ^ (-((3 / 2 : ℂ) + (τ : ℂ) * I))) := by
        ext τ
        dsimp only [F, G, a]
        rw [LSeries.term_of_ne_zero hn]
        have hdiv_pow : (((n : ℝ) / x : ℝ) : ℂ) ^ (-((3 / 2 : ℂ) + (τ : ℂ) * I)) =
            (n : ℂ) ^ (-((3 / 2 : ℂ) + (τ : ℂ) * I)) * (x : ℂ) ^ ((3 / 2 : ℂ) + (τ : ℂ) * I) := by
          have hnx0 : 0 < (n : ℝ) / x := div_pos hn0 hx
          have hnxC : (((n : ℝ) / x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnx0.ne'
          rw [Complex.cpow_def_of_ne_zero hnxC, Complex.cpow_def_of_ne_zero hnC,
            Complex.cpow_def_of_ne_zero hxC, ← Complex.exp_add, ← Complex.ofReal_log hnx0.le,
            ← Complex.ofReal_natCast, ← Complex.ofReal_log hn0.le, ← Complex.ofReal_log hx.le,
            Real.log_div hn0.ne' hx.ne']
          congr 1; push_cast; ring
        have hadd_pow : (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I) *
            (n : ℂ) ^ (-((3 / 2 : ℂ) + (τ : ℂ) * I)) =
            ((n : ℂ) ^ ((2 : ℂ) + ((t + τ : ℝ) : ℂ) * I))⁻¹ := by
          rw [← Complex.cpow_add _ _ hnC, ← Complex.cpow_neg]
          congr 1; push_cast; ring
        rw [hdiv_pow, div_eq_mul_inv, ← hadd_pow]
        ring
      have hinv := mellinW_inversion hM2 hlam (3 / 2) (div_pos hn0 hx)
      have h32 : ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) := by push_cast; rfl
      simp only [h32] at hinv
      rw [hfactor, integral_const_mul, mul_left_comm, hinv]
  have hsum_eq : (∑' n : ℕ, if n = 0 then (0 : ℂ) else
      ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
        (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * I) * (polyW M lam ((n : ℝ) / x) : ℂ)) =
      Pfun M lam x t := by
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊lam * x⌋₊)]
    · unfold Pfun
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
      simp [hn1]
    · intro n hn
      by_cases h0 : n = 0
      · simp [h0]
      · simp only [h0, ↓reduceIte]
        rw [Finset.mem_Icc, not_and_or] at hn
        have hgt : lam * x < (n : ℝ) := by
          rcases hn with h1 | h2
          · exfalso; omega
          · exact Nat.lt_of_floor_lt (not_le.mp h2)
        have hW0 : polyW M lam ((n : ℝ) / x) = 0 :=
          polyW_eq_zero_of_ge_lam hM1 ((le_div_iff₀ hx).mpr hgt.le)
        simp [hW0]
  have hrhs := hswap.tsum_eq
  simp_rw [hterm_eval] at hrhs
  rw [hsum_eq] at hrhs
  rw [hrhs]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  dsimp only
  rw [hpointwise τ]
  dsimp only [G]
  ring

/-! #### Contour shift: `Pfun = Qfun + Rfun` under RH -/

/-- Exact RH Mellin shift identity (Lemma 4.1 with `Z_x = 0`): `P_x(t) = Q_x(t) + R_x(t)`. -/
theorem Pfun_eq_Qfun_add_Rfun {M : ℕ} (hM : 3 ≤ M) {lam x : ℝ} (hlam : 1 < lam) (hx : 0 < x) (t : ℝ) :
    Pfun M lam x t = Qfun M lam x t + Rfun M lam x t := by
  have hM1 : 1 ≤ M := by omega
  let shift : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  let W (z : ℂ) : ℂ := (x : ℂ) ^ (z - shift) * mellinW M lam (z - shift)
  let F (z : ℂ) : ℂ := -logDeriv riemannZeta z * W z
  have hW_entire : Differentiable ℂ W := by
    have h1 : Differentiable ℂ (fun z : ℂ => (x : ℂ) ^ (z - shift)) :=
      (differentiable_id.sub (differentiable_const shift)).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    have h2 : Differentiable ℂ (fun z : ℂ => mellinW M lam (z - shift)) :=
      (differentiable_mellinW hM1 hlam).comp (differentiable_id.sub (differentiable_const shift))
    exact h1.mul h2
  -- Rectangle identity for every R ≥ 2 * |t| + 2
  have hrect (R : ℝ) (hR : 1 ≤ R) :
      GoldbachDensityProgression.rectangleBoundary (9 / 16) 2 (-R) R F =
        (2 * Real.pi * I) * W 1 := by
    have hL : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) = riemannZeta :=
      DirichletCharacter.LFunction_modOne_eq
    have hcr := GoldbachDensity.character_weighted_rectangle (1 : DirichletCharacter ℂ 1) W
      (fun s _ => hW_entire.analyticAt s) (a := 9 / 16) (b := 2) (u := -R) (v := R)
      (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) ∅
      (by
        intro z
        simp only [Finset.notMem_empty, false_iff, not_and]
        intro hz hne
        rw [hL]
        exact riemannZeta_ne_zero_of_half_lt_re (by linarith [hz.1.1]) hne)
      (by intro z hz; simp at hz)
    simpa only [hL, ↓reduceIte, Finset.sum_empty, sub_zero] using hcr
  -- Integrability of vertical edges
  obtain ⟨C_M, hCM, hbdM⟩ := norm_mellinW_le M hlam (1 / 16) (3 / 2)
  have hx_strip : ∀ σ : ℝ, 9 / 16 ≤ σ → σ ≤ 2 →
      x ^ (σ - 1 / 2) ≤ max (x ^ (1 / 16 : ℝ)) (x ^ (3 / 2 : ℝ)) := by
    intro σ hσ0 hσ1
    by_cases hx1 : 1 ≤ x
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans (le_max_right _ _)
    · push Not at hx1
      have h1 := Real.rpow_le_rpow_of_exponent_ge hx hx1.le (by linarith : (1 / 16 : ℝ) ≤ σ - 1 / 2)
      exact h1.trans (le_max_left _ _)
  set B_x : ℝ := max (x ^ (1 / 16 : ℝ)) (x ^ (3 / 2 : ℝ))
  have hBx_pos : 0 < B_x := lt_of_lt_of_le (Real.rpow_pos_of_pos hx _) (le_max_left _ _)
  have hW_bd (σ y : ℝ) (hσ0 : 9 / 16 ≤ σ) (hσ1 : σ ≤ 2) :
      ‖W ((σ : ℂ) + (y : ℂ) * I)‖ ≤ B_x * C_M / (1 + |y - t|) ^ M := by
    dsimp only [W, shift]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have hre : ((σ : ℂ) + (y : ℂ) * I - ((1 / 2 : ℂ) + (t : ℂ) * I)).re = σ - 1 / 2 := by simp
    have him : ((σ : ℂ) + (y : ℂ) * I - ((1 / 2 : ℂ) + (t : ℂ) * I)).im = y - t := by simp
    rw [hre]
    have hm := hbdM ((σ : ℂ) + (y : ℂ) * I - ((1 / 2 : ℂ) + (t : ℂ) * I))
      (by linarith) (by linarith)
    rw [him] at hm
    calc x ^ (σ - 1 / 2) * ‖mellinW M lam _‖
        ≤ B_x * (C_M / (1 + |y - t|) ^ M) :=
          mul_le_mul (hx_strip σ hσ0 hσ1) hm (norm_nonneg _) hBx_pos.le
      _ = B_x * C_M / (1 + |y - t|) ^ M := by ring
  have hF_vert_int (σ : ℝ) (hσ : σ = 9 / 16 ∨ σ = 2) :
      Integrable (fun y : ℝ => F ((σ : ℂ) + (y : ℂ) * I)) volume := by
    have hσ0 : 9 / 16 ≤ σ := by rcases hσ with rfl | rfl <;> norm_num
    have hσ1 : σ ≤ 2 := by rcases hσ with rfl | rfl <;> norm_num
    have hcont : Continuous (fun y : ℝ => F ((σ : ℂ) + (y : ℂ) * I)) := by
      have hline : Continuous (fun y : ℝ => (σ : ℂ) + (y : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have hld : Continuous (fun y : ℝ => -logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)) := by
        rw [continuous_iff_continuousAt]
        intro y
        have hne : (σ : ℂ) + (y : ℂ) * I ≠ 1 := by
          intro h; have := congrArg Complex.re h; simp at this
          rcases hσ with rfl | rfl <;> norm_num at this
        have han : ContinuousAt (fun z : ℂ => -logDeriv riemannZeta z) ((σ : ℂ) + (y : ℂ) * I) :=
          (analyticAt_logDeriv_riemannZeta (by simp; linarith) hne).continuousAt.neg
        exact ContinuousAt.comp (f := fun y : ℝ => (σ : ℂ) + (y : ℂ) * I)
          (g := fun z : ℂ => -logDeriv riemannZeta z) han hline.continuousAt
      exact hld.mul (hW_entire.continuous.comp hline)
    set hdom_const : ℝ := C_LD * (2 / Real.log 2) * Real.log (2 + |t|) * (B_x * C_M) * 2
    have hdom : Integrable (fun y : ℝ => hdom_const * (1 + (y - t) ^ 2)⁻¹) volume :=
      (integrable_inv_one_add_sq.comp_sub_right t).const_mul hdom_const
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    dsimp only [F]
    rw [norm_mul, norm_neg]
    have hld : ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C_LD * Real.log (2 + |y|) := by
      rcases hσ with rfl | rfl
      · simpa using norm_logDeriv_riemannZeta_re_eq_nine_sixteenths (s := (9 / 16 : ℂ) + (y : ℂ) * I) (by simp)
      · simpa using norm_logDeriv_riemannZeta_re_eq_two (s := (2 : ℂ) + (y : ℂ) * I) (by simp)
    have hlogt_nn : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
    have hl2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog_y : Real.log (2 + |y|) ≤ (2 / Real.log 2) * Real.log (2 + |t|) * (1 + |y - t|) := by
      have h1 := log_two_add_abs_add_le t (y - t)
      rw [add_sub_cancel] at h1
      have h2 := log_two_add_le_one_add (abs_nonneg (y - t))
      have hpos : 0 ≤ (2 / Real.log 2) * Real.log (2 + |t|) := by positivity
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hpos)
    have hld2 : ‖logDeriv riemannZeta ((σ : ℂ) + (y : ℂ) * I)‖ ≤
        C_LD * (2 / Real.log 2) * Real.log (2 + |t|) * (1 + |y - t|) := by
      calc ‖logDeriv riemannZeta _‖ ≤ C_LD * Real.log (2 + |y|) := hld
        _ ≤ C_LD * ((2 / Real.log 2) * Real.log (2 + |t|) * (1 + |y - t|)) :=
            mul_le_mul_of_nonneg_left hlog_y C_LD_pos.le
        _ = C_LD * (2 / Real.log 2) * Real.log (2 + |t|) * (1 + |y - t|) := by ring
    have hW := hW_bd σ y hσ0 hσ1
    have hdec := one_add_abs_div_pow_le hM (y - t)
    have hposA : 0 ≤ C_LD * (2 / Real.log 2) * Real.log (2 + |t|) * (B_x * C_M) := by
      have := C_LD_pos; positivity
    calc ‖logDeriv riemannZeta _‖ * ‖W _‖
        ≤ (C_LD * (2 / Real.log 2) * Real.log (2 + |t|) * (1 + |y - t|)) *
            (B_x * C_M / (1 + |y - t|) ^ M) :=
          mul_le_mul hld2 hW (norm_nonneg _) (by have := C_LD_pos; positivity)
      _ = (C_LD * (2 / Real.log 2) * Real.log (2 + |t|) * (B_x * C_M)) *
            ((1 + |y - t|) / (1 + |y - t|) ^ M) := by ring
      _ ≤ (C_LD * (2 / Real.log 2) * Real.log (2 + |t|) * (B_x * C_M)) *
            (2 * (1 + (y - t) ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hdec hposA
      _ = hdom_const * (1 + (y - t) ^ 2)⁻¹ := by dsimp only [hdom_const]; ring
  -- Horizontal edges vanish as R → ∞
  have hhoriz_zero (s : ℝ) (hs : s = 1 ∨ s = -1) :
      Tendsto (fun R : ℝ => ∫ σ in (9 / 16 : ℝ)..2, F ((σ : ℂ) + ((s * R : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by
    set K : ℝ := 2 * (C_LD * B_x * C_M * 16)
    have hK_nn : 0 ≤ K := by have := C_LD_pos; positivity
    have hbound : ∀ᶠ R : ℝ in atTop,
        ‖∫ σ in (9 / 16 : ℝ)..2, F ((σ : ℂ) + ((s * R : ℝ) : ℂ) * I)‖ ≤ K / R ^ 2 := by
      filter_upwards [Filter.eventually_ge_atTop (max 2 (2 * |t| + 2))] with R hR
      have hR2 : 2 ≤ R := (le_max_left _ _).trans hR
      have hRt : 2 * |t| + 2 ≤ R := (le_max_right _ _).trans hR
      have hRpos : 0 < R := by linarith
      have hsabs : |s * R| = R := by
        rw [abs_mul, abs_of_pos hRpos]
        rcases hs with rfl | rfl <;> norm_num
      have hsub : R / 2 ≤ |s * R - t| := by
        have h1 : |s * R| - |t| ≤ |s * R - t| := abs_sub_abs_le_abs_sub (s * R) t
        rw [hsabs] at h1; linarith
      have hpoint : ∀ σ ∈ Set.uIoc (9 / 16 : ℝ) 2,
          ‖F ((σ : ℂ) + ((s * R : ℝ) : ℂ) * I)‖ ≤ C_LD * B_x * C_M * 16 / R ^ 2 := by
        intro σ hσ
        rw [Set.uIoc_of_le (by norm_num)] at hσ
        dsimp only [F]
        rw [norm_mul, norm_neg]
        have hre_s : ((σ : ℂ) + ((s * R : ℝ) : ℂ) * I).re = σ := by simp
        have him_s : ((σ : ℂ) + ((s * R : ℝ) : ℂ) * I).im = s * R := by simp
        have hld := norm_logDeriv_riemannZeta_horizontal (s := (σ : ℂ) + ((s * R : ℝ) : ℂ) * I)
          (by rw [hre_s]; exact hσ.1.le) (by rw [hre_s]; exact hσ.2) (by rw [him_s, hsabs]; linarith)
        rw [him_s, hsabs] at hld
        have hlog : Real.log (2 + R) ≤ 2 * R := by
          have := log_two_add_le_one_add hRpos.le; linarith
        have hld2 : ‖logDeriv riemannZeta _‖ ≤ C_LD * (2 * R) :=
          hld.trans (mul_le_mul_of_nonneg_left hlog C_LD_pos.le)
        have hW := hW_bd σ (s * R) hσ.1.le hσ.2
        have hden : (R / 2) ^ 3 ≤ (1 + |s * R - t|) ^ M := by
          have h1 : R / 2 ≤ 1 + |s * R - t| := by linarith
          have h2 : (R / 2) ^ 3 ≤ (1 + |s * R - t|) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
          have h3 : (1 + |s * R - t|) ^ 3 ≤ (1 + |s * R - t|) ^ M :=
            pow_le_pow_right₀ (by linarith [abs_nonneg (s * R - t)]) hM
          exact h2.trans h3
        have hW2 : ‖W ((σ : ℂ) + ((s * R : ℝ) : ℂ) * I)‖ ≤ B_x * C_M * 8 / R ^ 3 := by
          calc ‖W _‖ ≤ B_x * C_M / (1 + |s * R - t|) ^ M := hW
            _ ≤ B_x * C_M / (R / 2) ^ 3 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
            _ = B_x * C_M * 8 / R ^ 3 := by field_simp [hRpos.ne']; ring
        calc ‖logDeriv riemannZeta _‖ * ‖W _‖
            ≤ (C_LD * (2 * R)) * (B_x * C_M * 8 / R ^ 3) :=
              mul_le_mul hld2 hW2 (norm_nonneg _) (by have := C_LD_pos; positivity)
          _ = C_LD * B_x * C_M * 16 / R ^ 2 := by field_simp [hRpos.ne']; ring
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const hpoint
      have hlen : |(2 : ℝ) - 9 / 16| ≤ 2 := by norm_num
      calc ‖∫ σ in (9 / 16 : ℝ)..2, F ((σ : ℂ) + ((s * R : ℝ) : ℂ) * I)‖
          ≤ (C_LD * B_x * C_M * 16 / R ^ 2) * |(2 : ℝ) - 9 / 16| := hint
        _ ≤ (C_LD * B_x * C_M * 16 / R ^ 2) * 2 :=
            mul_le_mul_of_nonneg_left hlen (by have := C_LD_pos; positivity)
        _ = K / R ^ 2 := by dsimp only [K]; ring
    have hzero : Tendsto (fun R : ℝ => K / R ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun R : ℝ => R ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id
      simpa using tendsto_const_nhds.div_atTop hsq
    exact squeeze_zero_norm' hbound hzero
  have hbot : Tendsto (fun R : ℝ => ∫ σ in (9 / 16 : ℝ)..2, F ((σ : ℂ) + ((-R : ℝ) : ℂ) * I))
      atTop (𝓝 0) := by
    simpa [neg_one_mul] using hhoriz_zero (-1) (Or.inr rfl)
  have htop : Tendsto (fun R : ℝ => ∫ σ in (9 / 16 : ℝ)..2, F ((σ : ℂ) + (R : ℂ) * I))
      atTop (𝓝 0) := by
    simpa [one_mul] using hhoriz_zero 1 (Or.inl rfl)
  have hright : Tendsto (fun R : ℝ => ∫ y in (-R)..R, F (((2 : ℝ) : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (∫ y : ℝ, F (((2 : ℝ) : ℂ) + (y : ℂ) * I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral (hF_vert_int 2 (Or.inr rfl))
      tendsto_neg_atTop_atBot tendsto_id
  have hleft : Tendsto (fun R : ℝ => ∫ y in (-R)..R, F (((9 / 16 : ℝ) : ℂ) + (y : ℂ) * I))
      atTop (𝓝 (∫ y : ℝ, F (((9 / 16 : ℝ) : ℂ) + (y : ℂ) * I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral (hF_vert_int (9 / 16) (Or.inl rfl))
      tendsto_neg_atTop_atBot tendsto_id
  have hlim1 : Tendsto (fun R : ℝ => GoldbachDensityProgression.rectangleBoundary (9 / 16) 2 (-R) R F)
      atTop (𝓝 (I * (∫ y : ℝ, F (((2 : ℝ) : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ, F (((9 / 16 : ℝ) : ℂ) + (y : ℂ) * I)))) := by
    have h1 := ((hbot.sub htop).add (hright.const_mul I)).sub (hleft.const_mul I)
    simpa only [GoldbachDensityProgression.rectangleBoundary, sub_zero, zero_add] using h1
  have hlim2 : Tendsto (fun R : ℝ => GoldbachDensityProgression.rectangleBoundary (9 / 16) 2 (-R) R F)
      atTop (𝓝 ((2 * Real.pi * I) * W 1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with R hR
    exact (hrect R hR).symm
  have heq_lim := tendsto_nhds_unique hlim1 hlim2
  have h2piI : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  -- Shift y = t + τ on both vertical lines
  have hshift_R : (1 / (2 * Real.pi : ℂ)) * ∫ y : ℝ, F (((2 : ℝ) : ℂ) + (y : ℂ) * I) = Pfun M lam x t := by
    rw [Pfun_eq_right_integral hM hlam hx t]
    congr 1
    rw [← MeasureTheory.integral_add_left_eq_self (fun y : ℝ => F (((2 : ℝ) : ℂ) + (y : ℂ) * I)) t]
    refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
    dsimp only [F, W, shift]
    have h2c : ((2 : ℝ) : ℂ) = (2 : ℂ) := by push_cast; rfl
    have hsub : (2 : ℂ) + ((t + τ : ℝ) : ℂ) * I - ((1 / 2 : ℂ) + (t : ℂ) * I) =
        (3 / 2 : ℂ) + (τ : ℂ) * I := by push_cast; ring
    rw [h2c, hsub]; ring
  have hshift_L : (1 / (2 * Real.pi : ℂ)) * ∫ y : ℝ, F (((9 / 16 : ℝ) : ℂ) + (y : ℂ) * I) = Qfun M lam x t := by
    unfold Qfun
    rw [← MeasureTheory.integral_add_left_eq_self (fun y : ℝ => F (((9 / 16 : ℝ) : ℂ) + (y : ℂ) * I)) t]
    have hneg : (fun τ : ℝ => F (((9 / 16 : ℝ) : ℂ) + ((t + τ : ℝ) : ℂ) * I)) =
        fun τ => -(logDeriv riemannZeta ((9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I) *
          (x : ℂ) ^ ((1 / 16 : ℂ) + (τ : ℂ) * I) * mellinW M lam ((1 / 16 : ℂ) + (τ : ℂ) * I)) := by
      ext τ
      dsimp only [F, W, shift]
      have h916 : ((9 / 16 : ℝ) : ℂ) = (9 / 16 : ℂ) := by push_cast; rfl
      have hsub : (9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I - ((1 / 2 : ℂ) + (t : ℂ) * I) =
          (1 / 16 : ℂ) + (τ : ℂ) * I := by push_cast; ring
      rw [h916, hsub]; ring
    rw [hneg, integral_neg]; ring
  have hW1 : W 1 = Rfun M lam x t := by
    dsimp only [W, shift, Rfun]
    have hsub : (1 : ℂ) - ((1 / 2 : ℂ) + (t : ℂ) * I) = (1 / 2 : ℂ) - (t : ℂ) * I := by ring
    rw [hsub]
  have hdiv : (1 / (2 * Real.pi : ℂ)) * (∫ y : ℝ, F (((2 : ℝ) : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * Real.pi : ℂ)) * (∫ y : ℝ, F (((9 / 16 : ℝ) : ℂ) + (y : ℂ) * I)) = W 1 := by
    apply mul_left_cancel₀ h2piI
    calc (2 * (Real.pi : ℂ) * I) * ((1 / (2 * Real.pi : ℂ)) * (∫ y : ℝ, F (((2 : ℝ) : ℂ) + (y : ℂ) * I)) -
            (1 / (2 * Real.pi : ℂ)) * (∫ y : ℝ, F (((9 / 16 : ℝ) : ℂ) + (y : ℂ) * I)))
        = I * (∫ y : ℝ, F (((2 : ℝ) : ℂ) + (y : ℂ) * I)) -
            I * (∫ y : ℝ, F (((9 / 16 : ℝ) : ℂ) + (y : ℂ) * I)) := by
          field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      _ = (2 * Real.pi * I) * W 1 := heq_lim
  rw [hshift_R, hshift_L, hW1] at hdiv
  linear_combination hdiv

/-! #### Continuity and bounds for `Qfun`, `Rfun`, and the mixed pole integral (6.2) -/

lemma continuous_Qfun {M : ℕ} (hM : 3 ≤ M) {lam x : ℝ} (hlam : 1 < lam) (hx : 0 < x) :
    Continuous (Qfun M lam x) := by
  have hM1 : 1 ≤ M := by omega
  unfold Qfun
  refine continuous_const.mul ?_
  rw [continuous_iff_continuousAt]
  intro t₀
  obtain ⟨C_M, hCM, hbdM⟩ := norm_mellinW_le M hlam (1 / 16) (1 / 16)
  set B : ℝ := C_LD * (2 / Real.log 2) * Real.log (2 + (|t₀| + 1)) * (x ^ (1 / 16 : ℝ) * C_M) * 2
  have hlogt0_nn : 0 ≤ Real.log (2 + (|t₀| + 1)) := Real.log_nonneg (by linarith [abs_nonneg t₀])
  have hl2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hB_nn : 0 ≤ B := by
    have := C_LD_pos; positivity
  refine MeasureTheory.continuousAt_of_dominated (bound := fun τ : ℝ => B * (1 + τ ^ 2)⁻¹) ?_ ?_
    (integrable_inv_one_add_sq.const_mul B) ?_
  · filter_upwards with t
    have hline : Continuous (fun τ : ℝ => (9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I) :=
      continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.add continuous_id)).mul continuous_const)
    have hld : Continuous (fun τ : ℝ => logDeriv riemannZeta ((9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I)) := by
      rw [continuous_iff_continuousAt]
      intro τ
      have hne : (9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; norm_num at this
      exact ContinuousAt.comp (f := fun τ : ℝ => (9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I)
        (g := logDeriv riemannZeta)
        (analyticAt_logDeriv_riemannZeta (by simp; norm_num) hne).continuousAt hline.continuousAt
    have hpow : Continuous (fun τ : ℝ => (x : ℂ) ^ ((1 / 16 : ℂ) + (τ : ℂ) * I)) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
    have hm : Continuous (fun τ : ℝ => mellinW M lam ((1 / 16 : ℂ) + (τ : ℂ) * I)) :=
      (differentiable_mellinW hM1 hlam).continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    exact ((hld.mul hpow).mul hm).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    refine Filter.Eventually.of_forall fun τ => ?_
    have ht_abs : |t| ≤ |t₀| + 1 := by
      have h1 : |t - t₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
      have h2 := abs_sub_abs_le_abs_sub t t₀
      linarith
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have hre : ((1 / 16 : ℂ) + (τ : ℂ) * I).re = 1 / 16 := by simp
    rw [hre]
    have hld := norm_logDeriv_riemannZeta_re_eq_nine_sixteenths
      (s := (9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I) (by simp)
    have him_tt : ((9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I).im = t + τ := by simp
    rw [him_tt] at hld
    have hlog1 : Real.log (2 + |t + τ|) ≤ (2 / Real.log 2) * Real.log (2 + (|t₀| + 1)) * (1 + |τ|) := by
      have h1 := log_two_add_abs_add_le t τ
      have h2 : Real.log (2 + |t|) ≤ Real.log (2 + (|t₀| + 1)) :=
        Real.log_le_log (by positivity) (by linarith)
      have h3 := log_two_add_le_one_add (abs_nonneg τ)
      have hlogb : 0 ≤ Real.log (2 + |τ|) := Real.log_nonneg (by linarith [abs_nonneg τ])
      calc Real.log (2 + |t + τ|) ≤ (2 / Real.log 2) * Real.log (2 + |t|) * Real.log (2 + |τ|) := h1
        _ ≤ (2 / Real.log 2) * Real.log (2 + (|t₀| + 1)) * (1 + |τ|) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h3 hlogb (by positivity)
    have hld2 : ‖logDeriv riemannZeta ((9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I)‖ ≤
        C_LD * (2 / Real.log 2) * Real.log (2 + (|t₀| + 1)) * (1 + |τ|) := by
      calc ‖logDeriv riemannZeta _‖ ≤ C_LD * Real.log (2 + |t + τ|) := hld
        _ ≤ C_LD * ((2 / Real.log 2) * Real.log (2 + (|t₀| + 1)) * (1 + |τ|)) :=
            mul_le_mul_of_nonneg_left hlog1 C_LD_pos.le
        _ = C_LD * (2 / Real.log 2) * Real.log (2 + (|t₀| + 1)) * (1 + |τ|) := by ring
    have hm := hbdM ((1 / 16 : ℂ) + (τ : ℂ) * I) (by simp) (by simp)
    have him_tau : ((1 / 16 : ℂ) + (τ : ℂ) * I).im = τ := by simp
    rw [him_tau] at hm
    have hdec := one_add_abs_div_pow_le hM τ
    have hpos1 : 0 ≤ C_LD * (2 / Real.log 2) * Real.log (2 + (|t₀| + 1)) * (x ^ (1 / 16 : ℝ) * C_M) := by
      have := C_LD_pos; positivity
    calc ‖logDeriv riemannZeta _‖ * x ^ (1 / 16 : ℝ) * ‖mellinW M lam _‖
        ≤ (C_LD * (2 / Real.log 2) * Real.log (2 + (|t₀| + 1)) * (1 + |τ|)) *
            x ^ (1 / 16 : ℝ) * (C_M / (1 + |τ|) ^ M) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hld2 (by positivity)) hm (norm_nonneg _)
            (by have := C_LD_pos; positivity)
      _ = (C_LD * (2 / Real.log 2) * Real.log (2 + (|t₀| + 1)) * (x ^ (1 / 16 : ℝ) * C_M)) *
            ((1 + |τ|) / (1 + |τ|) ^ M) := by ring
      _ ≤ (C_LD * (2 / Real.log 2) * Real.log (2 + (|t₀| + 1)) * (x ^ (1 / 16 : ℝ) * C_M)) *
            (2 * (1 + τ ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hdec hpos1
      _ = B * (1 + τ ^ 2)⁻¹ := by dsimp only [B]; ring
  · refine Filter.Eventually.of_forall fun τ => ?_
    have hline : Continuous (fun t : ℝ => (9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I) :=
      continuous_const.add ((Complex.continuous_ofReal.comp (continuous_id.add continuous_const)).mul continuous_const)
    have hne : (9 / 16 : ℂ) + ((t₀ + τ : ℝ) : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; norm_num at this
    have hld : ContinuousAt (fun t : ℝ => logDeriv riemannZeta ((9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I)) t₀ :=
      ContinuousAt.comp (f := fun t : ℝ => (9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I)
        (g := logDeriv riemannZeta)
        (analyticAt_logDeriv_riemannZeta (by simp; norm_num) hne).continuousAt hline.continuousAt
    exact (hld.mul continuousAt_const).mul continuousAt_const

lemma continuous_Rfun {M : ℕ} (hM : 1 ≤ M) {lam x : ℝ} (hlam : 1 < lam) (hx : 0 < x) :
    Continuous (Rfun M lam x) := by
  unfold Rfun
  have h1 : Continuous (fun t : ℝ => (x : ℂ) ^ ((1 / 2 : ℂ) - (t : ℂ) * I)) :=
    (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  have h2 : Continuous (fun t : ℝ => mellinW M lam ((1 / 2 : ℂ) - (t : ℂ) * I)) :=
    (differentiable_mellinW hM hlam).continuous.comp
      (continuous_const.sub (Complex.continuous_ofReal.mul continuous_const))
  exact h1.mul h2

/-- Pointwise bound on `Qfun`: `‖Q_x(t)‖ ≤ C_Q * x^{1/16} * log(2 + |t|)`. -/
theorem norm_Qfun_le {M : ℕ} (hM : 3 ≤ M) {lam : ℝ} (hlam : 1 < lam) :
    ∃ C_Q > 0, ∀ x : ℝ, 0 < x → ∀ t : ℝ,
      ‖Qfun M lam x t‖ ≤ C_Q * x ^ (1 / 16 : ℝ) * Real.log (2 + |t|) := by
  obtain ⟨C_M, hCM, hbdM⟩ := norm_mellinW_le M hlam (1 / 16) (1 / 16)
  set I_sq : ℝ := ∫ τ : ℝ, (1 + τ ^ 2)⁻¹
  have hIsq_nn : 0 ≤ I_sq := integral_nonneg fun τ => by positivity
  set C_Q : ℝ := (1 / (2 * Real.pi)) * (C_LD * (2 / Real.log 2) * C_M * 2 * (I_sq + 1)) + 1
  have hCQ_pos : 0 < C_Q := by
    have : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have := C_LD_pos
    positivity
  refine ⟨C_Q, hCQ_pos, fun x hx t => ?_⟩
  unfold Qfun
  rw [norm_mul, norm_neg, norm_div, norm_one, norm_mul, norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  set A : ℝ := C_LD * (2 / Real.log 2) * Real.log (2 + |t|) * x ^ (1 / 16 : ℝ) * C_M * 2
  have hlogt_nn : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hl2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hA_nn : 0 ≤ A := by
    have := C_LD_pos; positivity
  have hint_bd : ‖∫ τ : ℝ, logDeriv riemannZeta ((9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I) *
        (x : ℂ) ^ ((1 / 16 : ℂ) + (τ : ℂ) * I) * mellinW M lam ((1 / 16 : ℂ) + (τ : ℂ) * I)‖ ≤
      A * I_sq := by
    calc ‖∫ τ : ℝ, _‖ ≤ ∫ τ : ℝ, A * (1 + τ ^ 2)⁻¹ := by
          refine MeasureTheory.norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul A)
            (Filter.Eventually.of_forall fun τ => ?_)
          rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
          have hre : ((1 / 16 : ℂ) + (τ : ℂ) * I).re = 1 / 16 := by simp
          rw [hre]
          have hld := norm_logDeriv_riemannZeta_re_eq_nine_sixteenths
            (s := (9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I) (by simp)
          have him_tt : ((9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I).im = t + τ := by simp
          rw [him_tt] at hld
          have hlog1 : Real.log (2 + |t + τ|) ≤ (2 / Real.log 2) * Real.log (2 + |t|) * (1 + |τ|) := by
            have h1 := log_two_add_abs_add_le t τ
            have h2 := log_two_add_le_one_add (abs_nonneg τ)
            exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          have hld2 : ‖logDeriv riemannZeta ((9 / 16 : ℂ) + ((t + τ : ℝ) : ℂ) * I)‖ ≤
              C_LD * (2 / Real.log 2) * Real.log (2 + |t|) * (1 + |τ|) := by
            calc ‖logDeriv riemannZeta _‖ ≤ C_LD * Real.log (2 + |t + τ|) := hld
              _ ≤ C_LD * ((2 / Real.log 2) * Real.log (2 + |t|) * (1 + |τ|)) :=
                  mul_le_mul_of_nonneg_left hlog1 C_LD_pos.le
              _ = _ := by ring
          have hm := hbdM ((1 / 16 : ℂ) + (τ : ℂ) * I) (by simp) (by simp)
          have him_tau : ((1 / 16 : ℂ) + (τ : ℂ) * I).im = τ := by simp
          rw [him_tau] at hm
          have hdec := one_add_abs_div_pow_le hM τ
          have hpos0 : 0 ≤ C_LD * (2 / Real.log 2) * Real.log (2 + |t|) * x ^ (1 / 16 : ℝ) * C_M := by
            have := C_LD_pos; positivity
          calc ‖logDeriv riemannZeta _‖ * x ^ (1 / 16 : ℝ) * ‖mellinW M lam _‖
              ≤ (C_LD * (2 / Real.log 2) * Real.log (2 + |t|) * (1 + |τ|)) *
                  x ^ (1 / 16 : ℝ) * (C_M / (1 + |τ|) ^ M) :=
                mul_le_mul (mul_le_mul_of_nonneg_right hld2 (by positivity)) hm (norm_nonneg _)
                  (by have := C_LD_pos; positivity)
            _ = (C_LD * (2 / Real.log 2) * Real.log (2 + |t|) * x ^ (1 / 16 : ℝ) * C_M) *
                  ((1 + |τ|) / (1 + |τ|) ^ M) := by ring
            _ ≤ (C_LD * (2 / Real.log 2) * Real.log (2 + |t|) * x ^ (1 / 16 : ℝ) * C_M) *
                  (2 * (1 + τ ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hdec hpos0
            _ = A * (1 + τ ^ 2)⁻¹ := by dsimp only [A]; ring
      _ = A * I_sq := integral_const_mul _ _
  have hlog_nn : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have h1 : 1 / (2 * Real.pi) * (A * I_sq) ≤
      (1 / (2 * Real.pi)) * (C_LD * (2 / Real.log 2) * C_M * 2 * (I_sq + 1)) *
        x ^ (1 / 16 : ℝ) * Real.log (2 + |t|) := by
    have heq : 1 / (2 * Real.pi) * (A * I_sq) =
        (1 / (2 * Real.pi)) * (C_LD * (2 / Real.log 2) * C_M * 2 * I_sq) *
          x ^ (1 / 16 : ℝ) * Real.log (2 + |t|) := by dsimp only [A]; ring
    rw [heq]
    have hcoeff : 0 ≤ (1 / (2 * Real.pi)) * (C_LD * (2 / Real.log 2) * C_M * 2) := by
      have : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have := C_LD_pos
      positivity
    have hstep : (1 / (2 * Real.pi)) * (C_LD * (2 / Real.log 2) * C_M * 2 * I_sq) ≤
        (1 / (2 * Real.pi)) * (C_LD * (2 / Real.log 2) * C_M * 2 * (I_sq + 1)) := by
      nlinarith
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep (by positivity)) hlog_nn
  calc 1 / (2 * Real.pi) * ‖∫ τ : ℝ, _‖
      ≤ 1 / (2 * Real.pi) * (A * I_sq) := mul_le_mul_of_nonneg_left hint_bd (by positivity)
    _ ≤ (1 / (2 * Real.pi)) * (C_LD * (2 / Real.log 2) * C_M * 2 * (I_sq + 1)) *
          x ^ (1 / 16 : ℝ) * Real.log (2 + |t|) := h1
    _ ≤ C_Q * x ^ (1 / 16 : ℝ) * Real.log (2 + |t|) := by
        dsimp only [C_Q]
        have : 0 ≤ x ^ (1 / 16 : ℝ) * Real.log (2 + |t|) := mul_nonneg (by positivity) hlog_nn
        nlinarith

/-- Pointwise bound on `Rfun`: `‖R_x(t)‖ ≤ C_R * x^{1/2} / (1 + |t|)^M`. -/
theorem norm_Rfun_le (M : ℕ) {lam : ℝ} (hlam : 1 < lam) :
    ∃ C_R > 0, ∀ x : ℝ, 0 < x → ∀ t : ℝ,
      ‖Rfun M lam x t‖ ≤ C_R * x ^ (1 / 2 : ℝ) / (1 + |t|) ^ M := by
  obtain ⟨C_M, hCM, hbdM⟩ := norm_mellinW_le M hlam (1 / 2) (1 / 2)
  refine ⟨C_M, hCM, fun x hx t => ?_⟩
  unfold Rfun
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hre : ((1 / 2 : ℂ) - (t : ℂ) * I).re = 1 / 2 := by simp
  have him : ((1 / 2 : ℂ) - (t : ℂ) * I).im = -t := by simp
  rw [hre]
  have hm := hbdM ((1 / 2 : ℂ) - (t : ℂ) * I) (by simp) (by simp)
  rw [him, abs_neg] at hm
  calc x ^ (1 / 2 : ℝ) * ‖mellinW M lam _‖
      ≤ x ^ (1 / 2 : ℝ) * (C_M / (1 + |t|) ^ M) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = C_M * x ^ (1 / 2 : ℝ) / (1 + |t|) ^ M := by ring

lemma integrableOn_gFun_Qfun_sq {h M : ℕ} (hM : 3 ≤ M) {lam sgn x : ℝ} (hlam : 1 < lam)
    (hsgn : |sgn| ≤ 1) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => gFun h sgn (t / (2 * Real.pi * x)) * ‖Qfun M lam x t‖ ^ 2)
      (Set.Ioi 0) volume := by
  set T : ℝ := 2 * Real.pi * x
  have hT0 : 0 < T := by positivity
  obtain ⟨C_Q, hCQ, hQ⟩ := norm_Qfun_le hM hlam
  have hcont : Continuous (fun t : ℝ => gFun h sgn (t / T) * ‖Qfun M lam x t‖ ^ 2) :=
    ((continuous_gFun h sgn).comp (continuous_id.div_const T)).mul
      ((continuous_Qfun hM hlam hx).norm.pow 2)
  set K : ℝ := 200 * (C_Q * x ^ (1 / 16 : ℝ)) ^ 2 * (4 * (1 + T ^ 2))
  have hdom : IntegrableOn (fun t : ℝ => K * (1 + (t / T) ^ 2)⁻¹) (Set.Ioi 0) volume := by
    have h1 : Integrable (fun t : ℝ => (1 + (t / T) ^ 2)⁻¹) volume := by
      have := integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hT0.ne')
      simpa [div_eq_inv_mul] using this
    exact (h1.const_mul K).integrableOn
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gFun_nonneg hsgn _) (sq_nonneg _))]
  have hg := gFun_le_quartic (h := h) hsgn (t / T)
  have hQt := hQ x hx t
  rw [abs_of_pos ht0] at hQt
  have hlog : Real.log (2 + t) ≤ 1 + t := log_two_add_le_one_add ht0.le
  have hQt2 : ‖Qfun M lam x t‖ ^ 2 ≤ (C_Q * x ^ (1 / 16 : ℝ)) ^ 2 * (1 + t) ^ 2 := by
    calc ‖Qfun M lam x t‖ ^ 2 ≤ (C_Q * x ^ (1 / 16 : ℝ) * (1 + t)) ^ 2 := by
          apply pow_le_pow_left₀ (norm_nonneg _)
          exact hQt.trans (mul_le_mul_of_nonneg_left hlog (by positivity))
      _ = (C_Q * x ^ (1 / 16 : ℝ)) ^ 2 * (1 + t) ^ 2 := by ring
  have hratio : (1 + t) ^ 2 / (1 + (t / T) ^ 2) ≤ 4 * (1 + T ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (1 + t) ^ 2 ≤ 2 + 2 * t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
    have h2 : t ^ 2 = T ^ 2 * (t / T) ^ 2 := by field_simp [hT0.ne']
    nlinarith [sq_nonneg (t / T), sq_nonneg T]
  calc gFun h sgn (t / T) * ‖Qfun M lam x t‖ ^ 2
      ≤ (200 / (1 + (t / T) ^ 2) ^ 2) * ((C_Q * x ^ (1 / 16 : ℝ)) ^ 2 * (1 + t) ^ 2) :=
        mul_le_mul hg hQt2 (sq_nonneg _) (by positivity)
    _ = 200 * (C_Q * x ^ (1 / 16 : ℝ)) ^ 2 * ((1 + t) ^ 2 / (1 + (t / T) ^ 2)) *
          (1 + (t / T) ^ 2)⁻¹ := by
        have hpos : (1 + (t / T) ^ 2) ≠ 0 := by positivity
        field_simp [hpos]
    _ ≤ 200 * (C_Q * x ^ (1 / 16 : ℝ)) ^ 2 * (4 * (1 + T ^ 2)) * (1 + (t / T) ^ 2)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = K * (1 + (t / T) ^ 2)⁻¹ := rfl

lemma integrableOn_gFun_Qfun_Rfun {h M : ℕ} (hM : 5 ≤ M) {lam sgn x : ℝ} (hlam : 1 < lam)
    (hsgn : |sgn| ≤ 1) (hx : 0 < x) :
    IntegrableOn (fun t : ℝ => gFun h sgn (t / (2 * Real.pi * x)) *
        (‖Qfun M lam x t‖ * ‖Rfun M lam x t‖)) (Set.Ioi 0) volume := by
  set T : ℝ := 2 * Real.pi * x
  have hT0 : 0 < T := by positivity
  obtain ⟨C_Q, hCQ, hQ⟩ := norm_Qfun_le (by omega : 3 ≤ M) hlam
  obtain ⟨C_R, hCR, hR⟩ := norm_Rfun_le M hlam
  have hcont : Continuous (fun t : ℝ => gFun h sgn (t / T) * (‖Qfun M lam x t‖ * ‖Rfun M lam x t‖)) :=
    ((continuous_gFun h sgn).comp (continuous_id.div_const T)).mul
      ((continuous_Qfun (by omega) hlam hx).norm.mul (continuous_Rfun (by omega) hlam hx).norm)
  set K : ℝ := 4 * T⁻¹ ^ 2 * C_Q * C_R * x ^ (9 / 16 : ℝ)
  refine ((integrable_inv_one_add_sq.const_mul K).integrableOn).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 < t := ht
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gFun_nonneg hsgn _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
  have hg := gFun_le_sq (h := h) hsgn (t / T)
  have hQt := hQ x hx t
  have hRt := hR x hx t
  rw [abs_of_pos ht0] at hQt hRt
  have hlog : Real.log (2 + t) ≤ 1 + t := log_two_add_le_one_add ht0.le
  have hpow_x : x ^ (1 / 16 : ℝ) * x ^ (1 / 2 : ℝ) = x ^ (9 / 16 : ℝ) := by
    rw [← Real.rpow_add hx]; norm_num
  have hdec : t ^ 2 * (1 + t) / (1 + t) ^ M ≤ 2 * (1 + t ^ 2)⁻¹ := by
    have hge1 : (1 : ℝ) ≤ 1 + t := by linarith
    have h5 : (1 + t) ^ 5 ≤ (1 + t) ^ M := pow_le_pow_right₀ hge1 hM
    have hsq : 1 + t ^ 2 ≤ 2 * (1 + t) ^ 2 := by nlinarith
    have hnum : t ^ 2 * (1 + t) * (1 + t ^ 2) ≤ 2 * (1 + t) ^ M := by
      have h1 : t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith
      calc t ^ 2 * (1 + t) * (1 + t ^ 2)
          ≤ (1 + t) ^ 2 * (1 + t) * (2 * (1 + t) ^ 2) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) hsq (by positivity) (by positivity)
        _ = 2 * (1 + t) ^ 5 := by ring
        _ ≤ 2 * (1 + t) ^ M := by linarith
    rw [div_le_iff₀ (by positivity)]
    calc t ^ 2 * (1 + t) = t ^ 2 * (1 + t) * (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
      _ ≤ (2 * (1 + t) ^ M) * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hnum (by positivity)
      _ = 2 * (1 + t ^ 2)⁻¹ * (1 + t) ^ M := by ring
  calc gFun h sgn (t / T) * (‖Qfun M lam x t‖ * ‖Rfun M lam x t‖)
      ≤ (2 * (t / T) ^ 2) * ((C_Q * x ^ (1 / 16 : ℝ) * (1 + t)) * (C_R * x ^ (1 / 2 : ℝ) / (1 + t) ^ M)) := by
        refine mul_le_mul hg ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        exact mul_le_mul (hQt.trans (mul_le_mul_of_nonneg_left hlog (by positivity))) hRt
          (norm_nonneg _) (by positivity)
    _ = (2 * T⁻¹ ^ 2 * C_Q * C_R * (x ^ (1 / 16 : ℝ) * x ^ (1 / 2 : ℝ))) *
          (t ^ 2 * (1 + t) / (1 + t) ^ M) := by rw [div_eq_mul_inv, mul_pow]; ring
    _ = (2 * T⁻¹ ^ 2 * C_Q * C_R * x ^ (9 / 16 : ℝ)) * (t ^ 2 * (1 + t) / (1 + t) ^ M) := by rw [hpow_x]
    _ ≤ (2 * T⁻¹ ^ 2 * C_Q * C_R * x ^ (9 / 16 : ℝ)) * (2 * (1 + t ^ 2)⁻¹) :=
        mul_le_mul_of_nonneg_left hdec (by positivity)
    _ = K * (1 + t ^ 2)⁻¹ := by dsimp only [K]; ring

/-- Mixed pole estimate (Lee eq. (6.2)): for `M ≥ 5`, the mixed `Q * R` integral is `O(x^{-23/16})`. -/
theorem mixed_pole_integral_le {h M : ℕ} (hM : 5 ≤ M) {lam sgn : ℝ} (hlam : 1 < lam)
    (hsgn : |sgn| ≤ 1) :
    ∃ C_mix > 0, ∀ x : ℝ, 2 ≤ x →
      ∫ t in Set.Ioi (0 : ℝ),
        gFun h sgn (t / (2 * Real.pi * x)) * (‖Qfun M lam x t‖ * ‖Rfun M lam x t‖) ≤
          C_mix * x ^ (-(23 / 16 : ℝ)) := by
  obtain ⟨C_Q, hCQ, hQ⟩ := norm_Qfun_le (by omega : 3 ≤ M) hlam
  obtain ⟨C_R, hCR, hR⟩ := norm_Rfun_le M hlam
  set I_pos : ℝ := ∫ t in Set.Ioi (0 : ℝ), (1 + t ^ 2)⁻¹
  have hIpos_nn : 0 ≤ I_pos := integral_nonneg fun _ => by positivity
  set C_mix : ℝ := 4 * (2 * Real.pi)⁻¹ ^ 2 * C_Q * C_R * (I_pos + 1) + 1
  have hCmix_pos : 0 < C_mix := by positivity
  refine ⟨C_mix, hCmix_pos, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  set T : ℝ := 2 * Real.pi * x
  have hT0 : 0 < T := by positivity
  set K : ℝ := 4 * T⁻¹ ^ 2 * C_Q * C_R * x ^ (9 / 16 : ℝ)
  have hle : ∫ t in Set.Ioi (0 : ℝ),
        gFun h sgn (t / T) * (‖Qfun M lam x t‖ * ‖Rfun M lam x t‖) ≤ K * I_pos := by
    calc ∫ t in Set.Ioi (0 : ℝ), gFun h sgn (t / T) * (‖Qfun M lam x t‖ * ‖Rfun M lam x t‖)
        ≤ ∫ t in Set.Ioi (0 : ℝ), K * (1 + t ^ 2)⁻¹ := by
          refine MeasureTheory.setIntegral_mono_on (integrableOn_gFun_Qfun_Rfun hM hlam hsgn hx0)
            (integrable_inv_one_add_sq.const_mul K).integrableOn measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 < t := ht
          have hg := gFun_le_sq (h := h) hsgn (t / T)
          have hQt := hQ x hx0 t
          have hRt := hR x hx0 t
          rw [abs_of_pos ht0] at hQt hRt
          have hlog : Real.log (2 + t) ≤ 1 + t := log_two_add_le_one_add ht0.le
          have hpow_x : x ^ (1 / 16 : ℝ) * x ^ (1 / 2 : ℝ) = x ^ (9 / 16 : ℝ) := by
            rw [← Real.rpow_add hx0]; norm_num
          have hdec : t ^ 2 * (1 + t) / (1 + t) ^ M ≤ 2 * (1 + t ^ 2)⁻¹ := by
            have hge1 : (1 : ℝ) ≤ 1 + t := by linarith
            have h5 : (1 + t) ^ 5 ≤ (1 + t) ^ M := pow_le_pow_right₀ hge1 hM
            have hsq : 1 + t ^ 2 ≤ 2 * (1 + t) ^ 2 := by nlinarith
            have hnum : t ^ 2 * (1 + t) * (1 + t ^ 2) ≤ 2 * (1 + t) ^ M := by
              have h1 : t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith
              calc t ^ 2 * (1 + t) * (1 + t ^ 2)
                  ≤ (1 + t) ^ 2 * (1 + t) * (2 * (1 + t) ^ 2) := by
                    refine mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) hsq
                      (by positivity) (by positivity)
                _ = 2 * (1 + t) ^ 5 := by ring
                _ ≤ 2 * (1 + t) ^ M := by linarith
            rw [div_le_iff₀ (by positivity)]
            calc t ^ 2 * (1 + t) = t ^ 2 * (1 + t) * (1 + t ^ 2) * (1 + t ^ 2)⁻¹ := by
                  rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
              _ ≤ (2 * (1 + t) ^ M) * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hnum (by positivity)
              _ = 2 * (1 + t ^ 2)⁻¹ * (1 + t) ^ M := by ring
          calc gFun h sgn (t / T) * (‖Qfun M lam x t‖ * ‖Rfun M lam x t‖)
              ≤ (2 * (t / T) ^ 2) * ((C_Q * x ^ (1 / 16 : ℝ) * (1 + t)) * (C_R * x ^ (1 / 2 : ℝ) / (1 + t) ^ M)) := by
                refine mul_le_mul hg ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
                exact mul_le_mul (hQt.trans (mul_le_mul_of_nonneg_left hlog (by positivity))) hRt
                  (norm_nonneg _) (by positivity)
            _ = (2 * T⁻¹ ^ 2 * C_Q * C_R * x ^ (9 / 16 : ℝ)) * (t ^ 2 * (1 + t) / (1 + t) ^ M) := by
                rw [div_eq_mul_inv, mul_pow, ← hpow_x]; ring
            _ ≤ (2 * T⁻¹ ^ 2 * C_Q * C_R * x ^ (9 / 16 : ℝ)) * (2 * (1 + t ^ 2)⁻¹) :=
                mul_le_mul_of_nonneg_left hdec (by positivity)
            _ = K * (1 + t ^ 2)⁻¹ := by dsimp only [K]; ring
      _ = K * I_pos := integral_const_mul _ _
  have hK_eq : K = 4 * (2 * Real.pi)⁻¹ ^ 2 * C_Q * C_R * x ^ (-(23 / 16 : ℝ)) := by
    dsimp only [K, T]
    rw [mul_inv, mul_pow]
    have hxpow : x⁻¹ ^ 2 * x ^ (9 / 16 : ℝ) = x ^ (-(23 / 16 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_natCast (x ^ (-(1 : ℝ))) 2, ← Real.rpow_mul hx0.le,
        ← Real.rpow_add hx0]
      norm_num
    linear_combination (4 * (2 * Real.pi)⁻¹ ^ 2 * C_Q * C_R) * hxpow
  rw [hK_eq] at hle
  calc ∫ t in Set.Ioi (0 : ℝ), gFun h sgn (t / T) * (‖Qfun M lam x t‖ * ‖Rfun M lam x t‖)
      ≤ 4 * (2 * Real.pi)⁻¹ ^ 2 * C_Q * C_R * x ^ (-(23 / 16 : ℝ)) * I_pos := hle
    _ ≤ C_mix * x ^ (-(23 / 16 : ℝ)) := by
        dsimp only [C_mix]
        have hxnn : 0 ≤ x ^ (-(23 / 16 : ℝ)) := by positivity
        have hc : 0 ≤ 4 * (2 * Real.pi)⁻¹ ^ 2 * C_Q * C_R := by positivity
        nlinarith

end LeeRatiosPrimeCountEndpoint
