import Mathlib
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Setup

namespace Conjectures.Cuts.RefuteSI13V2

lemma hasDerivAt_e_comp {φ : ℝ → ℝ} {φ' x : ℝ} (hφ : HasDerivAt φ φ' x) :
    HasDerivAt (fun t => e (φ t)) (Complex.I * (φ' : ℂ) * e (φ x)) x := by
  unfold e
  have h1 : HasDerivAt (fun t => (φ t : ℂ)) (φ' : ℂ) x := hφ.ofReal_comp
  have h2 : HasDerivAt (fun t => Complex.I * (φ t : ℂ)) (Complex.I * (φ' : ℂ)) x :=
    h1.const_mul Complex.I
  have h3 := h2.cexp
  simpa [mul_comm] using h3

lemma hasDerivAt_ofReal_mul_complex {f : ℝ → ℝ} {g : ℝ → ℂ} {f' x : ℝ} {g' : ℂ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t => (f t : ℂ) * g t) ((f' : ℂ) * g x + (f x : ℂ) * g') x :=
  hf.ofReal_comp.mul hg

lemma neg_I_mul_e (x : ℝ) : (-Complex.I) * e x = e (x - Real.pi / 2) := by
  have h1 : e (-(Real.pi / 2)) = -Complex.I := by
    apply Complex.ext
    · simp [e_re, Real.cos_neg, Real.cos_pi_div_two]
    · simp [e_im, Real.sin_neg, Real.sin_pi_div_two]
  rw [← h1, ← e_add]
  congr 1
  ring

lemma hasDerivAt_const_mul_e_comp {φ : ℝ → ℝ} {φ' x : ℝ} (hφ : HasDerivAt φ φ' x) :
    HasDerivAt (fun t => (-Complex.I) * e (φ t)) ((φ' : ℂ) * e (φ x)) x := by
  have h1 : HasDerivAt (fun t => e (φ t - Real.pi / 2))
      (Complex.I * (φ' : ℂ) * e (φ x - Real.pi / 2)) x :=
    hasDerivAt_e_comp (hφ.sub_const (Real.pi / 2))
  have heq : (fun t => (-Complex.I) * e (φ t)) = (fun t => e (φ t - Real.pi / 2)) :=
    funext fun t => neg_I_mul_e (φ t)
  rw [heq]
  have hval : Complex.I * (φ' : ℂ) * e (φ x - Real.pi / 2) = (φ' : ℂ) * e (φ x) := by
    rw [← neg_I_mul_e]
    have hI : Complex.I * (-Complex.I) = 1 := by simp
    calc Complex.I * (φ' : ℂ) * (-Complex.I * e (φ x))
        = (Complex.I * (-Complex.I)) * ((φ' : ℂ) * e (φ x)) := by ring
      _ = (φ' : ℂ) * e (φ x) := by rw [hI, one_mul]
  rwa [hval] at h1

lemma ibp_oscillatory_step {a b : ℝ} (hab : a ≤ b)
    {g φ : ℝ → ℝ}
    (hg_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ g x)
    (hg'_cont : ContinuousOn (deriv g) (Set.Icc a b))
    (hφ_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ φ x)
    (hφ'_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (deriv φ) x)
    (hφ''_cont : ContinuousOn (deriv (deriv φ)) (Set.Icc a b))
    (hφ'_ne : ∀ x ∈ Set.Icc a b, deriv φ x ≠ 0) :
    ∫ x in a..b, (g x : ℂ) * e (φ x) =
      (((g b / deriv φ b : ℝ) : ℂ) * ((-Complex.I) * e (φ b)) -
       ((g a / deriv φ a : ℝ) : ℂ) * ((-Complex.I) * e (φ a))) -
      ∫ x in a..b, (((deriv g x / deriv φ x -
        g x * deriv (deriv φ) x / (deriv φ x) ^ 2 : ℝ) : ℂ) * ((-Complex.I) * e (φ x))) := by
  let q : ℝ → ℝ := fun x => g x / deriv φ x
  let q' : ℝ → ℝ := fun x => deriv g x / deriv φ x - g x * deriv (deriv φ) x / (deriv φ x) ^ 2
  have hq_deriv : ∀ x ∈ Set.Icc a b, HasDerivAt q (q' x) x := by
    intro x hx
    have h1 := (hg_diff x hx).hasDerivAt.div (hφ'_diff x hx).hasDerivAt (hφ'_ne x hx)
    have hval : (deriv g x * deriv φ x - g x * deriv (deriv φ) x) / (deriv φ x) ^ 2 = q' x := by
      dsimp only [q']
      have hne : deriv φ x ≠ 0 := hφ'_ne x hx
      field_simp
    rwa [hval] at h1
  have hF_deriv : ∀ x ∈ Set.Icc a b,
      HasDerivAt (fun t => (q t : ℂ) * ((-Complex.I) * e (φ t)))
        ((q' x : ℂ) * ((-Complex.I) * e (φ x)) + (g x : ℂ) * e (φ x)) x := by
    intro x hx
    have h1 := hasDerivAt_ofReal_mul_complex (hq_deriv x hx)
      (hasDerivAt_const_mul_e_comp (hφ_diff x hx).hasDerivAt)
    have hval : (q x : ℂ) * (((deriv φ x : ℝ) : ℂ) * e (φ x)) = (g x : ℂ) * e (φ x) := by
      dsimp only [q]
      have hne : deriv φ x ≠ 0 := hφ'_ne x hx
      have hmul : (g x / deriv φ x) * deriv φ x = g x := div_mul_cancel₀ _ hne
      calc ((g x / deriv φ x : ℝ) : ℂ) * (((deriv φ x : ℝ) : ℂ) * e (φ x))
          = (((g x / deriv φ x) * deriv φ x : ℝ) : ℂ) * e (φ x) := by push_cast; ring
        _ = (g x : ℂ) * e (φ x) := by rw [hmul]
    rwa [hval] at h1
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun x hx => (hg_diff x hx).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := fun x hx => (hφ_diff x hx).continuousAt.continuousWithinAt
  have hφ'_cont : ContinuousOn (deriv φ) (Set.Icc a b) := fun x hx => (hφ'_diff x hx).continuousAt.continuousWithinAt
  have he_cont : ContinuousOn (fun x => e (φ x)) (Set.Icc a b) := by
    unfold e
    exact Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hφ_cont))
  have hint1 : IntervalIntegrable (fun x => (g x : ℂ) * e (φ x)) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact (Complex.continuous_ofReal.comp_continuousOn hg_cont).mul he_cont
  have hq'_cont : ContinuousOn q' (Set.Icc a b) := by
    dsimp only [q']
    exact (hg'_cont.div hφ'_cont hφ'_ne).sub
      ((hg_cont.mul hφ''_cont).div (hφ'_cont.pow 2) fun x hx => pow_ne_zero 2 (hφ'_ne x hx))
  have hint2 : IntervalIntegrable (fun x => (q' x : ℂ) * ((-Complex.I) * e (φ x))) MeasureTheory.volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact (Complex.continuous_ofReal.comp_continuousOn hq'_cont).mul (continuousOn_const.mul he_cont)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => (q t : ℂ) * ((-Complex.I) * e (φ t)))
    (f' := fun x => (q' x : ℂ) * ((-Complex.I) * e (φ x)) + (g x : ℂ) * e (φ x))
    (fun x hx => by rw [Set.uIcc_of_le hab] at hx; exact hF_deriv x hx)
    (hint2.add hint1)
  rw [intervalIntegral.integral_add hint2 hint1] at hftc
  have hgoal : ∫ x in a..b, (g x : ℂ) * e (φ x) =
      ((q b : ℂ) * ((-Complex.I) * e (φ b)) - (q a : ℂ) * ((-Complex.I) * e (φ a))) -
      ∫ x in a..b, (q' x : ℂ) * ((-Complex.I) * e (φ x)) := by
    exact eq_sub_of_add_eq' hftc
  exact hgoal

lemma ibp_oscillatory_bound_monotone {a b m M0 M1 : ℝ} (hab : a ≤ b)
    (hm : 0 < m) (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    {g φ : ℝ → ℝ}
    (hg_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ g x)
    (hg'_cont : ContinuousOn (deriv g) (Set.Icc a b))
    (hφ_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ φ x)
    (hφ'_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (deriv φ) x)
    (hφ''_cont : ContinuousOn (deriv (deriv φ)) (Set.Icc a b))
    (hφ''_neg : ∀ x ∈ Set.Icc a b, deriv (deriv φ) x ≤ 0)
    (hφ'_ge : ∀ x ∈ Set.Icc a b, m ≤ |deriv φ x|)
    (hg_le : ∀ x ∈ Set.Icc a b, |g x| ≤ M0)
    (hg'_le : ∀ x ∈ Set.Icc a b, |deriv g x| ≤ M1) :
    ‖∫ x in a..b, (g x : ℂ) * e (φ x)‖ ≤ 4 * M0 / m + M1 * (b - a) / m := by
  have hφ'_ne : ∀ x ∈ Set.Icc a b, deriv φ x ≠ 0 := by
    intro x hx h0
    have := hφ'_ge x hx
    rw [h0, abs_zero] at this
    linarith
  have hstep := ibp_oscillatory_step hab hg_diff hg'_cont hφ_diff hφ'_diff hφ''_cont hφ'_ne
  rw [hstep]
  have hnorm_ie : ∀ x : ℝ, ‖(-Complex.I) * e (φ x)‖ = 1 := by
    intro x; rw [norm_mul, norm_neg, Complex.norm_I, norm_e, mul_one]
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hbd_b : ‖((g b / deriv φ b : ℝ) : ℂ) * ((-Complex.I) * e (φ b))‖ ≤ M0 / m := by
    rw [norm_mul, hnorm_ie, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div]
    exact div_le_div₀ hM0 (hg_le b hb_mem) hm (hφ'_ge b hb_mem)
  have hbd_a : ‖((g a / deriv φ a : ℝ) : ℂ) * ((-Complex.I) * e (φ a))‖ ≤ M0 / m := by
    rw [norm_mul, hnorm_ie, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div]
    exact div_le_div₀ hM0 (hg_le a ha_mem) hm (hφ'_ge a ha_mem)
  have hφ'_cont : ContinuousOn (deriv φ) (Set.Icc a b) := fun x hx => (hφ'_diff x hx).continuousAt.continuousWithinAt
  have hinv_int : ∫ x in a..b, (-deriv (deriv φ) x) / (deriv φ x) ^ 2 =
      (deriv φ b)⁻¹ - (deriv φ a)⁻¹ := by
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t => (deriv φ t)⁻¹) ((-deriv (deriv φ) x) / (deriv φ x) ^ 2) x := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      exact (hφ'_diff x hx).hasDerivAt.inv (hφ'_ne x hx)
    have hcont : ContinuousOn (fun x => (-deriv (deriv φ) x) / (deriv φ x) ^ 2) (Set.Icc a b) :=
      hφ''_cont.neg.div (hφ'_cont.pow 2) fun x hx => pow_ne_zero 2 (hφ'_ne x hx)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (by apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hab])
  have hinv_le : (deriv φ b)⁻¹ - (deriv φ a)⁻¹ ≤ 2 / m := by
    have h1 : |(deriv φ b)⁻¹| ≤ 1 / m := by
      rw [abs_inv, one_div]; exact inv_anti₀ hm (hφ'_ge b hb_mem)
    have h2 : |(deriv φ a)⁻¹| ≤ 1 / m := by
      rw [abs_inv, one_div]; exact inv_anti₀ hm (hφ'_ge a ha_mem)
    have h12 : 1 / m + 1 / m = 2 / m := by ring
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
  have hint_norm : ‖∫ x in a..b, (((deriv g x / deriv φ x -
      g x * deriv (deriv φ) x / (deriv φ x) ^ 2 : ℝ) : ℂ) * ((-Complex.I) * e (φ x)))‖ ≤
      M1 * (b - a) / m + 2 * M0 / m := by
    have hpt : ∀ x ∈ Set.Icc a b,
        ‖(((deriv g x / deriv φ x -
          g x * deriv (deriv φ) x / (deriv φ x) ^ 2 : ℝ) : ℂ) * ((-Complex.I) * e (φ x)))‖ ≤
        M1 / m + M0 * ((-deriv (deriv φ) x) / (deriv φ x) ^ 2) := by
      intro x hx
      rw [norm_mul, hnorm_ie, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |deriv g x / deriv φ x| ≤ M1 / m := by
        rw [abs_div]; exact div_le_div₀ hM1 (hg'_le x hx) hm (hφ'_ge x hx)
      have h2 : |g x * deriv (deriv φ) x / (deriv φ x) ^ 2| ≤
          M0 * ((-deriv (deriv φ) x) / (deriv φ x) ^ 2) := by
        rw [abs_div, abs_mul, abs_pow, sq_abs, abs_of_nonpos (hφ''_neg x hx)]
        have h3 : |g x| * (-deriv (deriv φ) x) / (deriv φ x) ^ 2 =
            |g x| * ((-deriv (deriv φ) x) / (deriv φ x) ^ 2) := by ring
        rw [h3]
        exact mul_le_mul_of_nonneg_right (hg_le x hx)
          (div_nonneg (neg_nonneg.mpr (hφ''_neg x hx)) (sq_nonneg _))
      have htri : |deriv g x / deriv φ x - g x * deriv (deriv φ) x / (deriv φ x) ^ 2| ≤
          |deriv g x / deriv φ x| + |g x * deriv (deriv φ) x / (deriv φ x) ^ 2| :=
        abs_sub _ _
      linarith
    have hcont_rhs : ContinuousOn (fun x => M1 / m + M0 * ((-deriv (deriv φ) x) / (deriv φ x) ^ 2)) (Set.Icc a b) :=
      continuousOn_const.add (continuousOn_const.mul
        (hφ''_cont.neg.div (hφ'_cont.pow 2) fun x hx => pow_ne_zero 2 (hφ'_ne x hx)))
    have hle1 : ‖∫ x in a..b, (((deriv g x / deriv φ x -
        g x * deriv (deriv φ) x / (deriv φ x) ^ 2 : ℝ) : ℂ) * ((-Complex.I) * e (φ x)))‖ ≤
        ∫ x in a..b, (M1 / m + M0 * ((-deriv (deriv φ) x) / (deriv φ x) ^ 2)) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hab _
        (by apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hab])
      filter_upwards with x hx
      exact hpt x ⟨le_of_lt hx.1, hx.2⟩
    have hcont_inv : ContinuousOn (fun x => (-deriv (deriv φ) x) / (deriv φ x) ^ 2) (Set.Icc a b) :=
      hφ''_cont.neg.div (hφ'_cont.pow 2) fun x hx => pow_ne_zero 2 (hφ'_ne x hx)
    have heval : ∫ x in a..b, (M1 / m + M0 * ((-deriv (deriv φ) x) / (deriv φ x) ^ 2)) =
        (b - a) * (M1 / m) + M0 * ((deriv φ b)⁻¹ - (deriv φ a)⁻¹) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((by apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hab] :
          IntervalIntegrable (fun x => (-deriv (deriv φ) x) / (deriv φ x) ^ 2) MeasureTheory.volume a b).const_mul M0)]
      rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul, hinv_int]
    rw [heval] at hle1
    have hM0_mul : M0 * ((deriv φ b)⁻¹ - (deriv φ a)⁻¹) ≤ M0 * (2 / m) :=
      mul_le_mul_of_nonneg_left hinv_le hM0
    have h1 : (b - a) * (M1 / m) = M1 * (b - a) / m := by ring
    have h2 : M0 * (2 / m) = 2 * M0 / m := by ring
    linarith
  have htri1 := norm_sub_le
    (((g b / deriv φ b : ℝ) : ℂ) * ((-Complex.I) * e (φ b)) -
     ((g a / deriv φ a : ℝ) : ℂ) * ((-Complex.I) * e (φ a)))
    (∫ x in a..b, (((deriv g x / deriv φ x -
      g x * deriv (deriv φ) x / (deriv φ x) ^ 2 : ℝ) : ℂ) * ((-Complex.I) * e (φ x))))
  have htri2 := norm_sub_le
    (((g b / deriv φ b : ℝ) : ℂ) * ((-Complex.I) * e (φ b)))
    (((g a / deriv φ a : ℝ) : ℂ) * ((-Complex.I) * e (φ a)))
  have h4 : M0 / m + M0 / m + 2 * M0 / m = 4 * M0 / m := by ring
  linarith

-- Monotone-amplitude variant: when g is monotone on [a, b] (deriv g >= 0) or antitone (deriv g <= 0),
-- we replace M1 * (b - a) by |g b - g a|!
lemma ibp_oscillatory_bound_signed_deriv {a b m M0 : ℝ} (hab : a ≤ b)
    (hm : 0 < m) (hM0 : 0 ≤ M0)
    {g φ : ℝ → ℝ}
    (hg_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ g x)
    (hg'_cont : ContinuousOn (deriv g) (Set.Icc a b))
    (hφ_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ φ x)
    (hφ'_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (deriv φ) x)
    (hφ''_cont : ContinuousOn (deriv (deriv φ)) (Set.Icc a b))
    (hφ''_neg : ∀ x ∈ Set.Icc a b, deriv (deriv φ) x ≤ 0)
    (hφ'_ge : ∀ x ∈ Set.Icc a b, m ≤ |deriv φ x|)
    (hg_le : ∀ x ∈ Set.Icc a b, |g x| ≤ M0)
    (hg'_sign : (∀ x ∈ Set.Icc a b, 0 ≤ deriv g x) ∨ (∀ x ∈ Set.Icc a b, deriv g x ≤ 0)) :
    ‖∫ x in a..b, (g x : ℂ) * e (φ x)‖ ≤ 4 * M0 / m + |g b - g a| / m := by
  have hφ'_ne : ∀ x ∈ Set.Icc a b, deriv φ x ≠ 0 := by
    intro x hx h0
    have := hφ'_ge x hx
    rw [h0, abs_zero] at this
    linarith
  have hstep := ibp_oscillatory_step hab hg_diff hg'_cont hφ_diff hφ'_diff hφ''_cont hφ'_ne
  rw [hstep]
  have hnorm_ie : ∀ x : ℝ, ‖(-Complex.I) * e (φ x)‖ = 1 := by
    intro x; rw [norm_mul, norm_neg, Complex.norm_I, norm_e, mul_one]
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨hab, le_rfl⟩
  have hbd_b : ‖((g b / deriv φ b : ℝ) : ℂ) * ((-Complex.I) * e (φ b))‖ ≤ M0 / m := by
    rw [norm_mul, hnorm_ie, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div]
    exact div_le_div₀ hM0 (hg_le b hb_mem) hm (hφ'_ge b hb_mem)
  have hbd_a : ‖((g a / deriv φ a : ℝ) : ℂ) * ((-Complex.I) * e (φ a))‖ ≤ M0 / m := by
    rw [norm_mul, hnorm_ie, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div]
    exact div_le_div₀ hM0 (hg_le a ha_mem) hm (hφ'_ge a ha_mem)
  have hφ'_cont : ContinuousOn (deriv φ) (Set.Icc a b) := fun x hx => (hφ'_diff x hx).continuousAt.continuousWithinAt
  have hinv_int : ∫ x in a..b, (-deriv (deriv φ) x) / (deriv φ x) ^ 2 =
      (deriv φ b)⁻¹ - (deriv φ a)⁻¹ := by
    have hderiv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt (fun t => (deriv φ t)⁻¹) ((-deriv (deriv φ) x) / (deriv φ x) ^ 2) x := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      exact (hφ'_diff x hx).hasDerivAt.inv (hφ'_ne x hx)
    have hcont : ContinuousOn (fun x => (-deriv (deriv φ) x) / (deriv φ x) ^ 2) (Set.Icc a b) :=
      hφ''_cont.neg.div (hφ'_cont.pow 2) fun x hx => pow_ne_zero 2 (hφ'_ne x hx)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (by apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hab])
  have hinv_le : (deriv φ b)⁻¹ - (deriv φ a)⁻¹ ≤ 2 / m := by
    have h1 : |(deriv φ b)⁻¹| ≤ 1 / m := by
      rw [abs_inv, one_div]; exact inv_anti₀ hm (hφ'_ge b hb_mem)
    have h2 : |(deriv φ a)⁻¹| ≤ 1 / m := by
      rw [abs_inv, one_div]; exact inv_anti₀ hm (hφ'_ge a ha_mem)
    have h12 : 1 / m + 1 / m = 2 / m := by ring
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
  have hint_g' : ∫ x in a..b, |deriv g x| = |g b - g a| := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := g) (f' := deriv g)
      (fun x hx => by rw [Set.uIcc_of_le hab] at hx; exact (hg_diff x hx).hasDerivAt)
      (by apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hab])
    rcases hg'_sign with hnn | hnp
    · have hcongr : ∫ x in a..b, |deriv g x| = ∫ x in a..b, deriv g x := by
        apply intervalIntegral.integral_congr
        intro x hx; rw [Set.uIcc_of_le hab] at hx; exact abs_of_nonneg (hnn x hx)
      rw [hcongr, hftc]
      have hge0 : 0 ≤ g b - g a := by
        rw [← hftc]
        exact intervalIntegral.integral_nonneg hab (fun x hx => hnn x hx)
      exact (abs_of_nonneg hge0).symm
    · have hcongr : ∫ x in a..b, |deriv g x| = ∫ x in a..b, -deriv g x := by
        apply intervalIntegral.integral_congr
        intro x hx; rw [Set.uIcc_of_le hab] at hx; exact abs_of_nonpos (hnp x hx)
      rw [hcongr, intervalIntegral.integral_neg, hftc]
      have hle0 : g b - g a ≤ 0 := by
        have hpos : 0 ≤ ∫ x in a..b, -deriv g x :=
          intervalIntegral.integral_nonneg hab (fun x hx => neg_nonneg.mpr (hnp x hx))
        rw [intervalIntegral.integral_neg, hftc] at hpos
        linarith
      exact (abs_of_nonpos hle0).symm
  have hint_norm : ‖∫ x in a..b, (((deriv g x / deriv φ x -
      g x * deriv (deriv φ) x / (deriv φ x) ^ 2 : ℝ) : ℂ) * ((-Complex.I) * e (φ x)))‖ ≤
      |g b - g a| / m + 2 * M0 / m := by
    have hpt : ∀ x ∈ Set.Icc a b,
        ‖(((deriv g x / deriv φ x -
          g x * deriv (deriv φ) x / (deriv φ x) ^ 2 : ℝ) : ℂ) * ((-Complex.I) * e (φ x)))‖ ≤
        |deriv g x| / m + M0 * ((-deriv (deriv φ) x) / (deriv φ x) ^ 2) := by
      intro x hx
      rw [norm_mul, hnorm_ie, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have h1 : |deriv g x / deriv φ x| ≤ |deriv g x| / m := by
        rw [abs_div]; exact div_le_div₀ (abs_nonneg _) le_rfl hm (hφ'_ge x hx)
      have h2 : |g x * deriv (deriv φ) x / (deriv φ x) ^ 2| ≤
          M0 * ((-deriv (deriv φ) x) / (deriv φ x) ^ 2) := by
        rw [abs_div, abs_mul, abs_pow, sq_abs, abs_of_nonpos (hφ''_neg x hx)]
        have h3 : |g x| * (-deriv (deriv φ) x) / (deriv φ x) ^ 2 =
            |g x| * ((-deriv (deriv φ) x) / (deriv φ x) ^ 2) := by ring
        rw [h3]
        exact mul_le_mul_of_nonneg_right (hg_le x hx)
          (div_nonneg (neg_nonneg.mpr (hφ''_neg x hx)) (sq_nonneg _))
      have htri : |deriv g x / deriv φ x - g x * deriv (deriv φ) x / (deriv φ x) ^ 2| ≤
          |deriv g x / deriv φ x| + |g x * deriv (deriv φ) x / (deriv φ x) ^ 2| :=
        abs_sub _ _
      linarith
    have hcont_g' : ContinuousOn (fun x => |deriv g x| / m) (Set.Icc a b) :=
      hg'_cont.abs.div_const m
    have hcont_inv : ContinuousOn (fun x => (-deriv (deriv φ) x) / (deriv φ x) ^ 2) (Set.Icc a b) :=
      hφ''_cont.neg.div (hφ'_cont.pow 2) fun x hx => pow_ne_zero 2 (hφ'_ne x hx)
    have hle1 : ‖∫ x in a..b, (((deriv g x / deriv φ x -
        g x * deriv (deriv φ) x / (deriv φ x) ^ 2 : ℝ) : ℂ) * ((-Complex.I) * e (φ x)))‖ ≤
        ∫ x in a..b, (|deriv g x| / m + M0 * ((-deriv (deriv φ) x) / (deriv φ x) ^ 2)) := by
      apply intervalIntegral.norm_integral_le_of_norm_le hab _
        (by apply ContinuousOn.intervalIntegrable; rw [Set.uIcc_of_le hab]; exact hcont_g'.add (continuousOn_const.mul hcont_inv))
      filter_upwards with x hx
      exact hpt x ⟨le_of_lt hx.1, hx.2⟩
    have heval : ∫ x in a..b, (|deriv g x| / m + M0 * ((-deriv (deriv φ) x) / (deriv φ x) ^ 2)) =
        |g b - g a| / m + M0 * ((deriv φ b)⁻¹ - (deriv φ a)⁻¹) := by
      rw [intervalIntegral.integral_add
        (by apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hab])
        ((by apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hab] :
          IntervalIntegrable (fun x => (-deriv (deriv φ) x) / (deriv φ x) ^ 2) MeasureTheory.volume a b).const_mul M0)]
      rw [intervalIntegral.integral_div, hint_g', intervalIntegral.integral_const_mul, hinv_int]
    rw [heval] at hle1
    have hM0_mul : M0 * ((deriv φ b)⁻¹ - (deriv φ a)⁻¹) ≤ M0 * (2 / m) :=
      mul_le_mul_of_nonneg_left hinv_le hM0
    have h2 : M0 * (2 / m) = 2 * M0 / m := by ring
    linarith
  have htri1 := norm_sub_le
    (((g b / deriv φ b : ℝ) : ℂ) * ((-Complex.I) * e (φ b)) -
     ((g a / deriv φ a : ℝ) : ℂ) * ((-Complex.I) * e (φ a)))
    (∫ x in a..b, (((deriv g x / deriv φ x -
      g x * deriv (deriv φ) x / (deriv φ x) ^ 2 : ℝ) : ℂ) * ((-Complex.I) * e (φ x))))
  have htri2 := norm_sub_le
    (((g b / deriv φ b : ℝ) : ℂ) * ((-Complex.I) * e (φ b)))
    (((g a / deriv φ a : ℝ) : ℂ) * ((-Complex.I) * e (φ a)))
  have h4 : M0 / m + M0 / m + 2 * M0 / m = 4 * M0 / m := by ring
  linarith

-- Fresnel integral limit via integral_gaussian_complex
lemma fresnel_tail_bound {M eps : ℝ} (hM : 0 < M) (heps : 0 < eps) :
    ∀ N : ℝ, M ≤ N →
      ‖∫ t in M..N, Complex.exp (-(((eps : ℂ) + Complex.I) * (t : ℂ) ^ 2))‖ ≤ 3 / M := by
  intro N hMN
  have hcongr : ∫ t in M..N, Complex.exp (-(((eps : ℂ) + Complex.I) * (t : ℂ) ^ 2)) =
      ∫ t in M..N, ((Real.exp (-(eps * t ^ 2)) : ℝ) : ℂ) * e (-(t ^ 2)) := by
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    unfold e
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hcongr]
  have hg_diff : ∀ x ∈ Set.Icc M N, DifferentiableAt ℝ (fun t => Real.exp (-(eps * t ^ 2))) x := by
    intro x _
    exact ((differentiableAt_id.pow 2).const_mul eps).neg.exp
  have hg_deriv : ∀ x : ℝ, deriv (fun t => Real.exp (-(eps * t ^ 2))) x =
      -(2 * eps * x) * Real.exp (-(eps * x ^ 2)) := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => -(eps * t ^ 2)) (-(2 * eps * x)) x := by
      have h := ((hasDerivAt_pow 2 x).const_mul eps).neg
      convert h using 1
      ring
    simpa [mul_comm] using h1.exp.deriv
  have hg'_cont : ContinuousOn (deriv (fun t => Real.exp (-(eps * t ^ 2)))) (Set.Icc M N) := by
    have heq : deriv (fun t => Real.exp (-(eps * t ^ 2))) =
        fun x => -(2 * eps * x) * Real.exp (-(eps * x ^ 2)) := funext hg_deriv
    rw [heq]
    exact (((continuous_const.mul continuous_id).neg).mul
      (Real.continuous_exp.comp ((continuous_const.mul (continuous_pow 2)).neg))).continuousOn
  have hφ_deriv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => -(t ^ 2)) (-(2 * x)) x := by
    intro x
    have h := (hasDerivAt_pow 2 x).neg
    convert h using 1
    ring
  have hφ'_eq : deriv (fun t : ℝ => -(t ^ 2)) = fun x => -(2 * x) := funext fun x => (hφ_deriv x).deriv
  have hφ''_eq : deriv (deriv (fun t : ℝ => -(t ^ 2))) = fun _ => -(2 : ℝ) := by
    rw [hφ'_eq]
    funext x
    have h : HasDerivAt (fun t : ℝ => -(2 * t)) (-2) x := by
      have h1 : HasDerivAt (fun t : ℝ => (-2 : ℝ) * t) ((-2 : ℝ) * 1) x :=
        (hasDerivAt_id x).const_mul (-2)
      have hfun : (fun t : ℝ => (-2 : ℝ) * t) = (fun t : ℝ => -(2 * t)) := funext fun t => by ring
      rw [hfun, mul_one] at h1
      exact h1
    exact h.deriv
  have hbd := ibp_oscillatory_bound_signed_deriv hMN (m := 2 * M) (M0 := 1)
    (by positivity) (by norm_num)
    hg_diff hg'_cont
    (fun x _ => (hφ_deriv x).differentiableAt)
    (fun x _ => by rw [hφ'_eq]; exact ((differentiableAt_id).const_mul 2).neg)
    (by rw [hφ''_eq]; exact continuousOn_const)
    (fun x _ => by rw [hφ''_eq]; norm_num)
    (fun x hx => by
      rw [hφ'_eq, abs_neg, abs_of_pos (by linarith [hx.1] : 0 < 2 * x)]
      linarith [hx.1])
    (fun x _ => by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
    (Or.inr fun x hx => by
      rw [hg_deriv]
      have h1 : 0 ≤ 2 * eps * x := by nlinarith [hx.1]
      have h2 : 0 ≤ Real.exp (-(eps * x ^ 2)) := le_of_lt (Real.exp_pos _)
      nlinarith)
  have hdiff_le : |Real.exp (-(eps * N ^ 2)) - Real.exp (-(eps * M ^ 2))| ≤ 1 := by
    have h1 : 0 < Real.exp (-(eps * N ^ 2)) := Real.exp_pos _
    have h2 : Real.exp (-(eps * N ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg N])
    have h3 : 0 < Real.exp (-(eps * M ^ 2)) := Real.exp_pos _
    have h4 : Real.exp (-(eps * M ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg M])
    rw [abs_le]; constructor <;> linarith
  have h5 : |Real.exp (-(eps * N ^ 2)) - Real.exp (-(eps * M ^ 2))| / (2 * M) ≤ 1 / (2 * M) :=
    div_le_div_of_nonneg_right hdiff_le (by positivity)
  have h6 : 4 * (1 : ℝ) / (2 * M) + 1 / (2 * M) = 5 / (2 * M) := by ring
  have h7 : 5 / (2 * M) ≤ 3 / M := by
    have : (5 : ℝ) / 2 ≤ 3 := by norm_num
    have h8 : 5 / (2 * M) = (5 / 2) / M := by ring
    rw [h8]
    exact div_le_div_of_nonneg_right this (le_of_lt hM)
  linarith

lemma cpow_pi_div_I_half :
    ((Real.pi : ℂ) / Complex.I) ^ (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) * e (-(Real.pi / 4)) := by
  have hne : (Real.pi : ℂ) / Complex.I ≠ 0 := by
    apply div_ne_zero
    · exact_mod_cast ne_of_gt Real.pi_pos
    · exact Complex.I_ne_zero
  rw [Complex.cpow_def_of_ne_zero hne, Complex.log]
  have hnorm : ‖(Real.pi : ℂ) / Complex.I‖ = Real.pi := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, div_one]
  have harg : Complex.arg ((Real.pi : ℂ) / Complex.I) = -(Real.pi / 2) := by
    rw [Complex.arg_eq_neg_pi_div_two_iff]
    constructor
    · simp
    · simp [Real.pi_pos]
  rw [hnorm, harg]
  have hexp : ((Real.log Real.pi : ℂ) + (-(Real.pi / 2) : ℝ) * Complex.I) * (1 / 2 : ℂ) =
      ((Real.log Real.pi / 2 : ℝ) : ℂ) + Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, ← Complex.ofReal_exp]
  have hsqrt : Real.exp (Real.log Real.pi / 2) = Real.sqrt Real.pi := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos Real.pi_pos]
    congr 1; ring
  rw [hsqrt]
  rfl

lemma fresnel_bound {M : ℝ} (hM : 0 < M) :
    ‖(∫ t in (-M)..M, e (-(t ^ 2))) - (Real.sqrt Real.pi : ℂ) * e (-(Real.pi / 4))‖ ≤ 7 / M := by
  let η : ℝ := 1 / M
  have hη : 0 < η := by positivity
  -- Continuity of b -> (π / b)^(1/2) at b = I
  have hcont_cpow : ContinuousAt (fun b : ℂ => ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ)) Complex.I := by
    have him : ((Real.pi : ℂ) / Complex.I).im ≠ 0 := by simp
    exact (continuousAt_cpow_const (Or.inr him)).comp
      (continuousAt_const.div continuousAt_id Complex.I_ne_zero)
  have hcont_eps : ContinuousAt (fun eps : ℝ => ((Real.pi : ℂ) / ((eps : ℂ) + Complex.I)) ^ (1 / 2 : ℂ)) 0 := by
    have h1 : ContinuousAt (fun eps : ℝ => (eps : ℂ) + Complex.I) 0 :=
      Complex.continuous_ofReal.continuousAt.add continuousAt_const
    exact ContinuousAt.comp (g := fun b : ℂ => ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ))
      (f := fun eps : ℝ => (eps : ℂ) + Complex.I) (by simpa using hcont_cpow) h1
  rw [Metric.continuousAt_iff] at hcont_eps
  rcases hcont_eps (η / 2) (by positivity) with ⟨δ1, hδ1, hδ1_spec⟩
  let eps : ℝ := min (δ1 / 2) (η / (4 * M ^ 3 + 1))
  have heps_pos : 0 < eps := lt_min (by positivity) (by positivity)
  have hcpow_close : ‖((Real.pi : ℂ) / ((eps : ℂ) + Complex.I)) ^ (1 / 2 : ℂ) -
      (Real.sqrt Real.pi : ℂ) * e (-(Real.pi / 4))‖ ≤ η / 2 := by
    have h1 := hδ1_spec (x := eps) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos heps_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
    rw [Complex.ofReal_zero, zero_add, cpow_pi_div_I_half, dist_eq_norm] at h1
    exact le_of_lt h1
  let b : ℂ := (eps : ℂ) + Complex.I
  have hb_re : 0 < b.re := by simp [b, heps_pos]
  have hgauss : ∫ x : ℝ, Complex.exp (-b * (x : ℂ) ^ 2) = ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) :=
    integral_gaussian_complex hb_re
  have hint_b : MeasureTheory.Integrable (fun x : ℝ => Complex.exp (-b * (x : ℂ) ^ 2)) :=
    integrable_cexp_neg_mul_sq hb_re
  -- Compare ∫_{-M}^M e(-t^2) with ∫_{-M}^M exp(-b * t^2)
  have hcore_close : ‖(∫ t in (-M)..M, e (-(t ^ 2))) -
      (∫ t in (-M)..M, Complex.exp (-b * (t : ℂ) ^ 2))‖ ≤ η / 2 := by
    have hcont1 : Continuous (fun t : ℝ => e (-(t ^ 2))) := by
      unfold e
      exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_pow 2).neg))
    have hcont2 : Continuous (fun t : ℝ => Complex.exp (-b * (t : ℂ) ^ 2)) :=
      Complex.continuous_exp.comp (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_id).pow 2))
    rw [← intervalIntegral.integral_sub
      (hcont1.intervalIntegrable (μ := MeasureTheory.volume) (-M) M)
      (hcont2.intervalIntegrable (μ := MeasureTheory.volume) (-M) M)]
    have hpt : ∀ t ∈ Set.uIoc (-M) M,
        ‖e (-(t ^ 2)) - Complex.exp (-b * (t : ℂ) ^ 2)‖ ≤ eps * M ^ 2 := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      have hfac : e (-(t ^ 2)) - Complex.exp (-b * (t : ℂ) ^ 2) =
          e (-(t ^ 2)) * (1 - ((Real.exp (-(eps * t ^ 2)) : ℝ) : ℂ)) := by
        unfold e
        rw [mul_sub, mul_one, Complex.ofReal_exp, ← Complex.exp_add]
        congr 2
        dsimp only [b]; push_cast; ring
      rw [hfac, norm_mul, norm_e, one_mul]
      have hreal : (1 : ℂ) - ((Real.exp (-(eps * t ^ 2)) : ℝ) : ℂ) =
          ((1 - Real.exp (-(eps * t ^ 2)) : ℝ) : ℂ) := by push_cast; ring
      rw [hreal, Complex.norm_real, Real.norm_eq_abs]
      have h1 : Real.exp (-(eps * t ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
      have h2 : 1 - eps * t ^ 2 ≤ Real.exp (-(eps * t ^ 2)) := by
        have := Real.add_one_le_exp (-(eps * t ^ 2)); linarith
      rw [abs_of_nonneg (by linarith)]
      have ht2 : t ^ 2 ≤ M ^ 2 := by nlinarith [ht.1, ht.2]
      nlinarith
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |M - (-M)| = 2 * M := by rw [abs_of_pos (by linarith)]; ring
    rw [hlen] at hle
    have hmul : eps * M ^ 2 * (2 * M) ≤ η / 2 := by
      have h1 : eps ≤ η / (4 * M ^ 3 + 1) := min_le_right _ _
      have h2 : eps * (2 * M ^ 3) ≤ (η / (4 * M ^ 3 + 1)) * (2 * M ^ 3) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h3 : (η / (4 * M ^ 3 + 1)) * (2 * M ^ 3) ≤ η / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      linarith [show eps * M ^ 2 * (2 * M) = eps * (2 * M ^ 3) by ring]
    exact le_trans hle hmul
  -- Compare ∫_{-M}^M exp(-b * t^2) with ∫_{-∞}^∞ exp(-b * t^2)
  have htail_close : ‖(∫ t in (-M)..M, Complex.exp (-b * (t : ℂ) ^ 2)) -
      (∫ t : ℝ, Complex.exp (-b * (t : ℂ) ^ 2))‖ ≤ 6 / M := by
    have htend : Filter.Tendsto (fun N : ℝ => ∫ t in (-N)..N, Complex.exp (-b * (t : ℂ) ^ 2))
        Filter.atTop (nhds (∫ t : ℝ, Complex.exp (-b * (t : ℂ) ^ 2))) :=
      MeasureTheory.intervalIntegral_tendsto_integral hint_b Filter.tendsto_neg_atTop_atBot Filter.tendsto_id
    have hnorm_tend : Filter.Tendsto
        (fun N : ℝ => ‖(∫ t in (-M)..M, Complex.exp (-b * (t : ℂ) ^ 2)) -
          (∫ t in (-N)..N, Complex.exp (-b * (t : ℂ) ^ 2))‖)
        Filter.atTop
        (nhds ‖(∫ t in (-M)..M, Complex.exp (-b * (t : ℂ) ^ 2)) -
          (∫ t : ℝ, Complex.exp (-b * (t : ℂ) ^ 2))‖) :=
      (tendsto_const_nhds.sub htend).norm
    apply le_of_tendsto hnorm_tend
    filter_upwards [Filter.eventually_ge_atTop M] with N hMN
    have hcont2 : Continuous (fun t : ℝ => Complex.exp (-b * (t : ℂ) ^ 2)) :=
      Complex.continuous_exp.comp (continuous_const.mul ((Complex.continuous_ofReal.comp continuous_id).pow 2))
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont2.intervalIntegrable (μ := MeasureTheory.volume) (-N) (-M))
      (hcont2.intervalIntegrable (μ := MeasureTheory.volume) (-M) M)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont2.intervalIntegrable (μ := MeasureTheory.volume) (-N) M)
      (hcont2.intervalIntegrable (μ := MeasureTheory.volume) M N)
    have hdiff : (∫ t in (-M)..M, Complex.exp (-b * (t : ℂ) ^ 2)) -
        (∫ t in (-N)..N, Complex.exp (-b * (t : ℂ) ^ 2)) =
        -((∫ t in (-N)..(-M), Complex.exp (-b * (t : ℂ) ^ 2)) +
          (∫ t in M..N, Complex.exp (-b * (t : ℂ) ^ 2))) := by
      rw [← hsplit2, ← hsplit1]; ring
    rw [hdiff, norm_neg]
    have heven : ∫ t in (-N)..(-M), Complex.exp (-b * (t : ℂ) ^ 2) =
        ∫ t in M..N, Complex.exp (-b * (t : ℂ) ^ 2) := by
      have h := intervalIntegral.integral_comp_neg
        (fun t : ℝ => Complex.exp (-b * (t : ℂ) ^ 2)) (a := -N) (b := -M)
      simpa using h
    rw [heven]
    have h1 := norm_add_le
      (∫ t in M..N, Complex.exp (-b * (t : ℂ) ^ 2))
      (∫ t in M..N, Complex.exp (-b * (t : ℂ) ^ 2))
    have h2 : ‖∫ t in M..N, Complex.exp (-b * (t : ℂ) ^ 2)‖ ≤ 3 / M := by
      have hcongr : ∫ t in M..N, Complex.exp (-b * (t : ℂ) ^ 2) =
          ∫ t in M..N, Complex.exp (-(((eps : ℂ) + Complex.I) * (t : ℂ) ^ 2)) := by
        apply intervalIntegral.integral_congr
        intro t _; dsimp only [b]; congr 1; ring
      rw [hcongr]
      exact fresnel_tail_bound hM heps_pos N hMN
    linarith [show 3 / M + 3 / M = 6 / M by ring]
  have hrearr : (∫ t in (-M)..M, e (-(t ^ 2))) - (Real.sqrt Real.pi : ℂ) * e (-(Real.pi / 4)) =
      ((∫ t in (-M)..M, e (-(t ^ 2))) - (∫ t in (-M)..M, Complex.exp (-b * (t : ℂ) ^ 2))) +
      (((∫ t in (-M)..M, Complex.exp (-b * (t : ℂ) ^ 2)) - (∫ t : ℝ, Complex.exp (-b * (t : ℂ) ^ 2))) +
       (((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) - (Real.sqrt Real.pi : ℂ) * e (-(Real.pi / 4)))) := by
    rw [← hgauss]; ring
  rw [hrearr]
  have hn1 := norm_add_le
    ((∫ t in (-M)..M, e (-(t ^ 2))) - (∫ t in (-M)..M, Complex.exp (-b * (t : ℂ) ^ 2)))
    (((∫ t in (-M)..M, Complex.exp (-b * (t : ℂ) ^ 2)) - (∫ t : ℝ, Complex.exp (-b * (t : ℂ) ^ 2))) +
     (((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) - (Real.sqrt Real.pi : ℂ) * e (-(Real.pi / 4))))
  have hn2 := norm_add_le
    ((∫ t in (-M)..M, Complex.exp (-b * (t : ℂ) ^ 2)) - (∫ t : ℝ, Complex.exp (-b * (t : ℂ) ^ 2)))
    (((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) - (Real.sqrt Real.pi : ℂ) * e (-(Real.pi / 4)))
  dsimp only [η] at hcpow_close hcore_close
  change ‖((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) - (Real.sqrt Real.pi : ℂ) * e (-(Real.pi / 4))‖ ≤ 1 / M / 2 at hcpow_close
  linarith [show 1 / M / 2 + 6 / M + 1 / M / 2 = 7 / M by ring]

end Conjectures.Cuts.RefuteSI13V2
