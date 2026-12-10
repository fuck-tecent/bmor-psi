import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ParityAux1

/-!
Helpers for the MELLIN family, part 1: polynomial-exponential decay, Gamma on vertical strips,
the bound for `Efun`, and `Wker_bound`.
-/

namespace GouB2

open MeasureTheory Set Filter

/-- The point `σ + i t` of a vertical line. -/
noncomputable def vln (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I

theorem vln_re (σ t : ℝ) : (vln σ t).re = σ := by simp [vln]

theorem vln_im (σ t : ℝ) : (vln σ t).im = t := by simp [vln]

theorem sg_eq_vln (η x : ℝ) : sg η x = vln (1 / 2 + η) x := rfl

theorem sg_re (η x : ℝ) : (sg η x).re = 1 / 2 + η := by rw [sg_eq_vln, vln_re]

theorem sg_im (η x : ℝ) : (sg η x).im = x := by rw [sg_eq_vln, vln_im]

theorem continuous_vln (σ : ℝ) : Continuous (fun t : ℝ => vln σ t) := by
  unfold vln
  fun_prop

/-- A polynomial times a decaying exponential is bounded. -/
theorem mel_exp_poly (a : ℝ) (ha : 0 < a) (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ k * Real.exp (-(a * t)) ≤ K := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = max 1 (((k : ℝ) + 1) / a) := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by rw [hM]; exact le_max_left _ _
  have hM2 : ((k : ℝ) + 1) / a ≤ M := by rw [hM]; exact le_max_right _ _
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  refine ⟨M ^ k, by positivity, fun t ht => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = a * t / ((k : ℝ) + 1) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have h1 : 1 + t ≤ M * Real.exp u := by
    have h2 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
    have h3 : t = ((k : ℝ) + 1) / a * u := by
      rw [hu]
      field_simp
    have h4 : t ≤ M * u := by
      rw [h3]
      exact mul_le_mul_of_nonneg_right hM2 hu0
    nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ M)]
  have h5 : (1 + t) ^ k ≤ M ^ k * Real.exp (a * t) := by
    calc (1 + t) ^ k ≤ (M * Real.exp u) ^ k := pow_le_pow_left₀ (by linarith) h1 k
      _ = M ^ k * Real.exp ((k : ℝ) * u) := by rw [mul_pow, ← Real.exp_nat_mul]
      _ ≤ M ^ k * Real.exp (a * t) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          have h6 : a * t = ((k : ℝ) + 1) * u := by
            rw [hu]
            field_simp
          rw [h6]
          nlinarith
  calc (1 + t) ^ k * Real.exp (-(a * t))
      ≤ M ^ k * Real.exp (a * t) * Real.exp (-(a * t)) :=
        mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
    _ = M ^ k := by rw [mul_assoc, ← Real.exp_add]; simp

/-- Integrability of a polynomial times a two-sided decaying exponential. -/
theorem mel_g_integrable (k : ℕ) (a : ℝ) (ha : 0 < a) :
    Integrable (fun y : ℝ => (1 + |y|) ^ k * Real.exp (-(a * |y|))) := by
  obtain ⟨K, hK, hb⟩ := mel_exp_poly a ha (k + 2)
  have hc : Continuous (fun y : ℝ => (1 + |y|) ^ k * Real.exp (-(a * |y|))) := by fun_prop
  refine (integrable_inv_one_add_sq.const_mul K).mono' hc.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  have h1 := hb |y| (abs_nonneg y)
  have hpos : (0 : ℝ) < (1 + |y|) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  have h2 : (1 + |y|) ^ k * Real.exp (-(a * |y|)) ≤ K / (1 + |y|) ^ 2 := by
    rw [le_div_iff₀ hpos]
    calc (1 + |y|) ^ k * Real.exp (-(a * |y|)) * (1 + |y|) ^ 2
        = (1 + |y|) ^ (k + 2) * Real.exp (-(a * |y|)) := by ring
      _ ≤ K := h1
  refine h2.trans ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hK.le
  have h3 : (0 : ℝ) < 1 + y ^ 2 := by positivity
  have h4 : 1 + y ^ 2 ≤ (1 + |y|) ^ 2 := by nlinarith [abs_nonneg y, sq_abs y]
  exact inv_anti₀ h3 h4

theorem mel_gamma_differentiableAt {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gamma z :=
  Complex.differentiableAt_Gamma _ (fun m hm => by
    rw [hm] at hz
    simp at hz
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])

theorem mel_gamma_continuousAt {z : ℂ} (hz : 0 < z.re) : ContinuousAt Complex.Gamma z :=
  (mel_gamma_differentiableAt hz).continuousAt

/-- Gamma on a vertical strip inside the right half plane. -/
theorem mel_gamma_strip (σ₁ σ₂ : ℝ) (h : 0 < σ₁) (h2 : σ₂ ≤ 5 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ →
      ‖Complex.Gamma z‖ ≤ C * (1 + |z.im|) ^ 2 * Real.exp (-(Real.pi / 2) * |z.im|) := by
  obtain ⟨cS, CS, hcS, hcCS, hS⟩ :=
    AnalyticNumberTheory.AnalyticTools.Gamma.norm_complex_gamma_strip_bounds σ₁ σ₂
  obtain ⟨cK, CK, hcK, hK⟩ := gamma_compact_bounds σ₁ σ₂ h
  have hCS : 0 < CS := lt_of_lt_of_le hcS hcCS
  refine ⟨CS + |CK| * Real.exp (Real.pi / 2), by positivity, ?_⟩
  intro z hz1 hz2
  have hσ : z.re ∈ Set.Icc σ₁ σ₂ := ⟨hz1, hz2⟩
  have hE : 0 < Real.exp (-(Real.pi / 2) * |z.im|) := Real.exp_pos _
  have h1t : (1 : ℝ) ≤ (1 + |z.im|) ^ 2 := by nlinarith [abs_nonneg z.im]
  have hB : 0 ≤ |CK| * Real.exp (Real.pi / 2) := by positivity
  by_cases ht : 1 ≤ |z.im|
  · have h3 := (hS hσ ht).2
    rw [Complex.re_add_im] at h3
    have hpow : |z.im| ^ (z.re - 1 / 2) ≤ (1 + |z.im|) ^ 2 := by
      calc |z.im| ^ (z.re - 1 / 2) ≤ |z.im| ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ht (by linarith)
        _ = |z.im| ^ 2 := Real.rpow_two _
        _ ≤ (1 + |z.im|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
    calc ‖Complex.Gamma z‖
        ≤ CS * Real.exp (-(Real.pi / 2) * |z.im|) * |z.im| ^ (z.re - 1 / 2) := h3
      _ ≤ CS * Real.exp (-(Real.pi / 2) * |z.im|) * (1 + |z.im|) ^ 2 :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = CS * (1 + |z.im|) ^ 2 * Real.exp (-(Real.pi / 2) * |z.im|) := by ring
      _ ≤ (CS + |CK| * Real.exp (Real.pi / 2)) * (1 + |z.im|) ^ 2 *
            Real.exp (-(Real.pi / 2) * |z.im|) := by
          apply mul_le_mul_of_nonneg_right _ hE.le
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [not_le] at ht
    have htm : z.im ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ht.le
    have h3 := (hK z.re hσ z.im htm).2
    rw [Complex.re_add_im] at h3
    have hE1 : Real.exp (-(Real.pi / 2)) ≤ Real.exp (-(Real.pi / 2) * |z.im|) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos, abs_nonneg z.im]
    calc ‖Complex.Gamma z‖ ≤ CK := h3
      _ ≤ |CK| := le_abs_self _
      _ = |CK| * Real.exp (Real.pi / 2) * Real.exp (-(Real.pi / 2)) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ |CK| * Real.exp (Real.pi / 2) * Real.exp (-(Real.pi / 2) * |z.im|) :=
          mul_le_mul_of_nonneg_left hE1 hB
      _ ≤ (CS + |CK| * Real.exp (Real.pi / 2)) * Real.exp (-(Real.pi / 2) * |z.im|) :=
          mul_le_mul_of_nonneg_right (by linarith) hE.le
      _ = (CS + |CK| * Real.exp (Real.pi / 2)) * 1 * Real.exp (-(Real.pi / 2) * |z.im|) := by
          ring
      _ ≤ (CS + |CK| * Real.exp (Real.pi / 2)) * (1 + |z.im|) ^ 2 *
            Real.exp (-(Real.pi / 2) * |z.im|) := by
          apply mul_le_mul_of_nonneg_right _ hE.le
          exact mul_le_mul_of_nonneg_left h1t (by positivity)

/-- Gamma on the line `Re = 1/2 + η` with the sharp power `(1+|x|)^η`. -/
theorem mel_gamma_line (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
      ‖Complex.Gamma (sg η x)‖ ≤ C * (1 + |x|) ^ η * Real.exp (-(Real.pi / 2) * |x|) := by
  obtain ⟨cS, CS, hcS, hcCS, hS⟩ :=
    AnalyticNumberTheory.AnalyticTools.Gamma.norm_complex_gamma_strip_bounds (1 / 2 + η) (1 / 2 + η)
  obtain ⟨cK, CK, hcK, hK⟩ := gamma_compact_bounds (1 / 2 + η) (1 / 2 + η) (by linarith)
  have hCS : 0 < CS := lt_of_lt_of_le hcS hcCS
  have hσ : (1 / 2 + η) ∈ Set.Icc (1 / 2 + η) (1 / 2 + η) := ⟨le_rfl, le_rfl⟩
  refine ⟨CS + |CK| * Real.exp (Real.pi / 2), by positivity, ?_⟩
  intro x
  have hE : 0 < Real.exp (-(Real.pi / 2) * |x|) := Real.exp_pos _
  have h1t : (1 : ℝ) ≤ (1 + |x|) ^ η := Real.one_le_rpow (by linarith [abs_nonneg x]) hη.le
  have hB : 0 ≤ |CK| * Real.exp (Real.pi / 2) := by positivity
  have hsg : sg η x = (((1 / 2 + η : ℝ) : ℂ)) + (x : ℂ) * Complex.I := rfl
  rw [hsg]
  by_cases ht : 1 ≤ |x|
  · have h3 := (hS hσ ht).2
    have he : (1 / 2 + η) - 1 / 2 = η := by ring
    rw [he] at h3
    have hpow : |x| ^ η ≤ (1 + |x|) ^ η :=
      Real.rpow_le_rpow (abs_nonneg x) (by linarith) hη.le
    calc ‖Complex.Gamma ((((1 / 2 + η : ℝ) : ℂ)) + (x : ℂ) * Complex.I)‖
        ≤ CS * Real.exp (-(Real.pi / 2) * |x|) * |x| ^ η := h3
      _ ≤ CS * Real.exp (-(Real.pi / 2) * |x|) * (1 + |x|) ^ η :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = CS * (1 + |x|) ^ η * Real.exp (-(Real.pi / 2) * |x|) := by ring
      _ ≤ (CS + |CK| * Real.exp (Real.pi / 2)) * (1 + |x|) ^ η *
            Real.exp (-(Real.pi / 2) * |x|) := by
          apply mul_le_mul_of_nonneg_right _ hE.le
          exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [not_le] at ht
    have htm : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ht.le
    have h3 := (hK (1 / 2 + η) hσ x htm).2
    have hE1 : Real.exp (-(Real.pi / 2)) ≤ Real.exp (-(Real.pi / 2) * |x|) := by
      apply Real.exp_le_exp.mpr
      nlinarith [Real.pi_pos, abs_nonneg x]
    calc ‖Complex.Gamma ((((1 / 2 + η : ℝ) : ℂ)) + (x : ℂ) * Complex.I)‖ ≤ CK := h3
      _ ≤ |CK| := le_abs_self _
      _ = |CK| * Real.exp (Real.pi / 2) * Real.exp (-(Real.pi / 2)) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ |CK| * Real.exp (Real.pi / 2) * Real.exp (-(Real.pi / 2) * |x|) :=
          mul_le_mul_of_nonneg_left hE1 hB
      _ ≤ (CS + |CK| * Real.exp (Real.pi / 2)) * Real.exp (-(Real.pi / 2) * |x|) :=
          mul_le_mul_of_nonneg_right (by linarith) hE.le
      _ = (CS + |CK| * Real.exp (Real.pi / 2)) * 1 * Real.exp (-(Real.pi / 2) * |x|) := by
          ring
      _ ≤ (CS + |CK| * Real.exp (Real.pi / 2)) * (1 + |x|) ^ η *
            Real.exp (-(Real.pi / 2) * |x|) := by
          apply mul_le_mul_of_nonneg_right _ hE.le
          exact mul_le_mul_of_nonneg_left h1t (by positivity)

/-! ### The argument of the Fejer rate and the bound for `Efun` -/

theorem mel_abs_arg_le {z : ℂ} (hz : 0 < z.re) : |Complex.arg z| ≤ |z.im| / z.re := by
  have hlt : |Complex.arg z| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  have htan := Complex.tan_arg z
  rcases le_total 0 (Complex.arg z) with h | h
  · have h1 := Real.le_tan h (lt_of_le_of_lt (le_abs_self _) hlt)
    rw [abs_of_nonneg h]
    calc Complex.arg z ≤ Real.tan (Complex.arg z) := h1
      _ = z.im / z.re := htan
      _ ≤ |z.im| / z.re := div_le_div_of_nonneg_right (le_abs_self _) hz.le
  · have hlt' : -Complex.arg z < Real.pi / 2 := lt_of_le_of_lt (neg_le_abs _) hlt
    have h1 := Real.le_tan (neg_nonneg.mpr h) hlt'
    rw [Real.tan_neg, htan] at h1
    rw [abs_of_nonpos h]
    calc -Complex.arg z ≤ -(z.im / z.re) := h1
      _ = (-z.im) / z.re := by ring
      _ ≤ |z.im| / z.re := div_le_div_of_nonneg_right (neg_le_abs _) hz.le

theorem mel_abs_arg_lt {z : ℂ} (hz : 0 < z.re) : |Complex.arg z| < Real.pi / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)

theorem mel_cxi_re (ξ : ℝ) : (cxi ξ).re = 20 := by simp [cxi]

theorem mel_cxi_im (ξ : ℝ) : (cxi ξ).im = -(2 * Real.pi * ξ) := by simp [cxi]

theorem mel_cxi_ne_zero (ξ : ℝ) : cxi ξ ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  rw [mel_cxi_re] at h1
  norm_num at h1

theorem mel_cxi_norm_ge (ξ : ℝ) : 20 ≤ ‖cxi ξ‖ := by
  have h := Complex.re_le_norm (cxi ξ)
  rwa [mel_cxi_re] at h

theorem mel_cxi_arg (ξ : ℝ) (hξ : |ξ| ≤ 1) : |Complex.arg (cxi ξ)| ≤ 1 / 3 := by
  have h := mel_abs_arg_le (z := cxi ξ) (by rw [mel_cxi_re]; norm_num)
  rw [mel_cxi_re, mel_cxi_im, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    at h
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have h2 : 2 * Real.pi * |ξ| / 20 ≤ 1 / 3 := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [abs_nonneg ξ, Real.pi_pos]
  exact h.trans h2

/-- Norm of a complex power with base in the right half plane. -/
theorem mel_norm_cpow_le {δ : ℂ} (hδ : 0 < δ.re) (z : ℂ) :
    ‖δ ^ (-z)‖ ≤ ‖δ‖ ^ (-z.re) * Real.exp (|Complex.arg δ| * |z.im|) := by
  have hn : δ ≠ 0 := by
    intro h
    rw [h] at hδ
    simp at hδ
  rw [Complex.norm_cpow_of_ne_zero hn, Complex.neg_re, Complex.neg_im, mul_neg, Real.exp_neg,
    div_inv_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (norm_nonneg _) _)
  apply Real.exp_le_exp.mpr
  rw [← abs_mul]
  exact le_abs_self _

theorem mel_Efun_bound (z : ℂ) (hz : 0 ≤ z.re) :
    ‖Efun z‖ ≤ 2 * Real.exp 20 * Real.exp (|z.im| / 3) := by
  have hb : ∀ ξ ∈ Set.uIoc (-1 : ℝ) 1,
      ‖((1 - |ξ| : ℝ) : ℂ) * Complex.exp (cxi ξ) * (cxi ξ) ^ (-z)‖ ≤
        Real.exp 20 * Real.exp (|z.im| / 3) := by
    intro ξ hξ
    rw [Set.uIoc_of_le (by norm_num)] at hξ
    have hξ1 : |ξ| ≤ 1 := abs_le.mpr ⟨hξ.1.le, hξ.2⟩
    have h1 : ‖((1 - |ξ| : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [abs_nonneg ξ]
    have h2 : ‖Complex.exp (cxi ξ)‖ = Real.exp 20 := by
      rw [Complex.norm_exp, mel_cxi_re]
    have h3 : ‖(cxi ξ) ^ (-z)‖ ≤ Real.exp (|z.im| / 3) := by
      refine (mel_norm_cpow_le (by rw [mel_cxi_re]; norm_num) z).trans ?_
      have h4 : ‖cxi ξ‖ ^ (-z.re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [mel_cxi_norm_ge ξ]) (by linarith)
      have h5 : Real.exp (|Complex.arg (cxi ξ)| * |z.im|) ≤ Real.exp (|z.im| / 3) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mel_cxi_arg ξ hξ1, abs_nonneg z.im]
      calc ‖cxi ξ‖ ^ (-z.re) * Real.exp (|Complex.arg (cxi ξ)| * |z.im|)
          ≤ 1 * Real.exp (|z.im| / 3) :=
            mul_le_mul h4 h5 (Real.exp_pos _).le zero_le_one
        _ = Real.exp (|z.im| / 3) := one_mul _
    rw [norm_mul, norm_mul, h2]
    calc ‖((1 - |ξ| : ℝ) : ℂ)‖ * Real.exp 20 * ‖(cxi ξ) ^ (-z)‖
        ≤ 1 * Real.exp 20 * Real.exp (|z.im| / 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le) h3 (norm_nonneg _)
            (by positivity)
      _ = Real.exp 20 * Real.exp (|z.im| / 3) := by ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
  unfold Efun
  refine h.trans (le_of_eq ?_)
  norm_num
  ring

theorem Wker_bound_aux (η : ℝ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ,
      ‖Wker (sg η x) (sg η y)‖ ≤ C * (1 + |x|) ^ η * (1 + |y|) ^ η *
        Real.exp (-(Real.pi / 2) * (|x| + |y|) + |x + y| / 3) := by
  obtain ⟨C, hC, hG⟩ := mel_gamma_line η hη
  refine ⟨C * C * (2 * Real.exp 20), by positivity, fun x y => ?_⟩
  have hx := hG x
  have hy := hG y
  have hE := mel_Efun_bound (sg η x + sg η y) (by
    rw [Complex.add_re, sg_re, sg_re]
    linarith)
  rw [Complex.add_im, sg_im, sg_im] at hE
  have hsplit : Real.exp (-(Real.pi / 2) * (|x| + |y|) + |x + y| / 3) =
      Real.exp (-(Real.pi / 2) * |x|) * Real.exp (-(Real.pi / 2) * |y|) *
        Real.exp (|x + y| / 3) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  unfold Wker
  rw [norm_mul, norm_mul, hsplit]
  have hx0 : 0 ≤ (1 + |x|) ^ η := Real.rpow_nonneg (by linarith [abs_nonneg x]) _
  have hy0 : 0 ≤ (1 + |y|) ^ η := Real.rpow_nonneg (by linarith [abs_nonneg y]) _
  calc ‖Complex.Gamma (sg η x)‖ * ‖Complex.Gamma (sg η y)‖ * ‖Efun (sg η x + sg η y)‖
      ≤ (C * (1 + |x|) ^ η * Real.exp (-(Real.pi / 2) * |x|)) *
          (C * (1 + |y|) ^ η * Real.exp (-(Real.pi / 2) * |y|)) *
          (2 * Real.exp 20 * Real.exp (|x + y| / 3)) :=
        mul_le_mul (mul_le_mul hx hy (norm_nonneg _) (by positivity)) hE (norm_nonneg _)
          (by positivity)
    _ = C * C * (2 * Real.exp 20) * (1 + |x|) ^ η * (1 + |y|) ^ η *
          (Real.exp (-(Real.pi / 2) * |x|) * Real.exp (-(Real.pi / 2) * |y|) *
            Real.exp (|x + y| / 3)) := by ring

end GouB2
