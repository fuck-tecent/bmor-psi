import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ParityAux1
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.ParityAux2
import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.GRHBoundsAux1

/-!
Helpers for the MAIN TERM family, part 1: decay of `Γ(s) Efun(s)` on vertical strips,
polynomial bounds for `Z1 = (s-1) ζ(s)` and `ζ` left of `1`, and `I1_bound`.
Several lemmas are restated (names start with `mt_`) from the Mellin helper file to keep the files independent.
-/

namespace GouB2

open MeasureTheory Set Filter

/-- A polynomial times a decaying exponential is bounded. -/
theorem mt_exp_poly (a : ℝ) (ha : 0 < a) (k : ℕ) :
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

/-- Gamma on a vertical strip inside the right half plane (up to `Re = 9/2`). -/
theorem mt_gamma_strip (σ₁ σ₂ : ℝ) (n : ℕ) (h : 0 < σ₁) (h2 : σ₂ ≤ n + 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, σ₁ ≤ z.re → z.re ≤ σ₂ →
      ‖Complex.Gamma z‖ ≤ C * (1 + |z.im|) ^ n * Real.exp (-(Real.pi / 2) * |z.im|) := by
  obtain ⟨cS, CS, hcS, hcCS, hS⟩ :=
    AnalyticNumberTheory.AnalyticTools.Gamma.norm_complex_gamma_strip_bounds σ₁ σ₂
  obtain ⟨cK, CK, hcK, hK⟩ := gamma_compact_bounds σ₁ σ₂ h
  have hCS : 0 < CS := lt_of_lt_of_le hcS hcCS
  refine ⟨CS + |CK| * Real.exp (Real.pi / 2), by positivity, ?_⟩
  intro z hz1 hz2
  have hσ : z.re ∈ Set.Icc σ₁ σ₂ := ⟨hz1, hz2⟩
  have hE : 0 < Real.exp (-(Real.pi / 2) * |z.im|) := Real.exp_pos _
  have h1t : (1 : ℝ) ≤ (1 + |z.im|) ^ n := one_le_pow₀ (by linarith [abs_nonneg z.im])
  have hB : 0 ≤ |CK| * Real.exp (Real.pi / 2) := by positivity
  by_cases ht : 1 ≤ |z.im|
  · have h3 := (hS hσ ht).2
    rw [Complex.re_add_im] at h3
    have hpow : |z.im| ^ (z.re - 1 / 2) ≤ (1 + |z.im|) ^ n := by
      calc |z.im| ^ (z.re - 1 / 2) ≤ |z.im| ^ ((n : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ht (by linarith)
        _ = |z.im| ^ n := Real.rpow_natCast _ n
        _ ≤ (1 + |z.im|) ^ n := pow_le_pow_left₀ (abs_nonneg _) (by linarith) n
    calc ‖Complex.Gamma z‖
        ≤ CS * Real.exp (-(Real.pi / 2) * |z.im|) * |z.im| ^ (z.re - 1 / 2) := h3
      _ ≤ CS * Real.exp (-(Real.pi / 2) * |z.im|) * (1 + |z.im|) ^ n :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = CS * (1 + |z.im|) ^ n * Real.exp (-(Real.pi / 2) * |z.im|) := by ring
      _ ≤ (CS + |CK| * Real.exp (Real.pi / 2)) * (1 + |z.im|) ^ n *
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
      _ ≤ (CS + |CK| * Real.exp (Real.pi / 2)) * 1 * Real.exp (-(Real.pi / 2) * |z.im|) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (by linarith) hE.le
      _ ≤ (CS + |CK| * Real.exp (Real.pi / 2)) * (1 + |z.im|) ^ n *
            Real.exp (-(Real.pi / 2) * |z.im|) := by
          apply mul_le_mul_of_nonneg_right _ hE.le
          exact mul_le_mul_of_nonneg_left h1t (by positivity)

/-! ### The Fejer rate and the bound for `Efun` -/

theorem mt_abs_arg_le {z : ℂ} (hz : 0 < z.re) : |Complex.arg z| ≤ |z.im| / z.re := by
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

theorem mt_cxi_re (ξ : ℝ) : (cxi ξ).re = 20 := by simp [cxi]

theorem mt_cxi_im (ξ : ℝ) : (cxi ξ).im = -(2 * Real.pi * ξ) := by simp [cxi]

theorem mt_cxi_ne_zero (ξ : ℝ) : cxi ξ ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  rw [mt_cxi_re] at h1
  norm_num at h1

theorem mt_cxi_norm_ge (ξ : ℝ) : 20 ≤ ‖cxi ξ‖ := by
  have h := Complex.re_le_norm (cxi ξ)
  rwa [mt_cxi_re] at h

theorem mt_cxi_arg (ξ : ℝ) (hξ : |ξ| ≤ 1) : |Complex.arg (cxi ξ)| ≤ 1 / 3 := by
  have h := mt_abs_arg_le (z := cxi ξ) (by rw [mt_cxi_re]; norm_num)
  rw [mt_cxi_re, mt_cxi_im, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    at h
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have h2 : 2 * Real.pi * |ξ| / 20 ≤ 1 / 3 := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [abs_nonneg ξ, Real.pi_pos]
  exact h.trans h2

theorem mt_norm_cpow_le {δ : ℂ} (hδ : 0 < δ.re) (z : ℂ) :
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

theorem mt_Efun_bound (z : ℂ) (hz : 0 ≤ z.re) :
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
      rw [Complex.norm_exp, mt_cxi_re]
    have h3 : ‖(cxi ξ) ^ (-z)‖ ≤ Real.exp (|z.im| / 3) := by
      refine (mt_norm_cpow_le (by rw [mt_cxi_re]; norm_num) z).trans ?_
      have h4 : ‖cxi ξ‖ ^ (-z.re) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [mt_cxi_norm_ge ξ]) (by linarith)
      have h5 : Real.exp (|Complex.arg (cxi ξ)| * |z.im|) ≤ Real.exp (|z.im| / 3) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mt_cxi_arg ξ hξ1, abs_nonneg z.im]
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

/-- Decay of `Γ(s) Efun(s)` on a vertical strip `σ₁ ≤ Re s ≤ 9/2`, `σ₁ > 0`. -/
theorem mt_GE_bound (σ₁ σ₂ : ℝ) (h : 0 < σ₁) :
    ∃ K : ℝ, 0 < K ∧ ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₂ →
      ‖Complex.Gamma s * Efun s‖ ≤ K / (1 + |s.im|) ^ 4 := by
  obtain ⟨C, hC, hG⟩ := mt_gamma_strip σ₁ σ₂ ⌈σ₂⌉₊ h (by linarith [Nat.le_ceil σ₂])
  obtain ⟨K8, hK8, hp⟩ := mt_exp_poly 1 one_pos (⌈σ₂⌉₊ + 4)
  refine ⟨C * 2 * Real.exp 20 * K8, by positivity, fun s hs1 hs2 => ?_⟩
  have ht := abs_nonneg s.im
  have hpos : (0 : ℝ) < (1 + |s.im|) ^ 4 := by positivity
  rw [le_div_iff₀ hpos, norm_mul]
  have hg := hG s hs1 hs2
  have he := mt_Efun_bound s (by linarith)
  have hs2' := hs2
  have hpi : (1 : ℝ) ≤ Real.pi / 2 - 1 / 3 := by linarith [Real.pi_gt_three]
  have hexp : Real.exp (-(Real.pi / 2) * |s.im|) * Real.exp (|s.im| / 3) ≤
      Real.exp (-(1 * |s.im|)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hp8 := hp |s.im| ht
  calc ‖Complex.Gamma s‖ * ‖Efun s‖ * (1 + |s.im|) ^ 4
      ≤ (C * (1 + |s.im|) ^ ⌈σ₂⌉₊ * Real.exp (-(Real.pi / 2) * |s.im|)) *
          (2 * Real.exp 20 * Real.exp (|s.im| / 3)) * (1 + |s.im|) ^ 4 := by
        apply mul_le_mul_of_nonneg_right _ hpos.le
        exact mul_le_mul hg he (norm_nonneg _) (by positivity)
    _ = C * 2 * Real.exp 20 * ((1 + |s.im|) ^ (⌈σ₂⌉₊ + 4) *
          (Real.exp (-(Real.pi / 2) * |s.im|) * Real.exp (|s.im| / 3))) := by ring
    _ ≤ C * 2 * Real.exp 20 * ((1 + |s.im|) ^ (⌈σ₂⌉₊ + 4) * Real.exp (-(1 * |s.im|))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
    _ ≤ C * 2 * Real.exp 20 * K8 := mul_le_mul_of_nonneg_left hp8 (by positivity)

/-! ### `Z1 = (s-1) ζ(s)` and `ζ` left of the pole -/

/-- Polynomial bound for `Z1` on `σ₁ ≤ Re s ≤ 4`. -/
theorem mt_Z1_bound (σ₁ : ℝ) (h : 0 < σ₁) (s : ℂ) (hs1 : σ₁ ≤ s.re) (hs2 : s.re ≤ 4) :
    ‖Z1 s‖ ≤ (1 + 1 / σ₁) * (5 + |s.im|) ^ 2 := by
  have hs0 : 0 < s.re := lt_of_lt_of_le h hs1
  have hJ : ‖tailJ fracN s‖ ≤ 1 / σ₁ := by
    refine (tailJ_norm_le norm_fracN_le hs0).trans ?_
    exact one_div_le_one_div_of_le h hs1
  have ht := abs_nonneg s.im
  have hn1 : ‖s‖ ≤ 5 + |s.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
    rw [abs_of_pos hs0]; linarith
  have hn2 : ‖s - 1‖ ≤ 5 + |s.im| := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    have : |s.re - 1| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  rw [Z1_eq_tail hs0]
  have h5 : (1 : ℝ) ≤ 5 + |s.im| := by linarith
  calc ‖s - s * (s - 1) * tailJ fracN s‖ ≤ ‖s‖ + ‖s‖ * ‖s - 1‖ * ‖tailJ fracN s‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_mul]
    _ ≤ (5 + |s.im|) + (5 + |s.im|) * (5 + |s.im|) * (1 / σ₁) := by
        gcongr
    _ ≤ (1 + 1 / σ₁) * (5 + |s.im|) ^ 2 := by
        have h1σ : 0 ≤ 1 / σ₁ := by positivity
        nlinarith

/-- `ζ` on a vertical line `Re s = c` with `0 < c ≤ 1/2`. -/
theorem mt_zeta_line (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1 / 2) (s : ℂ) (hs : s.re = c) :
    ‖riemannZeta s‖ ≤ 2 * (1 + 1 / c) * (5 + |s.im|) ^ 2 := by
  have hs1 : s ≠ 1 := by
    intro h1
    rw [h1, Complex.one_re] at hs
    linarith
  have hne : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  have hlow : 1 / 2 ≤ ‖s - 1‖ := by
    have h := Complex.abs_re_le_norm (s - 1)
    simp only [Complex.sub_re, Complex.one_re] at h
    rw [abs_of_neg (by linarith)] at h
    linarith
  have hz : riemannZeta s = Z1 s / (s - 1) := by
    rw [Z1_of_ne_one hs1, mul_div_cancel_left₀ _ hne]
  rw [hz, norm_div, div_le_iff₀ (by linarith)]
  have hb := mt_Z1_bound c hc s hs.ge (by linarith)
  have hp : 0 ≤ (1 + 1 / c) * (5 + |s.im|) ^ 2 := by positivity
  nlinarith

end GouB2
