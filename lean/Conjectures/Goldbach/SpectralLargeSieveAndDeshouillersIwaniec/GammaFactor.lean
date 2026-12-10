import Mathlib

/-!
# The scalar Gamma factor A(s) of the soft route

A(s) = Gamma(2s+1) / (2 pi 2^(1+2s) Gamma(s) Gamma(s+2))   (assembly.md, A.3a).
Note pi * 2^(2s+2) = 2 pi 2^(1+2s), so the definition below is the document normalization.

Main facts:
* `A_differentiableOn`, `A_ne_zero`, `A_inv_differentiableOn`: holomorphy and nonvanishing on Re s > 0.
* `A_inv_eq`: the exact identity 1/A(s) = 4 pi (s+1)(s+1/2)/s * B(s+1, 1/2), from the duplication
  formula and the Beta integral (no Stirling formula).
* `A_inv_bound_sqrt`: |1/A(s)| <= 64 pi (1+|Im s|)^(1/2) on the strip 1/2 <= Re s <= 2 (the exponent
  of assembly.md), via |B(s+1,1/2)| <= 4 |s+1|^(-1/2): split the Beta integral at 1 - 1/|s+1| and
  integrate by parts once on the left piece.
* `A_inv_bound`: the cruder bound with exponent 1 (kept; elementary).
* `diag_factor_bound`: the diagonal factor Gamma(2s+1)(4 pi)^(-2s-1) is bounded by 24 on the strip.
-/

namespace DISoft

open Complex

noncomputable section

/-- The scalar factor A(s) (assembly.md, A.3a). -/
def A (s : ℂ) : ℂ :=
  Complex.Gamma (2 * s + 1) /
    (Real.pi * 2 ^ (2 * s + 2) * Complex.Gamma (s + 2) * Complex.Gamma s)

lemma differentiableAt_Gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gamma z := by
  refine Complex.differentiableAt_Gamma z (fun m hm => ?_)
  have h := congrArg Complex.re hm
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := m.cast_nonneg
  simp at h
  linarith

lemma A_den_ne_zero {s : ℂ} (hs : 0 < s.re) :
    (Real.pi : ℂ) * 2 ^ (2 * s + 2) * Complex.Gamma (s + 2) * Complex.Gamma s ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2 : (2 : ℂ) ^ (2 * s + 2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have h3 : Complex.Gamma (s + 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h4 : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hpi h2) h3) h4

theorem A_ne_zero {s : ℂ} (hs : 0 < s.re) : A s ≠ 0 := by
  unfold A
  refine div_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)) (A_den_ne_zero hs)

theorem A_differentiableAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ A s := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (2 * z + 1)) s := by
    have : DifferentiableAt ℂ (fun z : ℂ => 2 * z + 1) s := by fun_prop
    exact (differentiableAt_Gamma_of_re_pos (by simp; linarith)).comp s this
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) ^ (2 * z + 2)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl two_ne_zero)
  have h3 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z + 2)) s := by
    have : DifferentiableAt ℂ (fun z : ℂ => z + 2) s := by fun_prop
    exact (differentiableAt_Gamma_of_re_pos (by simp; linarith)).comp s this
  have h4 : DifferentiableAt ℂ Complex.Gamma s := differentiableAt_Gamma_of_re_pos hs
  have hden : DifferentiableAt ℂ (fun z : ℂ =>
      (Real.pi : ℂ) * 2 ^ (2 * z + 2) * Complex.Gamma (z + 2) * Complex.Gamma z) s :=
    ((h2.const_mul _).fun_mul h3).fun_mul h4
  exact h1.fun_div hden (A_den_ne_zero hs)

theorem isOpen_re_pos : IsOpen {s : ℂ | 0 < s.re} :=
  isOpen_lt continuous_const Complex.continuous_re

theorem A_differentiableOn : DifferentiableOn ℂ A {s : ℂ | 0 < s.re} :=
  fun _ hs => (A_differentiableAt hs).differentiableWithinAt

theorem A_inv_differentiableOn : DifferentiableOn ℂ (fun s => (A s)⁻¹) {s : ℂ | 0 < s.re} :=
  fun _ hs => ((A_differentiableAt hs).inv (A_ne_zero hs)).differentiableWithinAt

lemma Gamma_one_half_eq_sqrt : Complex.Gamma (1 / 2) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
  have h : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
  rw [← Real.Gamma_one_half_eq, ← Complex.Gamma_ofReal, h]

/-- The exact identity: 1/A(s) = 4 pi (s+1)(s+1/2)/s * B(s+1, 1/2) for Re s > 0. -/
theorem A_inv_eq {s : ℂ} (hs : 0 < s.re) :
    (A s)⁻¹ = 4 * Real.pi * ((s + 1) * (s + 1 / 2) / s) *
      Complex.betaIntegral (s + 1) (1 / 2) := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hsh : s + 1 / 2 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hG : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have hH : Complex.Gamma (s + 1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hq : ((Real.sqrt Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hF : (2 : ℂ) ^ (1 - 2 * s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl two_ne_zero)
  have r1 : Complex.Gamma (2 * s + 1) = 2 * s * Complex.Gamma (2 * s) :=
    Complex.Gamma_add_one _ (mul_ne_zero two_ne_zero hs0)
  have r2 := Complex.Gamma_mul_Gamma_add_half s
  have r3 : Complex.Gamma (s + 1) * Complex.Gamma (1 / 2) =
      Complex.Gamma (s + 1 + 1 / 2) * Complex.betaIntegral (s + 1) (1 / 2) :=
    Complex.Gamma_mul_Gamma_eq_betaIntegral (by simp; linarith) (by norm_num)
  have r4 : Complex.Gamma (s + 1 + 1 / 2) = (s + 1 / 2) * Complex.Gamma (s + 1 / 2) := by
    rw [show s + 1 + 1 / 2 = (s + 1 / 2) + 1 by ring]
    exact Complex.Gamma_add_one _ hsh
  have r5 : Complex.Gamma (s + 1) = s * Complex.Gamma s := Complex.Gamma_add_one _ hs0
  have r6 : Complex.Gamma (s + 2) = (s + 1) * (s * Complex.Gamma s) := by
    rw [show s + 2 = (s + 1) + 1 by ring, Complex.Gamma_add_one _ hs1, r5]
  have r7 : (2 : ℂ) ^ (2 * s + 2) * 2 ^ (1 - 2 * s) = 8 := by
    rw [← Complex.cpow_add _ _ two_ne_zero,
      show 2 * s + 2 + (1 - 2 * s) = ((3 : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]
    norm_num
  rw [r4, r5, Gamma_one_half_eq_sqrt] at r3
  have hB : Complex.betaIntegral (s + 1) (1 / 2) =
      s * Complex.Gamma s * ((Real.sqrt Real.pi : ℝ) : ℂ) /
        ((s + 1 / 2) * Complex.Gamma (s + 1 / 2)) := by
    rw [eq_div_iff (mul_ne_zero hsh hH), r3]; ring
  have hD : Complex.Gamma (2 * s) = Complex.Gamma s * Complex.Gamma (s + 1 / 2) /
      ((2 : ℂ) ^ (1 - 2 * s) * ((Real.sqrt Real.pi : ℝ) : ℂ)) := by
    rw [eq_div_iff (mul_ne_zero hF hq), r2]; ring
  have hE : (2 : ℂ) ^ (2 * s + 2) = 8 / (2 : ℂ) ^ (1 - 2 * s) := by
    rw [eq_div_iff hF, r7]
  have h2s1 : 2 * s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hs21 : s * 2 + 1 ≠ 0 := by rw [mul_comm]; exact h2s1
  have hsh' : 1 / 2 + s ≠ 0 := by rw [add_comm]; exact hsh
  have hH' : Complex.Gamma (1 / 2 + s) ≠ 0 := by rw [add_comm]; exact hH
  unfold A
  rw [r1, r6, inv_div, hB, hD, hE]
  field_simp
  ring

/-- The constant: the integral of |(1-x)^(-1/2)| over (0,1) (its value is 2, not needed). -/
def Kbeta : ℝ := ∫ x in (0 : ℝ)..1, ‖(1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖

lemma norm_betaIntegral_le {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.betaIntegral (s + 1) (1 / 2)‖ ≤ Kbeta := by
  have hint : IntervalIntegrable (fun x : ℝ => ‖(1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖)
      MeasureTheory.volume 0 1 := by
    have h := Complex.betaIntegral_convergent (u := 1) (v := 1 / 2) (by norm_num) (by norm_num)
    simp only [sub_self, Complex.cpow_zero, one_mul] at h
    exact h.norm
  unfold Complex.betaIntegral Kbeta
  refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hint
  refine Filter.Eventually.of_forall (fun x hx => ?_)
  rw [norm_mul]
  have h1 : ‖(x : ℂ) ^ (s + 1 - 1)‖ ≤ 1 := by
    rw [add_sub_cancel_right, Complex.norm_cpow_eq_rpow_re_of_nonneg hx.1.le hs.ne']
    exact Real.rpow_le_one hx.1.le hx.2 hs.le
  calc _ ≤ 1 * ‖(1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = _ := one_mul _

/-- Item 2: uniform polynomial bound for 1/A on the strip 1/2 <= Re s <= 2 (exponent 1). -/
theorem A_inv_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
    ‖(A s)⁻¹‖ ≤ C * (1 + |s.im|) := by
  have hK0 : 0 ≤ Kbeta := le_trans (norm_nonneg _) (norm_betaIntegral_le (s := 1) (by simp))
  refine ⟨4 * Real.pi * (3 * (5 / 2)) * Kbeta, by positivity, fun s h1 h2 => ?_⟩
  have hs : 0 < s.re := by linarith
  rw [A_inv_eq hs]
  have hsn : (1 / 2 : ℝ) ≤ ‖s‖ := le_trans h1 (le_trans (le_abs_self _) (Complex.abs_re_le_norm s))
  have hs0 : 0 < ‖s‖ := by linarith
  have e1 : ‖s + 1‖ ≤ 3 * ‖s‖ := by
    have := norm_add_le s 1
    simp at this
    linarith
  have e2 : ‖s + 1 / 2‖ ≤ 5 / 2 * (1 + |s.im|) := by
    have := Complex.norm_le_abs_re_add_abs_im (s + 1 / 2)
    have hre : (s + 1 / 2).re = s.re + 1 / 2 := by simp
    have him : (s + 1 / 2).im = s.im := by simp
    rw [hre, him, abs_of_pos (by linarith)] at this
    nlinarith [abs_nonneg s.im]
  have hK := norm_betaIntegral_le hs
  have hP : ‖(s + 1) * (s + 1 / 2) / s‖ ≤ 3 * (5 / 2 * (1 + |s.im|)) := by
    rw [norm_div, norm_mul, div_le_iff₀ hs0]
    calc ‖s + 1‖ * ‖s + 1 / 2‖ ≤ (3 * ‖s‖) * (5 / 2 * (1 + |s.im|)) :=
          mul_le_mul e1 e2 (norm_nonneg _) (by positivity)
      _ = 3 * (5 / 2 * (1 + |s.im|)) * ‖s‖ := by ring
  have hn : ‖(4 : ℂ) * (Real.pi : ℂ)‖ = 4 * Real.pi := by
    rw [norm_mul]; simp [abs_of_pos Real.pi_pos]
  rw [norm_mul, norm_mul, hn]
  calc 4 * Real.pi * ‖(s + 1) * (s + 1 / 2) / s‖ * ‖Complex.betaIntegral (s + 1) (1 / 2)‖
      ≤ 4 * Real.pi * (3 * (5 / 2 * (1 + |s.im|))) * Kbeta := by gcongr
    _ = 4 * Real.pi * (3 * (5 / 2)) * Kbeta * (1 + |s.im|) := by ring

/-! ## The sharp exponent 1/2: splitting the Beta integral at 1 - eps, one integration by parts -/

lemma tail_integral (ε : ℝ) :
    ∫ x in (1 - ε)..1, (1 - x) ^ (-(1 / 2) : ℝ) = 2 * Real.sqrt ε := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(1 / 2) : ℝ)) 1,
    show (1 : ℝ) - 1 = 0 by ring, show (1 : ℝ) - (1 - ε) = ε by ring,
    integral_rpow (Or.inl (by norm_num)), show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num,
    Real.zero_rpow (by norm_num), Real.sqrt_eq_rpow]
  ring

lemma tail_bound {s : ℂ} (hs : 0 < s.re) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ‖∫ x in (1 - ε)..1, (x : ℂ) ^ (s + 1 - 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖ ≤
      2 * Real.sqrt ε := by
  have hg : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-(1 / 2) : ℝ))
      MeasureTheory.volume (1 - ε) 1 := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (r := -(1 / 2)) (a := 0) (b := ε)
      (by norm_num)).comp_sub_left 1
    rw [sub_zero] at h
    exact h.symm
  rw [← tail_integral ε]
  refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    (Filter.Eventually.of_forall (fun x hx => ?_)) hg
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hx1 : x ≤ 1 := hx.2
  rw [norm_mul]
  have e1 : ‖(x : ℂ) ^ (s + 1 - 1)‖ ≤ 1 := by
    rw [add_sub_cancel_right, Complex.norm_cpow_eq_rpow_re_of_nonneg hx0 hs.ne']
    exact Real.rpow_le_one hx0 hx1 hs.le
  have e2 : ‖(1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖ = (1 - x) ^ (-(1 / 2) : ℝ) := by
    rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_nonneg (by linarith) (by norm_num)]
    congr 1
    norm_num
  rw [e2]
  calc _ ≤ 1 * (1 - x) ^ (-(1 / 2) : ℝ) :=
        mul_le_mul_of_nonneg_right e1 (Real.rpow_nonneg (by linarith) _)
    _ = _ := one_mul _

lemma head_bound {s : ℂ} (hs : 0 < s.re) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ‖∫ x in (0 : ℝ)..(1 - ε), (x : ℂ) ^ (s + 1 - 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖ ≤
      2 * ε ^ (-(1 / 2) : ℝ) / ‖s + 1‖ := by
  have ha : (0 : ℝ) ≤ 1 - ε := by linarith
  have hu : 0 < (s + 1).re := by simp; linarith
  have hu1 : 0 < (s + 1 - 1).re := by simp; linarith
  have hs1 : s + 1 ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hR0 : 0 < ‖s + 1‖ := norm_pos_iff.mpr hs1
  have hslit : ∀ x : ℝ, x ≤ 1 - ε → (1 - (x : ℂ)) ∈ Complex.slitPlane := by
    intro x hx
    rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_mem_slitPlane.2 (by linarith)
  have hcB : ∀ w : ℂ, ContinuousOn (fun y : ℝ => (1 - (y : ℂ)) ^ w) (Set.Icc 0 (1 - ε)) := by
    intro w x hx
    have h1 : ContinuousAt (fun y : ℝ => 1 - (y : ℂ)) x := by fun_prop
    exact (ContinuousAt.comp (g := fun z : ℂ => z ^ w) (f := fun y : ℝ => 1 - (y : ℂ))
      (continuousAt_cpow_const (hslit x hx.2)) h1).continuousWithinAt
  have hcA : ∀ w : ℂ, 0 < w.re →
      ContinuousOn (fun y : ℝ => (y : ℂ) ^ w) (Set.Icc 0 (1 - ε)) := by
    intro w hw x hx
    exact (ContinuousAt.comp (g := fun z : ℂ => z ^ w)
      (continuousAt_cpow_const_of_re_pos (Or.inl (by simpa using hx.1)) hw)
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hder : ∀ x ∈ Set.Ioo (0 : ℝ) (1 - ε), HasDerivAt
      (fun x : ℝ => (x : ℂ) ^ (s + 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1))
      ((s + 1) * ((x : ℂ) ^ (s + 1 - 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)) -
        ((1 / 2 : ℂ) - 1) * ((x : ℂ) ^ (s + 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1 - 1))) x := by
    intro x hx
    have U : HasDerivAt (fun y : ℂ => y ^ (s + 1)) ((s + 1) * (x : ℂ) ^ (s + 1 - 1)) ↑x := by
      have := (hasDerivAt_id' (x : ℂ)).cpow_const (c := s + 1)
        (Complex.ofReal_mem_slitPlane.2 hx.1)
      convert this using 1
      ring
    have V : HasDerivAt (fun y : ℂ => (1 - y) ^ ((1 / 2 : ℂ) - 1))
        (-((1 / 2 : ℂ) - 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1 - 1)) ↑x := by
      have B : HasDerivAt (fun y : ℂ => 1 - y) (-1) ↑x := (hasDerivAt_id' (x : ℂ)).const_sub 1
      have := B.cpow_const (c := (1 / 2 : ℂ) - 1) (hslit x hx.2.le)
      convert this using 1
      ring
    convert (U.mul V).comp_ofReal using 1
    ring
  have hcF : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (s + 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1))
      (Set.Icc 0 (1 - ε)) := (hcA _ hu).mul (hcB _)
  have hint1 : IntervalIntegrable
      (fun x : ℝ => (x : ℂ) ^ (s + 1 - 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1))
      MeasureTheory.volume 0 (1 - ε) :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le ha]; exact (hcA _ hu1).mul (hcB _))
  have hint2 : IntervalIntegrable
      (fun x : ℝ => (x : ℂ) ^ (s + 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1 - 1))
      MeasureTheory.volume 0 (1 - ε) :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le ha]; exact (hcA _ hu).mul (hcB _))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha hcF hder
    ((hint1.const_mul (s + 1)).sub (hint2.const_mul ((1 / 2 : ℂ) - 1)))
  rw [intervalIntegral.integral_sub (hint1.const_mul _) (hint2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hFTC
  have hF0 : ((0 : ℝ) : ℂ) ^ (s + 1) * (1 - ((0 : ℝ) : ℂ)) ^ ((1 / 2 : ℂ) - 1) = 0 := by
    rw [Complex.ofReal_zero, Complex.zero_cpow hs1, zero_mul]
  rw [hF0, sub_zero] at hFTC
  set I := ∫ x in (0 : ℝ)..(1 - ε), (x : ℂ) ^ (s + 1 - 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1)
  set J := ∫ x in (0 : ℝ)..(1 - ε), (x : ℂ) ^ (s + 1) * (1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1 - 1)
  set Fa := ((1 - ε : ℝ) : ℂ) ^ (s + 1) * (1 - ((1 - ε : ℝ) : ℂ)) ^ ((1 / 2 : ℂ) - 1)
  have hpos : 0 < ε ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hε _
  have hFa : ‖Fa‖ ≤ ε ^ (-(1 / 2) : ℝ) := by
    rw [norm_mul]
    have e1 : ‖((1 - ε : ℝ) : ℂ) ^ (s + 1)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_nonneg ha hu.ne']
      exact Real.rpow_le_one ha (by linarith) hu.le
    have e2 : ‖(1 - ((1 - ε : ℝ) : ℂ)) ^ ((1 / 2 : ℂ) - 1)‖ = ε ^ (-(1 / 2) : ℝ) := by
      rw [show (1 - ((1 - ε : ℝ) : ℂ)) = ((ε : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hε]
      congr 1
      norm_num
    rw [e2]
    calc _ ≤ 1 * ε ^ (-(1 / 2) : ℝ) := mul_le_mul_of_nonneg_right e1 hpos.le
      _ = _ := one_mul _
  have hJ : ‖J‖ ≤ 2 * ε ^ (-(1 / 2) : ℝ) := by
    have hg : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (-(3 / 2) : ℝ))
        MeasureTheory.volume 0 (1 - ε) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ha]
      exact ContinuousOn.rpow_const (f := fun x : ℝ => 1 - x) (by fun_prop)
        (fun x hx => Or.inl (by
          have := hx.2
          show (1 : ℝ) - x ≠ 0
          intro h
          linarith))
    have hval : ∫ x in (0 : ℝ)..(1 - ε), (1 - x) ^ (-(3 / 2) : ℝ) =
        ((1 : ℝ) ^ ((-(3 / 2) : ℝ) + 1) - ε ^ ((-(3 / 2) : ℝ) + 1)) / ((-(3 / 2) : ℝ) + 1) := by
      rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-(3 / 2) : ℝ)) 1,
        show (1 : ℝ) - (1 - ε) = ε by ring, sub_zero,
        integral_rpow (Or.inr ⟨by norm_num, ?_⟩)]
      rw [Set.uIcc_of_le hε1.le]
      intro h
      linarith [h.1]
    have hval' : ∫ x in (0 : ℝ)..(1 - ε), (1 - x) ^ (-(3 / 2) : ℝ) ≤ 2 * ε ^ (-(1 / 2) : ℝ) := by
      rw [hval, Real.one_rpow, show (-(3 / 2) : ℝ) + 1 = -(1 / 2) by norm_num,
        div_le_iff_of_neg (by norm_num)]
      linarith
    refine (intervalIntegral.norm_integral_le_of_norm_le ha
      (Filter.Eventually.of_forall (fun x hx => ?_)) hg).trans hval'
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : x ≤ 1 - ε := hx.2
    rw [norm_mul]
    have e1 : ‖(x : ℂ) ^ (s + 1)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_nonneg hx0 hu.ne']
      exact Real.rpow_le_one hx0 (by linarith) hu.le
    have e2 : ‖(1 - (x : ℂ)) ^ ((1 / 2 : ℂ) - 1 - 1)‖ = (1 - x) ^ (-(3 / 2) : ℝ) := by
      rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      congr 1
      norm_num
    rw [e2]
    calc _ ≤ 1 * (1 - x) ^ (-(3 / 2) : ℝ) :=
          mul_le_mul_of_nonneg_right e1 (Real.rpow_nonneg (by linarith) _)
      _ = _ := one_mul _
  have hc : ‖(1 / 2 : ℂ) - 1‖ = 1 / 2 := by
    rw [show (1 / 2 : ℂ) - 1 = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
    norm_num
  have hI : (s + 1) * I = Fa + ((1 / 2 : ℂ) - 1) * J := by linear_combination hFTC
  rw [le_div_iff₀ hR0]
  calc ‖I‖ * ‖s + 1‖ = ‖Fa + ((1 / 2 : ℂ) - 1) * J‖ := by rw [← hI, norm_mul, mul_comm]
    _ ≤ ‖Fa‖ + ‖(1 / 2 : ℂ) - 1‖ * ‖J‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul ((1 / 2 : ℂ) - 1) J]
    _ ≤ ε ^ (-(1 / 2) : ℝ) + 1 / 2 * (2 * ε ^ (-(1 / 2) : ℝ)) := by
        rw [hc]; gcongr
    _ = 2 * ε ^ (-(1 / 2) : ℝ) := by ring

lemma mul_four_div_sqrt {R : ℝ} (hR : 0 < R) : R * (4 / Real.sqrt R) = 4 * Real.sqrt R := by
  have h := Real.mul_self_sqrt hR.le
  have hq := Real.sqrt_pos.2 hR
  rw [mul_div_assoc', div_eq_iff hq.ne']
  linear_combination (-4 : ℝ) * h

/-- The Beta integral decays: |B(s+1, 1/2)| <= 4 |s+1|^(-1/2) for Re s > 0. -/
lemma norm_betaIntegral_le_sqrt {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.betaIntegral (s + 1) (1 / 2)‖ ≤ 4 / Real.sqrt ‖s + 1‖ := by
  have hre : (s + 1).re = s.re + 1 := by simp
  have hR : 1 < ‖s + 1‖ := by
    have := le_trans (le_abs_self _) (Complex.abs_re_le_norm (s + 1))
    rw [hre] at this
    linarith
  set R := ‖s + 1‖ with hR_def
  set ε : ℝ := 1 / R with hε_def
  have hε : 0 < ε := by positivity
  have hε1 : ε < 1 := by rw [hε_def, div_lt_one (by linarith)]; exact hR
  have ha : (0 : ℝ) ≤ 1 - ε := by linarith
  have hconv := Complex.betaIntegral_convergent (u := s + 1) (v := 1 / 2)
    (by rw [hre]; linarith) (by norm_num)
  have hI1 := hconv.mono_set (c := 0) (d := 1 - ε) (by
    rw [Set.uIcc_of_le ha, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl (by linarith))
  have hI2 := hconv.mono_set (c := 1 - ε) (d := 1) (by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc ha le_rfl)
  rw [Complex.betaIntegral, ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  refine (norm_add_le _ _).trans ?_
  have h1 := head_bound hs hε hε1
  have h2 := tail_bound hs hε hε1
  have hq : 0 < Real.sqrt R := Real.sqrt_pos.2 (by linarith)
  have hsq : Real.sqrt R * Real.sqrt R = R := Real.mul_self_sqrt (by linarith)
  have hse : Real.sqrt ε = (Real.sqrt R)⁻¹ := by rw [hε_def, one_div, Real.sqrt_inv]
  have hpow : ε ^ (-(1 / 2) : ℝ) = Real.sqrt R := by
    rw [Real.rpow_neg hε.le, ← Real.sqrt_eq_rpow, hse, inv_inv]
  rw [hpow] at h1
  rw [hse] at h2
  have h3 : 2 * Real.sqrt R / R = 2 / Real.sqrt R := by
    rw [div_eq_div_iff (by linarith) hq.ne', mul_assoc, hsq]
  calc _ ≤ 2 * Real.sqrt R / R + 2 * (Real.sqrt R)⁻¹ := add_le_add h1 h2
    _ = 4 / Real.sqrt R := by rw [h3]; ring

/-- Item 2 with the sharp exponent: |1/A(s)| <= 64 pi (1+|Im s|)^(1/2) on 1/2 <= Re s <= 2. -/
theorem A_inv_bound_sqrt : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 →
    ‖(A s)⁻¹‖ ≤ C * (1 + |s.im|) ^ (1 / 2 : ℝ) := by
  refine ⟨64 * Real.pi, by positivity, fun s h1 h2 => ?_⟩
  have hs : 0 < s.re := by linarith
  rw [A_inv_eq hs]
  have hsn : (1 / 2 : ℝ) ≤ ‖s‖ :=
    le_trans h1 (le_trans (le_abs_self _) (Complex.abs_re_le_norm s))
  have hs0 : 0 < ‖s‖ := by linarith
  have e2 : ‖s + 1 / 2‖ ≤ 2 * ‖s‖ := by
    have := norm_add_le s (1 / 2)
    norm_num at this
    linarith
  have eR : ‖s + 1‖ ≤ 3 * (1 + |s.im|) := by
    have := Complex.norm_le_abs_re_add_abs_im (s + 1)
    have hre : (s + 1).re = s.re + 1 := by simp
    have him : (s + 1).im = s.im := by simp
    rw [hre, him, abs_of_pos (by linarith)] at this
    linarith [abs_nonneg s.im]
  have hR0 : 0 < ‖s + 1‖ := by
    have := le_trans (le_abs_self _) (Complex.abs_re_le_norm (s + 1))
    have hre : (s + 1).re = s.re + 1 := by simp
    rw [hre] at this
    linarith
  have hB := norm_betaIntegral_le_sqrt hs
  have hRB : ‖s + 1‖ * ‖Complex.betaIntegral (s + 1) (1 / 2)‖ ≤ 4 * Real.sqrt ‖s + 1‖ := by
    calc _ ≤ ‖s + 1‖ * (4 / Real.sqrt ‖s + 1‖) := by gcongr
      _ = _ := mul_four_div_sqrt hR0
  have h32 : Real.sqrt 3 ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hq3 : Real.sqrt ‖s + 1‖ ≤ 2 * (1 + |s.im|) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt ‖s + 1‖ ≤ Real.sqrt (3 * (1 + |s.im|)) := Real.sqrt_le_sqrt eR
      _ = Real.sqrt 3 * Real.sqrt (1 + |s.im|) := Real.sqrt_mul (by norm_num) _
      _ ≤ 2 * Real.sqrt (1 + |s.im|) := by gcongr
  have hdiv : ‖s + 1 / 2‖ / ‖s‖ ≤ 2 := by rw [div_le_iff₀ hs0]; exact e2
  have hn : ‖(4 : ℂ) * (Real.pi : ℂ)‖ = 4 * Real.pi := by
    rw [norm_mul]; simp [abs_of_pos Real.pi_pos]
  rw [norm_mul, norm_mul, hn, norm_div, norm_mul]
  calc 4 * Real.pi * (‖s + 1‖ * ‖s + 1 / 2‖ / ‖s‖) * ‖Complex.betaIntegral (s + 1) (1 / 2)‖
      = 4 * Real.pi * (‖s + 1 / 2‖ / ‖s‖) *
          (‖s + 1‖ * ‖Complex.betaIntegral (s + 1) (1 / 2)‖) := by ring
    _ ≤ 4 * Real.pi * 2 * (4 * Real.sqrt ‖s + 1‖) := by gcongr
    _ ≤ 4 * Real.pi * 2 * (4 * (2 * (1 + |s.im|) ^ (1 / 2 : ℝ))) := by gcongr
    _ = 64 * Real.pi * (1 + |s.im|) ^ (1 / 2 : ℝ) := by ring

/-- |Gamma(z)| <= Gamma(Re z) for Re z > 0. -/
lemma norm_Gamma_le_Gamma_re {z : ℂ} (hz : 0 < z.re) : ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz, Complex.GammaIntegral]
  refine le_trans (MeasureTheory.norm_integral_le_integral_norm _) (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  simp

lemma real_Gamma_le_24 {x : ℝ} (h1 : 2 ≤ x) (h2 : x ≤ 5) : Real.Gamma x ≤ 24 := by
  have hseg : x ∈ segment ℝ (2 : ℝ) 5 := by
    rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩
  have h := Real.convexOn_Gamma.le_on_segment (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
    (by norm_num : (5 : ℝ) ∈ Set.Ioi 0) hseg
  have g5 : Real.Gamma 5 = 24 := by
    rw [show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [Real.Gamma_two, g5] at h
  linarith [le_max_left (1 : ℝ) 24, max_le (by norm_num : (1 : ℝ) ≤ 24) le_rfl]

/-- Item 3: the diagonal factor Gamma(2s+1)(4 pi)^(-2s-1) is bounded by 24 on the strip. -/
theorem diag_factor_bound (s : ℂ) (h1 : 1 / 2 ≤ s.re) (h2 : s.re ≤ 2) :
    ‖Complex.Gamma (2 * s + 1) * (4 * Real.pi) ^ (-(2 * s) - 1)‖ ≤ 24 := by
  rw [norm_mul]
  have hre : (2 * s + 1).re = 2 * s.re + 1 := by simp
  have hG : ‖Complex.Gamma (2 * s + 1)‖ ≤ 24 :=
    (norm_Gamma_le_Gamma_re (by rw [hre]; linarith)).trans
      (by rw [hre]; exact real_Gamma_le_24 (by linarith) (by linarith))
  have hP : ‖(4 * (Real.pi : ℂ)) ^ (-(2 * s) - 1)‖ ≤ 1 := by
    have h4 : (4 * (Real.pi : ℂ)) = ((4 * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [h4, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · nlinarith [Real.pi_gt_three]
    · simp; linarith
  calc _ ≤ 24 * 1 := mul_le_mul hG hP (norm_nonneg _) (by norm_num)
    _ = 24 := by norm_num

end

end DISoft
