import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.KernelMellinB

/-!
# Gamma function sizes on vertical lines without Stirling (for Lemma A.4)

* `norm_betaIntegral_le_rpow`: |B(w,b)| <= (1/b + 2) |w|^(-b) for Re w >= 1, |w| > 1, 0 < b < 1
  (split the Beta integral at 1 - 1/|w|, integrate by parts once on the left piece, as in
  GammaFactor.lean).
* `gamma_ratio_bound`: |Gamma(a+2+i tau)| <= Rc(a) (1+|tau|)^(2a+1) |Gamma(1-a+i tau)|, -1 < a < 0.
* `norm_sin_pi_mul`: |sin(pi(a+i tau))|^2 = sin(pi a)^2 + sinh(pi tau)^2.
* `norm_Gamma_mul_Gamma_two`: |Gamma(v) Gamma(v+2)| <= pi/|sin(pi v)| Rc(a) (1+|tau|)^(2a+1).
-/

namespace DISoft

open Complex MeasureTheory Set Filter Topology

noncomputable section

lemma tail_bound_b {w : ℂ} (hw : 1 < w.re) {b : ℝ} (hb : 0 < b) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε < 1) :
    ‖∫ x in (1 - ε)..1, (x : ℂ) ^ (w - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)‖ ≤ ε ^ b / b := by
  have hg : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (b - 1)) volume (1 - ε) 1 := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (r := b - 1) (a := 0) (b := ε)
      (by linarith)).comp_sub_left 1
    rw [sub_zero] at h
    exact h.symm
  have hval : ∫ x in (1 - ε)..1, (1 - x) ^ (b - 1) = ε ^ b / b := by
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (b - 1)) 1,
      show (1 : ℝ) - 1 = 0 by ring, show (1 : ℝ) - (1 - ε) = ε by ring,
      integral_rpow (Or.inl (by linarith)), show b - 1 + 1 = b by ring,
      Real.zero_rpow hb.ne', sub_zero]
  rw [← hval]
  refine intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    (Eventually.of_forall (fun x hx => ?_)) hg
  have hx0 : 0 ≤ x := by linarith [hx.1]
  have hx1 : x ≤ 1 := hx.2
  rw [norm_mul]
  have hre : 0 < (w - 1).re := by simp; linarith
  have e1 : ‖(x : ℂ) ^ (w - 1)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_nonneg hx0 hre.ne']
    exact Real.rpow_le_one hx0 hx1 hre.le
  have e2 : ‖(1 - (x : ℂ)) ^ ((b : ℂ) - 1)‖ = (1 - x) ^ (b - 1) := by
    rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring]
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ 1 - x by linarith) with h0 | h0
    · rw [← h0]
      by_cases hb1 : b = 1
      · rw [hb1]; simp
      · rw [Complex.ofReal_zero, Complex.zero_cpow (by
          intro h; apply hb1; have := congrArg Complex.re h; simp at this; linarith),
          Real.zero_rpow (by intro h; apply hb1; linarith)]
        simp
    · rw [Complex.norm_cpow_eq_rpow_re_of_pos h0]
      simp
  rw [e2]
  calc _ ≤ 1 * (1 - x) ^ (b - 1) :=
        mul_le_mul_of_nonneg_right e1 (Real.rpow_nonneg (by linarith) _)
    _ = _ := one_mul _

lemma head_bound_b {w : ℂ} (hw : 1 < w.re) {b : ℝ} (hb : 0 < b) (hb1 : b < 1) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    ‖∫ x in (0 : ℝ)..(1 - ε), (x : ℂ) ^ (w - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)‖ ≤
      2 * ε ^ (b - 1) / ‖w‖ := by
  have ha : (0 : ℝ) ≤ 1 - ε := by linarith
  have hu : 0 < w.re := by linarith
  have hu1 : 0 < (w - 1).re := by simp; linarith
  have hw0 : w ≠ 0 := by intro h; rw [h] at hu; simp at hu
  have hR0 : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hslit : ∀ x : ℝ, x ≤ 1 - ε → (1 - (x : ℂ)) ∈ Complex.slitPlane := by
    intro x hx
    rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_mem_slitPlane.2 (by linarith)
  have hcB : ∀ c : ℂ, ContinuousOn (fun y : ℝ => (1 - (y : ℂ)) ^ c) (Set.Icc 0 (1 - ε)) := by
    intro c x hx
    have h1 : ContinuousAt (fun y : ℝ => 1 - (y : ℂ)) x := by fun_prop
    exact (ContinuousAt.comp (g := fun z : ℂ => z ^ c) (f := fun y : ℝ => 1 - (y : ℂ))
      (continuousAt_cpow_const (hslit x hx.2)) h1).continuousWithinAt
  have hcA : ∀ c : ℂ, 0 < c.re →
      ContinuousOn (fun y : ℝ => (y : ℂ) ^ c) (Set.Icc 0 (1 - ε)) := by
    intro c hc x hx
    exact (ContinuousAt.comp (g := fun z : ℂ => z ^ c)
      (continuousAt_cpow_const_of_re_pos (Or.inl (by simpa using hx.1)) hc)
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  have hder : ∀ x ∈ Set.Ioo (0 : ℝ) (1 - ε), HasDerivAt
      (fun x : ℝ => (x : ℂ) ^ w * (1 - (x : ℂ)) ^ ((b : ℂ) - 1))
      (w * ((x : ℂ) ^ (w - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)) -
        ((b : ℂ) - 1) * ((x : ℂ) ^ w * (1 - (x : ℂ)) ^ ((b : ℂ) - 1 - 1))) x := by
    intro x hx
    have U : HasDerivAt (fun y : ℂ => y ^ w) (w * (x : ℂ) ^ (w - 1)) ↑x := by
      have := (hasDerivAt_id' (x : ℂ)).cpow_const (c := w)
        (Complex.ofReal_mem_slitPlane.2 hx.1)
      convert this using 1
      ring
    have V : HasDerivAt (fun y : ℂ => (1 - y) ^ ((b : ℂ) - 1))
        (-((b : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1 - 1)) ↑x := by
      have B : HasDerivAt (fun y : ℂ => 1 - y) (-1) ↑x := (hasDerivAt_id' (x : ℂ)).const_sub 1
      have := B.cpow_const (c := (b : ℂ) - 1) (hslit x hx.2.le)
      convert this using 1
      ring
    convert (U.mul V).comp_ofReal using 1
    ring
  have hcF : ContinuousOn (fun x : ℝ => (x : ℂ) ^ w * (1 - (x : ℂ)) ^ ((b : ℂ) - 1))
      (Set.Icc 0 (1 - ε)) := (hcA _ hu).mul (hcB _)
  have hint1 : IntervalIntegrable
      (fun x : ℝ => (x : ℂ) ^ (w - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1))
      MeasureTheory.volume 0 (1 - ε) :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le ha]; exact (hcA _ hu1).mul (hcB _))
  have hint2 : IntervalIntegrable
      (fun x : ℝ => (x : ℂ) ^ w * (1 - (x : ℂ)) ^ ((b : ℂ) - 1 - 1))
      MeasureTheory.volume 0 (1 - ε) :=
    ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le ha]; exact (hcA _ hu).mul (hcB _))
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha hcF hder
    ((hint1.const_mul w).sub (hint2.const_mul ((b : ℂ) - 1)))
  rw [intervalIntegral.integral_sub (hint1.const_mul _) (hint2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hFTC
  have hF0 : ((0 : ℝ) : ℂ) ^ w * (1 - ((0 : ℝ) : ℂ)) ^ ((b : ℂ) - 1) = 0 := by
    rw [Complex.ofReal_zero, Complex.zero_cpow hw0, zero_mul]
  rw [hF0, sub_zero] at hFTC
  set I1 := ∫ x in (0 : ℝ)..(1 - ε), (x : ℂ) ^ (w - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)
  set J := ∫ x in (0 : ℝ)..(1 - ε), (x : ℂ) ^ w * (1 - (x : ℂ)) ^ ((b : ℂ) - 1 - 1)
  set Fa := ((1 - ε : ℝ) : ℂ) ^ w * (1 - ((1 - ε : ℝ) : ℂ)) ^ ((b : ℂ) - 1)
  have hpos : 0 < ε ^ (b - 1) := Real.rpow_pos_of_pos hε _
  have hFa : ‖Fa‖ ≤ ε ^ (b - 1) := by
    rw [norm_mul]
    have e1 : ‖((1 - ε : ℝ) : ℂ) ^ w‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_nonneg ha hu.ne']
      exact Real.rpow_le_one ha (by linarith) hu.le
    have e2 : ‖(1 - ((1 - ε : ℝ) : ℂ)) ^ ((b : ℂ) - 1)‖ = ε ^ (b - 1) := by
      rw [show (1 - ((1 - ε : ℝ) : ℂ)) = ((ε : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos hε]
      simp
    rw [e2]
    calc _ ≤ 1 * ε ^ (b - 1) := mul_le_mul_of_nonneg_right e1 hpos.le
      _ = _ := one_mul _
  have hJ : (1 - b) * ‖J‖ ≤ ε ^ (b - 1) := by
    have hg : IntervalIntegrable (fun x : ℝ => (1 - x) ^ (b - 2))
        MeasureTheory.volume 0 (1 - ε) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le ha]
      exact ContinuousOn.rpow_const (f := fun x : ℝ => 1 - x) (by fun_prop)
        (fun x hx => Or.inl (by
          have := hx.2
          show (1 : ℝ) - x ≠ 0
          intro h
          linarith))
    have hval : ∫ x in (0 : ℝ)..(1 - ε), (1 - x) ^ (b - 2) =
        ((1 : ℝ) ^ (b - 2 + 1) - ε ^ (b - 2 + 1)) / (b - 2 + 1) := by
      rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (b - 2)) 1,
        show (1 : ℝ) - (1 - ε) = ε by ring, sub_zero,
        integral_rpow (Or.inr ⟨by linarith, ?_⟩)]
      rw [Set.uIcc_of_le hε1.le]
      intro h
      linarith [h.1]
    have hval' : (1 - b) * ∫ x in (0 : ℝ)..(1 - ε), (1 - x) ^ (b - 2) ≤ ε ^ (b - 1) := by
      rw [hval, Real.one_rpow, show b - 2 + 1 = b - 1 by ring]
      have hb1' : b - 1 ≠ 0 := by linarith
      rw [show (1 - b) * ((1 - ε ^ (b - 1)) / (b - 1)) = ε ^ (b - 1) - 1 by
        field_simp; ring]
      linarith
    have hJle : ‖J‖ ≤ ∫ x in (0 : ℝ)..(1 - ε), (1 - x) ^ (b - 2) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ha
        (Filter.Eventually.of_forall (fun x hx => ?_)) hg
      have hx0 : 0 ≤ x := hx.1.le
      have hx1 : x ≤ 1 - ε := hx.2
      rw [norm_mul]
      have e1 : ‖(x : ℂ) ^ w‖ ≤ 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_nonneg hx0 hu.ne']
        exact Real.rpow_le_one hx0 (by linarith) hu.le
      have e2 : ‖(1 - (x : ℂ)) ^ ((b : ℂ) - 1 - 1)‖ = (1 - x) ^ (b - 2) := by
        rw [show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
        congr 1
        simp
        ring
      rw [e2]
      calc _ ≤ 1 * (1 - x) ^ (b - 2) :=
            mul_le_mul_of_nonneg_right e1 (Real.rpow_nonneg (by linarith) _)
        _ = _ := one_mul _
    calc (1 - b) * ‖J‖ ≤ (1 - b) * ∫ x in (0 : ℝ)..(1 - ε), (1 - x) ^ (b - 2) :=
          mul_le_mul_of_nonneg_left hJle (by linarith)
      _ ≤ _ := hval'
  have hc : ‖(b : ℂ) - 1‖ = 1 - b := by
    rw [show (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (by linarith)]
    ring
  have hI : w * I1 = Fa + ((b : ℂ) - 1) * J := by linear_combination hFTC
  rw [le_div_iff₀ hR0]
  calc ‖I1‖ * ‖w‖ = ‖Fa + ((b : ℂ) - 1) * J‖ := by rw [← hI, norm_mul, mul_comm]
    _ ≤ ‖Fa‖ + ‖(b : ℂ) - 1‖ * ‖J‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul ((b : ℂ) - 1) J]
    _ ≤ ε ^ (b - 1) + ε ^ (b - 1) := by rw [hc]; linarith
    _ = 2 * ε ^ (b - 1) := by ring

/-- |B(w,b)| <= (1/b + 2) |w|^(-b) for Re w > 1, 0 < b < 1. -/
theorem norm_betaIntegral_le_rpow {w : ℂ} (hw : 1 < w.re) {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ‖Complex.betaIntegral w b‖ ≤ (1 / b + 2) * ‖w‖ ^ (-b) := by
  have hR : 1 < ‖w‖ := lt_of_lt_of_le hw (le_trans (le_abs_self _) (Complex.abs_re_le_norm w))
  set R := ‖w‖ with hR_def
  set ε : ℝ := 1 / R with hε_def
  have hR0 : 0 < R := by linarith
  have hε : 0 < ε := by positivity
  have hε1 : ε < 1 := by rw [hε_def, div_lt_one hR0]; exact hR
  have ha : (0 : ℝ) ≤ 1 - ε := by linarith
  have hconv := Complex.betaIntegral_convergent (u := w) (v := (b : ℂ))
    (by linarith) (by simp; exact hb)
  have hI1 := hconv.mono_set (c := 0) (d := 1 - ε) (by
    rw [Set.uIcc_of_le ha, Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc le_rfl (by linarith))
  have hI2 := hconv.mono_set (c := 1 - ε) (d := 1) (by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc ha le_rfl)
  rw [Complex.betaIntegral, ← intervalIntegral.integral_add_adjacent_intervals hI1 hI2]
  refine (norm_add_le _ _).trans ?_
  have h1 := head_bound_b hw hb hb1 hε hε1
  have h2 := tail_bound_b hw hb hε hε1
  have e1 : ε ^ (b - 1) = R ^ (1 - b) := by
    rw [hε_def, one_div, Real.inv_rpow hR0.le, ← Real.rpow_neg hR0.le]
    ring_nf
  have e2 : ε ^ b = R ^ (-b) := by
    rw [hε_def, one_div, Real.inv_rpow hR0.le, ← Real.rpow_neg hR0.le]
  have e3 : R ^ (1 - b) / R = R ^ (-b) := by
    rw [Real.rpow_sub hR0, Real.rpow_one]
    field_simp
    rw [Real.rpow_neg hR0.le]
    field_simp
  rw [e1] at h1
  rw [e2] at h2
  calc _ ≤ 2 * R ^ (1 - b) / R + R ^ (-b) / b := add_le_add h1 h2
    _ = 2 * (R ^ (1 - b) / R) + R ^ (-b) / b := by ring
    _ = (1 / b + 2) * R ^ (-b) := by rw [e3]; field_simp; ring

/-! ## Gamma ratios on a vertical line -/

lemma norm_Gamma_ofReal {b : ℝ} (hb : 0 < b) : ‖Complex.Gamma (b : ℂ)‖ = Real.Gamma b := by
  rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.Gamma_pos_of_pos hb)]

/-- |Gamma(w)| <= (1/b+2)/Gamma(b) |w|^(-b) |Gamma(w+b)| for Re w > 1, 0 < b < 1. -/
lemma norm_Gamma_le_shift {w : ℂ} (hw : 1 < w.re) {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ‖Complex.Gamma w‖ ≤ (1 / b + 2) / Real.Gamma b * ‖w‖ ^ (-b) * ‖Complex.Gamma (w + b)‖ := by
  have h := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := w) (t := (b : ℂ)) (by linarith)
    (by simp; exact hb)
  have hG := Real.Gamma_pos_of_pos hb
  have hB := norm_betaIntegral_le_rpow hw hb hb1
  have hn := congrArg norm h
  rw [norm_mul, norm_mul, norm_Gamma_ofReal hb] at hn
  have key : ‖Complex.Gamma w‖ * Real.Gamma b ≤
      ‖Complex.Gamma (w + b)‖ * ((1 / b + 2) * ‖w‖ ^ (-b)) := by
    rw [hn]
    exact mul_le_mul_of_nonneg_left hB (norm_nonneg _)
  calc ‖Complex.Gamma w‖ = ‖Complex.Gamma w‖ * Real.Gamma b / Real.Gamma b := by field_simp
    _ ≤ ‖Complex.Gamma (w + b)‖ * ((1 / b + 2) * ‖w‖ ^ (-b)) / Real.Gamma b := by gcongr
    _ = _ := by ring

/-- The exponent b(a) used in the ratio bound. -/
def bA (a : ℝ) : ℝ := if -1 / 2 ≤ a then -2 * a else -(2 * a + 1)

/-- The constant of the ratio bound. -/
def Rc (a : ℝ) : ℝ := 2 * ((1 / bA a + 2) / Real.Gamma (bA a))

lemma norm_le_two_mul (x τ : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 2) :
    ‖(x : ℂ) + τ * I‖ ≤ 2 * (1 + |τ|) := by
  rw [Complex.norm_add_mul_I]
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [abs_nonneg τ, sq_abs τ]

lemma one_add_le_two_norm (x τ : ℝ) (hx : 1 ≤ x) :
    1 + |τ| ≤ 2 * ‖(x : ℂ) + τ * I‖ := by
  rw [Complex.norm_add_mul_I]
  have h1 : x ≤ Real.sqrt (x ^ 2 + τ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg τ])
  have h2 : |τ| ≤ Real.sqrt (x ^ 2 + τ ^ 2) :=
    Real.le_sqrt_of_sq_le (by rw [sq_abs]; nlinarith [sq_nonneg x])
  linarith

/-- |Gamma(a+2+i tau)| <= Rc(a) (1+|tau|)^(2a+1) |Gamma(1-a+i tau)| for -1 < a < 0. -/
theorem gamma_ratio_bound {a : ℝ} (ha : -1 < a) (ha0 : a < 0) (τ : ℝ) :
    ‖Complex.Gamma ((a : ℂ) + τ * I + 2)‖ ≤
      Rc a * (1 + |τ|) ^ (2 * a + 1) * ‖Complex.Gamma (((1 - a : ℝ) : ℂ) + τ * I)‖ := by
  have hτ0 : 0 ≤ |τ| := abs_nonneg τ
  have hT : 0 < 1 + |τ| := by linarith
  rcases lt_trichotomy a (-1 / 2) with hlt | heq | hgt
  · -- b = -(2a+1), w = a + 2 + i tau, w + b = 1 - a + i tau
    have hbA : bA a = -(2 * a + 1) := by
      unfold bA
      split_ifs with h
      · linarith
      · rfl
    set b := -(2 * a + 1) with hb_def
    have hb : 0 < b := by linarith
    have hb1 : b < 1 := by linarith
    set w : ℂ := ((a + 2 : ℝ) : ℂ) + τ * I with hw_def
    have hwre : 1 < w.re := by simp [hw_def]; linarith
    have h := norm_Gamma_le_shift hwre hb hb1
    have e1 : (a : ℂ) + τ * I + 2 = w := by rw [hw_def]; push_cast; ring
    have e2 : w + (b : ℂ) = ((1 - a : ℝ) : ℂ) + τ * I := by rw [hw_def, hb_def]; push_cast; ring
    rw [e2] at h
    rw [e1]
    have hwn : 1 + |τ| ≤ 2 * ‖w‖ := one_add_le_two_norm (a + 2) τ (by linarith)
    have hw0 : 0 < ‖w‖ := by linarith
    have hpow : ‖w‖ ^ (-b) ≤ 2 * (1 + |τ|) ^ (2 * a + 1) := by
      rw [show -b = 2 * a + 1 by rw [hb_def]; ring]
      have h1 : ‖w‖ ^ (2 * a + 1) ≤ ((1 + |τ|) / 2) ^ (2 * a + 1) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      rw [Real.div_rpow hT.le (by norm_num)] at h1
      have h2 : (2 : ℝ) ^ (2 * a + 1) ≥ 1 / 2 := by
        have : (2 : ℝ) ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (2 * a + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        rw [Real.rpow_neg_one] at this
        linarith
      have h3 : 0 < (2 : ℝ) ^ (2 * a + 1) := by positivity
      calc ‖w‖ ^ (2 * a + 1) ≤ (1 + |τ|) ^ (2 * a + 1) / 2 ^ (2 * a + 1) := h1
        _ ≤ (1 + |τ|) ^ (2 * a + 1) / (1 / 2) := by
            apply div_le_div_of_nonneg_left (by positivity) (by norm_num) h2
        _ = 2 * (1 + |τ|) ^ (2 * a + 1) := by ring
    have hC : 0 ≤ (1 / b + 2) / Real.Gamma b := by
      have := Real.Gamma_pos_of_pos hb
      positivity
    unfold Rc
    rw [hbA]
    calc ‖Complex.Gamma w‖ ≤ (1 / b + 2) / Real.Gamma b * ‖w‖ ^ (-b) *
          ‖Complex.Gamma (((1 - a : ℝ) : ℂ) + τ * I)‖ := h
      _ ≤ (1 / b + 2) / Real.Gamma b * (2 * (1 + |τ|) ^ (2 * a + 1)) *
          ‖Complex.Gamma (((1 - a : ℝ) : ℂ) + τ * I)‖ := by gcongr
      _ = _ := by ring
  · -- a = -1/2: both sides are the same Gamma value
    have hbA : bA a = 1 := by
      unfold bA
      split_ifs with h
      · rw [heq]; norm_num
      · exfalso; linarith
    unfold Rc
    rw [hbA, Real.Gamma_one, heq]
    have e : ((-1 / 2 : ℝ) : ℂ) + τ * I + 2 = ((1 - (-1 / 2) : ℝ) : ℂ) + τ * I := by
      push_cast; ring
    rw [e, show 2 * (-1 / 2 : ℝ) + 1 = 0 by norm_num, Real.rpow_zero]
    have := norm_nonneg (Complex.Gamma (((1 - (-1 / 2) : ℝ) : ℂ) + τ * I))
    nlinarith
  · -- b = -2a, z = 1 - a + i tau, w = z + (2a+1) = a + 2 + i tau
    have hbA : bA a = -2 * a := by
      unfold bA
      split_ifs with h
      · rfl
      · exfalso; linarith
    set b := -2 * a with hb_def
    have hb : 0 < b := by linarith
    have hb1 : b < 1 := by linarith
    set z : ℂ := ((1 - a : ℝ) : ℂ) + τ * I with hz_def
    set w : ℂ := ((a + 2 : ℝ) : ℂ) + τ * I with hw_def
    have hwre : 1 < w.re := by simp [hw_def]; linarith
    have hz0 : z ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [hz_def] at this; linarith
    have e1 : (a : ℂ) + τ * I + 2 = w := by rw [hw_def]; push_cast; ring
    have e2 : w + (b : ℂ) = z + 1 := by rw [hw_def, hz_def, hb_def]; push_cast; ring
    have hG := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := w) (t := (b : ℂ)) (by linarith)
      (by simp; exact hb)
    rw [e2, Complex.Gamma_add_one _ hz0] at hG
    have hn := congrArg norm hG
    rw [norm_mul, norm_mul, norm_mul, norm_Gamma_ofReal hb] at hn
    have hB := norm_betaIntegral_le_rpow hwre hb hb1
    have hGb := Real.Gamma_pos_of_pos hb
    have hzw : ‖z‖ ≤ ‖w‖ := by
      rw [hz_def, hw_def, Complex.norm_add_mul_I, Complex.norm_add_mul_I]
      apply Real.sqrt_le_sqrt
      nlinarith
    have hw1 : 1 < ‖w‖ := lt_of_lt_of_le hwre (le_trans (le_abs_self _) (Complex.abs_re_le_norm w))
    have hw0 : 0 < ‖w‖ := by linarith
    have hzpow : ‖z‖ * ‖w‖ ^ (-b) ≤ ‖w‖ ^ (2 * a + 1) := by
      calc ‖z‖ * ‖w‖ ^ (-b) ≤ ‖w‖ * ‖w‖ ^ (-b) :=
            mul_le_mul_of_nonneg_right hzw (by positivity)
        _ = ‖w‖ ^ (2 * a + 1) := by
            rw [show (2 * a + 1) = 1 + (-b) by rw [hb_def]; ring, Real.rpow_add hw0,
              Real.rpow_one]
    have hwn : ‖w‖ ≤ 2 * (1 + |τ|) := norm_le_two_mul (a + 2) τ (by linarith) (by linarith)
    have hpow : ‖w‖ ^ (2 * a + 1) ≤ 2 * (1 + |τ|) ^ (2 * a + 1) := by
      calc ‖w‖ ^ (2 * a + 1) ≤ (2 * (1 + |τ|)) ^ (2 * a + 1) :=
            Real.rpow_le_rpow hw0.le hwn (by linarith)
        _ = 2 ^ (2 * a + 1) * (1 + |τ|) ^ (2 * a + 1) := Real.mul_rpow (by norm_num) hT.le
        _ ≤ 2 ^ (1 : ℝ) * (1 + |τ|) ^ (2 * a + 1) := by
            gcongr
            · norm_num
            · linarith
        _ = 2 * (1 + |τ|) ^ (2 * a + 1) := by rw [Real.rpow_one]
    rw [e1]
    unfold Rc
    rw [hbA]
    have hmain : ‖Complex.Gamma w‖ * Real.Gamma b ≤
        ‖z‖ * ‖Complex.Gamma z‖ * ((1 / b + 2) * ‖w‖ ^ (-b)) := by
      rw [hn]
      exact mul_le_mul_of_nonneg_left hB (by positivity)
    rw [← le_div_iff₀ hGb] at hmain
    calc ‖Complex.Gamma w‖ ≤ ‖z‖ * ‖Complex.Gamma z‖ * ((1 / b + 2) * ‖w‖ ^ (-b)) /
          Real.Gamma b := hmain
      _ = (1 / b + 2) / Real.Gamma b * (‖z‖ * ‖w‖ ^ (-b)) * ‖Complex.Gamma z‖ := by ring
      _ ≤ (1 / b + 2) / Real.Gamma b * (2 * (1 + |τ|) ^ (2 * a + 1)) * ‖Complex.Gamma z‖ := by
          have hC : 0 ≤ (1 / b + 2) / Real.Gamma b := by
            have := Real.Gamma_pos_of_pos hb
            positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hzpow.trans hpow) hC)
            (norm_nonneg _)
      _ = _ := by ring

/-! ## |sin(pi v)| and the product Gamma(v) Gamma(v+2) -/

lemma pi_mul_eq (a τ : ℝ) :
    (Real.pi : ℂ) * ((a : ℂ) + τ * I) = ((Real.pi * a : ℝ) : ℂ) + ((Real.pi * τ : ℝ) : ℂ) * I := by
  push_cast
  ring

lemma norm_sin_pi_mul_sq (a τ : ℝ) :
    ‖Complex.sin (Real.pi * ((a : ℂ) + τ * I))‖ ^ 2 =
      Real.sin (Real.pi * a) ^ 2 + Real.sinh (Real.pi * τ) ^ 2 := by
  rw [pi_mul_eq, Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
    ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.sq_norm, Complex.normSq_add_mul_I]
  have h1 := Real.sin_sq_add_cos_sq (Real.pi * a)
  have h2 := Real.cosh_sq (Real.pi * τ)
  nlinarith [h1, h2]

lemma abs_sin_le_norm_sin (a τ : ℝ) :
    |Real.sin (Real.pi * a)| ≤ ‖Complex.sin (Real.pi * ((a : ℂ) + τ * I))‖ := by
  have h := norm_sin_pi_mul_sq a τ
  have h2 : |Real.sin (Real.pi * a)| ^ 2 ≤ ‖Complex.sin (Real.pi * ((a : ℂ) + τ * I))‖ ^ 2 := by
    rw [h, sq_abs]
    nlinarith [sq_nonneg (Real.sinh (Real.pi * τ))]
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

lemma sinh_le_norm_sin (a τ : ℝ) :
    Real.sinh (Real.pi * |τ|) ≤ ‖Complex.sin (Real.pi * ((a : ℂ) + τ * I))‖ := by
  have h := norm_sin_pi_mul_sq a τ
  have hs : Real.sinh (Real.pi * |τ|) = |Real.sinh (Real.pi * τ)| := by
    rw [Real.abs_sinh, abs_mul, abs_of_pos Real.pi_pos]
  rw [hs]
  have h2 : |Real.sinh (Real.pi * τ)| ^ 2 ≤ ‖Complex.sin (Real.pi * ((a : ℂ) + τ * I))‖ ^ 2 := by
    rw [h, sq_abs]
    nlinarith [sq_nonneg (Real.sin (Real.pi * a))]
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

lemma exp_div_four_le_sinh {x : ℝ} (hx : 1 ≤ x) : Real.exp x / 4 ≤ Real.sinh x := by
  rw [Real.sinh_eq]
  have h1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 : 2 ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  linarith

lemma sin_pi_ne_zero {a : ℝ} (ha : -1 < a) (ha0 : a < 0) (τ : ℝ) :
    Complex.sin (Real.pi * ((a : ℂ) + τ * I)) ≠ 0 := by
  intro h
  have h1 := abs_sin_le_norm_sin a τ
  rw [h, norm_zero] at h1
  have h2 : Real.sin (Real.pi * a) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have := abs_pos.mpr h2.ne
  linarith

/-- |Gamma(v) Gamma(v+2)| <= pi/|sin(pi v)| Rc(a) (1+|tau|)^(2a+1), v = a + i tau, -1 < a < 0. -/
theorem norm_Gamma_mul_Gamma_two {a : ℝ} (ha : -1 < a) (ha0 : a < 0) (τ : ℝ) :
    ‖Complex.Gamma ((a : ℂ) + τ * I) * Complex.Gamma ((a : ℂ) + τ * I + 2)‖ ≤
      Real.pi / ‖Complex.sin (Real.pi * ((a : ℂ) + τ * I))‖ * (Rc a * (1 + |τ|) ^ (2 * a + 1)) := by
  set v : ℂ := (a : ℂ) + τ * I with hv
  have hsin := sin_pi_ne_zero ha ha0 τ
  have hsn : 0 < ‖Complex.sin (Real.pi * v)‖ := norm_pos_iff.mpr hsin
  have href := Complex.Gamma_mul_Gamma_one_sub v
  have h1v : (1 - v) = (starRingEnd ℂ) (((1 - a : ℝ) : ℂ) + τ * I) := by
    rw [hv]
    apply Complex.ext <;> simp
  have hG1 : Complex.Gamma (1 - v) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [hv]; simp; linarith)
  have hn1 : ‖Complex.Gamma (1 - v)‖ = ‖Complex.Gamma (((1 - a : ℝ) : ℂ) + τ * I)‖ := by
    rw [h1v, Complex.Gamma_conj, Complex.norm_conj]
  have hGv : Complex.Gamma v = Real.pi / Complex.sin (Real.pi * v) / Complex.Gamma (1 - v) := by
    rw [eq_div_iff hG1, href]
  have hpos : 0 < ‖Complex.Gamma (((1 - a : ℝ) : ℂ) + τ * I)‖ := by
    rw [← hn1]; exact norm_pos_iff.mpr hG1
  have hR := gamma_ratio_bound ha ha0 τ
  rw [hGv, norm_mul, norm_div, norm_div, hn1]
  have hpi : ‖(Real.pi : ℂ)‖ = Real.pi := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hpi]
  rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
  calc Real.pi / ‖Complex.sin (Real.pi * v)‖ * ‖Complex.Gamma (v + 2)‖
      ≤ Real.pi / ‖Complex.sin (Real.pi * v)‖ *
          (Rc a * (1 + |τ|) ^ (2 * a + 1) * ‖Complex.Gamma (((1 - a : ℝ) : ℂ) + τ * I)‖) :=
        mul_le_mul_of_nonneg_left hR (by positivity)
    _ = _ := by ring

/-- Gamma(1+b) >= 1/10 for 0 <= b <= 1/2 (convexity of Gamma between 1/2 and 1+b). -/
lemma Gamma_one_add_ge {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1 / 2) : 1 / 10 ≤ Real.Gamma (1 + b) := by
  set l : ℝ := b / (b + 1 / 2) with hl
  have hl0 : 0 ≤ l := by positivity
  have hl1 : l ≤ 1 / 2 := by
    rw [hl, div_le_iff₀ (by linarith)]
    linarith
  have hconv := Real.convexOn_Gamma.2 (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num)
    (show (1 + b : ℝ) ∈ Ioi 0 by simp only [mem_Ioi]; linarith) hl0
    (show (0 : ℝ) ≤ 1 - l by linarith) (show l + (1 - l) = 1 by ring)
  have hpt : l • (1 / 2 : ℝ) + (1 - l) • (1 + b) = 1 := by
    simp only [smul_eq_mul]
    rw [hl]
    field_simp
    ring
  rw [hpt, Real.Gamma_one, Real.Gamma_one_half_eq] at hconv
  simp only [smul_eq_mul] at hconv
  have hsq : Real.sqrt Real.pi ≤ 9 / 5 := by
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.pi_lt_d2
    norm_num at this ⊢
    linarith
  have hG := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 + b by linarith)
  have hsq0 := Real.sqrt_nonneg Real.pi
  nlinarith [mul_le_mul_of_nonneg_left hsq hl0]

/-- Rc(a) <= 40 when b(a) = 2 eta with 0 < eta <= 1/4. -/
lemma Rc_le_of_bA {a η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 4) (hb : bA a = 2 * η) : Rc a ≤ 40 := by
  unfold Rc
  rw [hb]
  have hb0 : (0 : ℝ) < 2 * η := by linarith
  have hG := Gamma_one_add_ge (b := 2 * η) hb0.le (by linarith)
  have hrel : Real.Gamma (1 + 2 * η) = 2 * η * Real.Gamma (2 * η) := by
    rw [add_comm, Real.Gamma_add_one hb0.ne']
  have hGp := Real.Gamma_pos_of_pos hb0
  have e : (1 / (2 * η) + 2) / Real.Gamma (2 * η) = (1 + 4 * η) / Real.Gamma (1 + 2 * η) := by
    rw [hrel]
    field_simp
    ring
  rw [e]
  have h20 : (1 + 4 * η) / Real.Gamma (1 + 2 * η) ≤ 20 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

end

end DISoft
