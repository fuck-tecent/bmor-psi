import Mathlib
import Conjectures.Goldbach.ChowlaMajorArcRoughMoebius
import Conjectures.Goldbach.KcShiftLem44ZetaSums
import Conjectures.Goldbach.QuarticSquareSlice

namespace KcLem141

open Complex MeasureTheory

/-- Explicit primitive of `t ↦ (t : ℂ) ^ (I * v)` on `(0, ∞)`. -/
lemma hasDerivAt_cpow_I_prim {v t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => (s : ℂ) ^ (1 + Complex.I * (v : ℂ)) / (1 + Complex.I * (v : ℂ)))
      ((t : ℂ) ^ (Complex.I * (v : ℂ))) t := by
  have h1v_ne : (1 : ℂ) + Complex.I * (v : ℂ) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  have hpow : HasDerivAt (fun s : ℝ => (s : ℂ) ^ (1 + Complex.I * (v : ℂ)))
      ((1 + Complex.I * (v : ℂ)) * (t : ℂ) ^ ((1 + Complex.I * (v : ℂ)) - 1) * 1) t :=
    ((hasDerivAt_id (t : ℂ)).cpow_const (c := 1 + Complex.I * (v : ℂ))
      (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using ht)))).comp_ofReal
  have hdiv := hpow.div_const (1 + Complex.I * (v : ℂ))
  convert hdiv using 1
  rw [add_sub_cancel_left, mul_one, mul_div_cancel_left₀ _ h1v_ne]

lemma integral_cpow_I_eq {u w v : ℝ} (hu : 0 < u) (huw : u ≤ w) :
    ∫ t in u..w, (t : ℂ) ^ (Complex.I * (v : ℂ)) =
      ((w : ℂ) ^ (1 + Complex.I * (v : ℂ)) - (u : ℂ) ^ (1 + Complex.I * (v : ℂ))) /
        (1 + Complex.I * (v : ℂ)) := by
  have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (Complex.I * (v : ℂ))) (Set.uIcc u w) := by
    intro t ht
    rw [Set.uIcc_of_le huw] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hu ht.1
    exact ((Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
      (Or.inl (by simpa using ht0))).continuousWithinAt
  have hderiv : ∀ t ∈ Set.uIcc u w,
      HasDerivAt (fun s : ℝ => (s : ℂ) ^ (1 + Complex.I * (v : ℂ)) / (1 + Complex.I * (v : ℂ)))
        ((t : ℂ) ^ (Complex.I * (v : ℂ))) t := by
    intro t ht
    rw [Set.uIcc_of_le huw] at ht
    exact hasDerivAt_cpow_I_prim (lt_of_lt_of_le hu ht.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable), sub_div]

lemma integral_cpow_I_scale {u w v : ℝ} {d : ℕ} (hu : 0 < u) (huw : u ≤ w) (hd : 1 ≤ d) :
    (d : ℂ) ^ (Complex.I * (v : ℂ)) * ∫ t in (u / (d : ℝ))..(w / (d : ℝ)), (t : ℂ) ^ (Complex.I * (v : ℂ)) =
      ((1 / (d : ℝ) : ℝ) : ℂ) * ∫ t in u..w, (t : ℂ) ^ (Complex.I * (v : ℂ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu' : 0 < u / (d : ℝ) := div_pos hu hd_pos
  have huw' : u / (d : ℝ) ≤ w / (d : ℝ) := div_le_div_of_nonneg_right huw hd_pos.le
  rw [integral_cpow_I_eq hu' huw', integral_cpow_I_eq hu huw]
  have hpow_div : ∀ a : ℝ, 0 < a →
      (d : ℂ) ^ (Complex.I * (v : ℂ)) * ((a / (d : ℝ) : ℝ) : ℂ) ^ (1 + Complex.I * (v : ℂ)) =
        ((1 / (d : ℝ) : ℝ) : ℂ) * (a : ℂ) ^ (1 + Complex.I * (v : ℂ)) := by
    intro a ha
    have ha_div : ((a / (d : ℝ) : ℝ) : ℂ) = (a : ℂ) * ((d : ℝ)⁻¹ : ℝ) := by
      push_cast; rw [div_eq_mul_inv]
    have hmul : (a : ℂ) = ((a / (d : ℝ) : ℝ) : ℂ) * ((d : ℝ) : ℂ) := by
      push_cast; field_simp [hd_pos.ne']
    have hcp := Complex.mul_cpow_ofReal_nonneg (div_nonneg ha.le hd_pos.le) hd_pos.le (1 + Complex.I * (v : ℂ))
    rw [← hmul] at hcp
    have h1 : (d : ℂ) ^ (1 + Complex.I * (v : ℂ)) = (d : ℂ) * (d : ℂ) ^ (Complex.I * (v : ℂ)) := by
      rw [Complex.cpow_add _ _ hd_ne, Complex.cpow_one]
    have hcp' : (a : ℂ) ^ (1 + Complex.I * (v : ℂ)) =
        ((a / (d : ℝ) : ℝ) : ℂ) ^ (1 + Complex.I * (v : ℂ)) * ((d : ℂ) * (d : ℂ) ^ (Complex.I * (v : ℂ))) := by
      simpa [h1] using hcp
    have h1d : ((1 / (d : ℝ) : ℝ) : ℂ) = 1 / (d : ℂ) := by push_cast; rfl
    rw [hcp', h1d]
    field_simp [hd_ne]
  rw [mul_div_assoc', mul_sub, hpow_div w (lt_of_lt_of_le hu huw), hpow_div u hu, ← mul_sub, mul_div_assoc']

lemma norm_integral_cpow_I_le_len {u w v : ℝ} (hu : 0 < u) (huw : u ≤ w) :
    ‖∫ t in u..w, (t : ℂ) ^ (Complex.I * (v : ℂ))‖ ≤ w - u := by
  have hnorm : ∀ t ∈ Set.Icc u w, ‖(t : ℂ) ^ (Complex.I * (v : ℂ))‖ ≤ 1 := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hu ht.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := w) (C := 1)
    (f := fun t : ℝ => (t : ℂ) ^ (Complex.I * (v : ℂ)))
    (fun t ht => hnorm t (by rw [Set.uIoc_of_le huw] at ht; exact ⟨ht.1.le, ht.2⟩))
  rw [one_mul, abs_of_nonneg (sub_nonneg.mpr huw)] at h1
  exact h1

lemma norm_integral_cpow_I_le_div {u w v : ℝ} (hu : 0 < u) (huw : u ≤ w) (hv : v ≠ 0) :
    ‖∫ t in u..w, (t : ℂ) ^ (Complex.I * (v : ℂ))‖ ≤ (w + u) / |v| := by
  rw [integral_cpow_I_eq hu huw, norm_div]
  have hw0 : 0 < w := lt_of_lt_of_le hu huw
  have hnum : ‖(w : ℂ) ^ (1 + Complex.I * (v : ℂ)) - (u : ℂ) ^ (1 + Complex.I * (v : ℂ))‖ ≤ w + u := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hw0, Complex.norm_cpow_eq_rpow_re_of_pos hu]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Real.rpow_one]
    exact le_rfl
  have hden : |v| ≤ ‖(1 : ℂ) + Complex.I * (v : ℂ)‖ := by
    have h1 := Complex.abs_im_le_norm ((1 : ℂ) + Complex.I * (v : ℂ))
    simpa using h1
  exact (div_le_div_of_nonneg_right hnum (norm_nonneg _)).trans
    (div_le_div_of_nonneg_left (by positivity) (abs_pos.mpr hv) hden)

/-- Elementary Euler-Maclaurin bound on a single unit interval `[m-1, m]`. -/
lemma euler_maclaurin_unit {m : ℕ} (hm : 2 ≤ m) (v : ℝ) :
    ‖(m : ℂ) ^ (Complex.I * (v : ℂ)) - ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), (t : ℂ) ^ (Complex.I * (v : ℂ))‖ ≤
      |v| / ((m - 1 : ℕ) : ℝ) := by
  have hm1 : 1 ≤ m - 1 := by omega
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
  have hm_eq : (m : ℝ) - ((m - 1 : ℕ) : ℝ) = 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hle : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by linarith
  have hconst : (m : ℂ) ^ (Complex.I * (v : ℂ)) =
      ∫ _t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), (m : ℂ) ^ (Complex.I * (v : ℂ)) := by
    rw [intervalIntegral.integral_const, hm_eq, one_smul]
  have hcont : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (Complex.I * (v : ℂ))) (Set.uIcc ((m - 1 : ℕ) : ℝ) (m : ℝ)) := by
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hm1_pos ht.1
    exact ((Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
      (Or.inl (by simpa using ht0))).continuousWithinAt
  have hdiff_eq : (m : ℂ) ^ (Complex.I * (v : ℂ)) -
      ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), (t : ℂ) ^ (Complex.I * (v : ℂ)) =
      ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), ((m : ℂ) ^ (Complex.I * (v : ℂ)) - (t : ℂ) ^ (Complex.I * (v : ℂ))) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hcont.intervalIntegrable, ← hconst]
  rw [hdiff_eq]
  have hpt : ∀ t ∈ Set.uIoc ((m - 1 : ℕ) : ℝ) (m : ℝ),
      ‖(m : ℂ) ^ (Complex.I * (v : ℂ)) - (t : ℂ) ^ (Complex.I * (v : ℂ))‖ ≤ |v| / ((m - 1 : ℕ) : ℝ) := by
    intro t ht
    rw [Set.uIoc_of_le hle] at ht
    have ht0 : 0 < t := lt_trans hm1_pos ht.1
    have hderiv : ∀ s ∈ Set.uIcc t (m : ℝ),
        HasDerivAt (fun r : ℝ => (r : ℂ) ^ (Complex.I * (v : ℂ)))
          ((Complex.I * (v : ℂ)) * (s : ℂ) ^ (Complex.I * (v : ℂ) - 1)) s := by
      intro s hs
      rw [Set.uIcc_of_le ht.2] at hs
      have hs0 : 0 < s := lt_of_lt_of_le ht0 hs.1
      have h1 := ((hasDerivAt_id (s : ℂ)).cpow_const (c := Complex.I * (v : ℂ))
        (Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hs0)))).comp_ofReal
      convert h1 using 1 <;> simp [id_eq]
    have hcont' : ContinuousOn (fun s : ℝ => (Complex.I * (v : ℂ)) * (s : ℂ) ^ (Complex.I * (v : ℂ) - 1))
        (Set.uIcc t (m : ℝ)) := by
      intro s hs
      rw [Set.uIcc_of_le ht.2] at hs
      have hs0 : 0 < s := lt_of_lt_of_le ht0 hs.1
      exact (continuousAt_const.mul ((Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
        (Or.inl (by simpa using hs0)))).continuousWithinAt
    rw [show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl,
      ← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont'.intervalIntegrable]
    have hbd : ∀ s ∈ Set.uIoc t (m : ℝ),
        ‖(Complex.I * (v : ℂ)) * (s : ℂ) ^ (Complex.I * (v : ℂ) - 1)‖ ≤ |v| / ((m - 1 : ℕ) : ℝ) := by
      intro s hs
      rw [Set.uIoc_of_le ht.2] at hs
      have hs0 : 0 < s := lt_trans ht0 hs.1
      have hsm1 : ((m - 1 : ℕ) : ℝ) ≤ s := le_trans ht.1.le hs.1.le
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hs0]
      simp only [Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, Complex.one_re, zero_sub,
        Real.rpow_neg_one]
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (abs_nonneg v) hm1_pos hsm1
    have h2 := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    have hlen : |(m : ℝ) - t| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
      linarith [ht.1]
    exact h2.trans (mul_le_of_le_one_right (by positivity) hlen)
  have hfin := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rwa [hm_eq, abs_one, mul_one] at hfin

lemma euler_maclaurin_Ioc {M a b v : ℝ} (hM : 2 ≤ M) (ha : M ≤ a) (hab : a ≤ b) (hb : b ≤ 2 * M) :
    ‖∑ m ∈ Finset.Ioc (Nat.floor a) (Nat.floor b), (m : ℂ) ^ (Complex.I * (v : ℂ)) -
      ∫ t in a..b, (t : ℂ) ^ (Complex.I * (v : ℂ))‖ ≤ 2 + 4 * |v| := by
  have ha0 : 0 < a := by linarith
  have hM0 : 0 < M := by linarith
  have hfl_le : Nat.floor a ≤ Nat.floor b := Nat.floor_le_floor hab
  have hfla_ge2 : 2 ≤ Nat.floor a := Nat.le_floor (by norm_num; linarith)
  have hfla_pos : (0 : ℝ) < (Nat.floor a : ℝ) := by exact_mod_cast (show 0 < Nat.floor a by omega)
  have hcont_all : ∀ x y : ℝ, 0 < x → x ≤ y →
      IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (Complex.I * (v : ℂ))) volume x y := by
    intro x y hx hxy
    refine ContinuousOn.intervalIntegrable fun t ht => ?_
    rw [Set.uIcc_of_le hxy] at ht
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
    exact ((Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
      (Or.inl (by simpa using ht0))).continuousWithinAt
  have hint_sum : ∀ k : ℕ, Nat.floor a ≤ k →
      ∫ t in ((Nat.floor a : ℕ) : ℝ)..(k : ℝ), (t : ℂ) ^ (Complex.I * (v : ℂ)) =
        ∑ m ∈ Finset.Ioc (Nat.floor a) k, ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), (t : ℂ) ^ (Complex.I * (v : ℂ)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [intervalIntegral.integral_same, Finset.Ioc_self, Finset.sum_empty]
    | succ k hk ih =>
      rw [Finset.sum_Ioc_succ_top hk, ← ih]
      have hk0 : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hfla_pos (by exact_mod_cast hk)
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hcont_all (Nat.floor a : ℝ) (k : ℝ) hfla_pos (by exact_mod_cast hk))
        (hcont_all (k : ℝ) ((k + 1 : ℕ) : ℝ) hk0 (by exact_mod_cast Nat.le_succ k))
      simpa [Nat.add_sub_cancel] using h1.symm
  have hba1 : ((Nat.floor a : ℕ) : ℝ) ≤ a := Nat.floor_le ha0.le
  have hbb1 : ((Nat.floor b : ℕ) : ℝ) ≤ b := Nat.floor_le (by linarith)
  have hba2 : a - ((Nat.floor a : ℕ) : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one a]
  have hbb2 : b - ((Nat.floor b : ℕ) : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one b]
  have hsplit_int : ∫ t in a..b, (t : ℂ) ^ (Complex.I * (v : ℂ)) =
      (∫ t in ((Nat.floor a : ℕ) : ℝ)..((Nat.floor b : ℕ) : ℝ), (t : ℂ) ^ (Complex.I * (v : ℂ))) -
      (∫ t in ((Nat.floor a : ℕ) : ℝ)..a, (t : ℂ) ^ (Complex.I * (v : ℂ))) +
      (∫ t in ((Nat.floor b : ℕ) : ℝ)..b, (t : ℂ) ^ (Complex.I * (v : ℂ))) := by
    have hflb_pos : (0 : ℝ) < ((Nat.floor b : ℕ) : ℝ) := lt_of_lt_of_le hfla_pos (by exact_mod_cast hfl_le)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_all (Nat.floor a : ℝ) a hfla_pos hba1)
      (hcont_all a b ha0 hab)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcont_all (Nat.floor a : ℝ) (Nat.floor b : ℝ) hfla_pos (by exact_mod_cast hfl_le))
      (hcont_all (Nat.floor b : ℝ) b hflb_pos hbb1)
    have h3 : (∫ t in ((Nat.floor a : ℕ) : ℝ)..a, (t : ℂ) ^ (Complex.I * (v : ℂ))) +
        (∫ t in a..b, (t : ℂ) ^ (Complex.I * (v : ℂ))) =
        (∫ t in ((Nat.floor a : ℕ) : ℝ)..((Nat.floor b : ℕ) : ℝ), (t : ℂ) ^ (Complex.I * (v : ℂ))) +
        (∫ t in ((Nat.floor b : ℕ) : ℝ)..b, (t : ℂ) ^ (Complex.I * (v : ℂ))) := h1.trans h2.symm
    linear_combination h3
  rw [hsplit_int, hint_sum (Nat.floor b) hfl_le]
  have hrew : (∑ m ∈ Finset.Ioc (Nat.floor a) (Nat.floor b), (m : ℂ) ^ (Complex.I * (v : ℂ))) -
      ((∑ m ∈ Finset.Ioc (Nat.floor a) (Nat.floor b), ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), (t : ℂ) ^ (Complex.I * (v : ℂ))) -
      (∫ t in ((Nat.floor a : ℕ) : ℝ)..a, (t : ℂ) ^ (Complex.I * (v : ℂ))) +
      (∫ t in ((Nat.floor b : ℕ) : ℝ)..b, (t : ℂ) ^ (Complex.I * (v : ℂ)))) =
      (∑ m ∈ Finset.Ioc (Nat.floor a) (Nat.floor b),
        ((m : ℂ) ^ (Complex.I * (v : ℂ)) - ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), (t : ℂ) ^ (Complex.I * (v : ℂ)))) +
      ((∫ t in ((Nat.floor a : ℕ) : ℝ)..a, (t : ℂ) ^ (Complex.I * (v : ℂ))) -
      (∫ t in ((Nat.floor b : ℕ) : ℝ)..b, (t : ℂ) ^ (Complex.I * (v : ℂ)))) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hrew]
  have hmain_sum : ‖∑ m ∈ Finset.Ioc (Nat.floor a) (Nat.floor b),
      ((m : ℂ) ^ (Complex.I * (v : ℂ)) - ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), (t : ℂ) ^ (Complex.I * (v : ℂ)))‖ ≤
      4 * |v| := by
    have hterm : ∀ m ∈ Finset.Ioc (Nat.floor a) (Nat.floor b),
        ‖(m : ℂ) ^ (Complex.I * (v : ℂ)) - ∫ t in ((m - 1 : ℕ) : ℝ)..(m : ℝ), (t : ℂ) ^ (Complex.I * (v : ℂ))‖ ≤
          2 * |v| / M := by
      intro m hm
      have hm_gt : Nat.floor a < m := (Finset.mem_Ioc.mp hm).1
      have hm2 : 2 ≤ m := by omega
      refine (euler_maclaurin_unit hm2 v).trans ?_
      have hm1_ge : M / 2 ≤ ((m - 1 : ℕ) : ℝ) := by
        have h1 : a < (m : ℝ) := (Nat.floor_lt ha0.le).mp hm_gt
        have h2 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        linarith
      rw [show 2 * |v| / M = |v| / (M / 2) by field_simp [hM0.ne']]
      exact div_le_div_of_nonneg_left (abs_nonneg v) (by positivity) hm1_ge
    have hcard : ((Finset.Ioc (Nat.floor a) (Nat.floor b)).card : ℝ) ≤ 2 * M := by
      rw [Nat.card_Ioc]
      have h1 : Nat.floor b - Nat.floor a ≤ Nat.floor b := Nat.sub_le _ _
      exact le_trans (by exact_mod_cast h1) (le_trans hbb1 hb)
    calc _ ≤ ∑ _m ∈ Finset.Ioc (Nat.floor a) (Nat.floor b), (2 * |v| / M) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = ((Finset.Ioc (Nat.floor a) (Nat.floor b)).card : ℝ) * (2 * |v| / M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * M) * (2 * |v| / M) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * |v| := by field_simp [hM0.ne']; ring
  have hb1 : ‖∫ t in ((Nat.floor a : ℕ) : ℝ)..a, (t : ℂ) ^ (Complex.I * (v : ℂ))‖ ≤ 1 :=
    (norm_integral_cpow_I_le_len hfla_pos hba1).trans hba2
  have hb2 : ‖∫ t in ((Nat.floor b : ℕ) : ℝ)..b, (t : ℂ) ^ (Complex.I * (v : ℂ))‖ ≤ 1 :=
    (norm_integral_cpow_I_le_len (lt_of_lt_of_le hfla_pos (by exact_mod_cast hfl_le)) hbb1).trans hbb2
  calc ‖_ + (_ - _)‖ ≤ ‖∑ m ∈ Finset.Ioc (Nat.floor a) (Nat.floor b), _‖ +
        ‖(∫ t in ((Nat.floor a : ℕ) : ℝ)..a, _) - (∫ t in ((Nat.floor b : ℕ) : ℝ)..b, _)‖ := norm_add_le _ _
    _ ≤ 4 * |v| + (1 + 1) := add_le_add hmain_sum ((norm_sub_le _ _).trans (add_le_add hb1 hb2))
    _ = 2 + 4 * |v| := by ring

/-- Möbius inversion for principal character `1_q` and `φ(q) / q`. -/
lemma triv_char_eq_sum_moebius {q : ℕ} [NeZero q] (n : ℕ) :
    (1 : DirichletCharacter ℂ q) (n : ZMod q) =
      ∑ d ∈ q.divisors, if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0 := by
  have h1 : (1 : DirichletCharacter ℂ q) (n : ZMod q) = if Nat.Coprime n q then (1 : ℂ) else 0 := by
    by_cases hc : Nat.Coprime n q
    · have hu : IsUnit (n : ZMod q) := (ZMod.isUnit_iff_coprime n q).mpr hc
      rw [ite_eq_left hc, MulChar.one_apply hu]
    · have hnu : ¬ IsUnit (n : ZMod q) := fun h => hc ((ZMod.isUnit_iff_coprime n q).mp h)
      rw [ite_eq_right hc, MulChar.map_nonunit _ hnu]
  rw [h1]
  have hfilter : (∑ d ∈ q.divisors, if d ∣ n then ((ArithmeticFunction.moebius d : ℤ) : ℂ) else 0) =
      ∑ d ∈ (Nat.gcd n q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have hq0 : q ≠ 0 := NeZero.ne q
    have hg0 : Nat.gcd n q ≠ 0 := by
      intro h; exact hq0 (Nat.gcd_eq_zero_iff.mp h).2
    tauto
  rw [hfilter]
  have hmob : (∑ d ∈ (Nat.gcd n q).divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ)) =
      if Nat.gcd n q = 1 then 1 else 0 := by
    have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)
      (f := fun k => if k = 1 then (1 : ℂ) else 0) (g := fun _ => (1 : ℂ))).mp
      (fun k hk => by
        rw [Finset.sum_ite_eq' k.divisors 1 (fun _ => (1 : ℂ))]
        rw [ite_eq_left (Nat.one_mem_divisors.mpr hk.ne')])
    have hg_pos : 0 < Nat.gcd n q := by
      exact Nat.pos_of_ne_zero (fun h => NeZero.ne q (Nat.gcd_eq_zero_iff.mp h).2)
    have h2 := hinv (Nat.gcd n q) hg_pos
    rw [Nat.sum_divisorsAntidiagonal (f := fun a _ => ((ArithmeticFunction.moebius a : ℤ) : ℂ) * 1)] at h2
    simpa only [mul_one] using h2
  rw [hmob]

lemma sum_moebius_div_eq_totient_div {q : ℕ} [NeZero q] :
    (∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((1 / (d : ℝ) : ℝ) : ℂ)) =
      (((q.totient : ℝ) / (q : ℝ) : ℝ) : ℂ) := by
  have hq0 : q ≠ 0 := NeZero.ne q
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have htotC : (∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((q / d : ℕ) : ℂ)) = (q.totient : ℂ) := by
    have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℂ)
      (f := fun k => (k.totient : ℂ)) (g := fun k => (k : ℂ))).mp
      (fun k _ => by exact_mod_cast Nat.sum_totient k)
    have h2 := hinv q (Nat.pos_of_ne_zero hq0)
    rwa [Nat.sum_divisorsAntidiagonal (f := fun a b => ((ArithmeticFunction.moebius a : ℤ) : ℂ) * (b : ℂ))] at h2
  apply mul_left_cancel₀ hqC
  rw [Finset.mul_sum]
  have hterm : ∀ d ∈ q.divisors,
      (q : ℂ) * (((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((1 / (d : ℝ) : ℝ) : ℂ)) =
        ((ArithmeticFunction.moebius d : ℤ) : ℂ) * ((q / d : ℕ) : ℂ) := by
    intro d hd
    have hd_dvd : d ∣ q := (Nat.mem_divisors.mp hd).1
    have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hq0))
    have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
    have hdiv : ((q / d : ℕ) : ℂ) * (d : ℂ) = (q : ℂ) := by
      exact_mod_cast Nat.div_mul_cancel hd_dvd
    push_cast
    rw [← hdiv]
    field_simp [hdC]
  rw [Finset.sum_congr rfl hterm, htotC]
  push_cast
  field_simp [hqC]

lemma sum_Ioc_dvd_eq {u w v : ℝ} (hu : 0 ≤ u) (huw : u ≤ w) {d : ℕ} (hd : 1 ≤ d) :
    (∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor w),
      if d ∣ n then (n : ℂ) ^ (Complex.I * (v : ℂ)) else 0) =
      (d : ℂ) ^ (Complex.I * (v : ℂ)) *
        ∑ m ∈ Finset.Ioc (Nat.floor (u / (d : ℝ))) (Nat.floor (w / (d : ℝ))),
          (m : ℂ) ^ (Complex.I * (v : ℂ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
  · intro n hn
    have hnf := Finset.mem_filter.mp hn
    have hni := Finset.mem_Ioc.mp hnf.1
    have hdn : d ∣ n := hnf.2
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    rw [Finset.mem_Ioc]
    constructor
    · rw [Nat.floor_lt (div_nonneg hu hd_pos.le), div_lt_iff₀ hd_pos]
      have h1 : u < (n : ℝ) := (Nat.floor_lt hu).mp hni.1
      have h2 : ((n / d : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) := by exact_mod_cast (by rw [mul_comm]; exact hmul)
      linarith
    · rw [Nat.le_floor_iff (div_nonneg (le_trans hu huw) hd_pos.le), le_div_iff₀ hd_pos]
      have h1 : (n : ℝ) ≤ w := le_trans (by exact_mod_cast hni.2) (Nat.floor_le (le_trans hu huw))
      have h2 : ((n / d : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) := by exact_mod_cast (by rw [mul_comm]; exact hmul)
      linarith
  · intro n₁ hn₁ n₂ hn₂ heq
    have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2
    have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2
    rw [← h1, ← h2, heq]
  · intro m hm
    have hmi := Finset.mem_Ioc.mp hm
    refine ⟨d * m, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right d m⟩, Nat.mul_div_cancel_left m (by omega)⟩
    · rw [Nat.floor_lt hu]
      have h1 : u / (d : ℝ) < (m : ℝ) := (Nat.floor_lt (div_nonneg hu hd_pos.le)).mp hmi.1
      rw [div_lt_iff₀ hd_pos] at h1
      rw [Nat.cast_mul]; linarith
    · rw [Nat.le_floor_iff (le_trans hu huw)]
      have h1 : (m : ℝ) ≤ w / (d : ℝ) := le_trans (by exact_mod_cast hmi.2) (Nat.floor_le (div_nonneg (le_trans hu huw) hd_pos.le))
      rw [le_div_iff₀ hd_pos] at h1
      rw [Nat.cast_mul]; linarith
  · intro n hn
    have hdn : d ∣ n := (Finset.mem_filter.mp hn).2
    have hmul : (n : ℂ) = ((d : ℝ) : ℂ) * (((n / d : ℕ) : ℝ) : ℂ) := by
      exact_mod_cast (Nat.mul_div_cancel' hdn).symm
    rw [hmul, Complex.mul_cpow_ofReal_nonneg hd_pos.le (Nat.cast_nonneg _)]
    simp

/-- Non-principal twisted character sum bound via `GoldbachQuasiRh.qcz` + `qfh`. -/
lemma twisted_nonprincipal_bound {l : ℝ} (hl0 : 0 < l) (hl1 : l < 1 / 4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (q : ℕ) [NeZero q] (ξ : DirichletCharacter ℂ q), ξ ≠ 1 →
      ∀ (v : ℝ) (X : ℕ), 1 ≤ X →
        ‖∑ n ∈ Finset.Icc 1 X, ξ (n : ZMod q) * (n : ℂ) ^ (Complex.I * (v : ℂ))‖ ≤
          C * ((q : ℝ) * (2 + |v|)) ^ l * (X : ℝ) ^ ((3 : ℝ) / 4 + 2 * l) := by
  obtain ⟨CL, hCL, hqfh⟩ := GoldbachQuasiRh.qfh (Θ := (1 / 2 : ℝ)) (eps := l)
    (by norm_num) (by norm_num) ChowlaMajorArcRM.cm_q7f hl0
  obtain ⟨Dp, hDp, hqcz⟩ := GoldbachQuasiRh.qcz (v1 := (1 / 2 : ℝ)) (i := (3 / 4 : ℝ)) (l := l)
    (by norm_num) (by norm_num) (by norm_num) hl0 hl1
  have hq0a : GoldbachQuasiRh.q0a (1 / 2 : ℝ) = 3 / 4 := by unfold GoldbachQuasiRh.q0a; norm_num
  refine ⟨max 1 (1 + Dp * CL), le_max_left _ _, fun q _ ξ hξ v X hX => ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hqv1 : (1 : ℝ) ≤ (q : ℝ) * (2 + |v|) := by nlinarith [abs_nonneg v]
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  by_cases hXeq1 : X = 1
  · subst hXeq1
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Complex.one_cpow, mul_one, Real.one_rpow]
    have h1 : ‖ξ (1 : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one ξ _
    exact h1.trans (le_trans (le_max_left _ _) (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hqv1 hl0.le)))
  have hX2 : 2 ≤ X := by omega
  let a : ℕ → ℂ := fun n => if n = 0 then 0 else ξ (n : ZMod q) * (n : ℂ) ^ (Complex.I * (v : ℂ))
  let F : ℂ → ℂ := fun z => ξ.LFunction (z - Complex.I * (v : ℂ))
  have ha0 : a 0 = 0 := by simp [a]
  have ha_bd : ∀ n : ℕ, ‖a n‖ ≤ 1 := by
    intro n
    dsimp only [a]
    by_cases hn : n = 0
    · simp [hn]
    · rw [ite_eq_right hn, norm_mul]
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hcp : ‖(n : ℂ) ^ (Complex.I * (v : ℂ))‖ = 1 := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hn0]
        simp
      rw [hcp, mul_one]
      exact DirichletCharacter.norm_le_one ξ _
  have hF_an : AnalyticOnNhd ℂ F {z : ℂ | (1 / 2 : ℝ) < z.re} := by
    intro z _
    have hd : Differentiable ℂ F :=
      (DirichletCharacter.differentiable_LFunction hξ).comp (differentiable_id.sub (differentiable_const _))
    exact hd.analyticAt z
  have hF_LS : ∀ z : ℂ, 1 < z.re → F z = LSeries a z := by
    intro z hz
    have hz' : 1 < (z - Complex.I * (v : ℂ)).re := by simpa using hz
    rw [show F z = ξ.LFunction (z - Complex.I * (v : ℂ)) from rfl,
      DirichletCharacter.LFunction_eq_LSeries ξ hz']
    unfold LSeries
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn, LSeries.term]
    · have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp only [LSeries.term, hn, ↓reduceIte, a]
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hnC, Complex.cpow_neg]
      field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)]
  let B : ℝ := CL * ((q : ℝ) * (2 + |v|)) ^ l
  have hF_bd : ∀ σ ∈ Set.Icc (3 / 4 : ℝ) 2, ∀ t : ℝ, ‖F ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ B * (2 + |t|) ^ l := by
    intro σ hσ t
    have hshift : ((σ : ℂ) + (t : ℂ) * Complex.I) - Complex.I * (v : ℂ) =
        (σ : ℂ) + ((t - v : ℝ) : ℂ) * Complex.I := by push_cast; ring
    change ‖ξ.LFunction (((σ : ℂ) + (t : ℂ) * Complex.I) - Complex.I * (v : ℂ))‖ ≤ _
    rw [hshift]
    have h1 := hqfh q ξ hξ σ (t - v) (by rw [hq0a]; exact hσ.1) hσ.2
    refine h1.trans ?_
    have habs : 2 + |t - v| ≤ (2 + |v|) * (2 + |t|) := by
      have htri : |t - v| ≤ |t| + |v| := abs_sub t v
      nlinarith [abs_nonneg t, abs_nonneg v]
    have hmul : (q : ℝ) * (2 + |t - v|) ≤ ((q : ℝ) * (2 + |v|)) * (2 + |t|) := by
      calc (q : ℝ) * (2 + |t - v|) ≤ (q : ℝ) * ((2 + |v|) * (2 + |t|)) :=
            mul_le_mul_of_nonneg_left habs (by positivity)
        _ = ((q : ℝ) * (2 + |v|)) * (2 + |t|) := by ring
    have hrpow : ((q : ℝ) * (2 + |t - v|)) ^ l ≤ ((q : ℝ) * (2 + |v|)) ^ l * (2 + |t|) ^ l := by
      calc ((q : ℝ) * (2 + |t - v|)) ^ l ≤ (((q : ℝ) * (2 + |v|)) * (2 + |t|)) ^ l :=
            Real.rpow_le_rpow (by positivity) hmul hl0.le
        _ = ((q : ℝ) * (2 + |v|)) ^ l * (2 + |t|) ^ l := Real.mul_rpow (by positivity) (by positivity)
    calc CL * ((q : ℝ) * (2 + |t - v|)) ^ l ≤ CL * (((q : ℝ) * (2 + |v|)) ^ l * (2 + |t|) ^ l) :=
          mul_le_mul_of_nonneg_left hrpow hCL.le
      _ = B * (2 + |t|) ^ l := by dsimp only [B]; ring
  have hsum_eq : (∑ n ∈ Finset.Icc 1 X, ξ (n : ZMod q) * (n : ℂ) ^ (Complex.I * (v : ℂ))) =
      ∑ n ∈ Finset.Icc 1 X, a n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp [a, hn0]
  rw [hsum_eq]
  have hP := hqcz a F 1 B X ha0 zero_le_one (by dsimp only [B]; positivity) hX2 ha_bd hF_an hF_LS hF_bd
  have hXmono : (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) ^ ((3 : ℝ) / 4 + 2 * l) :=
    Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
  have hqv_ge : (1 : ℝ) ≤ ((q : ℝ) * (2 + |v|)) ^ l := Real.one_le_rpow hqv1 hl0.le
  calc ‖∑ n ∈ Finset.Icc 1 X, a n‖
      ≤ 1 * (X : ℝ) ^ (3 / 4 : ℝ) + Dp * B * (X : ℝ) ^ ((3 : ℝ) / 4 + 2 * l) := hP
    _ ≤ 1 * ((q : ℝ) * (2 + |v|)) ^ l * (X : ℝ) ^ ((3 : ℝ) / 4 + 2 * l) +
          Dp * CL * ((q : ℝ) * (2 + |v|)) ^ l * (X : ℝ) ^ ((3 : ℝ) / 4 + 2 * l) := by
        refine add_le_add ?_ (le_of_eq (by dsimp only [B]; ring))
        rw [one_mul, one_mul]
        exact hXmono.trans (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg X) _) hqv_ge)
    _ = (1 + Dp * CL) * ((q : ℝ) * (2 + |v|)) ^ l * (X : ℝ) ^ ((3 : ℝ) / 4 + 2 * l) := by ring
    _ ≤ max 1 (1 + Dp * CL) * ((q : ℝ) * (2 + |v|)) ^ l * (X : ℝ) ^ ((3 : ℝ) / 4 + 2 * l) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          (Real.rpow_nonneg (Nat.cast_nonneg X) _)

theorem core : (∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (q : ℕ) [NeZero q], 1 ≤ q → ∀ v : ℝ, (q : ℝ) * (|v| + 2) ≤ x ^ (1 + 1 / 1000 : ℝ) →
    ∀ M : ℝ, x ^ (39 / 100 : ℝ) ≤ M → M ≤ x →
      ∀ u w : ℝ, M ≤ u → u ≤ w → w ≤ 2 * M →
        ∀ ξ : DirichletCharacter ℂ q,
          ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor w), ξ (n : ZMod q) * (n : ℂ) ^ (Complex.I * (v : ℂ)) -
            ((if ξ = 1 then (Nat.totient q : ℝ) / (q : ℝ) else 0 : ℝ) : ℂ) * ∫ t in u..w, (t : ℂ) ^ (Complex.I * (v : ℂ))‖ ≤
            M * x ^ (-(1 / 500 : ℝ))) := by
  obtain ⟨C_np, hC_np, hnp⟩ := twisted_nonprincipal_bound (l := (1 / 100 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨⟨C₄, hC₄, hlem44_1⟩, _⟩ := Conjectures.Goldbach.KcShiftLem44ZetaSums
  obtain ⟨C_z, hC_z, hbd0⟩ := AnalyticNumberTheory.RiemannZeta.riemannZeta_and_inv_bounds_of_riemannHypothesisProp
    Lem44Test.hRH_lem44 (σ₀ := 3 / 4) (ε := (1 / 10 : ℝ) / 32) (by norm_num) (by norm_num)
  have hbd : ∀ ⦃σ t : ℝ⦄, (3 / 4 : ℝ) ≤ σ → 4 ≤ |t| →
      ‖riemannZeta ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C_z * (|t| + 2) ^ ((1 / 10 : ℝ) / 32) :=
    fun σ t hσ ht => (hbd0 hσ ht).1
  obtain ⟨Cser, hCser_def⟩ : ∃ Cser : ℝ,
      ∑' n : ℕ, ‖LSeries.term (1 : ℕ → ℂ) ((17 / 16 : ℝ) : ℂ) n‖ = Cser := ⟨_, rfl⟩
  have hCser : 0 ≤ Cser := by rw [← hCser_def]; exact tsum_nonneg (fun _ => norm_nonneg _)
  let A_z : ℝ := 153600 * C_z / (1 / 10 : ℝ) + 180 * C_z + 9 * Cser + 4704
  have hA_z : 0 < A_z := by dsimp only [A_z]; positivity
  obtain ⟨C_div, hC_div, hdiv⟩ := Conjectures.Goldbach.QuarticSquareSlice_aux.divisor_bound (1 / 400 : ℝ) (by norm_num)
  -- Choose a single big x₀ handling all 5 regimes cleanly!
  let K_big : ℝ := max (max (8 * C_np) (C_div * (12 + 2 * C₄ + 2 * A_z))) 100
  have hK_pos : 0 < K_big := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  let x₀ : ℝ := max (max 16 (K_big ^ (1000 : ℕ))) (16 ^ (10 : ℕ))
  refine ⟨x₀, by dsimp only [x₀]; exact le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _)), ?_⟩
  intro x hx q _ hq1 v hqv M hMlo hMhi u w hMu huw hw ξ
  have hx16 : (16 : ℝ) ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hx10 : (16 : ℝ) ≤ x ^ (1 / 10 : ℝ) := by
    have h1 : (16 : ℝ) ^ (10 : ℕ) ≤ x := le_trans (le_max_right _ _) hx
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h2
  have hK_le : K_big ≤ x ^ (1 / 1000 : ℝ) := by
    have h1 : K_big ^ (1000 : ℕ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hK_pos.le, show ((1000 : ℕ) : ℝ) * (1 / 1000 : ℝ) = 1 by norm_num,
      Real.rpow_one] at h2
  have hM_pos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hMlo
  have hM16 : 16 ≤ M := by
    have h1 : x ^ (1 / 10 : ℝ) ≤ x ^ (39 / 100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    linarith
  have hu_pos : 0 < u := by linarith
  by_cases hξ : ξ = 1
  · -- Principal character case ξ = 1 via Möbius inversion!
    subst hξ
    rw [ite_eq_left rfl]
    have hfl_u : (0 : ℝ) ≤ u := hu_pos.le
    have hrew_sum : (∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor w),
        (1 : DirichletCharacter ℂ q) (n : ZMod q) * (n : ℂ) ^ (Complex.I * (v : ℂ))) =
        ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (d : ℂ) ^ (Complex.I * (v : ℂ)) *
          ∑ m ∈ Finset.Ioc (Nat.floor (u / (d : ℝ))) (Nat.floor (w / (d : ℝ))),
            (m : ℂ) ^ (Complex.I * (v : ℂ)) := by
      have h1 : ∀ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor w),
          (1 : DirichletCharacter ℂ q) (n : ZMod q) * (n : ℂ) ^ (Complex.I * (v : ℂ)) =
          ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) *
            (if d ∣ n then (n : ℂ) ^ (Complex.I * (v : ℂ)) else 0) := by
        intro n _
        rw [triv_char_eq_sum_moebius, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
      rw [← Finset.mul_sum, sum_Ioc_dvd_eq hfl_u huw hd1, mul_assoc]
    have hrew_int : (((Nat.totient q : ℝ) / (q : ℝ) : ℝ) : ℂ) *
          ∫ t in u..w, (t : ℂ) ^ (Complex.I * (v : ℂ)) =
        ∑ d ∈ q.divisors, ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (d : ℂ) ^ (Complex.I * (v : ℂ)) *
          ∫ t in (u / (d : ℝ))..(w / (d : ℝ)), (t : ℂ) ^ (Complex.I * (v : ℂ)) := by
      rw [← sum_moebius_div_eq_totient_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
      rw [mul_assoc, mul_assoc, integral_cpow_I_scale hu_pos huw hd1]
    rw [hrew_sum, hrew_int, ← Finset.sum_sub_distrib]
    -- Bound each d ∈ q.divisors by (12 + C₄ + 2 * A_z) * M * x^(-1/150)!
    have hper_d : ∀ d ∈ q.divisors,
        ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) * (d : ℂ) ^ (Complex.I * (v : ℂ)) *
          (∑ m ∈ Finset.Ioc (Nat.floor (u / (d : ℝ))) (Nat.floor (w / (d : ℝ))),
            (m : ℂ) ^ (Complex.I * (v : ℂ))) -
          ((ArithmeticFunction.moebius d : ℤ) : ℂ) * (d : ℂ) ^ (Complex.I * (v : ℂ)) *
          (∫ t in (u / (d : ℝ))..(w / (d : ℝ)), (t : ℂ) ^ (Complex.I * (v : ℂ)))‖ ≤
          (12 + 2 * C₄ + 2 * A_z) * M * x ^ (-(1 / 150 : ℝ)) := by
      intro d hd
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hfac : ‖((ArithmeticFunction.moebius d : ℤ) : ℂ) * (d : ℂ) ^ (Complex.I * (v : ℂ))‖ ≤ 1 := by
        rw [norm_mul, Complex.norm_intCast, ← Int.cast_abs,
          show (d : ℂ) = ((d : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hd_pos]
        simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
          Complex.ofReal_im, mul_zero, sub_self, Real.rpow_zero, mul_one]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      rw [← mul_sub, norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) hfac).trans ?_
      set M' : ℝ := M / (d : ℝ)
      set u' : ℝ := u / (d : ℝ)
      set w' : ℝ := w / (d : ℝ)
      have hu'_pos : 0 < u' := div_pos hu_pos hd_pos
      have hMu' : M' ≤ u' := div_le_div_of_nonneg_right hMu hd_pos.le
      have huw' : u' ≤ w' := div_le_div_of_nonneg_right huw hd_pos.le
      have hw' : w' ≤ 2 * M' := by
        have := div_le_div_of_nonneg_right hw hd_pos.le
        simpa [M', w', mul_div_assoc] using this
      have hM'_le : M' ≤ M := div_le_self hM_pos.le (by exact_mod_cast hd1)
      by_cases hbig : M' < x ^ (1 / 10 : ℝ)
      · -- Big divisor: M' < x^(1/10), so both sum and integral ≤ 2 * x^(1/10) + 1 ≤ 3 * x^(1/10)
        have hsum_bd : ‖∑ m ∈ Finset.Ioc (Nat.floor u') (Nat.floor w'), (m : ℂ) ^ (Complex.I * (v : ℂ))‖ ≤
            2 * x ^ (1 / 10 : ℝ) := by
          have hcard : ((Finset.Ioc (Nat.floor u') (Nat.floor w')).card : ℝ) ≤ 2 * x ^ (1 / 10 : ℝ) := by
            rw [Nat.card_Ioc]
            have h1 : Nat.floor w' - Nat.floor u' ≤ Nat.floor w' := Nat.sub_le _ _
            have h2 : (Nat.floor w' : ℝ) ≤ w' := Nat.floor_le (le_trans hu'_pos.le huw')
            exact le_trans (by exact_mod_cast h1) (h2.trans (by linarith))
          calc _ ≤ ∑ _m ∈ Finset.Ioc (Nat.floor u') (Nat.floor w'), (1 : ℝ) := by
                refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
                have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by have := (Finset.mem_Ioc.mp hm).1; omega)
                rw [show (m : ℂ) = ((m : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hm0]
                simp
            _ = ((Finset.Ioc (Nat.floor u') (Nat.floor w')).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            _ ≤ 2 * x ^ (1 / 10 : ℝ) := hcard
        have hint_bd : ‖∫ t in u'..w', (t : ℂ) ^ (Complex.I * (v : ℂ))‖ ≤ 2 * x ^ (1 / 10 : ℝ) :=
          (norm_integral_cpow_I_le_len hu'_pos huw').trans (by linarith)
        have hx_cmp : x ^ (1 / 10 : ℝ) ≤ M * x ^ (-(1 / 150 : ℝ)) := by
          have h1 : x ^ (1 / 10 : ℝ) ≤ x ^ (39 / 100 : ℝ) * x ^ (-(1 / 150 : ℝ)) := by
            rw [← Real.rpow_add hx0]
            exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
          exact h1.trans (mul_le_mul_of_nonneg_right hMlo (Real.rpow_nonneg hx0.le _))
        exact (norm_sub_le _ _).trans (by
          have hnn : 0 ≤ M * x ^ (-(1 / 150 : ℝ)) := mul_nonneg hM_pos.le (Real.rpow_nonneg hx0.le _)
          have hcoef : (4 : ℝ) ≤ 12 + 2 * C₄ + 2 * A_z := by linarith
          calc ‖∑ m ∈ Finset.Ioc (Nat.floor u') (Nat.floor w'), (m : ℂ) ^ (Complex.I * (v : ℂ))‖ +
                ‖∫ t in u'..w', (t : ℂ) ^ (Complex.I * (v : ℂ))‖
              ≤ 4 * x ^ (1 / 10 : ℝ) := by linarith
            _ ≤ 4 * (M * x ^ (-(1 / 150 : ℝ))) := mul_le_mul_of_nonneg_left hx_cmp (by norm_num)
            _ ≤ (12 + 2 * C₄ + 2 * A_z) * (M * x ^ (-(1 / 150 : ℝ))) := mul_le_mul_of_nonneg_right hcoef hnn
            _ = (12 + 2 * C₄ + 2 * A_z) * M * x ^ (-(1 / 150 : ℝ)) := by ring)
      · -- Small divisor: x^(1/10) ≤ M' ≤ M ≤ x
        have hM'_ge : x ^ (1 / 10 : ℝ) ≤ M' := le_of_not_gt hbig
        have hM'16 : 16 ≤ M' := le_trans hx10 hM'_ge
        by_cases hv_sm : |v| ≤ x ^ (1 / 100 : ℝ)
        · -- Subcase 2a: |v| ≤ x^(1/100) via Euler-Maclaurin
          have hem := euler_maclaurin_Ioc (v := v) (by linarith : 2 ≤ M') hMu' huw' hw'
          have h1 : x ^ (1 / 100 : ℝ) ≤ M * x ^ (-(1 / 150 : ℝ)) := by
            have h2 : x ^ (1 / 100 : ℝ) ≤ x ^ (39 / 100 : ℝ) * x ^ (-(1 / 150 : ℝ)) := by
              rw [← Real.rpow_add hx0]
              exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
            exact h2.trans (mul_le_mul_of_nonneg_right hMlo (Real.rpow_nonneg hx0.le _))
          have h2 : (1 : ℝ) ≤ x ^ (1 / 100 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
          exact hem.trans (by
            have hnn : 0 ≤ M * x ^ (-(1 / 150 : ℝ)) := mul_nonneg hM_pos.le (Real.rpow_nonneg hx0.le _)
            have hcoef : (6 : ℝ) ≤ 12 + 2 * C₄ + 2 * A_z := by linarith
            calc 2 + 4 * |v| ≤ 6 * x ^ (1 / 100 : ℝ) := by linarith
              _ ≤ 6 * (M * x ^ (-(1 / 150 : ℝ))) := mul_le_mul_of_nonneg_left h1 (by norm_num)
              _ ≤ (12 + 2 * C₄ + 2 * A_z) * (M * x ^ (-(1 / 150 : ℝ))) := mul_le_mul_of_nonneg_right hcoef hnn
              _ = (12 + 2 * C₄ + 2 * A_z) * M * x ^ (-(1 / 150 : ℝ)) := by ring)
        · have hv_gt : x ^ (1 / 100 : ℝ) < |v| := lt_of_not_ge hv_sm
          have hv_ge1 : (1 : ℝ) ≤ |v| := le_trans (Real.one_le_rpow hx1 (by norm_num)) hv_gt.le
          have hv_ne : v ≠ 0 := abs_pos.mp (by linarith)
          have hint_div : ‖∫ t in u'..w', (t : ℂ) ^ (Complex.I * (v : ℂ))‖ ≤ 4 * M' / |v| :=
            (norm_integral_cpow_I_le_div hu'_pos huw' hv_ne).trans
              (div_le_div_of_nonneg_right (by linarith) (abs_nonneg v))
          by_cases hv_mid : |v| ≤ M'
          · -- Subcase 2b: x^(1/100) < |v| ≤ M' via KcShiftLem44ZetaSums.1
            have hsum44 := hlem44_1 M' (by linarith) u' w' hMu' huw' hw' v hv_ge1 hv_mid
            have hdiv_le : M' / |v| ≤ M * x ^ (-(1 / 150 : ℝ)) := by
              calc M' / |v| ≤ M / x ^ (1 / 100 : ℝ) :=
                    div_le_div₀ hM_pos.le hM'_le (Real.rpow_pos_of_pos hx0 _) hv_gt.le
                _ = M * x ^ (-(1 / 100 : ℝ)) := by rw [Real.rpow_neg hx0.le, div_eq_mul_inv]
                _ ≤ M * x ^ (-(1 / 150 : ℝ)) :=
                    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) hM_pos.le
            have hnn : 0 ≤ M * x ^ (-(1 / 150 : ℝ)) := mul_nonneg hM_pos.le (Real.rpow_nonneg hx0.le _)
            have hcoef : C₄ + 4 ≤ 12 + 2 * C₄ + 2 * A_z := by linarith
            calc ‖_ - _‖ ≤ C₄ * M' / |v| + 4 * M' / |v| := (norm_sub_le _ _).trans (add_le_add hsum44 hint_div)
              _ = (C₄ + 4) * (M' / |v|) := by ring
              _ ≤ (C₄ + 4) * (M * x ^ (-(1 / 150 : ℝ))) := mul_le_mul_of_nonneg_left hdiv_le (by positivity)
              _ ≤ (12 + 2 * C₄ + 2 * A_z) * (M * x ^ (-(1 / 150 : ℝ))) := mul_le_mul_of_nonneg_right hcoef hnn
              _ = (12 + 2 * C₄ + 2 * A_z) * M * x ^ (-(1 / 150 : ℝ)) := by ring
          · -- Subcase 2c: M' < |v| ≤ x^(1.001) ≤ 5 * x^2 via Lem44Test.S_bound!
            have hv_geM' : M' ≤ |v| := (lt_of_not_ge hv_mid).le
            have hv_le5 : |v| ≤ 5 * x ^ 2 := by
              have hq1r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
              have h1 : |v| + 2 ≤ x ^ (1 + 1 / 1000 : ℝ) := by
                have := le_mul_of_one_le_left (by positivity : 0 ≤ |v| + 2) hq1r
                linarith
              have h2 : x ^ (1 + 1 / 1000 : ℝ) ≤ x ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
              rw [show x ^ (2 : ℝ) = x ^ 2 by exact_mod_cast Real.rpow_natCast x 2] at h2
              have h3 : x ^ 2 ≤ 5 * x ^ 2 := by linarith [sq_nonneg x]
              linarith
            have hKu1 : M' - 1 ≤ ((Nat.floor u' : ℕ) : ℝ) := by linarith [Nat.lt_floor_add_one u']
            have hKu2 : ((Nat.floor u' : ℕ) : ℝ) ≤ 2 * M' := (Nat.floor_le hu'_pos.le).trans (by linarith)
            have hKw1 : M' - 1 ≤ ((Nat.floor w' : ℕ) : ℝ) := by linarith [Nat.lt_floor_add_one w']
            have hKw2 : ((Nat.floor w' : ℕ) : ℝ) ≤ 2 * M' := (Nat.floor_le (le_trans hu'_pos.le huw')).trans hw'
            have hSu := Lem44Test.S_bound (δ := (1 / 10 : ℝ)) (by norm_num) (by norm_num) hC_z hCser
              hbd hCser_def hx1 hM'_ge hM'16 hv_geM' hv_le5 (Nat.floor u') hKu1 hKu2
            have hSw := Lem44Test.S_bound (δ := (1 / 10 : ℝ)) (by norm_num) (by norm_num) hC_z hCser
              hbd hCser_def hx1 hM'_ge hM'16 hv_geM' hv_le5 (Nat.floor w') hKw1 hKw2
            have hIoc_eq : ∑ m ∈ Finset.Ioc (Nat.floor u') (Nat.floor w'), (m : ℂ) ^ (Complex.I * (v : ℂ)) =
                (∑ m ∈ Finset.Icc 1 (Nat.floor w'), (m : ℂ) ^ (Complex.I * (v : ℂ))) -
                (∑ m ∈ Finset.Icc 1 (Nat.floor u'), (m : ℂ) ^ (Complex.I * (v : ℂ))) := by
              have e : ∀ K : ℕ, Finset.Icc 1 K = Finset.Ioc 0 K := fun K => by ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
              rw [e, e, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (Nat.floor u')) (Nat.floor_le_floor huw')]
              ring
            have hsum_z : ‖∑ m ∈ Finset.Ioc (Nat.floor u') (Nat.floor w'), (m : ℂ) ^ (Complex.I * (v : ℂ))‖ ≤
                2 * A_z * M' ^ (7 / 8 : ℝ) := by
              rw [hIoc_eq]
              exact (norm_sub_le _ _).trans (by dsimp only [A_z]; linarith)
            have hM'78 : M' ^ (7 / 8 : ℝ) ≤ M * x ^ (-(1 / 150 : ℝ)) := by
              have hsp : M' ^ (7 / 8 : ℝ) = M' * M' ^ (-(1 / 8 : ℝ)) := by
                rw [← Real.rpow_one_add' (by linarith) (by norm_num)]; congr 1; norm_num
              rw [hsp]
              have hneg : M' ^ (-(1 / 8 : ℝ)) ≤ x ^ (-(1 / 80 : ℝ)) := by
                calc M' ^ (-(1 / 8 : ℝ)) ≤ (x ^ (1 / 10 : ℝ)) ^ (-(1 / 8 : ℝ)) :=
                      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx0 _) hM'_ge (by norm_num)
                  _ = x ^ (-(1 / 80 : ℝ)) := by rw [← Real.rpow_mul hx0.le]; congr 1; norm_num
              have hneg2 : x ^ (-(1 / 80 : ℝ)) ≤ x ^ (-(1 / 150 : ℝ)) :=
                Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
              exact mul_le_mul hM'_le (hneg.trans hneg2) (Real.rpow_nonneg (by linarith) _) hM_pos.le
            have hint4 : 4 * M' / |v| ≤ 4 := by
              rw [div_le_iff₀ (abs_pos.mpr hv_ne)]; linarith
            have h1_le : (1 : ℝ) ≤ M * x ^ (-(1 / 150 : ℝ)) := by
              have h1 : (1 : ℝ) ≤ x ^ (39 / 100 : ℝ) * x ^ (-(1 / 150 : ℝ)) := by
                rw [← Real.rpow_add hx0]; exact Real.one_le_rpow hx1 (by norm_num)
              exact h1.trans (mul_le_mul_of_nonneg_right hMlo (Real.rpow_nonneg hx0.le _))
            have hnn : 0 ≤ M * x ^ (-(1 / 150 : ℝ)) := mul_nonneg hM_pos.le (Real.rpow_nonneg hx0.le _)
            have hcoef : 2 * A_z + 4 ≤ 12 + 2 * C₄ + 2 * A_z := by linarith
            calc ‖_ - _‖ ≤ 2 * A_z * M' ^ (7 / 8 : ℝ) + 4 := (norm_sub_le _ _).trans (add_le_add hsum_z (hint_div.trans hint4))
              _ ≤ 2 * A_z * (M * x ^ (-(1 / 150 : ℝ))) + 4 * (M * x ^ (-(1 / 150 : ℝ))) := by
                  exact add_le_add (mul_le_mul_of_nonneg_left hM'78 (by positivity)) (by linarith)
              _ = (2 * A_z + 4) * (M * x ^ (-(1 / 150 : ℝ))) := by ring
              _ ≤ (12 + 2 * C₄ + 2 * A_z) * (M * x ^ (-(1 / 150 : ℝ))) := mul_le_mul_of_nonneg_right hcoef hnn
              _ = (12 + 2 * C₄ + 2 * A_z) * M * x ^ (-(1 / 150 : ℝ)) := by ring
    have hq_le : (q : ℝ) ≤ x ^ (1 + 1 / 1000 : ℝ) := by
      have : (q : ℝ) * 1 ≤ (q : ℝ) * (|v| + 2) := mul_le_mul_of_nonneg_left (by linarith [abs_nonneg v]) (Nat.cast_nonneg q)
      linarith
    have hdiv_q : (q.divisors.card : ℝ) ≤ C_div * x ^ (1 / 300 : ℝ) := by
      have h1 := hdiv q
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC_div.le)
      calc (q : ℝ) ^ (1 / 400 : ℝ) ≤ (x ^ (1 + 1 / 1000 : ℝ)) ^ (1 / 400 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg q) hq_le (by norm_num)
        _ = x ^ ((1 + 1 / 1000 : ℝ) * (1 / 400 : ℝ)) := by rw [← Real.rpow_mul hx0.le]
        _ ≤ x ^ (1 / 300 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hK_pr : C_div * (12 + 2 * C₄ + 2 * A_z) ≤ x ^ (1 / 1000 : ℝ) :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK_le
    have hexp_fin : x ^ (1 / 1000 : ℝ) * x ^ (1 / 300 : ℝ) * x ^ (-(1 / 150 : ℝ)) ≤ x ^ (-(1 / 500 : ℝ)) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum hper_d).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    calc (q.divisors.card : ℝ) * ((12 + 2 * C₄ + 2 * A_z) * M * x ^ (-(1 / 150 : ℝ)))
        ≤ (C_div * x ^ (1 / 300 : ℝ)) * ((12 + 2 * C₄ + 2 * A_z) * M * x ^ (-(1 / 150 : ℝ))) :=
          mul_le_mul_of_nonneg_right hdiv_q (by positivity)
      _ = (C_div * (12 + 2 * C₄ + 2 * A_z)) * x ^ (1 / 300 : ℝ) * M * x ^ (-(1 / 150 : ℝ)) := by ring
      _ ≤ x ^ (1 / 1000 : ℝ) * x ^ (1 / 300 : ℝ) * M * x ^ (-(1 / 150 : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_pr (by positivity)) hM_pos.le) (by positivity)
      _ = M * (x ^ (1 / 1000 : ℝ) * x ^ (1 / 300 : ℝ) * x ^ (-(1 / 150 : ℝ))) := by ring
      _ ≤ M * x ^ (-(1 / 500 : ℝ)) := mul_le_mul_of_nonneg_left hexp_fin hM_pos.le
  · -- Non-principal case ξ ≠ 1 via twisted_nonprincipal_bound!
    rw [ite_eq_right hξ]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero]
    have hflu1 : 1 ≤ Nat.floor u := Nat.le_floor (by norm_num; linarith)
    have hflw1 : 1 ≤ Nat.floor w := le_trans hflu1 (Nat.floor_le_floor huw)
    have hIoc_eq : ∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor w), ξ (n : ZMod q) * (n : ℂ) ^ (Complex.I * (v : ℂ)) =
        (∑ n ∈ Finset.Icc 1 (Nat.floor w), ξ (n : ZMod q) * (n : ℂ) ^ (Complex.I * (v : ℂ))) -
        (∑ n ∈ Finset.Icc 1 (Nat.floor u), ξ (n : ZMod q) * (n : ℂ) ^ (Complex.I * (v : ℂ))) := by
      have e : ∀ K : ℕ, Finset.Icc 1 K = Finset.Ioc 0 K := fun K => by ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [e, e, ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (Nat.floor u)) (Nat.floor_le_floor huw)]
      ring
    rw [hIoc_eq]
    have hSw := hnp q ξ hξ v (Nat.floor w) hflw1
    have hSu := hnp q ξ hξ v (Nat.floor u) hflu1
    have hflw_le : (Nat.floor w : ℝ) ≤ 2 * M := (Nat.floor_le (by linarith)).trans hw
    have hflu_le : (Nat.floor u : ℝ) ≤ 2 * M := (Nat.floor_le hu_pos.le).trans (huw.trans hw)
    have h2M_pow : ∀ y : ℝ, 0 ≤ y → y ≤ 2 * M → y ^ ((3 : ℝ) / 4 + 2 * (1 / 100 : ℝ)) ≤ 2 * M ^ ((77 : ℝ) / 100) := by
      intro y hy0 hy
      have h1 : y ^ ((3 : ℝ) / 4 + 2 * (1 / 100 : ℝ)) ≤ (2 * M) ^ ((77 : ℝ) / 100) := by
        rw [show (3 : ℝ) / 4 + 2 * (1 / 100 : ℝ) = (77 : ℝ) / 100 by norm_num]
        exact Real.rpow_le_rpow hy0 hy (by norm_num)
      rw [Real.mul_rpow (by norm_num) hM_pos.le] at h1
      have h2 : (2 : ℝ) ^ ((77 : ℝ) / 100) ≤ 2 := by
        have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (77 : ℝ) / 100 ≤ 1)
        rwa [Real.rpow_one] at this
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hM_pos.le _))
    have hqv_rpow : ((q : ℝ) * (2 + |v|)) ^ (1 / 100 : ℝ) ≤ x ^ ((1 + 1 / 1000 : ℝ) * (1 / 100 : ℝ)) := by
      rw [show 2 + |v| = |v| + 2 by ring]
      calc ((q : ℝ) * (|v| + 2)) ^ (1 / 100 : ℝ) ≤ (x ^ (1 + 1 / 1000 : ℝ)) ^ (1 / 100 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hqv (by norm_num)
        _ = x ^ ((1 + 1 / 1000 : ℝ) * (1 / 100 : ℝ)) := by rw [← Real.rpow_mul hx0.le]
    have hM77 : M ^ ((77 : ℝ) / 100) = M * M ^ (-(23 : ℝ) / 100) := by
      rw [← Real.rpow_one_add' hM_pos.le (by norm_num)]; congr 1; norm_num
    have hMneg : M ^ (-(23 : ℝ) / 100) ≤ x ^ (-(39 * 23 : ℝ) / 10000) := by
      calc M ^ (-(23 : ℝ) / 100) ≤ (x ^ (39 / 100 : ℝ)) ^ (-(23 : ℝ) / 100) :=
            Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hx0 _) hMlo (by norm_num)
        _ = x ^ (-(39 * 23 : ℝ) / 10000) := by rw [← Real.rpow_mul hx0.le]; congr 1; norm_num
    have hK8 : 8 * C_np ≤ x ^ (1 / 1000 : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK_le
    have hexp_np : x ^ (1 / 1000 : ℝ) * x ^ ((1 + 1 / 1000 : ℝ) * (1 / 100 : ℝ)) * x ^ (-(39 * 23 : ℝ) / 10000) ≤
        x ^ (-(1 / 500 : ℝ)) := by
      rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    calc ‖_ - _‖ ≤ C_np * ((q : ℝ) * (2 + |v|)) ^ (1 / 100 : ℝ) * (2 * M ^ ((77 : ℝ) / 100)) +
          C_np * ((q : ℝ) * (2 + |v|)) ^ (1 / 100 : ℝ) * (2 * M ^ ((77 : ℝ) / 100)) :=
        (norm_sub_le _ _).trans (add_le_add
          (hSw.trans (mul_le_mul_of_nonneg_left (h2M_pow _ (Nat.cast_nonneg _) hflw_le) (by positivity)))
          (hSu.trans (mul_le_mul_of_nonneg_left (h2M_pow _ (Nat.cast_nonneg _) hflu_le) (by positivity))))
      _ ≤ 8 * C_np * ((q : ℝ) * (2 + |v|)) ^ (1 / 100 : ℝ) * M ^ ((77 : ℝ) / 100) := by
          linarith [show 0 ≤ C_np * ((q : ℝ) * (2 + |v|)) ^ (1 / 100 : ℝ) * M ^ ((77 : ℝ) / 100) by positivity]
      _ = 8 * C_np * ((q : ℝ) * (2 + |v|)) ^ (1 / 100 : ℝ) * (M * M ^ (-(23 : ℝ) / 100)) := by rw [hM77]
      _ ≤ x ^ (1 / 1000 : ℝ) * x ^ ((1 + 1 / 1000 : ℝ) * (1 / 100 : ℝ)) * (M * x ^ (-(39 * 23 : ℝ) / 10000)) := by
          refine mul_le_mul (mul_le_mul hK8 hqv_rpow (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_left hMneg hM_pos.le) (by positivity) (by positivity)
      _ = M * (x ^ (1 / 1000 : ℝ) * x ^ ((1 + 1 / 1000 : ℝ) * (1 / 100 : ℝ)) * x ^ (-(39 * 23 : ℝ) / 10000)) := by ring
      _ ≤ M * x ^ (-(1 / 500 : ℝ)) := mul_le_mul_of_nonneg_left hexp_np hM_pos.le

end KcLem141

theorem Conjectures.Goldbach.KcShiftLem141CharacterSumTwist : (∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ (q : ℕ) [NeZero q], 1 ≤ q → ∀ v : ℝ, (q : ℝ) * (|v| + 2) ≤ x ^ (1 + 1 / 1000 : ℝ) →
    ∀ M : ℝ, x ^ (39 / 100 : ℝ) ≤ M → M ≤ x →
      ∀ u w : ℝ, M ≤ u → u ≤ w → w ≤ 2 * M →
        ∀ ξ : DirichletCharacter ℂ q,
          ‖∑ n ∈ Finset.Ioc (Nat.floor u) (Nat.floor w), ξ (n : ZMod q) * (n : ℂ) ^ (Complex.I * (v : ℂ)) -
            ((if ξ = 1 then (Nat.totient q : ℝ) / (q : ℝ) else 0 : ℝ) : ℂ) * ∫ t in u..w, (t : ℂ) ^ (Complex.I * (v : ℂ))‖ ≤
            M * x ^ (-(1 / 500 : ℝ))) := by
  exact KcLem141.core
