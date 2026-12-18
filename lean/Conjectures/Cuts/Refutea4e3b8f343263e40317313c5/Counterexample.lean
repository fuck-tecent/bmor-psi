import Mathlib
import Conjectures.Cuts.Refutea4e3b8f343263e40317313c5.Setup

namespace Conjectures.Cuts.RefuteSI13V2

noncomputable def T_ctr (X : ℝ) : ℝ :=
  2 * Real.pi * (1 / 4) * X / (1 - 2 * t1)

noncomputable def u_ctr (X : ℝ) : ℝ :=
  2 * Real.pi * X - t1 * T_ctr X

noncomputable def y0_ctr (X : ℝ) : ℝ :=
  2 * Real.pi * ((118 / 100 : ℝ) * X)

noncomputable def Ly_ctr (X K0 : ℝ) : ℝ :=
  2 * Real.pi * X / (K0 * Real.log X)

noncomputable def chi_ctr (X y : ℝ) : ℝ :=
  Real.smoothTransition ((y - Real.pi * X / 2) / (Real.pi * X / 2))

noncomputable def B0_ctr (X y : ℝ) : ℝ :=
  chi_ctr X y * (-y * Real.log (y / (2 * Real.pi)) + y + Real.pi / 4)

noncomputable def B_ctr (X K0 y : ℝ) : ℝ :=
  B0_ctr X y + 2 * Real.pi * Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)

lemma one_sub_two_t1_bounds : (1 / 2 : ℝ) < 1 - 2 * t1 ∧ 1 - 2 * t1 < 3 / 5 := by
  have h1 := t1_gt
  have h2 := t1_lt
  constructor <;> linarith

lemma T_ctr_pos {X : ℝ} (hX : 0 < X) : 0 < T_ctr X := by
  unfold T_ctr
  have hpi : 0 < Real.pi := Real.pi_pos
  have hden : 0 < 1 - 2 * t1 := lt_trans (by norm_num) one_sub_two_t1_bounds.1
  positivity

lemma T_ctr_bounds {X : ℝ} (hX : 0 < X) :
    (5 / 6) * Real.pi * X < T_ctr X ∧ T_ctr X < Real.pi * X := by
  unfold T_ctr
  have hpi : 0 < Real.pi := Real.pi_pos
  have hb := one_sub_two_t1_bounds
  have hden : 0 < 1 - 2 * t1 := lt_trans (by norm_num) hb.1
  constructor
  · rw [lt_div_iff₀ hden]; nlinarith [mul_pos hpi hX]
  · rw [div_lt_iff₀ hden]; nlinarith [mul_pos hpi hX]

lemma u_ctr_bounds {X : ℝ} (hX : 0 < X) :
    (7 / 4) * Real.pi * X < u_ctr X ∧ u_ctr X < 2 * Real.pi * X := by
  unfold u_ctr
  have hpi : 0 < Real.pi := Real.pi_pos
  have hT := T_ctr_bounds hX
  have ht1_lo : 0 < t1 := lt_trans (by norm_num) t1_gt
  have ht1_hi : t1 < 1 / 4 := t1_lt
  constructor
  · nlinarith [T_ctr_pos hX]
  · nlinarith [T_ctr_pos hX]

lemma u_add_T_ctr_bounds {X : ℝ} (hX : 0 < X) :
    (5 / 2) * Real.pi * X < u_ctr X + T_ctr X ∧ u_ctr X + T_ctr X < 3 * Real.pi * X := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hu := u_ctr_bounds hX
  have hT := T_ctr_bounds hX
  have hident : u_ctr X + (1 - t1) * T_ctr X = 2 * Real.pi * ((5 / 4 : ℝ) * X) := by
    unfold u_ctr T_ctr
    have hden : (1 - 2 * t1) ≠ 0 := ne_of_gt (lt_trans (by norm_num) one_sub_two_t1_bounds.1)
    field_simp
    ring
  have ht1_lo : 0 < t1 := lt_trans (by norm_num) t1_gt
  have ht1_hi : t1 < 1 / 4 := t1_lt
  constructor
  · nlinarith [T_ctr_pos hX]
  · nlinarith [T_ctr_pos hX]

lemma u_ctr_add_t1_T {X : ℝ} : u_ctr X + t1 * T_ctr X = 2 * Real.pi * X := by
  unfold u_ctr; ring

lemma u_ctr_add_one_sub_t1_T {X : ℝ} :
    u_ctr X + (1 - t1) * T_ctr X = 2 * Real.pi * ((5 / 4 : ℝ) * X) := by
  unfold u_ctr T_ctr
  have hden : (1 - 2 * t1) ≠ 0 := ne_of_gt (lt_trans (by norm_num) one_sub_two_t1_bounds.1)
  field_simp
  ring

lemma B0_ctr_smooth {X : ℝ} (hX : 0 < X) (order : ℕ) : ContDiff ℝ order (B0_ctr X) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases hy : Real.pi * X / 4 < y
  · have hchi : ContDiffAt ℝ order (chi_ctr X) y := by
      unfold chi_ctr
      exact Real.smoothTransition.contDiff.contDiffAt.comp y
        ((contDiffAt_id.sub contDiffAt_const).div_const _)
    have hy_pos : 0 < y := lt_trans (by positivity) hy
    have hlog : ContDiffAt ℝ order (fun t : ℝ => Real.log (t / (2 * Real.pi))) y :=
      (Real.contDiffAt_log.mpr (by positivity : y / (2 * Real.pi) ≠ 0)).comp y
        (contDiffAt_id.div_const _)
    have hinner : ContDiffAt ℝ order (fun t : ℝ => -t * Real.log (t / (2 * Real.pi)) + t + Real.pi / 4) y :=
      ((contDiffAt_id.neg.mul hlog).add contDiffAt_id).add contDiffAt_const
    exact hchi.mul hinner
  · push Not at hy
    have hlt : y < Real.pi * X / 2 := by linarith [mul_pos hpi hX]
    have hev : B0_ctr X =ᶠ[nhds y] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      rw [Set.mem_Iio] at ht
      unfold B0_ctr chi_ctr
      have harg : (t - Real.pi * X / 2) / (Real.pi * X / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      rw [Real.smoothTransition.zero_of_nonpos harg, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma B_ctr_smooth {X K0 : ℝ} (hX : 0 < X) (order : ℕ) : ContDiff ℝ order (B_ctr X K0) := by
  unfold B_ctr
  have h1 := B0_ctr_smooth hX order
  have h2 : ContDiff ℝ order (fun y : ℝ => Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)) :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  exact h1.add (contDiff_const.mul h2)

lemma B0_ctr_eq_on_gt {X y : ℝ} (hX : 0 < X) (hy : Real.pi * X < y) :
    B0_ctr X =ᶠ[nhds y] fun t : ℝ => -t * Real.log (t / (2 * Real.pi)) + t + Real.pi / 4 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  filter_upwards [Ioi_mem_nhds hy] with t ht
  rw [Set.mem_Ioi] at ht
  unfold B0_ctr chi_ctr
  have harg : 1 ≤ (t - Real.pi * X / 2) / (Real.pi * X / 2) := by
    rw [one_le_div (by positivity : 0 < Real.pi * X / 2)]
    linarith
  rw [Real.smoothTransition.one_of_one_le harg, one_mul]

lemma hasDerivAt_log_div_two_pi {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => Real.log (t / (2 * Real.pi))) y⁻¹ y := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 := HasDerivAt.log ((hasDerivAt_id y).div_const (2 * Real.pi))
    (by positivity : y / (2 * Real.pi) ≠ 0)
  have heq : (1 / (2 * Real.pi)) / (y / (2 * Real.pi)) = y⁻¹ := by field_simp
  dsimp only [id_eq] at h1
  rw [heq] at h1
  exact h1

lemma hasDerivAt_B0_raw {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => -t * Real.log (t / (2 * Real.pi)) + t + Real.pi / 4)
      (-Real.log (y / (2 * Real.pi))) y := by
  have hlog := hasDerivAt_log_div_two_pi hy
  have hmul : HasDerivAt (fun t : ℝ => -t * Real.log (t / (2 * Real.pi)))
      ((-1) * Real.log (y / (2 * Real.pi)) + (-y) * y⁻¹) y :=
    (hasDerivAt_id y).neg.mul hlog
  have hadd : HasDerivAt (fun t : ℝ => -t * Real.log (t / (2 * Real.pi)) + t + Real.pi / 4)
      ((-1) * Real.log (y / (2 * Real.pi)) + (-y) * y⁻¹ + 1) y :=
    (hmul.add (hasDerivAt_id y)).add_const (Real.pi / 4)
  have heq : (-1) * Real.log (y / (2 * Real.pi)) + (-y) * y⁻¹ + 1 = -Real.log (y / (2 * Real.pi)) := by
    have hne : y ≠ 0 := ne_of_gt hy
    field_simp; ring
  rwa [heq] at hadd

lemma iteratedDeriv_neg_log_div :
    ∀ n : ℕ, 1 ≤ n → ∀ y : ℝ, 0 < y →
      iteratedDeriv n (fun t : ℝ => -Real.log (t / (2 * Real.pi))) y =
        (-1 : ℝ) ^ n * (Nat.factorial (n - 1) : ℝ) / y ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    intro y hy
    rw [iteratedDeriv_one]
    have h1 : HasDerivAt (fun t : ℝ => -Real.log (t / (2 * Real.pi))) (-y⁻¹) y :=
      (hasDerivAt_log_div_two_pi hy).neg
    rw [h1.deriv]
    simp [div_eq_mul_inv]
  | succ k hk ih =>
    intro y hy
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun t : ℝ => -Real.log (t / (2 * Real.pi))) =ᶠ[nhds y]
        fun t : ℝ => (-1 : ℝ) ^ k * (Nat.factorial (k - 1) : ℝ) / t ^ k := by
      filter_upwards [Ioi_mem_nhds hy] with t ht
      exact ih t ht
    rw [hev.deriv_eq]
    have hpow : HasDerivAt (fun t : ℝ => (t ^ k)⁻¹) (-((k : ℝ) * y ^ (k - 1)) / (y ^ k) ^ 2) y :=
      (hasDerivAt_pow k y).inv (pow_ne_zero k (ne_of_gt hy))
    have hmul : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ k * (Nat.factorial (k - 1) : ℝ) / t ^ k)
        ((-1 : ℝ) ^ k * (Nat.factorial (k - 1) : ℝ) * (-((k : ℝ) * y ^ (k - 1)) / (y ^ k) ^ 2)) y := by
      have h2 := hpow.const_mul ((-1 : ℝ) ^ k * (Nat.factorial (k - 1) : ℝ))
      simpa only [div_eq_mul_inv] using h2
    rw [hmul.deriv]
    have hfac : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hyne : y ≠ 0 := ne_of_gt hy
    have hpow_eq : y ^ (k - 1) * y = y ^ k := by
      cases k with
      | zero => omega
      | succ m => simp [pow_succ]
    have hpow_ne : y ^ k ≠ 0 := pow_ne_zero k hyne
    rw [Nat.add_sub_cancel, hfac, pow_succ (-1 : ℝ) k, pow_succ y k]
    field_simp
    rw [hpow_eq]

lemma iteratedDeriv_B0_ctr {X y : ℝ} (hX : 0 < X) (hy : Real.pi * X < y) (j : ℕ) (hj : 2 ≤ j) :
    iteratedDeriv j (B0_ctr X) y =
      (-1 : ℝ) ^ (j - 1) * (Nat.factorial (j - 2) : ℝ) / y ^ (j - 1) := by
  have hev := B0_ctr_eq_on_gt hX hy
  rw [hev.iteratedDeriv_eq j]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hy_pos : 0 < y := lt_trans (mul_pos hpi hX) hy
  have hev1 : deriv (fun t : ℝ => -t * Real.log (t / (2 * Real.pi)) + t + Real.pi / 4) =ᶠ[nhds y]
      fun t : ℝ => -Real.log (t / (2 * Real.pi)) := by
    filter_upwards [Ioi_mem_nhds hy_pos] with t ht
    exact (hasDerivAt_B0_raw ht).deriv
  have hj1 : j = (j - 1) + 1 := by omega
  rw [hj1, iteratedDeriv_succ', hev1.iteratedDeriv_eq (j - 1)]
  have hge1 : 1 ≤ j - 1 := by omega
  have hres := iteratedDeriv_neg_log_div (j - 1) hge1 y hy_pos
  have hj2 : j - 1 - 1 = j - 2 := by omega
  rwa [hj2] at hres

lemma iteratedDeriv_smoothTransition_affine (c d : ℝ) (_hc : c ≠ 0) (j : ℕ) :
    ∀ y : ℝ, iteratedDeriv j (fun t : ℝ => Real.smoothTransition ((t - d) / c)) y =
      c⁻¹ ^ j * iteratedDeriv j Real.smoothTransition ((y - d) / c) := by
  induction j with
  | zero => intro y; simp
  | succ k ih =>
    intro y
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun t : ℝ => Real.smoothTransition ((t - d) / c)) =
        fun t : ℝ => c⁻¹ ^ k * iteratedDeriv k Real.smoothTransition ((t - d) / c) := funext ih
    rw [hfun]
    have hsm : ContDiff ℝ 1 (iteratedDeriv k Real.smoothTransition) := by
      have hgen : ∀ m n : ℕ, ContDiff ℝ n (iteratedDeriv m Real.smoothTransition) := by
        intro m
        induction m with
        | zero =>
          intro n; rw [iteratedDeriv_zero]; exact Real.smoothTransition.contDiff
        | succ r ihr =>
          intro n
          have h1 : ContDiff ℝ (n + 1) (iteratedDeriv r Real.smoothTransition) := ihr (n + 1)
          have h2 : ContDiff ℝ n (deriv (iteratedDeriv r Real.smoothTransition)) :=
            (contDiff_succ_iff_deriv.mp h1).2.2
          have heq : iteratedDeriv (r + 1) Real.smoothTransition =
              deriv (iteratedDeriv r Real.smoothTransition) := by
            funext t; rw [iteratedDeriv_succ]
          rwa [heq]
      exact hgen k 1
    have hd1 : HasDerivAt (iteratedDeriv k Real.smoothTransition)
        (deriv (iteratedDeriv k Real.smoothTransition) ((y - d) / c)) ((y - d) / c) :=
      (hsm.differentiable (by simp) _).hasDerivAt
    have hd2 : HasDerivAt (fun t : ℝ => (t - d) / c) c⁻¹ y := by
      simpa [one_div] using ((hasDerivAt_id y).sub_const d).div_const c
    have hd3 : HasDerivAt (fun t : ℝ => c⁻¹ ^ k * iteratedDeriv k Real.smoothTransition ((t - d) / c))
        (c⁻¹ ^ k * (deriv (iteratedDeriv k Real.smoothTransition) ((y - d) / c) * c⁻¹)) y :=
      (hd1.comp y hd2).const_mul (c⁻¹ ^ k)
    rw [hd3.deriv, iteratedDeriv_succ, pow_succ]
    ring

lemma deriv_B_ctr {X K0 y : ℝ} (hX : 0 < X) (hK0 : 0 < K0) (hlogX : 0 < Real.log X)
    (hy : Real.pi * X < y) :
    deriv (B_ctr X K0) y =
      -Real.log (y / (2 * Real.pi)) +
      (2 * Real.pi / Ly_ctr X K0) * deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hLy : 0 < Ly_ctr X K0 := by unfold Ly_ctr; positivity
  have hy_pos : 0 < y := lt_trans (mul_pos hpi hX) hy
  have h1 : HasDerivAt (B0_ctr X) (-Real.log (y / (2 * Real.pi))) y :=
    (hasDerivAt_B0_raw hy_pos).congr_of_eventuallyEq (B0_ctr_eq_on_gt hX hy)
  have h2 : HasDerivAt (fun t : ℝ => 2 * Real.pi * Real.smoothTransition ((t - y0_ctr X) / Ly_ctr X K0))
      ((2 * Real.pi / Ly_ctr X K0) * deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)) y := by
    have hst : HasDerivAt Real.smoothTransition
        (deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)) ((y - y0_ctr X) / Ly_ctr X K0) :=
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    have haff : HasDerivAt (fun t : ℝ => (t - y0_ctr X) / Ly_ctr X K0) (1 / Ly_ctr X K0) y := by
      simpa using ((hasDerivAt_id y).sub_const (y0_ctr X)).div_const (Ly_ctr X K0)
    have hcomp := (hst.comp y haff).const_mul (2 * Real.pi)
    have heq : 2 * Real.pi * (deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0) * (1 / Ly_ctr X K0)) =
        (2 * Real.pi / Ly_ctr X K0) * deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0) := by ring
    rwa [heq] at hcomp
  exact (h1.add h2).deriv

lemma iteratedDeriv_B_ctr_eq {X K0 y : ℝ} (hX : 0 < X) (hK0 : 0 < K0) (hlogX : 0 < Real.log X)
    (hy : Real.pi * X < y) (j : ℕ) (hj : 2 ≤ j) :
    iteratedDeriv j (B_ctr X K0) y =
      (-1 : ℝ) ^ (j - 1) * (Nat.factorial (j - 2) : ℝ) / y ^ (j - 1) +
      2 * Real.pi * (Ly_ctr X K0)⁻¹ ^ j *
        iteratedDeriv j Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hLy : Ly_ctr X K0 ≠ 0 := ne_of_gt (by unfold Ly_ctr; positivity)
  unfold B_ctr
  have hsm2 : ContDiff ℝ j (fun t : ℝ => 2 * Real.pi * Real.smoothTransition ((t - y0_ctr X) / Ly_ctr X K0)) :=
    contDiff_const.mul ((Real.smoothTransition.contDiff (n := j)).comp
      ((contDiff_id.sub contDiff_const).div_const (Ly_ctr X K0)))
  have hadd := iteratedDeriv_add (n := j) (x := y)
    (B0_ctr_smooth hX j).contDiffAt hsm2.contDiffAt
  change iteratedDeriv j (B0_ctr X + fun t => 2 * Real.pi * Real.smoothTransition ((t - y0_ctr X) / Ly_ctr X K0)) y = _
  rw [hadd, iteratedDeriv_B0_ctr hX hy j hj, iteratedDeriv_const_mul_field,
    iteratedDeriv_smoothTransition_affine (Ly_ctr X K0) (y0_ctr X) hLy j y]
  ring

private lemma B_ctr_iteratedDeriv_bound {X K0 y : ℝ} {j : ℕ}
    (hX_pos : 0 < X) (hK0_pos : 0 < K0) (hlogX_pos : 0 < Real.log X)
    (hy_gt : Real.pi * X < y) (hj : 2 ≤ j)
    (hpow_tower : (K0 * Real.log X) ^ j ≤ X * (2 : ℝ) ^ (2 ^ j)) :
    |iteratedDeriv j (B_ctr X K0) y| ≤ D0 j * X ^ ((1 : ℤ) - (j : ℤ)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hy_pos : 0 < y := lt_trans (mul_pos hpi hX_pos) hy_gt
  rw [iteratedDeriv_B_ctr_eq hX_pos hK0_pos hlogX_pos hy_gt j hj]
  have htri := abs_add_le
    ((-1 : ℝ) ^ (j - 1) * (Nat.factorial (j - 2) : ℝ) / y ^ (j - 1))
    (2 * Real.pi * (Ly_ctr X K0)⁻¹ ^ j *
      iteratedDeriv j Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0))
  have hzpow : X ^ ((1 : ℤ) - (j : ℤ)) = (X ^ (j - 1))⁻¹ := by
    have hexp : (1 : ℤ) - (j : ℤ) = -((j - 1 : ℕ) : ℤ) := by omega
    rw [hexp, zpow_neg, zpow_natCast]
  rw [hzpow]
  have hterm1 : |(-1 : ℝ) ^ (j - 1) * (Nat.factorial (j - 2) : ℝ) / y ^ (j - 1)| ≤
      (Nat.factorial j : ℝ) * (X ^ (j - 1))⁻¹ := by
    rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (pow_pos hy_pos _), div_eq_mul_inv]
    have hfac : (Nat.factorial (j - 2) : ℝ) ≤ (Nat.factorial j : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : j - 2 ≤ j)
    have hXleY : X ≤ y := by
      have hpi1 : 1 < Real.pi := by linarith [Real.pi_gt_three]
      nlinarith
    have hpow : (y ^ (j - 1))⁻¹ ≤ (X ^ (j - 1))⁻¹ :=
      inv_anti₀ (pow_pos hX_pos _) (pow_le_pow_left₀ (le_of_lt hX_pos) hXleY _)
    exact mul_le_mul hfac hpow (by positivity) (Nat.cast_nonneg _)
  have hterm2 : |2 * Real.pi * (Ly_ctr X K0)⁻¹ ^ j *
      iteratedDeriv j Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)| ≤
      (2 * Real.pi * MPhi j) * (2 : ℝ) ^ (2 ^ j) * (X ^ (j - 1))⁻¹ := by
    have hLy_pos : 0 < Ly_ctr X K0 := by unfold Ly_ctr; positivity
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi * (Ly_ctr X K0)⁻¹ ^ j)]
    have hst := iteratedDeriv_smoothTransition_le j ((y - y0_ctr X) / Ly_ctr X K0)
    have hLy_inv : (Ly_ctr X K0)⁻¹ ≤ K0 * Real.log X / X := by
      unfold Ly_ctr
      rw [inv_div]
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have h1 : (K0 * Real.log X) / (2 * Real.pi * X) ≤ (K0 * Real.log X) / (1 * X) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
      simpa using h1
    have hpow_Ly : (Ly_ctr X K0)⁻¹ ^ j ≤ (K0 * Real.log X) ^ j / X ^ j := by
      have h1 := pow_le_pow_left₀ (by positivity) hLy_inv j
      rwa [div_pow] at h1
    have hfrac : (K0 * Real.log X) ^ j / X ^ j ≤ (2 : ℝ) ^ (2 ^ j) * (X ^ (j - 1))⁻¹ := by
      have hXj : X ^ j = X * X ^ (j - 1) := by
        cases j with
        | zero => omega
        | succ m => simp [pow_succ']
      rw [hXj, div_le_iff₀ (by positivity)]
      have h1 : (2 : ℝ) ^ (2 ^ j) * (X ^ (j - 1))⁻¹ * (X * X ^ (j - 1)) =
          X * (2 : ℝ) ^ (2 ^ j) := by
        have hne : X ^ (j - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hX_pos)
        field_simp
      rw [h1]
      exact hpow_tower
    calc 2 * Real.pi * (Ly_ctr X K0)⁻¹ ^ j *
          |iteratedDeriv j Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)|
        ≤ 2 * Real.pi * ((K0 * Real.log X) ^ j / X ^ j) * MPhi j := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_Ly (by positivity)) hst
            (abs_nonneg _) (by positivity)
      _ = (2 * Real.pi * MPhi j) * ((K0 * Real.log X) ^ j / X ^ j) := by ring
      _ ≤ (2 * Real.pi * MPhi j) * ((2 : ℝ) ^ (2 ^ j) * (X ^ (j - 1))⁻¹) :=
          mul_le_mul_of_nonneg_left hfrac (by have := MPhi_pos j; positivity)
      _ = (2 * Real.pi * MPhi j) * (2 : ℝ) ^ (2 ^ j) * (X ^ (j - 1))⁻¹ := by ring
  have hD0_ge : ((Nat.factorial j : ℝ) + (2 * Real.pi * MPhi j) * (2 : ℝ) ^ (2 ^ j)) * (X ^ (j - 1))⁻¹ ≤
      D0 j * (X ^ (j - 1))⁻¹ := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold D0
    have h2pow : (0 : ℝ) ≤ (2 : ℝ) ^ (2 ^ j) := by positivity
    nlinarith
  linarith

-- Main properties of B_ctr for sufficiently large X (given K0 >= 100)
lemma B_ctr_properties (K0 : ℝ) (hK0 : 100 ≤ K0) :
    ∃ X_B : ℝ, 100 ≤ X_B ∧ ∀ X : ℝ, X_B ≤ X →
      let J := Set.Icc (u_ctr X) (u_ctr X + T_ctr X)
      let W : ℝ → ℝ := fun y => w0 ((y - u_ctr X) / T_ctr X)
      let Y : ℝ → ℝ := fun y => Real.exp (-deriv (B_ctr X K0) y)
      let s : ℝ → ℝ := fun y => 2 * Real.pi * deriv Y y
      0 < Real.log X ∧
      Ly_ctr X K0 ≤ 2 * Real.pi * (X / 200) ∧
      (∀ y ∈ J, 5 / 7 ≤ s y ∧ s y ≤ 5 / 3) ∧
      (∀ j : ℕ, 2 ≤ j → ∀ y ∈ J, |iteratedDeriv j (B_ctr X K0) y| ≤ D0 j * X ^ ((1 : ℤ) - (j : ℤ))) ∧
      (X / 2 ≤ Y (u_ctr X) ∧ Y (u_ctr X + T_ctr X) ≤ 2 * X) ∧
      (∀ y ∈ J, 1 / 4 ≤ W y ↔ X ≤ Y y ∧ Y y ≤ (1 + 1 / 4) * X) ∧
      (∀ y ∈ J, y ≤ y0_ctr X → Y y = y / (2 * Real.pi)) ∧
      (∀ y ∈ J, y0_ctr X + Ly_ctr X K0 ≤ y → Y y = y / (2 * Real.pi)) ∧
      (∃ τ : ℝ → ℝ, (∀ x ∈ Set.Icc (Y (u_ctr X)) (Y (u_ctr X + T_ctr X)), τ x ∈ J ∧ Y (τ x) = x) ∧
        (∀ x ∈ Set.Icc (Y (u_ctr X)) (Y (u_ctr X + T_ctr X)), x ≤ (118 / 100 : ℝ) * X → τ x = 2 * Real.pi * x) ∧
        (∀ x ∈ Set.Icc (Y (u_ctr X)) (Y (u_ctr X + T_ctr X)),
          (118 / 100 : ℝ) * X + X / (K0 * Real.log X) ≤ x → τ x = 2 * Real.pi * x)) := by
  rcases pow_log_le_mul_tower K0 (by linarith) with ⟨X1, hX1_ge, hX1_spec⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have hM1 : 0 < MPhi 1 := MPhi_pos 1
  have hM2 : 0 < MPhi 2 := MPhi_pos 2
  -- Need (K0 * log X)^2 * (MPhi 1 + MPhi 2 + 1) / X <= 1 / 1000
  -- Since log X <= 4 * X^(1/4), (K0 * log X)^2 <= 16 * K0^2 * X^(1/2), so LHS <= 16 * K0^2 * (MPhi 1 + MPhi 2 + 1) / X^(1/2)
  let C_sm : ℝ := 16 * K0 ^ 2 * (MPhi 1 + MPhi 2 + 1)
  let X_B : ℝ := max (max 100 X1) ((10000 * C_sm) ^ 2 + 100)
  refine ⟨X_B, le_trans (le_max_left 100 X1) (le_max_left _ _), ?_⟩
  intro X hX
  have hX_100 : 100 ≤ X := le_trans (le_trans (le_max_left 100 X1) (le_max_left _ _)) hX
  have hX_X1 : X1 ≤ X := le_trans (le_trans (le_max_right 100 X1) (le_max_left _ _)) hX
  have hX_pos : 0 < X := by linarith
  have hlogX_gt2 : 2 < Real.log X := by
    have h1 : Real.exp 2 < X := by
      have h2 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [hsq]; nlinarith [Real.exp_pos 1]
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) h1
  have hlogX_pos : 0 < Real.log X := by linarith
  have hLy_pos : 0 < Ly_ctr X K0 := by unfold Ly_ctr; positivity
  have hLy_le : Ly_ctr X K0 ≤ 2 * Real.pi * (X / 200) := by
    unfold Ly_ctr
    have h1 : (200 : ℝ) ≤ K0 * Real.log X := by nlinarith
    have h2 : 2 * Real.pi * X / (K0 * Real.log X) ≤ 2 * Real.pi * X / 200 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) h1
    linarith [show 2 * Real.pi * X / 200 = 2 * Real.pi * (X / 200) by ring]
  have hsmall_eps : (K0 * Real.log X) ^ 2 * (MPhi 1 + MPhi 2 + 1) / X ≤ 1 / 10000 := by
    have hlog_q : Real.log X ≤ 4 * X ^ ((1 : ℝ) / 4) := by
      have h1 : Real.log (X ^ ((1 : ℝ) / 4)) ≤ X ^ ((1 : ℝ) / 4) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos _)
      rw [Real.log_rpow hX_pos] at h1; linarith
    have hsq : (K0 * Real.log X) ^ 2 ≤ 16 * K0 ^ 2 * Real.sqrt X := by
      have h1 : K0 * Real.log X ≤ 4 * K0 * X ^ ((1 : ℝ) / 4) := by nlinarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have h3 : (4 * K0 * X ^ ((1 : ℝ) / 4)) ^ 2 = 16 * K0 ^ 2 * Real.sqrt X := by
        rw [Real.sqrt_eq_rpow]
        calc (4 * K0 * X ^ ((1 : ℝ) / 4)) ^ 2
            = 16 * K0 ^ 2 * (X ^ ((1 : ℝ) / 4) * X ^ ((1 : ℝ) / 4)) := by ring
          _ = 16 * K0 ^ 2 * X ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hX_pos]; norm_num
      linarith
    have hnum : (K0 * Real.log X) ^ 2 * (MPhi 1 + MPhi 2 + 1) ≤ C_sm * Real.sqrt X := by
      dsimp only [C_sm]
      have := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ MPhi 1 + MPhi 2 + 1)
      linarith
    have hX_big : (10000 * C_sm) ^ 2 ≤ X := by
      have h1 : (10000 * C_sm) ^ 2 + 100 ≤ X := le_trans (le_max_right _ _) hX
      linarith
    have hsqrt_ge : 10000 * C_sm ≤ Real.sqrt X := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 10000 * C_sm)]
      exact Real.sqrt_le_sqrt hX_big
    rw [div_le_iff₀ hX_pos]
    have hsqX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt (le_of_lt hX_pos)
    nlinarith [Real.sqrt_nonneg X]
  have hK0log_ge1 : 1 ≤ K0 * Real.log X := by nlinarith
  have hsmall_1 : (K0 * Real.log X) * MPhi 1 / X ≤ 1 / 10000 := by
    have hsq_ge : K0 * Real.log X ≤ (K0 * Real.log X) ^ 2 := by nlinarith
    have h1 : (K0 * Real.log X) * MPhi 1 ≤ (K0 * Real.log X) ^ 2 * (MPhi 1 + MPhi 2 + 1) := by
      nlinarith [hsq_ge, hM1, hM2]
    exact le_trans (div_le_div_of_nonneg_right h1 (le_of_lt hX_pos)) hsmall_eps
  have hsmall_2 : (K0 * Real.log X) ^ 2 * MPhi 2 / X ≤ 1 / 10000 := by
    have h1 : (K0 * Real.log X) ^ 2 * MPhi 2 ≤ (K0 * Real.log X) ^ 2 * (MPhi 1 + MPhi 2 + 1) := by
      nlinarith [sq_nonneg (K0 * Real.log X)]
    exact le_trans (div_le_div_of_nonneg_right h1 (le_of_lt hX_pos)) hsmall_eps
  -- Helpers for J
  let J := Set.Icc (u_ctr X) (u_ctr X + T_ctr X)
  let W : ℝ → ℝ := fun y => w0 ((y - u_ctr X) / T_ctr X)
  let Y : ℝ → ℝ := fun y => Real.exp (-deriv (B_ctr X K0) y)
  let s : ℝ → ℝ := fun y => 2 * Real.pi * deriv Y y
  have hJ_gt : ∀ y ∈ J, Real.pi * X < y := by
    intro y hy
    have hu := (u_ctr_bounds hX_pos).1
    linarith [hy.1]
  have hJ_lt : ∀ y ∈ J, y < 3 * Real.pi * X := by
    intro y hy
    have huT := (u_add_T_ctr_bounds hX_pos).2
    linarith [hy.2]
  -- Formula for Y on J
  have hY_eq : ∀ y ∈ J,
      Y y = (y / (2 * Real.pi)) *
        Real.exp (-(2 * Real.pi / Ly_ctr X K0) *
          deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)) := by
    intro y hy
    have hy_gt := hJ_gt y hy
    have hy_pos : 0 < y := lt_trans (mul_pos hpi hX_pos) hy_gt
    dsimp only [Y]
    rw [deriv_B_ctr hX_pos (by linarith) hlogX_pos hy_gt]
    have hneg : -(-Real.log (y / (2 * Real.pi)) +
        (2 * Real.pi / Ly_ctr X K0) * deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)) =
        Real.log (y / (2 * Real.pi)) +
        (-(2 * Real.pi / Ly_ctr X K0) * deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)) := by
      ring
    rw [hneg, Real.exp_add, Real.exp_log (by positivity)]
  have hY_left : ∀ y ∈ J, y ≤ y0_ctr X → Y y = y / (2 * Real.pi) := by
    intro y hy hyle
    rw [hY_eq y hy]
    have hzero : deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0) = 0 := by
      have harg : (y - y0_ctr X) / Ly_ctr X K0 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hLy_pos)
      have hev : Real.smoothTransition =ᶠ[nhdsWithin ((y - y0_ctr X) / Ly_ctr X K0) (Set.Iic 0)]
          fun _ => (0 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact Real.smoothTransition.zero_of_nonpos ht
      have hd := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
        ((y - y0_ctr X) / Ly_ctr X K0)).hasDerivAt
      have h1 : HasDerivWithinAt Real.smoothTransition
          (deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)) (Set.Iic 0)
          ((y - y0_ctr X) / Ly_ctr X K0) := hd.hasDerivWithinAt
      have h2 : HasDerivWithinAt Real.smoothTransition 0 (Set.Iic 0)
          ((y - y0_ctr X) / Ly_ctr X K0) :=
        (hasDerivWithinAt_const _ _ (0 : ℝ)).congr_of_eventuallyEq hev
          (Real.smoothTransition.zero_of_nonpos harg)
      have hud : UniqueDiffWithinAt ℝ (Set.Iic (0 : ℝ)) ((y - y0_ctr X) / Ly_ctr X K0) := by
        rcases eq_or_lt_of_le harg with heq | hlt
        · rw [heq]; exact uniqueDiffWithinAt_Iic 0
        · exact (isOpen_Iio.uniqueDiffOn _ hlt).mono Set.Iio_subset_Iic_self
      exact (h1.derivWithin hud).symm.trans (h2.derivWithin hud)
    rw [hzero]; simp
  have hY_right : ∀ y ∈ J, y0_ctr X + Ly_ctr X K0 ≤ y → Y y = y / (2 * Real.pi) := by
    intro y hy hyge
    rw [hY_eq y hy]
    have hzero : deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0) = 0 := by
      have harg : 1 ≤ (y - y0_ctr X) / Ly_ctr X K0 := by
        rw [one_le_div hLy_pos]; linarith
      have hev : Real.smoothTransition =ᶠ[nhdsWithin ((y - y0_ctr X) / Ly_ctr X K0) (Set.Ici 1)]
          fun _ => (1 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact Real.smoothTransition.one_of_one_le ht
      have hd := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
        ((y - y0_ctr X) / Ly_ctr X K0)).hasDerivAt
      have h1 : HasDerivWithinAt Real.smoothTransition
          (deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)) (Set.Ici 1)
          ((y - y0_ctr X) / Ly_ctr X K0) := hd.hasDerivWithinAt
      have h2 : HasDerivWithinAt Real.smoothTransition 0 (Set.Ici 1)
          ((y - y0_ctr X) / Ly_ctr X K0) :=
        (hasDerivWithinAt_const _ _ (1 : ℝ)).congr_of_eventuallyEq hev
          (Real.smoothTransition.one_of_one_le harg)
      have hud : UniqueDiffWithinAt ℝ (Set.Ici (1 : ℝ)) ((y - y0_ctr X) / Ly_ctr X K0) := by
        rcases eq_or_lt_of_le harg with heq | hgt
        · rw [← heq]; exact uniqueDiffWithinAt_Ici 1
        · exact (isOpen_Ioi.uniqueDiffOn _ hgt).mono Set.Ioi_subset_Ici_self
      exact (h1.derivWithin hud).symm.trans (h2.derivWithin hud)
    rw [hzero]; simp
  -- Bounds on s y = 2 * pi * deriv Y y = 2 * pi * (-B''(y)) * Y(y)
  have hs_bounds : ∀ y ∈ J, 5 / 7 ≤ s y ∧ s y ≤ 5 / 3 := by
    intro y hy
    have hy_gt := hJ_gt y hy
    have hy_lt := hJ_lt y hy
    have hy_pos : 0 < y := lt_trans (mul_pos hpi hX_pos) hy_gt
    have hdY : deriv Y y = -(iteratedDeriv 2 (B_ctr X K0) y) * Y y := by
      have h1 : HasDerivAt (deriv (B_ctr X K0)) (iteratedDeriv 2 (B_ctr X K0) y) y := by
        have hsm : ContDiff ℝ 1 (deriv (B_ctr X K0)) :=
          (contDiff_succ_iff_deriv.mp (B_ctr_smooth hX_pos 2)).2.2
        have hd := (hsm.differentiable (by simp) y).hasDerivAt
        have heq : deriv (deriv (B_ctr X K0)) y = iteratedDeriv 2 (B_ctr X K0) y := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        rwa [heq] at hd
      have h2 : HasDerivAt Y (Y y * (-(iteratedDeriv 2 (B_ctr X K0) y))) y :=
        h1.neg.exp
      rw [h2.deriv]; ring
    have hB2 := iteratedDeriv_B_ctr_eq hX_pos (by linarith : 0 < K0) hlogX_pos hy_gt 2 le_rfl
    have hB2_simp : iteratedDeriv 2 (B_ctr X K0) y =
        -(1 / y) + 2 * Real.pi * (Ly_ctr X K0)⁻¹ ^ 2 *
          iteratedDeriv 2 Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0) := by
      rw [hB2]; simp; ring
    -- Bound exp factor in Y y
    have hexp_arg : |-(2 * Real.pi / Ly_ctr X K0) *
        deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)| ≤ 1 / 10000 := by
      rw [abs_mul, abs_neg, abs_of_pos (div_pos (by positivity) hLy_pos)]
      have h1 : |deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)| ≤ MPhi 1 := by
        rw [← iteratedDeriv_one]; exact iteratedDeriv_smoothTransition_le 1 _
      have h2 : 2 * Real.pi / Ly_ctr X K0 = K0 * Real.log X / X := by
        unfold Ly_ctr; field_simp
      rw [h2]
      calc (K0 * Real.log X / X) * |deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)|
          ≤ (K0 * Real.log X / X) * MPhi 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (K0 * Real.log X) * MPhi 1 / X := by ring
        _ ≤ 1 / 10000 := hsmall_1
    have hexp_lo : 9 / 10 ≤ Real.exp (-(2 * Real.pi / Ly_ctr X K0) *
        deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)) := by
      have h1 := (abs_le.mp hexp_arg).1
      have h2 := Real.add_one_le_exp (-(2 * Real.pi / Ly_ctr X K0) *
        deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0))
      linarith
    have hexp_hi : Real.exp (-(2 * Real.pi / Ly_ctr X K0) *
        deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)) ≤ 11 / 10 := by
      have h1 := (abs_le.mp hexp_arg).2
      have h2 := Real.exp_le_exp.mpr h1
      have h3 : Real.exp (1 / 10000 : ℝ) ≤ 11 / 10 := by
        have := Real.exp_bound (x := 1 / 10000) (n := 2) (by norm_num) (by norm_num)
        simp [Finset.sum_range_succ, Nat.factorial] at this
        rw [abs_le] at this; linarith
      linarith
    -- Bound perturbation in (-y * B''(y))
    have hpert : |y * (2 * Real.pi * (Ly_ctr X K0)⁻¹ ^ 2 *
        iteratedDeriv 2 Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0))| ≤ 1 / 100 := by
      rw [abs_mul, abs_mul, abs_of_pos hy_pos, abs_of_pos (by positivity : 0 < 2 * Real.pi * (Ly_ctr X K0)⁻¹ ^ 2)]
      have h1 : |iteratedDeriv 2 Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)| ≤ MPhi 2 :=
        iteratedDeriv_smoothTransition_le 2 _
      have h2 : 2 * Real.pi * (Ly_ctr X K0)⁻¹ ^ 2 = (K0 * Real.log X) ^ 2 / (2 * Real.pi * X ^ 2) := by
        unfold Ly_ctr; field_simp
      rw [h2, ← mul_assoc]
      calc y * ((K0 * Real.log X) ^ 2 / (2 * Real.pi * X ^ 2)) *
            |iteratedDeriv 2 Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)|
          ≤ (3 * Real.pi * X) * ((K0 * Real.log X) ^ 2 / (2 * Real.pi * X ^ 2)) * MPhi 2 := by
            have ha := mul_le_mul_of_nonneg_right (le_of_lt hy_lt)
              (by positivity : 0 ≤ (K0 * Real.log X) ^ 2 / (2 * Real.pi * X ^ 2))
            exact mul_le_mul ha h1 (abs_nonneg _) (by positivity)
        _ = (3 / 2) * ((K0 * Real.log X) ^ 2 * MPhi 2 / X) := by field_simp
        _ ≤ (3 / 2) * (1 / 10000) := mul_le_mul_of_nonneg_left hsmall_2 (by norm_num)
        _ ≤ 1 / 100 := by norm_num
    have hs_eq : s y = (1 - y * (2 * Real.pi * (Ly_ctr X K0)⁻¹ ^ 2 *
        iteratedDeriv 2 Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0))) *
        Real.exp (-(2 * Real.pi / Ly_ctr X K0) *
          deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)) := by
      dsimp only [s]
      rw [hdY, hB2_simp, hY_eq y hy]
      have hyne : y ≠ 0 := ne_of_gt hy_pos
      have hpine : Real.pi ≠ 0 := ne_of_gt hpi
      field_simp
      ring
    rw [hs_eq]
    have hp := abs_le.mp hpert
    constructor <;> nlinarith only [hp.1, hp.2, hexp_lo, hexp_hi]
  -- Higher derivative bounds on B_ctr
  have hB_deriv : ∀ j : ℕ, 2 ≤ j → ∀ y ∈ J,
      |iteratedDeriv j (B_ctr X K0) y| ≤ D0 j * X ^ ((1 : ℤ) - (j : ℤ)) :=
    fun j hj y hy => B_ctr_iteratedDeriv_bound hX_pos (by linarith) hlogX_pos (hJ_gt y hy) hj (hX1_spec X hX_X1 j hj)
  -- Endpoints Y(u) and Y(u + T)
  have hu_le_y0 : u_ctr X ≤ y0_ctr X := by
    have hu := (u_ctr_bounds hX_pos).2
    unfold y0_ctr; nlinarith
  have hy0L_le_uT : y0_ctr X + Ly_ctr X K0 ≤ u_ctr X + T_ctr X := by
    have huT := (u_add_T_ctr_bounds hX_pos).1
    unfold y0_ctr; linarith
  have hYu_eq : Y (u_ctr X) = u_ctr X / (2 * Real.pi) :=
    hY_left (u_ctr X) ⟨le_rfl, le_of_lt (by linarith [T_ctr_pos hX_pos])⟩ hu_le_y0
  have hYuT_eq : Y (u_ctr X + T_ctr X) = (u_ctr X + T_ctr X) / (2 * Real.pi) :=
    hY_right (u_ctr X + T_ctr X) ⟨le_of_lt (by linarith [T_ctr_pos hX_pos]), le_rfl⟩ hy0L_le_uT
  have hY_end : X / 2 ≤ Y (u_ctr X) ∧ Y (u_ctr X + T_ctr X) ≤ 2 * X := by
    rw [hYu_eq, hYuT_eq]
    have hu := (u_ctr_bounds hX_pos).1
    have huT := (u_add_T_ctr_bounds hX_pos).2
    constructor
    · rw [le_div_iff₀ (by positivity)]; nlinarith
    · rw [div_le_iff₀ (by positivity)]; nlinarith
  -- Core equivalence: 1/4 <= W y <-> X <= Y y <= (5/4)*X
  have hW_iff : ∀ y ∈ J, 1 / 4 ≤ W y ↔ X ≤ Y y ∧ Y y ≤ (1 + 1 / 4) * X := by
    intro y hy
    have hT_pos := T_ctr_pos hX_pos
    have ht_mem : (y - u_ctr X) / T_ctr X ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (sub_nonneg.mpr hy.1) (le_of_lt hT_pos)
      · rw [div_le_one hT_pos]; linarith [hy.2]
    dsimp only [W]
    rw [w0_ge_quarter_iff ht_mem]
    have h_iff_y : (t1 ≤ (y - u_ctr X) / T_ctr X ∧ (y - u_ctr X) / T_ctr X ≤ 1 - t1) ↔
        2 * Real.pi * X ≤ y ∧ y ≤ 2 * Real.pi * ((5 / 4 : ℝ) * X) := by
      rw [le_div_iff₀ hT_pos, div_le_iff₀ hT_pos]
      have h1 := u_ctr_add_t1_T (X := X)
      have h2 := u_ctr_add_one_sub_t1_T (X := X)
      constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
    rw [h_iff_y]
    by_cases hmid : y0_ctr X < y ∧ y < y0_ctr X + Ly_ctr X K0
    · -- Inside transition zone: both sides are True!
      have hlhs : 2 * Real.pi * X ≤ y ∧ y ≤ 2 * Real.pi * ((5 / 4 : ℝ) * X) := by
        unfold y0_ctr at hmid
        constructor <;> linarith [hmid.1, hmid.2, hLy_le]
      have hrhs : X ≤ Y y ∧ Y y ≤ (1 + 1 / 4) * X := by
        rw [hY_eq y hy]
        have hexp_arg : |-(2 * Real.pi / Ly_ctr X K0) *
            deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)| ≤ 1 / 10000 := by
          rw [abs_mul, abs_neg, abs_of_pos (div_pos (by positivity) hLy_pos)]
          have h1 : |deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)| ≤ MPhi 1 := by
            rw [← iteratedDeriv_one]; exact iteratedDeriv_smoothTransition_le 1 _
          have h2 : 2 * Real.pi / Ly_ctr X K0 = K0 * Real.log X / X := by
            unfold Ly_ctr; field_simp
          rw [h2]
          calc (K0 * Real.log X / X) * |deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)|
              ≤ (K0 * Real.log X / X) * MPhi 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (K0 * Real.log X) * MPhi 1 / X := by ring
            _ ≤ 1 / 10000 := hsmall_1
        have hexp_lo : 99 / 100 ≤ Real.exp (-(2 * Real.pi / Ly_ctr X K0) *
            deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)) := by
          have h1 := (abs_le.mp hexp_arg).1
          have h2 := Real.add_one_le_exp (-(2 * Real.pi / Ly_ctr X K0) *
            deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0))
          linarith
        have hexp_hi : Real.exp (-(2 * Real.pi / Ly_ctr X K0) *
            deriv Real.smoothTransition ((y - y0_ctr X) / Ly_ctr X K0)) ≤ 101 / 100 := by
          have h1 := (abs_le.mp hexp_arg).2
          have h2 := Real.exp_le_exp.mpr h1
          have h3 : Real.exp (1 / 10000 : ℝ) ≤ 101 / 100 := by
            have := Real.exp_bound (x := 1 / 10000) (n := 2) (by norm_num) (by norm_num)
            simp [Finset.sum_range_succ, Nat.factorial] at this
            rw [abs_le] at this; linarith
          linarith
        have hy_div_lo : (118 / 100 : ℝ) * X ≤ y / (2 * Real.pi) := by
          rw [le_div_iff₀ (by positivity)]; unfold y0_ctr at hmid; linarith [hmid.1]
        have hy_div_hi : y / (2 * Real.pi) ≤ (119 / 100 : ℝ) * X := by
          rw [div_le_iff₀ (by positivity)]; unfold y0_ctr at hmid; linarith [hmid.2, hLy_le]
        constructor <;> nlinarith only [hexp_lo, hexp_hi, hy_div_lo, hy_div_hi, hX_pos]
      exact ⟨fun _ => hrhs, fun _ => hlhs⟩
    · -- Outside transition zone: Y y = y / (2 * pi)
      have hY_simple : Y y = y / (2 * Real.pi) := by
        rw [not_and_or, not_lt, not_lt] at hmid
        rcases hmid with hle | hge
        · exact hY_left y hy hle
        · exact hY_right y hy hge
      rw [hY_simple, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
      constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  -- Existence of inverse τ
  have hY_sm : ContDiff ℝ 1 Y :=
    ((contDiff_succ_iff_deriv.mp (B_ctr_smooth (K0 := K0) hX_pos (1 + 1))).2.2.neg).exp
  have hY_strict : StrictMonoOn Y J := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hY_sm.continuous.continuousOn
    intro y hy
    rw [interior_Icc] at hy
    have h1 := (hs_bounds y ⟨le_of_lt hy.1, le_of_lt hy.2⟩).1
    dsimp only [s] at h1
    nlinarith only [h1, hpi]
  have hY_cont : ContinuousOn Y J := hY_sm.continuous.continuousOn
  have hsurj : Set.Icc (Y (u_ctr X)) (Y (u_ctr X + T_ctr X)) ⊆ Y '' J :=
    intermediate_value_Icc (le_of_lt (by linarith [T_ctr_pos hX_pos])) hY_cont
  have hex_τ : ∃ τ : ℝ → ℝ, (∀ x ∈ Set.Icc (Y (u_ctr X)) (Y (u_ctr X + T_ctr X)), τ x ∈ J ∧ Y (τ x) = x) := by
    refine ⟨fun x => if hx : x ∈ Set.Icc (Y (u_ctr X)) (Y (u_ctr X + T_ctr X))
      then Classical.choose (hsurj hx) else u_ctr X, ?_⟩
    intro x hx
    simp only [hx, ↓reduceDIte]
    exact Classical.choose_spec (hsurj hx)
  rcases hex_τ with ⟨τ, hτ⟩
  refine ⟨hlogX_pos, hLy_le, hs_bounds, hB_deriv, hY_end, hW_iff, hY_left, hY_right,
    ⟨τ, hτ, ?_, ?_⟩⟩
  · intro x hx hxle
    change x ∈ Set.Icc (Y (u_ctr X)) (Y (u_ctr X + T_ctr X)) at hx
    have h2pix_J : 2 * Real.pi * x ∈ J := by
      rw [hYu_eq, hYuT_eq] at hx
      constructor
      · have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hx.1; linarith
      · have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hx.2; linarith
    have h2pix_le : 2 * Real.pi * x ≤ y0_ctr X := by unfold y0_ctr; nlinarith
    have hYval : Y (2 * Real.pi * x) = x := by
      rw [hY_left (2 * Real.pi * x) h2pix_J h2pix_le]; field_simp
    exact hY_strict.injOn (hτ x hx).1 h2pix_J ((hτ x hx).2.trans hYval.symm)
  · intro x hx hxge
    change x ∈ Set.Icc (Y (u_ctr X)) (Y (u_ctr X + T_ctr X)) at hx
    have h2pix_J : 2 * Real.pi * x ∈ J := by
      rw [hYu_eq, hYuT_eq] at hx
      constructor
      · have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hx.1; linarith
      · have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hx.2; linarith
    have h2pix_ge : y0_ctr X + Ly_ctr X K0 ≤ 2 * Real.pi * x := by
      unfold y0_ctr Ly_ctr
      have h1 : 2 * Real.pi * (X / (K0 * Real.log X)) = 2 * Real.pi * X / (K0 * Real.log X) := by ring
      nlinarith
    have hYval : Y (2 * Real.pi * x) = x := by
      rw [hY_right (2 * Real.pi * x) h2pix_J h2pix_ge]; field_simp
    exact hY_strict.injOn (hτ x hx).1 h2pix_J ((hτ x hx).2.trans hYval.symm)

end Conjectures.Cuts.RefuteSI13V2
