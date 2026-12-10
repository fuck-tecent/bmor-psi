import Mathlib
import Main
import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift
import Conjectures.Goldbach.KcOmegaWindowPoisson.Common

namespace KcOmegaWindowPoissonHelpers

open Complex Real Filter Finset Topology ArithmeticFunction
open KcOmegaWindowPoisson
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Elementary Stirling upper bound and Poisson central-window lower bound -/

private lemma two_mul_le_log_add_sub_log_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * t ≤ Real.log (1 + t) - Real.log (1 - t) := by
  let g : ℝ → ℝ := fun s => Real.log (1 + s) - Real.log (1 - s) - 2 * s
  have hderiv : ∀ s : ℝ, 0 ≤ s → s < 1 → HasDerivAt g (2 * s ^ 2 / ((1 + s) * (1 - s))) s := fun s hs0 hs1 => by
    have h1 : HasDerivAt (fun u : ℝ => 1 + u) 1 s := (hasDerivAt_id s).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
    have hl1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + s)) s := h1.log (by linarith)
    have hl2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) ((-1) / (1 - s)) s := h2.log (by linarith)
    have hl3 : HasDerivAt (fun u : ℝ => 2 * u) 2 s := by simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    have hdg : HasDerivAt g (1 / (1 + s) - (-1) / (1 - s) - 2) s := (hl1.sub hl2).sub hl3
    have heq : 1 / (1 + s) - (-1) / (1 - s) - 2 = 2 * s ^ 2 / ((1 + s) * (1 - s)) := by
      field_simp [(by linarith : 1 + s ≠ 0), (by linarith : 1 - s ≠ 0)]; ring
    rwa [heq] at hdg
  have hg_mono : MonotoneOn g (Set.Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
    · intro s hs
      exact (hderiv s hs.1 (lt_of_le_of_lt hs.2 ht1)).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hderiv s hs.1.le (lt_trans hs.2 ht1)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs1 : s < 1 := lt_trans hs.2 ht1
      rw [(hderiv s hs.1.le hs1).deriv]
      have hden : 0 < (1 + s) * (1 - s) := mul_pos (by linarith [hs.1]) (by linarith)
      positivity
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 t := ⟨le_rfl, ht0⟩
  have ht_mem : t ∈ Set.Icc 0 t := ⟨ht0, le_rfl⟩
  have hle := hg_mono h0_mem ht_mem ht0
  dsimp only [g] at hle
  simp only [add_zero, sub_zero, Real.log_one, mul_zero] at hle
  linarith

private lemma stirling_upper {n : ℕ} (hn : 1 ≤ n) :
    (Nat.factorial n : ℝ) ≤ Real.exp 1 * Real.sqrt (n : ℝ) * ((n : ℝ) / Real.exp 1) ^ n := by
  let a : ℕ → ℝ := fun k => (Nat.factorial k : ℝ) / (Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k)
  have hden_pos : ∀ k : ℕ, 1 ≤ k → 0 < Real.sqrt (k : ℝ) * ((k : ℝ) / Real.exp 1) ^ k := fun k hk => by
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hsq : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    positivity
  have hdec : ∀ k : ℕ, 1 ≤ k → a (k + 1) ≤ a k := by
    intro k hk
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hk1R : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k + 1 by omega)
    have hk1_eq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have ht_pos : 0 ≤ (1 : ℝ) / (2 * (k : ℝ) + 1) := by positivity
    have ht_lt1 : (1 : ℝ) / (2 * (k : ℝ) + 1) < 1 := by
      rw [div_lt_one (by linarith)]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hlog_ineq := two_mul_le_log_add_sub_log_sub ht_pos ht_lt1
    have hfrac : (1 + (1 : ℝ) / (2 * (k : ℝ) + 1)) / (1 - (1 : ℝ) / (2 * (k : ℝ) + 1)) = ((k : ℝ) + 1) / (k : ℝ) := by
      have hne1 : 2 * (k : ℝ) + 1 ≠ 0 := by linarith
      have hne2 : 1 - (1 : ℝ) / (2 * (k : ℝ) + 1) ≠ 0 := by linarith
      field_simp [hne1, hkR.ne', hne2]
      ring
    have hlog_step : 1 ≤ ((k : ℝ) + 1 / 2) * Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
      have hl : Real.log (1 + (1 : ℝ) / (2 * (k : ℝ) + 1)) - Real.log (1 - (1 : ℝ) / (2 * (k : ℝ) + 1)) =
          Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
        rw [← Real.log_div (by linarith) (by linarith), hfrac]
      rw [hl] at hlog_ineq
      have hmul := mul_le_mul_of_nonneg_left hlog_ineq (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1 / 2)
      have heq : ((k : ℝ) + 1 / 2) * (2 * (1 / (2 * (k : ℝ) + 1))) = 1 := by
        field_simp [(by linarith : 2 * (k : ℝ) + 1 ≠ 0)]
      linarith
    have hexp_le : Real.exp 1 ≤ (((k : ℝ) + 1) / (k : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
      rw [Real.rpow_def_of_pos (by positivity), mul_comm]
      exact Real.exp_le_exp.mpr hlog_step
    have hrpow_eq : (((k : ℝ) + 1) / (k : ℝ)) ^ ((k : ℝ) + 1 / 2) =
        (((k : ℝ) + 1) / (k : ℝ)) ^ k * (Real.sqrt ((k : ℝ) + 1) / Real.sqrt (k : ℝ)) := by
      rw [Real.rpow_add (by positivity), Real.rpow_natCast, ← Real.sqrt_eq_rpow, Real.sqrt_div (by linarith)]
    rw [hrpow_eq] at hexp_le
    have hratio : a (k + 1) / a k =
        Real.exp 1 / ((((k : ℝ) + 1) / (k : ℝ)) ^ k * (Real.sqrt ((k : ℝ) + 1) / Real.sqrt (k : ℝ))) := by
      dsimp only [a]
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, hk1_eq]
      have hfac_ne : (Nat.factorial k : ℝ) ≠ 0 := by positivity
      have hsqk_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkR).ne'
      have hsqk1_ne : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
      have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
      have hk_ne : (k : ℝ) ≠ 0 := hkR.ne'
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by linarith
      rw [div_pow, div_pow, div_pow]
      field_simp [hfac_ne, hsqk_ne, hsqk1_ne, he_ne, hk_ne, hk1_ne]
    have hak_pos : 0 < a k := div_pos (by positivity) (hden_pos k hk)
    rw [← div_le_one hak_pos, hratio]
    exact (div_le_one (by have := Real.sqrt_pos.mpr hkR; have := Real.sqrt_pos.mpr (by linarith : (0 : ℝ) < (k : ℝ) + 1); positivity)).mpr hexp_le
  have hle_a1 : a n ≤ a 1 := by
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; exact le_rfl
      · exact (hdec m (by omega)).trans (ih (by omega))
  have ha1 : a 1 = Real.exp 1 := by
    dsimp only [a]; simp
  rw [ha1] at hle_a1
  exact ((div_le_iff₀ (hden_pos n hn)).mp hle_a1).trans_eq (by ring)

private lemma log_one_sub_ge {u : ℝ} (hu : |u| ≤ 1 / 2) :
    -u - u ^ 2 ≤ Real.log (1 - u) := by
  let h : ℝ → ℝ := fun s => Real.log (1 - s) + s + s ^ 2
  have h_deriv : ∀ s : ℝ, |s| ≤ 1 / 2 → HasDerivAt h (s * (1 - 2 * s) / (1 - s)) s := fun s hs => by
    have hs1 : 0 < 1 - s := by linarith [(abs_le.mp hs).2]
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub (1 : ℝ)
    have hl : HasDerivAt (fun x : ℝ => Real.log (1 - x)) ((-1) / (1 - s)) s := h1.log hs1.ne'
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    have hd : HasDerivAt h ((-1) / (1 - s) + 1 + 2 * s) s := (hl.add (hasDerivAt_id s)).add h2
    have heq : (-1) / (1 - s) + 1 + 2 * s = s * (1 - 2 * s) / (1 - s) := by
      field_simp [hs1.ne']; ring
    rwa [heq] at hd
  have hh0 : h 0 = 0 := by dsimp only [h]; simp
  have h_ge0 : 0 ≤ h u := by
    by_cases hu0 : 0 ≤ u
    · have hmono : MonotoneOn h (Set.Icc 0 u) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        · intro s hs
          have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2, (abs_le.mp hu).2]⟩
          exact (h_deriv s hs_abs).continuousAt.continuousWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2, (abs_le.mp hu).2]⟩
          exact (h_deriv s hs_abs).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2, (abs_le.mp hu).2]⟩
          rw [(h_deriv s hs_abs).deriv]
          have hs_le : s ≤ 1 / 2 := (abs_le.mp hs_abs).2
          exact div_nonneg (mul_nonneg hs.1.le (by linarith)) (by linarith)
      have := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
      linarith
    · have hu_neg : u ≤ 0 := le_of_not_ge hu0
      have hanti : AntitoneOn h (Set.Icc u 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc u 0)
        · intro s hs
          have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1, (abs_le.mp hu).1], by linarith [hs.2]⟩
          exact (h_deriv s hs_abs).continuousAt.continuousWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1, (abs_le.mp hu).1], by linarith [hs.2]⟩
          exact (h_deriv s hs_abs).differentiableAt.differentiableWithinAt
        · intro s hs
          rw [interior_Icc] at hs
          have hs_abs : |s| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hs.1, (abs_le.mp hu).1], by linarith [hs.2]⟩
          rw [(h_deriv s hs_abs).deriv]
          have hs_neg : s ≤ 0 := hs.2.le
          exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hs_neg (by linarith)) (by linarith)
      have := hanti ⟨le_rfl, hu_neg⟩ ⟨hu_neg, le_rfl⟩ hu_neg
      linarith
  dsimp only [h] at h_ge0
  linarith

lemma top_poisson_window_lower_bound {K : ℝ} (hK : 0 < K) {L2 : ℝ} {r' : ℕ}
    (hL2 : max 16 (16 * K ^ 2) ≤ L2)
    (hwin : |(r' : ℝ) - L2| ≤ K * Real.sqrt L2) :
    (Real.exp (-2 * K ^ 2) / (Real.exp 1 * Real.sqrt 2)) / Real.sqrt L2 ≤
      Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ) := by
  have hL16 : 16 ≤ L2 := (le_max_left _ _).trans hL2
  have hLK : 16 * K ^ 2 ≤ L2 := (le_max_right _ _).trans hL2
  have hLpos : 0 < L2 := by linarith
  have hsqL_pos : 0 < Real.sqrt L2 := Real.sqrt_pos.mpr hLpos
  have h4K : 4 * K ≤ Real.sqrt L2 := by
    rw [Real.le_sqrt (by positivity) hLpos.le]; nlinarith
  have hKL_le : K * Real.sqrt L2 ≤ L2 / 4 := by
    have h1 := mul_le_mul_of_nonneg_right h4K hsqL_pos.le
    rw [Real.mul_self_sqrt hLpos.le] at h1
    linarith
  have hr_lo : L2 / 2 ≤ (r' : ℝ) := by linarith [(abs_le.mp hwin).1]
  have hr_hi : (r' : ℝ) ≤ 2 * L2 := by linarith [(abs_le.mp hwin).2]
  have hr_pos : (0 : ℝ) < (r' : ℝ) := by linarith
  have hr1 : 1 ≤ r' := by
    have : (1 : ℝ) < (r' : ℝ) := by linarith
    exact_mod_cast this.le
  have hst := stirling_upper hr1
  have hsq_r : Real.sqrt (r' : ℝ) ≤ Real.sqrt 2 * Real.sqrt L2 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt hr_hi
  set t : ℝ := (r' : ℝ) - L2
  have hu_bd : |t / (r' : ℝ)| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos]
    linarith [hwin, hKL_le, hr_lo]
  have hlog_ge := log_one_sub_ge hu_bd
  have h1mu : 1 - t / (r' : ℝ) = L2 / (r' : ℝ) := by
    dsimp only [t]; field_simp [hr_pos.ne']; ring
  rw [h1mu] at hlog_ge
  have hexp_arg : -2 * K ^ 2 ≤ -L2 + (r' : ℝ) + (r' : ℝ) * Real.log (L2 / (r' : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hlog_ge hr_pos.le
    have hsimp : (r' : ℝ) * (-(t / (r' : ℝ)) - (t / (r' : ℝ)) ^ 2) = -t - t ^ 2 / (r' : ℝ) := by
      field_simp [hr_pos.ne']
    rw [hsimp] at hm
    have ht_sq : t ^ 2 ≤ K ^ 2 * L2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg t) hwin 2
      rw [sq_abs, mul_pow, Real.sq_sqrt hLpos.le] at h1
      exact h1
    have hdiv_le : t ^ 2 / (r' : ℝ) ≤ 2 * K ^ 2 := by
      rw [div_le_iff₀ hr_pos]
      have h1 : K ^ 2 * L2 ≤ 2 * K ^ 2 * (r' : ℝ) := by nlinarith [sq_nonneg K]
      linarith
    have hre : -L2 + (r' : ℝ) = t := by dsimp only [t]; ring
    linarith
  have hpow_ratio : Real.exp (-2 * K ^ 2) ≤ Real.exp (-L2) * L2 ^ r' / (((r' : ℝ) / Real.exp 1) ^ r') := by
    have hLHS : Real.exp (-L2) * L2 ^ r' / (((r' : ℝ) / Real.exp 1) ^ r') =
        Real.exp (-L2 + (r' : ℝ) + (r' : ℝ) * Real.log (L2 / (r' : ℝ))) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log (div_pos hLpos hr_pos),
        div_pow, div_pow, ← Real.exp_nat_mul, mul_one]
      have he_ne : Real.exp 1 ^ r' ≠ 0 := pow_ne_zero r' (Real.exp_pos 1).ne'
      field_simp [pow_ne_zero r' hr_pos.ne', he_ne]
    rw [hLHS]
    exact Real.exp_le_exp.mpr hexp_arg
  have hden_pos : 0 < Real.exp 1 * Real.sqrt (r' : ℝ) * ((r' : ℝ) / Real.exp 1) ^ r' := by
    have := Real.exp_pos 1; have := Real.sqrt_pos.mpr hr_pos; positivity
  calc (Real.exp (-2 * K ^ 2) / (Real.exp 1 * Real.sqrt 2)) / Real.sqrt L2
      = Real.exp (-2 * K ^ 2) / (Real.exp 1 * (Real.sqrt 2 * Real.sqrt L2)) := by ring
    _ ≤ Real.exp (-2 * K ^ 2) / (Real.exp 1 * Real.sqrt (r' : ℝ)) := by
        refine div_le_div_of_nonneg_left (Real.exp_pos _).le (by have := Real.exp_pos 1; have := Real.sqrt_pos.mpr hr_pos; positivity) ?_
        exact mul_le_mul_of_nonneg_left hsq_r (Real.exp_pos 1).le
    _ ≤ (Real.exp (-L2) * L2 ^ r' / (((r' : ℝ) / Real.exp 1) ^ r')) / (Real.exp 1 * Real.sqrt (r' : ℝ)) :=
        div_le_div_of_nonneg_right hpow_ratio (by have := Real.exp_pos 1; have := Real.sqrt_pos.mpr hr_pos; positivity)
    _ = Real.exp (-L2) * L2 ^ r' / (Real.exp 1 * Real.sqrt (r' : ℝ) * ((r' : ℝ) / Real.exp 1) ^ r') := by
        rw [div_div, mul_comm (((r' : ℝ) / Real.exp 1) ^ r')]
    _ ≤ Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hst

/-! ### 2. Discrete Fourier extraction and elementary arithmetic bounds -/

private lemma two_pow_cardFactors_le {n : ℕ} (hn : 1 ≤ n) :
    2 ^ ArithmeticFunction.cardFactors n ≤ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn1 : n = 1
    · subst hn1; simp
    · obtain ⟨p, hp, m, rfl⟩ := Nat.exists_prime_and_dvd hn1
      have hm1 : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        omega
      have hmlt : m < p * m := by nlinarith [hp.two_le]
      rw [ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega),
        ArithmeticFunction.cardFactors_apply_prime hp, pow_add, pow_one]
      exact Nat.mul_le_mul hp.two_le (ih m hmlt hm1)

private lemma cardFactors_le_log_div_log_two {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.cardFactors n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have h2 : ((2 ^ ArithmeticFunction.cardFactors n : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast two_pow_cardFactors_le hn
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ ArithmeticFunction.cardFactors n : ℕ) : ℝ)) h2
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog
  exact (le_div_iff₀ hlog2).mpr hlog

private def fourierRoot (M r : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (M : ℂ))

private lemma norm_fourierRoot (M r : ℕ) : ‖fourierRoot M r‖ = 1 := by
  unfold fourierRoot
  have harg : (2 * (Real.pi : ℂ) * Complex.I * (r : ℂ) / (M : ℂ)) =
      (((2 * Real.pi * (r : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma fourier_cardFactors_indicator {M j n : ℕ} (hM : 0 < M)
    (hj : j < M) (hn : ArithmeticFunction.cardFactors n < M) :
    ((M : ℂ)⁻¹ *
      ∑ r ∈ Finset.range M,
        (fourierRoot M r)⁻¹ ^ j * (fourierRoot M r) ^ ArithmeticFunction.cardFactors n) =
      if ArithmeticFunction.cardFactors n = j then 1 else 0 := by
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  set a := ArithmeticFunction.cardFactors n
  let ζ : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) - (j : ℂ)) / (M : ℂ))
  have hterm : ∀ r : ℕ, (fourierRoot M r)⁻¹ ^ j * (fourierRoot M r) ^ a = ζ ^ r := fun r => by
    unfold fourierRoot; dsimp only [ζ]
    rw [← Complex.exp_neg, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; ring
  simp_rw [hterm]
  by_cases hab : a = j
  · subst hab
    have hζ1 : ζ = 1 := by dsimp only [ζ]; simp
    simp [hζ1, inv_mul_cancel₀ hM_ne]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hab)]
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
      have hmul : ((a : ℂ) - (j : ℂ)) = (k : ℂ) * (M : ℂ) := by
        apply mul_right_cancel₀ h2piI
        have h' := congrArg (· * (M : ℂ)) hk
        have hL : (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) - (j : ℂ)) / (M : ℂ)) * (M : ℂ) =
            ((a : ℂ) - (j : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by field_simp [hM_ne]
        rw [hL] at h'; rw [h']; ring
      have hint : (a : ℤ) - (j : ℤ) = k * (M : ℤ) := by exact_mod_cast hmul
      have hk0 : k ≠ 0 := by intro hk0; subst hk0; simp at hint; omega
      have hk1 : 1 ≤ |k| := Int.one_le_abs hk0
      have hge : (M : ℤ) ≤ |k * (M : ℤ)| := by
        rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (M : ℤ) by omega)]
        nlinarith
      rw [← hint] at hge
      have hlt : |(a : ℤ) - (j : ℤ)| < (M : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
      linarith
    have hζM : ζ ^ M = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hexp : (M : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * ((a : ℂ) - (j : ℂ)) / (M : ℂ)) =
          (((a : ℤ) - (j : ℤ) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        push_cast; field_simp [hM_ne]
      rw [hexp]; exact Complex.exp_int_mul_two_pi_mul_I ((a : ℤ) - (j : ℤ))
    rw [geom_sum_eq hζ_ne, hζM, sub_self, zero_div, mul_zero]

private lemma prod_le_prod_nonneg_top {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    refine mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

lemma rho_le_two_mul_sqrt {m : ℕ} (hm : 1 ≤ m) : rho m ≤ 2 * Real.sqrt (m : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  unfold rho
  have hprod_le :
      (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)) ≤
      ∏ p ∈ m.primeFactors.filter (fun p => 2 < p),
        (if p = 3 then (2 : ℝ) else 1) * Real.sqrt (p : ℝ) := by
    refine prod_le_prod_nonneg_top (fun p hp => ?_) (fun p hp => ?_)
    · have hgt : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
      exact div_nonneg (by linarith) (by linarith)
    · have hp_mem := Finset.mem_filter.mp hp
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp_mem.1
      have hgt : 2 < p := hp_mem.2
      by_cases hp3 : p = 3
      · subst hp3; rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]; norm_num
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hp3), one_mul]
        have hp5 : 5 ≤ p := by
          have hne4 : p ≠ 4 := fun h => by subst h; norm_num at hpr
          omega
        have hp5R : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
        have hle2 : ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
        exact hle2.trans ((by norm_num : (2 : ℝ) = Real.sqrt 4).trans_le (Real.sqrt_le_sqrt (by linarith)))
  have h3le : (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), if p = 3 then (2 : ℝ) else 1) ≤ 2 := by
    by_cases h3 : 3 ∈ m.primeFactors.filter (fun p => 2 < p)
    · rw [Finset.prod_eq_single 3]
      · simp
      · intro p _ hp3; simp [hp3]
      · intro hnot; exact False.elim (hnot h3)
    · have h1 : (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), if p = 3 then (2 : ℝ) else 1) = 1 :=
        Finset.prod_eq_one fun p hp => by have hne : p ≠ 3 := fun heq => h3 (heq ▸ hp); simp [hne]
      linarith
  have hsq_le : (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), Real.sqrt (p : ℝ)) ≤ Real.sqrt (m : ℝ) := by
    have hle_nat : (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), p) ≤ m :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hm0)
        (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)) (Nat.prod_primeFactors_dvd m))
    have hprod_sq : (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), Real.sqrt (p : ℝ)) =
        Real.sqrt ((∏ p ∈ m.primeFactors.filter (fun p => 2 < p), p : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      induction (m.primeFactors.filter (fun p => 2 < p)) using Finset.induction_on with
      | empty => simp
      | insert p s hp ih => rw [Finset.prod_insert hp, Finset.prod_insert hp, Real.sqrt_mul (Nat.cast_nonneg p), ih]
    rw [hprod_sq]; exact Real.sqrt_le_sqrt (by exact_mod_cast hle_nat)
  calc _ ≤ (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), if p = 3 then (2 : ℝ) else 1) *
            (∏ p ∈ m.primeFactors.filter (fun p => 2 < p), Real.sqrt (p : ℝ)) :=
          hprod_le.trans_eq Finset.prod_mul_distrib
    _ ≤ 2 * Real.sqrt (m : ℝ) :=
          mul_le_mul h3le hsq_le (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _) (by norm_num)

private lemma sum_vonMangoldt_sub_primes_le {S : Finset ℕ} {N : ℕ} (hN : 2 ≤ N)
    (hS : ∀ n ∈ S, n ≤ N) :
    (∑ n ∈ S, if Nat.Prime n then 0 else ArithmeticFunction.vonMangoldt n) ≤
      ((Nat.sqrt N + 1 : ℕ) : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.log (N : ℝ) := by
  let T := S.filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n)
  have hsum_eq : (∑ n ∈ S, if Nat.Prime n then 0 else ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ T, ArithmeticFunction.vonMangoldt n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hp : Nat.Prime n
    · simp [hp]
    · by_cases hpp : IsPrimePow n
      · simp [hp, hpp]
      · simp [hp, hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff]
  rw [hsum_eq]
  have hcard : T.card ≤ (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by
    let B := (Finset.range (Nat.sqrt N + 1)) ×ˢ (Finset.range (Nat.log 2 N + 1))
    have hsub : T ⊆ B.image (fun pe => pe.1 ^ pe.2) := fun n hn => by
      have hn' := Finset.mem_filter.mp hn
      have hnN := hS n hn'.1
      obtain ⟨p, e, hp_nat, he0, rfl⟩ := (isPrimePow_nat_iff n).mp hn'.2.2
      have he2 : 2 ≤ e := by
        by_contra hlt; have he1 : e = 1 := by omega
        subst he1; simp at hn'; exact hn'.2.1 hp_nat
      have hp_le : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr (by
        have h1 : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp_nat.pos he2
        rw [sq] at h1; exact h1.trans hnN)
      have he_le : e ≤ Nat.log 2 N :=
        Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left hp_nat.two_le e).trans hnN)
      exact Finset.mem_image.mpr ⟨(p, e),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, rfl⟩
    calc T.card ≤ (B.image (fun pe => pe.1 ^ pe.2)).card := Finset.card_le_card hsub
      _ ≤ B.card := Finset.card_image_le
      _ = (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by dsimp only [B]; rw [Finset.card_product, Finset.card_range, Finset.card_range]
  calc ∑ n ∈ T, ArithmeticFunction.vonMangoldt n
      ≤ ∑ _n ∈ T, Real.log (N : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnn : 1 ≤ n := by
          obtain ⟨p, e, hp_nat, _, rfl⟩ := (isPrimePow_nat_iff n).mp (Finset.mem_filter.mp hn).2.2
          exact Nat.one_le_pow e p hp_nat.pos
        exact ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hnn) (by exact_mod_cast hS n (Finset.mem_filter.mp hn).1))
    _ = (T.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((Nat.sqrt N + 1) * (Nat.log 2 N + 1) : ℕ) : ℝ) * Real.log (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega)))
    _ = ((Nat.sqrt N + 1 : ℕ) : ℝ) * ((Nat.log 2 N + 1 : ℕ) : ℝ) * Real.log (N : ℝ) := by push_cast; ring

/-! ### 3. GRH Prime Number Theorem `pi x = (1 + o(1)) * x / log x` -/

lemma grh_pi_asymp {ε : ℝ} (hε : 0 < ε) :
    ∃ X0 : ℕ, 16 ≤ X0 ∧ ∀ x : ℕ, X0 ≤ x →
      |(pi x : ℝ) - (x : ℝ) / Real.log (x : ℝ)| ≤ ε * ((x : ℝ) / Real.log (x : ℝ)) := by
  let ε₁ : ℝ := min ε 1
  have hε₁_pos : 0 < ε₁ := by dsimp only [ε₁]; positivity
  have hε₁_le1 : ε₁ ≤ 1 := min_le_right _ _
  have hε₁_le : ε₁ ≤ ε := min_le_left _ _
  have hq7f : GoldbachQuasiRh.q7f (1 / 2 : ℝ) := fun Q _ χ z _ h0 h1 hz =>
    (LFunction_eq_zero_re Q χ z h0 h1 hz).le
  obtain ⟨Cap, hCap, hqbb⟩ :=
    GoldbachQuasiRh.qbb (by norm_num : (1 / 2 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hq7f
  have hPsiLt : GoldbachQuasiRh.q11 (1 / 2 : ℝ) < 1 := GoldbachQuasiRh.qbn (by norm_num)
  have hlim_grh : Filter.Tendsto
      (fun x : ℕ => Cap * (x : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ) - 1) * (Real.log (2 * (x : ℝ))) ^ 2)
      Filter.atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by linarith : (0 : ℝ) < 1 - GoldbachQuasiRh.q11 (1 / 2 : ℝ))).tendsto_div_nhds_zero
    have h2 := (h1.const_mul (4 * Cap)).comp tendsto_natCast_atTop_atTop
    rw [mul_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [Filter.eventually_ge_atTop 16] with x hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
    have hL2 : Real.log (2 * (x : ℝ)) ≤ 2 * Real.log (x : ℝ) := by
      rw [Real.log_mul (by norm_num) hxpos.ne']
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast (show 2 ≤ x by omega) : (2 : ℝ) ≤ (x : ℝ))]
    have hL2_nn : 0 ≤ Real.log (2 * (x : ℝ)) := Real.log_nonneg (by linarith [show (16 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx])
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp only [Function.comp_apply]
    have hrpow : (x : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ) - 1) =
        1 / (x : ℝ) ^ (1 - GoldbachQuasiRh.q11 (1 / 2 : ℝ)) := by
      rw [show GoldbachQuasiRh.q11 (1 / 2 : ℝ) - 1 = -(1 - GoldbachQuasiRh.q11 (1 / 2 : ℝ)) by ring,
        Real.rpow_neg hxpos.le, ← one_div]
    rw [hrpow, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hsq := pow_le_pow_left₀ hL2_nn hL2 2
    have hmul : Cap * (1 / (x : ℝ) ^ (1 - GoldbachQuasiRh.q11 (1 / 2 : ℝ))) * (Real.log (2 * (x : ℝ))) ^ 2 ≤
        Cap * (1 / (x : ℝ) ^ (1 - GoldbachQuasiRh.q11 (1 / 2 : ℝ))) * (2 * Real.log (x : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    exact hmul.trans_eq (by ring)
  have hlim_pp : Filter.Tendsto
      (fun x : ℕ => (Real.sqrt (x : ℝ) + 1) * (3 * Real.log (x : ℝ) + 1) * Real.log (x : ℝ) / (x : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h2 := (h1.const_mul 8).comp tendsto_natCast_atTop_atTop
    rw [mul_zero] at h2
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [Filter.eventually_ge_atTop 16] with x hx
    have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
    have hL1 : 1 ≤ Real.log (x : ℝ) := by
      have : Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
      rw [← Real.log_exp 1]
      exact (Real.log_lt_log (Real.exp_pos 1) (this.trans_le (by exact_mod_cast hx))).le
    have hsq1 : Real.sqrt (x : ℝ) + 1 ≤ 2 * (x : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
      linarith
    have hsq_x : (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) = (x : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp only [Function.comp_apply]
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hnum : (Real.sqrt (x : ℝ) + 1) * (3 * Real.log (x : ℝ) + 1) * Real.log (x : ℝ) ≤
        8 * (x : ℝ) ^ (1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ 2 := by
      have h3L : 3 * Real.log (x : ℝ) + 1 ≤ 4 * Real.log (x : ℝ) := by linarith
      have hm := mul_le_mul hsq1 h3L (by positivity) (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ Real.log (x : ℝ))
      linarith [show (2 * (x : ℝ) ^ (1 / 2 : ℝ)) * (4 * Real.log (x : ℝ)) * Real.log (x : ℝ) =
        8 * (x : ℝ) ^ (1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ 2 by ring]
    calc _ ≤ 8 * (x : ℝ) ^ (1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ 2 / (x : ℝ) :=
          div_le_div_of_nonneg_right hnum hxpos.le
      _ = 8 * ((Real.log (x : ℝ)) ^ 2 / (x : ℝ) ^ (1 / 2 : ℝ)) := by
          have hne : (x : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hxpos _).ne'
          rw [div_eq_iff hxpos.ne']
          calc 8 * (x : ℝ) ^ (1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ 2
              = 8 * ((Real.log (x : ℝ)) ^ 2 / (x : ℝ) ^ (1 / 2 : ℝ)) * ((x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ)) := by
                  field_simp [hne]
            _ = 8 * ((Real.log (x : ℝ)) ^ 2 / (x : ℝ) ^ (1 / 2 : ℝ)) * (x : ℝ) := by rw [hsq_x]
  have hlim_log6 : Filter.Tendsto (fun x : ℕ => (Real.log (x : ℝ)) ^ 6 / (x : ℝ) ^ (1 / 2 : ℝ))
      Filter.atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (6 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    refine (h.comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with x _
    dsimp only [Function.comp_apply]
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlim_ll : Filter.Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ))
      Filter.atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    refine ((h.comp Real.tendsto_log_atTop).comp tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 16] with x _
    dsimp only [Function.comp_apply]; rw [Real.rpow_one, Real.rpow_one]
  have hev1 := hlim_grh.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε₁ / 4))
  have hev2 := hlim_pp.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε₁ / 4))
  have hev3 := hlim_log6.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hev4 := hlim_ll.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε₁ / 160))
  have hev5 := Filter.eventually_ge_atTop (max (Nat.ceil (Real.exp (max (Real.exp 4) ((10 / ε₁) ^ (1 / 5 : ℝ)))) + 1) 100)
  obtain ⟨X0, hX0⟩ := Filter.eventually_atTop.mp (hev1.and (hev2.and (hev3.and (hev4.and hev5))))
  refine ⟨max 16 X0, le_max_left _ _, fun x hx => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hX0 x ((le_max_right 16 X0).trans hx)
  have hx16 : 16 ≤ x := (le_max_left 16 X0).trans hx
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hL_ge : max (Real.exp 4) ((10 / ε₁) ^ (1 / 5 : ℝ)) ≤ Real.log (x : ℝ) := by
    have hle : Real.exp (max (Real.exp 4) ((10 / ε₁) ^ (1 / 5 : ℝ))) ≤ (x : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_succ_le ((le_max_left _ _).trans h5))
    have hl := Real.log_le_log (Real.exp_pos _) hle
    rwa [Real.log_exp] at hl
  have hL2_ge4 : 4 ≤ Real.log (Real.log (x : ℝ)) := by
    have hl := Real.log_le_log (Real.exp_pos 4) ((le_max_left _ _).trans hL_ge)
    rwa [Real.log_exp] at hl
  have hLpos : 0 < Real.log (x : ℝ) := by
    have : Real.exp 4 ≤ Real.log (x : ℝ) := (le_max_left _ _).trans hL_ge
    linarith [Real.exp_pos 4]
  have hL1 : 1 ≤ Real.log (x : ℝ) := by
    have : Real.exp 4 ≤ Real.log (x : ℝ) := (le_max_left _ _).trans hL_ge
    have : (1 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    linarith
  have hL5_ge : 10 / ε₁ ≤ (Real.log (x : ℝ)) ^ 5 := by
    have hr := Real.rpow_le_rpow (by positivity) ((le_max_right _ _).trans hL_ge) (by norm_num : (0 : ℝ) ≤ 5)
    rw [← Real.rpow_mul (by positivity), show (1 / 5 : ℝ) * 5 = 1 by norm_num, Real.rpow_one,
      show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hr
    exact hr
  -- Chebyshev `psi(x) - x` from `qbb` with `q = 1, a = 1`
  have hpsi : |(∑ k ∈ Finset.range (x + 1), ArithmeticFunction.vonMangoldt k) - (x : ℝ)| ≤ (ε₁ / 4) * (x : ℝ) := by
    have hraw := hqbb 1 1 x (by norm_num) (Nat.coprime_one_left 1) (by omega)
    simp only [Nat.mod_one, Finset.filter_true, Nat.totient_one, Nat.cast_one, div_one, mul_one] at hraw
    have hmul : Cap * (x : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ)) * (Real.log (2 * (x : ℝ))) ^ 2 =
        (Cap * (x : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ) - 1) * (Real.log (2 * (x : ℝ))) ^ 2) * (x : ℝ) := by
      have hxpow : (x : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ)) =
          (x : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ) - 1) * (x : ℝ) := by
        rw [show (x : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ) - 1) * (x : ℝ) =
            (x : ℝ) ^ (GoldbachQuasiRh.q11 (1 / 2 : ℝ) - 1) * (x : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_add hxpos]
        congr 1; ring
      conv_lhs => rw [hxpow]
      ring
    rw [hmul] at hraw
    exact hraw.trans (mul_le_mul_of_nonneg_right h1.le hxpos.le)
  -- Prime powers `theta(x) - psi(x)`
  set θx : ℝ := ∑ p ∈ (Finset.range (x + 1)).filter Nat.Prime, Real.log (p : ℝ)
  have htheta_diff : |θx - ∑ k ∈ Finset.range (x + 1), ArithmeticFunction.vonMangoldt k| ≤ (ε₁ / 4) * (x : ℝ) := by
    have hθ_eq : θx = ∑ k ∈ Finset.range (x + 1), if Nat.Prime k then ArithmeticFunction.vonMangoldt k else 0 := by
      dsimp only [θx]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hp : Nat.Prime k
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hp), ite_eq_left_of_eq_true _ _ (eq_true hp),
          ArithmeticFunction.vonMangoldt_apply_prime hp]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hp), ite_eq_right_of_eq_false _ _ (eq_false hp)]
    have hsub : (∑ k ∈ Finset.range (x + 1), ArithmeticFunction.vonMangoldt k) - θx =
        ∑ k ∈ Finset.range (x + 1), if Nat.Prime k then 0 else ArithmeticFunction.vonMangoldt k := by
      rw [hθ_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
    have hnn : 0 ≤ ∑ k ∈ Finset.range (x + 1), if Nat.Prime k then 0 else ArithmeticFunction.vonMangoldt k :=
      Finset.sum_nonneg fun k _ => by split_ifs; exact le_rfl; exact ArithmeticFunction.vonMangoldt_nonneg
    rw [abs_sub_comm, hsub, abs_of_nonneg hnn]
    have hstep := sum_vonMangoldt_sub_primes_le (S := Finset.range (x + 1)) (N := x) (by omega)
      (fun n hn => Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))
    have hsq_le : ((Nat.sqrt x + 1 : ℕ) : ℝ) ≤ Real.sqrt (x : ℝ) + 1 := by
      push_cast
      have : (Nat.sqrt x : ℝ) ≤ Real.sqrt (x : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hxpos.le, sq]; exact_mod_cast Nat.sqrt_le x
      linarith
    have hlog2_le : ((Nat.log 2 x + 1 : ℕ) : ℝ) ≤ 3 * Real.log (x : ℝ) + 1 := by
      push_cast
      have h1' : (2 : ℝ) ^ (Nat.log 2 x) ≤ (x : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h2' := Real.log_le_log (by positivity) h1'
      rw [Real.log_pow] at h2'
      have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 x)]
    have hmul : ((Nat.sqrt x + 1 : ℕ) : ℝ) * ((Nat.log 2 x + 1 : ℕ) : ℝ) * Real.log (x : ℝ) ≤
        (Real.sqrt (x : ℝ) + 1) * (3 * Real.log (x : ℝ) + 1) * Real.log (x : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hsq_le hlog2_le (by positivity) (by positivity)) hLpos.le
    exact hstep.trans (hmul.trans ((div_le_iff₀ hxpos).mp h2.le))
  have hθ_close : |θx - (x : ℝ)| ≤ (ε₁ / 2) * (x : ℝ) := by
    have htri := abs_add_le (θx - ∑ k ∈ Finset.range (x + 1), ArithmeticFunction.vonMangoldt k)
      ((∑ k ∈ Finset.range (x + 1), ArithmeticFunction.vonMangoldt k) - (x : ℝ))
    rw [sub_add_sub_cancel] at htri; linarith
  have hθ_le : θx ≤ 2 * (x : ℝ) := by nlinarith [(abs_le.mp hθ_close).2]
  -- Convert `θx` to `(pi x : ℝ) * log x` via `x_lo = floor (x / log^6 x)`
  let x_lo : ℕ := Nat.floor ((x : ℝ) / (Real.log (x : ℝ)) ^ 6)
  have hx_lo_le_real : (x_lo : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 6 := Nat.floor_le (by positivity)
  have hl6_bd : (Real.log (x : ℝ)) ^ 6 ≤ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) :=
    (div_le_iff₀ (Real.rpow_pos_of_pos hxpos _)).mp h3.le
  have hx_lo_ge_sq : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x_lo : ℝ) := by
    have hsq_t : (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
    have hdiv_ge : 2 * (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 6 := by
      rw [le_div_iff₀ (by positivity)]; conv_rhs => rw [hsq_t]
      nlinarith [Real.rpow_nonneg hxpos.le (1 / 2 : ℝ)]
    have hfl := Nat.lt_floor_add_one ((x : ℝ) / (Real.log (x : ℝ)) ^ 6)
    have h1' : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
    dsimp only [x_lo]; linarith
  have hx_lo_pos : 0 < x_lo := by
    have : (1 : ℝ) ≤ (x_lo : ℝ) := (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)).trans hx_lo_ge_sq
    exact_mod_cast (show (0 : ℝ) < (x_lo : ℝ) by linarith)
  have hx_lo_le_x : x_lo ≤ x := by
    exact_mod_cast hx_lo_le_real.trans (div_le_self hxpos.le (one_le_pow₀ hL1))
  have hlog_xlo_ge : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ Real.log (x_lo : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hx_lo_ge_sq
    rwa [Real.log_rpow hxpos] at h
  have hlog_xlo_le : Real.log (x_lo : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by exact_mod_cast hx_lo_pos) (by exact_mod_cast hx_lo_le_x)
  have hlog_diff_le : Real.log (x : ℝ) - Real.log (x_lo : ℝ) ≤ 7 * Real.log (Real.log (x : ℝ)) := by
    have hhalf : (x : ℝ) / (2 * (Real.log (x : ℝ)) ^ 6) ≤ (x_lo : ℝ) := by
      have h1' : (1 : ℝ) ≤ (x : ℝ) / (2 * (Real.log (x : ℝ)) ^ 6) := by
        rw [one_le_div (by positivity)]
        have hx1 : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ x by omega) : (1 : ℝ) ≤ (x : ℝ)) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at this
        linarith
      have hfl := Nat.lt_floor_add_one ((x : ℝ) / (Real.log (x : ℝ)) ^ 6)
      have heq : (x : ℝ) / (Real.log (x : ℝ)) ^ 6 = 2 * ((x : ℝ) / (2 * (Real.log (x : ℝ)) ^ 6)) := by ring
      dsimp only [x_lo]; linarith
    have hl := Real.log_le_log (by positivity) hhalf
    rw [Real.log_div hxpos.ne' (by positivity), Real.log_mul (by norm_num) (pow_ne_zero 6 hLpos.ne'), Real.log_pow] at hl
    have hl2 : Real.log 2 ≤ Real.log (Real.log (x : ℝ)) := by linarith [Real.log_two_lt_d9]
    push_cast at hl; linarith
  have hθ_le_piL : θx ≤ (KcOmegaWindowPoisson.pi x : ℝ) * Real.log (x : ℝ) := by
    unfold KcOmegaWindowPoisson.pi
    calc θx ≤ ∑ _p ∈ (Finset.range (x + 1)).filter Nat.Prime, Real.log (x : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' := Finset.mem_filter.mp hp
          exact Real.log_le_log (by exact_mod_cast hp'.2.pos) (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1))
      _ = (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) * Real.log (x : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hpiL_sub_θ : (KcOmegaWindowPoisson.pi x : ℝ) * Real.log (x : ℝ) - θx ≤
      (x_lo : ℝ) * Real.log (x : ℝ) + (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) * (KcOmegaWindowPoisson.pi x : ℝ) := by
    unfold KcOmegaWindowPoisson.pi; dsimp only [θx]
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    have hu : Finset.range (x + 1) = Finset.range (x_lo + 1) ∪ Finset.Ioc x_lo x := by
      ext p; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range (x_lo + 1)) (Finset.Ioc x_lo x) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
    have hpart1 : (∑ p ∈ (Finset.range (x_lo + 1)).filter Nat.Prime, (Real.log (x : ℝ) - Real.log (p : ℝ))) ≤
        (x_lo : ℝ) * Real.log (x : ℝ) := by
      have hsub : (Finset.range (x_lo + 1)).filter Nat.Prime ⊆ Finset.Icc 1 x_lo := fun p hp => by
        have hp' := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨hp'.2.one_le, Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1)⟩
      calc _ ≤ ∑ _p ∈ (Finset.range (x_lo + 1)).filter Nat.Prime, Real.log (x : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp1 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
            linarith
        _ = (((Finset.range (x_lo + 1)).filter Nat.Prime).card : ℝ) * Real.log (x : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (x_lo : ℝ) * Real.log (x : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hsub).trans (by simp : (Finset.Icc 1 x_lo).card ≤ x_lo)) hLpos.le
    have hpart2 : (∑ p ∈ (Finset.Ioc x_lo x).filter Nat.Prime, (Real.log (x : ℝ) - Real.log (p : ℝ))) ≤
        (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) * (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) := by
      calc _ ≤ ∑ _p ∈ (Finset.Ioc x_lo x).filter Nat.Prime, (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
            linarith [Real.log_le_log (by exact_mod_cast hx_lo_pos) (by exact_mod_cast hpI.1.le : (x_lo : ℝ) ≤ (p : ℝ))]
        _ = (((Finset.Ioc x_lo x).filter Nat.Prime).card : ℝ) * (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((Finset.range (x + 1)).filter Nat.Prime).card : ℝ) * (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith)
            exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter Nat.Prime fun p hp =>
              Finset.mem_range.mpr (by have := (Finset.mem_Ioc.mp hp).2; omega))
        _ = (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) * _ := by ring
    conv_lhs => rw [hu, Finset.filter_union,
      Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    linarith only [hpart1, hpart2]
  have hxlo_L : (x_lo : ℝ) * Real.log (x : ℝ) ≤ (ε₁ / 10) * (x : ℝ) := by
    have h1' : (x_lo : ℝ) * Real.log (x : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 5 := by
      have hm := mul_le_mul_of_nonneg_right hx_lo_le_real hLpos.le
      exact hm.trans_eq (by field_simp [hLpos.ne'])
    have h2' : (x : ℝ) / (Real.log (x : ℝ)) ^ 5 ≤ (ε₁ / 10) * (x : ℝ) := by
      rw [div_le_iff₀ (pow_pos hLpos 5)]
      have h3' := (div_le_iff₀ hε₁_pos).mp hL5_ge
      nlinarith
    exact h1'.trans h2'
  have hpi_upper : (pi x : ℝ) ≤ (2 / Real.log (x : ℝ)) * (θx + (x_lo : ℝ) * Real.log (x : ℝ)) := by
    have hlow : (pi x : ℝ) * Real.log (x_lo : ℝ) ≤ θx + (x_lo : ℝ) * Real.log (x : ℝ) := by linarith
    have hm := mul_le_mul_of_nonneg_left hlog_xlo_ge (Nat.cast_nonneg (pi x))
    have h3' : (pi x : ℝ) * Real.log (x : ℝ) ≤ 2 * (θx + (x_lo : ℝ) * Real.log (x : ℝ)) := by linarith
    rw [show (2 / Real.log (x : ℝ)) * (θx + (x_lo : ℝ) * Real.log (x : ℝ)) =
      2 * (θx + (x_lo : ℝ) * Real.log (x : ℝ)) / Real.log (x : ℝ) by ring, le_div_iff₀ hLpos]
    exact h3'
  have hθ_nn : 0 ≤ θx := Finset.sum_nonneg fun p hp =>
    Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)
  have hconv : |(pi x : ℝ) * Real.log (x : ℝ) - θx| ≤ (ε₁ / 2) * (x : ℝ) := by
    rw [abs_of_nonneg (by linarith)]
    have hprod2 : (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) * (pi x : ℝ) ≤
        (14 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ))) * (θx + (x_lo : ℝ) * Real.log (x : ℝ)) := by
      have hm := mul_le_mul hlog_diff_le hpi_upper (Nat.cast_nonneg _) (by linarith)
      exact hm.trans_eq (by ring)
    have hprod3 : (14 * (Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ))) * (θx + (x_lo : ℝ) * Real.log (x : ℝ)) ≤
        (14 * (ε₁ / 160)) * (3 * (x : ℝ)) :=
      mul_le_mul (by linarith only [h4.le]) (by nlinarith only [hθ_le, hxlo_L, hε₁_le1, hxpos]) (by positivity) (by positivity)
    nlinarith only [hpiL_sub_θ, hxlo_L, hprod2, hprod3, hε₁_pos, hxpos]
  have hfinal_L : |(KcOmegaWindowPoisson.pi x : ℝ) * Real.log (x : ℝ) - (x : ℝ)| ≤ ε₁ * (x : ℝ) := by
    have htri := abs_add_le ((KcOmegaWindowPoisson.pi x : ℝ) * Real.log (x : ℝ) - θx) (θx - (x : ℝ))
    rw [sub_add_sub_cancel] at htri; linarith only [htri, hconv, hθ_close]
  have hfac : |(KcOmegaWindowPoisson.pi x : ℝ) - (x : ℝ) / Real.log (x : ℝ)| * Real.log (x : ℝ) =
      |(KcOmegaWindowPoisson.pi x : ℝ) * Real.log (x : ℝ) - (x : ℝ)| := by
    calc |(KcOmegaWindowPoisson.pi x : ℝ) - (x : ℝ) / Real.log (x : ℝ)| * Real.log (x : ℝ)
        = |(KcOmegaWindowPoisson.pi x : ℝ) - (x : ℝ) / Real.log (x : ℝ)| * |Real.log (x : ℝ)| := by
            rw [abs_of_pos hLpos]
      _ = |((KcOmegaWindowPoisson.pi x : ℝ) - (x : ℝ) / Real.log (x : ℝ)) * Real.log (x : ℝ)| := (abs_mul _ _).symm
      _ = |(KcOmegaWindowPoisson.pi x : ℝ) * Real.log (x : ℝ) - (x : ℝ)| := by
            rw [sub_mul, div_mul_cancel₀ _ hLpos.ne']
  rw [← hfac] at hfinal_L
  have hdiv : |(KcOmegaWindowPoisson.pi x : ℝ) - (x : ℝ) / Real.log (x : ℝ)| ≤ ε₁ * ((x : ℝ) / Real.log (x : ℝ)) := by
    rw [show ε₁ * ((x : ℝ) / Real.log (x : ℝ)) = (ε₁ * (x : ℝ)) / Real.log (x : ℝ) by ring, le_div_iff₀ hLpos]
    exact hfinal_L
  exact hdiv.trans (mul_le_mul_of_nonneg_right hε₁_le (by positivity))

private lemma primeFactors_prod_primes (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p) :
    (∏ p ∈ T, p).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : Nat.Prime p := hT p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    have hprod_ne : (∏ q ∈ s, q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq => (hs q hq).ne_zero
    rw [Finset.prod_insert hps, Nat.primeFactors_mul hp.ne_zero hprod_ne, hp.primeFactors, ih hs]
    ext q; simp

private lemma squarefree_prod_primes (T : Finset ℕ) (hT : ∀ p ∈ T, Nat.Prime p) :
    Squarefree (∏ p ∈ T, p) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : Nat.Prime p := hT p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, Nat.Prime q := fun q hq => hT q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hps, Nat.squarefree_mul_iff]
    refine ⟨?_, hp.squarefree, ih hs⟩
    refine Nat.Coprime.prod_right fun q hq => ?_
    have hq_pr := hs q hq
    have hne : p ≠ q := fun heq => hps (heq ▸ hq)
    exact (Nat.coprime_primes hp hq_pr).mpr hne

private lemma prod_primeFactors_eq_of_sqf {d : ℕ} (hd : Squarefree d) :
    (∏ p ∈ d.primeFactors, p) = d := by
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    have hn0 : n ≠ 0 := hd.ne_zero
    by_cases hn1 : n = 1
    · subst hn1; simp
    · let p := n.minFac
      have hp_pr : Nat.Prime p := Nat.minFac_prime hn1
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      let m := n / p
      have hnm : p * m = n := Nat.mul_div_cancel' hp_dvd
      have hcop : Nat.Coprime p m := by
        rw [hp_pr.coprime_iff_not_dvd]
        intro hpm
        have hp2 : p * p ∣ n := by
          rw [← hnm]; exact mul_dvd_mul_left p hpm
        exact (by have := Nat.isUnit_iff.mp (hd p hp2); have := hp_pr.two_le; omega)
      have hm_sqf : Squarefree m := (Nat.squarefree_mul_iff.mp (hnm.symm ▸ hd)).2.2
      have hm_lt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hp_pr.one_lt
      have hm_ne : m ≠ 0 := hm_sqf.ne_zero
      have hdisj : Disjoint p.primeFactors m.primeFactors := by
        rw [Finset.disjoint_left]; intro q hq1 hq2
        have hqp : q = p := by rw [hp_pr.primeFactors, Finset.mem_singleton] at hq1; exact hq1
        subst hqp
        exact (hp_pr.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors hq2)
      rw [← hnm, Nat.primeFactors_mul hp_pr.ne_zero hm_ne, Finset.prod_union hdisj,
        hp_pr.primeFactors, Finset.prod_singleton, ih m hm_lt hm_sqf]

private lemma prod_one_add_eq {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ) :
    (∏ p ∈ S, (1 + f p)) = ∑ T ∈ S.powerset, ∏ p ∈ T, f p := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, ih, Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]; intro T h1 h2
      rcases Finset.mem_image.mp h2 with ⟨U, _, rfl⟩
      exact has (Finset.mem_powerset.mp h1 (Finset.mem_insert_self a U))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset α)) := by
      intro U₁ hU₁ U₂ hU₂ heq
      have h1 : a ∉ U₁ := fun h => has (Finset.mem_powerset.mp hU₁ h)
      have h2 : a ∉ U₂ := fun h => has (Finset.mem_powerset.mp hU₂ h)
      ext x
      by_cases hxa : x = a
      · subst hxa; exact iff_of_false h1 h2
      · have h := Finset.ext_iff.mp heq x
        simpa [Finset.mem_insert, hxa] using h
    rw [Finset.sum_union hdisj, Finset.sum_image hinj, add_mul, one_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun U hU => ?_
    have haU : a ∉ U := fun h => has (Finset.mem_powerset.mp hU h)
    rw [Finset.prod_insert haU]

lemma sum_rho_Icc_le (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, rho m) ≤ 3 * (N : ℝ) := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  let OddSqf : Finset ℕ := (Finset.Icc 1 N).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, 2 < p)
  let g : ℕ → ℝ := fun d => ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) - 2))
  have hg_nn : ∀ d ∈ OddSqf, 0 ≤ g d := fun d hd => by
    refine Finset.prod_nonneg fun p hp => ?_
    have h2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hd).2.2 p hp
    exact div_nonneg zero_le_one (by linarith)
  have hrho_le : ∀ m ∈ Finset.Icc 1 N, rho m ≤ ∑ d ∈ OddSqf.filter (fun d => d ∣ m), g d := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hmN : m ≤ N := (Finset.mem_Icc.mp hm).2
    let S := m.primeFactors.filter (fun p => 2 < p)
    have hS_pr : ∀ p ∈ S, Nat.Prime p := fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hS_gt2 : ∀ p ∈ S, 2 < p := fun p hp => (Finset.mem_filter.mp hp).2
    have hrho_eq : rho m = ∑ T ∈ S.powerset, ∏ p ∈ T, (1 / ((p : ℝ) - 2)) := by
      unfold rho
      have hcongr : (∏ p ∈ S, ((p : ℝ) - 1) / ((p : ℝ) - 2)) =
          ∏ p ∈ S, (1 + 1 / ((p : ℝ) - 2)) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have h2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hS_gt2 p hp
        have hne : (p : ℝ) - 2 ≠ 0 := by linarith
        field_simp [hne]; ring
      rw [hcongr, prod_one_add_eq]
    rw [hrho_eq]
    let φ : Finset ℕ → ℕ := fun T => ∏ p ∈ T, p
    have hφ_inj : Set.InjOn φ (S.powerset : Set (Finset ℕ)) := by
      intro T₁ hT₁ T₂ hT₂ heq
      have h1 := primeFactors_prod_primes T₁ fun p hp => hS_pr p (Finset.mem_powerset.mp hT₁ hp)
      have h2 := primeFactors_prod_primes T₂ fun p hp => hS_pr p (Finset.mem_powerset.mp hT₂ hp)
      rw [← h1, ← h2]; exact congrArg Nat.primeFactors heq
    have hφ_sub : S.powerset.image φ ⊆ OddSqf.filter (fun d => d ∣ m) := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨T, hT, rfl⟩
      have hTS : T ⊆ S := Finset.mem_powerset.mp hT
      have hT_pr : ∀ p ∈ T, Nat.Prime p := fun p hp => hS_pr p (hTS hp)
      have hpf : (φ T).primeFactors = T := primeFactors_prod_primes T hT_pr
      have hsqf : Squarefree (φ T) := squarefree_prod_primes T hT_pr
      have hdvd : φ T ∣ m :=
        dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (hTS.trans (Finset.filter_subset _ _)))
          (Nat.prod_primeFactors_dvd m)
      have hpos : 1 ≤ φ T := Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp => (hT_pr p hp).ne_zero)
      have hle : φ T ≤ N := (Nat.le_of_dvd (by omega) hdvd).trans hmN
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle⟩, hsqf, ?_⟩, hdvd⟩
      intro p hp; rw [hpf] at hp; exact hS_gt2 p (hTS hp)
    have hsum_img : (∑ T ∈ S.powerset, ∏ p ∈ T, (1 / ((p : ℝ) - 2))) = ∑ d ∈ S.powerset.image φ, g d := by
      rw [Finset.sum_image hφ_inj]
      refine Finset.sum_congr rfl fun T hT => ?_
      dsimp only [g]
      rw [primeFactors_prod_primes T fun p hp => hS_pr p (Finset.mem_powerset.mp hT hp)]
    rw [hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg hφ_sub fun d hd _ => hg_nn d (Finset.mem_filter.mp hd).1
  have hswap : (∑ m ∈ Finset.Icc 1 N, ∑ d ∈ OddSqf.filter (fun d => d ∣ m), g d) =
      ∑ d ∈ OddSqf, (((Finset.Icc 1 N).filter (fun m => d ∣ m)).card : ℝ) * g d := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_dvd : ∀ d ∈ OddSqf, (((Finset.Icc 1 N).filter (fun m => d ∣ m)).card : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hcard_nat : ((Finset.Icc 1 N).filter (fun m => d ∣ m)).card ≤ N / d := by
      have hinj : Set.InjOn (fun m => m / d) (((Finset.Icc 1 N).filter (fun m => d ∣ m)) : Set ℕ) := by
        intro m₁ hm₁ m₂ hm₂ heq
        have h1 := (Finset.mem_filter.mp hm₁).2
        have h2 := (Finset.mem_filter.mp hm₂).2
        dsimp only at heq
        rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
      have hmaps : (((Finset.Icc 1 N).filter (fun m => d ∣ m)).image (fun m => m / d)) ⊆ Finset.Icc 1 (N / d) := by
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
        have hm' := Finset.mem_filter.mp hm
        have hm1 := (Finset.mem_Icc.mp hm'.1).1
        have hmN := (Finset.mem_Icc.mp hm'.1).2
        have hdle : d ≤ m := Nat.le_of_dvd (by omega) hm'.2
        exact Finset.mem_Icc.mpr ⟨Nat.div_pos hdle (by omega), Nat.div_le_div_right hmN⟩
      calc ((Finset.Icc 1 N).filter (fun m => d ∣ m)).card
          = (((Finset.Icc 1 N).filter (fun m => d ∣ m)).image (fun m => m / d)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 (N / d)).card := Finset.card_le_card hmaps
        _ = N / d := by simp
    have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    exact (by exact_mod_cast hcard_nat : _ ≤ ((N / d : ℕ) : ℝ)).trans (Nat.cast_div_le)
  have hstep1 : (∑ m ∈ Finset.Icc 1 N, rho m) ≤ (N : ℝ) * ∑ d ∈ OddSqf, g d / (d : ℝ) := by
    calc (∑ m ∈ Finset.Icc 1 N, rho m)
        ≤ ∑ m ∈ Finset.Icc 1 N, ∑ d ∈ OddSqf.filter (fun d => d ∣ m), g d :=
          Finset.sum_le_sum hrho_le
      _ = ∑ d ∈ OddSqf, (((Finset.Icc 1 N).filter (fun m => d ∣ m)).card : ℝ) * g d := hswap
      _ ≤ ∑ d ∈ OddSqf, ((N : ℝ) / (d : ℝ)) * g d :=
          Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_right (hcard_dvd d hd) (hg_nn d hd)
      _ = (N : ℝ) * ∑ d ∈ OddSqf, g d / (d : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
  let PN : Finset ℕ := (Finset.range (N + 1)).filter (fun p => Nat.Prime p ∧ 2 < p)
  have hsum_gd_le : (∑ d ∈ OddSqf, g d / (d : ℝ)) ≤ ∏ p ∈ PN, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    have hinj : Set.InjOn Nat.primeFactors (OddSqf : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ heq
      rw [← prod_primeFactors_eq_of_sqf (Finset.mem_filter.mp hd₁).2.1,
          ← prod_primeFactors_eq_of_sqf (Finset.mem_filter.mp hd₂).2.1, heq]
    have hsub : OddSqf.image Nat.primeFactors ⊆ PN.powerset := by
      intro T hT
      rcases Finset.mem_image.mp hT with ⟨d, hd, rfl⟩
      rw [Finset.mem_powerset]
      intro p hp
      have hd' := Finset.mem_filter.mp hd
      have hdN : d ≤ N := (Finset.mem_Icc.mp hd'.1).2
      have hple : p ≤ d := Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hd'.1).1; omega) (Nat.dvd_of_mem_primeFactors hp)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_of_mem_primeFactors hp, hd'.2.2 p hp⟩
    have hterm : ∀ d ∈ OddSqf, g d / (d : ℝ) = ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
      intro d hd
      have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, prod_primeFactors_eq_of_sqf (Finset.mem_filter.mp hd).2.1]
      dsimp only [g]
      rw [hd_eq, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p _ => by rw [div_div, mul_comm ((p : ℝ) - 2)]
    calc (∑ d ∈ OddSqf, g d / (d : ℝ))
        = ∑ d ∈ OddSqf, ∏ p ∈ d.primeFactors, (1 / ((p : ℝ) * ((p : ℝ) - 2))) := Finset.sum_congr rfl hterm
      _ = ∑ T ∈ OddSqf.image Nat.primeFactors, ∏ p ∈ T, (1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
          exact (Finset.sum_image (f := fun T : Finset ℕ => ∏ p ∈ T, (1 / ((p : ℝ) * ((p : ℝ) - 2)))) hinj).symm
      _ ≤ ∑ T ∈ PN.powerset, ∏ p ∈ T, (1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun T hT _ => Finset.prod_nonneg fun p hp => ?_
          have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_powerset.mp hT hp)).2.2
          exact div_nonneg zero_le_one (by nlinarith)
      _ = ∏ p ∈ PN, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := (prod_one_add_eq PN _).symm
  have hprod_le_3 : (∏ p ∈ PN, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) ≤ 3 := by
    have h1 : (∏ p ∈ PN, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))) ≤
        ∏ p ∈ PN, Real.exp (1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
      refine prod_le_prod_nonneg_top (fun p hp => ?_) (fun p _ => ?_)
      · have hp2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.2
        have : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 2)) := div_nonneg zero_le_one (by nlinarith)
        linarith
      · linarith [Real.add_one_le_exp (1 / ((p : ℝ) * ((p : ℝ) - 2)))]
    rw [← Real.exp_sum] at h1
    have hsum_le_1 : (∑ p ∈ PN, 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 1 := by
      let M := max N 3
      have hPN_sub : PN ⊆ Finset.Icc 3 M := fun p hp => by
        have hp' := Finset.mem_filter.mp hp
        have hlt := Finset.mem_range.mp hp'.1
        exact Finset.mem_Icc.mpr ⟨by omega, le_trans (by omega) (le_max_left N 3)⟩
      have htele : ∀ n : ℕ, 3 ≤ n →
          (∑ k ∈ Finset.Icc 3 n, (1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1))) = 1 - 1 / ((n : ℝ) - 1) := by
        intro n hn
        induction n with
        | zero => omega
        | succ m ih =>
          by_cases hm : m < 3
          · have : m = 2 := by omega
            subst this; norm_num
          · have hm3 : 3 ≤ m := by omega
            have hIcc : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), ih hm3]
            push_cast; ring
      calc (∑ p ∈ PN, 1 / ((p : ℝ) * ((p : ℝ) - 2)))
          ≤ ∑ k ∈ Finset.Icc 3 M, 1 / ((k : ℝ) * ((k : ℝ) - 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hPN_sub fun k hk _ => by
              have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
              exact div_nonneg zero_le_one (by nlinarith)
        _ ≤ ∑ k ∈ Finset.Icc 3 M, (1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1)) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have hsub_eq : 1 / ((k : ℝ) - 2) - 1 / ((k : ℝ) - 1) = 1 / (((k : ℝ) - 1) * ((k : ℝ) - 2)) := by
              field_simp [show (k : ℝ) - 2 ≠ 0 by linarith, show (k : ℝ) - 1 ≠ 0 by linarith]; ring
            rw [hsub_eq]
            exact one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
        _ = 1 - 1 / ((M : ℝ) - 1) := htele M (le_max_right N 3)
        _ ≤ 1 := by
            have hM3 : (3 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right N 3
            have : 0 ≤ 1 / ((M : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
            linarith
    have hexp1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    exact h1.trans ((Real.exp_le_exp.mpr hsum_le_1).trans hexp1)
  calc (∑ m ∈ Finset.Icc 1 N, rho m)
      ≤ (N : ℝ) * ∑ d ∈ OddSqf, g d / (d : ℝ) := hstep1
    _ ≤ (N : ℝ) * 3 := mul_le_mul_of_nonneg_left (hsum_gd_le.trans hprod_le_3) (Nat.cast_nonneg N)
    _ = 3 * (N : ℝ) := by ring

lemma dyadic_strong_induction {Δ : ℕ → ℝ} {B_lo X : ℕ} {M_lo η : ℝ}
    (hη : 0 ≤ η)
    (hbase : ∀ n, n ≤ B_lo → |Δ n| ≤ M_lo)
    (hstep : ∀ n, B_lo < n → n ≤ X → |Δ n - Δ (n / 2)| ≤ η * ((n / 2 : ℕ) : ℝ)) :
    ∀ n, n ≤ X → |Δ n| ≤ M_lo + η * (n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hnX
    by_cases hle : n ≤ B_lo
    · exact (hbase n hle).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    · have hgt : B_lo < n := lt_of_not_ge hle
      have hhalf_lt : n / 2 < n := Nat.div_lt_self (by omega) (by norm_num)
      have hhalf_X : n / 2 ≤ X := le_trans (Nat.div_le_self n 2) hnX
      have h1 := ih (n / 2) hhalf_lt hhalf_X
      have h2 := hstep n hgt hnX
      have htri : |Δ n| ≤ |Δ (n / 2)| + |Δ n - Δ (n / 2)| := by
        have h := abs_add_le (Δ (n / 2)) (Δ n - Δ (n / 2))
        rwa [add_sub_cancel] at h
      have h2half : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.mul_div_le n 2
      nlinarith

lemma unit_circle_coeff_transfer (b : ℤ) (flat : Bool)
    {u : ℕ} (huh : Int.natAbs b < u) {E : ℝ} (hE : 0 ≤ E)
    (hcirc : ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖(∑ n ∈ Finset.Ioc u (2 * u),
          (if flat then if Squarefree (shiftNat b n) then (1 : ℂ) else 0 else 1) *
            z ^ ArithmeticFunction.cardFactors (shiftNat b n) *
            (ArithmeticFunction.vonMangoldt n : ℂ)) -
        (Sb b : ℂ) * (∑ m ∈ shiftIoc b u,
          (rWeight flat b m : ℂ) * z ^ ArithmeticFunction.cardFactors m)‖ ≤ E)
    (j : ℕ) :
    |(∑ n ∈ Finset.Ioc u (2 * u),
        if (if flat then Squarefree (shiftNat b n) else True) ∧
            ArithmeticFunction.cardFactors (shiftNat b n) = j
        then ArithmeticFunction.vonMangoldt n else 0) -
      Sb b * (∑ m ∈ shiftIoc b u,
        if ArithmeticFunction.cardFactors m = j then rWeight flat b m else 0)| ≤ E := by
  let h := Int.natAbs b
  let M : ℕ := Nat.ceil (2 * Real.log (2 * (u : ℝ) + (h : ℝ))) + 2
  have hM_pos : 0 < M := by positivity
  have hcard_lt_M : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * u + h → ArithmeticFunction.cardFactors m < M := by
    intro m hm1 hmle
    have h1 := cardFactors_le_log_div_log_two hm1
    have hlog_le : Real.log (m : ℝ) ≤ Real.log (2 * (u : ℝ) + (h : ℝ)) :=
      Real.log_le_log (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hmle)
    have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm1)
    have hdiv_le : Real.log (m : ℝ) / Real.log 2 ≤ 2 * Real.log (m : ℝ) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have hceil : 2 * Real.log (2 * (u : ℝ) + (h : ℝ)) ≤ (Nat.ceil (2 * Real.log (2 * (u : ℝ) + (h : ℝ))) : ℝ) :=
      Nat.le_ceil _
    have hlt_R : (ArithmeticFunction.cardFactors m : ℝ) < (M : ℝ) := by
      dsimp only [M]; push_cast; linarith
    exact_mod_cast hlt_R
  by_cases hj : j < M
  · let wP : ℕ → ℂ := fun n =>
      (if flat then if Squarefree (shiftNat b n) then (1 : ℂ) else 0 else 1) *
        (ArithmeticFunction.vonMangoldt n : ℂ)
    let D : ℂ → ℂ := fun z =>
      (∑ n ∈ Finset.Ioc u (2 * u), wP n * z ^ ArithmeticFunction.cardFactors (shiftNat b n)) -
      (Sb b : ℂ) * (∑ m ∈ shiftIoc b u, (rWeight flat b m : ℂ) * z ^ ArithmeticFunction.cardFactors m)
    have hD_bd : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖D z‖ ≤ E := by
      intro z hz
      have hcongr : (∑ n ∈ Finset.Ioc u (2 * u), wP n * z ^ ArithmeticFunction.cardFactors (shiftNat b n)) =
          ∑ n ∈ Finset.Ioc u (2 * u),
            (if flat then if Squarefree (shiftNat b n) then (1 : ℂ) else 0 else 1) *
              z ^ ArithmeticFunction.cardFactors (shiftNat b n) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
        refine Finset.sum_congr rfl fun n _ => by dsimp only [wP]; ring
      dsimp only [D]; rw [hcongr]; exact hcirc z hz
    have hfourier : ((M : ℂ)⁻¹ * ∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ j * D (fourierRoot M r)) =
        (((∑ n ∈ Finset.Ioc u (2 * u),
            if (if flat then Squarefree (shiftNat b n) else True) ∧
                ArithmeticFunction.cardFactors (shiftNat b n) = j
            then ArithmeticFunction.vonMangoldt n else 0) -
          Sb b * (∑ m ∈ shiftIoc b u,
            if ArithmeticFunction.cardFactors m = j then rWeight flat b m else 0) : ℝ) : ℂ) := by
      have hsplit : (∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ j * D (fourierRoot M r)) =
          (∑ n ∈ Finset.Ioc u (2 * u), wP n *
            ∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ j * (fourierRoot M r) ^ ArithmeticFunction.cardFactors (shiftNat b n)) -
          (Sb b : ℂ) * (∑ m ∈ shiftIoc b u, (rWeight flat b m : ℂ) *
            ∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ j * (fourierRoot M r) ^ ArithmeticFunction.cardFactors m) := by
        dsimp only [D]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        congr 1
        · calc ∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ j *
                ∑ n ∈ Finset.Ioc u (2 * u), wP n * (fourierRoot M r) ^ ArithmeticFunction.cardFactors (shiftNat b n)
              = ∑ r ∈ Finset.range M, ∑ n ∈ Finset.Ioc u (2 * u),
                  wP n * ((fourierRoot M r)⁻¹ ^ j * (fourierRoot M r) ^ ArithmeticFunction.cardFactors (shiftNat b n)) := by
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
            _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
        · calc ∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ j *
                ((Sb b : ℂ) * ∑ m ∈ shiftIoc b u, (rWeight flat b m : ℂ) * (fourierRoot M r) ^ ArithmeticFunction.cardFactors m)
              = (Sb b : ℂ) * ∑ r ∈ Finset.range M, ∑ m ∈ shiftIoc b u,
                  (rWeight flat b m : ℂ) * ((fourierRoot M r)⁻¹ ^ j * (fourierRoot M r) ^ ArithmeticFunction.cardFactors m) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                conv_rhs => rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun m _ => by ring
            _ = _ := by rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
      rw [hsplit, mul_sub]
      push_cast
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn' := Finset.mem_Ioc.mp hn
        have hsn_pos : 1 ≤ shiftNat b n := shiftNat_pos_of_gt (lt_trans huh hn'.1)
        have hsn_le : shiftNat b n ≤ 2 * u + h := (shiftNat_le_add (b := b) n).trans (by omega)
        have hind := fourier_cardFactors_indicator hM_pos hj (hcard_lt_M _ hsn_pos hsn_le)
        rw [show (M : ℂ)⁻¹ * (wP n * ∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ j * (fourierRoot M r) ^ ArithmeticFunction.cardFactors (shiftNat b n)) =
            wP n * ((M : ℂ)⁻¹ * ∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ j * (fourierRoot M r) ^ ArithmeticFunction.cardFactors (shiftNat b n)) by ring,
          hind]
        dsimp only [wP]
        cases flat <;> by_cases hsq : Squarefree (shiftNat b n) <;> by_cases hj' : ArithmeticFunction.cardFactors (shiftNat b n) = j <;> simp [hsq, hj']
      · rw [show (M : ℂ)⁻¹ * ((Sb b : ℂ) * ∑ m ∈ shiftIoc b u, (rWeight flat b m : ℂ) *
            ∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ j * (fourierRoot M r) ^ ArithmeticFunction.cardFactors m) =
            (Sb b : ℂ) * ∑ m ∈ shiftIoc b u, (rWeight flat b m : ℂ) *
              ((M : ℂ)⁻¹ * ∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ j * (fourierRoot M r) ^ ArithmeticFunction.cardFactors m) by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring]
        congr 1
        refine Finset.sum_congr rfl fun m hm => ?_
        unfold shiftIoc at hm; rw [Finset.mem_Ioc] at hm
        have hm_pos : 1 ≤ m := by omega
        have hm_le : m ≤ 2 * u + h := hm.2.trans (shiftNat_le_add (b := b) (2 * u))
        rw [fourier_cardFactors_indicator hM_pos hj (hcard_lt_M _ hm_pos hm_le)]
        by_cases hj' : ArithmeticFunction.cardFactors m = j <;> simp [hj']
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hfourier, norm_mul, norm_inv, Complex.norm_natCast]
    have hsum_norm : ‖∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ j * D (fourierRoot M r)‖ ≤ (M : ℝ) * E := by
      calc ‖∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ j * D (fourierRoot M r)‖
          ≤ ∑ r ∈ Finset.range M, ‖(fourierRoot M r)⁻¹ ^ j * D (fourierRoot M r)‖ := norm_sum_le _ _
        _ ≤ ∑ _r ∈ Finset.range M, E := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [norm_mul, norm_pow, norm_inv, norm_fourierRoot, inv_one, one_pow, one_mul]
            exact hD_bd _ (le_of_eq (norm_fourierRoot M r))
        _ = (M : ℝ) * E := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    calc ((M : ℝ)⁻¹ * ‖∑ r ∈ Finset.range M, (fourierRoot M r)⁻¹ ^ j * D (fourierRoot M r)‖)
        ≤ (M : ℝ)⁻¹ * ((M : ℝ) * E) := mul_le_mul_of_nonneg_left hsum_norm (inv_nonneg.mpr hMposR.le)
      _ = E := inv_mul_cancel_left₀ hMposR.ne' E
  · have hP0 : (∑ n ∈ Finset.Ioc u (2 * u),
        if (if flat then Squarefree (shiftNat b n) else True) ∧
            ArithmeticFunction.cardFactors (shiftNat b n) = j
        then ArithmeticFunction.vonMangoldt n else 0) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn' := Finset.mem_Ioc.mp hn
      have hlt := hcard_lt_M (shiftNat b n) (shiftNat_pos_of_gt (lt_trans huh hn'.1)) ((shiftNat_le_add (b := b) n).trans (by omega))
      have hne : ArithmeticFunction.cardFactors (shiftNat b n) ≠ j := by omega
      simp [hne]
    have hI0 : (∑ m ∈ shiftIoc b u,
        if ArithmeticFunction.cardFactors m = j then rWeight flat b m else 0) = 0 := by
      refine Finset.sum_eq_zero fun m hm => ?_
      unfold shiftIoc at hm; rw [Finset.mem_Ioc] at hm
      have hlt := hcard_lt_M m (by omega) (hm.2.trans (shiftNat_le_add (b := b) (2 * u)))
      have hne : ArithmeticFunction.cardFactors m ≠ j := by omega
      simp [hne]
    rw [hP0, hI0, mul_zero, sub_zero, abs_zero]; exact hE

set_option maxHeartbeats 800000 in
lemma vonMangoldt_window_to_prime_count (b : ℤ) (flat : Bool)
    (c_val : ℝ) (hc_pos : 0 < c_val)
    (K : ℝ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε)
    (hVM : ∀ ε₁ : ℝ, 0 < ε₁ → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 + varpi b ≤ j →
      |((j : ℝ) - 1 - (varpi b : ℝ)) - Real.log (Real.log (x : ℝ))| ≤ K * Real.sqrt (Real.log (Real.log (x : ℝ))) →
      let L2 : ℝ := Real.log (Real.log (x : ℝ))
      let r' : ℕ := j - 1 - varpi b
      let M_int : ℝ := c_val * (x : ℝ) * Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ)
      |(∑ n ∈ Finset.Icc 1 x,
          if (if flat then Squarefree (shiftNat b n) else True) ∧
              ArithmeticFunction.cardFactors (shiftNat b n) = j
          then ArithmeticFunction.vonMangoldt n else 0) - M_int| ≤ ε₁ * M_int) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → ∀ j : ℕ, 1 + varpi b ≤ j →
      |((j : ℝ) - 1 - (varpi b : ℝ)) - Real.log (Real.log (x : ℝ))| ≤ K * Real.sqrt (Real.log (Real.log (x : ℝ))) →
      let L2 : ℝ := Real.log (Real.log (x : ℝ))
      let r' : ℕ := j - 1 - varpi b
      let M_cnt : ℝ := c_val * (KcOmegaWindowPoisson.pi x : ℝ) * Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ)
      |((((Finset.range (x + 1)).filter (fun p =>
          Nat.Prime p ∧ (if flat then Squarefree (shiftNat b p) else True) ∧
            ArithmeticFunction.cardFactors (shiftNat b p) = j)).card : ℕ) : ℝ) - M_cnt| ≤ ε * M_cnt := by
  let ε₁ : ℝ := min (ε / 10) (1 / 4)
  have hε₁_pos : 0 < ε₁ := lt_min (by linarith) (by norm_num)
  have hε₁_le14 : ε₁ ≤ 1 / 4 := min_le_right _ _
  have hε₁_leε : ε₁ ≤ ε / 10 := min_le_left _ _
  rcases hVM ε₁ hε₁_pos with ⟨x_vm, hx_vm⟩
  rcases grh_pi_asymp hε₁_pos with ⟨x_pi, hx_pi⟩
  let cK : ℝ := Real.exp (-2 * K ^ 2) / (Real.exp 1 * Real.sqrt 2)
  have hcK_pos : 0 < cK := by positivity
  let L₀ : ℝ := max 16 (16 * K ^ 2)
  have hpoiss : ∀ (L2 : ℝ), L₀ ≤ L2 → ∀ (r' : ℕ), |(r' : ℝ) - L2| ≤ K * Real.sqrt L2 →
      cK / Real.sqrt L2 ≤ Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ) :=
    fun L2 hL2 r' hwin => top_poisson_window_lower_bound hK hL2 hwin
  -- Asymptotic thresholds for converting Ψ(j, x) to P_cnt(j, x)
  have hL_top : Filter.Tendsto (fun x : ℕ => Real.log (x : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL2_top : Filter.Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hL_top
  have hev_L2 : ∀ᶠ x : ℕ in Filter.atTop, max L₀ 4 ≤ Real.log (Real.log (x : ℝ)) :=
    hL2_top.eventually_ge_atTop _
  have hev_pp : ∀ᶠ x : ℕ in Filter.atTop,
      ((Real.sqrt (x : ℝ) + 1) * (3 * Real.log (x : ℝ) + 1) * Real.log (x : ℝ)) * Real.sqrt (Real.log (Real.log (x : ℝ))) / (x : ℝ) < ε₁ * (cK * c_val) := by
    have h1 := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
    have h2 := (h1.const_mul 16).comp tendsto_natCast_atTop_atTop
    rw [mul_zero] at h2
    have hlim : Filter.Tendsto
        (fun x : ℕ => ((Real.sqrt (x : ℝ) + 1) * (3 * Real.log (x : ℝ) + 1) * Real.log (x : ℝ)) * Real.sqrt (Real.log (Real.log (x : ℝ))) / (x : ℝ))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [Filter.eventually_ge_atTop 16] with x hx
      have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
      have hL1 : (2 : ℝ) ≤ Real.log (x : ℝ) := by
        have h16 : (Real.exp 2 : ℝ) ≤ (x : ℝ) := by
          have : Real.exp 2 < 9 := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
            nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
          linarith [show (16 : ℝ) ≤ (x : ℝ) by exact_mod_cast hx]
        have := Real.log_le_log (Real.exp_pos 2) h16; rwa [Real.log_exp] at this
      have hL2_nn : 0 ≤ Real.log (Real.log (x : ℝ)) := Real.log_nonneg (by linarith)
      have hL2_le : Real.sqrt (Real.log (Real.log (x : ℝ))) ≤ Real.log (x : ℝ) := by
        have h1' : Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) := by
          linarith only [Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log (x : ℝ) by linarith only [hL1])]
        have h2' : Real.log (Real.log (x : ℝ)) ≤ (Real.log (x : ℝ)) ^ 2 := by nlinarith only [h1', hL1]
        exact (Real.sqrt_le_sqrt h2').trans_eq (Real.sqrt_sq (by linarith only [hL1]))
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      dsimp only [Function.comp_apply]
      have hsq : Real.sqrt (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (x : ℝ)
      have hdiv : (x : ℝ) ^ (1 / 2 : ℝ) / (x : ℝ) = 1 / (x : ℝ) ^ (1 / 2 : ℝ) := by
        have hsplit : (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add hxpos]; norm_num
        conv_lhs => rhs; rw [hsplit]
        field_simp [(Real.rpow_pos_of_pos hxpos _).ne']
      have h1' : Real.sqrt (x : ℝ) + 1 ≤ 2 * (x : ℝ) ^ (1 / 2 : ℝ) := by
        rw [hsq]; have : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num); linarith
      have h2' : 3 * Real.log (x : ℝ) + 1 ≤ 4 * Real.log (x : ℝ) := by linarith
      have hrp3 : (Real.log (x : ℝ)) ^ (3 : ℝ) = (Real.log (x : ℝ)) ^ 3 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hrp3]
      have hnum : (Real.sqrt (x : ℝ) + 1) * (3 * Real.log (x : ℝ) + 1) * Real.log (x : ℝ) * Real.sqrt (Real.log (Real.log (x : ℝ))) ≤
          16 * (x : ℝ) ^ (1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ 3 := by
        have hm1 : (Real.sqrt (x : ℝ) + 1) * (3 * Real.log (x : ℝ) + 1) ≤ (2 * (x : ℝ) ^ (1 / 2 : ℝ)) * (4 * Real.log (x : ℝ)) :=
          mul_le_mul h1' h2' (by positivity) (by positivity)
        have hm2 := mul_le_mul_of_nonneg_right hm1 (by positivity : 0 ≤ Real.log (x : ℝ))
        have hm3 := mul_le_mul hm2 hL2_le (Real.sqrt_nonneg _) (by positivity)
        nlinarith [Real.rpow_nonneg hxpos.le (1 / 2 : ℝ), pow_nonneg (show 0 ≤ Real.log (x : ℝ) by linarith) 3]
      calc _ ≤ (16 * (x : ℝ) ^ (1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ 3) / (x : ℝ) :=
            div_le_div_of_nonneg_right hnum hxpos.le
        _ = 16 * ((Real.log (x : ℝ)) ^ 3 / (x : ℝ) ^ (1 / 2 : ℝ)) := by
            rw [show 16 * (x : ℝ) ^ (1 / 2 : ℝ) * (Real.log (x : ℝ)) ^ 3 / (x : ℝ) =
              16 * ((x : ℝ) ^ (1 / 2 : ℝ) / (x : ℝ)) * (Real.log (x : ℝ)) ^ 3 by ring, hdiv]; ring
    exact (hlim.eventually (gt_mem_nhds (by positivity)))
  have hev_l6 : ∀ᶠ x : ℕ in Filter.atTop,
      (Real.log (x : ℝ)) ^ (6 : ℝ) / (x : ℝ) ^ (1 / 2 : ℝ) < 1 / 2 := by
    have h := (isLittleO_log_rpow_rpow_atTop (6 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    exact h.eventually (gt_mem_nhds (by norm_num))
  have hev_l5 : ∀ᶠ x : ℕ in Filter.atTop,
      1 / (Real.log (x : ℝ)) ^ 4 < ε₁ * (cK * c_val) := by
    have h4 : Filter.Tendsto (fun x : ℕ => (Real.log (x : ℝ)) ^ 4) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp hL_top
    exact (tendsto_const_nhds.div_atTop h4).eventually (gt_mem_nhds (by positivity))
  have hev_ratio : ∀ᶠ x : ℕ in Filter.atTop,
      42 * Real.log (Real.log (x : ℝ)) / Real.log (x : ℝ) < ε₁ := by
    have h1 := ((isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero.const_mul 42).comp hL_top
    rw [mul_zero] at h1
    refine (h1.eventually (gt_mem_nhds hε₁_pos)).mono fun x hx => ?_
    dsimp only [Function.comp_apply] at hx
    simpa [Real.rpow_one, mul_div_assoc] using hx
  have hall := ((((((hev_L2.and hev_pp).and hev_l6).and hev_l5).and hev_ratio).and (Filter.eventually_ge_atTop (max (max x_vm x_pi) 16))))
  rcases Filter.eventually_atTop.mp hall with ⟨x₀, hx₀⟩
  refine ⟨x₀, fun x hx j hj hwin => ?_⟩
  rcases hx₀ x hx with ⟨⟨⟨⟨⟨hL2_ge, hpp_lt⟩, hl6_lt⟩, hl5_lt⟩, hrat_lt⟩, hx_ge⟩
  have hx_vm' : x_vm ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx_ge
  have hx_pi' : x_pi ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx_ge
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hx_ge
  have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hLpos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hL1 : (1 : ℝ) ≤ Real.log (x : ℝ) := by
    have hL2_4 : (4 : ℝ) ≤ Real.log (Real.log (x : ℝ)) := le_trans (le_max_right _ _) hL2_ge
    have : Real.exp 4 ≤ Real.log (x : ℝ) := by
      have := Real.exp_le_exp.mpr hL2_4; rwa [Real.exp_log hLpos] at this
    linarith [Real.add_one_le_exp (4 : ℝ)]
  dsimp only
  set L2 : ℝ := Real.log (Real.log (x : ℝ))
  set r' : ℕ := j - 1 - varpi b
  set M_int : ℝ := c_val * (x : ℝ) * Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ)
  set M_cnt : ℝ := c_val * (KcOmegaWindowPoisson.pi x : ℝ) * Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ)
  have hL2_L0 : L₀ ≤ L2 := le_trans (le_max_left _ _) hL2_ge
  have hL2_4 : (4 : ℝ) ≤ L2 := le_trans (le_max_right _ _) hL2_ge
  have hr'_cast : (r' : ℝ) = (j : ℝ) - 1 - (varpi b : ℝ) := by
    dsimp only [r']; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hM_int_lb : cK * c_val * (x : ℝ) / Real.sqrt L2 ≤ M_int := by
    have hp := hpoiss L2 hL2_L0 r' (by rwa [hr'_cast])
    have hm := mul_le_mul_of_nonneg_left hp (mul_nonneg hc_pos.le hxpos.le)
    calc cK * c_val * (x : ℝ) / Real.sqrt L2
        = (c_val * (x : ℝ)) * (cK / Real.sqrt L2) := by ring
      _ ≤ (c_val * (x : ℝ)) * (Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ)) := hm
      _ = M_int := by dsimp only [M_int]; ring
  have hM_int_pos : 0 < M_int := lt_of_lt_of_le (by positivity) hM_int_lb
  set pred : ℕ → Prop := fun p =>
    (if flat then Squarefree (shiftNat b p) else True) ∧ ArithmeticFunction.cardFactors (shiftNat b p) = j
  let Ψ : ℝ := ∑ n ∈ Finset.Icc 1 x, if pred n then ArithmeticFunction.vonMangoldt n else 0
  let Θ : ℝ := ∑ p ∈ (Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ pred p), Real.log (p : ℝ)
  let P_cnt : ℕ := ((Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ pred p)).card
  have hΨ_close : |Ψ - M_int| ≤ ε₁ * M_int := hx_vm x hx_vm' j hj hwin
  -- Step A: Ψ vs Θ (removing prime powers p^e with e ≥ 2)
  have hΨ_sub_Θ_nn : 0 ≤ Ψ - Θ := by
    have hΘ_eq : Θ = ∑ n ∈ Finset.Icc 1 x, if Nat.Prime n ∧ pred n then ArithmeticFunction.vonMangoldt n else 0 := by
      dsimp only [Θ]
      rw [← Finset.sum_filter]
      have hset : (Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ pred p) =
          (Finset.Icc 1 x).filter (fun n => Nat.Prime n ∧ pred n) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨hlt, hpr, hp⟩; exact ⟨⟨hpr.one_le, by omega⟩, hpr, hp⟩
        · rintro ⟨⟨_, hle⟩, hpr, hp⟩; exact ⟨by omega, hpr, hp⟩
      rw [hset]
      refine Finset.sum_congr rfl fun p hp => ?_
      exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1).symm
    rw [hΘ_eq]; dsimp only [Ψ]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun n _ => ?_
    by_cases hpr : Nat.Prime n <;> by_cases hp : pred n <;> simp [hpr, hp, ArithmeticFunction.vonMangoldt_nonneg]
  have hΨ_sub_Θ_le : Ψ - Θ ≤ ε₁ * M_int := by
    have hΘ_eq : Θ = ∑ n ∈ Finset.Icc 1 x, if Nat.Prime n ∧ pred n then ArithmeticFunction.vonMangoldt n else 0 := by
      dsimp only [Θ]
      rw [← Finset.sum_filter]
      have hset : (Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ pred p) =
          (Finset.Icc 1 x).filter (fun n => Nat.Prime n ∧ pred n) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
        constructor
        · rintro ⟨hlt, hpr, hp⟩; exact ⟨⟨hpr.one_le, by omega⟩, hpr, hp⟩
        · rintro ⟨⟨_, hle⟩, hpr, hp⟩; exact ⟨by omega, hpr, hp⟩
      rw [hset]
      refine Finset.sum_congr rfl fun p hp => ?_
      exact (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1).symm
    have hle_pp : Ψ - Θ ≤ ∑ n ∈ Finset.Icc 1 x, if Nat.Prime n then 0 else ArithmeticFunction.vonMangoldt n := by
      rw [hΘ_eq]; dsimp only [Ψ]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun n _ => ?_
      by_cases hpr : Nat.Prime n <;> by_cases hp : pred n <;> simp [hpr, hp, ArithmeticFunction.vonMangoldt_nonneg]
    have hstep := sum_vonMangoldt_sub_primes_le (S := Finset.Icc 1 x) (N := x) (by omega)
      (fun n hn => (Finset.mem_Icc.mp hn).2)
    have hsq_le : ((Nat.sqrt x + 1 : ℕ) : ℝ) ≤ Real.sqrt (x : ℝ) + 1 := by
      push_cast
      have : (Nat.sqrt x : ℝ) ≤ Real.sqrt (x : ℝ) := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) hxpos.le, sq]; exact_mod_cast Nat.sqrt_le x
      linarith
    have hlog2_le : ((Nat.log 2 x + 1 : ℕ) : ℝ) ≤ 3 * Real.log (x : ℝ) + 1 := by
      push_cast
      have h1' : (2 : ℝ) ^ (Nat.log 2 x) ≤ (x : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have h2' := Real.log_le_log (by positivity) h1'
      rw [Real.log_pow] at h2'
      have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 x)]
    have hmul : ((Nat.sqrt x + 1 : ℕ) : ℝ) * ((Nat.log 2 x + 1 : ℕ) : ℝ) * Real.log (x : ℝ) ≤
        (Real.sqrt (x : ℝ) + 1) * (3 * Real.log (x : ℝ) + 1) * Real.log (x : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hsq_le hlog2_le (by positivity) (by positivity)) hLpos.le
    have hpp_bd : (Real.sqrt (x : ℝ) + 1) * (3 * Real.log (x : ℝ) + 1) * Real.log (x : ℝ) ≤
        ε₁ * (cK * c_val * (x : ℝ) / Real.sqrt L2) := by
      have hsqL2 : 0 < Real.sqrt L2 := Real.sqrt_pos.mpr (by linarith)
      have h1' := (div_lt_iff₀ hxpos).mp hpp_lt
      rw [show ε₁ * (cK * c_val * (x : ℝ) / Real.sqrt L2) = (ε₁ * (cK * c_val) * (x : ℝ)) / Real.sqrt L2 by ring,
        le_div_iff₀ hsqL2]
      exact h1'.le
    exact hle_pp.trans (hstep.trans (hmul.trans (hpp_bd.trans (mul_le_mul_of_nonneg_left hM_int_lb hε₁_pos.le))))
  have hΘ_close : |Θ - M_int| ≤ 2 * ε₁ * M_int := by
    have htri := abs_add_le (Θ - Ψ) (Ψ - M_int)
    rw [sub_add_sub_cancel] at htri
    have h1' : |Θ - Ψ| ≤ ε₁ * M_int := by rw [abs_sub_comm, abs_of_nonneg hΨ_sub_Θ_nn]; exact hΨ_sub_Θ_le
    linarith only [htri, h1', hΨ_close]
  have hΘ_le_2M : Θ ≤ 2 * M_int := by nlinarith only [(abs_le.mp hΘ_close).2, hε₁_le14, hM_int_pos]
  -- Step B: Θ vs P_cnt * log x via x_lo = floor(x / log^6 x)
  let x_lo : ℕ := Nat.floor ((x : ℝ) / (Real.log (x : ℝ)) ^ 6)
  have hx_lo_le_real : (x_lo : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 6 := Nat.floor_le (by positivity)
  have hl6_bd : (Real.log (x : ℝ)) ^ 6 ≤ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by
    have h := (div_lt_iff₀ (Real.rpow_pos_of_pos hxpos (1 / 2 : ℝ))).mp hl6_lt
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h.le
  have hx_lo_ge_sq : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x_lo : ℝ) := by
    have hsq_t : (x : ℝ) = (x : ℝ) ^ (1 / 2 : ℝ) * (x : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
    have hdiv_ge : 2 * (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 6 := by
      rw [le_div_iff₀ (by positivity)]; conv_rhs => rw [hsq_t]
      nlinarith [Real.rpow_nonneg hxpos.le (1 / 2 : ℝ)]
    have hfl := Nat.lt_floor_add_one ((x : ℝ) / (Real.log (x : ℝ)) ^ 6)
    have h1' : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
    dsimp only [x_lo]; linarith
  have hx_lo_pos : 0 < x_lo := by
    have : (1 : ℝ) ≤ (x_lo : ℝ) := (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)).trans hx_lo_ge_sq
    exact_mod_cast (show (0 : ℝ) < (x_lo : ℝ) by linarith)
  have hx_lo_le_x : x_lo ≤ x := by
    exact_mod_cast hx_lo_le_real.trans (div_le_self hxpos.le (one_le_pow₀ hL1))
  have hlog_xlo_ge : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ Real.log (x_lo : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hx_lo_ge_sq
    rwa [Real.log_rpow hxpos] at h
  have hlog_diff_le : Real.log (x : ℝ) - Real.log (x_lo : ℝ) ≤ 7 * L2 := by
    have hhalf : (x : ℝ) / (2 * (Real.log (x : ℝ)) ^ 6) ≤ (x_lo : ℝ) := by
      have h1' : (1 : ℝ) ≤ (x : ℝ) / (2 * (Real.log (x : ℝ)) ^ 6) := by
        rw [one_le_div (by positivity)]
        have hx1 : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) := by
          have := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ x by omega) : (1 : ℝ) ≤ (x : ℝ)) (by norm_num : (1 / 2 : ℝ) ≤ 1)
          rwa [Real.rpow_one] at this
        linarith
      have hfl := Nat.lt_floor_add_one ((x : ℝ) / (Real.log (x : ℝ)) ^ 6)
      have heq : (x : ℝ) / (Real.log (x : ℝ)) ^ 6 = 2 * ((x : ℝ) / (2 * (Real.log (x : ℝ)) ^ 6)) := by ring
      dsimp only [x_lo]; linarith
    have hl := Real.log_le_log (by positivity) hhalf
    rw [Real.log_div hxpos.ne' (by positivity), Real.log_mul (by norm_num) (pow_ne_zero 6 hLpos.ne'), Real.log_pow] at hl
    have hl2 : Real.log 2 ≤ L2 := by linarith [Real.log_two_lt_d9, hL2_4]
    push_cast at hl; linarith
  have hΘ_le_PL : Θ ≤ (P_cnt : ℝ) * Real.log (x : ℝ) := by
    dsimp only [Θ, P_cnt]
    calc _ ≤ ∑ _p ∈ (Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ pred p), Real.log (x : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp' := Finset.mem_filter.mp hp
          exact Real.log_le_log (by exact_mod_cast hp'.2.1.pos) (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hPL_sub_Θ : (P_cnt : ℝ) * Real.log (x : ℝ) - Θ ≤
      (x_lo : ℝ) * Real.log (x : ℝ) + (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) * (P_cnt : ℝ) := by
    dsimp only [P_cnt, Θ]
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    have hu : Finset.range (x + 1) = Finset.range (x_lo + 1) ∪ Finset.Ioc x_lo x := by
      ext p; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.range (x_lo + 1)) (Finset.Ioc x_lo x) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega
    have hpart1 : (∑ p ∈ (Finset.range (x_lo + 1)).filter (fun p => Nat.Prime p ∧ pred p), (Real.log (x : ℝ) - Real.log (p : ℝ))) ≤
        (x_lo : ℝ) * Real.log (x : ℝ) := by
      have hsub : (Finset.range (x_lo + 1)).filter (fun p => Nat.Prime p ∧ pred p) ⊆ Finset.Icc 1 x_lo := fun p hp => by
        have hp' := Finset.mem_filter.mp hp
        exact Finset.mem_Icc.mpr ⟨hp'.2.1.one_le, Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1)⟩
      calc _ ≤ ∑ _p ∈ (Finset.range (x_lo + 1)).filter (fun p => Nat.Prime p ∧ pred p), Real.log (x : ℝ) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp1 : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le)
            linarith
        _ = (((Finset.range (x_lo + 1)).filter (fun p => Nat.Prime p ∧ pred p)).card : ℝ) * Real.log (x : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (x_lo : ℝ) * Real.log (x : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_le_card hsub).trans (by simp : (Finset.Icc 1 x_lo).card ≤ x_lo)) hLpos.le
    have hpart2 : (∑ p ∈ (Finset.Ioc x_lo x).filter (fun p => Nat.Prime p ∧ pred p), (Real.log (x : ℝ) - Real.log (p : ℝ))) ≤
        (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) * (((Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ pred p)).card : ℝ) := by
      calc _ ≤ ∑ _p ∈ (Finset.Ioc x_lo x).filter (fun p => Nat.Prime p ∧ pred p), (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hpI := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
            linarith [Real.log_le_log (by exact_mod_cast hx_lo_pos) (by exact_mod_cast hpI.1.le : (x_lo : ℝ) ≤ (p : ℝ))]
        _ = (((Finset.Ioc x_lo x).filter (fun p => Nat.Prime p ∧ pred p)).card : ℝ) * (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((Finset.range (x + 1)).filter (fun p => Nat.Prime p ∧ pred p)).card : ℝ) * (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by linarith [Real.log_le_log (by exact_mod_cast hx_lo_pos : (0 : ℝ) < (x_lo : ℝ)) (by exact_mod_cast hx_lo_le_x : (x_lo : ℝ) ≤ (x : ℝ))])
            exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ fun p hp =>
              Finset.mem_range.mpr (by have := (Finset.mem_Ioc.mp hp).2; omega))
        _ = (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) * _ := by ring
    conv_lhs => rw [hu, Finset.filter_union,
      Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    linarith only [hpart1, hpart2]
  have hxlo_L_le : (x_lo : ℝ) * Real.log (x : ℝ) ≤ ε₁ * M_int := by
    have h1' : (x_lo : ℝ) * Real.log (x : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 5 := by
      have hm := mul_le_mul_of_nonneg_right hx_lo_le_real hLpos.le
      exact hm.trans_eq (by field_simp [hLpos.ne'])
    have hsqL2_le_L : Real.sqrt L2 ≤ Real.log (x : ℝ) := by
      have h1'' : L2 ≤ Real.log (x : ℝ) := by
        linarith only [Real.log_le_sub_one_of_pos hLpos]
      have h2'' : L2 ≤ (Real.log (x : ℝ)) ^ 2 := by nlinarith only [h1'', hL1]
      exact (Real.sqrt_le_sqrt h2'').trans_eq (Real.sqrt_sq hLpos.le)
    have h2' : (x : ℝ) / (Real.log (x : ℝ)) ^ 5 ≤ ε₁ * (cK * c_val * (x : ℝ) / Real.sqrt L2) := by
      have hsqL2_pos : 0 < Real.sqrt L2 := Real.sqrt_pos.mpr (by linarith only [hL2_4])
      have hL4_pos : 0 < (Real.log (x : ℝ)) ^ 4 := pow_pos hLpos 4
      have hdiv_le : 1 / (Real.log (x : ℝ)) ^ 5 ≤ (1 / (Real.log (x : ℝ)) ^ 4) / Real.sqrt L2 := by
        rw [div_div]
        refine one_div_le_one_div_of_le (mul_pos hL4_pos hsqL2_pos) ?_
        have hpow5 : (Real.log (x : ℝ)) ^ 5 = (Real.log (x : ℝ)) ^ 4 * Real.log (x : ℝ) := by ring
        rw [hpow5]; exact mul_le_mul_of_nonneg_left hsqL2_le_L hL4_pos.le
      have hmul' := mul_le_mul_of_nonneg_left hdiv_le hxpos.le
      have hmul'' := mul_le_mul_of_nonneg_right hl5_lt.le (div_nonneg hxpos.le hsqL2_pos.le)
      calc (x : ℝ) / (Real.log (x : ℝ)) ^ 5
          = (x : ℝ) * (1 / (Real.log (x : ℝ)) ^ 5) := by ring
        _ ≤ (x : ℝ) * ((1 / (Real.log (x : ℝ)) ^ 4) / Real.sqrt L2) := hmul'
        _ = (1 / (Real.log (x : ℝ)) ^ 4) * ((x : ℝ) / Real.sqrt L2) := by ring
        _ ≤ (ε₁ * (cK * c_val)) * ((x : ℝ) / Real.sqrt L2) := hmul''
        _ = ε₁ * (cK * c_val * (x : ℝ) / Real.sqrt L2) := by ring
    exact h1'.trans (h2'.trans (mul_le_mul_of_nonneg_left hM_int_lb hε₁_pos.le))
  have hP_upper : (P_cnt : ℝ) ≤ 6 * M_int / Real.log (x : ℝ) := by
    have hlow : (P_cnt : ℝ) * Real.log (x_lo : ℝ) ≤ Θ + (x_lo : ℝ) * Real.log (x : ℝ) := by linarith only [hPL_sub_Θ]
    have hm := mul_le_mul_of_nonneg_left hlog_xlo_ge (Nat.cast_nonneg P_cnt)
    have h3' : (P_cnt : ℝ) * Real.log (x : ℝ) ≤ 2 * (Θ + (x_lo : ℝ) * Real.log (x : ℝ)) := by linarith only [hlow, hm]
    rw [le_div_iff₀ hLpos]
    nlinarith only [h3', hΘ_le_2M, hxlo_L_le, hε₁_le14, hM_int_pos]
  have hPL_sub_Θ_bd : (P_cnt : ℝ) * Real.log (x : ℝ) - Θ ≤ 2 * ε₁ * M_int := by
    have hprod2 : (Real.log (x : ℝ) - Real.log (x_lo : ℝ)) * (P_cnt : ℝ) ≤
        (42 * L2 / Real.log (x : ℝ)) * M_int := by
      have hm := mul_le_mul hlog_diff_le hP_upper (Nat.cast_nonneg _) (by linarith only [hL2_4])
      exact hm.trans_eq (by ring)
    have hprod3 : (42 * L2 / Real.log (x : ℝ)) * M_int ≤ ε₁ * M_int :=
      mul_le_mul_of_nonneg_right hrat_lt.le hM_int_pos.le
    linarith only [hPL_sub_Θ, hxlo_L_le, hprod2, hprod3]
  have hPL_close : |(P_cnt : ℝ) * Real.log (x : ℝ) - M_int| ≤ 4 * ε₁ * M_int := by
    have htri := abs_add_le ((P_cnt : ℝ) * Real.log (x : ℝ) - Θ) (Θ - M_int)
    rw [sub_add_sub_cancel] at htri
    have h1' : |(P_cnt : ℝ) * Real.log (x : ℝ) - Θ| ≤ 2 * ε₁ * M_int := by
      rw [abs_of_nonneg (by linarith only [hΘ_le_PL])]; exact hPL_sub_Θ_bd
    linarith only [htri, h1', hΘ_close]
  have hP_close_div : |(P_cnt : ℝ) - M_int / Real.log (x : ℝ)| ≤ 4 * ε₁ * (M_int / Real.log (x : ℝ)) := by
    have hfac : |(P_cnt : ℝ) - M_int / Real.log (x : ℝ)| * Real.log (x : ℝ) =
        |(P_cnt : ℝ) * Real.log (x : ℝ) - M_int| := by
      calc |(P_cnt : ℝ) - M_int / Real.log (x : ℝ)| * Real.log (x : ℝ)
          = |(P_cnt : ℝ) - M_int / Real.log (x : ℝ)| * |Real.log (x : ℝ)| := by rw [abs_of_pos hLpos]
        _ = |((P_cnt : ℝ) - M_int / Real.log (x : ℝ)) * Real.log (x : ℝ)| := (abs_mul _ _).symm
        _ = |(P_cnt : ℝ) * Real.log (x : ℝ) - M_int| := by rw [sub_mul, div_mul_cancel₀ _ hLpos.ne']
    rw [show 4 * ε₁ * (M_int / Real.log (x : ℝ)) = (4 * ε₁ * M_int) / Real.log (x : ℝ) by ring,
      le_div_iff₀ hLpos, hfac]
    exact hPL_close
  -- Step C: replace x / log x with pi x via grh_pi_asymp
  have hpi_close : |(KcOmegaWindowPoisson.pi x : ℝ) - (x : ℝ) / Real.log (x : ℝ)| ≤ ε₁ * ((x : ℝ) / Real.log (x : ℝ)) :=
    hx_pi.2 x hx_pi'
  let fac : ℝ := c_val * Real.exp (-L2) * L2 ^ r' / (Nat.factorial r' : ℝ)
  have hfac_pos : 0 < fac := by positivity
  have hM_cnt_eq : M_cnt = (KcOmegaWindowPoisson.pi x : ℝ) * fac := by dsimp only [M_cnt, fac]; ring
  have hM_div_eq : M_int / Real.log (x : ℝ) = ((x : ℝ) / Real.log (x : ℝ)) * fac := by dsimp only [M_int, fac]; ring
  have hM_diff : |M_cnt - M_int / Real.log (x : ℝ)| ≤ ε₁ * (M_int / Real.log (x : ℝ)) := by
    rw [hM_cnt_eq, hM_div_eq, ← sub_mul, abs_mul, abs_of_pos hfac_pos]
    calc |(KcOmegaWindowPoisson.pi x : ℝ) - (x : ℝ) / Real.log (x : ℝ)| * fac
        ≤ (ε₁ * ((x : ℝ) / Real.log (x : ℝ))) * fac := mul_le_mul_of_nonneg_right hpi_close hfac_pos.le
      _ = ε₁ * (((x : ℝ) / Real.log (x : ℝ)) * fac) := by ring
  have hMdiv_pos : 0 < M_int / Real.log (x : ℝ) := div_pos hM_int_pos hLpos
  have hM_div_le_cnt : (3 / 4 : ℝ) * (M_int / Real.log (x : ℝ)) ≤ M_cnt := by
    have hlow := (abs_le.mp hM_diff).1
    nlinarith only [hlow, hε₁_le14, hMdiv_pos]
  have hfinal : |(P_cnt : ℝ) - M_cnt| ≤ 5 * ε₁ * (M_int / Real.log (x : ℝ)) := by
    have htri := abs_add_le ((P_cnt : ℝ) - M_int / Real.log (x : ℝ)) (M_int / Real.log (x : ℝ) - M_cnt)
    rw [sub_add_sub_cancel] at htri
    rw [abs_sub_comm] at hM_diff
    linarith only [htri, hP_close_div, hM_diff]
  have h5_le : 5 * ε₁ * (M_int / Real.log (x : ℝ)) ≤ ε * M_cnt := by
    nlinarith only [hM_div_le_cnt, hε₁_leε, hMdiv_pos, hε]
  exact hfinal.trans h5_le

end

end KcOmegaWindowPoissonHelpers
