import Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars.GranvilleSoundararajanMajor

/-!
# Sieve, Exponential-Sum Spacing, and Prime Shell Toolkit for Granville–Soundararajan

Provides the analytic and combinatorial tools for the minor-arc and major-arc-tail bounds:
1. `distToInt`, `four_mul_distToInt_le_norm_one_sub_exp`, and `norm_sum_inv_mul_exp_le`
   (Abel summation bound for `∑_{m=A+1}^B e(m θ) / m`).
2. `sum_min_inv_dist_le_of_separated` (bucket-injection spacing lemma for `∑_{d ∈ S} min(A, B / ‖d α‖)`).
3. `dirichlet_approx` (Dirichlet's pigeonhole approximation theorem).
4. `exists_dyadic_prime_inv_bounds`, `sum_inv_primes_dyadic_range_ge`,
   `sum_sq_dyadic_prime_inv_le` (from `Chebyshev.tendsto_theta_div_atTop`).
5. `sieve_no_prime_in_interval_le` (Set A Euler-product sieve bound).
-/

namespace Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars

noncomputable section

open Complex Real Filter Topology BigOperators
open scoped Classical

section DistToIntAndExpSum

/-- Distance from a real number to the nearest integer. -/
def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

lemma distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

lemma distToInt_le_half (x : ℝ) : distToInt x ≤ 1 / 2 := abs_sub_round x

lemma distToInt_le_abs_sub_int (x : ℝ) (k : ℤ) : distToInt x ≤ |x - (k : ℝ)| := by
  dsimp [distToInt]
  by_cases hk : k = round x
  · rw [hk]
  · have h1 : (1 : ℝ) ≤ |(k : ℝ) - (round x : ℝ)| := by
      have : k - round x ≠ 0 := sub_ne_zero.mpr hk
      have h2 : (1 : ℝ) ≤ |((k - round x : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs this
      simpa [Int.cast_sub] using h2
    have htri : |(k : ℝ) - (round x : ℝ)| ≤ |x - (k : ℝ)| + |x - (round x : ℝ)| := by
      have : (k : ℝ) - (round x : ℝ) = (x - (round x : ℝ)) - (x - (k : ℝ)) := by ring
      rw [this]
      linarith [abs_sub (x - (round x : ℝ)) (x - (k : ℝ))]
    have hhalf := abs_sub_round x
    linarith

lemma distToInt_add_int (x : ℝ) (k : ℤ) : distToInt (x + (k : ℝ)) = distToInt x := by
  dsimp [distToInt]
  rw [round_add_intCast]
  push_cast
  ring_nf

lemma distToInt_sub_int (x : ℝ) (k : ℤ) : distToInt (x - (k : ℝ)) = distToInt x := by
  have h := distToInt_add_int x (-k)
  simpa [sub_eq_add_neg] using h

lemma distToInt_add_ge (x y : ℝ) : distToInt x - |y| ≤ distToInt (x + y) := by
  have h1 : distToInt x ≤ |x - (round (x + y) : ℝ)| := distToInt_le_abs_sub_int x (round (x + y))
  have h2 : |x - (round (x + y) : ℝ)| ≤ |(x + y) - (round (x + y) : ℝ)| + |y| := by
    have : x - (round (x + y) : ℝ) = ((x + y) - (round (x + y) : ℝ)) - y := by ring
    rw [this]
    exact abs_sub _ _
  dsimp [distToInt] at h1 ⊢
  linarith

lemma distToInt_eq_abs_of_abs_le_half {x : ℝ} (hx : |x| ≤ 1 / 2) : distToInt x = |x| := by
  apply le_antisymm
  · have h := distToInt_le_abs_sub_int x 0
    simpa using h
  · dsimp [distToInt]
    by_cases hk : round x = 0
    · simp [hk]
    · have h1 : (1 : ℝ) ≤ |(round x : ℝ)| := by
        exact_mod_cast Int.one_le_abs hk
      have htri : |(round x : ℝ)| - |x| ≤ |x - (round x : ℝ)| := by
        have := abs_sub_abs_le_abs_sub (round x : ℝ) x
        rw [abs_sub_comm] at this
        exact this
      linarith

lemma distToInt_rat_ge {a : ℤ} {r : ℕ} (hr : 1 ≤ r) (hcop : Nat.Coprime a.natAbs r)
    {d : ℤ} (hndvd : ¬ (r : ℤ) ∣ d) :
    (1 : ℝ) / (r : ℝ) ≤ distToInt ((d : ℝ) * (a : ℝ) / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  dsimp [distToInt]
  let k : ℤ := round ((d : ℝ) * (a : ℝ) / (r : ℝ))
  have hdiff : (d : ℝ) * (a : ℝ) / (r : ℝ) - (k : ℝ) = ((d * a - k * (r : ℤ) : ℤ) : ℝ) / (r : ℝ) := by
    push_cast; field_simp [hr_pos.ne']
  rw [hdiff, abs_div, abs_of_pos hr_pos]
  have hne : d * a - k * (r : ℤ) ≠ 0 := by
    intro h0
    have hdvd : (r : ℤ) ∣ d * a := ⟨k, by linarith⟩
    have hcopZ : IsCoprime (r : ℤ) a := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd, Int.natAbs_natCast, Nat.gcd_comm]
      exact hcop
    exact hndvd (hcopZ.dvd_of_dvd_mul_right hdvd)
  have hge1 : (1 : ℝ) ≤ |((d * a - k * (r : ℤ) : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  exact div_le_div_of_nonneg_right hge1 hr_pos.le

lemma four_mul_distToInt_le_norm_one_sub_exp (θ : ℝ) :
    4 * distToInt θ ≤ ‖(1 : ℂ) - Complex.exp (2 * Real.pi * (θ : ℂ) * Complex.I)‖ := by
  let u : ℝ := θ - (round θ : ℝ)
  have hu_abs : |u| = distToInt θ := rfl
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round θ
  have hexp_eq : Complex.exp (2 * Real.pi * (θ : ℂ) * Complex.I) =
      Complex.exp (2 * Real.pi * (u : ℂ) * Complex.I) := by
    have hθ : (θ : ℂ) = (u : ℂ) + ((round θ : ℤ) : ℂ) := by dsimp [u]; push_cast; ring
    rw [hθ]
    have hsplit : 2 * (Real.pi : ℂ) * ((u : ℂ) + ((round θ : ℤ) : ℂ)) * Complex.I =
        2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I +
          ((round θ : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hexp_eq]
  have hfac : (1 : ℂ) - Complex.exp (2 * Real.pi * (u : ℂ) * Complex.I) =
      Complex.exp ((Real.pi * u : ℝ) * Complex.I) *
        (-2 * Complex.I * ((Real.sin (Real.pi * u) : ℝ) : ℂ)) := by
    have h1 : Complex.exp ((Real.pi * u : ℝ) * Complex.I) *
        Complex.exp (-((Real.pi * u : ℝ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h2 : Complex.exp ((Real.pi * u : ℝ) * Complex.I) *
        Complex.exp ((Real.pi * u : ℝ) * Complex.I) =
        Complex.exp (2 * Real.pi * (u : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hsin : Complex.exp (-((Real.pi * u : ℝ) * Complex.I)) -
        Complex.exp ((Real.pi * u : ℝ) * Complex.I) =
        -2 * Complex.I * ((Real.sin (Real.pi * u) : ℝ) : ℂ) := by
      rw [show -((Real.pi * u : ℝ) * Complex.I) = ((-(Real.pi * u) : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg,
        Complex.sin_neg, Complex.ofReal_sin]
      ring
    calc
      (1 : ℂ) - Complex.exp (2 * Real.pi * (u : ℂ) * Complex.I)
        = Complex.exp ((Real.pi * u : ℝ) * Complex.I) *
            (Complex.exp (-((Real.pi * u : ℝ) * Complex.I)) -
              Complex.exp ((Real.pi * u : ℝ) * Complex.I)) := by
            rw [mul_sub, h1, h2]
      _ = Complex.exp ((Real.pi * u : ℝ) * Complex.I) *
            (-2 * Complex.I * ((Real.sin (Real.pi * u) : ℝ) : ℂ)) := by rw [hsin]
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsin_abs : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    by_cases h0 : 0 ≤ u
    · rw [abs_of_nonneg h0, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, abs_of_nonneg h0])
    · push Not at h0
      rw [abs_of_neg h0]
      have hnn : 0 ≤ Real.sin (Real.pi * (-u)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos, abs_of_neg h0])
      have hsin_eq : Real.sin (Real.pi * u) = -Real.sin (Real.pi * (-u)) := by
        rw [mul_neg, Real.sin_neg, neg_neg]
      rw [hsin_eq, abs_neg, abs_of_nonneg hnn]
  rw [hsin_abs]
  have hmul_sin := Real.mul_le_sin (by positivity : (0 : ℝ) ≤ Real.pi * |u|)
    (by nlinarith [Real.pi_pos, hu_le])
  have h4 : 2 * (2 / Real.pi * (Real.pi * |u|)) = 4 * |u| := by
    field_simp [Real.pi_pos.ne']; ring
  rw [← hu_abs]
  linarith

lemma norm_sum_inv_mul_exp_le (A B : ℕ) (θ : ℝ) (hθ : 0 < distToInt θ) :
    ‖∑ m ∈ Finset.Icc (A + 1) B,
        ((1 / (m : ℝ) : ℝ) : ℂ) * Complex.exp (2 * Real.pi * (m : ℂ) * (θ : ℂ) * Complex.I)‖ ≤
      1 / (2 * ((A + 1 : ℕ) : ℝ) * distToInt θ) := by
  by_cases hAB : B < A + 1
  · have hemp : Finset.Icc (A + 1) B = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity
  · push Not at hAB
    let w : ℂ := Complex.exp (2 * Real.pi * (θ : ℂ) * Complex.I)
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]
      rw [show 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    have h1w_ge : 4 * distToInt θ ≤ ‖(1 : ℂ) - w‖ := four_mul_distToInt_le_norm_one_sub_exp θ
    have h1w_pos : 0 < ‖(1 : ℂ) - w‖ := by linarith
    have hw_ne1 : w ≠ 1 := by
      intro h1; rw [h1, sub_self, norm_zero] at h1w_pos; exact lt_irrefl 0 h1w_pos
    have hexp_pow : ∀ m : ℕ, Complex.exp (2 * Real.pi * (m : ℂ) * (θ : ℂ) * Complex.I) = w ^ m := by
      intro m; dsimp [w]; rw [← Complex.exp_nat_mul]; congr 1; ring
    simp_rw [hexp_pow]
    let T : ℕ → ℂ := fun M => ∑ m ∈ Finset.Icc (A + 1) M, w ^ m
    have hT_le : ∀ M : ℕ, ‖T M‖ ≤ 1 / (2 * distToInt θ) := by
      intro M
      by_cases hM : M < A + 1
      · have hemp : Finset.Icc (A + 1) M = ∅ := Finset.Icc_eq_empty (by omega)
        dsimp [T]; rw [hemp, Finset.sum_empty, norm_zero]; positivity
      · push Not at hM
        have hgeom : T M * (1 - w) = w ^ (A + 1) * (1 - w ^ (M - A)) := by
          dsimp [T]
          have hIco : Finset.Icc (A + 1) M = Finset.Ico (A + 1) (M + 1) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
          rw [hIco, Finset.sum_Ico_eq_sum_range]
          have hsub : M + 1 - (A + 1) = M - A := by omega
          rw [hsub]
          have hfac : ∑ k ∈ Finset.range (M - A), w ^ (A + 1 + k) =
              w ^ (A + 1) * ∑ k ∈ Finset.range (M - A), w ^ k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => pow_add w (A + 1) k
          rw [hfac, mul_assoc, geom_sum_mul_neg w (M - A)]
        have hnorm_eq : ‖T M‖ * ‖1 - w‖ = ‖1 - w ^ (M - A)‖ := by
          have := congrArg norm hgeom
          rw [norm_mul, norm_mul, norm_pow, hw_norm, one_pow, one_mul] at this
          exact this
        have hle2 : ‖1 - w ^ (M - A)‖ ≤ 2 := by
          calc
            ‖1 - w ^ (M - A)‖ ≤ ‖(1 : ℂ)‖ + ‖w ^ (M - A)‖ := norm_sub_le _ _
            _ = 2 := by rw [norm_one, norm_pow, hw_norm, one_pow]; norm_num
        rw [le_div_iff₀ (by positivity)]
        nlinarith [norm_nonneg (T M)]
    have hsbp : ∀ M : ℕ, A + 1 ≤ M →
        ∑ m ∈ Finset.Icc (A + 1) M, ((1 / (m : ℝ) : ℝ) : ℂ) * w ^ m =
          ((1 / (M : ℝ) : ℝ) : ℂ) * T M +
          ∑ m ∈ Finset.Icc (A + 1) (M - 1),
            (((1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * T m := by
      intro M hM
      induction M with
      | zero => omega
      | succ k ih =>
        rcases eq_or_lt_of_le hM with h_eq | hlt
        · have hemp : Finset.Icc (A + 1) (k + 1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
          rw [hemp, Finset.sum_empty, add_zero, ← h_eq]
          simp [T]
        · rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]
          have hsub : k + 1 - 1 = k := by omega
          rw [hsub]
          have hsplit_s : ∑ m ∈ Finset.Icc (A + 1) k,
                (((1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * T m =
              (∑ m ∈ Finset.Icc (A + 1) (k - 1),
                (((1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * T m) +
              (((1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * T k := by
            have hk_eq : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk_eq]
            rw [Finset.sum_Icc_succ_top (by omega), ← hk_eq]
          rw [hsplit_s]
          have hT_step : T (k + 1) = T k + w ^ (k + 1) := by
            dsimp [T]; rw [Finset.sum_Icc_succ_top (by omega)]
          rw [hT_step]
          push_cast; ring
    rw [hsbp B hAB]
    have htele : (1 : ℝ) / (B : ℝ) +
        ∑ m ∈ Finset.Icc (A + 1) (B - 1), (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
        1 / ((A + 1 : ℕ) : ℝ) := by
      have haux : ∀ M : ℕ, A + 1 ≤ M →
          (1 : ℝ) / (M : ℝ) +
            ∑ m ∈ Finset.Icc (A + 1) (M - 1), (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
          1 / ((A + 1 : ℕ) : ℝ) := by
        intro M hM
        induction M with
        | zero => omega
        | succ k ih =>
          rcases eq_or_lt_of_le hM with h_eq | hlt
          · have hemp : Finset.Icc (A + 1) (k + 1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
            rw [hemp, Finset.sum_empty, add_zero, h_eq]
          · have hsub : k + 1 - 1 = k := by omega
            rw [hsub]
            have hsplit_s : ∑ m ∈ Finset.Icc (A + 1) k, (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
                (∑ m ∈ Finset.Icc (A + 1) (k - 1), (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))) +
                (1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ)) := by
              have hk_eq : k = (k - 1) + 1 := by omega
              conv_lhs => rw [hk_eq]
              rw [Finset.sum_Icc_succ_top (by omega), ← hk_eq]
            rw [hsplit_s]
            have hk := ih (by omega)
            linarith
      exact haux B hAB
    have hnorm1 : ‖((1 / (B : ℝ) : ℝ) : ℂ) * T B‖ ≤ (1 / (B : ℝ)) * (1 / (2 * distToInt θ)) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hT_le B) (by positivity)
    have hnorm2 : ‖∑ m ∈ Finset.Icc (A + 1) (B - 1),
          (((1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * T m‖ ≤
        (∑ m ∈ Finset.Icc (A + 1) (B - 1), (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))) *
          (1 / (2 * distToInt θ)) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
      have hdiff_nn : 0 ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        have : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 / (m : ℝ) :=
          one_div_le_one_div_of_le hm_pos (by exact_mod_cast Nat.le_succ m)
        linarith
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_nn]
      exact mul_le_mul_of_nonneg_left (hT_le m) hdiff_nn
    calc
      ‖((1 / (B : ℝ) : ℝ) : ℂ) * T B +
          ∑ m ∈ Finset.Icc (A + 1) (B - 1),
            (((1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * T m‖
        ≤ ‖((1 / (B : ℝ) : ℝ) : ℂ) * T B‖ +
          ‖∑ m ∈ Finset.Icc (A + 1) (B - 1),
            (((1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ)) * T m‖ := norm_add_le _ _
      _ ≤ ((1 : ℝ) / (B : ℝ) +
            ∑ m ∈ Finset.Icc (A + 1) (B - 1), (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ))) *
          (1 / (2 * distToInt θ)) := by linarith
      _ = (1 / ((A + 1 : ℕ) : ℝ)) * (1 / (2 * distToInt θ)) := by rw [htele]
      _ = 1 / (2 * ((A + 1 : ℕ) : ℝ) * distToInt θ) := by ring

end DistToIntAndExpSum

section SpacingAndDirichletApprox

lemma sum_min_inv_dist_le_of_separated {α A_val B_val η : ℝ} (hη0 : 0 < η) (hη12 : η ≤ 1 / 2)
    (hA : 0 ≤ A_val) (hB : 0 ≤ B_val) {S : Finset ℕ}
    (hsep : ∀ d₁ ∈ S, ∀ d₂ ∈ S, d₁ ≠ d₂ → η ≤ distToInt (((d₁ : ℤ) - (d₂ : ℤ) : ℝ) * α)) :
    ∑ d ∈ S, (if distToInt ((d : ℝ) * α) = 0 then A_val
        else min A_val (B_val / distToInt ((d : ℝ) * α))) ≤
      2 * A_val + 2 * (B_val / η) * (Real.log (1 / η) + 2) := by
  let u : ℕ → ℝ := fun d => (d : ℝ) * α - (round ((d : ℝ) * α) : ℝ)
  let bucket : ℕ → ℤ := fun d => ⌊u d / η⌋
  have hbucket_inj : Set.InjOn bucket (S : Set ℕ) := by
    intro d₁ hd₁ d₂ hd₂ hbeq
    by_contra hne
    have h1 := Int.floor_le (u d₁ / η)
    have h2 := Int.lt_floor_add_one (u d₁ / η)
    have h3 := Int.floor_le (u d₂ / η)
    have h4 := Int.lt_floor_add_one (u d₂ / η)
    dsimp [bucket] at hbeq
    rw [hbeq] at h1 h2
    have hdiff_div : |u d₁ / η - u d₂ / η| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have hdiff_u : |u d₁ - u d₂| < η := by
      have : |u d₁ - u d₂| = |u d₁ / η - u d₂ / η| * η := by
        calc |u d₁ - u d₂| = |(u d₁ / η - u d₂ / η) * η| := by
                congr 1; field_simp [hη0.ne']
          _ = |u d₁ / η - u d₂ / η| * |η| := abs_mul _ _
          _ = |u d₁ / η - u d₂ / η| * η := by rw [abs_of_pos hη0]
      rw [this]
      nlinarith
    have hsep12 := hsep d₁ hd₁ d₂ hd₂ hne
    have hdist_le : distToInt (((d₁ : ℤ) - (d₂ : ℤ) : ℝ) * α) ≤ |u d₁ - u d₂| := by
      have heq : ((d₁ : ℤ) - (d₂ : ℤ) : ℝ) * α -
          ((round ((d₁ : ℝ) * α) - round ((d₂ : ℝ) * α) : ℤ) : ℝ) = u d₁ - u d₂ := by
        dsimp [u]; push_cast; ring
      rw [← heq]
      exact distToInt_le_abs_sub_int _ _
    linarith
  let K : ℕ := ⌊1 / (2 * η)⌋₊ + 1
  have hK1 : 1 ≤ K := by omega
  have hK_le : (K : ℝ) ≤ 1 / η := by
    dsimp [K]
    have h1 : (⌊1 / (2 * η)⌋₊ : ℝ) ≤ 1 / (2 * η) := Nat.floor_le (by positivity)
    have h2 : (1 : ℝ) ≤ 1 / (2 * η) := by rw [one_le_div (by positivity)]; linarith
    push_cast
    have h3 : 1 / (2 * η) + 1 / (2 * η) = 1 / η := by field_simp [hη0.ne']; ring
    linarith
  let f : ℤ → ℝ := fun b =>
    if b = 0 ∨ b = -1 then A_val
    else if 1 ≤ b then B_val / ((b : ℝ) * η)
    else B_val / (((-b - 1 : ℤ) : ℝ) * η)
  have hf_nn : ∀ b : ℤ, 0 ≤ f b := by
    intro b
    dsimp [f]
    split_ifs with h1 h2
    · exact hA
    · have hb : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < b)
      positivity
    · have hb : (0 : ℝ) < ((-b - 1 : ℤ) : ℝ) := by
        push Not at h1 h2
        exact_mod_cast (by omega : (0 : ℤ) < -b - 1)
      positivity
  have hterm_le : ∀ d ∈ S,
      (if distToInt ((d : ℝ) * α) = 0 then A_val
        else min A_val (B_val / distToInt ((d : ℝ) * α))) ≤ f (bucket d) := by
    intro d _
    dsimp [f]
    by_cases hb01 : bucket d = 0 ∨ bucket d = -1
    · simp only [hb01, ↓reduceIte]
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
    · simp only [hb01, ↓reduceIte]
      by_cases hb1 : 1 ≤ bucket d
      · simp only [hb1, ↓reduceIte]
        have h1 : (bucket d : ℝ) * η ≤ u d := (le_div_iff₀ hη0).mp (Int.floor_le (u d / η))
        have hpos : 0 < (bucket d : ℝ) * η :=
          mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < bucket d)) hη0
        have hdist_ge : (bucket d : ℝ) * η ≤ distToInt ((d : ℝ) * α) := by
          change (bucket d : ℝ) * η ≤ |u d|
          rw [abs_of_pos (lt_of_lt_of_le hpos h1)]
          exact h1
        have hne0 : distToInt ((d : ℝ) * α) ≠ 0 := ne_of_gt (lt_of_lt_of_le hpos hdist_ge)
        simp only [hne0, ↓reduceIte]
        exact (min_le_right _ _).trans (div_le_div_of_nonneg_left hB hpos hdist_ge)
      · simp only [hb1, ↓reduceIte]
        have h2 : u d < ((bucket d : ℝ) + 1) * η := (div_lt_iff₀ hη0).mp (Int.lt_floor_add_one (u d / η))
        have hpos : 0 < ((-bucket d - 1 : ℤ) : ℝ) * η :=
          mul_pos (by exact_mod_cast (by omega : (0 : ℤ) < -bucket d - 1)) hη0
        have hdist_ge : ((-bucket d - 1 : ℤ) : ℝ) * η ≤ distToInt ((d : ℝ) * α) := by
          change ((-bucket d - 1 : ℤ) : ℝ) * η ≤ |u d|
          have hneg : u d < 0 := lt_trans h2 (by
            have : (bucket d : ℝ) + 1 ≤ -1 := by exact_mod_cast (by omega : bucket d + 1 ≤ -1)
            nlinarith)
          rw [abs_of_neg hneg]
          push_cast; linarith
        have hne0 : distToInt ((d : ℝ) * α) ≠ 0 := ne_of_gt (lt_of_lt_of_le hpos hdist_ge)
        simp only [hne0, ↓reduceIte]
        exact (min_le_right _ _).trans (div_le_div_of_nonneg_left hB hpos hdist_ge)
  have hmaps : ∀ d ∈ S, bucket d ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) (K : ℤ) := by
    intro d _
    have hu_abs : |u d| ≤ 1 / 2 := abs_sub_round _
    have hdiv_le : u d / η ≤ 1 / (2 * η) := by
      have : u d ≤ 1 / 2 := (abs_le.mp hu_abs).2
      calc
        u d / η ≤ (1 / 2) / η := div_le_div_of_nonneg_right this hη0.le
        _ = 1 / (2 * η) := by ring
    have hdiv_ge : -(1 / (2 * η)) ≤ u d / η := by
      have : -(1 / 2) ≤ u d := (abs_le.mp hu_abs).1
      calc
        -(1 / (2 * η)) = (-(1 / 2)) / η := by ring
        _ ≤ u d / η := div_le_div_of_nonneg_right this hη0.le
    have hup : bucket d ≤ (K : ℤ) := by
      have h1 : (bucket d : ℝ) ≤ 1 / (2 * η) := (Int.floor_le _).trans hdiv_le
      have h2 : 1 / (2 * η) < (K : ℝ) := by
        dsimp [K]; push_cast; exact Nat.lt_floor_add_one _
      exact_mod_cast (lt_of_le_of_lt h1 h2).le
    have hlo : -((K + 1 : ℕ) : ℤ) ≤ bucket d := by
      have h1 : -(1 / (2 * η)) - 1 < (bucket d : ℝ) := by
        have := Int.lt_floor_add_one (u d / η)
        linarith
      have h2 : 1 / (2 * η) < (K : ℝ) := by
        dsimp [K]; push_cast; exact Nat.lt_floor_add_one _
      have h3 : -((K + 1 : ℕ) : ℝ) < (bucket d : ℝ) := by
        push_cast; linarith
      exact_mod_cast h3.le
    exact Finset.mem_Icc.mpr ⟨hlo, hup⟩
  have hsum_img : ∑ d ∈ S, f (bucket d) ≤
      ∑ b ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) (K : ℤ), f b := by
    rw [← Finset.sum_image (fun d₁ hd₁ d₂ hd₂ h => hbucket_inj hd₁ hd₂ h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => hf_nn b)
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨d, hd, rfl⟩
    exact hmaps d hd
  have hsum_all : ∑ b ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) (K : ℤ), f b =
      2 * A_val + 2 * (B_val / η) * ∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (j : ℝ) := by
    let S0 : Finset ℤ := {-1, 0}
    let Spos : Finset ℤ := Finset.Icc 1 (K : ℤ)
    let Sneg : Finset ℤ := Finset.Icc (-((K + 1 : ℕ) : ℤ)) (-2)
    have hunion : Finset.Icc (-((K + 1 : ℕ) : ℤ)) (K : ℤ) = S0 ∪ Spos ∪ Sneg := by
      ext b; simp only [S0, Spos, Sneg, Finset.mem_Icc, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      omega
    have hd1 : Disjoint S0 Spos := Finset.disjoint_left.mpr fun b hb1 hb2 => by
      simp only [S0, Spos, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hb1 hb2
      omega
    have hd2 : Disjoint (S0 ∪ Spos) Sneg := Finset.disjoint_left.mpr fun b hb1 hb2 => by
      simp only [S0, Spos, Sneg, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Icc] at hb1 hb2
      omega
    rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
    have hS0 : ∑ b ∈ S0, f b = 2 * A_val := by
      have hne : (-1 : ℤ) ≠ 0 := by norm_num
      dsimp [S0]
      rw [Finset.sum_pair hne]
      simp only [f, or_true, true_or, ite_true]
      ring
    have hSpos : ∑ b ∈ Spos, f b = (B_val / η) * ∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun b => b.toNat) ?_ ?_ ?_ ?_
      · intro b hb
        simp only [Spos, Finset.mem_Icc] at hb ⊢
        omega
      · intro b₁ hb₁ b₂ hb₂ heq
        simp only [Spos, Finset.mem_coe, Finset.mem_Icc] at hb₁ hb₂
        dsimp only at heq
        omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_Icc] at hj
        exact ⟨(j : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.toNat_natCast j⟩
      · intro b hb
        simp only [Spos, Finset.mem_Icc] at hb
        have hnot : ¬ (b = 0 ∨ b = -1) := by omega
        dsimp [f]
        simp only [hnot, hb.1, ↓reduceIte]
        have hcoe : ((b.toNat : ℕ) : ℝ) = (b : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [hcoe]; ring
    have hSneg : ∑ b ∈ Sneg, f b = (B_val / η) * ∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (j : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij (fun b => (-b - 1).toNat) ?_ ?_ ?_ ?_
      · intro b hb
        simp only [Sneg, Finset.mem_Icc] at hb ⊢
        omega
      · intro b₁ hb₁ b₂ hb₂ heq
        simp only [Sneg, Finset.mem_coe, Finset.mem_Icc] at hb₁ hb₂
        dsimp only at heq
        omega
      · intro j hj
        simp only [Finset.mem_coe, Finset.mem_Icc] at hj
        exact ⟨-((j : ℤ) + 1), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by dsimp only; omega⟩
      · intro b hb
        simp only [Sneg, Finset.mem_Icc] at hb
        have hnot1 : ¬ (b = 0 ∨ b = -1) := by omega
        have hnot2 : ¬ (1 ≤ b) := by omega
        dsimp [f]
        simp only [hnot1, hnot2, ↓reduceIte]
        have hcoe : (((-b - 1).toNat : ℕ) : ℝ) = ((-b - 1 : ℤ) : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [hcoe]; ring
    rw [hS0, hSpos, hSneg]; ring
  have hharm := sum_inv_Icc_le_log_add_one K hK1
  have hlogK : Real.log (K : ℝ) ≤ Real.log (1 / η) :=
    Real.log_le_log (Nat.cast_pos.mpr hK1) hK_le
  calc
    ∑ d ∈ S, (if distToInt ((d : ℝ) * α) = 0 then A_val
        else min A_val (B_val / distToInt ((d : ℝ) * α)))
      ≤ ∑ d ∈ S, f (bucket d) := Finset.sum_le_sum hterm_le
    _ ≤ ∑ b ∈ Finset.Icc (-((K + 1 : ℕ) : ℤ)) (K : ℤ), f b := hsum_img
    _ = 2 * A_val + 2 * (B_val / η) * ∑ j ∈ Finset.Icc 1 K, (1 : ℝ) / (j : ℝ) := hsum_all
    _ ≤ 2 * A_val + 2 * (B_val / η) * (Real.log (1 / η) + 2) := by
        have hnn : 0 ≤ 2 * (B_val / η) := by positivity
        nlinarith

lemma dirichlet_approx (α : ℝ) {Q : ℕ} (hQ : 1 ≤ Q) :
    ∃ (r : ℕ) (a : ℤ), 1 ≤ r ∧ r ≤ Q ∧ Nat.Coprime a.natAbs r ∧
      |α - (a : ℝ) / (r : ℝ)| ≤ 1 / ((r : ℝ) * (Q : ℝ)) := by
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  let phi : Fin (Q + 1) → Fin Q := fun k =>
    ⟨⌊(Q : ℝ) * Int.fract ((k.1 : ℝ) * α)⌋₊, by
      have hlt : (Q : ℝ) * Int.fract ((k.1 : ℝ) * α) < (Q : ℝ) := by
        have h1 : Int.fract ((k.1 : ℝ) * α) < 1 := Int.fract_lt_one _
        nlinarith
      exact (Nat.floor_lt (by positivity)).mpr hlt⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨k₁, k₂, hne, hphi_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt phi hcard
  wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
  · exact this k₂ k₁ hne.symm hphi_eq.symm (by omega)
  have hval_eq : ⌊(Q : ℝ) * Int.fract ((k₁.1 : ℝ) * α)⌋₊ =
      ⌊(Q : ℝ) * Int.fract ((k₂.1 : ℝ) * α)⌋₊ := congrArg Fin.val hphi_eq
  have hdiff_fract : |Int.fract ((k₂.1 : ℝ) * α) - Int.fract ((k₁.1 : ℝ) * α)| ≤ 1 / (Q : ℝ) := by
    have h1 := Nat.floor_le (by positivity : 0 ≤ (Q : ℝ) * Int.fract ((k₁.1 : ℝ) * α))
    have h2 := Nat.lt_floor_add_one ((Q : ℝ) * Int.fract ((k₁.1 : ℝ) * α))
    have h3 := Nat.floor_le (by positivity : 0 ≤ (Q : ℝ) * Int.fract ((k₂.1 : ℝ) * α))
    have h4 := Nat.lt_floor_add_one ((Q : ℝ) * Int.fract ((k₂.1 : ℝ) * α))
    rw [hval_eq] at h1 h2
    have hmul : |(Q : ℝ) * (Int.fract ((k₂.1 : ℝ) * α) - Int.fract ((k₁.1 : ℝ) * α))| ≤ 1 := by
      rw [mul_sub, abs_le]; constructor <;> linarith
    rw [abs_mul, abs_of_pos hQ_pos] at hmul
    exact (le_div_iff₀' hQ_pos).mpr hmul
  let r₀ : ℕ := k₂.1 - k₁.1
  let a₀ : ℤ := ⌊(k₂.1 : ℝ) * α⌋ - ⌊(k₁.1 : ℝ) * α⌋
  have hr₀_pos : 1 ≤ r₀ := by omega
  have hr₀_le : r₀ ≤ Q := by have := k₂.2; omega
  have happrox0 : |(r₀ : ℝ) * α - (a₀ : ℝ)| ≤ 1 / (Q : ℝ) := by
    have heq : (r₀ : ℝ) * α - (a₀ : ℝ) =
        Int.fract ((k₂.1 : ℝ) * α) - Int.fract ((k₁.1 : ℝ) * α) := by
      dsimp [r₀, a₀]
      rw [Nat.cast_sub hlt.le, Int.cast_sub, Int.fract, Int.fract]
      ring
    rw [heq]
    exact hdiff_fract
  let g : ℕ := Nat.gcd a₀.natAbs r₀
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a₀.natAbs hr₀_pos
  let r : ℕ := r₀ / g
  let a : ℤ := a₀ / (g : ℤ)
  have hg_dvd_r : g ∣ r₀ := Nat.gcd_dvd_right a₀.natAbs r₀
  have hg_dvd_a : (g : ℤ) ∣ a₀ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left a₀.natAbs r₀)
  have hr_pos : 1 ≤ r := Nat.div_pos (Nat.le_of_dvd hr₀_pos hg_dvd_r) hg_pos
  have hr_le : r ≤ Q := (Nat.div_le_self r₀ g).trans hr₀_le
  have hcop : Nat.Coprime a.natAbs r := by
    have ha_abs : a.natAbs = a₀.natAbs / g := by
      dsimp [a]
      rw [Int.natAbs_ediv_of_dvd hg_dvd_a, Int.natAbs_natCast]
    rw [ha_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  have hrat_eq : (a : ℝ) / (r : ℝ) = (a₀ : ℝ) / (r₀ : ℝ) := by
    have hr0_eq : (r₀ : ℝ) = (g : ℝ) * (r : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hg_dvd_r).symm
    have ha0_eq : (a₀ : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast (Int.mul_ediv_cancel' hg_dvd_a).symm
    rw [hr0_eq, ha0_eq]
    have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hg_ne, hr_ne]
  refine ⟨r, a, hr_pos, hr_le, hcop, ?_⟩
  rw [hrat_eq]
  have hr0_posR : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.mpr hr₀_pos
  have hr_le_r0 : (r : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast Nat.div_le_self r₀ g
  calc
    |α - (a₀ : ℝ) / (r₀ : ℝ)| = |((r₀ : ℝ) * α - (a₀ : ℝ)) / (r₀ : ℝ)| := by
        congr 1; field_simp [hr0_posR.ne']
    _ = |(r₀ : ℝ) * α - (a₀ : ℝ)| / |(r₀ : ℝ)| := abs_div _ _
    _ = |(r₀ : ℝ) * α - (a₀ : ℝ)| / (r₀ : ℝ) := by rw [abs_of_pos hr0_posR]
    _ ≤ (1 / (Q : ℝ)) / (r₀ : ℝ) := div_le_div_of_nonneg_right happrox0 hr0_posR.le
    _ = 1 / ((r₀ : ℝ) * (Q : ℝ)) := by ring
    _ ≤ 1 / ((r : ℝ) * (Q : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hr_le_r0 hQ_pos.le)

end SpacingAndDirichletApprox

section DyadicPrimesAndSieve

lemma exists_dyadic_prime_inv_bounds :
    ∃ X₀ : ℕ, 16 ≤ X₀ ∧ ∀ P : ℕ, X₀ ≤ P →
      (2 / 5 : ℝ) / Real.log (2 * (P : ℝ)) ≤
        ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ∧
      ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        (3 / 2 : ℝ) / Real.log (P : ℝ) := by
  have htend := Chebyshev.tendsto_theta_div_atTop
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨M, hM⟩ := htend (1 / 20) (by norm_num)
  let X₀ : ℕ := max 16 (⌈max M 0⌉₊ + 1)
  refine ⟨X₀, le_max_left _ _, fun P hP => ?_⟩
  have hP16 : 16 ≤ P := le_trans (le_max_left _ _) hP
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP_ge_M : M ≤ (P : ℝ) := by
    have h1 : (⌈max M 0⌉₊ + 1 : ℕ) ≤ P := le_trans (le_max_right _ _) hP
    have h2 : max M 0 ≤ (⌈max M 0⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈max M 0⌉₊ : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : ⌈max M 0⌉₊ ≤ P)
    linarith [le_max_left M 0]
  have h2P_ge_M : M ≤ (2 * P : ℕ) := by push_cast; linarith
  have hθP := hM (P : ℝ) hP_ge_M
  have hθ2P := hM ((2 * P : ℕ) : ℝ) h2P_ge_M
  rw [Real.dist_eq, abs_lt] at hθP hθ2P
  have hθP_hi : Chebyshev.theta (P : ℝ) ≤ (21 / 20 : ℝ) * (P : ℝ) := by
    have : Chebyshev.theta (P : ℝ) / (P : ℝ) < 21 / 20 := by linarith
    exact (div_lt_iff₀ hP_pos).mp this |>.le
  have hθP_lo : (19 / 20 : ℝ) * (P : ℝ) ≤ Chebyshev.theta (P : ℝ) := by
    have : 19 / 20 < Chebyshev.theta (P : ℝ) / (P : ℝ) := by linarith
    exact (lt_div_iff₀ hP_pos).mp this |>.le
  have hθ2P_lo : (19 / 20 : ℝ) * (2 * (P : ℝ)) ≤ Chebyshev.theta ((2 * P : ℕ) : ℝ) := by
    have : 19 / 20 < Chebyshev.theta ((2 * P : ℕ) : ℝ) / ((2 * P : ℕ) : ℝ) := by linarith
    have h2 : (19 / 20 : ℝ) * ((2 * P : ℕ) : ℝ) ≤ Chebyshev.theta ((2 * P : ℕ) : ℝ) :=
      (lt_div_iff₀ (by positivity)).mp this |>.le
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h2
  have hθ2P_hi : Chebyshev.theta ((2 * P : ℕ) : ℝ) ≤ (21 / 20 : ℝ) * (2 * (P : ℝ)) := by
    have : Chebyshev.theta ((2 * P : ℕ) : ℝ) / ((2 * P : ℕ) : ℝ) < 21 / 20 := by linarith
    have h2 : Chebyshev.theta ((2 * P : ℕ) : ℝ) ≤ (21 / 20 : ℝ) * ((2 * P : ℕ) : ℝ) :=
      (div_lt_iff₀ (by positivity)).mp this |>.le
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h2
  have hθ_diff : Chebyshev.theta ((2 * P : ℕ) : ℝ) - Chebyshev.theta (P : ℝ) =
      ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, Real.log (p : ℝ) := by
    rw [Chebyshev.theta_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc,
      Nat.floor_natCast, Nat.floor_natCast]
    have hsplit : Finset.Icc 0 (2 * P) = Finset.Icc 0 P ∪ Finset.Ioc P (2 * P) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 0 P) (Finset.Ioc P (2 * P)) :=
      Finset.disjoint_left.mpr fun n h1 h2 => by
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.filter_union, Finset.sum_union (hdisj.mono (Finset.filter_subset _ _)
      (Finset.filter_subset _ _))]
    ring
  have hP_gt1 : (1 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 1 < P)
  have hlogP_pos : 0 < Real.log (P : ℝ) := Real.log_pos hP_gt1
  have hlog2P_pos : 0 < Real.log (2 * (P : ℝ)) := Real.log_pos (by linarith)
  constructor
  · have hlo : (17 / 20 : ℝ) * (P : ℝ) ≤
        ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, Real.log (p : ℝ) := by linarith
    have hterm_le : ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, Real.log (p : ℝ) ≤
        (2 * (P : ℝ) * Real.log (2 * (P : ℝ))) *
          ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1 with ⟨hpP, hp2P⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
      have hp_le : (p : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hp2P
      have hlog_le : Real.log (p : ℝ) ≤ Real.log (2 * (P : ℝ)) := Real.log_le_log hp_pos hp_le
      have h1 : Real.log (p : ℝ) * (p : ℝ) ≤ (2 * (P : ℝ)) * Real.log (2 * (P : ℝ)) :=
        mul_le_mul hlog_le hp_le hp_pos.le hlog2P_pos.le |>.trans_eq (mul_comm _ _)
      rw [mul_one_div, le_div_iff₀ hp_pos]
      exact h1
    have hdiv : (17 / 20 : ℝ) * (P : ℝ) / (2 * (P : ℝ) * Real.log (2 * (P : ℝ))) ≤
        ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      (div_le_iff₀' (by positivity)).mpr (hlo.trans hterm_le)
    have hsimp : (17 / 20 : ℝ) * (P : ℝ) / (2 * (P : ℝ) * Real.log (2 * (P : ℝ))) =
        (17 / 40 : ℝ) / Real.log (2 * (P : ℝ)) := by field_simp [hP_pos.ne']; ring
    rw [hsimp] at hdiv
    have h25 : (2 / 5 : ℝ) / Real.log (2 * (P : ℝ)) ≤ (17 / 40 : ℝ) / Real.log (2 * (P : ℝ)) :=
      div_le_div_of_nonneg_right (by norm_num) hlog2P_pos.le
    exact h25.trans hdiv
  · have hhi : ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, Real.log (p : ℝ) ≤
        (23 / 20 : ℝ) * (P : ℝ) := by linarith
    have hterm_ge : ((P : ℝ) * Real.log (P : ℝ)) *
          ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, Real.log (p : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1 with ⟨hpP, _⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
      have hp_ge : (P : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpP.le
      have hlog_ge : Real.log (P : ℝ) ≤ Real.log (p : ℝ) := Real.log_le_log hP_pos hp_ge
      rw [mul_one_div, div_le_iff₀ hp_pos]
      exact mul_le_mul hp_ge hlog_ge hlogP_pos.le hp_pos.le |>.trans_eq (mul_comm _ _)
    have hdiv : ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        (23 / 20 : ℝ) * (P : ℝ) / ((P : ℝ) * Real.log (P : ℝ)) :=
      (le_div_iff₀' (by positivity)).mpr (hterm_ge.trans hhi)
    have hsimp : (23 / 20 : ℝ) * (P : ℝ) / ((P : ℝ) * Real.log (P : ℝ)) =
        (23 / 20 : ℝ) / Real.log (P : ℝ) := by field_simp [hP_pos.ne']
    rw [hsimp] at hdiv
    exact hdiv.trans (div_le_div_of_nonneg_right (by norm_num) hlogP_pos.le)

lemma dyadic_prime_shells_partition (K₁ K₂ : ℕ) (_hK : K₁ ≤ K₂) :
    (Finset.Ioc (2 ^ K₁) (2 ^ K₂)).filter Nat.Prime =
      (Finset.Ico K₁ K₂).biUnion (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hp⟩
    let k := Nat.log 2 (p - 1)
    have hp2 : 2 ≤ p := hp.two_le
    have h2k_le : 2 ^ k ≤ p - 1 := Nat.pow_log_le_self 2 (by omega)
    have h2k_gt : p - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) (p - 1)
    have hk_ge : K₁ ≤ k := by
      by_contra hlt
      have h1 : k + 1 ≤ K₁ := by omega
      have h2 : 2 ^ (k + 1) ≤ 2 ^ K₁ := Nat.pow_le_pow_right (by norm_num) h1
      omega
    have hk_lt : k < K₂ := by
      by_contra hge
      have h1 : K₂ ≤ k := by omega
      have h2 : 2 ^ K₂ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
      omega
    exact ⟨k, ⟨hk_ge, hk_lt⟩, ⟨by omega, by omega⟩, hp⟩
  · rintro ⟨k, ⟨hk1, hk2⟩, ⟨hlo, hhi⟩, hp⟩
    have h1 : 2 ^ K₁ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk1
    have h2 : 2 ^ (k + 1) ≤ 2 ^ K₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact ⟨⟨by omega, by omega⟩, hp⟩

lemma dyadic_prime_shells_pairwiseDisjoint (K₁ K₂ : ℕ) :
    ((Finset.Ico K₁ K₂ : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun k => (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
  intro k₁ _ k₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1 with ⟨h1lo, h1hi⟩
  rcases Finset.mem_Ioc.mp (Finset.mem_filter.mp hp2).1 with ⟨h2lo, h2hi⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 2 ^ (k₁ + 1) ≤ 2 ^ k₂ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · have : 2 ^ (k₂ + 1) ≤ 2 ^ k₁ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega

lemma sum_inv_primes_dyadic_range_ge {X₀ K₁ K₂ : ℕ}
    (hX₀ : ∀ P : ℕ, X₀ ≤ P →
      (2 / 5 : ℝ) / Real.log (2 * (P : ℝ)) ≤
        ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, (1 : ℝ) / (p : ℝ))
    (hK₁ : X₀ ≤ 2 ^ K₁) (hK : K₁ < K₂) :
    (1 / 2 : ℝ) * Real.log ((K₂ : ℝ) / ((K₁ : ℝ) + 1)) ≤
      ∑ p ∈ (Finset.Ioc (2 ^ K₁) (2 ^ K₂)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  rw [dyadic_prime_shells_partition K₁ K₂ hK.le,
    Finset.sum_biUnion (dyadic_prime_shells_pairwiseDisjoint K₁ K₂)]
  have hlog2_lt : Real.log 2 < 4 / 5 := by
    have h1 := Real.log_two_lt_d9
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ k ∈ Finset.Ico K₁ K₂,
      (1 / 2 : ℝ) * (Real.log (((k + 2 : ℕ) : ℝ)) - Real.log (((k + 1 : ℕ) : ℝ))) ≤
        ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, _⟩
    have h2k_ge : X₀ ≤ 2 ^ k := hK₁.trans (Nat.pow_le_pow_right (by norm_num) hk1)
    have hshell := hX₀ (2 ^ k) h2k_ge
    have hpow_eq : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
    rw [hpow_eq] at hshell
    have hlog_eq : Real.log (2 * ((2 ^ k : ℕ) : ℝ)) = ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
      have : 2 * ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1) := by push_cast; ring
      rw [this, Real.log_pow]
    rw [hlog_eq] at hshell
    have hlog_step : Real.log (((k + 2 : ℕ) : ℝ)) - Real.log (((k + 1 : ℕ) : ℝ)) ≤
        1 / ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have h1 := Real.log_le_sub_one_of_pos (x := ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) (by positivity)
      have h2 : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      linarith
    have hcoeff : (1 / 2 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        (2 / 5 : ℝ) / (((k + 1 : ℕ) : ℝ) * Real.log 2) := by
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      rw [div_le_div_iff₀ hk_pos (by positivity)]
      nlinarith
    calc
      (1 / 2 : ℝ) * (Real.log (((k + 2 : ℕ) : ℝ)) - Real.log (((k + 1 : ℕ) : ℝ)))
        ≤ (1 / 2 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ)) := by gcongr
      _ = (1 / 2 : ℝ) / ((k + 1 : ℕ) : ℝ) := by ring
      _ ≤ (2 / 5 : ℝ) / (((k + 1 : ℕ) : ℝ) * Real.log 2) := hcoeff
      _ ≤ ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := hshell
  have htele : ∑ k ∈ Finset.Ico K₁ K₂,
      (Real.log (((k + 2 : ℕ) : ℝ)) - Real.log (((k + 1 : ℕ) : ℝ))) =
      Real.log (((K₂ + 1 : ℕ) : ℝ)) - Real.log (((K₁ + 1 : ℕ) : ℝ)) := by
    have haux : ∀ m : ℕ, K₁ ≤ m →
        ∑ k ∈ Finset.Ico K₁ m, (Real.log (((k + 2 : ℕ) : ℝ)) - Real.log (((k + 1 : ℕ) : ℝ))) =
        Real.log (((m + 1 : ℕ) : ℝ)) - Real.log (((K₁ + 1 : ℕ) : ℝ)) := by
      intro m hm
      induction m with
      | zero =>
        have : K₁ = 0 := by omega
        subst this; simp
      | succ n ih =>
        rcases eq_or_lt_of_le hm with h_eq | hlt
        · rw [h_eq, Finset.Ico_self, Finset.sum_empty, sub_self]
        · rw [Finset.sum_Ico_succ_top (by omega), ih (by omega)]
          ring
    exact haux K₂ hK.le
  have hlog_ge : Real.log ((K₂ : ℝ) / ((K₁ : ℝ) + 1)) ≤
      Real.log (((K₂ + 1 : ℕ) : ℝ)) - Real.log (((K₁ + 1 : ℕ) : ℝ)) := by
    have hK2_pos : (0 : ℝ) < (K₂ : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.log_div (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    push_cast
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  calc
    (1 / 2 : ℝ) * Real.log ((K₂ : ℝ) / ((K₁ : ℝ) + 1))
      ≤ (1 / 2 : ℝ) * (Real.log (((K₂ + 1 : ℕ) : ℝ)) - Real.log (((K₁ + 1 : ℕ) : ℝ))) := by gcongr
    _ = ∑ k ∈ Finset.Ico K₁ K₂,
          (1 / 2 : ℝ) * (Real.log (((k + 2 : ℕ) : ℝ)) - Real.log (((k + 1 : ℕ) : ℝ))) := by
        rw [← Finset.mul_sum, htele]
    _ ≤ ∑ k ∈ Finset.Ico K₁ K₂,
          ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
        Finset.sum_le_sum hterm

lemma sum_sq_dyadic_prime_inv_le {X₀ K₁ K₂ : ℕ}
    (hX₀ : ∀ P : ℕ, X₀ ≤ P →
      ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        (3 / 2 : ℝ) / Real.log (P : ℝ))
    (hK₁ : X₀ ≤ 2 ^ K₁) (hK₁_ge2 : 2 ≤ K₁) (hK : K₁ ≤ K₂) :
    ∑ k ∈ Finset.Ico K₁ K₂,
        (∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ 2 ≤
      18 / (K₁ : ℝ) := by
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hterm : ∀ k ∈ Finset.Ico K₁ K₂,
      (∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ 2 ≤
        9 * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
    intro k hk
    rcases Finset.mem_Ico.mp hk with ⟨hk1, _⟩
    have hk2 : 2 ≤ k := le_trans hK₁_ge2 hk1
    have h2k_ge : X₀ ≤ 2 ^ k := hK₁.trans (Nat.pow_le_pow_right (by norm_num) hk1)
    have hshell := hX₀ (2 ^ k) h2k_ge
    have hpow_eq : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
    rw [hpow_eq] at hshell
    have hlog_eq : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    rw [hlog_eq] at hshell
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle3k : (3 / 2 : ℝ) / ((k : ℝ) * Real.log 2) ≤ 3 / (k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hk_pos]
      nlinarith
    have hnn : 0 ≤ ∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hsq : (∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ 2 ≤
        (3 / (k : ℝ)) ^ 2 := by
      have h1 := hshell.trans hle3k
      nlinarith
    have hinv_le : (3 / (k : ℝ)) ^ 2 ≤ 9 * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]
      have hdiff : 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) = 1 / (((k : ℝ) - 1) * (k : ℝ)) := by
        have hkm1' : (k : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hkm1', hk_pos.ne']; ring
      rw [hdiff]
      have : (3 / (k : ℝ)) ^ 2 = 9 * (1 / (k : ℝ) ^ 2) := by ring
      rw [this]
      have hkm1_pos' : 0 < ((k : ℝ) - 1) * (k : ℝ) := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        nlinarith
      gcongr
      nlinarith
    exact hsq.trans hinv_le
  have htele : ∑ k ∈ Finset.Ico K₁ K₂, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) ≤
      1 / ((K₁ - 1 : ℕ) : ℝ) := by
    by_cases hlt : K₁ < K₂
    · have haux2 : ∀ m : ℕ, K₁ < m →
          ∑ k ∈ Finset.Ico K₁ m, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
            1 / ((K₁ - 1 : ℕ) : ℝ) - 1 / ((m - 1 : ℕ) : ℝ) := by
        intro m hm
        induction m with
        | zero => omega
        | succ n ih =>
          rcases eq_or_lt_of_le (by omega : K₁ ≤ n) with h_eq | hn_gt
          · rw [← h_eq]
            have hsing : Finset.Ico K₁ (K₁ + 1) = {K₁} := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
            rw [hsing, Finset.sum_singleton]
            simp
          · rw [Finset.sum_Ico_succ_top (by omega), ih hn_gt]
            have hsub : n + 1 - 1 = n := by omega
            rw [hsub]; ring
      rw [haux2 K₂ hlt]
      have hpos : (0 : ℝ) < 1 / ((K₂ - 1 : ℕ) : ℝ) := by
        have : 1 ≤ K₂ - 1 := by omega
        positivity
      linarith
    · have heq : K₁ = K₂ := by omega
      rw [heq, Finset.Ico_self, Finset.sum_empty]
      positivity
  have hK1_bound : 9 * (1 / ((K₁ - 1 : ℕ) : ℝ)) ≤ 18 / (K₁ : ℝ) := by
    have h1 : (K₁ : ℝ) ≤ 2 * ((K₁ - 1 : ℕ) : ℝ) := by
      have : K₁ ≤ 2 * (K₁ - 1) := by omega
      exact_mod_cast this
    have hpos1 : (0 : ℝ) < ((K₁ - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpos2 : (0 : ℝ) < (K₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [mul_one_div, div_le_div_iff₀ hpos1 hpos2]
    linarith
  calc
    ∑ k ∈ Finset.Ico K₁ K₂,
        (∑ p ∈ (Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ 2
      ≤ ∑ k ∈ Finset.Ico K₁ K₂, 9 * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = 9 * ∑ k ∈ Finset.Ico K₁ K₂, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 9 * (1 / ((K₁ - 1 : ℕ) : ℝ)) := by gcongr
    _ ≤ 18 / (K₁ : ℝ) := hK1_bound

lemma sieve_no_prime_in_interval_le {H K₁ K₂ : ℕ} (hH : 16 ≤ H) (_hK : K₁ < K₂)
    (hK2_le : (K₂ : ℝ) ≤ Real.log (H : ℝ) / 10) :
    let Pset := (Finset.Ioc (2 ^ K₁) (2 ^ K₂)).filter Nat.Prime
    let Aset := (Finset.Icc 1 H).filter (fun h => ∀ p ∈ Pset, ¬ p ∣ h)
    ∑ h ∈ Aset, (1 : ℝ) / (h : ℝ) ≤
      Real.exp 1 * (1 + Real.log (H : ℝ)) *
        Real.exp (-(4 / 5 : ℝ) * ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) := by
  intro Pset Aset
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogH_pos : 0 < Real.log (H : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < H))
  let c : ℝ := 1 / Real.log (H : ℝ)
  have hc : 0 < c := by positivity
  let σ : ℝ := 1 + c
  -- Step 1: `1 / h ≤ e * h ^ (-σ)` for `h ∈ Icc 1 H`.
  have hweight : ∑ h ∈ Aset, (1 : ℝ) / (h : ℝ) ≤
      Real.exp 1 * ∑ h ∈ Aset, (h : ℝ) ^ (-σ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1 with ⟨hh1, hhH⟩
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
    have hhc_le : (h : ℝ) ^ c ≤ Real.exp 1 := by
      calc
        (h : ℝ) ^ c ≤ (H : ℝ) ^ c :=
          Real.rpow_le_rpow hh_pos.le (by exact_mod_cast hhH) hc.le
        _ = Real.exp 1 := by
            dsimp [c]; rw [Real.rpow_def_of_pos hH_pos, mul_one_div_cancel hlogH_pos.ne']
    have hpow_eq : (h : ℝ) ^ (-σ) = ((h : ℝ) ^ c)⁻¹ / (h : ℝ) := by
      dsimp [σ]
      rw [Real.rpow_neg hh_pos.le, Real.rpow_add hh_pos, Real.rpow_one, mul_inv,
        div_eq_mul_inv, mul_comm]
    rw [hpow_eq]
    have hhc_pos : 0 < (h : ℝ) ^ c := Real.rpow_pos_of_pos hh_pos c
    calc
      (1 : ℝ) / (h : ℝ) = ((h : ℝ) ^ c * ((h : ℝ) ^ c)⁻¹) / (h : ℝ) := by
        rw [mul_inv_cancel₀ hhc_pos.ne']
      _ ≤ (Real.exp 1 * ((h : ℝ) ^ c)⁻¹) / (h : ℝ) := by gcongr
      _ = Real.exp 1 * (((h : ℝ) ^ c)⁻¹ / (h : ℝ)) := by ring
  -- Step 2: Completely multiplicative Euler product for `fA`.
  let fA : ℕ →*₀ ℝ :=
    { toFun := fun n => if n = 0 then 0 else if (∀ p ∈ Pset, ¬ p ∣ n) then (n : ℝ) ^ (-σ) else 0
      map_zero' := by simp
      map_one' := by
        have h1 : ∀ p ∈ Pset, ¬ p ∣ 1 := fun p hp h =>
          (Finset.mem_filter.mp hp).2.not_dvd_one h
        have hne1 : (1 : ℕ) ≠ 0 := one_ne_zero
        simp only [hne1, ↓reduceIte]
        rw [ite_eq_left_iff.mpr fun hn => absurd h1 hn, Nat.cast_one, Real.one_rpow]
      map_mul' := fun m n => by
        rcases eq_or_ne m 0 with rfl | hm
        · simp
        · rcases eq_or_ne n 0 with rfl | hn
          · simp
          · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
            simp only [hm, hn, hmn, ite_false]
            have hiff : (∀ p ∈ Pset, ¬ p ∣ m * n) ↔
                (∀ p ∈ Pset, ¬ p ∣ m) ∧ (∀ p ∈ Pset, ¬ p ∣ n) := by
              constructor
              · intro h
                exact ⟨fun p hp hpm => h p hp (dvd_mul_of_dvd_left hpm n),
                  fun p hp hpn => h p hp (dvd_mul_of_dvd_right hpn m)⟩
              · rintro ⟨hm', hn'⟩ p hp hpmn
                have hprime := (Finset.mem_filter.mp hp).2
                rcases hprime.dvd_mul.mp hpmn with h1 | h2
                · exact hm' p hp h1
                · exact hn' p hp h2
            by_cases h1 : ∀ p ∈ Pset, ¬ p ∣ m
            · by_cases h2 : ∀ p ∈ Pset, ¬ p ∣ n
              · have h12 : ∀ p ∈ Pset, ¬ p ∣ m * n := hiff.mpr ⟨h1, h2⟩
                rw [ite_eq_left_iff.mpr (fun hn => absurd h12 hn),
                  ite_eq_left_iff.mpr (fun hn => absurd h1 hn),
                  ite_eq_left_iff.mpr (fun hn => absurd h2 hn),
                  Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
              · have h12 : ¬ ∀ p ∈ Pset, ¬ p ∣ m * n := fun h => h2 (hiff.mp h).2
                rw [ite_eq_right_iff.mpr (fun h => absurd h h12),
                  ite_eq_right_iff.mpr (fun h => absurd h h2), mul_zero]
            · have h12 : ¬ ∀ p ∈ Pset, ¬ p ∣ m * n := fun h => h1 (hiff.mp h).1
              rw [ite_eq_right_iff.mpr (fun h => absurd h h12),
                ite_eq_right_iff.mpr (fun h => absurd h h1), zero_mul] }
  let g0 : ℕ →*₀ ℝ :=
    { toFun := fun n => if n = 0 then 0 else (n : ℝ) ^ (-σ)
      map_zero' := by simp
      map_one' := by simp
      map_mul' := fun m n => by
        rcases eq_or_ne m 0 with rfl | hm
        · simp
        · rcases eq_or_ne n 0 with rfl | hn
          · simp
          · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
            simp only [hm, hn, hmn, ite_false, Nat.cast_mul,
              Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)] }
  have hsum_nat : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by dsimp [σ]; linarith)
  have hsum_fA : Summable (fun n : ℕ => ‖fA n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_nat
    rcases eq_or_ne n 0 with rfl | hn
    · simp [fA]; positivity
    · dsimp [fA]; simp only [hn, ite_false]
      split_ifs
      · rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
          Real.rpow_neg (Nat.cast_nonneg n)]
      · rw [abs_zero]; positivity
  have hsum_g0 : Summable (fun n : ℕ => ‖g0 n‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hsum_nat
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g0]; positivity
    · dsimp [g0]; simp only [hn, ite_false]
      rw [abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        Real.rpow_neg (Nat.cast_nonneg n)]
  have heulA := EulerProduct.eulerProduct_completely_multiplicative hsum_fA
  have heul0 := EulerProduct.eulerProduct_completely_multiplicative hsum_g0
  have hfin_eq : ∀ N : ℕ, 2 ^ K₂ < N →
      (∏ p ∈ Nat.primesBelow N, (1 - fA p)⁻¹) =
        (∏ p ∈ Nat.primesBelow N, (1 - g0 p)⁻¹) * ∏ p ∈ Pset, (1 - (p : ℝ) ^ (-σ)) := by
    intro N hN
    have hsub : Pset ⊆ Nat.primesBelow N := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hIoc, hprime⟩
      exact Nat.mem_primesBelow.mpr ⟨lt_of_le_of_lt (Finset.mem_Ioc.mp hIoc).2 hN, hprime⟩
    have hsplit : (∏ p ∈ Nat.primesBelow N, (1 - g0 p)⁻¹) =
        (∏ p ∈ Nat.primesBelow N \ Pset, (1 - g0 p)⁻¹) * ∏ p ∈ Pset, (1 - g0 p)⁻¹ :=
      (Finset.prod_sdiff hsub).symm
    have hsplitA : (∏ p ∈ Nat.primesBelow N, (1 - fA p)⁻¹) =
        (∏ p ∈ Nat.primesBelow N \ Pset, (1 - fA p)⁻¹) * ∏ p ∈ Pset, (1 - fA p)⁻¹ :=
      (Finset.prod_sdiff hsub).symm
    have hA_in : ∏ p ∈ Pset, (1 - fA p)⁻¹ = 1 := by
      refine Finset.prod_eq_one fun p hp => ?_
      have hne0 : p ≠ 0 := (Finset.mem_filter.mp hp).2.ne_zero
      have hnot : ¬ ∀ q ∈ Pset, ¬ q ∣ p := fun h => h p hp dvd_rfl
      dsimp [fA]; simp [hne0, hnot]
    have hA_out : ∏ p ∈ Nat.primesBelow N \ Pset, (1 - fA p)⁻¹ =
        ∏ p ∈ Nat.primesBelow N \ Pset, (1 - g0 p)⁻¹ := by
      refine Finset.prod_congr rfl fun p hp => ?_
      rcases Finset.mem_sdiff.mp hp with ⟨hpN, hpnot⟩
      have hprime := (Nat.mem_primesBelow.mp hpN).2
      have hne0 : p ≠ 0 := hprime.ne_zero
      have hall : ∀ q ∈ Pset, ¬ q ∣ p := by
        intro q hq hqp
        have hqprime := (Finset.mem_filter.mp hq).2
        have heq := (Nat.prime_dvd_prime_iff_eq hqprime hprime).mp hqp
        exact hpnot (heq ▸ hq)
      change (1 - (if p = 0 then 0 else if ∀ q ∈ Pset, ¬ q ∣ p then (p : ℝ) ^ (-σ) else 0))⁻¹ =
        (1 - (if p = 0 then 0 else (p : ℝ) ^ (-σ)))⁻¹
      simp only [hne0, ↓reduceIte]
      rw [ite_eq_left_iff.mpr fun hn => absurd hall hn]
    have hcancel : (∏ p ∈ Pset, (1 - g0 p)⁻¹) * (∏ p ∈ Pset, (1 - (p : ℝ) ^ (-σ))) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun p hp => ?_
      have hprime := (Finset.mem_filter.mp hp).2
      have hne0 : p ≠ 0 := hprime.ne_zero
      dsimp [g0]; simp only [hne0, ite_false]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
      have hlt1 : (p : ℝ) ^ (-σ) < 1 := by
        rw [Real.rpow_neg (by linarith)]
        have : (1 : ℝ) < (p : ℝ) ^ σ := by
          calc
            (1 : ℝ) < 2 := by norm_num
            _ ≤ (p : ℝ) := hp2
            _ = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (p : ℝ) ^ σ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by dsimp [σ]; linarith)
        exact inv_lt_one_of_one_lt₀ this
      exact inv_mul_cancel₀ (by linarith)
    rw [hsplitA, hA_in, mul_one, hA_out, hsplit, mul_assoc, hcancel, mul_one]
  have htsum_eq : (∑' n, fA n) = (∑' n, g0 n) * ∏ p ∈ Pset, (1 - (p : ℝ) ^ (-σ)) := by
    have htend_rhs : Tendsto (fun N : ℕ =>
        (∏ p ∈ Nat.primesBelow N, (1 - g0 p)⁻¹) * ∏ p ∈ Pset, (1 - (p : ℝ) ^ (-σ)))
        atTop (𝓝 ((∑' n, g0 n) * ∏ p ∈ Pset, (1 - (p : ℝ) ^ (-σ)))) :=
      heul0.mul_const _
    have hcongr : (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 - fA p)⁻¹) =ᶠ[atTop]
        (fun N : ℕ => (∏ p ∈ Nat.primesBelow N, (1 - g0 p)⁻¹) * ∏ p ∈ Pset, (1 - (p : ℝ) ^ (-σ))) := by
      filter_upwards [eventually_gt_atTop (2 ^ K₂)] with N hN
      exact hfin_eq N hN
    exact tendsto_nhds_unique (heulA.congr' hcongr) htend_rhs
  have hAset_le : ∑ h ∈ Aset, (h : ℝ) ^ (-σ) ≤ ∑' n, fA n := by
    have heq : ∑ h ∈ Aset, (h : ℝ) ^ (-σ) = ∑ h ∈ Aset, fA h := by
      refine Finset.sum_congr rfl fun h hh => ?_
      rcases Finset.mem_filter.mp hh with ⟨hIcc, hall⟩
      have hne0 : h ≠ 0 := by have := (Finset.mem_Icc.mp hIcc).1; omega
      change (h : ℝ) ^ (-σ) = if h = 0 then 0 else if ∀ p ∈ Pset, ¬ p ∣ h then (h : ℝ) ^ (-σ) else 0
      simp only [hne0, ↓reduceIte]
      rw [ite_eq_left_iff.mpr fun hn => absurd hall hn]
    rw [heq]
    have hnn : ∀ n : ℕ, 0 ≤ fA n := fun n => by
      dsimp [fA]; split_ifs <;> positivity
    exact (hsum_fA.of_norm).sum_le_tsum Aset (fun n _ => hnn n)
  have hg0_le : ∑' n, g0 n ≤ 1 + Real.log (H : ℝ) := by
    have heq : ∑' n, g0 n = ∑' n : ℕ, ((n : ℝ) ^ (1 + c))⁻¹ := by
      refine tsum_congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [g0, Real.zero_rpow (by linarith : (1 + c) ≠ 0)]
      · dsimp [g0, σ]; simp only [hn, ite_false]; rw [Real.rpow_neg (Nat.cast_nonneg n)]
    rw [heq]
    have h1 := zeta_real_le hc
    dsimp [c] at h1
    rwa [one_div_one_div] at h1
  have hprod_le : ∏ p ∈ Pset, (1 - (p : ℝ) ^ (-σ)) ≤
      Real.exp (-(4 / 5 : ℝ) * ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    · have hprime := (Finset.mem_filter.mp hp).2
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
      have : (p : ℝ) ^ (-σ) ≤ 1 := by
        rw [Real.rpow_neg (by linarith)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by dsimp [σ]; linarith))
      linarith
    · rcases Finset.mem_filter.mp hp with ⟨hIoc, hprime⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hprime.pos
      have hp_le : (p : ℝ) ≤ (2 : ℝ) ^ K₂ := by
        have := (Finset.mem_Ioc.mp hIoc).2
        exact_mod_cast this
      have hlogp_le : Real.log (p : ℝ) ≤ (K₂ : ℝ) * Real.log 2 := by
        calc
          Real.log (p : ℝ) ≤ Real.log ((2 : ℝ) ^ K₂) := Real.log_le_log hp_pos hp_le
          _ = (K₂ : ℝ) * Real.log 2 := Real.log_pow 2 K₂
      have hpc_ge : (4 / 5 : ℝ) ≤ (p : ℝ) ^ (-c) := by
        rw [Real.rpow_def_of_pos hp_pos]
        have hlog2_le : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hexp_arg : -(1 / 5 : ℝ) ≤ Real.log (p : ℝ) * (-c) := by
          dsimp [c]
          have h1 : Real.log (p : ℝ) ≤ Real.log (H : ℝ) / 10 := by
            nlinarith [Nat.cast_nonneg (α := ℝ) K₂]
          have h2 : Real.log (p : ℝ) / Real.log (H : ℝ) ≤ 1 / 10 := by
            rw [div_le_iff₀ hlogH_pos]; linarith
          have h3 : Real.log (p : ℝ) * -(1 / Real.log (H : ℝ)) = -(Real.log (p : ℝ) / Real.log (H : ℝ)) := by
            ring
          linarith
        have h45 : (4 / 5 : ℝ) ≤ Real.exp (-(1 / 5 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 5 : ℝ))]
        exact h45.trans (Real.exp_le_exp.mpr hexp_arg)
      have hps_ge : (4 / 5 : ℝ) * ((1 : ℝ) / (p : ℝ)) ≤ (p : ℝ) ^ (-σ) := by
        have hsplit : (p : ℝ) ^ (-σ) = (p : ℝ) ^ (-c) * ((1 : ℝ) / (p : ℝ)) := by
          dsimp [σ]
          rw [show -(1 + c) = (-c) + (-1) by ring, Real.rpow_add hp_pos, Real.rpow_neg_one, one_div]
        rw [hsplit]
        exact mul_le_mul_of_nonneg_right hpc_ge (by positivity)
      calc
        1 - (p : ℝ) ^ (-σ) ≤ Real.exp (-(p : ℝ) ^ (-σ)) := by
          linarith [Real.add_one_le_exp (-(p : ℝ) ^ (-σ))]
        _ ≤ Real.exp (-(4 / 5 : ℝ) * ((1 : ℝ) / (p : ℝ))) := Real.exp_le_exp.mpr (by linarith)
  calc
    ∑ h ∈ Aset, (1 : ℝ) / (h : ℝ)
      ≤ Real.exp 1 * ∑ h ∈ Aset, (h : ℝ) ^ (-σ) := hweight
    _ ≤ Real.exp 1 * (∑' n, fA n) := by gcongr
    _ = Real.exp 1 * ((∑' n, g0 n) * ∏ p ∈ Pset, (1 - (p : ℝ) ^ (-σ))) := by rw [htsum_eq]
    _ ≤ Real.exp 1 * ((1 + Real.log (H : ℝ)) *
          Real.exp (-(4 / 5 : ℝ) * ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ))) := by
        have hg0_nn : 0 ≤ ∑' n, g0 n := tsum_nonneg fun n => by dsimp [g0]; split_ifs <;> positivity
        have hpr_nn : 0 ≤ ∏ p ∈ Pset, (1 - (p : ℝ) ^ (-σ)) := Finset.prod_nonneg fun p hp => by
          have hprime := (Finset.mem_filter.mp hp).2
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hprime.two_le
          have : (p : ℝ) ^ (-σ) ≤ 1 := by
            rw [Real.rpow_neg (by linarith)]
            exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) (by dsimp [σ]; linarith))
          linarith
        gcongr
    _ = Real.exp 1 * (1 + Real.log (H : ℝ)) *
          Real.exp (-(4 / 5 : ℝ) * ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)) := by ring

end DyadicPrimesAndSieve

end

end Conjectures.Goldbach.PostgrhPolyaVinogradovBurgessShortChars
