import Mathlib
import Main
import Conjectures.Goldbach.RhSchoenfeldPsi

noncomputable section

namespace M69c.PsiSubTheta

open Real Complex Finset

def thetaBudget (x : ℝ) : ℝ :=
  x / ((8400 : ℝ) * Real.log x) -
    (Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x + 3 * Real.log x)

theorem rh_half_plane :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0 := by
  intro s hs hne
  have h := LFunction_ne_zero_of_half_lt_re 1 (1 : DirichletCharacter ℂ 1) s hs (Or.inr hne)
  simpa [DirichletCharacter.LFunction_modOne_eq] using h

theorem schoenfeld_psi {x : ℝ} (hx : (73.2 : ℝ) ≤ x) :
    |Chebyshev.psi x - x| ≤ Real.sqrt x * (Real.log x) ^ 2 / (8 * Real.pi) := by
  have h := Conjectures.Goldbach.RhSchoenfeldPsi rh_half_plane x hx
  have hIcc : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by
    ext n
    simp [Nat.succ_le_iff]
  simpa only [Chebyshev.psi, hIcc] using h

private lemma log_pow_div_rpow_antitone {k : ℕ} (hk : 1 ≤ k) {c a b : ℝ}
    (hc : 0 < c) (ha : 0 < a) (hloga : (k : ℝ) / c ≤ Real.log a) (hab : a ≤ b) :
    (Real.log b) ^ k / b ^ c ≤ (Real.log a) ^ k / a ^ c := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hrewrite : ∀ {x : ℝ}, 0 < x →
      (Real.log x) ^ k / x ^ c = (Real.log x) ^ k * Real.exp (-c * Real.log x) := by
    intro x hx
    have hpow : x ^ c = Real.exp (c * Real.log x) := by
      rw [Real.rpow_def_of_pos hx, mul_comm]
    rw [hpow, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  rw [hrewrite ha, hrewrite hb]
  let f : ℝ → ℝ := fun u => u ^ k * Real.exp (-c * u)
  have hderiv : ∀ u : ℝ,
      HasDerivAt f (((k : ℝ) - c * u) * u ^ (k - 1) * Real.exp (-c * u)) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * u ^ (k - 1)) u := hasDerivAt_pow k u
    have h2 : HasDerivAt (fun t : ℝ => -c * t) (-c) u := by
      simpa using (hasDerivAt_id u).const_mul (-c)
    have h4 := h1.mul h2.exp
    convert h4 using 1
    cases k with
    | zero => omega
    | succ m => simp only [Nat.succ_sub_one, pow_succ]; ring
  have hanti : AntitoneOn f (Set.Ici ((k : ℝ) / c)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _)
      (Differentiable.continuous fun u => (hderiv u).differentiableAt).continuousOn
      (fun u _ => (hderiv u).differentiableAt.differentiableWithinAt) fun u hu => ?_
    rw [interior_Ici, Set.mem_Ioi] at hu
    have hkc : 0 ≤ (k : ℝ) / c := div_nonneg (Nat.cast_nonneg k) hc.le
    have hu0 : 0 ≤ u := hkc.trans hu.le
    have hcu : (k : ℝ) ≤ c * u := (div_le_iff₀ hc).mp hu.le |>.trans_eq (mul_comm u c)
    rw [(hderiv u).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (pow_nonneg hu0 _)) (Real.exp_pos _).le
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  exact hanti hloga (hloga.trans hlog_le) hlog_le

private lemma log_10_lt : Real.log (10 : ℝ) < 2.3026 := by
  have h10 : (10 : ℝ) = 2 * 5 := by norm_num
  rw [h10, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

private lemma log_10_gt : 2.3025 < Real.log (10 : ℝ) := by
  have h10 : (10 : ℝ) = 2 * 5 := by norm_num
  rw [h10, Real.log_mul (by norm_num) (by norm_num)]
  linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]

private lemma log_4_lt : Real.log (4 : ℝ) < 1.3863 := by
  have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
  rw [h4, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith [Real.log_two_lt_d9]

set_option maxHeartbeats 800000 in
theorem psi_sub_theta_tight {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x) :
    0 ≤ Chebyshev.psi x - Chebyshev.theta x ∧
      Chebyshev.psi x - Chebyshev.theta x ≤ (1023 / 1000 : ℝ) * Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge27 : (27 : ℝ) ≤ Real.log x := by
    have h10 : (10 : ℝ) ^ (12 : ℕ) ≤ x := hx
    have hl : Real.log ((10 : ℝ) ^ (12 : ℕ)) ≤ Real.log x :=
      Real.log_le_log (by positivity) h10
    rw [Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    linarith [log_10_gt]
  have hlog_pos : 0 < Real.log x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsqrt_ge : (10 : ℝ) ^ 6 ≤ Real.sqrt x := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hcbrt_ge : (10 : ℝ) ^ 4 ≤ x ^ (1 / 3 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) ?_
    conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
    norm_num
    linarith
  have hN_ge7 : 7 ≤ ⌊Real.log x / Real.log 2⌋₊ := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlog2_pos]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  set N : ℕ := ⌊Real.log x / Real.log 2⌋₊
  have hN_le : (N : ℝ) ≤ Real.log x / Real.log 2 := Nat.floor_le (div_nonneg hlog_pos.le hlog2_pos.le)
  have hdiff : Chebyshev.psi x - Chebyshev.theta x =
      ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta hx2]
    ring
  have hsplit_sum :
      ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) =
      Chebyshev.theta (x ^ ((1 : ℝ) / (2 : ℕ))) +
      Chebyshev.theta (x ^ ((1 : ℝ) / (3 : ℕ))) +
      Chebyshev.theta (x ^ ((1 : ℝ) / (4 : ℕ))) +
      Chebyshev.theta (x ^ ((1 : ℝ) / (5 : ℕ))) +
      Chebyshev.theta (x ^ ((1 : ℝ) / (6 : ℕ))) +
      ∑ n ∈ Finset.Icc 7 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
    let f : ℕ → ℝ := fun n => Chebyshev.theta (x ^ ((1 : ℝ) / n))
    have hstep (k : ℕ) (hkN : k < N) :
        ∑ n ∈ Finset.Icc k N, f n = f k + ∑ n ∈ Finset.Icc (k + 1) N, f n := by
      have hins : Finset.Icc k N = insert k (Finset.Icc (k + 1) N) := by
        ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hins, Finset.sum_insert (by simp)]
    have hs2 := hstep 2 (by omega)
    have hs3 := hstep 3 (by omega)
    have hs4 := hstep 4 (by omega)
    have hs5 := hstep 5 (by omega)
    have hs6 := hstep 6 (by omega)
    dsimp [f] at hs2 hs3 hs4 hs5 hs6
    linarith
  -- Bound for n = 2
  have hn2 : Chebyshev.theta (x ^ ((1 : ℝ) / (2 : ℕ))) ≤ (100765 / 100000 : ℝ) * Real.sqrt x := by
    have heq : x ^ ((1 : ℝ) / (2 : ℕ)) = Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    rw [heq]
    have ht73 : (73.2 : ℝ) ≤ Real.sqrt x := by linarith
    have hsch := (abs_le.mp (schoenfeld_psi ht73)).2
    have hth : Chebyshev.theta (Real.sqrt x) ≤ Chebyshev.psi (Real.sqrt x) :=
      Chebyshev.theta_le_psi (Real.sqrt x)
    have hrt_t : Real.sqrt (Real.sqrt x) = (Real.sqrt x) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hlogt : 4 ≤ Real.log ((10 : ℝ) ^ 6) := by
      rw [Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith [log_10_gt]
    have hanti := log_pow_div_rpow_antitone (k := 2) (by omega) (c := (1 / 2 : ℝ)) (a := (10 : ℝ) ^ 6) (by norm_num)
      (by positivity) (by have h4 : ((2 : ℕ) : ℝ) / (1 / 2 : ℝ) = 4 := by { norm_num }; exact h4 ▸ hlogt) hsqrt_ge
    have hrhs_t : Real.log (Real.sqrt x) ^ 2 / Real.sqrt (Real.sqrt x) ≤
        (Real.log ((10 : ℝ) ^ 6)) ^ 2 / (10 : ℝ) ^ 3 := by
      have h106 : ((10 : ℝ) ^ 6) ^ (1 / 2 : ℝ) = (10 : ℝ) ^ 3 := by
        rw [← Real.rpow_natCast (10 : ℝ) 6, ← Real.rpow_mul (by norm_num)]
        norm_num
      rwa [← hrt_t, h106] at hanti
    have hlog106 : Real.log ((10 : ℝ) ^ 6) ≤ 6 * 2.3026 := by
      rw [Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith [log_10_lt]
    have hsq_num : Real.log ((10 : ℝ) ^ 6) ^ 2 / (10 : ℝ) ^ 3 ≤ 191 / 1000 := by
      have hnonneg : 0 ≤ Real.log ((10 : ℝ) ^ 6) := Real.log_nonneg (by norm_num)
      have hsq := pow_le_pow_left₀ hnonneg hlog106 2
      nlinarith
    have hdiv_pi : (Real.log (Real.sqrt x)) ^ 2 / Real.sqrt (Real.sqrt x) / (8 * Real.pi) ≤ 765 / 100000 := by
      have h1 : (Real.log (Real.sqrt x)) ^ 2 / Real.sqrt (Real.sqrt x) / (8 * Real.pi) ≤
          (191 / 1000 : ℝ) / (8 * Real.pi) :=
        div_le_div_of_nonneg_right (hrhs_t.trans hsq_num) (by positivity)
      have h2 : (191 / 1000 : ℝ) / (8 * Real.pi) ≤ (191 / 1000 : ℝ) / (8 * 3.1415) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d4])
      linarith
    have hmul_rt : Real.sqrt (Real.sqrt x) * (Real.log (Real.sqrt x)) ^ 2 / (8 * Real.pi) =
        ((Real.log (Real.sqrt x)) ^ 2 / Real.sqrt (Real.sqrt x) / (8 * Real.pi)) * Real.sqrt x := by
      have hne : Real.sqrt (Real.sqrt x) ≠ 0 := (Real.sqrt_pos.mpr hsqrt_pos).ne'
      have hsq : Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) = Real.sqrt x := Real.mul_self_sqrt hsqrt_pos.le
      calc Real.sqrt (Real.sqrt x) * (Real.log (Real.sqrt x)) ^ 2 / (8 * Real.pi)
          = ((Real.log (Real.sqrt x)) ^ 2 / Real.sqrt (Real.sqrt x) / (8 * Real.pi)) *
              (Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x)) := by field_simp [hne, Real.pi_ne_zero]
        _ = ((Real.log (Real.sqrt x)) ^ 2 / Real.sqrt (Real.sqrt x) / (8 * Real.pi)) * Real.sqrt x := by rw [hsq]
    have hmul_le := mul_le_mul_of_nonneg_right hdiv_pi hsqrt_pos.le
    linarith
  -- Bound for n = 3
  have hn3 : Chebyshev.theta (x ^ ((1 : ℝ) / (3 : ℕ))) ≤ (1035 / 100000 : ℝ) * Real.sqrt x := by
    let t : ℝ := x ^ (1 / 3 : ℝ)
    have heq : x ^ ((1 : ℝ) / (3 : ℕ)) = t := by norm_num [t]
    rw [heq]
    have ht73 : (73.2 : ℝ) ≤ t := by linarith
    have hsch := (abs_le.mp (schoenfeld_psi ht73)).2
    have hth : Chebyshev.theta t ≤ Chebyshev.psi t := Chebyshev.theta_le_psi t
    have hlogt : 4 ≤ Real.log ((10 : ℝ) ^ 4) := by
      rw [Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith [log_10_gt]
    have hanti := log_pow_div_rpow_antitone (k := 2) (by omega) (c := (1 / 2 : ℝ)) (a := (10 : ℝ) ^ 4) (by norm_num)
      (by positivity) (by have h4 : ((2 : ℕ) : ℝ) / (1 / 2 : ℝ) = 4 := by { norm_num }; exact h4 ▸ hlogt) hcbrt_ge
    have hrt_t : Real.sqrt t = t ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hrhs_t : Real.log t ^ 2 / Real.sqrt t ≤ (Real.log ((10 : ℝ) ^ 4)) ^ 2 / (10 : ℝ) ^ 2 := by
      have h104 : ((10 : ℝ) ^ 4) ^ (1 / 2 : ℝ) = (10 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast (10 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      rwa [← hrt_t, h104] at hanti
    have hlog104 : Real.log ((10 : ℝ) ^ 4) ≤ 4 * 2.3026 := by
      rw [Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith [log_10_lt]
    have hsq_num : Real.log ((10 : ℝ) ^ 4) ^ 2 / (10 : ℝ) ^ 2 ≤ 85 / 100 := by
      have hnonneg : 0 ≤ Real.log ((10 : ℝ) ^ 4) := Real.log_nonneg (by norm_num)
      have hsq := pow_le_pow_left₀ hnonneg hlog104 2
      nlinarith
    have hdiv_pi : (Real.log t) ^ 2 / Real.sqrt t / (8 * Real.pi) ≤ 35 / 1000 := by
      have h1 : (Real.log t) ^ 2 / Real.sqrt t / (8 * Real.pi) ≤ (85 / 100 : ℝ) / (8 * Real.pi) :=
        div_le_div_of_nonneg_right (hrhs_t.trans hsq_num) (by positivity)
      have h2 : (85 / 100 : ℝ) / (8 * Real.pi) ≤ (85 / 100 : ℝ) / (8 * 3.1415) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d4])
      linarith
    have hmul_rt : Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) =
        ((Real.log t) ^ 2 / Real.sqrt t / (8 * Real.pi)) * t := by
      have ht_pos : 0 < t := by linarith
      have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
      calc Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi)
          = ((Real.log t) ^ 2 / Real.sqrt t / (8 * Real.pi)) * (Real.sqrt t * Real.sqrt t) := by
            field_simp [hne, Real.pi_ne_zero]
        _ = ((Real.log t) ^ 2 / Real.sqrt t / (8 * Real.pi)) * t := by rw [hsq]
    have ht_le_psi : t + Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) ≤ (1035 / 1000 : ℝ) * t := by
      have ht_pos : 0 < t := by linarith
      have hmul := mul_le_mul_of_nonneg_right hdiv_pi ht_pos.le
      linarith
    have ht_le_sqrt : (100 : ℝ) * t ≤ Real.sqrt x := by
      refine Real.le_sqrt_of_sq_le ?_
      have hpow6 : t ^ 6 = x ^ 2 := by
        dsimp [t]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        norm_num
      have hpow3 : t ^ 3 = x := by
        dsimp [t]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        norm_num
      have h104 : (10000 : ℝ) ≤ t := by norm_num at hcbrt_ge; exact hcbrt_ge
      have ht3_le : (10000 : ℝ) * t ^ 2 ≤ t ^ 3 := by nlinarith
      nlinarith [sq_nonneg t]
    have hfin := mul_le_mul_of_nonneg_left ht_le_sqrt (by norm_num : (0 : ℝ) ≤ 1035 / 100000)
    linarith
  -- Bounds for n = 4, 5, 6
  have hn4 : Chebyshev.theta (x ^ ((1 : ℝ) / (4 : ℕ))) ≤ (139 / 100000 : ℝ) * Real.sqrt x := by
    have hth := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le ((1 : ℝ) / (4 : ℕ)))
    have hrpow : (1000 : ℝ) * x ^ ((1 : ℝ) / (4 : ℕ)) ≤ Real.sqrt x := by
      refine Real.le_sqrt_of_sq_le ?_
      have hx12 : (10 : ℝ) ^ 12 ≤ x := hx
      have h4 : (x ^ ((1 : ℝ) / (4 : ℕ))) ^ 4 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        norm_num
      have hx4 : (10 : ℝ) ^ 3 ≤ x ^ ((1 : ℝ) / (4 : ℕ)) := by
        refine le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) ?_
        rw [h4]; linarith
      have hsq : (10 : ℝ) ^ 6 ≤ (x ^ ((1 : ℝ) / (4 : ℕ))) ^ 2 := by nlinarith
      nlinarith [show (x ^ ((1 : ℝ) / (4 : ℕ))) ^ 4 = ((x ^ ((1 : ℝ) / (4 : ℕ))) ^ 2) ^ 2 by ring]
    have hm1 := mul_le_mul_of_nonneg_right log_4_lt.le (Real.rpow_nonneg hx0.le ((1 : ℝ) / (4 : ℕ)))
    have hm2 := mul_le_mul_of_nonneg_left hrpow (by norm_num : (0 : ℝ) ≤ 139 / 100000)
    linarith
  have hn5 : Chebyshev.theta (x ^ ((1 : ℝ) / (5 : ℕ))) ≤ (36 / 100000 : ℝ) * Real.sqrt x := by
    have hth := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le ((1 : ℝ) / (5 : ℕ)))
    have hrpow : (3981 : ℝ) * x ^ ((1 : ℝ) / (5 : ℕ)) ≤ Real.sqrt x := by
      refine Real.le_sqrt_of_sq_le ?_
      have hpow5 : (x ^ ((1 : ℝ) / (5 : ℕ))) ^ 5 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        norm_num
      have hpow10 : (x ^ ((1 : ℝ) / (5 : ℕ))) ^ 10 = x ^ 2 := by
        rw [show (10 : ℕ) = 5 * 2 by norm_num, pow_mul, hpow5]
      -- Wait: ((3981)^2 * x^(2/5))^5 = 3981^10 * x^2 <= x^5 for x >= 10^12
      -- because 3981^10 <= (10^3.6)^10 = 10^36 = (10^12)^3 <= x^3 !
      refine le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) hx0.le ?_
      have hpow3981 : (3981 : ℝ) ^ 10 ≤ x ^ 3 := by
        have h1 : (3981 : ℝ) ^ 10 ≤ ((10 : ℝ) ^ 12) ^ 3 := by exact_mod_cast (by decide : 3981 ^ 10 ≤ (10 ^ 12) ^ 3)
        have h2 : ((10 : ℝ) ^ 12) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hx 3
        exact h1.trans h2
      have lhs_eq : ((3981 : ℝ) * x ^ ((1 : ℝ) / (5 : ℕ))) ^ 2 =
          (3981 : ℝ) ^ 2 * (x ^ ((1 : ℝ) / (5 : ℕ))) ^ 2 := by ring
      rw [lhs_eq, mul_pow, ← pow_mul, ← pow_mul, hpow10]
      calc (3981 : ℝ) ^ 10 * x ^ 2 ≤ x ^ 3 * x ^ 2 := mul_le_mul_of_nonneg_right hpow3981 (sq_nonneg x)
        _ = x ^ 5 := by ring
    have hm1 := mul_le_mul_of_nonneg_right log_4_lt.le (Real.rpow_nonneg hx0.le ((1 : ℝ) / (5 : ℕ)))
    have hm2 := mul_le_mul_of_nonneg_left hrpow (by norm_num : (0 : ℝ) ≤ 36 / 100000)
    linarith
  have hn6 : Chebyshev.theta (x ^ ((1 : ℝ) / (6 : ℕ))) ≤ (14 / 100000 : ℝ) * Real.sqrt x := by
    have hth := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le ((1 : ℝ) / (6 : ℕ)))
    have hrpow : (10000 : ℝ) * x ^ ((1 : ℝ) / (6 : ℕ)) ≤ Real.sqrt x := by
      refine Real.le_sqrt_of_sq_le ?_
      have hpow6 : (x ^ ((1 : ℝ) / (6 : ℕ))) ^ 6 = x := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
        norm_num
      have hpow3 : (x ^ ((1 : ℝ) / (6 : ℕ))) ^ 2 * x ^ ((1 : ℝ) / (6 : ℕ)) * (x ^ ((1 : ℝ) / (6 : ℕ))) ^ 3 = x := by
        linarith only [hpow6]
      have hx6 : (100 : ℝ) ≤ x ^ ((1 : ℝ) / (6 : ℕ)) := by
        refine le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by positivity) ?_
        rw [hpow6]; linarith
      have hsq : (10000 : ℝ) ≤ (x ^ ((1 : ℝ) / (6 : ℕ))) ^ 2 := by nlinarith
      have h4 : (100000000 : ℝ) ≤ (x ^ ((1 : ℝ) / (6 : ℕ))) ^ 4 := by nlinarith
      have heq : (x ^ ((1 : ℝ) / (6 : ℕ))) ^ 6 = (x ^ ((1 : ℝ) / (6 : ℕ))) ^ 2 * (x ^ ((1 : ℝ) / (6 : ℕ))) ^ 4 := by ring
      rw [hpow6] at heq
      nlinarith
    have hm1 := mul_le_mul_of_nonneg_right log_4_lt.le (Real.rpow_nonneg hx0.le ((1 : ℝ) / (6 : ℕ)))
    have hm2 := mul_le_mul_of_nonneg_left hrpow (by norm_num : (0 : ℝ) ≤ 14 / 100000)
    linarith
  -- Bounds for n >= 7
  have hn_ge7 : ∑ n ∈ Finset.Icc 7 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) ≤
      (290 / 100000 : ℝ) * Real.sqrt x := by
    have hterm : ∀ n ∈ Finset.Icc 7 N,
        Chebyshev.theta (x ^ ((1 : ℝ) / n)) ≤ Real.log 4 * x ^ (1 / 7 : ℝ) := by
      intro n hn
      have hn7 : (7 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
      have hn7r : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
      have hexp : (1 : ℝ) / (n : ℝ) ≤ 1 / 7 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      calc Chebyshev.theta (x ^ ((1 : ℝ) / (n : ℝ)))
          ≤ Real.log 4 * x ^ ((1 : ℝ) / (n : ℝ)) :=
            Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg hx0.le _)
        _ ≤ Real.log 4 * x ^ (1 / 7 : ℝ) := by
            gcongr; linarith
    have hcard : ((Finset.Icc 7 N).card : ℝ) ≤ Real.log x / Real.log 2 := by
      rw [Nat.card_Icc]
      have hc : ((N + 1 - 7 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : N + 1 - 7 ≤ N)
      linarith
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have hprod_eq : (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 7 : ℝ)) =
        2 * (Real.log x / x ^ (5 / 14 : ℝ)) * Real.sqrt x := by
      rw [hlog4]
      have h7 : x ^ (1 / 7 : ℝ) = Real.sqrt x / x ^ (5 / 14 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hx0]
        congr 1; norm_num
      rw [h7]
      field_simp [hlog2_pos.ne']
    have hlog12 : Real.log ((10 : ℝ) ^ (12 : ℕ)) ≤ 12 * 2.3026 := by
      rw [Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith [log_10_lt]
    have hlog12_ge : ((1 : ℕ) : ℝ) / (5 / 14 : ℝ) ≤ Real.log ((10 : ℝ) ^ (12 : ℕ)) := by
      rw [Real.log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith [log_10_gt]
    have hanti := log_pow_div_rpow_antitone (k := 1) (by omega) (c := (5 / 14 : ℝ)) (a := (10 : ℝ) ^ (12 : ℕ))
      (by norm_num) (by positivity) hlog12_ge hx
    have hnum14 : (19306 : ℝ) ≤ ((10 : ℝ) ^ (12 : ℕ)) ^ (5 / 14 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (by decide : 14 ≠ 0) (by positivity) ?_
      have hr : (((10 : ℝ) ^ (12 : ℕ)) ^ (5 / 14 : ℝ)) ^ 14 = ((10 : ℝ) ^ 12) ^ 5 := by
        conv_lhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hr]
      exact_mod_cast (by decide : 19306 ^ 14 ≤ (10 ^ 12) ^ 5)
    have hrate : 2 * (Real.log x / x ^ (5 / 14 : ℝ)) ≤ 290 / 100000 := by
      have h1 : Real.log x / x ^ (5 / 14 : ℝ) ≤
          Real.log ((10 : ℝ) ^ (12 : ℕ)) / ((10 : ℝ) ^ (12 : ℕ)) ^ (5 / 14 : ℝ) := by
        simpa only [pow_one] using hanti
      have h2 : Real.log ((10 : ℝ) ^ (12 : ℕ)) / ((10 : ℝ) ^ (12 : ℕ)) ^ (5 / 14 : ℝ) ≤
          (12 * 2.3026 : ℝ) / 19306 := by
        exact div_le_div₀ (by norm_num) hlog12 (by norm_num) hnum14
      linarith
    calc ∑ n ∈ Finset.Icc 7 N, Chebyshev.theta (x ^ ((1 : ℝ) / n))
        ≤ ∑ _n ∈ Finset.Icc 7 N, (Real.log 4 * x ^ (1 / 7 : ℝ)) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 7 N).card : ℝ) * (Real.log 4 * x ^ (1 / 7 : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log x / Real.log 2) * (Real.log 4 * x ^ (1 / 7 : ℝ)) := by
          gcongr
      _ = 2 * (Real.log x / x ^ (5 / 14 : ℝ)) * Real.sqrt x := hprod_eq
      _ ≤ (290 / 100000 : ℝ) * Real.sqrt x := mul_le_mul_of_nonneg_right hrate hsqrt_pos.le
  refine ⟨sub_nonneg.mpr (Chebyshev.theta_le_psi x), ?_⟩
  rw [hdiff, hsplit_sum]
  linarith [hn2, hn3, hn4, hn5, hn6, hn_ge7]

set_option maxHeartbeats 800000 in
theorem psi_sub_theta_ge {x : ℝ} (hx : (10 : ℝ) ^ (12 : ℕ) ≤ x) :
    (988 / 1000 : ℝ) * Real.sqrt x ≤ Chebyshev.psi x - Chebyshev.theta x := by
  have hx0 : 0 < x := by linarith
  have hx2 : (2 : ℝ) ≤ x := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge27 : (27 : ℝ) ≤ Real.log x := by
    have hl := Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    linarith [log_10_gt]
  have hlog_pos : 0 < Real.log x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsqrt_ge : (10 : ℝ) ^ 6 ≤ Real.sqrt x := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hN_ge7 : 7 ≤ ⌊Real.log x / Real.log 2⌋₊ := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlog2_pos]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  set N : ℕ := ⌊Real.log x / Real.log 2⌋₊
  have hdiff : Chebyshev.psi x - Chebyshev.theta x =
      ∑ n ∈ Finset.Icc 2 N, Chebyshev.theta (x ^ ((1 : ℝ) / n)) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta hx2]
    ring
  have hsingle : Chebyshev.theta (Real.sqrt x) ≤ Chebyshev.psi x - Chebyshev.theta x := by
    rw [hdiff]
    have h2mem : (2 : ℕ) ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hle := Finset.single_le_sum (f := fun n : ℕ => Chebyshev.theta (x ^ ((1 : ℝ) / n)))
      (fun n _ => Chebyshev.theta_nonneg (x ^ ((1 : ℝ) / n))) h2mem
    have heq : x ^ ((1 : ℝ) / ((2 : ℕ) : ℝ)) = Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      norm_num
    simpa only [heq] using hle
  set t : ℝ := Real.sqrt x
  have ht0 : 0 < t := hsqrt_pos
  have ht2 : (2 : ℝ) ≤ t := by linarith
  have hlogt_ge : (13.815 : ℝ) ≤ Real.log t := by
    have hl := Real.log_le_log (by positivity) hsqrt_ge
    rw [Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    linarith [log_10_gt]
  have hlogt_pos : 0 < Real.log t := by linarith
  have hsch := (abs_le.mp (schoenfeld_psi (by linarith : (73.2 : ℝ) ≤ t))).1
  have hrt_t : Real.sqrt t = t ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow t
  have hanti_half := log_pow_div_rpow_antitone (k := 2) (by omega) (c := (1 / 2 : ℝ))
    (a := (10 : ℝ) ^ 6) (by norm_num) (by positivity) (by
      have hlogt6 : (4 : ℝ) ≤ Real.log ((10 : ℝ) ^ 6) := by
        rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; linarith [log_10_gt]
      simpa only [show ((2 : ℕ) : ℝ) / (1 / 2 : ℝ) = 4 by norm_num] using hlogt6) hsqrt_ge
  have hrhs_half : Real.log t ^ 2 / Real.sqrt t ≤ (Real.log ((10 : ℝ) ^ 6)) ^ 2 / (10 : ℝ) ^ 3 := by
    have h106 : ((10 : ℝ) ^ 6) ^ (1 / 2 : ℝ) = (10 : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast (10 : ℝ) 6, ← Real.rpow_mul (by norm_num)]; norm_num
    rwa [← hrt_t, h106] at hanti_half
  have hlog106 : Real.log ((10 : ℝ) ^ 6) ≤ 6 * 2.3026 := by
    rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; linarith [log_10_lt]
  have hsq_num : Real.log ((10 : ℝ) ^ 6) ^ 2 / (10 : ℝ) ^ 3 ≤ 191 / 1000 := by
    have hnonneg : 0 ≤ Real.log ((10 : ℝ) ^ 6) := Real.log_nonneg (by norm_num)
    have hsq := pow_le_pow_left₀ hnonneg hlog106 2
    nlinarith
  have hdiv_pi : Real.log t ^ 2 / Real.sqrt t / (8 * Real.pi) ≤ 765 / 100000 := by
    have h1 : Real.log t ^ 2 / Real.sqrt t / (8 * Real.pi) ≤ (191 / 1000 : ℝ) / (8 * Real.pi) :=
      div_le_div_of_nonneg_right (hrhs_half.trans hsq_num) (by positivity)
    have h2 : (191 / 1000 : ℝ) / (8 * Real.pi) ≤ (191 / 1000 : ℝ) / (8 * 3.1415) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [Real.pi_gt_d4])
    linarith
  have hpsi_t : (1 - 765 / 100000 : ℝ) * t ≤ Chebyshev.psi t := by
    have hmul_rt : Real.sqrt t * Real.log t ^ 2 / (8 * Real.pi) =
        (Real.log t ^ 2 / Real.sqrt t / (8 * Real.pi)) * t := by
      have hne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht0).ne'
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
      calc Real.sqrt t * Real.log t ^ 2 / (8 * Real.pi)
          = (Real.log t ^ 2 / Real.sqrt t / (8 * Real.pi)) * (Real.sqrt t * Real.sqrt t) := by
            field_simp [hne, Real.pi_ne_zero]
        _ = (Real.log t ^ 2 / Real.sqrt t / (8 * Real.pi)) * t := by rw [hsq]
    have hmul_le := mul_le_mul_of_nonneg_right hdiv_pi ht0.le
    linarith
  set M' : ℕ := ⌊Real.log t / Real.log 2⌋₊
  have hM'_ge : 3 ≤ M' := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlog2_pos]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have hM'_le : (M' : ℝ) ≤ Real.log t / Real.log 2 := Nat.floor_le (div_nonneg hlogt_pos.le hlog2_pos.le)
  have hdiff_t : Chebyshev.psi t - Chebyshev.theta t =
      ∑ n ∈ Finset.Icc 2 M', Chebyshev.theta (t ^ ((1 : ℝ) / n)) := by
    rw [Chebyshev.psi_eq_theta_add_sum_theta ht2]
    ring
  have hsplit_t : Chebyshev.psi t - Chebyshev.theta t =
      Chebyshev.theta (t ^ ((1 : ℝ) / (2 : ℕ))) +
      ∑ n ∈ Finset.Icc 3 M', Chebyshev.theta (t ^ ((1 : ℝ) / n)) := by
    rw [hdiff_t]
    have hins : Finset.Icc 2 M' = insert 2 (Finset.Icc 3 M') := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hins, Finset.sum_insert (by simp)]
  have ht2_bd : Chebyshev.theta (t ^ ((1 : ℝ) / (2 : ℕ))) ≤ (139 / 100000 : ℝ) * t := by
    have hth := Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0.le ((1 : ℝ) / (2 : ℕ)))
    have hpow2 : (1000 : ℝ) * t ^ ((1 : ℝ) / (2 : ℕ)) ≤ t := by
      have heq : t ^ ((1 : ℝ) / (2 : ℕ)) = Real.sqrt t := by rw [Real.sqrt_eq_rpow]; norm_num
      rw [heq]
      have hrt : (1000 : ℝ) ≤ Real.sqrt t := Real.le_sqrt_of_sq_le (by linarith)
      calc (1000 : ℝ) * Real.sqrt t ≤ Real.sqrt t * Real.sqrt t :=
            mul_le_mul_of_nonneg_right hrt (Real.sqrt_nonneg _)
        _ = t := Real.mul_self_sqrt ht0.le
    have hm1 := mul_le_mul_of_nonneg_right log_4_lt.le (Real.rpow_nonneg ht0.le ((1 : ℝ) / (2 : ℕ)))
    have hm2 := mul_le_mul_of_nonneg_left hpow2 (by norm_num : (0 : ℝ) ≤ 139 / 100000)
    linarith
  have ht_ge3 : ∑ n ∈ Finset.Icc 3 M', Chebyshev.theta (t ^ ((1 : ℝ) / n)) ≤ (280 / 100000 : ℝ) * t := by
    have hterm : ∀ n ∈ Finset.Icc 3 M',
        Chebyshev.theta (t ^ ((1 : ℝ) / n)) ≤ Real.log 4 * t ^ (1 / 3 : ℝ) := by
      intro n hn
      have hn3 : (3 : ℕ) ≤ n := (Finset.mem_Icc.mp hn).1
      have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      have hexp : (1 : ℝ) / (n : ℝ) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      calc Chebyshev.theta (t ^ ((1 : ℝ) / (n : ℝ)))
          ≤ Real.log 4 * t ^ ((1 : ℝ) / (n : ℝ)) :=
            Chebyshev.theta_le_log4_mul_x (Real.rpow_nonneg ht0.le _)
        _ ≤ Real.log 4 * t ^ (1 / 3 : ℝ) := by gcongr; linarith
    have hcard : ((Finset.Icc 3 M').card : ℝ) ≤ Real.log t / Real.log 2 := by
      rw [Nat.card_Icc]
      have hc : ((M' + 1 - 3 : ℕ) : ℝ) ≤ (M' : ℝ) := by exact_mod_cast (by omega : M' + 1 - 3 ≤ M')
      linarith
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    have hprod_eq : (Real.log t / Real.log 2) * (Real.log 4 * t ^ (1 / 3 : ℝ)) =
        2 * (Real.log t / t ^ (2 / 3 : ℝ)) * t := by
      rw [hlog4]
      have h3 : t ^ (1 / 3 : ℝ) = t / t ^ (2 / 3 : ℝ) := by
        have hpos23 : 0 < t ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ht0 _
        rw [eq_div_iff hpos23.ne', ← Real.rpow_add ht0]
        norm_num
      rw [h3]; field_simp [hlog2_pos.ne']
    have hlogt_ge32 : ((1 : ℕ) : ℝ) / (2 / 3 : ℝ) ≤ Real.log ((10 : ℝ) ^ 6) := by
      rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; linarith [log_10_gt]
    have hanti23 := log_pow_div_rpow_antitone (k := 1) (by omega) (c := (2 / 3 : ℝ))
      (a := (10 : ℝ) ^ 6) (by norm_num) (by positivity) hlogt_ge32 hsqrt_ge
    have h104 : ((10 : ℝ) ^ 6) ^ (2 / 3 : ℝ) = (10 : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hrate : 2 * (Real.log t / t ^ (2 / 3 : ℝ)) ≤ 280 / 100000 := by
      have h1 : Real.log t / t ^ (2 / 3 : ℝ) ≤
          Real.log ((10 : ℝ) ^ 6) / ((10 : ℝ) ^ 6) ^ (2 / 3 : ℝ) := by
        simpa only [pow_one] using hanti23
      rw [h104] at h1
      have h2 : Real.log ((10 : ℝ) ^ 6) / (10 : ℝ) ^ 4 ≤ (6 * 2.3026 : ℝ) / 10000 :=
        (div_le_div_of_nonneg_right hlog106 (by positivity)).trans_eq (by norm_num)
      linarith
    calc ∑ n ∈ Finset.Icc 3 M', Chebyshev.theta (t ^ ((1 : ℝ) / n))
        ≤ ∑ _n ∈ Finset.Icc 3 M', (Real.log 4 * t ^ (1 / 3 : ℝ)) := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 3 M').card : ℝ) * (Real.log 4 * t ^ (1 / 3 : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.log t / Real.log 2) * (Real.log 4 * t ^ (1 / 3 : ℝ)) := by gcongr
      _ = 2 * (Real.log t / t ^ (2 / 3 : ℝ)) * t := hprod_eq
      _ ≤ (280 / 100000 : ℝ) * t := mul_le_mul_of_nonneg_right hrate ht0.le
  linarith

theorem crossover_up {x : ℝ} (hx : (1872000000000 : ℝ) ≤ x) :
    x / ((10080 : ℝ) * Real.log x) - (988 / 1000 : ℝ) * Real.sqrt x ≤ thetaBudget x := by
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsqrt_ge : (1368210 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have hlog_x0_lt : Real.log (1872000000000 : ℝ) ≤ 28.42 := by
    have hle : (1872000000000 : ℝ) ≤ (2 : ℝ) ^ (41 : ℕ) := by norm_num
    have hl := Real.log_le_log (by positivity) hle
    rw [Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    linarith [Real.log_two_lt_d9]
  have hlog_x0_ge : (27 : ℝ) ≤ Real.log (1872000000000 : ℝ) := by
    have hge : (2 : ℝ) ^ (40 : ℕ) ≤ (1872000000000 : ℝ) := by norm_num
    have hl := Real.log_le_log (by positivity) hge
    rw [Real.log_pow] at hl
    norm_num only [Nat.cast_ofNat] at hl
    linarith [Real.log_two_gt_d9]
  have hanti_half := log_pow_div_rpow_antitone (k := 1) (by omega) (c := (1 / 2 : ℝ))
    (a := (1872000000000 : ℝ)) (by norm_num) (by positivity) (by norm_num; linarith) hx
  have hanti_sixth := log_pow_div_rpow_antitone (k := 1) (by omega) (c := (1 / 6 : ℝ))
    (a := (1872000000000 : ℝ)) (by norm_num) (by positivity) (by norm_num; linarith) hx
  have hcbrt6 : (111 : ℝ) ≤ (1872000000000 : ℝ) ^ (1 / 6 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by positivity) ?_
    have hr : ((1872000000000 : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = 1872000000000 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hr]; norm_num
  have hterm_cbrt : 2 * x ^ (1 / 3 : ℝ) * Real.log x ≤ (513 / 1000 : ℝ) * Real.sqrt x := by
    have heq : x ^ (1 / 3 : ℝ) * Real.log x = (Real.log x / x ^ (1 / 6 : ℝ)) * Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      have hpos16 : 0 < x ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hx0 _
      have hm : x ^ (1 / 3 : ℝ) * x ^ (1 / 6 : ℝ) = x ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hx0]; congr 1; norm_num
      field_simp [hpos16.ne']
      linarith [hm]
    have hr1 : Real.log x / x ^ (1 / 6 : ℝ) ≤ 28.42 / 111 := by
      have h1 : Real.log x / x ^ (1 / 6 : ℝ) ≤
          Real.log (1872000000000 : ℝ) / (1872000000000 : ℝ) ^ (1 / 6 : ℝ) := by
        simpa only [pow_one] using hanti_sixth
      exact h1.trans (div_le_div₀ (by norm_num) hlog_x0_lt (by norm_num) hcbrt6)
    rw [mul_assoc, heq]
    nlinarith [hsqrt_pos]
  have hlog_div_sqrt_rate : Real.log x / Real.sqrt x ≤ 28.42 / 1368210 := by
    have ha : Real.log x / x ^ (1 / 2 : ℝ) ≤
        Real.log (1872000000000 : ℝ) / (1872000000000 : ℝ) ^ (1 / 2 : ℝ) := by
      simpa only [pow_one] using hanti_half
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at ha
    have hrt : (1368210 : ℝ) ≤ Real.sqrt 1872000000000 := Real.le_sqrt_of_sq_le (by norm_num)
    exact ha.trans (div_le_div₀ (by norm_num) hlog_x0_lt (by norm_num) hrt)
  have hterm_log : 3 * Real.log x ≤ (1 / 10000 : ℝ) * Real.sqrt x := by
    have hmul := mul_le_mul_of_nonneg_right hlog_div_sqrt_rate hsqrt_pos.le
    rw [div_mul_cancel₀ _ hsqrt_pos.ne'] at hmul
    linarith
  have hsum_sub : (Real.log 4 - (988 / 1000 : ℝ)) * Real.sqrt x +
      2 * x ^ (1 / 3 : ℝ) * Real.log x + 3 * Real.log x ≤ (912 / 1000 : ℝ) * Real.sqrt x := by
    have hl4 := mul_le_mul_of_nonneg_right log_4_lt.le hsqrt_pos.le
    linarith
  have hlog_div_sqrt : (45965 : ℝ) * Real.log x ≤ Real.sqrt x := by
    have hmul := mul_le_mul_of_nonneg_right hlog_div_sqrt_rate hsqrt_pos.le
    rw [div_mul_cancel₀ _ hsqrt_pos.ne'] at hmul
    linarith
  have hdiff_budget : (912 / 1000 : ℝ) * Real.sqrt x ≤ x / ((50400 : ℝ) * Real.log x) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have hmul := mul_le_mul_of_nonneg_left hlog_div_sqrt hsqrt_pos.le
    nlinarith
  have hsplit_eq : x / ((8400 : ℝ) * Real.log x) - x / ((10080 : ℝ) * Real.log x) =
      x / ((50400 : ℝ) * Real.log x) := by
    field_simp [hlog_pos.ne']; ring
  unfold thetaBudget
  linarith

theorem crossover_lo {x : ℝ} (hx : (20000000000000 : ℝ) ≤ x) :
    x / ((10080 : ℝ) * Real.log x) + (1023 / 1000 : ℝ) * Real.sqrt x ≤ thetaBudget x := by
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hlog_20e12 : Real.log (20000000000000 : ℝ) ≤ 30.627 := by
    have hle : (20000000000000 : ℝ) = (2 : ℝ) ^ 14 * (5 : ℝ) ^ 13 := by norm_num
    rw [hle, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hlog_20e12_ge : (30 : ℝ) ≤ Real.log (20000000000000 : ℝ) := by
    have hle : (20000000000000 : ℝ) = (2 : ℝ) ^ 14 * (5 : ℝ) ^ 13 := by norm_num
    rw [hle, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hanti_half := log_pow_div_rpow_antitone (k := 1) (by omega) (c := (1 / 2 : ℝ))
    (a := (20000000000000 : ℝ)) (by norm_num) (by positivity) (by norm_num; linarith) hx
  have hanti_sixth := log_pow_div_rpow_antitone (k := 1) (by omega) (c := (1 / 6 : ℝ))
    (a := (20000000000000 : ℝ)) (by norm_num) (by positivity) (by norm_num; linarith) hx
  have hcbrt6 : (164 : ℝ) ≤ (20000000000000 : ℝ) ^ (1 / 6 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (by decide : 6 ≠ 0) (by positivity) ?_
    have hr : ((20000000000000 : ℝ) ^ (1 / 6 : ℝ)) ^ 6 = 20000000000000 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hr]; norm_num
  have hrt_20 : (4472135 : ℝ) ≤ Real.sqrt 20000000000000 := Real.le_sqrt_of_sq_le (by norm_num)
  have hterm_cbrt : 2 * x ^ (1 / 3 : ℝ) * Real.log x ≤ (374 / 1000 : ℝ) * Real.sqrt x := by
    have heq : x ^ (1 / 3 : ℝ) * Real.log x = (Real.log x / x ^ (1 / 6 : ℝ)) * Real.sqrt x := by
      rw [Real.sqrt_eq_rpow]
      have hpos16 : 0 < x ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hx0 _
      have hm : x ^ (1 / 3 : ℝ) * x ^ (1 / 6 : ℝ) = x ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hx0]; congr 1; norm_num
      field_simp [hpos16.ne']
      linarith [hm]
    have hr1 : Real.log x / x ^ (1 / 6 : ℝ) ≤ 30.627 / 164 := by
      have h1 : Real.log x / x ^ (1 / 6 : ℝ) ≤
          Real.log (20000000000000 : ℝ) / (20000000000000 : ℝ) ^ (1 / 6 : ℝ) := by
        simpa only [pow_one] using hanti_sixth
      exact h1.trans (div_le_div₀ (by norm_num) hlog_20e12 (by norm_num) hcbrt6)
    rw [mul_assoc, heq]
    nlinarith [hsqrt_pos]
  have hlog_div_sqrt_rate : Real.log x / Real.sqrt x ≤ 30.627 / 4472135 := by
    have ha : Real.log x / x ^ (1 / 2 : ℝ) ≤
        Real.log (20000000000000 : ℝ) / (20000000000000 : ℝ) ^ (1 / 2 : ℝ) := by
      simpa only [pow_one] using hanti_half
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at ha
    exact ha.trans (div_le_div₀ (by norm_num) hlog_20e12 (by norm_num) hrt_20)
  have hterm_log : 3 * Real.log x ≤ (1 / 10000 : ℝ) * Real.sqrt x := by
    have hmul := mul_le_mul_of_nonneg_right hlog_div_sqrt_rate hsqrt_pos.le
    rw [div_mul_cancel₀ _ hsqrt_pos.ne'] at hmul
    linarith
  have hsum_sub : (1023 / 1000 : ℝ) * Real.sqrt x +
      (Real.log 4 * Real.sqrt x + 2 * x ^ (1 / 3 : ℝ) * Real.log x + 3 * Real.log x) ≤
      (2784 / 1000 : ℝ) * Real.sqrt x := by
    have hl4 := mul_le_mul_of_nonneg_right log_4_lt.le hsqrt_pos.le
    linarith
  -- 2.784 * 50400 = 140313.6 <= 140314; 140314 * 30.627 = 4.297e6 <= 4.472e6!
  have hlog_div_sqrt : (140314 : ℝ) * Real.log x ≤ Real.sqrt x := by
    have hmul := mul_le_mul_of_nonneg_right hlog_div_sqrt_rate hsqrt_pos.le
    rw [div_mul_cancel₀ _ hsqrt_pos.ne'] at hmul
    linarith
  have hdiff_budget : (2784 / 1000 : ℝ) * Real.sqrt x ≤ x / ((50400 : ℝ) * Real.log x) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
    have hmul := mul_le_mul_of_nonneg_left hlog_div_sqrt hsqrt_pos.le
    nlinarith
  have hsplit_eq : x / ((8400 : ℝ) * Real.log x) - x / ((10080 : ℝ) * Real.log x) =
      x / ((50400 : ℝ) * Real.log x) := by
    field_simp [hlog_pos.ne']; ring
  unfold thetaBudget
  linarith

theorem rhs_theta_up_mono {a b : ℝ} (ha : (10 : ℝ) ^ (11 : ℕ) ≤ a) (hab : a ≤ b) :
    a + thetaBudget a ≤ b + thetaBudget b := by
  let g : ℝ → ℝ := fun x => x + thetaBudget x
  have hlog_ge25 : ∀ x ∈ Set.Ici ((10 : ℝ) ^ (11 : ℕ)), (25 : ℝ) ≤ Real.log x := by
    intro x hx
    have h1 := Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at h1
    norm_num only [Nat.cast_ofNat] at h1
    linarith [log_10_gt]
  have hmono : MonotoneOn g (Set.Ici ((10 : ℝ) ^ (11 : ℕ))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · intro x hx
      rw [Set.mem_Ici] at hx
      have hx0 : 0 < x := by linarith
      have hlog0 : Real.log x ≠ 0 := by linarith [hlog_ge25 x hx]
      exact ContinuousAt.continuousWithinAt (by
        unfold g thetaBudget
        fun_prop (disch := first | exact hx0.ne' | exact hx0 | positivity))
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      have hlog0 : Real.log x ≠ 0 := by linarith [hlog_ge25 x (Set.Ioi_subset_Ici_self hx)]
      exact (DifferentiableAt.differentiableWithinAt (by
        unfold g thetaBudget
        fun_prop (disch := first | exact hx0.ne' | exact hx0 | positivity)))
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      have hx0 : 0 < x := by linarith
      have hlog25 : (25 : ℝ) ≤ Real.log x := hlog_ge25 x (le_of_lt hx)
      have hlog0 : Real.log x ≠ 0 := by linarith
      have h1 : HasDerivAt (fun t => t / ((8400 : ℝ) * Real.log t))
          ((Real.log x - 1) / (8400 * (Real.log x) ^ 2)) x := by
        have ht := (hasDerivAt_id' x).div ((Real.hasDerivAt_log hx0.ne').const_mul 8400) (by positivity)
        exact (ht.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
          (by field_simp [hx0.ne', hlog0])
      have h2 : HasDerivAt (fun t => Real.log 4 * Real.sqrt t) (Real.log 4 / (2 * Real.sqrt x)) x := by
        have ht := (Real.hasDerivAt_sqrt hx0.ne').const_mul (Real.log 4)
        convert ht using 1; ring
      have h3 : HasDerivAt (fun t => 2 * t ^ (1 / 3 : ℝ) * Real.log t)
          ((2 / 3 : ℝ) * x ^ (-2 / 3 : ℝ) * Real.log x + 2 * x ^ (1 / 3 : ℝ) / x) x := by
        have ha' : HasDerivAt (fun t => 2 * t ^ (1 / 3 : ℝ)) (2 * ((1 / 3 : ℝ) * x ^ ((1 / 3 : ℝ) - 1))) x :=
          (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hx0.ne')).const_mul 2
        have hm := ha'.mul (Real.hasDerivAt_log hx0.ne')
        convert hm using 1; norm_num; ring
      have h4 : HasDerivAt (fun t => 3 * Real.log t) (3 / x) x := by
        simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hx0.ne').const_mul 3
      have htot : HasDerivAt g (1 + (Real.log x - 1) / (8400 * (Real.log x) ^ 2) -
          (Real.log 4 / (2 * Real.sqrt x) + ((2 / 3 : ℝ) * x ^ (-2 / 3 : ℝ) * Real.log x +
            2 * x ^ (1 / 3 : ℝ) / x) + 3 / x)) x :=
        (((hasDerivAt_id' x).add h1).sub ((h2.add h3).add h4)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => by dsimp [g, thetaBudget]; ring)
      have hderiv_eq : deriv g x = 1 + (Real.log x - 1) / (8400 * (Real.log x) ^ 2) -
          (Real.log 4 / (2 * Real.sqrt x) + (2 / 3 : ℝ) * x ^ (-2 / 3 : ℝ) * Real.log x +
            2 * x ^ (1 / 3 : ℝ) / x + 3 / x) := by
        rw [htot.deriv]; ring
      rw [hderiv_eq]
      have hpos1 : 0 ≤ (Real.log x - 1) / (8400 * (Real.log x) ^ 2) :=
        div_nonneg (by linarith) (by positivity)
      have hrt : (300000 : ℝ) ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
      have hsub1 : Real.log 4 / (2 * Real.sqrt x) ≤ 1 / 1000 := by
        have h1' : Real.log 4 / (2 * Real.sqrt x) ≤ 1.3863 / (2 * 300000) := by
          exact div_le_div₀ (by norm_num) log_4_lt.le (by positivity) (by linarith)
        linarith
      -- bound (2/3) x^(-2/3) log x + 2 x^(1/3)/x + 3/x <= 1/1000 for x >= 10^11
      have hxm23 : x ^ (-2 / 3 : ℝ) ≤ x ^ (-1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have hlog_rt : Real.log x / Real.sqrt x ≤ 1 / 1000 := by
        have hlog11_ge : (1 : ℝ) / (1 / 2 : ℝ) ≤ Real.log ((10 : ℝ) ^ (11 : ℕ)) := by
          rw [Real.log_pow]
          norm_num only [Nat.cast_ofNat]
          linarith [log_10_gt]
        have ha' := log_pow_div_rpow_antitone (k := 1) (by omega) (c := (1 / 2 : ℝ))
          (a := (10 : ℝ) ^ (11 : ℕ)) (by norm_num) (by positivity) hlog11_ge hx.le
        have h105 : (316227 : ℝ) ≤ ((10 : ℝ) ^ (11 : ℕ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.le_sqrt_of_sq_le (by norm_num)
        have hlog11 : Real.log ((10 : ℝ) ^ (11 : ℕ)) ≤ 11 * 2.3026 := by
          rw [Real.log_pow]
          norm_num only [Nat.cast_ofNat]
          linarith [log_10_lt]
        have hrhs : Real.log ((10 : ℝ) ^ (11 : ℕ)) / ((10 : ℝ) ^ (11 : ℕ)) ^ (1 / 2 : ℝ) ≤
            (11 * 2.3026 : ℝ) / 316227 :=
          div_le_div₀ (by positivity) hlog11 (by positivity) h105
        rw [Real.sqrt_eq_rpow]
        have ha1 : Real.log x / x ^ (1 / 2 : ℝ) ≤
            Real.log ((10 : ℝ) ^ (11 : ℕ)) / ((10 : ℝ) ^ (11 : ℕ)) ^ (1 / 2 : ℝ) := by
          simpa only [pow_one] using ha'
        exact (ha1.trans hrhs).trans (by norm_num)
      have hsub2 : (2 / 3 : ℝ) * x ^ (-2 / 3 : ℝ) * Real.log x ≤ 1 / 1000 := by
        have h1' : x ^ (-2 / 3 : ℝ) * Real.log x ≤ x ^ (-1 / 2 : ℝ) * Real.log x :=
          mul_le_mul_of_nonneg_right hxm23 (by linarith)
        have h2' : x ^ (-1 / 2 : ℝ) * Real.log x = Real.log x / Real.sqrt x := by
          rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg hx0.le]; ring
        linarith
      have hsub3 : 2 * x ^ (1 / 3 : ℝ) / x ≤ 1 / 1000 := by
        have hx13 : x ^ (1 / 3 : ℝ) ≤ x / 10000 := by
          have hle : x ^ (1 / 3 : ℝ) / x = x ^ (-2 / 3 : ℝ) := by
            conv_lhs => rhs; rw [← Real.rpow_one x]
            rw [← Real.rpow_sub hx0]; congr 1; norm_num
          have hx9 : (10 : ℝ) ^ 6 ≤ x ^ (2 / 3 : ℝ) := by
            refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) ?_
            conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
            norm_num
            nlinarith
          have hneg : x ^ (-2 / 3 : ℝ) = (x ^ (2 / 3 : ℝ))⁻¹ := by
            rw [← Real.rpow_neg hx0.le]; congr 1; norm_num
          have hval : x ^ (-2 / 3 : ℝ) ≤ 1 / 1000000 := by
            rw [hneg]
            have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (10 : ℝ) ^ 6) hx9
            linarith
          have hd : x ^ (1 / 3 : ℝ) / x ≤ 1 / 10000 := by linarith
          exact (div_le_iff₀ hx0).mp hd |>.trans_eq (by ring)
        rw [div_le_iff₀ hx0]
        linarith
      have hsub4 : 3 / x ≤ 1 / 1000 := by rw [div_le_iff₀ hx0]; linarith
      linarith
  exact hmono ha (ha.trans hab) hab

theorem rhs_theta_lo_mono {a b : ℝ} (ha : (10 : ℝ) ^ (12 : ℕ) ≤ a) (hab : a ≤ b) :
    a - (thetaBudget a - (1023 / 1000 : ℝ) * Real.sqrt a) ≤
      b - (thetaBudget b - (1023 / 1000 : ℝ) * Real.sqrt b) := by
  let g : ℝ → ℝ := fun x => x - (thetaBudget x - (1023 / 1000 : ℝ) * Real.sqrt x)
  have hlog_ge27 : ∀ x ∈ Set.Ici ((10 : ℝ) ^ (12 : ℕ)), (27 : ℝ) ≤ Real.log x := by
    intro x hx
    have h1 := Real.log_le_log (by positivity) hx
    rw [Real.log_pow] at h1
    norm_num only [Nat.cast_ofNat] at h1
    linarith [log_10_gt]
  have hmono : MonotoneOn g (Set.Ici ((10 : ℝ) ^ (12 : ℕ))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
    · intro x hx
      rw [Set.mem_Ici] at hx
      have hx0 : 0 < x := by linarith
      have hlog0 : Real.log x ≠ 0 := by linarith [hlog_ge27 x hx]
      exact ContinuousAt.continuousWithinAt (by
        unfold g thetaBudget
        fun_prop (disch := first | exact hx0.ne' | exact hx0 | positivity))
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := by linarith [Set.mem_Ioi.mp hx]
      have hlog0 : Real.log x ≠ 0 := by linarith [hlog_ge27 x (Set.Ioi_subset_Ici_self hx)]
      exact (DifferentiableAt.differentiableWithinAt (by
        unfold g thetaBudget
        fun_prop (disch := first | exact hx0.ne' | exact hx0 | positivity)))
    · intro x hx
      rw [interior_Ici, Set.mem_Ioi] at hx
      have hx0 : 0 < x := by linarith
      have hlog27 : (27 : ℝ) ≤ Real.log x := hlog_ge27 x (le_of_lt hx)
      have hlog0 : Real.log x ≠ 0 := by linarith
      have h1 : HasDerivAt (fun t => t / ((8400 : ℝ) * Real.log t))
          ((Real.log x - 1) / (8400 * (Real.log x) ^ 2)) x := by
        have ht := (hasDerivAt_id' x).div ((Real.hasDerivAt_log hx0.ne').const_mul 8400) (by positivity)
        exact (ht.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv
          (by field_simp [hx0.ne', hlog0])
      have h2 : HasDerivAt (fun t => Real.log 4 * Real.sqrt t) (Real.log 4 / (2 * Real.sqrt x)) x := by
        have ht := (Real.hasDerivAt_sqrt hx0.ne').const_mul (Real.log 4)
        convert ht using 1; ring
      have h3 : HasDerivAt (fun t => 2 * t ^ (1 / 3 : ℝ) * Real.log t)
          ((2 / 3 : ℝ) * x ^ (-2 / 3 : ℝ) * Real.log x + 2 * x ^ (1 / 3 : ℝ) / x) x := by
        have ha' : HasDerivAt (fun t => 2 * t ^ (1 / 3 : ℝ)) (2 * ((1 / 3 : ℝ) * x ^ ((1 / 3 : ℝ) - 1))) x :=
          (Real.hasDerivAt_rpow_const (p := (1 / 3 : ℝ)) (Or.inl hx0.ne')).const_mul 2
        have hm := ha'.mul (Real.hasDerivAt_log hx0.ne')
        convert hm using 1; norm_num; ring
      have h4 : HasDerivAt (fun t => 3 * Real.log t) (3 / x) x := by
        simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hx0.ne').const_mul 3
      have h5 : HasDerivAt (fun t => (1023 / 1000 : ℝ) * Real.sqrt t)
          ((1023 / 1000 : ℝ) / (2 * Real.sqrt x)) x := by
        have ht := (Real.hasDerivAt_sqrt hx0.ne').const_mul (1023 / 1000 : ℝ)
        convert ht using 1; ring
      have htot : HasDerivAt g (1 - ((Real.log x - 1) / (8400 * (Real.log x) ^ 2) -
          (Real.log 4 / (2 * Real.sqrt x) + ((2 / 3 : ℝ) * x ^ (-2 / 3 : ℝ) * Real.log x +
            2 * x ^ (1 / 3 : ℝ) / x) + 3 / x) - (1023 / 1000 : ℝ) / (2 * Real.sqrt x))) x :=
        ((hasDerivAt_id' x).sub (((h1.sub ((h2.add h3).add h4)).sub h5))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ => by dsimp [g, thetaBudget])
      have hderiv_eq : deriv g x = 1 - (Real.log x - 1) / (8400 * (Real.log x) ^ 2) +
          (Real.log 4 / (2 * Real.sqrt x) + (2 / 3 : ℝ) * x ^ (-2 / 3 : ℝ) * Real.log x +
            2 * x ^ (1 / 3 : ℝ) / x + 3 / x + (1023 / 1000 : ℝ) / (2 * Real.sqrt x)) := by
        rw [htot.deriv]; ring
      rw [hderiv_eq]
      have hneg1 : (Real.log x - 1) / (8400 * (Real.log x) ^ 2) ≤ 1 / 100 := by
        rw [div_le_iff₀ (by positivity)]
        have hsq : 27 * Real.log x ≤ (Real.log x) ^ 2 := by nlinarith
        nlinarith
      have hpos_extra : 0 ≤ Real.log 4 / (2 * Real.sqrt x) +
          (2 / 3 : ℝ) * x ^ (-2 / 3 : ℝ) * Real.log x +
          2 * x ^ (1 / 3 : ℝ) / x + 3 / x + (1023 / 1000 : ℝ) / (2 * Real.sqrt x) := by
        have hlog4nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        have hlxnn : 0 ≤ Real.log x := by linarith
        positivity
      linarith
  exact hmono ha (ha.trans hab) hab

end M69c.PsiSubTheta
end
