import Mathlib
import Conjectures.Goldbach.MrtTaoTeravainen2018LiouvilleThreePointSignPatterns.EntropyFunctionalEqStep

/-!
# Tao-Teravainen (2018) Theorem 3.1: Approximate Functional Equation (pprox_func_eq)

Combines single_scale_ent_decrement, CRT product Hoeffding MGF bounds, and conditional
Donsker-Varadhan to prove the quantitative approximate functional equation pprox_func_eq
for three-point Liouville correlations with the odd-order sign flip λ(p)^3 = -1.
-/

namespace MrtTt2018

open scoped BigOperators
open Finset Real Tao2016Chowla

noncomputable section
/-! ### Section 3: Single-prime expectation comparison and dyadic band bound -/

private lemma single_prime_exp_le {a m p A N : ℕ} (_ha : 1 ≤ a) (hm : 1 ≤ m)
    (hp : p ∈ dyadicPrimes m) (hA : 1 ≤ A) (hAN : A < N) (hH : logH A ≤ logHIoc A N)
    {x : ℝ} (hx : 3 ≤ x) (hN : N = ⌊x⌋₊) :
    let c : ℝ := if 0 ≤ fLog3 x a + fLog3 x (a * p) then (-1 : ℝ) else (1 : ℝ)
    |fLog3 x a + fLog3 x (a * p)| -
      ∑ n ∈ Finset.Ioc A N, logWIoc A N n *
        primeShiftWt (a := a) hm p hp c ⟨n % p, Nat.mod_lt n (mem_dyadicPrimes.mp hp).2.2.pos⟩
          (sparseBlock a m n) ≤
      (3 * (a : ℝ) * (p : ℝ) ^ 2) / ((A : ℝ) * logHIoc A N) +
        5 * logH A / logH N + (Real.log (p : ℝ) + 2) / logH N + 2 / Real.log x := by
  intro c
  have hp_prime : p.Prime := (mem_dyadicPrimes.mp hp).2.2
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hN1 : 1 ≤ N := by omega
  have hAH_pos : 0 < (A : ℝ) * logHIoc A N := mul_pos (by exact_mod_cast hA) (logHIoc_pos hAN)
  have hc_abs : |c| = 1 := by dsimp [c]; split_ifs <;> norm_num
  have hc_eq : c * (-(fLog3 x a + fLog3 x (a * p))) = |fLog3 x a + fLog3 x (a * p)| := by
    dsimp [c]
    split_ifs with h0
    · rw [abs_of_nonneg h0]; ring
    · rw [abs_of_neg (lt_of_not_ge h0)]; ring
  let g0 : ℕ → ℝ := fun n =>
    ((if n % p = 0 then (1 : ℝ) else 0) - (p : ℝ)⁻¹) * liouville3 (a * p) n
  have hg0_le : ∀ n : ℕ, |g0 n| ≤ 1 := fun n => by
    dsimp [g0]
    rw [abs_mul, abs_liouville3, mul_one]
    have hinv1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp_prime.pos)
    have hinv0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have heval : ∀ n ∈ Finset.Ioc A N,
      primeShiftWt (a := a) hm p hp c ⟨n % p, Nat.mod_lt n hp_prime.pos⟩ (sparseBlock a m n) =
        c * ∑ r : Fin p, g0 (n + a * r.1) := by
    intro n _
    unfold primeShiftWt sparseBlock g0
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have hmod : (n % p + a * r.1) % p = (n + a * r.1) % p := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hlio :
        boolSign (lamBool (n + a * r.1)) *
          boolSign (lamBool (n + a * (r.1 + p))) *
          boolSign (lamBool (n + a * (r.1 + 2 * p))) =
        liouville3 (a * p) (n + a * r.1) := by
      rw [boolSign_lamBool, boolSign_lamBool, boolSign_lamBool]
      unfold liouville3 lam
      have h1 : n + a * (r.1 + p) = n + a * r.1 + a * p := by ring
      have h2 : n + a * (r.1 + 2 * p) = n + a * r.1 + 2 * (a * p) := by ring
      rw [h1, h2]
    rw [hmod, hlio]
  have hE_eq :
      ∑ n ∈ Finset.Ioc A N, logWIoc A N n *
        primeShiftWt (a := a) hm p hp c ⟨n % p, Nat.mod_lt n hp_prime.pos⟩ (sparseBlock a m n) =
      c * ∑ r : Fin p, ∑ n ∈ Finset.Ioc A N, logWIoc A N n * g0 (n + a * r.1) := by
    have h1 : ∀ n ∈ Finset.Ioc A N,
        logWIoc A N n * primeShiftWt (a := a) hm p hp c ⟨n % p, Nat.mod_lt n hp_prime.pos⟩ (sparseBlock a m n) =
          ∑ r : Fin p, c * (logWIoc A N n * g0 (n + a * r.1)) := by
      intro n hn; rw [heval n hn, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by rw [Finset.mul_sum]
  let g1 : ℕ → ℝ := fun n => (1 - if p ∣ n then (p : ℝ) else 0) * liouville3 (a * p) n
  have hshift_step :
      |∑ n ∈ Finset.Ioc A N, logWIoc A N n *
          primeShiftWt (a := a) hm p hp c ⟨n % p, Nat.mod_lt n hp_prime.pos⟩ (sparseBlock a m n) -
        (-c) * ∑ n ∈ Finset.Ioc A N, logWIoc A N n * g1 n| ≤
      (3 * (a : ℝ) * (p : ℝ) ^ 2) / ((A : ℝ) * logHIoc A N) := by
    have hconst : (-c) * ∑ n ∈ Finset.Ioc A N, logWIoc A N n * g1 n =
        c * ∑ _r : Fin p, ∑ n ∈ Finset.Ioc A N, logWIoc A N n * g0 n := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hpt : ∀ n : ℕ, (p : ℝ) * (logWIoc A N n * g0 n) = -(logWIoc A N n * g1 n) := by
        intro n
        dsimp [g0, g1]
        have hdvd : n % p = 0 ↔ p ∣ n := (Nat.dvd_iff_mod_eq_zero).symm
        by_cases h : n % p = 0
        · rw [ite_eq_left h, ite_eq_left (hdvd.mp h)]; field_simp [hp_pos.ne']; ring
        · rw [ite_eq_right h, ite_eq_right (mt hdvd.mpr h)]; field_simp [hp_pos.ne']; ring
      have hsum : (p : ℝ) * ∑ n ∈ Finset.Ioc A N, logWIoc A N n * g0 n =
          -(∑ n ∈ Finset.Ioc A N, logWIoc A N n * g1 n) := by
        rw [Finset.mul_sum, Finset.sum_congr rfl fun n _ => hpt n, Finset.sum_neg_distrib]
      rw [hsum]; ring
    rw [hE_eq, hconst, ← mul_sub, abs_mul, hc_abs, one_mul, ← Finset.sum_sub_distrib]
    calc
      |∑ r : Fin p, (∑ n ∈ Finset.Ioc A N, logWIoc A N n * g0 (n + a * r.1) -
          ∑ n ∈ Finset.Ioc A N, logWIoc A N n * g0 n)|
        ≤ ∑ r : Fin p, |∑ n ∈ Finset.Ioc A N, logWIoc A N n * g0 (n + a * r.1) -
            ∑ n ∈ Finset.Ioc A N, logWIoc A N n * g0 n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r : Fin p, ((3 * (a : ℝ) * (p : ℝ)) / ((A : ℝ) * logHIoc A N)) := by
          refine Finset.sum_le_sum fun r _ => ?_
          refine (log_shift_diff_Ioc (r := a * r.1) hA hAN g0 hg0_le).trans ?_
          refine div_le_div_of_nonneg_right ?_ hAH_pos.le
          have hrp : (r.1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast r.2.le
          push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) a]
      _ = (3 * (a : ℝ) * (p : ℝ) ^ 2) / ((A : ℝ) * logHIoc A N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have htrunc := log_trunc_prime_indicator_diff hp_prime.pos hA hAN hH
    (liouville3 (a * p)) (abs_liouville3_le_one (a * p))
  have hdil := log_prime_dilation hp2 hN1 (liouville3 a) (abs_liouville3_le_one a)
  have hdil_eq :
      ∑ n ∈ Finset.Icc 1 N, logW N n * g1 n =
        (∑ n ∈ Finset.Icc 1 N, logW N n * liouville3 (a * p) n) +
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n), logW N n * (p : ℝ) * liouville3 a (n / p)) := by
    have hsplit : ∀ n ∈ Finset.Icc 1 N,
        logW N n * g1 n =
          logW N n * liouville3 (a * p) n +
          if p ∣ n then logW N n * (p : ℝ) * liouville3 a (n / p) else 0 := by
      intro n hn
      dsimp [g1]
      by_cases hpd : p ∣ n
      · rcases hpd with ⟨k, rfl⟩
        have hk1 : 1 ≤ k := by
          have hn1 := (Finset.mem_Icc.mp hn).1
          by_contra hk0; have hk0' : k = 0 := by omega
          rw [hk0', mul_zero] at hn1; omega
        rw [ite_eq_left ⟨k, rfl⟩, ite_eq_left ⟨k, rfl⟩, Nat.mul_div_cancel_left k hp_prime.pos,
          liouville3_prime_mul hp_prime hk1]
        ring
      · rw [ite_eq_right hpd, ite_eq_right hpd]; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_filter]
  have hf1 := fLog3_sub_logW_le hx a
  have hf2 := fLog3_sub_logW_le hx (a * p)
  rw [← hN] at hf1 hf2
  have hIcc_diff :
      |(∑ n ∈ Finset.Icc 1 N, logW N n * g1 n) - (fLog3 x a + fLog3 x (a * p))| ≤
        (Real.log (p : ℝ) + 2) / logH N + 2 / Real.log x := by
    rw [hdil_eq]
    have hrew :
        (∑ n ∈ Finset.Icc 1 N, logW N n * liouville3 (a * p) n) +
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n), logW N n * (p : ℝ) * liouville3 a (n / p)) -
          (fLog3 x a + fLog3 x (a * p)) =
        ((∑ n ∈ Finset.Icc 1 N, logW N n * liouville3 (a * p) n) - fLog3 x (a * p)) +
        ((∑ n ∈ Finset.Icc 1 N, logW N n * liouville3 a n) - fLog3 x a) -
        ((∑ n ∈ Finset.Icc 1 N, logW N n * liouville3 a n) -
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n), logW N n * (p : ℝ) * liouville3 a (n / p)) := by
      ring
    rw [hrew]
    have ht1 := abs_sub
      (((∑ n ∈ Finset.Icc 1 N, logW N n * liouville3 (a * p) n) - fLog3 x (a * p)) +
        ((∑ n ∈ Finset.Icc 1 N, logW N n * liouville3 a n) - fLog3 x a))
      ((∑ n ∈ Finset.Icc 1 N, logW N n * liouville3 a n) -
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => p ∣ n), logW N n * (p : ℝ) * liouville3 a (n / p))
    have ht2 := abs_add_le
      ((∑ n ∈ Finset.Icc 1 N, logW N n * liouville3 (a * p) n) - fLog3 x (a * p))
      ((∑ n ∈ Finset.Icc 1 N, logW N n * liouville3 a n) - fLog3 x a)
    rw [abs_sub_comm] at hf1 hf2
    have h2div : 2 / Real.log x = 1 / Real.log x + 1 / Real.log x := by ring
    linarith
  have hIoc_diff :
      |(-c) * (∑ n ∈ Finset.Ioc A N, logWIoc A N n * g1 n) - (|fLog3 x a + fLog3 x (a * p)|)| ≤
        5 * logH A / logH N + (Real.log (p : ℝ) + 2) / logH N + 2 / Real.log x := by
    rw [← hc_eq]
    have hfac : (-c) * (∑ n ∈ Finset.Ioc A N, logWIoc A N n * g1 n) -
        c * -(fLog3 x a + fLog3 x (a * p)) =
      (-c) * ((∑ n ∈ Finset.Ioc A N, logWIoc A N n * g1 n) - (fLog3 x a + fLog3 x (a * p))) := by
      ring
    rw [hfac, abs_mul, abs_neg, hc_abs, one_mul]
    have htri := abs_sub_le (∑ n ∈ Finset.Ioc A N, logWIoc A N n * g1 n)
      (∑ n ∈ Finset.Icc 1 N, logW N n * g1 n) (fLog3 x a + fLog3 x (a * p))
    rw [abs_sub_comm (∑ n ∈ Finset.Ioc A N, logWIoc A N n * g1 n)
      (∑ n ∈ Finset.Icc 1 N, logW N n * g1 n)] at htri
    linarith
  have htot := abs_sub_le
    (∑ n ∈ Finset.Ioc A N, logWIoc A N n *
      primeShiftWt (a := a) hm p hp c ⟨n % p, Nat.mod_lt n hp_prime.pos⟩ (sparseBlock a m n))
    ((-c) * ∑ n ∈ Finset.Ioc A N, logWIoc A N n * g1 n)
    |fLog3 x a + fLog3 x (a * p)|
  have hlo := (abs_le.mp (htot.trans (add_le_add hshift_step hIoc_diff))).1
  linarith

private lemma dyadicPrimes_card_le {m : ℕ} (hm : 1 ≤ m) :
    ((dyadicPrimes m).card : ℝ) ≤ 2 * ((2 ^ m : ℕ) : ℝ) / ((m : ℝ) * Real.log 2) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  rw [le_div_iff₀ (by positivity)]
  have h1 : ((dyadicPrimes m).card : ℝ) * ((m : ℝ) * Real.log 2) ≤
      ∑ p ∈ dyadicPrimes m, Real.log (p : ℝ) := by
    calc
      ((dyadicPrimes m).card : ℝ) * ((m : ℝ) * Real.log 2)
        = ∑ _p ∈ dyadicPrimes m, ((m : ℝ) * Real.log 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ dyadicPrimes m, Real.log (p : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hgt : 2 ^ m < p := (mem_dyadicPrimes.mp hp).1
          have hle : ((2 : ℝ) ^ m) ≤ (p : ℝ) := by exact_mod_cast hgt.le
          have hlog := Real.log_le_log (by positivity) hle
          rwa [Real.log_pow] at hlog
  exact h1.trans (dyadicPrimes_log_sum_le m)

/-- Single-scale dyadic band bound via conditional Donsker-Varadhan and CRT Hoeffding. -/
private lemma single_scale_band_bound {a m A N : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m)
    (hA : 1 ≤ A) (hAN : A < N) (hH : logH A ≤ logHIoc A N) {x : ℝ} (hx : 3 ≤ x) (hN : N = ⌊x⌋₊) :
    let Ω := Finset.Ioc A N
    let w := logWIoc A N
    let Wm := primorialW (2 ^ m)
    let Qm := ∏ p ∈ dyadicPrimes m, p
    let Dm := Real.log (Qm : ℝ) -
      rvCondEnt Ω w (fun n => (⟨n % Qm, Nat.mod_lt n (dyadicPrimes_prod_pos m)⟩ : Fin Qm))
        (fun n => (sparseBlock a m n, (⟨n % Wm, Nat.mod_lt n (primorialW_pos (2 ^ m))⟩ : Fin Wm)))
    ∑ p ∈ (dyadicPrimes m).filter (fun p => ¬ p ∣ a),
        (1 / (p : ℝ)) * |fLog3 x a + fLog3 x (a * p)| ≤
      Real.sqrt (32 / ((m : ℝ) * Real.log 2) * (Dm / ((8 * 2 ^ m : ℕ) : ℝ))) +
      (((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) *
        ((3 * (a : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ) ^ 2) / ((A : ℝ) * logHIoc A N) +
          5 * logH A / logH N + (Real.log ((2 ^ (m + 1) : ℕ) : ℝ) + 2) / logH N +
          2 / Real.log x) := by
  intro Ω w Wm Qm Dm
  set S : Finset ℕ := (dyadicPrimes m).filter (fun p => ¬ p ∣ a)
  have hS_sub : S ⊆ dyadicPrimes m := Finset.filter_subset _ _
  have hQm_pos : 0 < Qm := dyadicPrimes_prod_pos m
  have hWm_pos : 0 < Wm := primorialW_pos (2 ^ m)
  have hw : ∀ n ∈ Ω, 0 ≤ w n := fun n _ => logWIoc_nonneg hAN n
  have hs : ∑ n ∈ Ω, w n = 1 := sum_logWIoc hAN
  have h2m_pos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  let c : ℕ → ℝ := fun p => if 0 ≤ fLog3 x a + fLog3 x (a * p) then (-1 : ℝ) else (1 : ℝ)
  let W : ∀ p : ↥(dyadicPrimes m), Fin p.1 → (Fin (8 * 2 ^ m) → Bool) → ℝ :=
    fun p z u => if p.1 ∈ S then primeShiftWt (a := a) hm p.1 p.2 (c p.1) z u else 0
  let F : Fin Qm → (Fin (8 * 2 ^ m) → Bool) → ℝ := fun z u =>
    ∑ p : ↥(dyadicPrimes m),
      W p ⟨z.1 % p.1, Nat.mod_lt z.1 (mem_dyadicPrimes.mp p.2).2.2.pos⟩ u
  let Xm : ℕ → (Fin (8 * 2 ^ m) → Bool) := sparseBlock a m
  let Ym : ℕ → Fin Wm := fun n => ⟨n % Wm, Nat.mod_lt n hWm_pos⟩
  let Zm : ℕ → Fin Qm := fun n => ⟨n % Qm, Nat.mod_lt n hQm_pos⟩
  have hDm_nn : 0 ≤ Dm := by
    have : Nonempty (Fin Qm) := ⟨⟨0, hQm_pos⟩⟩
    have hmi := rvMutInfo_nonneg Ω w hw hs Zm (fun n => (Xm n, Ym n))
    have hle := rvEnt_le_log_card Ω w hw hs Zm
    rw [Fintype.card_fin] at hle; unfold rvMutInfo at hmi; dsimp [Dm]; linarith
  have hEF_le : ∑ n ∈ Ω, w n * F (Zm n) (Xm n) ≤ Real.sqrt (2 * (S.card : ℝ) * Dm) := by
    refine opt_quad_bound hDm_nn (Nat.cast_nonneg S.card) fun t ht => ?_
    have : Nonempty (Fin Qm) := ⟨⟨0, hQm_pos⟩⟩
    have hdv := cond_donsker_varadhan Ω w hw hs Xm Ym Zm (fun z u => t * F z u)
      (B := t ^ 2 / 2 * (S.card : ℝ)) ?_
    · have hlhs : ∑ n ∈ Ω, w n * (t * F (Zm n) (Xm n)) = t * ∑ n ∈ Ω, w n * F (Zm n) (Xm n) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      rw [hlhs, Fintype.card_fin] at hdv
      exact hdv
    · intro u
      rw [Fintype.card_fin]
      have hmgf := crt_uniform_prod_mgf_le (m := m) S hS_sub (fun p z => W p z u)
        (fun p hpS r => ite_eq_right hpS)
        (fun p hpS => by
          simp only [W, ite_eq_left hpS]
          exact primeShiftWt_mean_zero hm p.1 p.2 (c p.1) u)
        (fun p hpS => by
          simp only [W, ite_eq_left hpS]
          have hpa : ¬ p.1 ∣ a := (Finset.mem_filter.mp hpS).2
          have hc1 : |c p.1| ≤ 1 := by dsimp [c]; split_ifs <;> norm_num
          exact primeShiftWt_range hm p.1 p.2 hpa hc1 u)
        t
      have hpos : 0 < (Qm : ℝ)⁻¹ * ∑ z : Fin Qm, Real.exp (t * F z u) :=
        mul_pos (inv_pos.mpr (by exact_mod_cast hQm_pos))
          (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty)
      exact (Real.log_le_log hpos hmgf).trans (by rw [Real.log_exp])
  have hEF_eq :
      ∑ n ∈ Ω, w n * F (Zm n) (Xm n) =
        ∑ p : ↥(dyadicPrimes m),
          if p.1 ∈ S then
            ∑ n ∈ Ω, w n * primeShiftWt (a := a) hm p.1 p.2 (c p.1)
              ⟨n % p.1, Nat.mod_lt n (mem_dyadicPrimes.mp p.2).2.2.pos⟩ (Xm n)
          else 0 := by
    dsimp [F]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hpS : p.1 ∈ S
    · rw [ite_eq_left hpS]
      refine Finset.sum_congr rfl fun n _ => ?_
      dsimp [W, Zm]; rw [ite_eq_left hpS]
      have hmod : (n % Qm) % p.1 = n % p.1 :=
        Nat.mod_mod_of_dvd n (Finset.dvd_prod_of_mem id p.2)
      congr 2; exact Fin.ext hmod
    · rw [ite_eq_right hpS]
      refine Finset.sum_eq_zero fun n _ => ?_
      dsimp [W]; rw [ite_eq_right hpS, mul_zero]
  let errP : ℝ :=
    (3 * (a : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ) ^ 2) / ((A : ℝ) * logHIoc A N) +
      5 * logH A / logH N + (Real.log ((2 ^ (m + 1) : ℕ) : ℝ) + 2) / logH N + 2 / Real.log x
  have hAH_pos : 0 < (A : ℝ) * logHIoc A N := mul_pos (by exact_mod_cast hA) (logHIoc_pos hAN)
  have hHN_pos : 0 < logH N := logH_pos (by omega)
  have hsum_abs :
      ∑ p ∈ S, |fLog3 x a + fLog3 x (a * p)| ≤
        (∑ n ∈ Ω, w n * F (Zm n) (Xm n)) + ((dyadicPrimes m).card : ℝ) * errP := by
    rw [hEF_eq]
    have hS_rew : ∑ p ∈ S, |fLog3 x a + fLog3 x (a * p)| =
        ∑ p : ↥(dyadicPrimes m), if p.1 ∈ S then |fLog3 x a + fLog3 x (a * p.1)| else 0 := by
      rw [Finset.univ_eq_attach, Finset.sum_attach (dyadicPrimes m)
        (fun p => if p ∈ S then |fLog3 x a + fLog3 x (a * p)| else 0), ← Finset.sum_filter]
      congr 1; ext p; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨hS_sub h, h⟩, fun h => h.2⟩
    rw [hS_rew]
    have hbound_each : ∀ p : ↥(dyadicPrimes m),
        (if p.1 ∈ S then |fLog3 x a + fLog3 x (a * p.1)| else 0) ≤
          (if p.1 ∈ S then
            ∑ n ∈ Ω, w n * primeShiftWt (a := a) hm p.1 p.2 (c p.1)
              ⟨n % p.1, Nat.mod_lt n (mem_dyadicPrimes.mp p.2).2.2.pos⟩ (Xm n)
           else 0) + errP := by
      intro p
      have herr_nn : 0 ≤ errP := by
        dsimp [errP]
        have h1 : 0 ≤ Real.log ((2 ^ (m + 1) : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast Nat.one_le_pow (m + 1) 2 (by norm_num))
        have h2 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
        have h3 : 0 ≤ logH A := (logH_pos hA).le
        positivity
      by_cases hpS : p.1 ∈ S
      · rw [ite_eq_left hpS, ite_eq_left hpS]
        have hsp := single_prime_exp_le ha hm p.2 hA hAN hH hx hN
        have hp_le : (p.1 : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) := by
          exact_mod_cast (mem_dyadicPrimes.mp p.2).2.1
        have hsq_le : (p.1 : ℝ) ^ 2 ≤ ((2 ^ (m + 1) : ℕ) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hp_le 2
        have hlog_le : Real.log (p.1 : ℝ) ≤ Real.log ((2 ^ (m + 1) : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast (mem_dyadicPrimes.mp p.2).2.2.pos) hp_le
        have ht1 : (3 * (a : ℝ) * (p.1 : ℝ) ^ 2) / ((A : ℝ) * logHIoc A N) ≤
            (3 * (a : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ) ^ 2) / ((A : ℝ) * logHIoc A N) :=
          div_le_div_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) a]) hAH_pos.le
        have ht2 : (Real.log (p.1 : ℝ) + 2) / logH N ≤
            (Real.log ((2 ^ (m + 1) : ℕ) : ℝ) + 2) / logH N :=
          div_le_div_of_nonneg_right (by linarith) hHN_pos.le
        dsimp [errP, c, Ω, w, Xm] at hsp ⊢
        linarith
      · rw [ite_eq_right hpS, ite_eq_right hpS, zero_add]; exact herr_nn
    calc
      ∑ p : ↥(dyadicPrimes m), (if p.1 ∈ S then |fLog3 x a + fLog3 x (a * p.1)| else 0)
        ≤ ∑ p : ↥(dyadicPrimes m),
            ((if p.1 ∈ S then
              ∑ n ∈ Ω, w n * primeShiftWt (a := a) hm p.1 p.2 (c p.1)
                ⟨n % p.1, Nat.mod_lt n (mem_dyadicPrimes.mp p.2).2.2.pos⟩ (Xm n)
              else 0) + errP) := Finset.sum_le_sum fun p _ => hbound_each p
      _ = (∑ p : ↥(dyadicPrimes m),
            if p.1 ∈ S then
              ∑ n ∈ Ω, w n * primeShiftWt (a := a) hm p.1 p.2 (c p.1)
                ⟨n % p.1, Nat.mod_lt n (mem_dyadicPrimes.mp p.2).2.2.pos⟩ (Xm n)
            else 0) + ((dyadicPrimes m).card : ℝ) * errP := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
            nsmul_eq_mul]
  have hwt : ∑ p ∈ S, (1 / (p : ℝ)) * |fLog3 x a + fLog3 x (a * p)| ≤
      (∑ p ∈ S, |fLog3 x a + fLog3 x (a * p)|) / ((2 ^ m : ℕ) : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun p hpS => ?_
    have hgt : 2 ^ m < p := (mem_dyadicPrimes.mp (hS_sub hpS)).1
    have hinv : 1 / (p : ℝ) ≤ 1 / ((2 ^ m : ℕ) : ℝ) :=
      one_div_le_one_div_of_le h2m_pos (by exact_mod_cast hgt.le)
    have hrhs : |fLog3 x a + fLog3 x (a * p)| / ((2 ^ m : ℕ) : ℝ) =
        (1 / ((2 ^ m : ℕ) : ℝ)) * |fLog3 x a + fLog3 x (a * p)| := by ring
    rw [hrhs]
    exact mul_le_mul_of_nonneg_right hinv (abs_nonneg _)
  have hsqrt_le : Real.sqrt (2 * (S.card : ℝ) * Dm) / ((2 ^ m : ℕ) : ℝ) ≤
      Real.sqrt (32 / ((m : ℝ) * Real.log 2) * (Dm / ((8 * 2 ^ m : ℕ) : ℝ))) := by
    have hcardS : (S.card : ℝ) ≤ ((dyadicPrimes m).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hS_sub
    have hcard_up := hcardS.trans (dyadicPrimes_card_le hm)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    rw [← Real.sqrt_sq h2m_pos.le, ← Real.sqrt_div (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hnum : 2 * (S.card : ℝ) * Dm ≤
        2 * (2 * ((2 ^ m : ℕ) : ℝ) / ((m : ℝ) * Real.log 2)) * Dm := by
      gcongr
    have heq : 2 * (2 * ((2 ^ m : ℕ) : ℝ) / ((m : ℝ) * Real.log 2)) * Dm / ((2 ^ m : ℕ) : ℝ) ^ 2 =
        32 / ((m : ℝ) * Real.log 2) * (Dm / ((8 * 2 ^ m : ℕ) : ℝ)) := by
      push_cast; field_simp [h2m_pos.ne', hm_pos.ne', hlog2_pos.ne']; ring
    rw [← heq]
    exact div_le_div_of_nonneg_right hnum (sq_nonneg _)
  calc
    ∑ p ∈ S, (1 / (p : ℝ)) * |fLog3 x a + fLog3 x (a * p)|
      ≤ (∑ p ∈ S, |fLog3 x a + fLog3 x (a * p)|) / ((2 ^ m : ℕ) : ℝ) := hwt
    _ ≤ (Real.sqrt (2 * (S.card : ℝ) * Dm) + ((dyadicPrimes m).card : ℝ) * errP) / ((2 ^ m : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) h2m_pos.le
    _ = Real.sqrt (2 * (S.card : ℝ) * Dm) / ((2 ^ m : ℕ) : ℝ) +
        (((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) * errP := by ring
    _ ≤ Real.sqrt (32 / ((m : ℝ) * Real.log 2) * (Dm / ((8 * 2 ^ m : ℕ) : ℝ))) +
        (((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) * errP := by linarith

/-! ### Section 4: Theorem 3.1 (`approx_func_eq`) -/

set_option maxHeartbeats 400000 in
/-- Tao-Teravainen (2018) Theorem 3.1: approximate functional equation for three-point Liouville
correlations over any dyadic prime range `m ∈ [m₁, m₂)` with `λ(p)^3 = -1` sign flip. -/
theorem approx_func_eq {a m₁ m₂ : ℕ} (ha : 1 ≤ a) (hm₁ : 1 ≤ m₁) (hm : m₁ < m₂)
    {η : ℝ} (hη : 0 < η) :
    ∃ X₀ : ℝ, 3 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ∑ m ∈ Finset.Ico m₁ m₂,
        ∑ p ∈ (dyadicPrimes m).filter (fun p => ¬ p ∣ a),
          (1 / (p : ℝ)) * |fLog3 x a + fLog3 x (a * p)| ≤
        6 * Real.sqrt (∑ m ∈ Finset.Ico m₁ m₂, (1 : ℝ) / (m : ℝ)) + η := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C1 : ℝ := ∑ m ∈ Finset.Ico m₁ m₂,
    (2 * (primorialW (2 ^ (m + 1)) : ℝ) * Real.sqrt (3 * (primorialW (2 ^ (m + 1)) : ℝ)) +
      ((Fintype.card (Fin (8 * 2 ^ m) → Bool) : ℝ) * (primorialW (2 ^ (m + 1)) : ℝ) +
        (primorialW (2 ^ (m + 1)) : ℝ)) * Real.sqrt (3 * ((a * (8 * 2 ^ m) : ℕ) : ℝ))) /
      ((8 * 2 ^ m : ℕ) : ℝ)
  let C2 : ℝ := ∑ m ∈ Finset.Ico m₁ m₂,
    (((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) *
      (3 * (a : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ) ^ 2)
  let C3 : ℝ := ∑ m ∈ Finset.Ico m₁ m₂,
    (((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ))
  let C4 : ℝ := ∑ m ∈ Finset.Ico m₁ m₂,
    (((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) *
      (Real.log ((2 ^ (m + 1) : ℕ) : ℝ) + 2)
  have hC1_nn : 0 ≤ C1 := Finset.sum_nonneg fun _ _ => by positivity
  have hC2_nn : 0 ≤ C2 := Finset.sum_nonneg fun _ _ => by positivity
  have hC3_nn : 0 ≤ C3 := Finset.sum_nonneg fun _ _ => by positivity
  have hC4_nn : 0 ≤ C4 := Finset.sum_nonneg fun m _ => by
    have h1 : 0 ≤ Real.log ((2 ^ (m + 1) : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_pow (m + 1) 2 (by norm_num))
    positivity
  let A : ℕ := max 2 (max (Nat.ceil ((8 * C1 / Real.log 2) ^ 2) + 1) (Nat.ceil (2 * C2 / η) + 1))
  have hA1 : 1 ≤ A := le_trans (by norm_num : 1 ≤ 2) (le_max_left _ _)
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (by omega : 0 < A)
  have hA_C1 : C1 / Real.sqrt (A : ℝ) ≤ Real.log 2 / 8 := by
    have hge : (8 * C1 / Real.log 2) ^ 2 ≤ (A : ℝ) := by
      have h1 : Nat.ceil ((8 * C1 / Real.log 2) ^ 2) ≤ A :=
        le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_right _ _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hsqrt : 8 * C1 / Real.log 2 ≤ Real.sqrt (A : ℝ) :=
      (Real.le_sqrt (by positivity) hA_pos.le).mpr hge
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hA_pos)]
    have hmul := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ Real.log 2 / 8)
    have hsimp : Real.log 2 / 8 * (8 * C1 / Real.log 2) = C1 := by field_simp [hlog2_pos.ne']
    linarith
  have hA_C2 : C2 / (A : ℝ) ≤ η / 2 := by
    have hge : 2 * C2 / η ≤ (A : ℝ) := by
      have h1 : Nat.ceil (2 * C2 / η) ≤ A :=
        le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    rw [div_le_iff₀ hA_pos]
    have hmul := mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ η / 2)
    have hsimp : η / 2 * (2 * C2 / η) = C2 := by field_simp [hη.ne']
    linarith
  let L0 : ℝ := max (2 * logH A + 4) ((10 * C3 * logH A + 2 * C4 + 4 * C3 + 1) / η)
  let X₀ : ℝ := max 3 (max (4 * (A : ℝ) + 4) (Real.exp L0))
  refine ⟨X₀, le_max_left _ _, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := le_trans (le_max_left _ _) hx
  have hxA : 4 * (A : ℝ) + 4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxL : Real.exp L0 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  set N : ℕ := ⌊x⌋₊
  have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hAN : A < N := by
    have : (A : ℝ) + 1 < (N : ℝ) := by linarith
    exact_mod_cast (by linarith : (A : ℝ) < (N : ℝ))
  have hN1 : 1 ≤ N := by omega
  have hlogx_ge : L0 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith)).mpr hxL
  have hlogH_ge : Real.log x ≤ logH N :=
    (Real.log_le_log (by linarith) (by push_cast; linarith : x ≤ ((N + 1 : ℕ) : ℝ))).trans
      (logH_ge_log_succ hN1)
  have hHI_ge : logH A + 1 ≤ logHIoc A N := by
    have h1 := logHIoc_eq_sub (show A ≤ N by omega)
    have h2 : 2 * logH A + 4 ≤ L0 := le_max_left _ _
    linarith
  have hH_cmp : logH A ≤ logHIoc A N := by linarith
  have hHI_ge1 : (1 : ℝ) ≤ logHIoc A N := by linarith [logH_pos hA1]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hHN_pos : 0 < logH N := logH_pos hN1
  have htail_small :
      C3 * (5 * logH A / logH N + 2 / Real.log x) + C4 / logH N ≤ η / 2 := by
    have hL_ge : (10 * C3 * logH A + 2 * C4 + 4 * C3 + 1) / η ≤ Real.log x :=
      le_trans (le_max_right _ _) hlogx_ge
    have h1 : C3 * (5 * logH A / logH N + 2 / Real.log x) + C4 / logH N ≤
        (5 * C3 * logH A + C4 + 2 * C3) / Real.log x := by
      have hinv : 1 / logH N ≤ 1 / Real.log x := one_div_le_one_div_of_le hlogx_pos hlogH_ge
      have hHA_nn : 0 ≤ logH A := (logH_pos hA1).le
      have ht1 : 5 * C3 * logH A / logH N ≤ 5 * C3 * logH A / Real.log x := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← one_div, ← one_div]
        exact mul_le_mul_of_nonneg_left hinv (by positivity)
      have ht2 : C4 / logH N ≤ C4 / Real.log x := by
        rw [div_eq_mul_inv, div_eq_mul_inv, ← one_div, ← one_div]
        exact mul_le_mul_of_nonneg_left hinv hC4_nn
      have hrew1 : C3 * (5 * logH A / logH N + 2 / Real.log x) + C4 / logH N =
          5 * C3 * logH A / logH N + C4 / logH N + 2 * C3 / Real.log x := by ring
      have hrew2 : (5 * C3 * logH A + C4 + 2 * C3) / Real.log x =
          5 * C3 * logH A / Real.log x + C4 / Real.log x + 2 * C3 / Real.log x := by ring
      linarith
    have h2 : (5 * C3 * logH A + C4 + 2 * C3) / Real.log x ≤ η / 2 := by
      rw [div_le_iff₀ hlogx_pos]
      have hmul := mul_le_mul_of_nonneg_left hL_ge (by positivity : 0 ≤ η / 2)
      have hsimp : η / 2 * ((10 * C3 * logH A + 2 * C4 + 4 * C3 + 1) / η) =
          5 * C3 * logH A + C4 + 2 * C3 + 1 / 2 := by field_simp [hη.ne']; ring
      linarith
    exact h1.trans h2
  let Ω := Finset.Ioc A N
  let w := logWIoc A N
  have hw : ∀ n ∈ Ω, 0 ≤ w n := fun n _ => logWIoc_nonneg hAN n
  have hs : ∑ n ∈ Ω, w n = 1 := sum_logWIoc hAN
  let Dm : ℕ → ℝ := fun m =>
    Real.log ((∏ p ∈ dyadicPrimes m, p : ℕ) : ℝ) -
      rvCondEnt Ω w
        (fun n => (⟨n % (∏ p ∈ dyadicPrimes m, p), Nat.mod_lt n (dyadicPrimes_prod_pos m)⟩ :
          Fin (∏ p ∈ dyadicPrimes m, p)))
        (fun n => (sparseBlock a m n,
          (⟨n % primorialW (2 ^ m), Nat.mod_lt n (primorialW_pos (2 ^ m))⟩ : Fin (primorialW (2 ^ m)))))
  let α : ℕ → ℝ := fun m =>
    rvCondEnt Ω w (sparseBlock a m)
      (fun n => (⟨n % primorialW (2 ^ m), Nat.mod_lt n (primorialW_pos (2 ^ m))⟩ : Fin (primorialW (2 ^ m)))) /
      ((8 * 2 ^ m : ℕ) : ℝ)
  have hDm_nn : ∀ m ∈ Finset.Ico m₁ m₂, 0 ≤ Dm m := fun m _ =>
    (single_scale_ent_decrement (a := a) (m := m) hA1 hAN).1
  have hsum_Dm : ∑ m ∈ Finset.Ico m₁ m₂, Dm m / ((8 * 2 ^ m : ℕ) : ℝ) ≤
      Real.log 2 + C1 / Real.sqrt (A : ℝ) := by
    have hstep : ∀ m ∈ Finset.Ico m₁ m₂,
        Dm m / ((8 * 2 ^ m : ℕ) : ℝ) ≤
          (α m - α (m + 1)) +
          ((2 * (primorialW (2 ^ (m + 1)) : ℝ) * Real.sqrt (3 * (primorialW (2 ^ (m + 1)) : ℝ)) +
            ((Fintype.card (Fin (8 * 2 ^ m) → Bool) : ℝ) * (primorialW (2 ^ (m + 1)) : ℝ) +
              (primorialW (2 ^ (m + 1)) : ℝ)) * Real.sqrt (3 * ((a * (8 * 2 ^ m) : ℕ) : ℝ))) /
            ((8 * 2 ^ m : ℕ) : ℝ)) / Real.sqrt (A : ℝ) := by
      intro m _
      have hdec := (single_scale_ent_decrement (a := a) (m := m) hA1 hAN).2
      dsimp only at hdec
      have hsqrt_le : ∀ u : ℝ, 0 ≤ u →
          Real.sqrt (u / ((A : ℝ) * logHIoc A N)) ≤ Real.sqrt u / Real.sqrt (A : ℝ) := by
        intro u hu
        have h1 : u / ((A : ℝ) * logHIoc A N) ≤ u / (A : ℝ) := by
          refine div_le_div_of_nonneg_left hu hA_pos ?_
          nlinarith [hHI_ge1]
        exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_div hu])
      have hs1 := hsqrt_le (3 * (primorialW (2 ^ (m + 1)) : ℝ)) (by positivity)
      have hs2 := hsqrt_le (3 * ((a * (8 * 2 ^ m) : ℕ) : ℝ)) (by positivity)
      have herr_le :
          (2 * (primorialW (2 ^ (m + 1)) : ℝ) *
              Real.sqrt (3 * (primorialW (2 ^ (m + 1)) : ℝ) / ((A : ℝ) * logHIoc A N)) +
            ((Fintype.card (Fin (8 * 2 ^ m) → Bool) : ℝ) * (primorialW (2 ^ (m + 1)) : ℝ) +
              (primorialW (2 ^ (m + 1)) : ℝ)) *
              Real.sqrt (3 * ((a * (8 * 2 ^ m) : ℕ) : ℝ) / ((A : ℝ) * logHIoc A N))) /
            ((8 * 2 ^ m : ℕ) : ℝ) ≤
          ((2 * (primorialW (2 ^ (m + 1)) : ℝ) * Real.sqrt (3 * (primorialW (2 ^ (m + 1)) : ℝ)) +
            ((Fintype.card (Fin (8 * 2 ^ m) → Bool) : ℝ) * (primorialW (2 ^ (m + 1)) : ℝ) +
              (primorialW (2 ^ (m + 1)) : ℝ)) * Real.sqrt (3 * ((a * (8 * 2 ^ m) : ℕ) : ℝ))) /
            ((8 * 2 ^ m : ℕ) : ℝ)) / Real.sqrt (A : ℝ) := by
        have hnum :
            2 * (primorialW (2 ^ (m + 1)) : ℝ) *
                Real.sqrt (3 * (primorialW (2 ^ (m + 1)) : ℝ) / ((A : ℝ) * logHIoc A N)) +
              ((Fintype.card (Fin (8 * 2 ^ m) → Bool) : ℝ) * (primorialW (2 ^ (m + 1)) : ℝ) +
                (primorialW (2 ^ (m + 1)) : ℝ)) *
                Real.sqrt (3 * ((a * (8 * 2 ^ m) : ℕ) : ℝ) / ((A : ℝ) * logHIoc A N)) ≤
            (2 * (primorialW (2 ^ (m + 1)) : ℝ) * Real.sqrt (3 * (primorialW (2 ^ (m + 1)) : ℝ)) +
              ((Fintype.card (Fin (8 * 2 ^ m) → Bool) : ℝ) * (primorialW (2 ^ (m + 1)) : ℝ) +
                (primorialW (2 ^ (m + 1)) : ℝ)) * Real.sqrt (3 * ((a * (8 * 2 ^ m) : ℕ) : ℝ))) /
              Real.sqrt (A : ℝ) := by
          have ht1 := mul_le_mul_of_nonneg_left hs1 (by positivity :
            0 ≤ 2 * (primorialW (2 ^ (m + 1)) : ℝ))
          have ht2 := mul_le_mul_of_nonneg_left hs2 (by positivity :
            0 ≤ (Fintype.card (Fin (8 * 2 ^ m) → Bool) : ℝ) * (primorialW (2 ^ (m + 1)) : ℝ) +
              (primorialW (2 ^ (m + 1)) : ℝ))
          have hring :
              (2 * (primorialW (2 ^ (m + 1)) : ℝ) * Real.sqrt (3 * (primorialW (2 ^ (m + 1)) : ℝ)) +
                ((Fintype.card (Fin (8 * 2 ^ m) → Bool) : ℝ) * (primorialW (2 ^ (m + 1)) : ℝ) +
                  (primorialW (2 ^ (m + 1)) : ℝ)) * Real.sqrt (3 * ((a * (8 * 2 ^ m) : ℕ) : ℝ))) /
                Real.sqrt (A : ℝ) =
              2 * (primorialW (2 ^ (m + 1)) : ℝ) * (Real.sqrt (3 * (primorialW (2 ^ (m + 1)) : ℝ)) / Real.sqrt (A : ℝ)) +
              ((Fintype.card (Fin (8 * 2 ^ m) → Bool) : ℝ) * (primorialW (2 ^ (m + 1)) : ℝ) +
                (primorialW (2 ^ (m + 1)) : ℝ)) * (Real.sqrt (3 * ((a * (8 * 2 ^ m) : ℕ) : ℝ)) / Real.sqrt (A : ℝ)) := by
            ring
          linarith
        rw [div_right_comm]
        exact div_le_div_of_nonneg_right hnum (by positivity)
      exact hdec.trans (add_le_add le_rfl herr_le)
    have htel : ∑ m ∈ Finset.Ico m₁ m₂, (α m - α (m + 1)) = α m₁ - α m₂ := by
      have hgen : ∀ k : ℕ, ∑ m ∈ Finset.Ico m₁ (m₁ + k), (α m - α (m + 1)) = α m₁ - α (m₁ + k) := by
        intro k
        induction k with
        | zero => simp
        | succ j ih =>
          have hI : Finset.Ico m₁ (m₁ + (j + 1)) = insert (m₁ + j) (Finset.Ico m₁ (m₁ + j)) := by
            ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), ih]
          have hadd : m₁ + j + 1 = m₁ + (j + 1) := by omega
          rw [hadd]; ring
      simpa [Nat.add_sub_cancel' hm.le] using hgen (m₂ - m₁)
    have hα1 : α m₁ ≤ Real.log 2 := by
      dsimp [α]
      have hmi := rvMutInfo_nonneg Ω w hw hs (sparseBlock a m₁)
        (fun n => (⟨n % primorialW (2 ^ m₁), Nat.mod_lt n (primorialW_pos (2 ^ m₁))⟩ :
          Fin (primorialW (2 ^ m₁))))
      have hle := rvEnt_le_log_card Ω w hw hs (sparseBlock a m₁)
      have hcard : (Fintype.card (Fin (8 * 2 ^ m₁) → Bool) : ℝ) = (2 : ℝ) ^ (8 * 2 ^ m₁) := by
        simp [Fintype.card_pi]
      rw [hcard, Real.log_pow] at hle
      unfold rvMutInfo at hmi
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((8 * 2 ^ m₁ : ℕ) : ℝ))]
      linarith
    have hα2 : 0 ≤ α m₂ :=
      div_nonneg (rvCondEnt_nonneg Ω w hw _ _) (by positivity)
    calc
      ∑ m ∈ Finset.Ico m₁ m₂, Dm m / ((8 * 2 ^ m : ℕ) : ℝ)
        ≤ ∑ m ∈ Finset.Ico m₁ m₂,
            ((α m - α (m + 1)) +
              ((2 * (primorialW (2 ^ (m + 1)) : ℝ) * Real.sqrt (3 * (primorialW (2 ^ (m + 1)) : ℝ)) +
                ((Fintype.card (Fin (8 * 2 ^ m) → Bool) : ℝ) * (primorialW (2 ^ (m + 1)) : ℝ) +
                  (primorialW (2 ^ (m + 1)) : ℝ)) * Real.sqrt (3 * ((a * (8 * 2 ^ m) : ℕ) : ℝ))) /
                ((8 * 2 ^ m : ℕ) : ℝ)) / Real.sqrt (A : ℝ)) := Finset.sum_le_sum hstep
      _ = (α m₁ - α m₂) + C1 / Real.sqrt (A : ℝ) := by
          rw [Finset.sum_add_distrib, htel, ← Finset.sum_div]
      _ ≤ Real.log 2 + C1 / Real.sqrt (A : ℝ) := by linarith
  have hmain_cs :
      ∑ m ∈ Finset.Ico m₁ m₂,
        Real.sqrt (32 / ((m : ℝ) * Real.log 2) * (Dm m / ((8 * 2 ^ m : ℕ) : ℝ))) ≤
      6 * Real.sqrt (∑ m ∈ Finset.Ico m₁ m₂, (1 : ℝ) / (m : ℝ)) := by
    have hfact : ∀ m ∈ Finset.Ico m₁ m₂,
        Real.sqrt (32 / ((m : ℝ) * Real.log 2) * (Dm m / ((8 * 2 ^ m : ℕ) : ℝ))) =
          Real.sqrt (32 / ((m : ℝ) * Real.log 2)) * Real.sqrt (Dm m / ((8 * 2 ^ m : ℕ) : ℝ)) :=
      fun m _ => Real.sqrt_mul (by positivity) _
    rw [Finset.sum_congr rfl hfact]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico m₁ m₂)
      (fun m => Real.sqrt (32 / ((m : ℝ) * Real.log 2)))
      (fun m => Real.sqrt (Dm m / ((8 * 2 ^ m : ℕ) : ℝ)))
    have hsq1 : ∑ m ∈ Finset.Ico m₁ m₂, (Real.sqrt (32 / ((m : ℝ) * Real.log 2))) ^ 2 =
        (32 / Real.log 2) * ∑ m ∈ Finset.Ico m₁ m₂, (1 : ℝ) / (m : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Real.sq_sqrt (by positivity)]; ring
    have hsq2 : ∑ m ∈ Finset.Ico m₁ m₂, (Real.sqrt (Dm m / ((8 * 2 ^ m : ℕ) : ℝ))) ^ 2 =
        ∑ m ∈ Finset.Ico m₁ m₂, Dm m / ((8 * 2 ^ m : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun m hmI => Real.sq_sqrt (div_nonneg (hDm_nn m hmI) (by positivity))
    rw [hsq1, hsq2] at hcs
    have hD_le : ∑ m ∈ Finset.Ico m₁ m₂, Dm m / ((8 * 2 ^ m : ℕ) : ℝ) ≤ 9 / 8 * Real.log 2 := by
      linarith [hsum_Dm, hA_C1]
    have hT_nn : 0 ≤ ∑ m ∈ Finset.Ico m₁ m₂, (1 : ℝ) / (m : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hprod :
        ((32 / Real.log 2) * ∑ m ∈ Finset.Ico m₁ m₂, (1 : ℝ) / (m : ℝ)) *
          (∑ m ∈ Finset.Ico m₁ m₂, Dm m / ((8 * 2 ^ m : ℕ) : ℝ)) ≤
        36 * ∑ m ∈ Finset.Ico m₁ m₂, (1 : ℝ) / (m : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hD_le (by positivity :
        0 ≤ (32 / Real.log 2) * ∑ m ∈ Finset.Ico m₁ m₂, (1 : ℝ) / (m : ℝ))
      have h2 : (32 / Real.log 2) * (∑ m ∈ Finset.Ico m₁ m₂, (1 : ℝ) / (m : ℝ)) *
          (9 / 8 * Real.log 2) = 36 * ∑ m ∈ Finset.Ico m₁ m₂, (1 : ℝ) / (m : ℝ) := by
        have h32 : (32 / Real.log 2) * (9 / 8 * Real.log 2) = 36 := by
          rw [div_mul_eq_mul_div, show 32 * (9 / 8 * Real.log 2) = 36 * Real.log 2 by ring,
            mul_div_cancel_right₀ _ hlog2_pos.ne']
        calc (32 / Real.log 2) * (∑ m ∈ Finset.Ico m₁ m₂, (1 : ℝ) / (m : ℝ)) * (9 / 8 * Real.log 2)
            = ((32 / Real.log 2) * (9 / 8 * Real.log 2)) * ∑ m ∈ Finset.Ico m₁ m₂, (1 : ℝ) / (m : ℝ) := by ring
          _ = 36 * ∑ m ∈ Finset.Ico m₁ m₂, (1 : ℝ) / (m : ℝ) := by rw [h32]
      linarith
    have h6eq : 6 * Real.sqrt (∑ m ∈ Finset.Ico m₁ m₂, (1 : ℝ) / (m : ℝ)) =
        Real.sqrt (36 * ∑ m ∈ Finset.Ico m₁ m₂, (1 : ℝ) / (m : ℝ)) := by
      rw [Real.sqrt_mul (by norm_num), show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h6eq]
    exact Real.le_sqrt_of_sq_le (hcs.trans hprod)
  have hband_sum :
      ∑ m ∈ Finset.Ico m₁ m₂,
        ∑ p ∈ (dyadicPrimes m).filter (fun p => ¬ p ∣ a),
          (1 / (p : ℝ)) * |fLog3 x a + fLog3 x (a * p)| ≤
      (∑ m ∈ Finset.Ico m₁ m₂,
        Real.sqrt (32 / ((m : ℝ) * Real.log 2) * (Dm m / ((8 * 2 ^ m : ℕ) : ℝ)))) +
      (C2 / (A : ℝ) + C3 * (5 * logH A / logH N + 2 / Real.log x) + C4 / logH N) := by
    have hstep : ∀ m ∈ Finset.Ico m₁ m₂,
        ∑ p ∈ (dyadicPrimes m).filter (fun p => ¬ p ∣ a),
          (1 / (p : ℝ)) * |fLog3 x a + fLog3 x (a * p)| ≤
        Real.sqrt (32 / ((m : ℝ) * Real.log 2) * (Dm m / ((8 * 2 ^ m : ℕ) : ℝ))) +
        ((((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) *
          (3 * (a : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ) ^ 2) / (A : ℝ) +
          (((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) * (5 * logH A / logH N + 2 / Real.log x) +
          (((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) *
            (Real.log ((2 ^ (m + 1) : ℕ) : ℝ) + 2) / logH N) := by
      intro m hmI
      have hm1' : 1 ≤ m := le_trans hm₁ (Finset.mem_Ico.mp hmI).1
      have hb := single_scale_band_bound ha hm1' hA1 hAN hH_cmp hx3 rfl
      have hdivA :
          (3 * (a : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ) ^ 2) / ((A : ℝ) * logHIoc A N) ≤
            (3 * (a : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ) ^ 2) / (A : ℝ) := by
        refine div_le_div_of_nonneg_left (by positivity) hA_pos ?_
        nlinarith [hHI_ge1]
      have hmul_le :
          (((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) *
            ((3 * (a : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ) ^ 2) / ((A : ℝ) * logHIoc A N) +
              5 * logH A / logH N + (Real.log ((2 ^ (m + 1) : ℕ) : ℝ) + 2) / logH N +
              2 / Real.log x) ≤
          (((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) *
            (3 * (a : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ) ^ 2) / (A : ℝ) +
          (((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) * (5 * logH A / logH N + 2 / Real.log x) +
          (((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) *
            (Real.log ((2 ^ (m + 1) : ℕ) : ℝ) + 2) / logH N := by
        have h1 :
            (((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) *
              ((3 * (a : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ) ^ 2) / (A : ℝ) +
                5 * logH A / logH N + (Real.log ((2 ^ (m + 1) : ℕ) : ℝ) + 2) / logH N +
                2 / Real.log x) =
            (((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) *
              (3 * (a : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ) ^ 2) / (A : ℝ) +
            (((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) * (5 * logH A / logH N + 2 / Real.log x) +
            (((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) *
              (Real.log ((2 ^ (m + 1) : ℕ) : ℝ) + 2) / logH N := by ring
        rw [← h1]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact hb.trans (add_le_add le_rfl hmul_le)
    calc
      ∑ m ∈ Finset.Ico m₁ m₂,
          ∑ p ∈ (dyadicPrimes m).filter (fun p => ¬ p ∣ a),
            (1 / (p : ℝ)) * |fLog3 x a + fLog3 x (a * p)|
        ≤ ∑ m ∈ Finset.Ico m₁ m₂,
            (Real.sqrt (32 / ((m : ℝ) * Real.log 2) * (Dm m / ((8 * 2 ^ m : ℕ) : ℝ))) +
              ((((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) *
                (3 * (a : ℝ) * ((2 ^ (m + 1) : ℕ) : ℝ) ^ 2) / (A : ℝ) +
                (((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) * (5 * logH A / logH N + 2 / Real.log x) +
                (((dyadicPrimes m).card : ℝ) / ((2 ^ m : ℕ) : ℝ)) *
                  (Real.log ((2 ^ (m + 1) : ℕ) : ℝ) + 2) / logH N)) := Finset.sum_le_sum hstep
      _ = (∑ m ∈ Finset.Ico m₁ m₂,
            Real.sqrt (32 / ((m : ℝ) * Real.log 2) * (Dm m / ((8 * 2 ^ m : ℕ) : ℝ)))) +
          (C2 / (A : ℝ) + C3 * (5 * logH A / logH N + 2 / Real.log x) + C4 / logH N) := by
          dsimp only [C2, C3, C4]
          simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
  linarith

end

end MrtTt2018
