import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

/-!
# Prime supply in `p ≡ 1 (mod q)` on dyadic bands `(P, 2P]`

Provides:
- `primeBand q P`: primes `p ∈ (P, 2P]` with `p % q = 1 % q`,
- `primeBand_prod_le`: `∏ p ∈ primeBand q P, p ≤ 4 ^ P` (from `p ∣ choose (2P) P`),
- `primeBand_log_sum_le`: `∑ p ∈ primeBand q P, Real.log p ≤ 2 * P`,
- `primeBand_card_lower`: under GRH (`Main.LFunction_eq_zero_re` + `GrhProgressionError`),
  for `P ≥ Pmin q`, `(primeBand q P).card ≥ P / (4 * q.totient * Real.log P)`.
-/

namespace Tao2016

open Finset Real ArithmeticFunction

noncomputable section

def primeBand (q P : ℕ) : Finset ℕ :=
  (Finset.Ioc P (2 * P)).filter (fun p => p.Prime ∧ p % q = 1 % q)

lemma mem_primeBand {q P p : ℕ} :
    p ∈ primeBand q P ↔ P < p ∧ p ≤ 2 * P ∧ p.Prime ∧ p % q = 1 % q := by
  simp [primeBand, Finset.mem_Ioc, and_assoc]

lemma primeBand_prod_dvd_choose (q P : ℕ) :
    (∏ p ∈ primeBand q P, p) ∣ Nat.choose (2 * P) P := by
  have h1 : ∀ p ∈ primeBand q P, p ∣ Nat.choose (2 * P) P := by
    intro p hp
    obtain ⟨hPp, hp2P, hpr, _⟩ := mem_primeBand.mp hp
    have hmul : Nat.choose (2 * P) P * (P.factorial * P.factorial) = (2 * P).factorial := by
      have h := Nat.choose_mul_factorial_mul_factorial (show P ≤ 2 * P by omega)
      rw [show 2 * P - P = P by omega] at h
      simpa only [mul_assoc] using h
    have hdvd_top : p ∣ (2 * P).factorial := hpr.dvd_factorial.mpr hp2P
    have hndvd_fac : ¬ p ∣ P.factorial := by
      rw [hpr.dvd_factorial]
      omega
    rw [← hmul] at hdvd_top
    rcases hpr.dvd_mul.mp hdvd_top with h1 | h2
    · exact h1
    · rcases hpr.dvd_mul.mp h2 with h3 | h3 <;> exact absurd h3 hndvd_fac
  have hpr_all : ∀ p ∈ primeBand q P, p.Prime := fun p hp => (mem_primeBand.mp hp).2.2.1
  revert h1 hpr_all
  refine Finset.induction_on (primeBand q P) ?_ ?_
  · intro _ _; simp
  · intro a s ha ih h1 hpr
    rw [Finset.prod_insert ha]
    have ha_pr : a.Prime := hpr a (Finset.mem_insert_self a s)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_pr : p.Prime := hpr p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := fun he => ha (he ▸ hp)
      exact (Nat.coprime_primes ha_pr hp_pr).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd (h1 a (Finset.mem_insert_self a s))
      (ih (fun p hp => h1 p (Finset.mem_insert_of_mem hp))
        (fun p hp => hpr p (Finset.mem_insert_of_mem hp)))

lemma primeBand_prod_le (q P : ℕ) : ∏ p ∈ primeBand q P, p ≤ 4 ^ P := by
  have hpos : 0 < Nat.choose (2 * P) P := Nat.choose_pos (by omega)
  have hdvd := primeBand_prod_dvd_choose q P
  have hle1 : ∏ p ∈ primeBand q P, p ≤ Nat.choose (2 * P) P := Nat.le_of_dvd hpos hdvd
  have hle2 : Nat.choose (2 * P) P ≤ 2 ^ (2 * P) := by
    have hsum : ∑ k ∈ Finset.range (2 * P + 1), Nat.choose (2 * P) k = 2 ^ (2 * P) :=
      Nat.sum_range_choose (2 * P)
    rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hpow : 2 ^ (2 * P) = 4 ^ P := by
    rw [pow_mul]
    norm_num
  omega

lemma primeBand_prod_pos (q P : ℕ) : 0 < ∏ p ∈ primeBand q P, p :=
  Finset.prod_pos fun _p hp => (mem_primeBand.mp hp).2.2.1.pos

lemma primeBand_log_sum_le (q P : ℕ) :
    ∑ p ∈ primeBand q P, Real.log (p : ℝ) ≤ 2 * (P : ℝ) := by
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ primeBand q P, p : ℕ) : ℝ) := by
    exact_mod_cast primeBand_prod_pos q P
  have hlog_prod : ∑ p ∈ primeBand q P, Real.log (p : ℝ) =
      Real.log ((∏ p ∈ primeBand q P, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (mem_primeBand.mp hp).2.2.1.ne_zero
  rw [hlog_prod]
  have hle : ((∏ p ∈ primeBand q P, p : ℕ) : ℝ) ≤ (4 : ℝ) ^ P := by
    exact_mod_cast primeBand_prod_le q P
  calc
    Real.log ((∏ p ∈ primeBand q P, p : ℕ) : ℝ) ≤ Real.log ((4 : ℝ) ^ P) :=
      Real.log_le_log hprod_pos hle
    _ = (P : ℝ) * Real.log 4 := Real.log_pow 4 P
    _ ≤ 2 * (P : ℝ) := by
      have h4 : Real.log 4 ≤ 2 := by
        have h2 : Real.log 2 < 1 := by
          have := Real.log_two_lt_d9
          linarith
        have : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
          norm_num
        linarith
      nlinarith only [h4, Nat.cast_nonneg (α := ℝ) P]

private lemma sum_vonMangoldt_nonprime_le (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      ((Nat.sqrt N : ℝ) + 1) * ((Nat.log 2 N : ℝ) + 1) * Real.log (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  let S := (Finset.Icc 1 N).filter (fun n => ¬ n.Prime ∧ IsPrimePow n)
  have hsub :
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    symm
    refine Finset.sum_subset (fun n hn => ?_) (fun n hn hnot => ?_)
    · simp only [S, Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, hn.2.1⟩
    · simp only [Finset.mem_filter] at hn
      simp only [S, Finset.mem_filter, not_and] at hnot
      have hnpp : ¬ IsPrimePow n := fun hpp => hnot hn.1 hn.2 hpp
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnpp
  rw [hsub]
  have hterm : ∀ n ∈ S, ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) := by
    intro n hn
    have hle : n ≤ N := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    calc
      ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
        ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hle)
  have hcard : S.card ≤ (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by
    let T := (Finset.range (Nat.sqrt N + 1)) ×ˢ (Finset.range (Nat.log 2 N + 1))
    have hinj : S ⊆ T.image (fun pk : ℕ × ℕ => pk.1 ^ pk.2) := by
      intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hI, hnp, hpp⟩
      rcases Finset.mem_Icc.mp hI with ⟨_, hnN⟩
      obtain ⟨p, k, hp_irr, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hpp
      have hp : p.Prime := Nat.prime_iff.mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr)
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        subst hk1
        rw [pow_one] at hnp
        exact hnp hp
      have hp2 : 2 ≤ p := hp.two_le
      have hp_sq : p * p ≤ N := by
        have h1 : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        rw [sq] at h1
        exact h1.trans hnN
      have hp_le : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hp_sq
      have hk_le : k ≤ Nat.log 2 N := by
        have h2k : 2 ^ k ≤ N := (Nat.pow_le_pow_left hp2 k).trans hnN
        exact Nat.le_log_of_pow_le (by norm_num) h2k
      exact Finset.mem_image.mpr
        ⟨(p, k), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
          Finset.mem_range.mpr (by omega)⟩, rfl⟩
    calc
      S.card ≤ (T.image (fun pk : ℕ × ℕ => pk.1 ^ pk.2)).card := Finset.card_le_card hinj
      _ ≤ T.card := Finset.card_image_le
      _ = (Nat.sqrt N + 1) * (Nat.log 2 N + 1) := by
        simp [T, Finset.card_product]
  calc
    ∑ n ∈ S, ArithmeticFunction.vonMangoldt n
      ≤ ∑ _n ∈ S, Real.log (N : ℝ) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((Nat.sqrt N + 1) * (Nat.log 2 N + 1) : ℕ) : ℝ) * Real.log (N : ℝ) := by
      gcongr
    _ = ((Nat.sqrt N : ℝ) + 1) * ((Nat.log 2 N : ℝ) + 1) * Real.log (N : ℝ) := by
      push_cast; ring

private lemma log_rpow_eventually_small {A : ℝ} (hA : 0 < A) :
    ∃ P0 : ℕ, 16 ≤ P0 ∧ ∀ P : ℕ, P0 ≤ P →
      A * Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2 ≤ (P : ℝ) := by
  have hten : Filter.Tendsto (fun x : ℝ => (Real.log x) ^ 2 / Real.sqrt x)
      Filter.atTop (nhds 0) := by
    have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)
    have h2 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 4 : ℝ))
        Filter.atTop (nhds 0) := h1.tendsto_div_nhds_zero
    have h3 : Filter.Tendsto (fun x : ℝ => (Real.log x / x ^ (1 / 4 : ℝ)) ^ 2)
        Filter.atTop (nhds (0 ^ 2)) := h2.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at h3
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    have hx0 : 0 ≤ x := by linarith
    rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hx0, Real.sqrt_eq_rpow]
    norm_num
  have hev := (tendsto_order.mp hten).2 (1 / A) (by positivity)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  refine ⟨max 16 (Nat.ceil X0 + 1), le_max_left _ _, ?_⟩
  intro P hP
  have hPX : X0 ≤ (P : ℝ) := by
    have h1 : Nat.ceil X0 + 1 ≤ P := (le_max_right _ _).trans hP
    have h2 : (Nat.ceil X0 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : Nat.ceil X0 ≤ P)
    exact (Nat.le_ceil X0).trans h2
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hlt := hX0 (P : ℝ) hPX
  have hsqrt_pos : 0 < Real.sqrt (P : ℝ) := Real.sqrt_pos.mpr hPpos
  have hmul : (Real.log (P : ℝ)) ^ 2 ≤ (1 / A) * Real.sqrt (P : ℝ) :=
    (div_le_iff₀ hsqrt_pos).mp hlt.le
  have hsq : Real.sqrt (P : ℝ) * Real.sqrt (P : ℝ) = (P : ℝ) := Real.mul_self_sqrt hPpos.le
  have h1 : A * (Real.log (P : ℝ)) ^ 2 ≤ Real.sqrt (P : ℝ) := by
    have := mul_le_mul_of_nonneg_left hmul hA.le
    rwa [← mul_assoc, mul_one_div_cancel hA.ne', one_mul] at this
  calc
    A * Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2
      = Real.sqrt (P : ℝ) * (A * (Real.log (P : ℝ)) ^ 2) := by ring
    _ ≤ Real.sqrt (P : ℝ) * Real.sqrt (P : ℝ) :=
        mul_le_mul_of_nonneg_left h1 hsqrt_pos.le
    _ = (P : ℝ) := hsq

theorem primeBand_card_lower (q : ℕ) (hq : 1 ≤ q) :
    ∃ Pmin : ℕ, 16 ≤ Pmin ∧ ∀ P : ℕ, Pmin ≤ P →
      (P : ℝ) / (4 * (q.totient : ℝ) * Real.log (P : ℝ)) ≤ ((primeBand q P).card : ℝ) := by
  obtain ⟨C, hC_pos, hAP⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  let A : ℝ := 2 * (q.totient : ℝ) * (100 * C + 40)
  have hA_pos : 0 < A := by positivity
  obtain ⟨P0, hP0_16, hP0⟩ := log_rpow_eventually_small hA_pos
  let Pmin : ℕ := max P0 (max 16 (4 * q + 16))
  refine ⟨Pmin, le_trans (le_max_left 16 _) (le_max_right _ _), ?_⟩
  intro P hP
  have hP16 : 16 ≤ P := le_trans (le_max_left 16 _) ((le_max_right P0 _).trans hP)
  have hPq : 4 * q ≤ P := by
    have := (le_max_right 16 _).trans ((le_max_right P0 _).trans hP)
    omega
  have hPP0 : P0 ≤ P := (le_max_left _ _).trans hP
  have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hlogP_ge2 : (2 : ℝ) ≤ Real.log (P : ℝ) := by
    have he2 : Real.exp 2 ≤ (P : ℝ) := by
      have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have h3 : (9 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 9 ≤ P)
      nlinarith [Real.exp_pos 1]
    exact (Real.le_log_iff_exp_le hPpos).mpr he2
  have hlogP_pos : 0 < Real.log (P : ℝ) := by linarith
  -- Apply GrhProgressionError at 2*P and P for a = 1
  have hcop : Nat.Coprime 1 q := Nat.coprime_one_left q
  have hpsi2 := hAP q 1 (2 * P) (by omega) hcop (by omega)
  have hpsi1 := hAP q 1 P (by omega) hcop (by omega)
  have hsplit :
      (∑ k ∈ (Finset.range (2 * P + 1)).filter (fun k => k % q = 1 % q),
          ArithmeticFunction.vonMangoldt k) -
        (∑ k ∈ (Finset.range (P + 1)).filter (fun k => k % q = 1 % q),
          ArithmeticFunction.vonMangoldt k) =
      ∑ k ∈ (Finset.Ioc P (2 * P)).filter (fun k => k % q = 1 % q),
          ArithmeticFunction.vonMangoldt k := by
    have hdisj : Disjoint
        ((Finset.range (P + 1)).filter (fun k => k % q = 1 % q))
        ((Finset.Ioc P (2 * P)).filter (fun k => k % q = 1 % q)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hk1).1
      have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hk2).1
      omega
    have hunion :
        (Finset.range (2 * P + 1)).filter (fun k => k % q = 1 % q) =
          ((Finset.range (P + 1)).filter (fun k => k % q = 1 % q)) ∪
          ((Finset.Ioc P (2 * P)).filter (fun k => k % q = 1 % q)) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
      omega
    rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  -- Bound the log factors using 4*q <= P
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ P)
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hlog_4qP : Real.log (2 * (q : ℝ) * ((2 * P : ℕ) : ℝ)) ≤ 3 * Real.log (P : ℝ) := by
    have h4q : 2 * (q : ℝ) * ((2 * P : ℕ) : ℝ) ≤ (P : ℝ) ^ (3 : ℕ) := by
      have hqP : (4 * q : ℝ) ≤ (P : ℝ) := by exact_mod_cast hPq
      have hP23 : (P : ℝ) ^ 2 ≤ (P : ℝ) ^ 3 := pow_le_pow_right₀ hP1 (by norm_num)
      push_cast
      nlinarith only [hqP, hP1, hPpos, hP23]
    calc
      Real.log (2 * (q : ℝ) * ((2 * P : ℕ) : ℝ))
        ≤ Real.log ((P : ℝ) ^ (3 : ℕ)) :=
          Real.log_le_log (by positivity) h4q
      _ = 3 * Real.log (P : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog_2qP : Real.log (2 * (q : ℝ) * (P : ℝ)) ≤ 3 * Real.log (P : ℝ) := by
    have hle : 2 * (q : ℝ) * (P : ℝ) ≤ 2 * (q : ℝ) * ((2 * P : ℕ) : ℝ) := by
      push_cast; nlinarith only [hPpos, Nat.cast_nonneg (α := ℝ) q]
    exact (Real.log_le_log (by positivity) hle).trans hlog_4qP
  have hlog_2P : Real.log ((2 * P : ℕ) : ℝ) ≤ 2 * Real.log (P : ℝ) := by
    have hle : ((2 * P : ℕ) : ℝ) ≤ (P : ℝ) ^ (2 : ℕ) := by
      have h2P : (2 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 2 ≤ P)
      push_cast; nlinarith only [h2P, hPpos]
    calc
      Real.log ((2 * P : ℕ) : ℝ) ≤ Real.log ((P : ℝ) ^ (2 : ℕ)) :=
        Real.log_le_log (by positivity) hle
      _ = 2 * Real.log (P : ℝ) := by rw [Real.log_pow]; norm_num
  -- Lower bound on ∑_{Ioc P (2P), k mod q = 1 mod q} Λ(k)
  have hpsi_diff :
      (P : ℝ) / (q.totient : ℝ) - 30 * C * Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2 ≤
        ∑ k ∈ (Finset.Ioc P (2 * P)).filter (fun k => k % q = 1 % q),
          ArithmeticFunction.vonMangoldt k := by
    rw [← hsplit]
    have hb2 := (abs_le.mp hpsi2).1
    have hb1 := (abs_le.mp hpsi1).2
    have hsqrt2 : Real.sqrt ((2 * P : ℕ) : ℝ) ≤ 2 * Real.sqrt (P : ℝ) := by
      have hle : ((2 * P : ℕ) : ℝ) ≤ 4 * (P : ℝ) := by push_cast; linarith
      calc
        Real.sqrt ((2 * P : ℕ) : ℝ) ≤ Real.sqrt (4 * (P : ℝ)) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt 4 * Real.sqrt (P : ℝ) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt (P : ℝ) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq2 : (Real.log (2 * (q : ℝ) * ((2 * P : ℕ) : ℝ))) ^ 2 ≤ 9 * (Real.log (P : ℝ)) ^ 2 := by
      have h0 : 0 ≤ Real.log (2 * (q : ℝ) * ((2 * P : ℕ) : ℝ)) :=
        Real.log_nonneg (by push_cast; nlinarith only [hq1, hP1])
      nlinarith only [h0, hlog_4qP, hlogP_pos]
    have hsq1 : (Real.log (2 * (q : ℝ) * (P : ℝ))) ^ 2 ≤ 9 * (Real.log (P : ℝ)) ^ 2 := by
      have h0 : 0 ≤ Real.log (2 * (q : ℝ) * (P : ℝ)) :=
        Real.log_nonneg (by nlinarith only [hq1, hP1])
      nlinarith only [h0, hlog_2qP, hlogP_pos]
    have herr2 : C * Real.sqrt ((2 * P : ℕ) : ℝ) * (Real.log (2 * (q : ℝ) * ((2 * P : ℕ) : ℝ))) ^ 2 ≤
        18 * C * Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2 := by
      calc
        C * Real.sqrt ((2 * P : ℕ) : ℝ) * (Real.log (2 * (q : ℝ) * ((2 * P : ℕ) : ℝ))) ^ 2
          ≤ C * (2 * Real.sqrt (P : ℝ)) * (9 * (Real.log (P : ℝ)) ^ 2) := by gcongr
        _ = 18 * C * Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2 := by ring
    have herr1 : C * Real.sqrt (P : ℝ) * (Real.log (2 * (q : ℝ) * (P : ℝ))) ^ 2 ≤
        9 * C * Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2 := by
      calc
        C * Real.sqrt (P : ℝ) * (Real.log (2 * (q : ℝ) * (P : ℝ))) ^ 2
          ≤ C * Real.sqrt (P : ℝ) * (9 * (Real.log (P : ℝ)) ^ 2) := by gcongr
        _ = 9 * C * Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2 := by ring
    have hmain : ((2 * P : ℕ) : ℝ) / (q.totient : ℝ) - (P : ℝ) / (q.totient : ℝ) =
        (P : ℝ) / (q.totient : ℝ) := by
      push_cast; ring
    have hnn : 0 ≤ C * Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2 := by positivity
    linarith only [hb2, hb1, herr2, herr1, hmain, hnn]
  -- Subtract non-prime prime powers
  have hnonprime :
      ∑ k ∈ (Finset.Ioc P (2 * P)).filter (fun k => k % q = 1 % q ∧ ¬ k.Prime),
          ArithmeticFunction.vonMangoldt k ≤
        32 * Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2 := by
    have hsub1 :
        (Finset.Ioc P (2 * P)).filter (fun k => k % q = 1 % q ∧ ¬ k.Prime) ⊆
          (Finset.Icc 1 (2 * P)).filter (fun k => ¬ k.Prime) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨by omega, hk.1.2⟩, hk.2.2⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun k => ArithmeticFunction.vonMangoldt k) hsub1
      (fun k _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    have h2 := sum_vonMangoldt_nonprime_le (2 * P) (by omega)
    have hsqrt2P : (Nat.sqrt (2 * P) : ℝ) + 1 ≤ 3 * Real.sqrt (P : ℝ) := by
      have hs1 : (Nat.sqrt (2 * P) : ℝ) ≤ Real.sqrt ((2 * P : ℕ) : ℝ) :=
        Real.le_sqrt_of_sq_le (by rw [sq]; exact_mod_cast Nat.sqrt_le (2 * P))
      have hs2 : Real.sqrt ((2 * P : ℕ) : ℝ) ≤ 2 * Real.sqrt (P : ℝ) := by
        have hle : ((2 * P : ℕ) : ℝ) ≤ 4 * (P : ℝ) := by push_cast; linarith
        calc
          Real.sqrt ((2 * P : ℕ) : ℝ) ≤ Real.sqrt (4 * (P : ℝ)) := Real.sqrt_le_sqrt hle
          _ = 2 * Real.sqrt (P : ℝ) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num)]
      have h1P : (1 : ℝ) ≤ Real.sqrt (P : ℝ) :=
        Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 1 ≤ P))
      linarith
    have hlog2_le : (Nat.log 2 (2 * P) : ℝ) + 1 ≤ 5 * Real.log (P : ℝ) := by
      have hpow : (2 : ℝ) ^ Nat.log 2 (2 * P) ≤ ((2 * P : ℕ) : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : 2 * P ≠ 0)
      have hlog : (Nat.log 2 (2 * P) : ℝ) * Real.log 2 ≤ Real.log ((2 * P : ℕ) : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hpow
      have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
        have := Real.log_two_gt_d9; linarith
      have hnat_nn : (0 : ℝ) ≤ (Nat.log 2 (2 * P) : ℝ) := Nat.cast_nonneg _
      nlinarith only [hlog, hlog2_gt, hlog_2P, hlogP_ge2, hnat_nn]
    calc
      ∑ k ∈ (Finset.Ioc P (2 * P)).filter (fun k => k % q = 1 % q ∧ ¬ k.Prime),
          ArithmeticFunction.vonMangoldt k
        ≤ ((Nat.sqrt (2 * P) : ℝ) + 1) * ((Nat.log 2 (2 * P) : ℝ) + 1) *
            Real.log ((2 * P : ℕ) : ℝ) := h1.trans h2
      _ ≤ (3 * Real.sqrt (P : ℝ)) * (5 * Real.log (P : ℝ)) * (2 * Real.log (P : ℝ)) := by
          gcongr
      _ = 30 * Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2 := by ring
      _ ≤ 32 * Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2 := by
          have : 0 ≤ Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2 := by positivity
          linarith
  -- Combine to lower bound ∑_{p ∈ primeBand q P} log p
  have htheta :
      (P : ℝ) / (2 * (q.totient : ℝ)) ≤ ∑ p ∈ primeBand q P, Real.log (p : ℝ) := by
    have hpart :
        ∑ k ∈ (Finset.Ioc P (2 * P)).filter (fun k => k % q = 1 % q),
            ArithmeticFunction.vonMangoldt k =
          (∑ p ∈ primeBand q P, Real.log (p : ℝ)) +
          ∑ k ∈ (Finset.Ioc P (2 * P)).filter (fun k => k % q = 1 % q ∧ ¬ k.Prime),
            ArithmeticFunction.vonMangoldt k := by
      have hdisj : Disjoint (primeBand q P)
          ((Finset.Ioc P (2 * P)).filter (fun k => k % q = 1 % q ∧ ¬ k.Prime)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        exact (Finset.mem_filter.mp hk2).2.2 (mem_primeBand.mp hk1).2.2.1
      have hunion :
          (Finset.Ioc P (2 * P)).filter (fun k => k % q = 1 % q) =
            primeBand q P ∪
            (Finset.Ioc P (2 * P)).filter (fun k => k % q = 1 % q ∧ ¬ k.Prime) := by
        ext k
        simp only [Finset.mem_union, Finset.mem_filter, primeBand]
        tauto
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      exact ArithmeticFunction.vonMangoldt_apply_prime (mem_primeBand.mp hp).2.2.1
    have hbudget := hP0 P hPP0
    have herr_half : (30 * C + 32) * Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2 ≤
        (P : ℝ) / (2 * (q.totient : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsmall : (30 * C + 32) * (2 * (q.totient : ℝ)) ≤ A := by
        dsimp [A]
        nlinarith only [hC_pos, hφ_pos]
      have hnn : 0 ≤ Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2 := by positivity
      calc
        (30 * C + 32) * Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2 * (2 * (q.totient : ℝ))
          = ((30 * C + 32) * (2 * (q.totient : ℝ))) *
              (Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2) := by ring
        _ ≤ A * (Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right hsmall hnn
        _ = A * Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2 := by ring
        _ ≤ (P : ℝ) := hbudget
    have hhalf : (P : ℝ) / (q.totient : ℝ) - (P : ℝ) / (2 * (q.totient : ℝ)) =
        (P : ℝ) / (2 * (q.totient : ℝ)) := by
      field_simp [hφ_pos.ne']
      ring
    linarith only [hpsi_diff, hnonprime, hpart, herr_half, hhalf]
  -- Upper bound ∑_{p ∈ primeBand q P} log p ≤ card * (2 * log P)
  have htheta_up :
      ∑ p ∈ primeBand q P, Real.log (p : ℝ) ≤
        ((primeBand q P).card : ℝ) * (2 * Real.log (P : ℝ)) := by
    calc
      ∑ p ∈ primeBand q P, Real.log (p : ℝ)
        ≤ ∑ _p ∈ primeBand q P, (2 * Real.log (P : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp2P : p ≤ 2 * P := (mem_primeBand.mp hp).2.1
          have hppos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (mem_primeBand.mp hp).2.2.1.pos
          exact (Real.log_le_log hppos (by exact_mod_cast hp2P)).trans hlog_2P
      _ = ((primeBand q P).card : ℝ) * (2 * Real.log (P : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  rw [div_le_iff₀ (by positivity)]
  have hmul : (P : ℝ) ≤ ((primeBand q P).card : ℝ) * (4 * (q.totient : ℝ) * Real.log (P : ℝ)) := by
    have h1 := le_trans htheta htheta_up
    have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (q.totient : ℝ))).mp h1
    linarith only [h2]
  exact hmul

end

end Tao2016
