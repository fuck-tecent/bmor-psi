import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace PrimeRootShortDistanceIntegralAux

lemma sq_sub_sq_dvd_cases {p r r0 : ℕ} (hp : p.Prime) (hr_lt : r < p) (hr0_lt : r0 < p)
    (hr_dvd : p ∣ r ^ 2 + 1) (hr0_dvd : p ∣ r0 ^ 2 + 1) :
    r = r0 ∨ r = p - r0 := by
  have hr0_pos : 0 < r0 := by
    by_contra h0
    have hr00 : r0 = 0 := by omega
    rw [hr00] at hr0_dvd
    exact hp.not_dvd_one (by simpa using hr0_dvd)
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0' : r = 0 := by omega
    rw [hr0'] at hr_dvd
    exact hp.not_dvd_one (by simpa using hr_dvd)
  rcases le_total r0 r with hle | hle
  · have hdvd_sub : p ∣ (r ^ 2 + 1) - (r0 ^ 2 + 1) := Nat.dvd_sub hr_dvd hr0_dvd
    have hfactor : (r ^ 2 + 1) - (r0 ^ 2 + 1) = (r - r0) * (r + r0) := by
      have hsq : r0 ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left hle 2
      have heq : (r - r0) * (r + r0) + r0 ^ 2 = r ^ 2 := by
        zify [hle]
        ring
      omega
    rw [hfactor] at hdvd_sub
    rcases hp.dvd_mul.mp hdvd_sub with hd1 | hd2
    · rcases hd1 with ⟨k, hk⟩
      rcases k with _ | k
      · left; omega
      · exfalso
        have hge : p ≤ r - r0 := by
          rw [hk]
          exact Nat.le_mul_of_pos_right p (Nat.succ_pos k)
        omega
    · rcases hd2 with ⟨k, hk⟩
      rcases k with _ | _ | k
      · omega
      · right; omega
      · exfalso; nlinarith
  · have hdvd_sub : p ∣ (r0 ^ 2 + 1) - (r ^ 2 + 1) := Nat.dvd_sub hr0_dvd hr_dvd
    have hfactor : (r0 ^ 2 + 1) - (r ^ 2 + 1) = (r0 - r) * (r0 + r) := by
      have hsq : r ^ 2 ≤ r0 ^ 2 := Nat.pow_le_pow_left hle 2
      have heq : (r0 - r) * (r0 + r) + r ^ 2 = r0 ^ 2 := by
        zify [hle]
        ring
      omega
    rw [hfactor] at hdvd_sub
    rcases hp.dvd_mul.mp hdvd_sub with hd1 | hd2
    · rcases hd1 with ⟨k, hk⟩
      rcases k with _ | k
      · left; omega
      · exfalso
        have hge : p ≤ r0 - r := by
          rw [hk]
          exact Nat.le_mul_of_pos_right p (Nat.succ_pos k)
        omega
    · rcases hd2 with ⟨k, hk⟩
      rcases k with _ | _ | k
      · omega
      · right; omega
      · exfalso; nlinarith

lemma card_roots_le_two {p : ℕ} (hp : p.Prime) :
    ((Finset.range p).filter (fun r => p ∣ r ^ 2 + 1)).card ≤ 2 := by
  classical
  set S := (Finset.range p).filter (fun r => p ∣ r ^ 2 + 1)
  by_cases hne : S.Nonempty
  · obtain ⟨r0, hr0⟩ := hne
    have hr0_lt : r0 < p := Finset.mem_range.mp (Finset.mem_filter.mp hr0).1
    have hr0_dvd : p ∣ r0 ^ 2 + 1 := (Finset.mem_filter.mp hr0).2
    have hsub : S ⊆ ({r0, p - r0} : Finset ℕ) := by
      intro r hr
      have hr_lt : r < p := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hr_dvd : p ∣ r ^ 2 + 1 := (Finset.mem_filter.mp hr).2
      rcases sq_sub_sq_dvd_cases hp hr_lt hr0_lt hr_dvd hr0_dvd with h1 | h2
      · simp [h1]
      · simp [h2]
    calc S.card ≤ ({r0, p - r0} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

lemma prime_dvd_central_choose {P p : ℕ} (hp : p.Prime) (hP : P < p) (h2P : p ≤ 2 * P) :
    p ∣ (2 * P).choose P := by
  have h1 : p ∣ (2 * P).factorial := hp.dvd_factorial.mpr h2P
  have h2 : (2 * P).choose P * (P.factorial * P.factorial) = (2 * P).factorial := by
    have hmul := Nat.choose_mul_factorial_mul_factorial (by omega : P ≤ 2 * P)
    have hsub : 2 * P - P = P := by omega
    rw [hsub] at hmul
    linarith
  rw [← h2] at h1
  rcases hp.dvd_mul.mp h1 with hch | hfac
  · exact hch
  · exfalso
    rcases hp.dvd_mul.mp hfac with hf | hf
    · exact absurd (hp.dvd_factorial.mp hf) (by omega)
    · exact absurd (hp.dvd_factorial.mp hf) (by omega)

lemma prod_primes_dvd_of_forall_dvd {s : Finset ℕ} {m : ℕ}
    (hprime : ∀ p ∈ s, p.Prime) (hdvd : ∀ p ∈ s, p ∣ m) :
    (∏ p ∈ s, p) ∣ m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime : a.Prime := hprime a (Finset.mem_insert_self a t)
    have ha_dvd : a ∣ m := hdvd a (Finset.mem_insert_self a t)
    have ht_dvd : (∏ p ∈ t, p) ∣ m :=
      ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ t, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_prime : p.Prime := hprime p (Finset.mem_insert_of_mem hp)
      have hne : a ≠ p := fun heq => ha (heq ▸ hp)
      exact (Nat.coprime_primes ha_prime hp_prime).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd ht_dvd

lemma chebyshev_Ioc_log_sum_le (P : ℕ) :
    ∑ p ∈ (Finset.Ioc P (2 * P)).filter Nat.Prime, Real.log (p : ℝ) ≤ 2 * (P : ℝ) := by
  classical
  set ps := (Finset.Ioc P (2 * P)).filter Nat.Prime
  have hprod_dvd : (∏ p ∈ ps, p) ∣ (2 * P).choose P := by
    refine prod_primes_dvd_of_forall_dvd ?_ ?_
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p hp
      have hmem := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      exact prime_dvd_central_choose (Finset.mem_filter.mp hp).2 hmem.1 hmem.2
  have hch_pos : 0 < (2 * P).choose P := Nat.choose_pos (by omega)
  have hprod_le_ch : (∏ p ∈ ps, p) ≤ (2 * P).choose P := Nat.le_of_dvd hch_pos hprod_dvd
  have hch_le_pow : (2 * P).choose P ≤ 2 ^ (2 * P) := by
    calc (2 * P).choose P
        ≤ ∑ k ∈ Finset.range (2 * P + 1), (2 * P).choose k := by
          refine Finset.single_le_sum (fun _ _ => Nat.zero_le _) ?_
          exact Finset.mem_range.mpr (by omega)
      _ = 2 ^ (2 * P) := Nat.sum_range_choose (2 * P)
  have hprod_le : (∏ p ∈ ps, p) ≤ 2 ^ (2 * P) := hprod_le_ch.trans hch_le_pow
  have hprod_pos : (0 : ℝ) < (∏ p ∈ ps, (p : ℝ)) := by
    refine Finset.prod_pos fun p hp => ?_
    exact_mod_cast (Finset.mem_filter.mp hp).2.pos
  have hlog_eq : ∑ p ∈ ps, Real.log (p : ℝ) = Real.log (∏ p ∈ ps, (p : ℝ)) := by
    rw [Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  have hprod_cast_le : (∏ p ∈ ps, (p : ℝ)) ≤ (2 : ℝ) ^ (2 * P) := by
    have hcast : ((∏ p ∈ ps, p : ℕ) : ℝ) ≤ ((2 ^ (2 * P) : ℕ) : ℝ) := by
      exact_mod_cast hprod_le
    simpa [Nat.cast_prod, Nat.cast_pow] using hcast
  have hlog_le : Real.log (∏ p ∈ ps, (p : ℝ)) ≤ Real.log ((2 : ℝ) ^ (2 * P)) :=
    Real.log_le_log hprod_pos hprod_cast_le
  have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  calc ∑ p ∈ ps, Real.log (p : ℝ)
      = Real.log (∏ p ∈ ps, (p : ℝ)) := hlog_eq
    _ ≤ Real.log ((2 : ℝ) ^ (2 * P)) := hlog_le
    _ = (2 * P : ℕ) * Real.log 2 := by rw [Real.log_pow]
    _ = (2 * (P : ℝ)) * Real.log 2 := by push_cast; ring
    _ ≤ (2 * (P : ℝ)) * 1 := by
        apply mul_le_mul_of_nonneg_left hlog2_le
        positivity
    _ = 2 * (P : ℝ) := by ring

lemma abs_Kprime_le (H : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    |∑ h ∈ Finset.Ioc (H / 2) H,
        -(2 * Real.pi * (h : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * t)| ≤
      4 * Real.pi ^ 2 * (H : ℝ) ^ 3 * t := by
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  calc |∑ h ∈ Finset.Ioc (H / 2) H,
          -(2 * Real.pi * (h : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * t)|
      ≤ ∑ h ∈ Finset.Ioc (H / 2) H,
          |-(2 * Real.pi * (h : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _h ∈ Finset.Ioc (H / 2) H, (4 * Real.pi ^ 2 * (H : ℝ) ^ 2 * t) := by
        refine Finset.sum_le_sum fun h hh => ?_
        have hh_le : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hh).2
        have hsin : |Real.sin (2 * Real.pi * (h : ℝ) * t)| ≤ 2 * Real.pi * (h : ℝ) * t := by
          calc |Real.sin (2 * Real.pi * (h : ℝ) * t)|
              ≤ |2 * Real.pi * (h : ℝ) * t| := Real.abs_sin_le_abs
            _ = 2 * Real.pi * (h : ℝ) * t := abs_of_nonneg (by positivity)
        have hcoef : |-(2 * Real.pi * (h : ℝ))| = 2 * Real.pi * (h : ℝ) := by
          rw [abs_neg, abs_of_nonneg (by positivity)]
        rw [abs_mul, hcoef]
        have hstep1 : 2 * Real.pi * (h : ℝ) * |Real.sin (2 * Real.pi * (h : ℝ) * t)| ≤
            2 * Real.pi * (h : ℝ) * (2 * Real.pi * (h : ℝ) * t) :=
          mul_le_mul_of_nonneg_left hsin (by positivity)
        have hsq : (h : ℝ) ^ 2 ≤ (H : ℝ) ^ 2 := by nlinarith
        calc 2 * Real.pi * (h : ℝ) * |Real.sin (2 * Real.pi * (h : ℝ) * t)|
            ≤ 2 * Real.pi * (h : ℝ) * (2 * Real.pi * (h : ℝ) * t) := hstep1
          _ = 4 * Real.pi ^ 2 * (h : ℝ) ^ 2 * t := by ring
          _ ≤ 4 * Real.pi ^ 2 * (H : ℝ) ^ 2 * t := by
              have h4 : 0 ≤ 4 * Real.pi ^ 2 * t := by positivity
              nlinarith
    _ = ((Finset.Ioc (H / 2) H).card : ℝ) * (4 * Real.pi ^ 2 * (H : ℝ) ^ 2 * t) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (H : ℝ) * (4 * Real.pi ^ 2 * (H : ℝ) ^ 2 * t) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hcard : (Finset.Ioc (H / 2) H).card ≤ H := by
          rw [Nat.card_Ioc]
          omega
        exact_mod_cast hcard
    _ = 4 * Real.pi ^ 2 * (H : ℝ) ^ 3 * t := by ring

lemma sqrt_sqrt_cube_le (P : ℕ) :
    ((Nat.sqrt (Nat.sqrt (2 * P)) : ℝ)) ^ 3 ≤ 2 * Real.rpow (P : ℝ) (3 / 4 : ℝ) := by
  set H := Nat.sqrt (Nat.sqrt (2 * P))
  have hH2 : H * H ≤ Nat.sqrt (2 * P) := Nat.sqrt_le (Nat.sqrt (2 * P))
  have hS2 : Nat.sqrt (2 * P) * Nat.sqrt (2 * P) ≤ 2 * P := Nat.sqrt_le (2 * P)
  have hH4_nat : H ^ 4 ≤ 2 * P := by
    have h1 : (H * H) * (H * H) ≤ Nat.sqrt (2 * P) * Nat.sqrt (2 * P) :=
      Nat.mul_le_mul hH2 hH2
    have h2 : H ^ 4 = (H * H) * (H * H) := by ring
    omega
  have hH4 : (H : ℝ) ^ 4 ≤ 2 * (P : ℝ) := by exact_mod_cast hH4_nat
  have hH_nn : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
  have hrpow : ((H : ℝ) ^ 4) ^ (3 / 4 : ℝ) ≤ (2 * (P : ℝ)) ^ (3 / 4 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hH4 (by norm_num)
  have hlhs : ((H : ℝ) ^ 4) ^ (3 / 4 : ℝ) = (H : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast (H : ℝ) 4, ← Real.rpow_mul hH_nn]
    norm_num
  have hrhs : (2 * (P : ℝ)) ^ (3 / 4 : ℝ) ≤ 2 * (P : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg P)]
    have h2pow : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h2pow
    exact mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (Nat.cast_nonneg P) _)
  exact (hlhs ▸ hrpow).trans hrhs

lemma abs_F_le {P : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let roots := fun p : ℕ => (Finset.range p).filter (fun r => p ∣ r ^ 2 + 1)
    let dist := fun (p q r s : ℕ) =>
      let a : ℝ := |(r : ℝ) / p - (s : ℝ) / q|
      min a (1 - a)
    let ps := (Finset.Ioc P (2 * P)).filter Nat.Prime
    |∑ p ∈ ps, ∑ q ∈ ps.erase p, Real.log (p : ℝ) * Real.log (q : ℝ) *
        (∑ r ∈ roots p, ∑ s ∈ roots q,
          (if dist p q r s ≤ t then (1 : ℝ) else 0) - 2 * t)| ≤
      24 * (P : ℝ) ^ 2 := by
  classical
  intro roots dist ps
  have hinner : ∀ p ∈ ps, ∀ q ∈ ps.erase p,
      |(∑ r ∈ roots p, ∑ s ∈ roots q,
        if dist p q r s ≤ t then (1 : ℝ) else 0) - 2 * t| ≤ 6 := by
    intro p hp q hq
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hq_prime : q.Prime := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2
    have hcp : ((roots p).card : ℝ) ≤ 2 := by exact_mod_cast card_roots_le_two hp_prime
    have hcq : ((roots q).card : ℝ) ≤ 2 := by exact_mod_cast card_roots_le_two hq_prime
    have hsum_nn : 0 ≤ ∑ r ∈ roots p, ∑ s ∈ roots q,
        if dist p q r s ≤ t then (1 : ℝ) else 0 := by
      refine Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun s _ => ?_
      split_ifs <;> norm_num
    have hsum_le : (∑ r ∈ roots p, ∑ s ∈ roots q,
        if dist p q r s ≤ t then (1 : ℝ) else 0) ≤ 4 := by
      calc (∑ r ∈ roots p, ∑ s ∈ roots q, if dist p q r s ≤ t then (1 : ℝ) else 0)
          ≤ ∑ _r ∈ roots p, ∑ _s ∈ roots q, (1 : ℝ) := by
            refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => ?_
            split_ifs <;> norm_num
        _ = ((roots p).card : ℝ) * ((roots q).card : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * 2 := by
            have hcqn : (0 : ℝ) ≤ (roots q).card := Nat.cast_nonneg _
            nlinarith
        _ = 4 := by norm_num
    rw [abs_le]
    constructor <;> linarith
  have hlog_nn : ∀ p ∈ ps, 0 ≤ Real.log (p : ℝ) := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
    exact Real.log_nonneg hp1
  have hsum_log : ∑ p ∈ ps, Real.log (p : ℝ) ≤ 2 * (P : ℝ) := chebyshev_Ioc_log_sum_le P
  have hsum_log_nn : 0 ≤ ∑ p ∈ ps, Real.log (p : ℝ) :=
    Finset.sum_nonneg hlog_nn
  calc |∑ p ∈ ps, ∑ q ∈ ps.erase p, Real.log (p : ℝ) * Real.log (q : ℝ) *
          ((∑ r ∈ roots p, ∑ s ∈ roots q,
            if dist p q r s ≤ t then (1 : ℝ) else 0) - 2 * t)|
      ≤ ∑ p ∈ ps, |∑ q ∈ ps.erase p, Real.log (p : ℝ) * Real.log (q : ℝ) *
          ((∑ r ∈ roots p, ∑ s ∈ roots q,
            if dist p q r s ≤ t then (1 : ℝ) else 0) - 2 * t)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ ps, ∑ q ∈ ps.erase p,
          |Real.log (p : ℝ) * Real.log (q : ℝ) *
            ((∑ r ∈ roots p, ∑ s ∈ roots q,
              if dist p q r s ≤ t then (1 : ℝ) else 0) - 2 * t)| := by
        refine Finset.sum_le_sum fun p _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ ps, ∑ q ∈ ps.erase p, (Real.log (p : ℝ) * Real.log (q : ℝ) * 6) := by
        refine Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => ?_
        have hlp := hlog_nn p hp
        have hlq := hlog_nn q (Finset.mem_of_mem_erase hq)
        rw [abs_mul, abs_of_nonneg (mul_nonneg hlp hlq)]
        exact mul_le_mul_of_nonneg_left (hinner p hp q hq) (mul_nonneg hlp hlq)
    _ ≤ ∑ p ∈ ps, ∑ q ∈ ps, (Real.log (p : ℝ) * Real.log (q : ℝ) * 6) := by
        refine Finset.sum_le_sum fun p hp => ?_
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p ps) ?_
        intro q hq _
        exact mul_nonneg (mul_nonneg (hlog_nn p hp) (hlog_nn q hq)) (by norm_num)
    _ = 6 * (∑ p ∈ ps, Real.log (p : ℝ)) * (∑ q ∈ ps, Real.log (q : ℝ)) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
        rw [← Finset.sum_mul]
        ring
    _ ≤ 6 * (2 * (P : ℝ)) * (2 * (P : ℝ)) := by
        nlinarith
    _ = 24 * (P : ℝ) ^ 2 := by ring

lemma intervalIntegrable_step (c a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => if c ≤ t then (1 : ℝ) else 0) MeasureTheory.volume a b := by
  refine Monotone.intervalIntegrable ?_
  intro x y hxy
  dsimp only
  split_ifs with hx hy
  · exact le_rfl
  · exact absurd (hx.trans hxy) hy
  · norm_num
  · exact le_rfl

lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact intervalIntegrable_const
  | @insert x t hx ih =>
    have h1 : (fun t' => ∑ i ∈ insert x t, f i t') = fun t' => f x t' + ∑ i ∈ t, f i t' := by
      ext t'
      exact Finset.sum_insert hx
    rw [h1]
    exact (hf x (Finset.mem_insert_self x t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma intervalIntegrable_F_mul_Kprime (P : ℕ) (a b : ℝ) :
    let roots := fun p : ℕ => (Finset.range p).filter (fun r => p ∣ r ^ 2 + 1)
    let dist := fun (p q r s : ℕ) =>
      let x : ℝ := |(r : ℝ) / p - (s : ℝ) / q|
      min x (1 - x)
    let Kprime := fun (H : ℕ) (t : ℝ) =>
      ∑ h ∈ Finset.Ioc (H / 2) H,
        -(2 * Real.pi * (h : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * t)
    let H := Nat.sqrt (Nat.sqrt (2 * P))
    let ps := (Finset.Ioc P (2 * P)).filter Nat.Prime
    let F := fun t : ℝ =>
      ∑ p ∈ ps, ∑ q ∈ ps.erase p, Real.log (p : ℝ) * Real.log (q : ℝ) *
        (∑ r ∈ roots p, ∑ s ∈ roots q,
          (if dist p q r s ≤ t then (1 : ℝ) else 0) - 2 * t)
    IntervalIntegrable (fun t => F t * Kprime H t) MeasureTheory.volume a b := by
  classical
  intro roots dist Kprime H ps F
  have hK_cont : Continuous (Kprime H) := by
    dsimp only [Kprime]
    refine continuous_finsetSum _ fun h _ => ?_
    exact continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hF_int : IntervalIntegrable F MeasureTheory.volume a b := by
    dsimp only [F]
    refine intervalIntegrable_finset_sum ps _ a b fun p _ => ?_
    refine intervalIntegrable_finset_sum (ps.erase p) _ a b fun q _ => ?_
    refine IntervalIntegrable.const_mul ?_ (Real.log (p : ℝ) * Real.log (q : ℝ))
    have hlin : IntervalIntegrable (fun t : ℝ => 2 * t) MeasureTheory.volume a b :=
      (continuous_const.mul continuous_id).intervalIntegrable a b
    refine IntervalIntegrable.sub ?_ hlin
    refine intervalIntegrable_finset_sum (roots p) _ a b fun r _ => ?_
    refine intervalIntegrable_finset_sum (roots q) _ a b fun s _ => ?_
    exact intervalIntegrable_step (dist p q r s) a b
  exact hF_int.mul_continuousOn hK_cont.continuousOn

theorem main_proof :
    let roots := fun p : ℕ => (Finset.range p).filter (fun r => p ∣ r ^ 2 + 1)
    let dist := fun (p q r s : ℕ) =>
      let a : ℝ := |(r : ℝ) / p - (s : ℝ) / q|
      min a (1 - a)
    let Kprime := fun (H : ℕ) (t : ℝ) =>
      ∑ h ∈ Finset.Ioc (H / 2) H,
        -(2 * Real.pi * (h : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * t)
    ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, 3 ≤ P₀ ∧ ∀ P ≥ P₀,
      let H := Nat.sqrt (Nat.sqrt (2 * P))
      let ps := (Finset.Ioc P (2 * P)).filter Nat.Prime
      let F := fun t : ℝ =>
        ∑ p ∈ ps, ∑ q ∈ ps.erase p, Real.log (p : ℝ) * Real.log (q : ℝ) *
          (∑ r ∈ roots p, ∑ s ∈ roots q,
            (if dist p q r s ≤ t then (1 : ℝ) else 0) - 2 * t)
      let t₀ := (Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2)⁻¹
      |∫ t in (0 : ℝ)..t₀, F t * Kprime H t| ≤
        C * Real.rpow (P : ℝ) (7 / 4 : ℝ) / (Real.log (P : ℝ)) ^ 4 := by
  classical
  intro roots dist Kprime
  refine ⟨96 * Real.pi ^ 2, by positivity, 3, le_rfl, ?_⟩
  intro P hP H ps F t₀
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by omega : 0 < P)
  have hP_ge3 : (3 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hlog_gt1 : 1 < Real.log (P : ℝ) := by
    have hexp : Real.exp 1 < (P : ℝ) := lt_of_lt_of_le Real.exp_one_lt_d9 (by linarith)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (P : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp
  have hlog_pos : 0 < Real.log (P : ℝ) := by linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt (P : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hdenom_ge1 : 1 ≤ Real.sqrt (P : ℝ) * (Real.log (P : ℝ)) ^ 2 := by
    have hlog2_ge1 : 1 ≤ (Real.log (P : ℝ)) ^ 2 := by nlinarith
    nlinarith
  have ht0_pos : 0 < t₀ := by
    dsimp only [t₀]
    positivity
  have ht0_le1 : t₀ ≤ 1 := by
    dsimp only [t₀]
    exact inv_le_one_of_one_le₀ hdenom_ge1
  set M : ℝ := 192 * Real.pi ^ 2 * (P : ℝ) ^ 2 * ((P : ℝ) ^ (3 / 4 : ℝ))
  have hint_FK : IntervalIntegrable (fun t => F t * Kprime H t) MeasureTheory.volume 0 t₀ :=
    intervalIntegrable_F_mul_Kprime P 0 t₀
  have hint_abs : IntervalIntegrable (fun t => |F t * Kprime H t|) MeasureTheory.volume 0 t₀ :=
    hint_FK.abs
  have hint_M : IntervalIntegrable (fun t : ℝ => M * t) MeasureTheory.volume 0 t₀ :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 t₀
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) t₀, |F t * Kprime H t| ≤ M * t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2.trans ht0_le1
    have hF_bd : |F t| ≤ 24 * (P : ℝ) ^ 2 := abs_F_le ht0 ht1
    have hK_bd : |Kprime H t| ≤ 4 * Real.pi ^ 2 * (H : ℝ) ^ 3 * t := abs_Kprime_le H ht0
    have hH_bd : (H : ℝ) ^ 3 ≤ 2 * ((P : ℝ) ^ (3 / 4 : ℝ)) := sqrt_sqrt_cube_le P
    have hK_bd2 : |Kprime H t| ≤ 8 * Real.pi ^ 2 * ((P : ℝ) ^ (3 / 4 : ℝ)) * t := by
      have h4 : 0 ≤ 4 * Real.pi ^ 2 * t := by positivity
      calc |Kprime H t| ≤ 4 * Real.pi ^ 2 * (H : ℝ) ^ 3 * t := hK_bd
        _ = (4 * Real.pi ^ 2 * t) * (H : ℝ) ^ 3 := by ring
        _ ≤ (4 * Real.pi ^ 2 * t) * (2 * ((P : ℝ) ^ (3 / 4 : ℝ))) :=
            mul_le_mul_of_nonneg_left hH_bd h4
        _ = 8 * Real.pi ^ 2 * ((P : ℝ) ^ (3 / 4 : ℝ)) * t := by ring
    rw [abs_mul]
    calc |F t| * |Kprime H t|
        ≤ (24 * (P : ℝ) ^ 2) * (8 * Real.pi ^ 2 * ((P : ℝ) ^ (3 / 4 : ℝ)) * t) :=
          mul_le_mul hF_bd hK_bd2 (abs_nonneg _) (by positivity)
      _ = M * t := by dsimp only [M]; ring
  have hint_le : |∫ t in (0 : ℝ)..t₀, F t * Kprime H t| ≤ ∫ t in (0 : ℝ)..t₀, M * t := by
    calc |∫ t in (0 : ℝ)..t₀, F t * Kprime H t|
        ≤ ∫ t in (0 : ℝ)..t₀, |F t * Kprime H t| :=
          intervalIntegral.abs_integral_le_integral_abs ht0_pos.le
      _ ≤ ∫ t in (0 : ℝ)..t₀, M * t :=
          intervalIntegral.integral_mono_on ht0_pos.le hint_abs hint_M hpt
  have hint_eval : ∫ t in (0 : ℝ)..t₀, M * t = M * (t₀ ^ 2 / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have ht0_sq : t₀ ^ 2 = ((P : ℝ) * (Real.log (P : ℝ)) ^ 4)⁻¹ := by
    dsimp only [t₀]
    rw [inv_pow, mul_pow, Real.sq_sqrt hP_pos.le]
    ring
  have hP_pow : (P : ℝ) ^ 2 * ((P : ℝ) ^ (3 / 4 : ℝ)) * (P : ℝ)⁻¹ =
      (P : ℝ) ^ (7 / 4 : ℝ) := by
    have hne : (P : ℝ) ≠ 0 := hP_pos.ne'
    calc (P : ℝ) ^ 2 * ((P : ℝ) ^ (3 / 4 : ℝ)) * (P : ℝ)⁻¹
        = (P : ℝ) * ((P : ℝ) ^ (3 / 4 : ℝ)) := by field_simp
      _ = ((P : ℝ) ^ (1 : ℝ)) * ((P : ℝ) ^ (3 / 4 : ℝ)) := by rw [Real.rpow_one]
      _ = (P : ℝ) ^ ((1 : ℝ) + 3 / 4) := (Real.rpow_add hP_pos 1 (3 / 4)).symm
      _ = (P : ℝ) ^ (7 / 4 : ℝ) := by norm_num
  have hfinal_eq : M * (t₀ ^ 2 / 2) =
      96 * Real.pi ^ 2 * ((P : ℝ) ^ (7 / 4 : ℝ)) / (Real.log (P : ℝ)) ^ 4 := by
    rw [ht0_sq]
    dsimp only [M]
    have hlog4 : (Real.log (P : ℝ)) ^ 4 ≠ 0 := pow_ne_zero 4 hlog_pos.ne'
    have hPne : (P : ℝ) ≠ 0 := hP_pos.ne'
    calc 192 * Real.pi ^ 2 * (P : ℝ) ^ 2 * ((P : ℝ) ^ (3 / 4 : ℝ)) *
          (((P : ℝ) * (Real.log (P : ℝ)) ^ 4)⁻¹ / 2)
        = 96 * Real.pi ^ 2 * ((P : ℝ) ^ 2 * ((P : ℝ) ^ (3 / 4 : ℝ)) * (P : ℝ)⁻¹) /
          (Real.log (P : ℝ)) ^ 4 := by
          field_simp
          ring
      _ = 96 * Real.pi ^ 2 * ((P : ℝ) ^ (7 / 4 : ℝ)) / (Real.log (P : ℝ)) ^ 4 := by
          rw [hP_pow]
  rw [hint_eval, hfinal_eq] at hint_le
  exact hint_le

end PrimeRootShortDistanceIntegralAux

theorem Conjectures.QuadraticPrimes.PrimeRootShortDistanceIntegral : (by
  classical
  exact
    let roots := fun p : ℕ => (Finset.range p).filter (fun r => p ∣ r^2 + 1)
    let dist := fun (p q r s : ℕ) =>
      let a : ℝ := |(r : ℝ)/p - (s : ℝ)/q|
      min a (1-a)
    let Kprime := fun (H : ℕ) (t : ℝ) =>
      ∑ h ∈ Finset.Ioc (H/2) H,
        -(2 * Real.pi * (h : ℝ)) * Real.sin (2 * Real.pi * (h : ℝ) * t)
    ∃ C : ℝ, 0 < C ∧ ∃ P₀ : ℕ, 3 ≤ P₀ ∧ ∀ P ≥ P₀,
      let H := Nat.sqrt (Nat.sqrt (2*P))
      let ps := (Finset.Ioc P (2*P)).filter Nat.Prime
      let F := fun t : ℝ =>
        ∑ p ∈ ps, ∑ q ∈ ps.erase p, Real.log (p : ℝ) * Real.log (q : ℝ) *
          (∑ r ∈ roots p, ∑ s ∈ roots q,
            (if dist p q r s ≤ t then (1 : ℝ) else 0) - 2*t)
      let t₀ := (Real.sqrt (P : ℝ)*(Real.log (P : ℝ))^2)⁻¹
      |∫ t in (0:ℝ)..t₀, F t * Kprime H t| ≤
        C * Real.rpow (P : ℝ) (7/4 : ℝ) / (Real.log (P : ℝ))^4) := by
  exact PrimeRootShortDistanceIntegralAux.main_proof
