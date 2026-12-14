import Mathlib


noncomputable section

open Finset ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace MrtMinorArc

/-! ### Section 1: Mertens' Upper Bound and Selberg's Upper-Bound Sieve -/

lemma prime_dvd_finset_prod {α : Type*} {s : Finset α} {f : α → ℕ} {p : ℕ}
    (hp : Nat.Prime p) (hd : p ∣ ∏ a ∈ s, f a) : ∃ a ∈ s, p ∣ f a := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [prod_empty] at hd
    exact absurd (Nat.dvd_one.mp hd) hp.ne_one
  | @insert a s has ih =>
    rw [prod_insert has] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · exact ⟨a, mem_insert_self a s, h⟩
    · obtain ⟨b, hb, hpb⟩ := ih h
      exact ⟨b, mem_insert_of_mem hb, hpb⟩

lemma prod_dvd_of_coprime_nat {s : Finset ℕ} {f : ℕ → ℕ} {m : ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b))
    (hdvd : ∀ a ∈ s, f a ∣ m) : (∏ a ∈ s, f a) ∣ m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s has ih =>
    rw [prod_insert has]
    have hcop_s : Nat.Coprime (f a) (∏ b ∈ s, f b) :=
      Nat.Coprime.prod_right fun b hb =>
        hcop a (mem_insert_self a s) b (mem_insert_of_mem hb) (fun h => has (h ▸ hb))
    exact hcop_s.mul_dvd_of_dvd_of_dvd (hdvd a (mem_insert_self a s))
      (ih (fun x hx y hy hxy => hcop x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) hxy)
          (fun x hx => hdvd x (mem_insert_of_mem hx)))

lemma coprime_of_mul_squarefree {a b : ℕ} (h : Squarefree (a * b)) : Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hpa : p ∣ a := hpg.trans (Nat.gcd_dvd_left a b)
  have hpb : p ∣ b := hpg.trans (Nat.gcd_dvd_right a b)
  exact hp.ne_one (Nat.isUnit_iff.mp (h p (mul_dvd_mul hpa hpb)))

lemma factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, pow_succ']
    apply Nat.mul_le_mul_left
    exact ih.trans (Nat.pow_le_pow_left (Nat.le_succ n) n)

lemma div_le_factorization_factorial {n p : ℕ} (hp : Nat.Prime p) :
    n / p ≤ (n.factorial).factorization p := by
  rw [Nat.factorization_factorial hp (b := Nat.log p n + 2) (by omega)]
  have hmem : 1 ∈ Ico 1 (Nat.log p n + 2) := mem_Ico.mpr ⟨le_rfl, by omega⟩
  simpa only [pow_one] using single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) hmem

lemma prod_prime_pow_div_dvd_factorial (n : ℕ) :
    (∏ p ∈ n.primesLE, p ^ (n / p)) ∣ n.factorial := by
  apply prod_dvd_of_coprime_nat
  · intro p hp q hq hne
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hq)).mpr hne).pow _ _
  · intro p hp
    have hprime := Nat.prime_of_mem_primesLE hp
    have hle := div_le_factorization_factorial (n := n) hprime
    exact (pow_dvd_pow p hle).trans (Nat.ordProj_dvd n.factorial p)

lemma mertens_log_prime_div_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ n.primesLE, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (n : ℝ) + Real.log 4 := by
  have hn0 : 0 < n := hn
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hdvd := prod_prime_pow_div_dvd_factorial n
  have hprod_le : (∏ p ∈ n.primesLE, p ^ (n / p)) ≤ n ^ n :=
    (Nat.le_of_dvd (Nat.factorial_pos n) hdvd).trans (factorial_le_pow_self n)
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ n.primesLE, p ^ (n / p) : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _
  have hlog_le : Real.log ((∏ p ∈ n.primesLE, p ^ (n / p) : ℕ) : ℝ) ≤ Real.log ((n ^ n : ℕ) : ℝ) :=
    Real.log_le_log hprod_pos (by exact_mod_cast hprod_le)
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      exact_mod_cast (pow_pos (Nat.prime_of_mem_primesLE hp).pos _).ne'),
    Nat.cast_pow, Real.log_pow] at hlog_le
  have hsum_le : ∑ p ∈ n.primesLE, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    simpa only [Nat.cast_pow, Real.log_pow] using hlog_le
  have hdiff : ∑ p ∈ n.primesLE, ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) ≤
      ∑ p ∈ n.primesLE, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    apply sum_le_sum
    intro p hp
    have hprime := Nat.prime_of_mem_primesLE hp
    have hpr : (0 : ℝ) < p := Nat.cast_pos.mpr hprime.pos
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
    have hq : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hlt : n < (n / p + 1) * p := by
        rw [Nat.mul_comm]
        exact Nat.lt_mul_div_succ n hprime.pos
      have hltr : (n : ℝ) < (((n / p : ℕ) : ℝ) + 1) * (p : ℝ) := by exact_mod_cast hlt
      have := (div_lt_iff₀ hpr).mpr hltr
      linarith only [this]
    exact mul_le_mul_of_nonneg_right hq hlogp
  have hexpand : ∑ p ∈ n.primesLE, ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) =
      (n : ℝ) * (∑ p ∈ n.primesLE, Real.log (p : ℝ) / (p : ℝ)) -
      ∑ p ∈ n.primesLE, Real.log (p : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  have htheta : ∑ p ∈ n.primesLE, Real.log (p : ℝ) ≤ Real.log 4 * (n : ℝ) := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log]
    exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg n)
  rw [hexpand] at hdiff
  have hmul : (n : ℝ) * (∑ p ∈ n.primesLE, Real.log (p : ℝ) / (p : ℝ)) ≤
      (n : ℝ) * (Real.log (n : ℝ) + Real.log 4) := by
    linarith only [hdiff, hsum_le, htheta]
  exact le_of_mul_le_mul_left hmul hnr

lemma sum_Icc_by_parts_log {w : ℕ} (hw : 2 ≤ w) (a : ℕ → ℝ) :
    ∑ k ∈ Icc 2 w, a k / Real.log (k : ℝ) =
      (∑ j ∈ Icc 2 w, a j) / Real.log (w : ℝ) +
      ∑ k ∈ Ico 2 w, (∑ j ∈ Icc 2 k, a j) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
  induction w with
  | zero => omega
  | succ w ih =>
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ (by omega : 1 < w + 1)) with rfl | hw2
    · simp [Icc_self]
    · have hw2' : 2 ≤ w := hw2
      have hIcc : Icc 2 (w + 1) = insert (w + 1) (Icc 2 w) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have hIco : Ico 2 (w + 1) = insert w (Ico 2 w) := by
        ext k; simp only [mem_Ico, mem_insert]; omega
      have hnotIcc : w + 1 ∉ Icc 2 w := by simp
      have hnotIco : w ∉ Ico 2 w := by simp
      rw [hIcc, sum_insert hnotIcc, ih hw2', hIco, sum_insert hnotIco, sum_insert hnotIcc]
      ring

lemma mertens_prime_inv_sum_le {w : ℕ} (hw : 2 ≤ w) :
    ∑ p ∈ w.primesLE, (1 : ℝ) / (p : ℝ) ≤
      3 + Real.log (Real.log (w : ℝ)) - Real.log (Real.log 2) := by
  let a : ℕ → ℝ := fun k => if Nat.Prime k then Real.log (k : ℝ) / (k : ℝ) else 0
  let M : ℕ → ℝ := fun k => ∑ j ∈ Icc 2 k, a j
  have hM_eq (k : ℕ) : M k = ∑ p ∈ k.primesLE, Real.log (p : ℝ) / (p : ℝ) := by
    dsimp only [M, a]
    rw [← Finset.sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_, hpk⟩, hpr⟩ => ⟨hpk, hpr⟩, fun ⟨hpk, hpr⟩ => ⟨⟨hpr.two_le, hpk⟩, hpr⟩⟩
  have hM_le (k : ℕ) (hk : 2 ≤ k) : M k ≤ Real.log (k : ℝ) + Real.log 4 := by
    rw [hM_eq k]
    exact mertens_log_prime_div_le (by omega)
  have hsum_eq : ∑ p ∈ w.primesLE, (1 : ℝ) / (p : ℝ) = ∑ k ∈ Icc 2 w, a k / Real.log (k : ℝ) := by
    have hfilt : ∑ k ∈ Icc 2 w, a k / Real.log (k : ℝ) =
        ∑ k ∈ (Icc 2 w).filter Nat.Prime, (Real.log (k : ℝ) / (k : ℝ)) / Real.log (k : ℝ) := by
      rw [Finset.sum_filter]
      apply sum_congr rfl
      intro k _
      dsimp only [a]
      split_ifs <;> simp
    rw [hfilt]
    apply sum_congr
    · ext p
      simp only [mem_filter, mem_Icc, Nat.mem_primesLE]
      exact ⟨fun ⟨hpw, hpr⟩ => ⟨⟨hpr.two_le, hpw⟩, hpr⟩, fun ⟨⟨_, hpw⟩, hpr⟩ => ⟨hpw, hpr⟩⟩
    · intro p hp
      have hprime : Nat.Prime p := (mem_filter.mp hp).2
      have hlogp : Real.log (p : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast hprime.one_lt)).ne'
      field_simp [hlogp]
  rw [hsum_eq, sum_Icc_by_parts_log hw a]
  change M w / Real.log (w : ℝ) +
      ∑ k ∈ Ico 2 w, M k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤ _
  have hlogw_pos : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < w by omega))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : M w / Real.log (w : ℝ) ≤ (Real.log (w : ℝ) + Real.log 4) / Real.log (w : ℝ) :=
    div_le_div_of_nonneg_right (hM_le w hw) hlogw_pos.le
  have h2 : ∑ k ∈ Ico 2 w, M k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      ∑ k ∈ Ico 2 w, (Real.log (k : ℝ) + Real.log 4) *
        (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    apply sum_le_sum
    intro k hk
    have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
    have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
    have hlk1 : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < k by omega)) (by exact_mod_cast Nat.le_succ k)
    have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hlk hlk1)
    exact mul_le_mul_of_nonneg_right (hM_le k hk2) hdiff_nn
  have hsplit : ∑ k ∈ Ico 2 w, (Real.log (k : ℝ) + Real.log 4) *
      (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
      (∑ k ∈ Ico 2 w, (1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ))) +
      Real.log 4 * ∑ k ∈ Ico 2 w, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro k hk
    have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
    have hlk : Real.log (k : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < k by omega))).ne'
    field_simp [hlk]
  have htel1 : ∑ k ∈ Ico 2 w, (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
      1 / Real.log 2 - 1 / Real.log (w : ℝ) := by
    have ht := Finset.sum_Ico_sub (fun k : ℕ => -(1 / Real.log (k : ℝ))) hw
    simpa [sub_eq_add_neg, add_comm] using ht
  rw [htel1] at hsplit
  have hterm : ∑ k ∈ Ico 2 w, (1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ)) ≤
      ∑ k ∈ Ico 2 w, (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) := by
    apply sum_le_sum
    intro k hk
    have hk2 : 2 ≤ k := (mem_Ico.mp hk).1
    have hlk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
    have hlk1 : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < k + 1 by omega))
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hlk1 hlk)
    rw [inv_div, Real.log_div hlk1.ne' hlk.ne'] at h
    exact h
  have htel2 : ∑ k ∈ Ico 2 w,
      (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
      Real.log (Real.log (w : ℝ)) - Real.log (Real.log 2) := by
    simpa using Finset.sum_Ico_sub (fun k : ℕ => Real.log (Real.log (k : ℝ))) hw
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hconst : (Real.log (w : ℝ) + Real.log 4) / Real.log (w : ℝ) +
      Real.log 4 * (1 / Real.log 2 - 1 / Real.log (w : ℝ)) = 3 := by
    rw [hlog4]
    field_simp [hlogw_pos.ne', hlog2_pos.ne']
    ring
  linarith only [h1, h2, hsplit, hterm, htel2, hconst]

lemma mertens_euler_prod_inv_le {w : ℕ} (hw : 2 ≤ w) :
    ∏ p ∈ w.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ ≤ 120 * Real.log (w : ℝ) := by
  have hterm_pos (p : ℕ) (hp : p ∈ w.primesLE) : 0 < (1 - (p : ℝ)⁻¹)⁻¹ :=
    inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt)))
  have hprod_eq : ∏ p ∈ w.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ =
      Real.exp (∑ p ∈ w.primesLE, Real.log ((1 - (p : ℝ)⁻¹)⁻¹)) := by
    rw [Real.exp_sum]
    exact prod_congr rfl fun p hp => (Real.exp_log (hterm_pos p hp)).symm
  have hlog_step (p : ℕ) (hp : p ∈ w.primesLE) :
      Real.log ((1 - (p : ℝ)⁻¹)⁻¹) ≤ 1 / (p : ℝ) + (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
    have hpr := Nat.prime_of_mem_primesLE hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
    have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
    have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
    have hle := Real.log_le_sub_one_of_pos (hterm_pos p hp)
    have hid : (1 - (p : ℝ)⁻¹)⁻¹ - 1 = 1 / ((p : ℝ) - 1) := by
      field_simp [hp0.ne', hpm1.ne']
      ring
    linarith only [hle, hid]
  have htail : ∑ p ∈ w.primesLE, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) ≤ 1 := by
    have hsub : w.primesLE ⊆ Icc 2 w := fun p hp =>
      mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).two_le, Nat.le_of_mem_primesLE hp⟩
    have hnn (k : ℕ) (hk : k ∈ Icc 2 w) (_ : k ∉ w.primesLE) :
        0 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
      have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
      have hkm1 : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        linarith only [this]
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hkm1 (by linarith))
    have hle1 := sum_le_sum_of_subset_of_nonneg hsub hnn
    have hshift : ∑ k ∈ Icc 2 w, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
        ∑ j ∈ Ico 1 w, (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) := by
      apply sum_nbij' (fun k => k - 1) (fun j => j + 1)
      · intro k hk; have := mem_Icc.mp hk; exact mem_Ico.mpr ⟨by omega, by omega⟩
      · intro j hj; have := mem_Ico.mp hj; exact mem_Icc.mpr ⟨by omega, by omega⟩
      · intro k hk; have := (mem_Icc.mp hk).1; omega
      · intro j _; omega
      · intro k hk
        have hk1 : 1 ≤ k := by have := (mem_Icc.mp hk).1; omega
        rw [Nat.cast_sub hk1, Nat.cast_one, Nat.sub_add_cancel hk1]
    have htel : ∑ j ∈ Ico 1 w, (1 / (j : ℝ) - 1 / ((j + 1 : ℕ) : ℝ)) = 1 - 1 / (w : ℝ) := by
      have ht := Finset.sum_Ico_sub (fun j : ℕ => -(1 / (j : ℝ))) (by omega : 1 ≤ w)
      simpa [sub_eq_add_neg, add_comm] using ht
    rw [hshift, htel] at hle1
    linarith only [hle1, show (0 : ℝ) ≤ 1 / (w : ℝ) by positivity]
  have hsum_log : ∑ p ∈ w.primesLE, Real.log ((1 - (p : ℝ)⁻¹)⁻¹) ≤
      4 + Real.log (Real.log (w : ℝ)) - Real.log (Real.log 2) := by
    have h1 := sum_le_sum hlog_step
    rw [sum_add_distrib] at h1
    linarith only [h1, mertens_prime_inv_sum_le hw, htail]
  have hlogw_pos : 0 < Real.log (w : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < w by omega))
  have hlog2_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h]
  have hexp4 : Real.exp 4 ≤ 60 := by
    have he1 : Real.exp 1 ≤ 2.72 := by linarith only [Real.exp_one_lt_d9]
    have he4 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [he4]
    calc Real.exp 1 ^ 4 ≤ (2.72 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 4
      _ ≤ 60 := by norm_num
  rw [hprod_eq]
  calc
    Real.exp (∑ p ∈ w.primesLE, Real.log ((1 - (p : ℝ)⁻¹)⁻¹))
      ≤ Real.exp (4 + Real.log (Real.log (w : ℝ)) - Real.log (Real.log 2)) :=
        Real.exp_le_exp.mpr hsum_log
    _ = Real.exp 4 * Real.log (w : ℝ) / Real.log 2 := by
        rw [Real.exp_sub, Real.exp_add, Real.exp_log hlogw_pos,
          Real.exp_log (lt_of_lt_of_le (by norm_num) hlog2_half)]
    _ ≤ 60 * Real.log (w : ℝ) / (1 / 2) := by
        apply div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_right hexp4 hlogw_pos.le) (by norm_num) hlog2_half
    _ = 120 * Real.log (w : ℝ) := by ring

lemma totient_of_squarefree {d : ℕ} (hd : Squarefree d) :
    Nat.totient d = ∏ p ∈ d.primeFactors, (p - 1) := by
  have hne : d ≠ 0 := hd.ne_zero
  have h1 := Nat.totient_mul_prod_primeFactors d
  rw [Nat.prod_primeFactors_of_squarefree hd] at h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne) (by linarith only [h1])

lemma sum_inv_totient_divisors_of_squarefree {d : ℕ} (hd : Squarefree d) :
    ∑ a ∈ d.divisors, (1 : ℝ) / (Nat.totient a : ℝ) = (d : ℝ) / (Nat.totient d : ℝ) := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => exact absurd hd (by simp)
  | one => simp
  | prime_pow p k hp hk =>
    have hk1 : k = 1 := by
      by_contra hne
      have hk2 : 2 ≤ k := by omega
      have hsq : p * p ∣ p ^ k := by
        rw [← pow_two]
        exact pow_dvd_pow p hk2
      exact hp.ne_one (Nat.isUnit_iff.mp (hd p hsq))
    subst hk1
    rw [pow_one, hp.divisors, sum_pair hp.ne_one.symm, Nat.totient_one, Nat.totient_prime hp]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith only [hp1]
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    field_simp [hpm1]
    ring
  | coprime a b ha hb hcop iha ihb =>
    have hda : Squarefree a := hd.squarefree_of_dvd (dvd_mul_right a b)
    have hdb : Squarefree b := hd.squarefree_of_dvd (dvd_mul_left b a)
    have hmul_sum : ∑ x ∈ (a * b).divisors, (1 : ℝ) / (Nat.totient x : ℝ) =
        (∑ x ∈ a.divisors, (1 : ℝ) / (Nat.totient x : ℝ)) *
        (∑ y ∈ b.divisors, (1 : ℝ) / (Nat.totient y : ℝ)) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      symm
      apply Finset.sum_nbij' (fun p : ℕ × ℕ => p.1 * p.2)
        (fun n => (Nat.gcd n a, Nat.gcd n b))
      · intro ⟨x, y⟩ hxy
        obtain ⟨hx, hy⟩ := mem_product.mp hxy
        have hxd : x ∣ a := Nat.dvd_of_mem_divisors hx
        have hyd : y ∣ b := Nat.dvd_of_mem_divisors hy
        exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hxd hyd, Nat.mul_ne_zero (by omega) (by omega)⟩
      · intro n hn
        have hnd : n ∣ a * b := Nat.dvd_of_mem_divisors hn
        exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n a, by omega⟩,
          Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right n b, by omega⟩⟩
      · intro ⟨x, y⟩ hxy
        obtain ⟨hx, hy⟩ := mem_product.mp hxy
        have hxd : x ∣ a := Nat.dvd_of_mem_divisors hx
        have hyd : y ∣ b := Nat.dvd_of_mem_divisors hy
        have hga : Nat.gcd (x * y) a = x := by
          rw [(hcop.coprime_dvd_right hyd).symm.gcd_mul_right_cancel x, Nat.gcd_eq_left hxd]
        have hgb : Nat.gcd (x * y) b = y := by
          rw [mul_comm, (hcop.coprime_dvd_left hxd).gcd_mul_right_cancel y, Nat.gcd_eq_left hyd]
        exact Prod.ext hga hgb
      · intro n hn
        have hnd : n ∣ a * b := Nat.dvd_of_mem_divisors hn
        have hprod : Nat.gcd n (a * b) = Nat.gcd n a * Nat.gcd n b := hcop.gcd_mul n
        rw [Nat.gcd_eq_left hnd] at hprod
        exact hprod.symm
      · intro ⟨x, y⟩ hxy
        obtain ⟨hx, hy⟩ := mem_product.mp hxy
        have hxy_cop := (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx)).coprime_dvd_right
          (Nat.dvd_of_mem_divisors hy)
        rw [Nat.totient_mul hxy_cop, Nat.cast_mul]
        ring
    rw [hmul_sum, iha hda, ihb hdb, Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul]
    ring

lemma sum_geom_inv_prime_le {p : ℕ} (hp : Nat.Prime p) (z : ℕ) :
    ∑ k ∈ Icc 1 z, (1 : ℝ) / (p : ℝ) ^ k ≤ 1 / ((p : ℝ) - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := zero_lt_one.trans hp1
  have hpm1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr hp1
  have hgeom : (1 - (p : ℝ)⁻¹) * ∑ k ∈ Icc 1 z, ((p : ℝ)⁻¹) ^ k =
      (p : ℝ)⁻¹ - ((p : ℝ)⁻¹) ^ (z + 1) := by
    induction z with
    | zero => simp
    | succ z ih =>
      have hIcc : Icc 1 (z + 1) = insert (z + 1) (Icc 1 z) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp), mul_add, ih, pow_succ]
      ring
  have h1 : (1 - (p : ℝ)⁻¹) * ∑ k ∈ Icc 1 z, (1 : ℝ) / (p : ℝ) ^ k ≤ (p : ℝ)⁻¹ := by
    have hrew : ∑ k ∈ Icc 1 z, (1 : ℝ) / (p : ℝ) ^ k = ∑ k ∈ Icc 1 z, ((p : ℝ)⁻¹) ^ k :=
      sum_congr rfl fun k _ => by rw [one_div, inv_pow]
    rw [hrew, hgeom]
    linarith only [pow_nonneg (inv_nonneg.mpr hp0.le) (z + 1)]
  have hfac : 1 - (p : ℝ)⁻¹ = ((p : ℝ) - 1) / (p : ℝ) := by field_simp [hp0.ne']
  rw [hfac] at h1
  have hpos : 0 < ((p : ℝ) - 1) / (p : ℝ) := div_pos hpm1 hp0
  have h2 := (le_div_iff₀' hpos).mpr h1
  exact h2.trans_eq (by field_simp [hp0.ne', hpm1.ne'])

lemma smooth_inv_sum_le (w z : ℕ) :
    ∑ s ∈ (Icc 1 z).filter (fun s => s ∈ (w + 1).smoothNumbers), (1 : ℝ) / (s : ℝ) ≤
      ∏ p ∈ w.primesLE, (1 - (p : ℝ)⁻¹)⁻¹ := by
  let Ssmooth := (Icc 1 z).filter (fun s => s ∈ (w + 1).smoothNumbers)
  let f : ℕ →* ℝ := {
    toFun := fun k => (k : ℝ)⁻¹
    map_one' := by simp
    map_mul' := fun _ _ => by simp [mul_comm] }
  have hp (p : ℕ) (hp : Nat.Prime p) : ‖f p‖ < 1 := by
    change ‖(p : ℝ)⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  obtain ⟨_, hsum⟩ :=
    EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := f) (fun {p} => hp p) (w + 1)
  let emb : ↥Ssmooth ↪ (w + 1).smoothNumbers :=
    ⟨fun a => ⟨a.val, (mem_filter.mp a.property).2⟩,
     fun a b h => Subtype.ext (congrArg (fun m : (w + 1).smoothNumbers => m.val) h)⟩
  have h := sum_le_hasSum (Ssmooth.attach.map emb)
    (fun (m : (w + 1).smoothNumbers) _ => inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (m : ℕ))) hsum
  rw [sum_map] at h
  have hrew : ∑ k ∈ Ssmooth.attach, ((k.val : ℝ)⁻¹) = ∑ s ∈ Ssmooth, (1 : ℝ) / (s : ℝ) := by
    simpa only [one_div] using sum_attach Ssmooth (fun k : ℕ => (k : ℝ)⁻¹)
  have hprimes : (w + 1).primesBelow = w.primesLE := by
    ext p
    simp only [Nat.mem_primesBelow, Nat.mem_primesLE, Nat.lt_succ_iff]
  rw [← hrew, ← hprimes]
  exact h

lemma rough_fiber_inv_sum_le (z : ℕ) {e : ℕ} (heSqf : Squarefree e)
    (fib : Finset ℕ) (hfib_Icc : ∀ r ∈ fib, r ∈ Icc 1 z)
    (hfib_pf : ∀ r ∈ fib, r.primeFactors = e.primeFactors) :
    ∑ r ∈ fib, (1 : ℝ) / (r : ℝ) ≤ (1 : ℝ) / (Nat.totient e : ℝ) := by
  let box := Fintype.piFinset (fun _ : ↥e.primeFactors => Icc 1 z)
  let toExp : ℕ → (↥e.primeFactors → ℕ) := fun r p => r.factorization p.val
  have hinj : Set.InjOn toExp (fib : Set ℕ) := by
    intro r₁ hr₁ r₂ hr₂ hEq
    have hr₁' : r₁ ∈ fib := mem_coe.mp hr₁
    have hr₂' : r₂ ∈ fib := mem_coe.mp hr₂
    have hr₁0 : r₁ ≠ 0 := by have := (mem_Icc.mp (hfib_Icc r₁ hr₁')).1; omega
    have hr₂0 : r₂ ≠ 0 := by have := (mem_Icc.mp (hfib_Icc r₂ hr₂')).1; omega
    apply Nat.eq_of_factorization_eq hr₁0 hr₂0
    intro p
    by_cases hp : p ∈ e.primeFactors
    · exact congrFun hEq ⟨p, hp⟩
    · have hp1 : p ∉ r₁.factorization.support := by
        rw [Nat.support_factorization, hfib_pf r₁ hr₁']; exact hp
      have hp2 : p ∉ r₂.factorization.support := by
        rw [Nat.support_factorization, hfib_pf r₂ hr₂']; exact hp
      rw [Finsupp.notMem_support_iff.mp hp1, Finsupp.notMem_support_iff.mp hp2]
  have hmaps : fib.image toExp ⊆ box := by
    intro g hg
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hg
    rw [Fintype.mem_piFinset]
    intro p
    have hpr : p.val ∈ r.primeFactors := (hfib_pf r hr).symm ▸ p.property
    have hr_pos : 0 < r := (mem_Icc.mp (hfib_Icc r hr)).1
    have hr_le : r ≤ z := (mem_Icc.mp (hfib_Icc r hr)).2
    have hk1 : 1 ≤ r.factorization p.val :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization r ▸ hpr))
    have hpow_le : p.val ^ r.factorization p.val ≤ r :=
      Nat.le_of_dvd hr_pos (Nat.ordProj_dvd r p.val)
    have h2_le : 2 ^ r.factorization p.val ≤ r :=
      (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors p.property).two_le _).trans hpow_le
    have hk_le : r.factorization p.val ≤ z :=
      (Nat.lt_two_pow_self.le).trans (h2_le.trans hr_le)
    exact mem_Icc.mpr ⟨hk1, hk_le⟩
  have hval_eq {r : ℕ} (hr : r ∈ fib) :
      (1 : ℝ) / (r : ℝ) = ∏ p : ↥e.primeFactors, (1 : ℝ) / (p.val : ℝ) ^ (toExp r p) := by
    have hr0 : r ≠ 0 := by have := (mem_Icc.mp (hfib_Icc r hr)).1; omega
    have hfac := Nat.prod_factorization_pow_eq_self hr0
    rw [Finsupp.prod, Nat.support_factorization, hfib_pf r hr] at hfac
    conv_lhs => rw [← hfac]
    rw [Nat.cast_prod, ← Finset.prod_attach e.primeFactors, one_div, ← Finset.prod_inv_distrib]
    apply prod_congr rfl
    intro p _
    simp [toExp, one_div]
  have hbox_sum : ∑ g ∈ box, ∏ p : ↥e.primeFactors, (1 : ℝ) / (p.val : ℝ) ^ (g p) =
      ∏ p : ↥e.primeFactors, ∑ k ∈ Icc 1 z, (1 : ℝ) / (p.val : ℝ) ^ k :=
    Finset.sum_prod_piFinset (Icc 1 z) (fun (p : ↥e.primeFactors) (k : ℕ) => (1 : ℝ) / (p.val : ℝ) ^ k)
  calc
    ∑ r ∈ fib, (1 : ℝ) / (r : ℝ)
      = ∑ r ∈ fib, ∏ p : ↥e.primeFactors, (1 : ℝ) / (p.val : ℝ) ^ (toExp r p) :=
        sum_congr rfl fun r hr => hval_eq hr
    _ = ∑ g ∈ fib.image toExp,
          ∏ p : ↥e.primeFactors, (1 : ℝ) / (p.val : ℝ) ^ (g p) :=
        (sum_image (f := fun g => ∏ p : ↥e.primeFactors, (1 : ℝ) / (p.val : ℝ) ^ (g p)) hinj).symm
    _ ≤ ∑ g ∈ box, ∏ p : ↥e.primeFactors, (1 : ℝ) / (p.val : ℝ) ^ (g p) :=
        sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => prod_nonneg fun _ _ => by positivity)
    _ = ∏ p : ↥e.primeFactors, ∑ k ∈ Icc 1 z, (1 : ℝ) / (p.val : ℝ) ^ k := hbox_sum
    _ ≤ ∏ p : ↥e.primeFactors, (1 : ℝ) / ((p.val : ℝ) - 1) := by
        gcongr with p _
        exact sum_geom_inv_prime_le (Nat.prime_of_mem_primeFactors p.property) z
    _ = (1 : ℝ) / (Nat.totient e : ℝ) := by
        rw [totient_of_squarefree heSqf, Nat.cast_prod, ← Finset.prod_attach e.primeFactors,
          one_div, ← Finset.prod_inv_distrib]
        apply prod_congr rfl
        intro p _
        have hp1 := (Nat.prime_of_mem_primeFactors p.property).one_le
        rw [Nat.cast_sub hp1, Nat.cast_one, one_div]

lemma rough_inv_sum_le_J (w z : ℕ) :
    let P := z.primesLE \ w.primesLE
    let Dset := (Icc 1 z).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, p ∈ P)
    let Rrough := (Icc 1 z).filter (fun r => ∀ p ∈ r.primeFactors, p ∈ P)
    ∑ r ∈ Rrough, (1 : ℝ) / (r : ℝ) ≤ ∑ e ∈ Dset, (1 : ℝ) / (Nat.totient e : ℝ) := by
  intro P Dset Rrough
  let rad (r : ℕ) : ℕ := ∏ p ∈ r.primeFactors, p
  have hrad_mem (r : ℕ) (hr : r ∈ Rrough) : rad r ∈ Dset := by
    obtain ⟨hrIcc, hrP⟩ := mem_filter.mp hr
    have hr1 := (mem_Icc.mp hrIcc).1
    have hrz := (mem_Icc.mp hrIcc).2
    have hrad_dvd : rad r ∣ r := Nat.prod_primeFactors_dvd r
    have hrad_pos : 0 < rad r := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
    have hrad_sqf : Squarefree (rad r) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      have hpd : p ∣ rad r := dvd_trans (dvd_mul_left p p) hpp
      have hp_mem : p ∈ r.primeFactors := by
        obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hpd
        rwa [(Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp hpq]
      have hsplit : rad r = p * ∏ q ∈ r.primeFactors.erase p, q := by
        dsimp [rad]; exact (mul_prod_erase _ _ hp_mem).symm
      rw [hsplit] at hpp
      have hpd2 : p ∣ ∏ q ∈ r.primeFactors.erase p, q :=
        (mul_dvd_mul_iff_left hp.ne_zero).mp hpp
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hpd2
      have heq := (Nat.prime_dvd_prime_iff_eq hp
        (Nat.prime_of_mem_primeFactors (mem_erase.mp hq).2)).mp hpq
      exact (mem_erase.mp hq).1 heq.symm
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hrad_pos, (Nat.le_of_dvd hr1 hrad_dvd).trans hrz⟩,
      hrad_sqf, ?_⟩
    intro p hp
    have hpd : p ∣ rad r := Nat.dvd_of_mem_primeFactors hp
    exact hrP p (Nat.prime_of_mem_primeFactors hp |>.mem_primeFactors (hpd.trans hrad_dvd) (by omega))
  rw [← sum_fiberwise_of_maps_to hrad_mem]
  apply sum_le_sum
  intro e he
  obtain ⟨_, heSqf, _⟩ := mem_filter.mp he
  apply rough_fiber_inv_sum_le z heSqf
  · intro r hr; exact (mem_filter.mp (mem_filter.mp hr).1).1
  · intro r hr
    have hr_rad : rad r = e := (mem_filter.mp hr).2
    ext p
    simp only [Nat.mem_primeFactors, ne_eq]
    constructor
    · rintro ⟨hp, hpr, hr0⟩
      have hpm : p ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpr, hr0⟩
      have hpe : p ∣ e := hr_rad ▸ dvd_prod_of_mem _ hpm
      exact ⟨hp, hpe, heSqf.ne_zero⟩
    · rintro ⟨hp, hpe, _⟩
      rw [← hr_rad] at hpe
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hpe
      have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hq)).mp hpq
      exact Nat.mem_primeFactors.mp (heq ▸ hq)

lemma selberg_J_lower_bound (w z : ℕ) :
    let P := z.primesLE \ w.primesLE
    let Dset := (Icc 1 z).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, p ∈ P)
    let J : ℝ := ∑ e ∈ Dset, (1 : ℝ) / (Nat.totient e : ℝ)
    Real.log (z + 1 : ℕ) ≤ (∏ p ∈ w.primesLE, (1 - (p : ℝ)⁻¹)⁻¹) * J := by
  intro P Dset J
  let Ssmooth := (Icc 1 z).filter (fun s => s ∈ (w + 1).smoothNumbers)
  let Rrough := (Icc 1 z).filter (fun r => ∀ p ∈ r.primeFactors, p ∈ P)
  have hsmooth_sum := smooth_inv_sum_le w z
  have hrough_sum : ∑ r ∈ Rrough, (1 : ℝ) / (r : ℝ) ≤ J := rough_inv_sum_le_J w z
  have hharm : ∑ n ∈ Icc 1 z, (1 : ℝ) / (n : ℝ) ≤
      (∑ s ∈ Ssmooth, (1 : ℝ) / (s : ℝ)) * (∑ r ∈ Rrough, (1 : ℝ) / (r : ℝ)) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    let split (n : ℕ) : ℕ × ℕ :=
      (∏ p ∈ n.primeFactors.filter (· ≤ w), p ^ (n.factorization p),
       ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ w), p ^ (n.factorization p))
    have hsplit_mul (n : ℕ) (hn : n ∈ Icc 1 z) : (split n).1 * (split n).2 = n := by
      have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
      dsimp only [split]
      rw [Finset.prod_filter_mul_prod_filter_not]
      simpa only [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hn0
    have hinj : Set.InjOn split (Icc 1 z : Set ℕ) := by
      intro a ha b hb h
      rw [← hsplit_mul a (mem_coe.mp ha), ← hsplit_mul b (mem_coe.mp hb), h]
    have hmaps : (Icc 1 z).image split ⊆ Ssmooth ×ˢ Rrough := by
      intro pair hp
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
      have hn1 := (mem_Icc.mp hn).1
      have hnz := (mem_Icc.mp hn).2
      have hmul := hsplit_mul n hn
      have hs_pos : 0 < (split n).1 := Finset.prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
      have hr_pos : 0 < (split n).2 := Finset.prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
      have hs_le : (split n).1 ≤ z := (Nat.le_of_dvd hn1 ⟨(split n).2, hmul.symm⟩).trans hnz
      have hr_le : (split n).2 ≤ z :=
        (Nat.le_of_dvd hn1 ⟨(split n).1, by linarith only [hmul, mul_comm (split n).1 (split n).2]⟩).trans hnz
      rw [mem_product]
      refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hs_pos, hs_le⟩, ?_⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨hr_pos, hr_le⟩, ?_⟩⟩
      · rw [Nat.mem_smoothNumbers']
        intro p hp hpd
        dsimp only [split] at hpd
        obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hpd
        have hqp : p ∣ q := hp.dvd_of_dvd_pow hpq
        have heq := (Nat.prime_dvd_prime_iff_eq hp
          (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mp hqp
        have hqw : q ≤ w := (mem_filter.mp hq).2
        omega
      · intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpd := Nat.dvd_of_mem_primeFactors hp
        dsimp only [split] at hpd
        obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hpr hpd
        have heq := (Nat.prime_dvd_prime_iff_eq hpr
          (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mp (hpr.dvd_of_dvd_pow hpq)
        have hqgt : ¬ q ≤ w := (mem_filter.mp hq).2
        have hple : p ≤ z := (Nat.le_of_dvd hr_pos hpd).trans hr_le
        refine mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hple, hpr⟩, ?_⟩
        intro hmem
        have := Nat.le_of_mem_primesLE hmem
        omega
    let pairVal : ℕ × ℕ → ℝ := fun pair => ((1 : ℝ) / (pair.1 : ℝ)) * ((1 : ℝ) / (pair.2 : ℝ))
    calc
      ∑ n ∈ Icc 1 z, (1 : ℝ) / (n : ℝ)
        = ∑ n ∈ Icc 1 z, pairVal (split n) := by
          apply sum_congr rfl
          intro n hn
          dsimp only [pairVal]
          conv_lhs => rw [← hsplit_mul n hn]
          rw [Nat.cast_mul]
          ring
      _ = ∑ pair ∈ (Icc 1 z).image split, pairVal pair := (sum_image (f := pairVal) hinj).symm
      _ ≤ ∑ pair ∈ Ssmooth ×ˢ Rrough, pairVal pair :=
          sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by dsimp only [pairVal]; positivity)
  have hlog : Real.log (z + 1 : ℕ) ≤ ∑ n ∈ Icc 1 z, (1 : ℝ) / (n : ℝ) := by
    have h := log_add_one_le_harmonic z
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
    simpa only [Rat.cast_inv, Rat.cast_natCast, one_div] using h
  exact hlog.trans (hharm.trans (mul_le_mul hsmooth_sum hrough_sum
    (sum_nonneg fun _ _ => by positivity)
    (prod_nonneg fun p hp => inv_nonneg.mpr (sub_nonneg.mpr (inv_le_one_of_one_le₀
      (by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le))))))

lemma sum_moebius_divisors_real (m : ℕ) :
    ∑ k ∈ m.divisors, ((μ k : ℤ) : ℝ) = if m = 1 then 1 else 0 := by
  have h1 : ((μ * ζ : ArithmeticFunction ℤ) m) = (1 : ArithmeticFunction ℤ) m := by
    rw [moebius_mul_coe_zeta]
  rw [ArithmeticFunction.coe_mul_zeta_apply] at h1
  have h2 : ((∑ k ∈ m.divisors, μ k : ℤ) : ℝ) = (((1 : ArithmeticFunction ℤ) m : ℤ) : ℝ) := by
    exact_mod_cast h1
  rw [Int.cast_sum] at h2
  rw [h2]
  simp only [ArithmeticFunction.one_apply]
  split_ifs <;> simp

lemma selberg_window_upper_bound {w z N : ℕ} (hw : 2 ≤ w) (hwz : w ≤ z) :
    let P := z.primesLE \ w.primesLE
    (((Icc 1 N).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) ≤
      120 * (N : ℝ) * (Real.log (w : ℝ) / Real.log (z + 1 : ℕ)) + (z : ℝ) ^ 2 := by
  intro P
  let Dset := (Icc 1 z).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, p ∈ P)
  have h1_mem : 1 ∈ Dset := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, by omega⟩, squarefree_one, by simp⟩
  have hD_closed : ∀ d ∈ Dset, ∀ e : ℕ, e ∣ d → e ∈ Dset := by
    intro d hd e hed
    obtain ⟨hdIcc, hdSqf, hdP⟩ := mem_filter.mp hd
    have hd1 := (mem_Icc.mp hdIcc).1
    have hdz := (mem_Icc.mp hdIcc).2
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hed hd1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨he_pos, (Nat.le_of_dvd hd1 hed).trans hdz⟩,
      hdSqf.squarefree_of_dvd hed, ?_⟩
    intro p hp
    exact hdP p (Nat.prime_of_mem_primeFactors hp |>.mem_primeFactors
      ((Nat.dvd_of_mem_primeFactors hp).trans hed) (by omega))
  let J : ℝ := ∑ e ∈ Dset, (1 : ℝ) / (Nat.totient e : ℝ)
  have hJ_pos : 0 < J := by
    have h1_le : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤ J :=
      single_le_sum (f := fun e => (1 : ℝ) / (Nat.totient e : ℝ))
        (fun _ _ => by positivity) h1_mem
    simp only [Nat.totient_one, Nat.cast_one, div_one] at h1_le
    linarith only [h1_le]
  let lam : ℕ → ℝ := fun d =>
    ((d : ℝ) * ((μ d : ℤ) : ℝ) / J) * ∑ e ∈ Dset.filter (fun e => d ∣ e), (1 : ℝ) / (Nat.totient e : ℝ)
  have hlam1 : lam 1 = 1 := by
    have hfilt : Dset.filter (fun e => 1 ∣ e) = Dset :=
      filter_true_of_mem fun e _ => one_dvd e
    simp only [lam, Nat.cast_one, moebius_apply_one, Int.cast_one, mul_one, hfilt]
    exact one_div J ▸ inv_mul_cancel₀ hJ_pos.ne'
  have hlam_abs (d : ℕ) (hd : d ∈ Dset) : |lam d| ≤ 1 := by
    obtain ⟨hdIcc, hdSqf, hdP⟩ := mem_filter.mp hd
    have hd1 : 0 < d := (mem_Icc.mp hdIcc).1
    have hmu : |((μ d : ℤ) : ℝ)| = 1 := by
      have : |μ d| = 1 := by
        rw [moebius_apply_of_squarefree hdSqf, abs_pow, abs_neg, abs_one, one_pow]
      exact_mod_cast this
    have hsum_nn : 0 ≤ ∑ e ∈ Dset.filter (fun e => d ∣ e), (1 : ℝ) / (Nat.totient e : ℝ) :=
      sum_nonneg fun _ _ => by positivity
    rw [show |lam d| = ((d : ℝ) / J) * ∑ e ∈ Dset.filter (fun e => d ∣ e), (1 : ℝ) / (Nat.totient e : ℝ) by
      dsimp only [lam]
      rw [abs_mul, abs_div, abs_mul, abs_of_pos (Nat.cast_pos.mpr hd1), hmu, mul_one,
        abs_of_pos hJ_pos, abs_of_nonneg hsum_nn]]
    rw [div_mul_eq_mul_div, div_le_one hJ_pos]
    let Mset := Dset.filter (fun m => Nat.Coprime d m ∧ d * m ≤ z)
    have hreindex : ∑ e ∈ Dset.filter (fun e => d ∣ e), (1 : ℝ) / (Nat.totient e : ℝ) =
        (1 / (Nat.totient d : ℝ)) * ∑ m ∈ Mset, (1 : ℝ) / (Nat.totient m : ℝ) := by
      rw [Finset.mul_sum]
      apply sum_nbij' (fun e => e / d) (fun m => d * m)
      · intro e he
        obtain ⟨heD, hde⟩ := mem_filter.mp he
        obtain ⟨heIcc, heSqf, _⟩ := mem_filter.mp heD
        have hmD : e / d ∈ Dset := hD_closed e heD (e / d) (Nat.div_dvd_of_dvd hde)
        have hdm : d * (e / d) = e := Nat.mul_div_cancel' hde
        have hcop : Nat.Coprime d (e / d) :=
          coprime_of_mul_squarefree (hdm.symm ▸ heSqf)
        exact mem_filter.mpr ⟨hmD, hcop, hdm.le.trans (mem_Icc.mp heIcc).2⟩
      · intro m hm
        obtain ⟨hmD, hcop, hdmz⟩ := mem_filter.mp hm
        obtain ⟨hmIcc, hmSqf, hmP⟩ := mem_filter.mp hmD
        have hm1 : 0 < m := (mem_Icc.mp hmIcc).1
        have hsqf : Squarefree (d * m) := (Nat.squarefree_mul hcop).mpr ⟨hdSqf, hmSqf⟩
        have hpf : ∀ p ∈ (d * m).primeFactors, p ∈ P := by
          intro p hp
          rw [Nat.primeFactors_mul hd1.ne' hm1.ne', mem_union] at hp
          exact hp.elim (hdP p) (hmP p)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd1 hm1, hdmz⟩, hsqf, hpf⟩,
          dvd_mul_right d m⟩
      · intro e he; exact Nat.mul_div_cancel' (mem_filter.mp he).2
      · intro m _; exact Nat.mul_div_cancel_left m hd1
      · intro e he
        obtain ⟨heD, hde⟩ := mem_filter.mp he
        obtain ⟨_, heSqf, _⟩ := mem_filter.mp heD
        have hdm : d * (e / d) = e := Nat.mul_div_cancel' hde
        have hcop : Nat.Coprime d (e / d) := coprime_of_mul_squarefree (hdm.symm ▸ heSqf)
        conv_lhs => rw [← hdm]
        rw [Nat.totient_mul hcop, Nat.cast_mul]
        ring
    rw [hreindex, ← mul_assoc, mul_one_div, ← sum_inv_totient_divisors_of_squarefree hdSqf,
      Finset.sum_mul_sum, ← Finset.sum_product']
    let mulPair : ℕ × ℕ → ℕ := fun p => p.1 * p.2
    have hinj : Set.InjOn mulPair (d.divisors ×ˢ Mset : Finset (ℕ × ℕ)) := by
      intro ⟨a₁, m₁⟩ h₁ ⟨a₂, m₂⟩ h₂ hEq
      obtain ⟨ha₁, hm₁⟩ := mem_product.mp (mem_coe.mp h₁)
      obtain ⟨ha₂, hm₂⟩ := mem_product.mp (mem_coe.mp h₂)
      have hd₁ : a₁ ∣ d := Nat.dvd_of_mem_divisors ha₁
      have hd₂ : a₂ ∣ d := Nat.dvd_of_mem_divisors ha₂
      have hc₁ : Nat.Coprime d m₁ := (mem_filter.mp hm₁).2.1
      have hc₂ : Nat.Coprime d m₂ := (mem_filter.mp hm₂).2.1
      have hg₁ : Nat.gcd (a₁ * m₁) d = a₁ := by
        rw [hc₁.symm.gcd_mul_right_cancel a₁, Nat.gcd_eq_left hd₁]
      have hg₂ : Nat.gcd (a₂ * m₂) d = a₂ := by
        rw [hc₂.symm.gcd_mul_right_cancel a₂, Nat.gcd_eq_left hd₂]
      have ha_eq : a₁ = a₂ := by rw [← hg₁, show a₁ * m₁ = a₂ * m₂ from hEq, hg₂]
      have ha1_pos : 0 < a₁ := Nat.pos_of_mem_divisors ha₁
      have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left ha1_pos (ha_eq ▸ hEq)
      exact Prod.ext ha_eq hm_eq
    have hmaps : (d.divisors ×ˢ Mset).image mulPair ⊆ Dset := by
      intro u hu
      obtain ⟨⟨a, m⟩, ham, rfl⟩ := mem_image.mp hu
      obtain ⟨ha, hm⟩ := mem_product.mp ham
      obtain ⟨hmD, hcop, hdmz⟩ := mem_filter.mp hm
      obtain ⟨hmIcc, hmSqf, hmP⟩ := mem_filter.mp hmD
      have ha_dvd : a ∣ d := Nat.dvd_of_mem_divisors ha
      have haD : a ∈ Dset := hD_closed d hd a ha_dvd
      have ha_pos : 0 < a := Nat.pos_of_mem_divisors ha
      have hm_pos : 0 < m := (mem_Icc.mp hmIcc).1
      have ham_cop : Nat.Coprime a m := hcop.coprime_dvd_left ha_dvd
      have ham_le : a * m ≤ z := (Nat.mul_le_mul_right m (Nat.le_of_dvd hd1 ha_dvd)).trans hdmz
      have ham_sqf : Squarefree (a * m) :=
        (Nat.squarefree_mul ham_cop).mpr ⟨(mem_filter.mp haD).2.1, hmSqf⟩
      have ham_pf : ∀ p ∈ (a * m).primeFactors, p ∈ P := by
        intro p hp
        rw [Nat.primeFactors_mul ha_pos.ne' hm_pos.ne', mem_union] at hp
        exact hp.elim ((mem_filter.mp haD).2.2 p) (hmP p)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ha_pos hm_pos, ham_le⟩, ham_sqf, ham_pf⟩
    calc
      ∑ x ∈ d.divisors ×ˢ Mset, (1 : ℝ) / (Nat.totient x.1 : ℝ) * ((1 : ℝ) / (Nat.totient x.2 : ℝ))
        = ∑ x ∈ d.divisors ×ˢ Mset, (1 : ℝ) / (Nat.totient (mulPair x) : ℝ) := by
          apply sum_congr rfl
          intro ⟨a, m⟩ ham
          obtain ⟨ha, hm⟩ := mem_product.mp ham
          have ham_cop := (mem_filter.mp hm).2.1.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)
          dsimp only [mulPair]
          rw [Nat.totient_mul ham_cop, Nat.cast_mul]
          ring
      _ = ∑ u ∈ (d.divisors ×ˢ Mset).image mulPair,
            (1 : ℝ) / (Nat.totient u : ℝ) :=
          (sum_image (f := fun u => (1 : ℝ) / (Nat.totient u : ℝ)) hinj).symm
      _ ≤ J := sum_le_sum_of_subset_of_nonneg hmaps (fun _ _ _ => by positivity)
  have hz_eval (a : ℕ) (ha : a ∈ Dset) :
      ∑ d ∈ Dset.filter (fun d => a ∣ d), lam d / (d : ℝ) =
        ((μ a : ℤ) : ℝ) / (J * (Nat.totient a : ℝ)) := by
    have hstep1 : ∑ d ∈ Dset.filter (fun d => a ∣ d), lam d / (d : ℝ) =
        (1 / J) * ∑ d ∈ Dset.filter (fun d => a ∣ d),
          ((μ d : ℤ) : ℝ) * ∑ e ∈ Dset.filter (fun e => d ∣ e), (1 : ℝ) / (Nat.totient e : ℝ) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro d hd
      have hd1 : (0 : ℝ) < d := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
      dsimp only [lam]
      field_simp [hd1.ne', hJ_pos.ne']
    rw [hstep1]
    have hswap : ∑ d ∈ Dset.filter (fun d => a ∣ d),
        ((μ d : ℤ) : ℝ) * ∑ e ∈ Dset.filter (fun e => d ∣ e), (1 : ℝ) / (Nat.totient e : ℝ) =
        ∑ e ∈ Dset.filter (fun e => a ∣ e),
          ((1 : ℝ) / (Nat.totient e : ℝ)) * ∑ d ∈ Dset.filter (fun d => a ∣ d ∧ d ∣ e), ((μ d : ℤ) : ℝ) := by
      have hL : ∑ d ∈ Dset.filter (fun d => a ∣ d),
          ((μ d : ℤ) : ℝ) * ∑ e ∈ Dset.filter (fun e => d ∣ e), (1 : ℝ) / (Nat.totient e : ℝ) =
          ∑ d ∈ Dset, ∑ e ∈ Dset,
            if a ∣ d ∧ d ∣ e then ((μ d : ℤ) : ℝ) * ((1 : ℝ) / (Nat.totient e : ℝ)) else 0 := by
        rw [Finset.sum_filter]
        apply sum_congr rfl; intro d _
        by_cases had : a ∣ d
        · simp only [had, true_and, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
          apply sum_congr rfl; intro e _
          split_ifs <;> simp
        · simp only [had, false_and, ↓reduceIte, sum_const_zero]
      have hR : ∑ e ∈ Dset.filter (fun e => a ∣ e),
          ((1 : ℝ) / (Nat.totient e : ℝ)) * ∑ d ∈ Dset.filter (fun d => a ∣ d ∧ d ∣ e), ((μ d : ℤ) : ℝ) =
          ∑ e ∈ Dset, ∑ d ∈ Dset,
            if a ∣ d ∧ d ∣ e then ((μ d : ℤ) : ℝ) * ((1 : ℝ) / (Nat.totient e : ℝ)) else 0 := by
        rw [Finset.sum_filter]
        apply sum_congr rfl; intro e _
        by_cases hae : a ∣ e
        · simp only [hae, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
          apply sum_congr rfl; intro d _
          split_ifs <;> simp [mul_comm]
        · simp only [hae, ↓reduceIte]
          symm
          apply sum_eq_zero; intro d _
          split_ifs with h
          · exact absurd (h.1.trans h.2) hae
          · rfl
      rw [hL, hR, Finset.sum_comm]
    rw [hswap]
    have hinner (e : ℕ) (he : e ∈ Dset.filter (fun e => a ∣ e)) :
        ∑ d ∈ Dset.filter (fun d => a ∣ d ∧ d ∣ e), ((μ d : ℤ) : ℝ) =
          if e = a then ((μ a : ℤ) : ℝ) else 0 := by
      obtain ⟨heD, hae⟩ := mem_filter.mp he
      obtain ⟨heIcc, heSqf, _⟩ := mem_filter.mp heD
      have ha1 : 0 < a := (mem_Icc.mp (mem_filter.mp ha).1).1
      have hre : ∑ d ∈ Dset.filter (fun d => a ∣ d ∧ d ∣ e), ((μ d : ℤ) : ℝ) =
          ((μ a : ℤ) : ℝ) * ∑ k ∈ (e / a).divisors, ((μ k : ℤ) : ℝ) := by
        rw [Finset.mul_sum]
        apply sum_nbij' (fun d => d / a) (fun k => a * k)
        · intro d hd
          obtain ⟨_, had, hde⟩ := mem_filter.mp hd
          have he_pos : 0 < e := (mem_Icc.mp heIcc).1
          have hea_ne : e / a ≠ 0 := (Nat.div_pos (Nat.le_of_dvd he_pos hae) ha1).ne'
          refine Nat.mem_divisors.mpr ⟨?_, hea_ne⟩
          exact (Nat.dvd_div_iff_mul_dvd hae).mpr (by rw [Nat.mul_div_cancel' had]; exact hde)
        · intro k hk
          have hkd : k ∣ e / a := Nat.dvd_of_mem_divisors hk
          have hak_dvd : a * k ∣ e := by
            have := Nat.mul_dvd_mul_left a hkd
            rwa [Nat.mul_div_cancel' hae] at this
          exact mem_filter.mpr ⟨hD_closed e heD (a * k) hak_dvd, dvd_mul_right a k, hak_dvd⟩
        · intro d hd; exact Nat.mul_div_cancel' (mem_filter.mp hd).2.1
        · intro k _; exact Nat.mul_div_cancel_left k ha1
        · intro d hd
          obtain ⟨_, had, hde⟩ := mem_filter.mp hd
          have hcop_ae : Nat.Coprime a (e / a) :=
            coprime_of_mul_squarefree ((Nat.mul_div_cancel' hae).symm ▸ heSqf)
          have hkd : d / a ∣ e / a :=
            (Nat.dvd_div_iff_mul_dvd hae).mpr (by rw [Nat.mul_div_cancel' had]; exact hde)
          have hcop : Nat.Coprime a (d / a) := hcop_ae.coprime_dvd_right hkd
          conv_lhs => rw [← Nat.mul_div_cancel' had]
          rw [isMultiplicative_moebius.map_mul_of_coprime hcop, Int.cast_mul]
      rw [hre, sum_moebius_divisors_real]
      have he_eq_iff : e / a = 1 ↔ e = a := by
        constructor
        · intro h; have := Nat.mul_div_cancel' hae; rw [h, mul_one] at this; exact this.symm
        · intro h; subst h; exact Nat.div_self ha1
      simp only [he_eq_iff]
      split_ifs <;> simp
    have hsum_collapse : ∑ e ∈ Dset.filter (fun e => a ∣ e),
        ((1 : ℝ) / (Nat.totient e : ℝ)) *
          ∑ d ∈ Dset.filter (fun d => a ∣ d ∧ d ∣ e), ((μ d : ℤ) : ℝ) =
        ((1 : ℝ) / (Nat.totient a : ℝ)) * ((μ a : ℤ) : ℝ) := by
      have ha_mem : a ∈ Dset.filter (fun e => a ∣ e) := mem_filter.mpr ⟨ha, dvd_rfl⟩
      rw [Finset.sum_eq_single a]
      · rw [hinner a ha_mem, ite_eq_left rfl]
      · intro e he hne; rw [hinner e he, ite_eq_right hne, mul_zero]
      · intro h; exact absurd ha_mem h
    rw [hsum_collapse]
    ring
  have hquad : ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) = 1 / J := by
    have hlcm (d₁ d₂ : ℕ) (h₁ : d₁ ∈ Dset) (h₂ : d₂ ∈ Dset) :
        (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) =
          (1 / ((d₁ : ℝ) * (d₂ : ℝ))) * ∑ a ∈ Dset.filter (fun a => a ∣ d₁ ∧ a ∣ d₂), (Nat.totient a : ℝ) := by
      have h1 : 0 < d₁ := (mem_Icc.mp (mem_filter.mp h₁).1).1
      have h2 : 0 < d₂ := (mem_Icc.mp (mem_filter.mp h₂).1).1
      have hfilt : Dset.filter (fun a => a ∣ d₁ ∧ a ∣ d₂) = (Nat.gcd d₁ d₂).divisors := by
        ext a
        simp only [mem_filter, Nat.mem_divisors, ne_eq, Nat.gcd_eq_zero_iff, not_and]
        constructor
        · rintro ⟨_, ha₁, ha₂⟩; exact ⟨Nat.dvd_gcd ha₁ ha₂, fun h => absurd h h1.ne'⟩
        · rintro ⟨hag, _⟩
          have ha₁ := hag.trans (Nat.gcd_dvd_left d₁ d₂)
          have ha₂ := hag.trans (Nat.gcd_dvd_right d₁ d₂)
          exact ⟨hD_closed d₁ h₁ a ha₁, ha₁, ha₂⟩
      rw [hfilt, ← Nat.cast_sum, Nat.sum_totient]
      have hprod := Nat.gcd_mul_lcm d₁ d₂
      have hprodR : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
        exact_mod_cast hprod
      have hlcm_pos : (0 : ℝ) < Nat.lcm d₁ d₂ := Nat.cast_pos.mpr (Nat.lcm_pos h1 h2)
      have hd12 : (0 : ℝ) < (d₁ : ℝ) * (d₂ : ℝ) := by positivity
      field_simp [hlcm_pos.ne', hd12.ne']
      linarith only [hprodR]
    calc
      ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
        = ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset, ∑ a ∈ Dset,
            if a ∣ d₁ ∧ a ∣ d₂ then (Nat.totient a : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0 := by
          apply sum_congr rfl; intro d₁ h₁
          apply sum_congr rfl; intro d₂ h₂
          rw [div_eq_mul_inv, ← one_div, hlcm d₁ d₂ h₁ h₂, ← Finset.sum_filter,
            Finset.mul_sum, Finset.mul_sum]
          apply sum_congr rfl; intro a _
          ring
      _ = ∑ a ∈ Dset, (Nat.totient a : ℝ) *
            (∑ d ∈ Dset.filter (fun d => a ∣ d), lam d / (d : ℝ)) ^ 2 := by
          rw [Finset.sum_comm]
          conv_lhs => enter [2, d₂]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply sum_congr rfl; intro a _
          rw [Finset.sum_comm, sq, Finset.sum_mul_sum, Finset.mul_sum]
          simp_rw [Finset.mul_sum, Finset.sum_filter]
          apply sum_congr rfl; intro d₁ _
          by_cases h1 : a ∣ d₁
          · simp only [h1, true_and, ↓reduceIte]
            apply sum_congr rfl; intro d₂ _
            by_cases h2 : a ∣ d₂ <;> simp [h2, mul_assoc]
          · simp [h1]
      _ = ∑ a ∈ Dset, (Nat.totient a : ℝ) * (((μ a : ℤ) : ℝ) / (J * (Nat.totient a : ℝ))) ^ 2 := by
          apply sum_congr rfl; intro a ha; rw [hz_eval a ha]
      _ = (1 / J ^ 2) * J := by
          dsimp only [J]
          rw [Finset.mul_sum]
          apply sum_congr rfl; intro a ha
          have ha_sqf := (mem_filter.mp ha).2.1
          have hmu2 : (((μ a : ℤ) : ℝ)) ^ 2 = 1 := by
            exact_mod_cast moebius_sq_eq_one_of_squarefree ha_sqf
          have hphi : (0 : ℝ) < Nat.totient a :=
            Nat.cast_pos.mpr (Nat.totient_pos.mpr (mem_Icc.mp (mem_filter.mp ha).1).1)
          rw [div_pow, hmu2]
          field_simp [hJ_pos.ne', hphi.ne']
      _ = 1 / J := by field_simp [hJ_pos.ne']
  have hsieve_step : (((Icc 1 N).filter (fun n => ∀ p ∈ P, ¬ p ∣ n)).card : ℝ) ≤
      ∑ n ∈ Icc 1 N, (∑ d ∈ Dset.filter (fun d => d ∣ n), lam d) ^ 2 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    apply sum_le_sum
    intro n _
    split_ifs with hn
    · have hfilt : Dset.filter (fun d => d ∣ n) = {1} := by
        ext d
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hdD, hdn⟩
          by_contra hd1
          have hd_pos : 0 < d := (mem_Icc.mp (mem_filter.mp hdD).1).1
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
          have hpP : p ∈ P := (mem_filter.mp hdD).2.2 p (hp.mem_primeFactors hpd hd_pos.ne')
          exact hn p hpP (hpd.trans hdn)
        · rintro rfl; exact ⟨h1_mem, one_dvd n⟩
      rw [hfilt, sum_singleton, hlam1]
      norm_num
    · exact sq_nonneg _
  have hexpand_sq : ∑ n ∈ Icc 1 N, (∑ d ∈ Dset.filter (fun d => d ∣ n), lam d) ^ 2 =
      ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset, lam d₁ * lam d₂ * (((N / Nat.lcm d₁ d₂ : ℕ) : ℝ)) := by
    have hinner (n : ℕ) : (∑ d ∈ Dset.filter (fun d => d ∣ n), lam d) ^ 2 =
        ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset, if Nat.lcm d₁ d₂ ∣ n then lam d₁ * lam d₂ else 0 := by
      rw [sq, Finset.sum_mul, Finset.sum_filter]
      apply sum_congr rfl; intro d₁ _
      by_cases h1 : d₁ ∣ n
      · simp only [h1, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
        apply sum_congr rfl; intro d₂ _
        by_cases h2 : d₂ ∣ n
        · simp [h2, Nat.lcm_dvd h1 h2]
        · have : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h2 ((Nat.dvd_lcm_right d₁ d₂).trans h)
          simp [h2, this]
      · simp only [h1, ↓reduceIte]
        symm
        apply sum_eq_zero; intro d₂ _
        have : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h1 ((Nat.dvd_lcm_left d₁ d₂).trans h)
        simp [this]
    simp_rw [hinner]
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro d₁ _
    rw [Finset.sum_comm]
    apply sum_congr rfl; intro d₂ _
    rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard : ((Icc 1 N).filter (fun n => Nat.lcm d₁ d₂ ∣ n)).card = N / Nat.lcm d₁ d₂ := by
      rw [← Nat.card_multiples]
      apply Finset.card_bij (fun n _ => n - 1)
      · intro n hn
        obtain ⟨hnI, hnd⟩ := mem_filter.mp hn
        obtain ⟨hn1, hnN⟩ := mem_Icc.mp hnI
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel hn1]⟩
      · intro a ha b hb h
        have ha1 := (mem_Icc.mp (mem_filter.mp ha).1).1
        have hb1 := (mem_Icc.mp (mem_filter.mp hb).1).1
        omega
      · intro k hk
        obtain ⟨hkR, hkd⟩ := mem_filter.mp hk
        have hkN := mem_range.mp hkR
        exact ⟨k + 1, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hkd⟩, by omega⟩
    exact_mod_cast hcard
  have hmain : ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset, lam d₁ * lam d₂ * (((N / Nat.lcm d₁ d₂ : ℕ) : ℝ)) ≤
      (N : ℝ) / J + (z : ℝ) ^ 2 := by
    have hdecomp : ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset, lam d₁ * lam d₂ * (((N / Nat.lcm d₁ d₂ : ℕ) : ℝ)) =
        (N : ℝ) * (∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)) +
        ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset, lam d₁ * lam d₂ *
          (((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply sum_congr rfl; intro d₁ _
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply sum_congr rfl; intro d₂ _
      ring
    rw [hdecomp, hquad, mul_one_div]
    have hrem : ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset, lam d₁ * lam d₂ *
        (((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) ≤ (z : ℝ) ^ 2 := by
      have hterm : ∑ d₁ ∈ Dset, ∑ d₂ ∈ Dset, lam d₁ * lam d₂ *
          (((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) ≤
          ∑ _d₁ ∈ Dset, ∑ _d₂ ∈ Dset, (1 : ℝ) := by
        apply sum_le_sum; intro d₁ h₁
        apply sum_le_sum; intro d₂ h₂
        apply (le_abs_self _).trans
        rw [abs_mul, abs_mul]
        have hL_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos
          (mem_Icc.mp (mem_filter.mp h₁).1).1 (mem_Icc.mp (mem_filter.mp h₂).1).1
        have hL_posR : (0 : ℝ) < Nat.lcm d₁ d₂ := Nat.cast_pos.mpr hL_pos
        have hfrac : |((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d₁ d₂ : ℝ)| ≤ 1 := by
          rw [abs_of_nonpos (sub_nonpos.mpr Nat.cast_div_le)]
          have hlt : (N : ℝ) / (Nat.lcm d₁ d₂ : ℝ) < ((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) + 1 := by
            rw [div_lt_iff₀ hL_posR]
            have := Nat.lt_mul_div_succ N hL_pos
            rw [Nat.mul_comm] at this
            exact_mod_cast this
          linarith only [hlt]
        calc
          |lam d₁| * |lam d₂| * |((N / Nat.lcm d₁ d₂ : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d₁ d₂ : ℝ)|
            ≤ 1 * 1 * 1 := mul_le_mul
                (mul_le_mul (hlam_abs d₁ h₁) (hlam_abs d₂ h₂) (abs_nonneg _) zero_le_one)
                hfrac (abs_nonneg _) (by norm_num)
          _ = 1 := by ring
      have hcardD : (Dset.card : ℝ) ≤ z := by
        have hsub : Dset ⊆ Icc 1 z := filter_subset ..
        have hc := card_le_card hsub
        simp only [Nat.card_Icc, add_tsub_cancel_right] at hc
        exact_mod_cast hc
      calc
        _ ≤ ∑ _d₁ ∈ Dset, ∑ _d₂ ∈ Dset, (1 : ℝ) := hterm
        _ = (Dset.card : ℝ) ^ 2 := by simp [sq]
        _ ≤ (z : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hcardD 2
    linarith only [hrem]
  have hJ_bound : (1 : ℝ) / J ≤ 120 * (Real.log (w : ℝ) / Real.log (z + 1 : ℕ)) := by
    have hlogz_pos : 0 < Real.log (z + 1 : ℕ) :=
      Real.log_pos (by exact_mod_cast (show 1 < z + 1 by omega))
    have hJl := selberg_J_lower_bound w z
    have hmert := mertens_euler_prod_inv_le hw
    have hprod_le : Real.log (z + 1 : ℕ) ≤ (120 * Real.log (w : ℝ)) * J :=
      hJl.trans (mul_le_mul_of_nonneg_right hmert hJ_pos.le)
    rw [one_div, inv_le_iff_one_le_mul₀ hJ_pos]
    have := div_le_div_of_nonneg_right hprod_le hlogz_pos.le
    rw [div_self hlogz_pos.ne'] at this
    linarith only [this, show 120 * (Real.log (w : ℝ) / Real.log (z + 1 : ℕ)) * J =
      120 * Real.log (w : ℝ) * J / Real.log (z + 1 : ℕ) by ring]
  have hN_mul : (N : ℝ) / J ≤ 120 * (N : ℝ) * (Real.log (w : ℝ) / Real.log (z + 1 : ℕ)) := by
    rw [div_eq_mul_one_div]
    calc
      (N : ℝ) * (1 / J) ≤ (N : ℝ) * (120 * (Real.log (w : ℝ) / Real.log (z + 1 : ℕ))) :=
        mul_le_mul_of_nonneg_left hJ_bound (Nat.cast_nonneg N)
      _ = 120 * (N : ℝ) * (Real.log (w : ℝ) / Real.log (z + 1 : ℕ)) := by ring
  linarith only [hsieve_step, hexpand_sq, hmain, hN_mul]

/-! ### Section 2: Vinogradov Reciprocal-Norm Sum with `log (2 * P)` Upgrade -/

def truncatedReciprocal (U x : ℝ) : ℝ :=
  if x = 0 then U else min U (1 / (2 * |x|))

def centeredMultiple (θ : ℝ) (n : ℕ) : ℝ :=
  n * θ - (round ((n : ℝ) * θ) : ℤ)

lemma trunc_nonneg {U x : ℝ} (hU : 0 ≤ U) : 0 ≤ truncatedReciprocal U x := by
  unfold truncatedReciprocal
  split
  · exact hU
  · exact le_min hU (by positivity)

lemma sum_inv_le_harmonic_of_card_le (T : Finset ℕ) (P : ℕ)
    (hT : ∀ k ∈ T, 1 ≤ k) (hcard : T.card ≤ P) :
    ∑ k ∈ T, (1 : ℝ) / (k : ℝ) ≤ (harmonic P : ℝ) := by
  classical
  rcases eq_or_ne P 0 with rfl | hP0
  · have hTe : T = ∅ := card_eq_zero.mp (Nat.le_zero.mp hcard)
    simp [hTe]
  have hP_pos : (0 : ℝ) < P := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP0)
  let I := Icc 1 P
  let A := T \ I
  let B := I \ T
  have hI_card : I.card = P := by simp [I]
  have hT_split : T.card = (T ∩ I).card + A.card := by
    have := card_inter_add_card_sdiff T I
    dsimp only [A]; omega
  have hI_split : I.card = (T ∩ I).card + B.card := by
    have := card_inter_add_card_sdiff I T
    rw [inter_comm] at this
    dsimp only [B]; omega
  have hAB_card : A.card ≤ B.card := by omega
  have hA_le : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ (A.card : ℝ) / (P : ℝ) := by
    calc
      ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ ∑ _a ∈ A, (1 : ℝ) / (P : ℝ) := by
        apply sum_le_sum
        intro a ha
        obtain ⟨haT, haI⟩ := mem_sdiff.mp ha
        have ha1 : 1 ≤ a := hT a haT
        have hPa : P < a := by
          simp only [I, mem_Icc] at haI; omega
        exact one_div_le_one_div_of_le hP_pos (by exact_mod_cast hPa.le)
      _ = (A.card : ℝ) / (P : ℝ) := by simp [div_eq_mul_inv]
  have hB_ge : (B.card : ℝ) / (P : ℝ) ≤ ∑ b ∈ B, (1 : ℝ) / (b : ℝ) := by
    calc
      (B.card : ℝ) / (P : ℝ) = ∑ _b ∈ B, (1 : ℝ) / (P : ℝ) := by simp [div_eq_mul_inv]
      _ ≤ ∑ b ∈ B, (1 : ℝ) / (b : ℝ) := by
        apply sum_le_sum
        intro b hb
        obtain ⟨hb1, hbP⟩ := mem_Icc.mp (mem_sdiff.mp hb).1
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hb1) (by exact_mod_cast hbP)
  have hAB : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ ∑ b ∈ B, (1 : ℝ) / (b : ℝ) :=
    hA_le.trans ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hAB_card) hP_pos.le).trans hB_ge)
  have hdisjT : Disjoint (T ∩ I) A := by
    rw [disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).2
  have hunionT : (T ∩ I) ∪ A = T := by
    ext x; simp only [A, mem_union, mem_inter, mem_sdiff]; tauto
  have hsumT : ∑ k ∈ T, (1 : ℝ) / (k : ℝ) =
      (∑ k ∈ T ∩ I, (1 : ℝ) / (k : ℝ)) + ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := by
    rw [← sum_union hdisjT, hunionT]
  have hdisjI : Disjoint (T ∩ I) B := by
    rw [disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp hx2).2 (mem_inter.mp hx1).1
  have hunionI : (T ∩ I) ∪ B = I := by
    ext x; simp only [B, mem_union, mem_inter, mem_sdiff]; tauto
  have hsumI : ∑ k ∈ I, (1 : ℝ) / (k : ℝ) =
      (∑ k ∈ T ∩ I, (1 : ℝ) / (k : ℝ)) + ∑ b ∈ B, (1 : ℝ) / (b : ℝ) := by
    rw [← sum_union hdisjI, hunionI]
  have hharm : ∑ k ∈ I, (1 : ℝ) / (k : ℝ) = (harmonic P : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    simp only [I, Rat.cast_inv, Rat.cast_natCast, one_div]
  linarith only [hsumT, hsumI, hAB, hharm]

lemma halfInterval_packing_cap (S : Finset ℕ) (w : ℕ → ℝ) {q P : ℕ}
    (hq : 0 < q) {U : ℝ} (hU : 0 ≤ U) (hcard : S.card ≤ P)
    (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ 1 / 2)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 / (2 * (q : ℝ)) ≤ |w i - w j|) :
    ∑ i ∈ S, truncatedReciprocal U (w i) ≤ U + q * (1 + Real.log P) := by
  classical
  let bucket (i : ℕ) := ⌊2 * (q : ℝ) * w i⌋₊
  let cap (k : ℕ) := if k = 0 then U else (q : ℝ) / k
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hlo (i) (hi : i ∈ S) : (bucket i : ℝ) ≤ 2 * (q : ℝ) * w i :=
    Nat.floor_le (mul_nonneg (by positivity) (hw i hi).1)
  have hup (i) : 2 * (q : ℝ) * w i < (bucket i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hinj : Set.InjOn bucket (S : Set ℕ) := by
    intro i hi j hj he
    have hi' := mem_coe.mp hi
    have hj' := mem_coe.mp hj
    by_contra hij
    have hs := (div_le_iff₀ (by positivity : 0 < 2 * (q : ℝ))).mp (hsep i hi' j hj' hij)
    have he' : (bucket i : ℝ) = bucket j := by exact_mod_cast he
    rcases le_total (w i) (w j) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hs
      nlinarith only [hlo i hi', hup j, hs, he']
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hs
      nlinarith only [hlo j hj', hup i, hs, he']
  have hpoint (i) (hi : i ∈ S) : truncatedReciprocal U (w i) ≤ cap (bucket i) := by
    by_cases hb : bucket i = 0
    · simp only [cap, hb, ↓reduceIte, truncatedReciprocal]
      split <;> simp
    · have hk : (0 : ℝ) < bucket i := by exact_mod_cast Nat.pos_of_ne_zero hb
      have hwi : 0 < w i := by
        by_contra! h
        exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * (q : ℝ)) h))
          (hk.trans_le (hlo i hi))
      simp only [truncatedReciprocal, hwi.ne', ↓reduceIte, abs_of_pos hwi, cap, hb]
      apply (min_le_right _ _).trans
      apply (div_le_div_iff₀ (by positivity) hk).mpr
      linarith only [hlo i hi]
  let img := S.image bucket
  let T := img.erase 0
  have hT_pos : ∀ k ∈ T, 1 ≤ k := by
    intro k hk
    have hk0 := (mem_erase.mp hk).1
    omega
  have hT_card : T.card ≤ P :=
    (card_erase_le).trans ((card_image_le).trans hcard)
  have hsplit_img : ∑ k ∈ img, cap k ≤ U + ∑ k ∈ T, (q : ℝ) / (k : ℝ) := by
    by_cases h0 : 0 ∈ img
    · rw [← add_sum_erase img cap h0]
      simp only [cap, ↓reduceIte]
      gcongr with k hk
      simp [(mem_erase.mp hk).1]
    · have hTeq : T = img := erase_eq_of_notMem h0
      rw [hTeq]
      have hsum_eq : ∑ k ∈ img, cap k = ∑ k ∈ img, (q : ℝ) / (k : ℝ) := by
        apply sum_congr rfl
        intro k hk
        have hk0 : k ≠ 0 := fun h => h0 (h ▸ hk)
        simp [cap, hk0]
      rw [hsum_eq]
      linarith only [hU]
  have hT_sum : ∑ k ∈ T, (q : ℝ) / (k : ℝ) ≤ (q : ℝ) * (harmonic P : ℝ) := by
    have : ∑ k ∈ T, (q : ℝ) / (k : ℝ) = (q : ℝ) * ∑ k ∈ T, (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl; intro k _; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (sum_inv_le_harmonic_of_card_le T P hT_pos hT_card) hqr.le
  calc
    ∑ i ∈ S, truncatedReciprocal U (w i)
      ≤ ∑ i ∈ S, cap (bucket i) := sum_le_sum hpoint
    _ = ∑ k ∈ img, cap k := (sum_image (f := cap) hinj).symm
    _ ≤ U + ∑ k ∈ T, (q : ℝ) / (k : ℝ) := hsplit_img
    _ ≤ U + (q : ℝ) * (harmonic P : ℝ) := by linarith only [hT_sum]
    _ ≤ U + (q : ℝ) * (1 + Real.log P) := by gcongr; exact harmonic_le_one_add_log P

lemma truncatedReciprocal_packing_cap (S : Finset ℕ) (w : ℕ → ℝ) {q P : ℕ}
    (hq : 0 < q) {U : ℝ} (hU : 0 ≤ U) (hcard : S.card ≤ P) (hw : ∀ i ∈ S, |w i| ≤ 1 / 2)
    (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 / (2 * (q : ℝ)) ≤ |w i - w j|) :
    ∑ i ∈ S, truncatedReciprocal U (w i) ≤ 2 * (U + q * (1 + Real.log P)) := by
  classical
  let A := S.filter fun i => 0 ≤ w i
  let B := S.filter fun i => ¬ 0 ≤ w i
  have ha := halfInterval_packing_cap A w hq hU ((card_filter_le _ _).trans hcard)
    (fun i hi => ⟨(mem_filter.mp hi).2, (le_abs_self _).trans (hw i (mem_filter.mp hi).1)⟩)
    (fun i hi j hj hij => hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij)
  have hneg (i) (hi : i ∈ B) : 0 ≤ -w i ∧ -w i ≤ 1 / 2 := by
    have hsign : ¬ 0 ≤ w i := (mem_filter.mp hi).2
    exact ⟨by linarith, (neg_le_abs _).trans (hw i (mem_filter.mp hi).1)⟩
  have hnegsep (i) (hi : i ∈ B) (j) (hj : j ∈ B) (hij : i ≠ j) :
      1 / (2 * (q : ℝ)) ≤ |-w i - -w j| := by
    rw [neg_sub_neg, abs_sub_comm]
    exact hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij
  have hb := halfInterval_packing_cap B (fun i => -w i) hq hU ((card_filter_le _ _).trans hcard)
    hneg hnegsep
  simp only [truncatedReciprocal, neg_eq_zero, abs_neg] at hb
  change (∑ i ∈ B, truncatedReciprocal U (w i)) ≤ _ at hb
  have hsplit := sum_filter_add_sum_filter_not S (fun i => 0 ≤ w i)
    (fun i => truncatedReciprocal U (w i))
  change (∑ i ∈ A, _) + (∑ i ∈ B, _) = _ at hsplit
  linarith only [ha, hb, hsplit]

lemma reduced_spacing (a : ℚ) {d : ℕ} (hd : 0 < d) (hdq : d < a.den) (k : ℤ) :
    1 / (a.den : ℝ) ≤ |(d : ℝ) * (a : ℝ) - (k : ℝ)| := by
  have hq : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hne : (d : ℤ) * a.num - k * a.den ≠ 0 := by
    intro he
    have hdvd : (a.den : ℤ) ∣ (d : ℤ) * a.num :=
      ⟨k, by rw [sub_eq_zero.mp he, mul_comm]⟩
    have hdvd' : a.den ∣ d * a.num.natAbs := by
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using Int.natCast_dvd.mp hdvd
    exact (Nat.not_dvd_of_pos_of_lt hd hdq) (a.reduced.symm.dvd_of_dvd_mul_right hdvd')
  have h1 : (1 : ℤ) ≤ |(d : ℤ) * a.num - k * a.den| := by
    have := abs_pos.mpr hne; omega
  have h2 : (1 : ℝ) ≤ |(d : ℝ) * a.num - k * a.den| := by exact_mod_cast h1
  rw [div_le_iff₀ hq, ← abs_of_pos hq, ← abs_mul]
  convert h2 using 2
  rw [Rat.cast_def]
  field_simp

lemma approximate_spacing (a : ℚ) {θ : ℝ}
    (ha : |θ - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2) {d : ℕ} (hd : 0 < d)
    (hhalf : 2 * d ≤ a.den) (k : ℤ) :
    1 / (2 * (a.den : ℝ)) ≤ |(d : ℝ) * θ - (k : ℝ)| := by
  have hq : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hh : 2 * (d : ℝ) ≤ a.den := by exact_mod_cast hhalf
  have hδ : (d : ℝ) * |θ - a| ≤ 1 / (2 * (a.den : ℝ)) := by
    apply (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _)).trans
    field_simp
    linarith only [hh]
  have ht := abs_sub_le ((d : ℝ) * a) (d * θ) (k : ℝ)
  rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d), abs_sub_comm (a : ℝ)] at ht
  have h1 := reduced_spacing a hd (by omega) k
  have he : 1 / (a.den : ℝ) = 2 * (1 / (2 * (a.den : ℝ))) := by field_simp
  linarith only [ht, hδ, h1, he]

lemma centered_spacing_in_block (a : ℚ) {θ : ℝ}
    (ha : |θ - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2) {i j : ℕ} (hne : i ≠ j)
    (hb : i / ((a.den + 1) / 2) = j / ((a.den + 1) / 2)) :
    1 / (2 * (a.den : ℝ)) ≤ |centeredMultiple θ i - centeredMultiple θ j| := by
  let b := (a.den + 1) / 2
  have hp : 0 < b := by dsimp [b]; have := a.pos; omega
  have hmodi := Nat.mod_lt i hp
  have hmodj := Nat.mod_lt j hp
  have hei := Nat.mod_add_div i b
  have hej := Nat.mod_add_div j b
  change i / b = j / b at hb
  rw [hb] at hei
  have hlen : 2 * b ≤ a.den + 1 := by dsimp [b]; omega
  have hlt_case {u v : ℕ} (huv : u < v) (hd : 2 * (v - u) ≤ a.den) :
      1 / (2 * (a.den : ℝ)) ≤ |centeredMultiple θ v - centeredMultiple θ u| := by
    have h := approximate_spacing a ha (Nat.sub_pos_of_lt huv) hd
      (round ((v : ℝ) * θ) - round ((u : ℝ) * θ))
    rw [Nat.cast_sub huv.le, Int.cast_sub] at h
    convert h using 2
    unfold centeredMultiple
    ring
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm]; exact hlt_case h (by omega)
  · exact hlt_case h (by omega)

lemma vinogradov_reciprocal_bound_cap {P : ℕ} (hP1 : 1 ≤ P) (a : ℚ) {θ U : ℝ} (hU : 0 ≤ U)
    (ha : |θ - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2) :
    (∑ i ∈ Icc 1 P, truncatedReciprocal U (centeredMultiple θ i)) ≤
      8 * ((P : ℝ) / a.den + 1) * (U + a.den * Real.log (2 * (P : ℝ))) := by
  let b := (a.den + 1) / 2
  have hbp : 0 < b := by dsimp [b]; have := a.pos; omega
  have hd : a.den ≤ 2 * b := by dsimp [b]; omega
  let F (i : ℕ) := truncatedReciprocal U (centeredMultiple θ i)
  let B : ℝ := 2 * (U + a.den * (1 + Real.log P))
  have block (j : ℕ) : ∑ i ∈ (Icc 1 P).filter (fun i => i / b = j), F i ≤ B := by
    have hcard : ((Icc 1 P).filter (fun i => i / b = j)).card ≤ P :=
      (card_filter_le _ _).trans (by simp)
    apply truncatedReciprocal_packing_cap _ _ a.pos hU hcard
    · exact fun i _ => abs_sub_round _
    · intro i hi k hk hne
      exact centered_spacing_in_block a ha hne
        ((mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm)
  have index : ∀ i ∈ Icc 1 P, i / b ∈ range (P / b + 1) := fun i hi =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp hi).2))
  have hA := (sum_fiberwise_of_maps_to index F).symm
  have hC : (∑ i ∈ Icc 1 P, F i) ≤ ((P / b : ℕ) + 1 : ℕ) * B := by
    rw [hA]
    simpa using (sum_le_sum (s := range (P / b + 1)) (fun j _ => block j))
  have hq : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have hPp : (0 : ℝ) < P := zero_lt_one.trans_le hPr
  have cnt : ((P / b : ℕ) : ℝ) ≤ 2 * (P : ℝ) / a.den := by
    apply (le_div_iff₀ hq).mpr
    exact_mod_cast (calc
      (P / b) * a.den ≤ (P / b) * (2 * b) := Nat.mul_le_mul_left _ hd
      _ = 2 * (P / b * b) := by ring
      _ ≤ 2 * P := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..))
  have logP := Real.log_nonneg hPr
  have log2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h]
  have log2P : 1 + Real.log (P : ℝ) ≤ 2 * Real.log (2 * (P : ℝ)) := by
    rw [Real.log_mul (by norm_num) hPp.ne']
    linarith only [logP, log2]
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have c1 : (((P / b : ℕ) + 1 : ℕ) : ℝ) ≤ 2 * ((P : ℝ) / a.den + 1) := by
    push_cast
    linarith only [cnt, show 2 * (P : ℝ) / a.den = 2 * ((P : ℝ) / a.den) by ring]
  have c2 : B ≤ 4 * (U + a.den * Real.log (2 * (P : ℝ))) := by
    dsimp [B]
    nlinarith only [mul_le_mul_of_nonneg_left log2P hq.le, hU]
  exact hC.trans ((mul_le_mul c1 c2 hB (by positivity)).trans_eq (by ring))

lemma dyadic_pair_bound {P : ℕ} (S : Finset ℕ) (hS : S ⊆ Ioc P (2 * P))
    (F : ℕ → ℝ) (hF : ∀ k, 0 ≤ F k) :
    (∑ p ∈ S, ∑ p' ∈ S, F (Nat.dist p p')) ≤
      (P : ℝ) * (F 0 + 2 * ∑ v ∈ Icc 1 P, F v) := by
  have hrow (p) (hp : p ∈ S) :
      (∑ j ∈ S, F (Nat.dist p j)) ≤ F 0 + 2 * ∑ v ∈ Icc 1 P, F v := by
    let T := S.erase p
    have hl (leSide : Bool) :
        (∑ j ∈ T.filter (fun j => decide (j < p) = leSide), F (Nat.dist p j)) ≤
          ∑ v ∈ Icc 1 P, F v := by
      let V := T.filter (fun j => decide (j < p) = leSide)
      have specs {j : ℕ} (hj : j ∈ V) :
          j ≠ p ∧ P < j ∧ j ≤ 2 * P ∧ decide (j < p) = leSide := by
        obtain ⟨he, hb⟩ := mem_filter.mp hj
        obtain ⟨hne, hs⟩ := mem_erase.mp he
        obtain ⟨ha, hc⟩ := mem_Ioc.mp (hS hs)
        exact ⟨hne, ha, hc, hb⟩
      have inj : Set.InjOn (Nat.dist p) (V : Set ℕ) := by
        intro i hi j hj e
        obtain ⟨hi', _, _, bi⟩ := specs (mem_coe.mp hi)
        obtain ⟨hj', _, _, bj⟩ := specs (mem_coe.mp hj)
        have eq := bi.trans bj.symm
        cases leSide <;> simp_all only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt]
          <;> unfold Nat.dist at e <;> omega
      have subset : V.image (Nat.dist p) ⊆ Icc 1 P := by
        intro k hk
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
        obtain ⟨hne, ha, hc, _⟩ := specs hj
        obtain ⟨hpa, hpc⟩ := mem_Ioc.mp (hS hp)
        rw [mem_Icc]
        unfold Nat.dist
        omega
      change (∑ j ∈ V, F (Nat.dist p j)) ≤ _
      rw [← sum_image (f := F) inj]
      exact sum_le_sum_of_subset_of_nonneg subset (fun i _ _ => hF i)
    have hl' := hl true
    have hr' := hl false
    simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hl' hr'
    have hsplit := sum_filter_add_sum_filter_not T (fun j => j < p) (fun j => F (Nat.dist p j))
    rw [← add_sum_erase S _ hp, Nat.dist_self]
    change F 0 + ∑ j ∈ T, F (Nat.dist p j) ≤ _
    linarith only [hl', hr', hsplit]
  have card : S.card ≤ P := (card_le_card hS).trans (by simp; omega)
  have hn : 0 ≤ F 0 + 2 * ∑ v ∈ Icc 1 P, F v :=
    (add_nonneg (hF _) (mul_nonneg (by norm_num) (sum_nonneg fun i _ => hF i)))
  apply (sum_le_sum hrow).trans
  simpa only [sum_const, nsmul_eq_mul] using
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card : (S.card : ℝ) ≤ P) hn

lemma dyadic_pair_reciprocal_cap {P : ℕ} (hP1 : 1 ≤ P) (S : Finset ℕ)
    (hS : S ⊆ Ioc P (2 * P)) (a : ℚ) {θ U : ℝ} (hU : 0 ≤ U)
    (ha : |θ - (a : ℝ)| ≤ 1 / (a.den : ℝ) ^ 2) :
    (∑ p ∈ S, ∑ j ∈ S, truncatedReciprocal U (centeredMultiple θ (Nat.dist p j))) ≤
      P * (U + 16 * ((P : ℝ) / a.den + 1) * (U + a.den * Real.log (2 * (P : ℝ)))) := by
  apply (dyadic_pair_bound S hS (fun k => truncatedReciprocal U (centeredMultiple θ k))
    (fun _ => trunc_nonneg hU)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have zero : truncatedReciprocal U (centeredMultiple θ 0) = U := by
    simp [truncatedReciprocal, centeredMultiple]
  rw [zero]
  apply add_le_add_right
  calc
    2 * ∑ v ∈ Icc 1 P, truncatedReciprocal U (centeredMultiple θ v)
      ≤ 2 * (8 * ((P : ℝ) / a.den + 1) * (U + a.den * Real.log (2 * (P : ℝ)))) :=
        mul_le_mul_of_nonneg_left (vinogradov_reciprocal_bound_cap hP1 a hU ha) (by norm_num)
    _ = _ := by ring


end MrtMinorArc
