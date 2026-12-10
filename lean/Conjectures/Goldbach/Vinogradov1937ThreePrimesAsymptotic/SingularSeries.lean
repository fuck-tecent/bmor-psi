import Mathlib
import Conjectures.Goldbach.VinogradovThreePrimes

open Finset Filter
open scoped BigOperators ComplexConjugate Topology

namespace Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic

noncomputable section

open GoldbachMajorArc

/-- Local Euler factor for the ternary Goldbach singular series at prime `p`. -/
def localFactor (N p : ℕ) : ℝ :=
  if p ∣ N then 1 - 1 / (((p - 1 : ℕ) : ℝ) ^ 2)
  else 1 + 1 / (((p - 1 : ℕ) : ℝ) ^ 3)

/-- Finite Euler product over primes in `[2, Y]`. -/
def eulerPartial (N Y : ℕ) : ℝ :=
  ∏ p ∈ (Icc 2 Y).filter Nat.Prime, localFactor N p

/-- Ternary singular series term `A_3(q, N) = (mu(q) / phi(q))^3 * c_q(-N)`. -/
def coeff3 (q N : ℕ) : ℂ :=
  (ram q 1 / (q.totient : ℂ)) ^ 3 * conj (ram q N)

/-- Ternary singular series value `S_3(N) = sum_{q >= 1} Re(A_3(q, N))`. -/
def singSeries (N : ℕ) : ℝ :=
  ∑' q : ℕ, if 1 ≤ q then (coeff3 q N).re else 0

lemma coeff3_one (N : ℕ) : coeff3 1 N = 1 := by
  simp [coeff3, ram_one]

lemma coeff3_mul {q r : ℕ} (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) (N : ℕ) :
    coeff3 (q * r) N = coeff3 q N * coeff3 r N := by
  unfold coeff3
  rw [ram_mul hq hr hc, ram_mul hq hr hc, Nat.totient_mul hc, Nat.cast_mul, map_mul]
  ring

lemma coeff3_prime {p : ℕ} (hp : p.Prime) (N : ℕ) :
    coeff3 p N = ((localFactor N p - 1 : ℝ) : ℂ) := by
  have hone : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
  have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    have : 1 ≤ p - 1 := by have := hp.two_le; omega
    exact_mod_cast this
  have hne : ((p - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hpm1_pos.ne'
  have hcast : ((p : ℂ) - 1) = ((p - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [coeff3, ram_prime hp, ram_prime hp, ite_eq_right hone, Nat.totient_prime hp]
  by_cases hd : p ∣ N
  · simp only [localFactor, hd, ↓reduceIte]
    rw [hcast, Complex.conj_natCast]
    push_cast
    field_simp [hne]
    ring
  · simp only [localFactor, hd, ↓reduceIte]
    have hconj : conj ((0 : ℂ) - 1) = -1 := by simp
    rw [hconj]
    push_cast
    field_simp [hne]
    ring

lemma one_add_coeff3_prime {p : ℕ} (hp : p.Prime) (N : ℕ) :
    1 + coeff3 p N = (localFactor N p : ℂ) := by
  rw [coeff3_prime hp N]
  push_cast
  ring

lemma ram_one_prime_pow_ge_two {p : ℕ} (hp : p.Prime) (k : ℕ) :
    ram (p ^ (k + 2)) 1 = 0 := by
  have h := ram_primePower p (k + 1) 1 hp
  have hd1 : ¬ p ^ (k + 2) ∣ 1 := by
    intro hd
    have h1 := Nat.le_of_dvd zero_lt_one hd
    have h2 : 2 ≤ p ^ (k + 2) := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (k + 2) := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  have hd2 : ¬ p ^ (k + 1) ∣ 1 := by
    intro hd
    have h1 := Nat.le_of_dvd zero_lt_one hd
    have h2 : 2 ≤ p ^ (k + 1) := by
      calc 2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (k + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    omega
  simpa [hd1, hd2] using h

lemma coeff3_prime_pow_ge_two {p : ℕ} (hp : p.Prime) (k N : ℕ) :
    coeff3 (p ^ (k + 2)) N = 0 := by
  simp [coeff3, ram_one_prime_pow_ge_two hp k]

lemma coeff3_eq_zero_of_not_squarefree {q : ℕ} (hq : 0 < q) (hns : ¬ Squarefree q) (N : ℕ) :
    coeff3 q N = 0 := by
  rw [Nat.squarefree_iff_prime_squarefree] at hns
  push Not at hns
  obtain ⟨p, hp, hpp⟩ := hns
  have hp_pos : 0 < p := hp.pos
  let k := q.factorization p
  have hk2 : 2 ≤ k := by
    have h1 : p ^ 2 ∣ q := by simpa [sq] using hpp
    exact (hp.pow_dvd_iff_le_factorization hq.ne').mp h1
  let r := q / p ^ k
  have hpk_dvd : p ^ k ∣ q := Nat.ordProj_dvd q p
  have hqr : p ^ k * r = q := Nat.mul_div_cancel' hpk_dvd
  have hcop : (p ^ k).Coprime r := by
    refine Nat.Coprime.pow_left k ?_
    rw [hp.coprime_iff_not_dvd]
    intro hpr
    have hd : p ^ (k + 1) ∣ q := by
      obtain ⟨m, hm⟩ := hpr
      refine ⟨m, ?_⟩
      calc q = p ^ k * r := hqr.symm
        _ = p ^ k * (p * m) := by rw [hm]
        _ = p ^ (k + 1) * m := by rw [pow_succ]; ring
    have hle := (hp.pow_dvd_iff_le_factorization hq.ne').mp hd
    omega
  have hr_pos : 0 < r := by
    by_contra hr0
    have hr' : r = 0 := Nat.eq_zero_of_not_pos hr0
    rw [hr', mul_zero] at hqr
    exact hq.ne' hqr.symm
  have hpk_pos : 0 < p ^ k := pow_pos hp_pos k
  rw [← hqr, coeff3_mul hpk_pos hr_pos hcop N]
  have hk_eq : k = (k - 2) + 2 := by omega
  rw [hk_eq, coeff3_prime_pow_ge_two hp (k - 2) N, zero_mul]

lemma coeff3_im_zero {q : ℕ} (hq : 0 < q) (N : ℕ) : (coeff3 q N).im = 0 := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => exact (Nat.lt_irrefl 0 hq).elim
  | prime_pow p k hp =>
    cases k with
    | zero => simp [coeff3_one]
    | succ j =>
      cases j with
      | zero =>
        rw [pow_one, coeff3_prime hp N]
        simp
      | succ m =>
        rw [coeff3_prime_pow_ge_two hp m N]
        simp
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    rw [coeff3_mul ha0 hb0 hcop N, Complex.mul_im, iha ha0, ihb hb0]
    ring

lemma coeff3_eq_re {q : ℕ} (hq : 0 < q) (N : ℕ) :
    coeff3 q N = ((coeff3 q N).re : ℂ) :=
  Complex.ext rfl (by simpa using coeff3_im_zero hq N)

lemma sum_centers_eq_coeff3 (q N : ℕ) :
    (∑ a ∈ (range q).filter (fun a => a.Coprime q),
      (unitMean q a) ^ 3 * phase (-(N : ℝ) * ((a : ℝ) / q))) = coeff3 q N := by
  unfold coeff3 ram
  rw [map_sum, mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [unitMean_eq_ram (mem_filter.mp ha).2]
  congr 1
  unfold phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

lemma norm_ram_one_le_one {q : ℕ} (hq : 0 < q) : ‖ram q 1‖ ≤ 1 := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => exact (Nat.lt_irrefl 0 hq).elim
  | prime_pow p k hp =>
    cases k with
    | zero => simp [ram_one]
    | succ j =>
      cases j with
      | zero =>
        have hone : ¬ p ∣ 1 := fun h => hp.ne_one (Nat.dvd_one.mp h)
        rw [pow_one, ram_prime hp, ite_eq_right hone]
        norm_num
      | succ m =>
        rw [ram_one_prime_pow_ge_two hp m, norm_zero]
        exact zero_le_one
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    rw [ram_mul ha0 hb0 hcop, norm_mul]
    calc ‖ram a 1‖ * ‖ram b 1‖ ≤ 1 * 1 :=
          mul_le_mul (iha ha0) (ihb hb0) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1

lemma norm_ram_le_totient (q h : ℕ) : ‖ram q h‖ ≤ (q.totient : ℝ) := by
  unfold ram
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∑ a ∈ (range q).filter (fun a => a.Coprime q), ‖phase ((h : ℝ) * a / q)‖ =
      (((range q).filter (fun a => a.Coprime q)).card : ℝ) := by
    calc ∑ a ∈ (range q).filter (fun a => a.Coprime q), ‖phase ((h : ℝ) * a / q)‖
        = ∑ _a ∈ (range q).filter (fun a => a.Coprime q), (1 : ℝ) :=
          sum_congr rfl fun _ _ => Complex.norm_exp_ofReal_mul_I _
      _ = (((range q).filter (fun a => a.Coprime q)).card : ℝ) := by simp
  rw [h1, Nat.totient_eq_card_coprime]
  have hset : (range q).filter (fun a => a.Coprime q) = (range q).filter (fun a => q.Coprime a) := by
    ext a; simp [Nat.coprime_comm]
  rw [hset]

lemma norm_coeff3_le_inv_totient_sq {q : ℕ} (hq : 0 < q) (N : ℕ) :
    ‖coeff3 q N‖ ≤ 1 / ((q.totient : ℝ) ^ 2) := by
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  unfold coeff3
  rw [norm_mul, norm_pow, norm_div, Complex.norm_natCast, Complex.norm_conj]
  have h1 : (‖ram q 1‖ / (q.totient : ℝ)) ^ 3 ≤ (1 / (q.totient : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (norm_ram_one_le_one hq) hphi_pos.le) 3
  have h2 := norm_ram_le_totient q N
  calc (‖ram q 1‖ / (q.totient : ℝ)) ^ 3 * ‖ram q N‖
      ≤ (1 / (q.totient : ℝ)) ^ 3 * (q.totient : ℝ) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 1 / ((q.totient : ℝ) ^ 2) := by
        field_simp [hphi_pos.ne']

private lemma prime_pow_totient_lower {p : ℕ} (hp : p.Prime) (k : ℕ) (hk : 1 ≤ k) :
    (if p < 16 then (1 / 2 : ℝ) else 1) ≤
      ((p ^ k).totient : ℝ) / ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have htot : ((p ^ k).totient : ℝ) = (p : ℝ) ^ (k - 1) * ((p : ℝ) - 1) := by
    rw [Nat.totient_prime_pow hp (by omega : 0 < k), Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub hp.one_le, Nat.cast_one]
  have hpow : ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) = (p : ℝ) ^ ((3 : ℝ) * (k : ℝ) / 4) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp_pos.le]
    congr 1
    ring
  have hsplit : ((p ^ k).totient : ℝ) / ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) =
      (p : ℝ) ^ ((k : ℝ) / 4) * (1 - 1 / (p : ℝ)) := by
    rw [htot, hpow]
    have hpk1 : (p : ℝ) ^ (k - 1) = (p : ℝ) ^ ((k : ℝ) - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hk, Nat.cast_one]
    have hden_ne : (p : ℝ) ^ ((3 : ℝ) * (k : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos hp_pos _).ne'
    rw [hpk1, div_eq_iff hden_ne]
    calc (p : ℝ) ^ ((k : ℝ) - 1) * ((p : ℝ) - 1)
        = (p : ℝ) ^ ((k : ℝ) - 1) * ((p : ℝ) * (1 - 1 / (p : ℝ))) := by
          congr 1; field_simp [hp_pos.ne']
      _ = ((p : ℝ) ^ ((k : ℝ) - 1) * (p : ℝ) ^ (1 : ℝ)) * (1 - 1 / (p : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = (p : ℝ) ^ (k : ℝ) * (1 - 1 / (p : ℝ)) := by
          rw [← Real.rpow_add hp_pos]; ring_nf
      _ = ((p : ℝ) ^ ((k : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) * (k : ℝ) / 4)) * (1 - 1 / (p : ℝ)) := by
          rw [← Real.rpow_add hp_pos]; congr 2; ring
      _ = (p : ℝ) ^ ((k : ℝ) / 4) * (1 - 1 / (p : ℝ)) * (p : ℝ) ^ ((3 : ℝ) * (k : ℝ) / 4) := by
          ring
  rw [hsplit]
  have hsub : (1 / 2 : ℝ) ≤ 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpR
    linarith
  have hqpow : (p : ℝ) ^ ((1 : ℝ) / 4) ≤ (p : ℝ) ^ ((k : ℝ) / 4) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  split_ifs with hlt
  · have h1 : (1 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith [h1.trans hqpow]
  · have hp16 : (16 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (not_lt.mp hlt)
    have h2 : (2 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 4) := by
      have h16 : (2 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 4) := by
        have h24 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
        rw [h24, ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h16]
      exact Real.rpow_le_rpow (by norm_num) hp16 (by norm_num)
    nlinarith [h2.trans hqpow]

lemma totient_lower_three_quarters {q : ℕ} (hq : 0 < q) :
    (1 / 64 : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4) ≤ (q.totient : ℝ) := by
  let bad (n : ℕ) : ℝ := ∏ _p ∈ n.primeFactors.filter (fun p => p < 16), (1 / 2 : ℝ)
  have hbad_le : ∀ n : ℕ, 0 < n → bad n ≤ (n.totient : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 4) := by
    intro n hn
    induction n using Nat.recOnPrimeCoprime with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | prime_pow p k hp =>
      cases k with
      | zero =>
        simp [bad]
      | succ j =>
        have hpf : (p ^ (j + 1)).primeFactors = {p} := Nat.primeFactors_pow p (Nat.succ_ne_zero j) ▸ hp.primeFactors
        have hbad_eq : bad (p ^ (j + 1)) = if p < 16 then (1 / 2 : ℝ) else 1 := by
          dsimp only [bad]
          rw [hpf, filter_singleton]
          split_ifs <;> simp
        rw [hbad_eq]
        exact prime_pow_totient_lower hp (j + 1) (Nat.succ_pos j)
    | coprime a b ha hb hcop iha ihb =>
      have ha0 : 0 < a := by omega
      have hb0 : 0 < b := by omega
      have hdisj : Disjoint (a.primeFactors.filter (fun p => p < 16))
          (b.primeFactors.filter (fun p => p < 16)) :=
        (hcop.disjoint_primeFactors).mono (filter_subset _ _) (filter_subset _ _)
      have hunion : (a * b).primeFactors.filter (fun p => p < 16) =
          a.primeFactors.filter (fun p => p < 16) ∪ b.primeFactors.filter (fun p => p < 16) := by
        rw [Nat.primeFactors_mul ha0.ne' hb0.ne', filter_union]
      have hbad_mul : bad (a * b) = bad a * bad b := by
        dsimp only [bad]
        rw [hunion, prod_union hdisj]
      have hg_mul : ((a * b).totient : ℝ) / ((a * b : ℕ) : ℝ) ^ ((3 : ℝ) / 4) =
          ((a.totient : ℝ) / (a : ℝ) ^ ((3 : ℝ) / 4)) *
            ((b.totient : ℝ) / (b : ℝ) ^ ((3 : ℝ) / 4)) := by
        rw [Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
        ring
      rw [hbad_mul, hg_mul]
      have hba_nn : 0 ≤ bad a := prod_nonneg fun _ _ => by norm_num
      have hbb_nn : 0 ≤ bad b := prod_nonneg fun _ _ => by norm_num
      exact mul_le_mul (iha ha0) (ihb hb0) hbb_nn (hba_nn.trans (iha ha0))
  have hsub : q.primeFactors.filter (fun p => p < 16) ⊆ ({2, 3, 5, 7, 11, 13} : Finset ℕ) := by
    intro p hp
    have hp_mem := mem_filter.mp hp
    have hpr : p.Prime := (Nat.mem_primeFactors.mp hp_mem.1).1
    have hlt : p < 16 := hp_mem.2
    have hge2 : 2 ≤ p := hpr.two_le
    interval_cases p
    all_goals first | decide | exact absurd hpr (by decide)
  have hcard : (q.primeFactors.filter (fun p => p < 16)).card ≤ 6 := by
    calc (q.primeFactors.filter (fun p => p < 16)).card
        ≤ ({2, 3, 5, 7, 11, 13} : Finset ℕ).card := card_le_card hsub
      _ = 6 := by decide
  have hbad_ge : (1 / 64 : ℝ) ≤ bad q := by
    dsimp only [bad]
    rw [prod_const]
    calc (1 / 64 : ℝ) = (1 / 2 : ℝ) ^ 6 := by norm_num
      _ ≤ (1 / 2 : ℝ) ^ (q.primeFactors.filter (fun p => p < 16)).card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hcard
  have hq_pos : (0 : ℝ) < (q : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.rpow_pos_of_pos (by exact_mod_cast hq) _
  exact (le_div_iff₀ hq_pos).mp (hbad_ge.trans (hbad_le q hq))

lemma norm_coeff3_le {q : ℕ} (hq : 0 < q) (N : ℕ) :
    ‖coeff3 q N‖ ≤ 4096 * (q : ℝ) ^ (-(3 : ℝ) / 2) := by
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hphi_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hlow := totient_lower_three_quarters hq
  have hsq : ((1 / 64 : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 ≤ (q.totient : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hlow 2
  have hsq_eq : ((1 / 64 : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 4)) ^ 2 =
      (1 / 4096 : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 2) := by
    rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ ((3 : ℝ) / 4)) 2, ← Real.rpow_mul hqR_pos.le]
    norm_num
  rw [hsq_eq] at hsq
  calc ‖coeff3 q N‖ ≤ 1 / (q.totient : ℝ) ^ 2 := norm_coeff3_le_inv_totient_sq hq N
    _ ≤ 1 / ((1 / 4096 : ℝ) * (q : ℝ) ^ ((3 : ℝ) / 2)) :=
        one_div_le_one_div_of_le (by positivity) hsq
    _ = 4096 * (q : ℝ) ^ (-(3 : ℝ) / 2) := by
        rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hqR_pos.le]
        field_simp [(Real.rpow_pos_of_pos hqR_pos _).ne']

private lemma rpow_neg_three_halves_step (k : ℕ) (hk : 1 ≤ k) :
    ((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) ≤
      2 * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos k)
  have hsk_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hsk1_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk1_pos
  have hsk_le : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
  have hdiff_mul : (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
      (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) = 1 := by
    have h1 : (Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt hk1_pos.le
    have h2 : (Real.sqrt (k : ℝ)) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
    push_cast at h1 ⊢
    nlinarith
  have hpow : ((k + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) =
      1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg hk1_pos.le, one_div]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk1_pos.le (by norm_num)]
    norm_num
  rw [hpow]
  have hdiff_eq : 1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) =
      1 / (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) *
        (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ))) := by
    have hsum_pos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) := by linarith
    field_simp [hsk_pos.ne', hsk1_pos.ne', hsum_pos.ne']
    linarith [hdiff_mul]
  rw [hdiff_eq]
  have hden : Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) *
      (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) ≤
      2 * (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
    have hprod_le : Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      calc Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)
          ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hsk_le hsk1_pos.le
        _ = ((k + 1 : ℕ) : ℝ) := Real.mul_self_sqrt hk1_pos.le
    nlinarith [mul_le_mul hprod_le (show Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ) ≤
      2 * Real.sqrt ((k + 1 : ℕ) : ℝ) by linarith) (by positivity) hk1_pos.le]
  have hpos_den : 0 < Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) *
      (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)) := by positivity
  calc 1 / (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ))
      = 2 * (1 / (2 * (((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)))) := by
        field_simp [hk1_pos.ne', hsk1_pos.ne']
    _ ≤ 2 * (1 / (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) *
        (Real.sqrt ((k + 1 : ℕ) : ℝ) + Real.sqrt (k : ℝ)))) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hpos_den hden) (by norm_num)

lemma sum_Ioc_rpow_neg_three_halves_le {Q M : ℕ} (hQ : 1 ≤ Q) (hQM : Q ≤ M) :
    ∑ q ∈ Ioc Q M, (q : ℝ) ^ (-(3 : ℝ) / 2) ≤ 2 / Real.sqrt (Q : ℝ) := by
  have htele : ∑ q ∈ Ioc Q M, (q : ℝ) ^ (-(3 : ℝ) / 2) ≤
      2 / Real.sqrt (Q : ℝ) - 2 / Real.sqrt (M : ℝ) := by
    induction M, hQM using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIoc : Ioc Q (k + 1) = insert (k + 1) (Ioc Q k) := by
        ext x; simp only [mem_Ioc, mem_insert]; omega
      have hnot : k + 1 ∉ Ioc Q k := by simp only [mem_Ioc]; omega
      rw [hIoc, sum_insert hnot]
      have hstep := rpow_neg_three_halves_step k (hQ.trans hk)
      have hring : 2 * (1 / Real.sqrt (k : ℝ) - 1 / Real.sqrt ((k + 1 : ℕ) : ℝ)) =
          2 / Real.sqrt (k : ℝ) - 2 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by ring
      linarith
  have hnn : 0 ≤ 2 / Real.sqrt (M : ℝ) := by positivity
  linarith

lemma sum_Icc_rpow_neg_three_halves_le (M : ℕ) :
    ∑ q ∈ Icc 1 M, (q : ℝ) ^ (-(3 : ℝ) / 2) ≤ 3 := by
  cases M with
  | zero => simp
  | succ k =>
    have hsplit : Icc 1 (k + 1) = insert 1 (Ioc 1 (k + 1)) := by
      ext x; simp only [mem_Icc, mem_insert, mem_Ioc]; omega
    have hnot : (1 : ℕ) ∉ Ioc 1 (k + 1) := by simp
    rw [hsplit, sum_insert hnot]
    have h1 : ((1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 2) = 1 := by simp
    have h2 := sum_Ioc_rpow_neg_three_halves_le (Q := 1) (M := k + 1) le_rfl (by omega)
    simp only [Nat.cast_one, Real.sqrt_one, div_one] at h2
    linarith

lemma summable_norm_coeff3 (N : ℕ) :
    Summable (fun q : ℕ => if 1 ≤ q then ‖coeff3 q N‖ else 0) := by
  refine summable_of_sum_le (fun q => by split_ifs <;> positivity) (c := 12288) fun s => ?_
  let M := s.sup id
  have hsub : s.filter (fun q => 1 ≤ q) ⊆ Icc 1 M := by
    intro q hq
    have hq' := mem_filter.mp hq
    exact mem_Icc.mpr ⟨hq'.2, Finset.le_sup (f := id) hq'.1⟩
  calc ∑ q ∈ s, (if 1 ≤ q then ‖coeff3 q N‖ else 0)
      = ∑ q ∈ s.filter (fun q => 1 ≤ q), ‖coeff3 q N‖ := by rw [sum_filter]
    _ ≤ ∑ q ∈ Icc 1 M, ‖coeff3 q N‖ :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ ≤ ∑ q ∈ Icc 1 M, 4096 * (q : ℝ) ^ (-(3 : ℝ) / 2) :=
        sum_le_sum fun q hq => norm_coeff3_le (mem_Icc.mp hq).1 N
    _ = 4096 * ∑ q ∈ Icc 1 M, (q : ℝ) ^ (-(3 : ℝ) / 2) := (mul_sum _ _ _).symm
    _ ≤ 4096 * 3 := mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_three_halves_le M) (by norm_num)
    _ = 12288 := by norm_num

lemma summable_coeff3_re (N : ℕ) :
    Summable (fun q : ℕ => if 1 ≤ q then (coeff3 q N).re else 0) := by
  refine (summable_norm_coeff3 N).of_norm_bounded fun q => ?_
  split_ifs with hq
  · rw [Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  · simp

lemma norm_sum_coeff3_sub_singSeries_le {Q : ℕ} (hQ : 1 ≤ Q) (N : ℕ) :
    ‖(∑ q ∈ Icc 1 Q, coeff3 q N) - (singSeries N : ℂ)‖ ≤ 8192 / Real.sqrt (Q : ℝ) := by
  have hsum_re : (∑ q ∈ Icc 1 Q, coeff3 q N) = ((∑ q ∈ Icc 1 Q, (coeff3 q N).re : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact sum_congr rfl fun q hq => coeff3_eq_re (mem_Icc.mp hq).1 N
  rw [hsum_re, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  let f : ℕ → ℝ := fun q => if 1 ≤ q then (coeff3 q N).re else 0
  have hf_sum : Summable f := summable_coeff3_re N
  have hinit : ∑ q ∈ range (Q + 1), f q = ∑ q ∈ Icc 1 Q, (coeff3 q N).re := by
    have hr : range (Q + 1) = insert 0 (Icc 1 Q) := by
      ext x; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hr, sum_insert (by simp)]
    simp only [f, show ¬ (1 ≤ 0) by omega, ↓reduceIte, zero_add]
    exact sum_congr rfl fun q hq => ite_eq_left (mem_Icc.mp hq).1
  have htsum_eq : singSeries N = ∑' q, f q := rfl
  have htail_eq : singSeries N - ∑ q ∈ Icc 1 Q, (coeff3 q N).re =
      ∑' k : ℕ, f (k + (Q + 1)) := by
    rw [htsum_eq, ← hinit]
    have hsplit := hf_sum.sum_add_tsum_nat_add (Q + 1)
    linarith
  rw [abs_sub_comm, htail_eq]
  have hshift_sum : Summable (fun k : ℕ => f (k + (Q + 1))) :=
    (summable_nat_add_iff (Q + 1)).mpr hf_sum
  have hshift_norm : Summable (fun k : ℕ => ‖f (k + (Q + 1))‖) := hshift_sum.norm
  have hbound : ∑' k : ℕ, ‖f (k + (Q + 1))‖ ≤ 8192 / Real.sqrt (Q : ℝ) := by
    refine Real.tsum_le_of_sum_range_le (fun k => norm_nonneg _) fun n => ?_
    calc ∑ k ∈ range n, ‖f (k + (Q + 1))‖
        = ∑ q ∈ Ioc Q (Q + n), ‖coeff3 q N‖ := by
          refine sum_nbij (fun k => k + (Q + 1)) ?_ ?_ ?_ ?_
          · intro k hk; rw [mem_Ioc]; have := mem_range.mp hk; omega
          · intro a _ b _ hab; dsimp only at hab; omega
          · intro q hq
            have hq' := mem_Ioc.mp hq
            exact ⟨q - (Q + 1), mem_range.mpr (by omega), by dsimp only; omega⟩
          · intro k _
            simp only [f, show 1 ≤ k + (Q + 1) by omega, ↓reduceIte, Real.norm_eq_abs]
            have hre := coeff3_eq_re (q := k + (Q + 1)) (by omega) N
            rw [hre, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
      _ ≤ ∑ q ∈ Ioc Q (Q + n), 4096 * (q : ℝ) ^ (-(3 : ℝ) / 2) :=
          sum_le_sum fun q hq => norm_coeff3_le (by have := (mem_Ioc.mp hq).1; omega) N
      _ = 4096 * ∑ q ∈ Ioc Q (Q + n), (q : ℝ) ^ (-(3 : ℝ) / 2) := (mul_sum _ _ _).symm
      _ ≤ 4096 * (2 / Real.sqrt (Q : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Ioc_rpow_neg_three_halves_le hQ (Nat.le_add_right Q n))
            (by norm_num)
      _ = 8192 / Real.sqrt (Q : ℝ) := by ring
  exact (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hshift_norm).trans hbound

private lemma primeFactors_prod_of_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).primeFactors = S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hpp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ r ∈ s, r.Prime := fun r hr => hS r (mem_insert_of_mem hr)
    have hprod_pos : 0 < ∏ r ∈ s, r := prod_pos fun r hr => (hs r hr).pos
    rw [prod_insert hp, Nat.primeFactors_mul hpp.ne_zero hprod_pos.ne', hpp.primeFactors, ih hs]
    ext x
    simp

private lemma coeff3_prod_of_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    coeff3 (∏ p ∈ S, p) N = ∏ p ∈ S, coeff3 p N := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [coeff3_one]
  | insert p s hp ih =>
    have hpp : p.Prime := hS p (mem_insert_self p s)
    have hs : ∀ r ∈ s, r.Prime := fun r hr => hS r (mem_insert_of_mem hr)
    have hprod_pos : 0 < ∏ r ∈ s, r := prod_pos fun r hr => (hs r hr).pos
    have hcop : p.Coprime (∏ r ∈ s, r) := by
      refine Nat.Coprime.prod_right fun r hr => ?_
      have hpr := hs r hr
      exact (Nat.coprime_primes hpp hpr).mpr (fun h => hp (h ▸ hr))
    rw [prod_insert hp, prod_insert hp, coeff3_mul hpp.pos hprod_pos hcop N, ih hs]

private lemma prod_primeFactors_eq_of_squarefree {q : ℕ} (hq : 0 < q) (hsq : Squarefree q) :
    ∏ p ∈ q.primeFactors, p = q := by
  induction q using Nat.recOnPrimeCoprime with
  | zero => exact (Nat.lt_irrefl 0 hq).elim
  | prime_pow p k hp =>
    cases k with
    | zero => simp
    | succ j =>
      cases j with
      | zero => simp [hp.primeFactors]
      | succ m =>
        exfalso
        have hd : p * p ∣ p ^ (m + 2) := by
          refine ⟨p ^ m, ?_⟩
          ring
        have hu := hsq p hd
        exact hp.not_isUnit hu
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : 0 < a := by omega
    have hb0 : 0 < b := by omega
    have hsqa : Squarefree a := hsq.squarefree_of_dvd (dvd_mul_right a b)
    have hsqb : Squarefree b := hsq.squarefree_of_dvd (dvd_mul_left b a)
    rw [Nat.primeFactors_mul ha0.ne' hb0.ne', prod_union hcop.disjoint_primeFactors,
      iha ha0 hsqa, ihb hb0 hsqb]

lemma eulerPartial_sub_singSeries_le {Y : ℕ} (hY : 1 ≤ Y) (N : ℕ) :
    |eulerPartial N Y - singSeries N| ≤ 16384 / Real.sqrt (Y : ℝ) := by
  classical
  let P : Finset ℕ := (Icc 2 Y).filter Nat.Prime
  let f : Finset ℕ → ℕ := fun S => ∏ p ∈ S, p
  let T : Finset ℕ := P.powerset.image f
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp => (mem_filter.mp hp).2
  have hinj : Set.InjOn f (P.powerset : Set (Finset ℕ)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have h1 : ∀ p ∈ S₁, p.Prime := fun p hp => hP_prime p (mem_powerset.mp hS₁ hp)
    have h2 : ∀ p ∈ S₂, p.Prime := fun p hp => hP_prime p (mem_powerset.mp hS₂ hp)
    have := congrArg Nat.primeFactors heq
    rwa [primeFactors_prod_of_primes S₁ h1, primeFactors_prod_of_primes S₂ h2] at this
  have heuler_eq : (eulerPartial N Y : ℂ) = ∑ q ∈ T, coeff3 q N := by
    unfold eulerPartial
    rw [Complex.ofReal_prod]
    calc ∏ p ∈ P, (localFactor N p : ℂ)
        = ∏ p ∈ P, (1 + coeff3 p N) :=
          prod_congr rfl fun p hp => (one_add_coeff3_prime (hP_prime p hp) N).symm
      _ = ∑ S ∈ P.powerset, ∏ p ∈ S, coeff3 p N := Finset.prod_one_add P
      _ = ∑ S ∈ P.powerset, coeff3 (f S) N :=
          sum_congr rfl fun S hS =>
            (coeff3_prod_of_primes S (fun p hp => hP_prime p (mem_powerset.mp hS hp)) N).symm
      _ = ∑ q ∈ T, coeff3 q N :=
          (sum_image (f := fun q => coeff3 q N) (g := f) (fun x hx y hy h => hinj hx hy h)).symm
  have hT_pos : ∀ q ∈ T, 1 ≤ q := by
    intro q hq
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hq
    exact prod_pos fun p hp => (hP_prime p (mem_powerset.mp hS hp)).pos
  have hsq_mem : ∀ q ∈ Icc 1 Y, Squarefree q → q ∈ T := by
    intro q hq hsq
    have hq_pos : 0 < q := (mem_Icc.mp hq).1
    have hq_le : q ≤ Y := (mem_Icc.mp hq).2
    refine mem_image.mpr ⟨q.primeFactors, mem_powerset.mpr ?_,
      prod_primeFactors_eq_of_squarefree hq_pos hsq⟩
    intro p hp
    have hpr : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hdvd : p ∣ q := (Nat.mem_primeFactors.mp hp).2.1
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, (Nat.le_of_dvd hq_pos hdvd).trans hq_le⟩, hpr⟩
  have hdiff_eq : (∑ q ∈ T, coeff3 q N) - (∑ q ∈ Icc 1 Y, coeff3 q N) =
      ∑ q ∈ T \ Icc 1 Y, coeff3 q N := by
    have h1 : (∑ q ∈ T, coeff3 q N) =
        (∑ q ∈ T ∩ Icc 1 Y, coeff3 q N) + (∑ q ∈ T \ Icc 1 Y, coeff3 q N) := by
      have hf := (Finset.sum_filter_add_sum_filter_not T (fun q => q ∈ Icc 1 Y) (fun q => coeff3 q N)).symm
      have hi : T.filter (fun q => q ∈ Icc 1 Y) = T ∩ Icc 1 Y := by ext x; simp
      have hd : T.filter (fun q => q ∉ Icc 1 Y) = T \ Icc 1 Y := by ext x; simp
      rwa [hi, hd] at hf
    have h2 : (∑ q ∈ Icc 1 Y, coeff3 q N) = ∑ q ∈ T ∩ Icc 1 Y, coeff3 q N := by
      symm
      refine sum_subset inter_subset_right fun q hq hnot => ?_
      by_contra hne
      have hsq : Squarefree q := by
        by_contra hns
        exact hne (coeff3_eq_zero_of_not_squarefree (mem_Icc.mp hq).1 hns N)
      exact hnot (mem_inter.mpr ⟨hsq_mem q hq hsq, hq⟩)
    rw [h1, h2]
    ring
  let M : ℕ := max Y (T.sup id)
  have htail_sub : T \ Icc 1 Y ⊆ Ioc Y M := by
    intro q hq
    obtain ⟨hqT, hqnot⟩ := mem_sdiff.mp hq
    have hq1 : 1 ≤ q := hT_pos q hqT
    have hqgt : Y < q := by
      by_contra hle
      exact hqnot (mem_Icc.mpr ⟨hq1, not_lt.mp hle⟩)
    exact mem_Ioc.mpr ⟨hqgt, (Finset.le_sup (f := id) hqT).trans (le_max_right _ _)⟩
  have hdiff_bound : ‖(eulerPartial N Y : ℂ) - ∑ q ∈ Icc 1 Y, coeff3 q N‖ ≤
      8192 / Real.sqrt (Y : ℝ) := by
    rw [heuler_eq, hdiff_eq]
    calc ‖∑ q ∈ T \ Icc 1 Y, coeff3 q N‖
        ≤ ∑ q ∈ T \ Icc 1 Y, ‖coeff3 q N‖ := norm_sum_le _ _
      _ ≤ ∑ q ∈ Ioc Y M, ‖coeff3 q N‖ :=
          sum_le_sum_of_subset_of_nonneg htail_sub (fun _ _ _ => norm_nonneg _)
      _ ≤ ∑ q ∈ Ioc Y M, 4096 * (q : ℝ) ^ (-(3 : ℝ) / 2) :=
          sum_le_sum fun q hq => norm_coeff3_le (by have := (mem_Ioc.mp hq).1; omega) N
      _ = 4096 * ∑ q ∈ Ioc Y M, (q : ℝ) ^ (-(3 : ℝ) / 2) := (mul_sum _ _ _).symm
      _ ≤ 4096 * (2 / Real.sqrt (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Ioc_rpow_neg_three_halves_le hY (le_max_left _ _))
            (by norm_num)
      _ = 8192 / Real.sqrt (Y : ℝ) := by ring
  have htail := norm_sum_coeff3_sub_singSeries_le hY N
  have hcomb : ‖(eulerPartial N Y : ℂ) - (singSeries N : ℂ)‖ ≤ 16384 / Real.sqrt (Y : ℝ) := by
    calc ‖(eulerPartial N Y : ℂ) - (singSeries N : ℂ)‖
        ≤ ‖(eulerPartial N Y : ℂ) - ∑ q ∈ Icc 1 Y, coeff3 q N‖ +
          ‖(∑ q ∈ Icc 1 Y, coeff3 q N) - (singSeries N : ℂ)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 8192 / Real.sqrt (Y : ℝ) + 8192 / Real.sqrt (Y : ℝ) := add_le_add hdiff_bound htail
      _ = 16384 / Real.sqrt (Y : ℝ) := by ring
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hcomb
  exact hcomb

theorem tendsto_eulerPartial (N : ℕ) :
    Tendsto (eulerPartial N) atTop (nhds (singSeries N)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Tendsto (fun Y : ℕ => 16384 / Real.sqrt (Y : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (hlim.eventually_lt_const hε)
  refine ⟨max Y₀ 1, fun Y hY => ?_⟩
  rw [Real.dist_eq]
  exact (eulerPartial_sub_singSeries_le ((le_max_right _ _).trans hY) N).trans_lt
    (hY₀ Y ((le_max_left _ _).trans hY))

private lemma prod_Icc_three_lower (Y : ℕ) (hY : 2 ≤ Y) :
    ∏ k ∈ Icc 3 Y, (1 - 1 / (((k - 1 : ℕ) : ℝ) ^ 2)) =
      (1 / 2 : ℝ) * ((Y : ℝ) / ((Y : ℝ) - 1)) := by
  induction Y, hY using Nat.le_induction with
  | base =>
    have hempty : Icc 3 2 = ∅ := by decide
    rw [hempty, prod_empty]
    norm_num
  | succ m hm ih =>
    have hIcc : Icc 3 (m + 1) = insert (m + 1) (Icc 3 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : m + 1 ∉ Icc 3 m := by simp only [mem_Icc]; omega
    rw [hIcc, prod_insert hnot, ih]
    have hm1 : (m : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show 0 < m by omega).ne'
    have hsub : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
    rw [hsub]
    push_cast
    field_simp [hm0, hm1]
    ring

private lemma sum_Icc_three_upper (Y : ℕ) (hY : 2 ≤ Y) :
    ∑ k ∈ Icc 3 Y, (1 / (2 * (((k - 2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)))) =
      (1 / 2 : ℝ) - 1 / (2 * (((Y - 1 : ℕ) : ℝ))) := by
  induction Y, hY using Nat.le_induction with
  | base =>
    have hempty : Icc 3 2 = ∅ := by decide
    rw [hempty, sum_empty]
    norm_num
  | succ m hm ih =>
    have hIcc : Icc 3 (m + 1) = insert (m + 1) (Icc 3 m) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : m + 1 ∉ Icc 3 m := by simp only [mem_Icc]; omega
    rw [hIcc, sum_insert hnot, ih]
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show 0 < m by omega).ne'
    have hm1 : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show 0 < m - 1 by omega).ne'
    have hcast1 : ((m + 1 - 2 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show m + 1 - 2 = m - 1 by omega)
    have hcast2 : ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) := by simp
    have hdiff : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]; ring
    rw [hcast1, hcast2]
    field_simp [hm0, hm1]
    rw [hdiff]
    ring

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    have hfa := hf a (mem_insert_self a s)
    have hfga := hfg a (mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (mem_insert_of_mem hi)
    have hfgs : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (mem_insert_of_mem hi)
    exact mul_le_mul hfga (ih hfs hfgs) (prod_nonneg hfs) (hfa.trans hfga)

private lemma real_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  simpa using real_prod_le_prod s f (fun _ => 1) hf0 hf1

private lemma real_prod_le_of_subset {ι : Type*} [DecidableEq ι] {s t : Finset ι} (hst : s ⊆ t)
    (f : ι → ℝ) (hf1 : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← prod_sdiff hst]
  have hs_nn : 0 ≤ ∏ i ∈ s, f i := prod_nonneg fun i hi => by linarith [hf1 i (hst hi)]
  have hdiff_ge : 1 ≤ ∏ i ∈ t \ s, f i := by
    simpa using real_prod_le_prod (t \ s) (fun _ => 1) f (fun _ _ => zero_le_one)
      (fun i hi => hf1 i (mem_sdiff.mp hi).1)
  nlinarith

lemma eulerPartial_bounds_odd {N Y : ℕ} (hnd2 : ¬ 2 ∣ N) (hY : 2 ≤ Y) :
    (1 : ℝ) ≤ eulerPartial N Y ∧ eulerPartial N Y ≤ 4 := by
  have hsplit : (Icc 2 Y).filter Nat.Prime = insert 2 ((Icc 3 Y).filter Nat.Prime) := by
    ext p
    simp only [mem_filter, mem_Icc, mem_insert]
    constructor
    · rintro ⟨⟨hp2, hpY⟩, hpr⟩
      by_cases hp : p = 2
      · exact Or.inl hp
      · exact Or.inr ⟨⟨by omega, hpY⟩, hpr⟩
    · rintro (rfl | ⟨⟨hp3, hpY⟩, hpr⟩)
      · exact ⟨⟨le_rfl, hY⟩, Nat.prime_two⟩
      · exact ⟨⟨by omega, hpY⟩, hpr⟩
  have hnot2 : (2 : ℕ) ∉ (Icc 3 Y).filter Nat.Prime := by
    simp only [mem_filter, mem_Icc]; omega
  have hf2 : localFactor N 2 = 2 := by
    unfold localFactor
    rw [ite_eq_right hnd2]
    norm_num
  have heq : eulerPartial N Y = 2 * ∏ p ∈ (Icc 3 Y).filter Nat.Prime, localFactor N p := by
    unfold eulerPartial
    rw [hsplit, prod_insert hnot2, hf2]
  rw [heq]
  constructor
  · have hlow_step : ∀ k ∈ Icc 3 Y,
        0 < 1 - 1 / (((k - 1 : ℕ) : ℝ) ^ 2) ∧ 1 - 1 / (((k - 1 : ℕ) : ℝ) ^ 2) ≤ 1 := by
      intro k hk
      have hk3 : 3 ≤ k := (mem_Icc.mp hk).1
      have hkm1 : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k - 1 by omega)
      have hsq : (4 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      have hdiv_pos : 0 < 1 / (((k - 1 : ℕ) : ℝ) ^ 2) := by positivity
      have hdiv_le : 1 / (((k - 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 4 :=
        one_div_le_one_div_of_le (by norm_num) hsq
      exact ⟨by linarith, by linarith⟩
    have hprod_ge : ∏ k ∈ Icc 3 Y, (1 - 1 / (((k - 1 : ℕ) : ℝ) ^ 2)) ≤
        ∏ p ∈ (Icc 3 Y).filter Nat.Prime, localFactor N p := by
      have h1 : ∏ p ∈ (Icc 3 Y).filter Nat.Prime, (1 - 1 / (((p - 1 : ℕ) : ℝ) ^ 2)) ≤
          ∏ p ∈ (Icc 3 Y).filter Nat.Prime, localFactor N p := by
        refine real_prod_le_prod _ _ _ (fun p hp => (hlow_step p (mem_filter.mp hp).1).1.le) fun p hp => ?_
        unfold localFactor
        split_ifs
        · exact le_rfl
        · have : 0 ≤ 1 / (((p - 1 : ℕ) : ℝ) ^ 2) := by positivity
          have : 0 ≤ 1 / (((p - 1 : ℕ) : ℝ) ^ 3) := by positivity
          linarith
      have h2 : ∏ k ∈ Icc 3 Y, (1 - 1 / (((k - 1 : ℕ) : ℝ) ^ 2)) ≤
          ∏ p ∈ (Icc 3 Y).filter Nat.Prime, (1 - 1 / (((p - 1 : ℕ) : ℝ) ^ 2)) := by
        have hsdiff := prod_sdiff (filter_subset Nat.Prime (Icc 3 Y))
          (f := fun k => 1 - 1 / (((k - 1 : ℕ) : ℝ) ^ 2))
        rw [← hsdiff]
        have hcomp_le : ∏ k ∈ Icc 3 Y \ (Icc 3 Y).filter Nat.Prime,
            (1 - 1 / (((k - 1 : ℕ) : ℝ) ^ 2)) ≤ 1 :=
          real_prod_le_one _ _ (fun k hk => (hlow_step k (mem_sdiff.mp hk).1).1.le)
            (fun k hk => (hlow_step k (mem_sdiff.mp hk).1).2)
        have hpr_nn : 0 ≤ ∏ p ∈ (Icc 3 Y).filter Nat.Prime,
            (1 - 1 / (((p - 1 : ℕ) : ℝ) ^ 2)) :=
          prod_nonneg fun p hp => (hlow_step p (mem_filter.mp hp).1).1.le
        calc (∏ k ∈ Icc 3 Y \ (Icc 3 Y).filter Nat.Prime,
                (1 - 1 / (((k - 1 : ℕ) : ℝ) ^ 2))) *
              (∏ p ∈ (Icc 3 Y).filter Nat.Prime,
                (1 - 1 / (((p - 1 : ℕ) : ℝ) ^ 2)))
            ≤ 1 * ∏ p ∈ (Icc 3 Y).filter Nat.Prime,
                (1 - 1 / (((p - 1 : ℕ) : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_right hcomp_le hpr_nn
          _ = _ := one_mul _
      exact h2.trans h1
    rw [prod_Icc_three_lower Y hY] at hprod_ge
    have hY_ge2 : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    have hfrac : (1 : ℝ) ≤ (Y : ℝ) / ((Y : ℝ) - 1) :=
      (one_le_div (by linarith)).mpr (by linarith)
    linarith
  · have hup_step : ∀ k ∈ Icc 3 Y,
        1 ≤ 1 + 1 / (((k - 1 : ℕ) : ℝ) ^ 3) ∧
        1 + 1 / (((k - 1 : ℕ) : ℝ) ^ 3) ≤
          Real.exp (1 / (2 * (((k - 2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)))) := by
      intro k hk
      have hk3 : 3 ≤ k := (mem_Icc.mp hk).1
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
      have hkm2_pos : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 2 by omega)
      have hkm2_eq : ((k - 2 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 1 ≤ k)]
        push_cast; ring
      have hpoly : 2 * (((k - 2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)) ≤ ((k - 1 : ℕ) : ℝ) ^ 3 := by
        rw [hkm2_eq]
        nlinarith [sq_nonneg (((k - 1 : ℕ) : ℝ) - 1)]
      have hdiv_le : 1 / (((k - 1 : ℕ) : ℝ) ^ 3) ≤
          1 / (2 * (((k - 2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ))) :=
        one_div_le_one_div_of_le (by positivity) hpoly
      have hterm_nn : 0 ≤ 1 / (((k - 1 : ℕ) : ℝ) ^ 3) := by positivity
      refine ⟨by linarith, ?_⟩
      calc 1 + 1 / (((k - 1 : ℕ) : ℝ) ^ 3)
          ≤ Real.exp (1 / (((k - 1 : ℕ) : ℝ) ^ 3)) := by
            linarith [Real.add_one_le_exp (1 / (((k - 1 : ℕ) : ℝ) ^ 3))]
        _ ≤ Real.exp (1 / (2 * (((k - 2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)))) :=
            Real.exp_le_exp.mpr hdiv_le
    have hlf_nn : ∀ p ∈ (Icc 3 Y).filter Nat.Prime, 0 ≤ localFactor N p := by
      intro p hp
      have hp3 : 3 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
      have hpm1 : (2 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ p - 1 by omega)
      have hsq : (4 : ℝ) ≤ ((p - 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      unfold localFactor
      split_ifs
      · have : 1 / (((p - 1 : ℕ) : ℝ) ^ 2) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hsq
        linarith
      · positivity
    have hprod_le : ∏ p ∈ (Icc 3 Y).filter Nat.Prime, localFactor N p ≤
        Real.exp (1 / 2) := by
      calc ∏ p ∈ (Icc 3 Y).filter Nat.Prime, localFactor N p
          ≤ ∏ p ∈ (Icc 3 Y).filter Nat.Prime, (1 + 1 / (((p - 1 : ℕ) : ℝ) ^ 3)) := by
            refine real_prod_le_prod _ _ _ hlf_nn fun p hp => ?_
            unfold localFactor
            split_ifs
            · have : 0 ≤ 1 / (((p - 1 : ℕ) : ℝ) ^ 2) := by positivity
              have : 0 ≤ 1 / (((p - 1 : ℕ) : ℝ) ^ 3) := by positivity
              linarith
            · exact le_rfl
        _ ≤ ∏ k ∈ Icc 3 Y, (1 + 1 / (((k - 1 : ℕ) : ℝ) ^ 3)) :=
            real_prod_le_of_subset (filter_subset Nat.Prime (Icc 3 Y)) _
              fun k hk => (hup_step k hk).1
        _ ≤ ∏ k ∈ Icc 3 Y, Real.exp (1 / (2 * (((k - 2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)))) :=
            real_prod_le_prod _ _ _ (fun k hk => by linarith [(hup_step k hk).1])
              (fun k hk => (hup_step k hk).2)
        _ = Real.exp (∑ k ∈ Icc 3 Y, 1 / (2 * (((k - 2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)))) :=
            (Real.exp_sum _ _).symm
        _ = Real.exp ((1 / 2 : ℝ) - 1 / (2 * (((Y - 1 : ℕ) : ℝ)))) := by
            rw [sum_Icc_three_upper Y hY]
        _ ≤ Real.exp (1 / 2) := by
            apply Real.exp_le_exp.mpr
            have : 0 ≤ 1 / (2 * (((Y - 1 : ℕ) : ℝ))) := by positivity
            linarith
    have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
        rw [sq, ← Real.exp_add]
        norm_num
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    linarith

theorem singSeries_bounds_odd {N : ℕ} (hnd2 : ¬ 2 ∣ N) :
    (1 : ℝ) / 2 ≤ singSeries N ∧ singSeries N ≤ 4 := by
  have ht := tendsto_eulerPartial N
  have hlo : (1 : ℝ) ≤ singSeries N :=
    ge_of_tendsto ht (eventually_atTop.mpr ⟨2, fun Y hY => (eulerPartial_bounds_odd hnd2 hY).1⟩)
  have hhi : singSeries N ≤ 4 :=
    le_of_tendsto ht (eventually_atTop.mpr ⟨2, fun Y hY => (eulerPartial_bounds_odd hnd2 hY).2⟩)
  exact ⟨by linarith, hhi⟩

end

end Conjectures.Goldbach.Vinogradov1937ThreePrimesAsymptotic
