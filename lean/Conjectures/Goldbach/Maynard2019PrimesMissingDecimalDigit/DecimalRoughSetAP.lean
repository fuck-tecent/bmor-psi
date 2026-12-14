import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalSelbergAP
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeIIBoxCore
import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalHarmanSieveLower
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Rough-Integer Counting, Reciprocal Sums, and Uniform AP Equidistribution

Pure Mathlib (`Mathlib.NumberTheory.LSeries.WeakPNT`) + Selberg sieve (`DecimalSelbergAP`):
1. `roughSet N z` and exact identity `siftSet Y d z = roughSet ((Y - 1) / d) z`.
2. `sum_roughSet_erase_one`: unique largest-prime-factor decomposition `n = m * p`.
3. `card_roughSet_le` and `sum_inv_roughSet_le`: uniform `O(N / k)` count and `O(1)` reciprocal sum.
4. `eventually_prime_Icc_modEq_approx`, `eventually_prime_Icc_upper`, `eventually_prime_Icc_scaled_approx`.
5. `roughSet_modEq_asymp`: uniform equidistribution of `roughSet N z` mod any fixed `q ≥ 1`.
-/

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators Topology
open Filter

section RoughSetCore

/-- Decidable `z`-roughness predicate via `n.primeFactors`. -/
def isRoughPF (z n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, z ≤ p

instance instDecidableIsRoughPF (z n : ℕ) : Decidable (isRoughPF z n) := by
  unfold isRoughPF; infer_instance

lemma isRoughPF_iff_dvd {z n : ℕ} (hn : n ≠ 0) :
    isRoughPF z n ↔ ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p := by
  unfold isRoughPF
  constructor
  · intro h p hpp hpn; exact h p (Nat.mem_primeFactors.mpr ⟨hpp, hpn, hn⟩)
  · intro h p hp; rcases Nat.mem_primeFactors.mp hp with ⟨hpp, hpn, _⟩; exact h p hpp hpn

/-- The set of `z`-rough positive integers up to `N`. -/
def roughSet (N z : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter (isRoughPF z)

lemma mem_roughSet {N z n : ℕ} :
    n ∈ roughSet N z ↔ 1 ≤ n ∧ n ≤ N ∧ ∀ p : ℕ, p.Prime → p ∣ n → z ≤ p := by
  simp only [roughSet, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hn1, hnN⟩, hr⟩
    exact ⟨hn1, hnN, (isRoughPF_iff_dvd (by omega)).mp hr⟩
  · rintro ⟨hn1, hnN, hr⟩
    exact ⟨⟨hn1, hnN⟩, (isRoughPF_iff_dvd (by omega)).mpr hr⟩

/-- Exact identification `siftSet Y d z = roughSet ((Y - 1) / d) z` for `Y ≥ 1, d ≥ 1`. -/
lemma siftSet_eq_roughSet {Y d z : ℕ} (hY : 1 ≤ Y) (hd : 1 ≤ d) :
    siftSet Y d z = roughSet ((Y - 1) / d) z := by
  ext n
  rw [mem_siftSet, mem_roughSet]
  constructor
  · rintro ⟨hn1, _, hlt, hrough⟩
    refine ⟨hn1, ?_, hrough⟩
    exact (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; omega)
  · rintro ⟨hn1, hle, hrough⟩
    have hmul : d * n ≤ Y - 1 := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hle
    have hn_le_dn : n ≤ d * n := Nat.le_mul_of_pos_left n hd
    exact ⟨hn1, by omega, by omega, hrough⟩

/-- Maximum prime factor of `n` (equals `0` when `n ≤ 1`). -/
def maxPrimeFactor (n : ℕ) : ℕ :=
  n.primeFactors.sup id

lemma maxPrimeFactor_le_of_dvd {m n : ℕ} (hn : n ≠ 0) (hdvd : m ∣ n) :
    maxPrimeFactor m ≤ maxPrimeFactor n := by
  unfold maxPrimeFactor
  exact Finset.sup_mono (Nat.primeFactors_mono hdvd hn)

lemma dvd_le_maxPrimeFactor {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n) :
    p ≤ maxPrimeFactor n := by
  unfold maxPrimeFactor
  exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩)

lemma maxPrimeFactor_mem_primeFactors {n : ℕ} (hn : 2 ≤ n) :
    maxPrimeFactor n ∈ n.primeFactors := by
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  obtain ⟨p, hp, hmax⟩ := Finset.exists_mem_eq_sup n.primeFactors hne id
  unfold maxPrimeFactor; rw [hmax]; exact hp

lemma maxPrimeFactor_prime {n : ℕ} (hn : 2 ≤ n) : (maxPrimeFactor n).Prime :=
  Nat.prime_of_mem_primeFactors (maxPrimeFactor_mem_primeFactors hn)

lemma maxPrimeFactor_dvd {n : ℕ} (hn : 2 ≤ n) : maxPrimeFactor n ∣ n :=
  Nat.dvd_of_mem_primeFactors (maxPrimeFactor_mem_primeFactors hn)

lemma maxPrimeFactor_mul_prime {m p : ℕ} (hm : 1 ≤ m) (hp : p.Prime)
    (hmp : maxPrimeFactor m ≤ p) :
    maxPrimeFactor (m * p) = p := by
  have hne : m * p ≠ 0 := Nat.mul_ne_zero (by omega) hp.ne_zero
  apply le_antisymm
  · unfold maxPrimeFactor
    rw [Finset.sup_le_iff]
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    rcases hq.1.dvd_mul.mp hq.2.1 with hqm | hqp
    · exact (dvd_le_maxPrimeFactor (by omega) hq.1 hqm).trans hmp
    · exact ((Nat.prime_dvd_prime_iff_eq hq.1 hp).mp hqp).le
  · exact dvd_le_maxPrimeFactor hne hp (dvd_mul_left p m)

/-- Unique largest-prime-factor decomposition on `(roughSet N z).erase 1`:
`n = m * p` with `m ∈ roughSet (N / z) z` and `p` prime in `[max z (maxPrimeFactor m), N / m]`. -/
theorem sum_roughSet_erase_one {α : Type*} [AddCommMonoid α] {N z : ℕ} (hz : 2 ≤ z) (f : ℕ → α) :
    ∑ n ∈ (roughSet N z).erase 1, f n =
      ∑ m ∈ roughSet (N / z) z,
        ∑ p ∈ (Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime, f (m * p) := by
  have hsig :
      ∑ m ∈ roughSet (N / z) z,
        ∑ p ∈ (Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime, f (m * p) =
      ∑ x ∈ (roughSet (N / z) z).sigma (fun m => (Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime),
        f (x.1 * x.2) :=
    (Finset.sum_sigma (roughSet (N / z) z)
      (fun m => (Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime)
      (fun x => f (x.1 * x.2))).symm
  rw [hsig]
  refine (Finset.sum_bij (fun (x : Σ _ : ℕ, ℕ) _ => x.1 * x.2) ?_ ?_ ?_ ?_).symm
  · rintro ⟨m, p⟩ hx
    rcases Finset.mem_sigma.mp hx with ⟨hm, hp⟩
    rcases mem_roughSet.mp hm with ⟨hm1, _, hm_r⟩
    rcases Finset.mem_filter.mp hp with ⟨hpI, hpp⟩
    rcases Finset.mem_Icc.mp hpI with ⟨hp_lo, hp_hi⟩
    refine Finset.mem_erase.mpr ⟨?_, mem_roughSet.mpr ⟨?_, ?_, ?_⟩⟩
    · have : 2 ≤ p := hpp.two_le; nlinarith
    · exact Nat.mul_pos hm1 hpp.pos
    · rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hp_hi
    · intro q hqp hqd
      rcases hqp.dvd_mul.mp hqd with hqm | hqdp
      · exact hm_r q hqp hqm
      · rw [(Nat.prime_dvd_prime_iff_eq hqp hpp).mp hqdp]
        exact (le_max_left z _).trans hp_lo
  · rintro ⟨m₁, p₁⟩ hx₁ ⟨m₂, p₂⟩ hx₂ heq
    rcases Finset.mem_sigma.mp hx₁ with ⟨hm₁, hp₁⟩
    rcases Finset.mem_sigma.mp hx₂ with ⟨hm₂, hp₂⟩
    have hm₁_1 : 1 ≤ m₁ := (mem_roughSet.mp hm₁).1
    have hm₂_1 : 1 ≤ m₂ := (mem_roughSet.mp hm₂).1
    have hp₁_p : p₁.Prime := (Finset.mem_filter.mp hp₁).2
    have hp₂_p : p₂.Prime := (Finset.mem_filter.mp hp₂).2
    have hmp₁ : maxPrimeFactor m₁ ≤ p₁ := (le_max_right z _).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₁).1).1
    have hmp₂ : maxPrimeFactor m₂ ≤ p₂ := (le_max_right z _).trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₂).1).1
    have hp_eq : p₁ = p₂ := by
      have h1 := maxPrimeFactor_mul_prime hm₁_1 hp₁_p hmp₁
      have h2 := maxPrimeFactor_mul_prime hm₂_1 hp₂_p hmp₂
      dsimp at heq
      rw [← h1, heq, h2]
    subst hp_eq
    have hm_eq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_right hp₁_p.pos heq
    subst hm_eq; rfl
  · intro n hn
    rcases Finset.mem_erase.mp hn with ⟨hne1, hnr⟩
    rcases mem_roughSet.mp hnr with ⟨hn1, hnN, hrough⟩
    have hn2 : 2 ≤ n := by omega
    set p : ℕ := maxPrimeFactor n
    have hpp : p.Prime := maxPrimeFactor_prime hn2
    have hpd : p ∣ n := maxPrimeFactor_dvd hn2
    set m : ℕ := n / p
    have hmp_eq : m * p = n := Nat.div_mul_cancel hpd
    have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hpp.pos
    have hpz : z ≤ p := hrough p hpp hpd
    refine ⟨⟨m, p⟩, Finset.mem_sigma.mpr ⟨mem_roughSet.mpr ⟨hm1, ?_, ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hpp⟩⟩, hmp_eq⟩
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr ((Nat.mul_le_mul_left m hpz).trans (hmp_eq.le.trans hnN))
    · intro q hqp hqm
      exact hrough q hqp (dvd_trans hqm ⟨p, hmp_eq.symm⟩)
    · exact max_le hpz (maxPrimeFactor_le_of_dvd (by omega) ⟨p, hmp_eq.symm⟩)
    · exact (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by rw [mul_comm, hmp_eq]; exact hnN)
  · intro _ _; rfl

/-- Elementary helper: `2 * k ≤ (10^k)^(1/5000)` for `k ≥ 500000`. -/
lemma two_mul_le_pow10_four_hundredths {k : ℕ} (hk : 500000 ≤ k) :
    2 * (k : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 5000) := by
  have hXeq : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 5000) = Real.exp (((k : ℝ) / 5000) * Real.log 10) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
    congr 1; ring
  rw [hXeq]
  have hlog10 : (2 : ℝ) ≤ Real.log 10 := two_le_log_ten
  have hpow4 : ((k : ℝ) / 10000) ^ 4 ≤ Real.exp (((k : ℝ) / 5000) * Real.log 10) := by
    have h1 : (k : ℝ) / 10000 ≤ Real.exp ((k : ℝ) / 10000) := by linarith [Real.add_one_le_exp ((k : ℝ) / 10000)]
    calc ((k : ℝ) / 10000) ^ 4 ≤ (Real.exp ((k : ℝ) / 10000)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = Real.exp ((k : ℝ) / 2500) := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      _ ≤ Real.exp (((k : ℝ) / 5000) * Real.log 10) :=
          Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  have hk500k : (500000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hge50 : (50 : ℝ) ≤ (k : ℝ) / 10000 := by linarith
  have hcub : (125000 : ℝ) ≤ ((k : ℝ) / 10000) ^ 3 := by
    calc (125000 : ℝ) = (50 : ℝ) ^ 3 := by norm_num
      _ ≤ ((k : ℝ) / 10000) ^ 3 := pow_le_pow_left₀ (by norm_num) hge50 3
  have h2k : 2 * (k : ℝ) ≤ ((k : ℝ) / 10000) ^ 4 := by
    have hrew : ((k : ℝ) / 10000) ^ 4 = ((k : ℝ) / 10000) ^ 3 * ((k : ℝ) / 10000) := by ring
    rw [hrew]; nlinarith
  linarith only [h2k, hpow4]

/-- Uniform Selberg upper bound on `z`-rough integers in `[A, B]` for `k ≥ 500000`, `z ≥ (10^k)^(1/2500)`,
`1 ≤ A ≤ B`. -/
lemma card_rough_Icc_uniform_le {k z A B : ℕ} (hk : 500000 ≤ k)
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ)) (hA1 : 1 ≤ A) (hAB : A ≤ B) :
    (((Finset.Icc A B).filter (isRoughPF z)).card : ℝ) ≤
      100000 * ((B - A + 1 : ℕ) : ℝ) / (k : ℝ) + ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 5000) := by
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  have hXpos : 0 < X := by dsimp [X]; positivity
  set D : ℕ := ⌊X ^ ((1 : ℝ) / 10000)⌋₊
  have hk500kR : (500000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hX10k_ge : (1000 : ℝ) ≤ X ^ ((1 : ℝ) / 10000) := by
    have hXeq : X ^ ((1 : ℝ) / 10000) = (10 : ℝ) ^ ((k : ℝ) / 10000) := by
      dsimp [X]; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1; ring
    rw [hXeq]
    calc (1000 : ℝ) = (10 : ℝ) ^ (3 : ℝ) := by norm_num
      _ ≤ (10 : ℝ) ^ ((k : ℝ) / 10000) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [hk500kR])
  have hD_ge1000 : 1000 ≤ D := Nat.le_floor hX10k_ge
  have hD_pos : 1 ≤ D := by omega
  have hD_le : (D : ℝ) ≤ X ^ ((1 : ℝ) / 10000) := Nat.floor_le (by positivity)
  have hD_lt_z : D < z := by
    have hXgt1 : (1 : ℝ) < X := by
      dsimp [X]; exact_mod_cast (by have : 10 ^ 1 ≤ 10 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega); omega : 1 < 10 ^ k)
    have h1 : X ^ ((1 : ℝ) / 10000) < X ^ ((1 : ℝ) / 2500) :=
      Real.rpow_lt_rpow_of_exponent_lt hXgt1 (by norm_num)
    exact_mod_cast lt_of_le_of_lt hD_le (lt_of_lt_of_le h1 hz)
  have hG_ge : (k : ℝ) / 100000 ≤ selbergG 10 D := by
    have h1 := selbergG_ge_log (q := 10) (D := D) (by norm_num) (by omega)
    have hD_ge_half : X ^ ((1 : ℝ) / 10000) / 2 ≤ (D : ℝ) := by
      have hlt := Nat.lt_floor_add_one (X ^ ((1 : ℝ) / 10000))
      dsimp [D]; linarith only [hlt, hX10k_ge]
    have hD10_ge : (10 : ℝ) ^ ((k : ℝ) / 20000) ≤ (D : ℝ) / 10 := by
      have hXeq : X ^ ((1 : ℝ) / 10000) = (10 : ℝ) ^ ((k : ℝ) / 20000) * (10 : ℝ) ^ ((k : ℝ) / 20000) := by
        dsimp [X]; rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; ring
      have h20 : (20 : ℝ) ≤ (10 : ℝ) ^ ((k : ℝ) / 20000) := by
        have hsq : (20 : ℝ) ^ 2 ≤ ((10 : ℝ) ^ ((k : ℝ) / 20000)) ^ 2 := by
          rw [← Real.rpow_natCast ((10 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num)]
          have hexp : (3 : ℝ) ≤ (k : ℝ) / 20000 * ((2 : ℕ) : ℝ) := by push_cast; linarith only [hk500kR]
          calc (20 : ℝ) ^ 2 = 400 := by norm_num
            _ ≤ (10 : ℝ) ^ (3 : ℝ) := by norm_num
            _ ≤ (10 : ℝ) ^ (((k : ℝ) / 20000) * (2 : ℕ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) ((k : ℝ) / 20000)]
      have hmul : 20 * (10 : ℝ) ^ ((k : ℝ) / 20000) ≤ X ^ ((1 : ℝ) / 10000) := by
        rw [hXeq]; exact mul_le_mul_of_nonneg_right h20 (by positivity)
      linarith only [hD_ge_half, hmul]
    have hlog10 := two_le_log_ten
    have hlogD : (k : ℝ) / 10000 ≤ Real.log ((D : ℝ) / 10) := by
      have h2 := Real.log_le_log (by positivity) hD10_ge
      rw [Real.log_rpow (by norm_num)] at h2
      nlinarith only [h2, hlog10, Nat.cast_nonneg (α := ℝ) k]
    have hdiv : ((k : ℝ) / 10000) / 10 ≤ Real.log ((D : ℝ) / 10) / 10 :=
      div_le_div_of_nonneg_right hlogD (by norm_num)
    have hcast10 : ((10 : ℕ) : ℝ) = 10 := by norm_num
    rw [hcast10] at h1
    linarith only [h1, hdiv]
  have hcard := card_rough_Icc_le hD_pos hD_lt_z hAB ((Finset.Icc A B).filter (isRoughPF z)) (fun n hn => by
    rcases Finset.mem_filter.mp hn with ⟨hnI, hr⟩
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hnI).1; omega
    exact ⟨hnI, (isRoughPF_iff_dvd hn0).mp hr⟩)
  have hinvG : ((B - A + 1 : ℕ) : ℝ) / selbergG 10 D ≤ 100000 * ((B - A + 1 : ℕ) : ℝ) / (k : ℝ) := by
    calc ((B - A + 1 : ℕ) : ℝ) / selbergG 10 D
        ≤ ((B - A + 1 : ℕ) : ℝ) / ((k : ℝ) / 100000) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hG_ge
      _ = 100000 * ((B - A + 1 : ℕ) : ℝ) / (k : ℝ) := by ring
  have hD2 : (D : ℝ) ^ 2 ≤ X ^ ((1 : ℝ) / 5000) := by
    calc (D : ℝ) ^ 2 ≤ (X ^ ((1 : ℝ) / 10000)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le 2
      _ = X ^ ((1 : ℝ) / 5000) := by
          rw [← Real.rpow_natCast (X ^ _), ← Real.rpow_mul hXpos.le]; congr 1; norm_num
  linarith only [hcard, hinvG, hD2]

/-- Uniform cardinality upper bound `|(roughSet N z)| ≤ 1 + 100001 * N / k` for `k ≥ 500000`, `z ≥ X^(1/2500)`. -/
theorem card_roughSet_le {k z N : ℕ} (hk : 500000 ≤ k)
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ)) :
    ((roughSet N z).card : ℝ) ≤ 1 + 100001 * (N : ℝ) / (k : ℝ) := by
  by_cases hNz : N < z
  · have hsub : roughSet N z ⊆ {1} := by
      intro n hn
      rcases mem_roughSet.mp hn with ⟨hn1, hnN, hrough⟩
      rw [Finset.mem_singleton]
      by_contra hne1
      obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hne1
      have hpz := hrough p hpp hpd
      have hpn := Nat.le_of_dvd (by omega) hpd
      omega
    have hR : ((roughSet N z).card : ℝ) ≤ 1 := by exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
    have hnn : 0 ≤ 100001 * (N : ℝ) / (k : ℝ) := by positivity
    linarith only [hR, hnn]
  · push Not at hNz
    have h1N : 1 ≤ N := by
      have hz1 : (1 : ℝ) ≤ (z : ℝ) :=
        (Real.one_le_rpow (by exact_mod_cast Nat.one_le_pow k 10 (by norm_num)) (by norm_num)).trans hz
      have : 1 ≤ z := by exact_mod_cast hz1
      omega
    have hc := card_rough_Icc_uniform_le hk hz (le_refl 1) h1N
    have hlen : ((N - 1 + 1 : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel h1N
    rw [hlen] at hc
    have hX2_le : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 5000) ≤ (N : ℝ) / (k : ℝ) := by
      set X : ℝ := ((10 ^ k : ℕ) : ℝ)
      have hXpos : 0 < X := by dsimp [X]; positivity
      have hk_le : (k : ℝ) ≤ X ^ ((1 : ℝ) / 5000) := by
        have h2 := two_mul_le_pow10_four_hundredths hk
        linarith only [h2, Nat.cast_nonneg (α := ℝ) k]
      rw [le_div_iff₀ (by exact_mod_cast (show 0 < k by omega) : (0 : ℝ) < (k : ℝ))]
      have hmul : X ^ ((1 : ℝ) / 5000) * (k : ℝ) ≤ X ^ ((1 : ℝ) / 2500) := by
        calc X ^ ((1 : ℝ) / 5000) * (k : ℝ) ≤ X ^ ((1 : ℝ) / 5000) * X ^ ((1 : ℝ) / 5000) :=
              mul_le_mul_of_nonneg_left hk_le (by positivity)
          _ = X ^ ((1 : ℝ) / 2500) := by rw [← Real.rpow_add hXpos]; congr 1; norm_num
      exact hmul.trans (hz.trans (by exact_mod_cast hNz))
    change (((Finset.Icc 1 N).filter (isRoughPF z)).card : ℝ) ≤ _
    have h100001 : 100000 * (N : ℝ) / (k : ℝ) + (N : ℝ) / (k : ℝ) = 100001 * (N : ℝ) / (k : ℝ) := by ring
    linarith only [hc, hX2_le, h100001]

/-- Uniform `O(1)` bound on the reciprocal sum `∑ m ∈ roughSet N z, 1 / m ≤ 1000000`
for `k ≥ 500000`, `z ≥ (10^k)^(1/2500)`, `N ≤ 10^k`. -/
theorem sum_inv_roughSet_le {k z N : ℕ} (hk : 500000 ≤ k)
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ)) (hN : N ≤ 10 ^ k) :
    ∑ m ∈ roughSet N z, (1 : ℝ) / (m : ℝ) ≤ 1000000 := by
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  have hXpos : 0 < X := by dsimp [X]; positivity
  let block : ℕ → Finset ℕ := fun j =>
    if z ≤ 2 ^ (j + 1) then (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (isRoughPF z) else ∅
  have hcover : roughSet N z ⊆ insert 1 ((Finset.range (4 * k)).biUnion block) := by
    intro m hm
    rcases mem_roughSet.mp hm with ⟨hm1, hmN, hrough⟩
    by_cases hm_eq : m = 1
    · subst hm_eq; exact Finset.mem_insert_self 1 _
    · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨Nat.log 2 m, Finset.mem_range.mpr ?_, ?_⟩)
      · have h10_lt : 10 ^ k < 2 ^ (4 * k) := by
          rw [pow_mul, show (2 : ℕ) ^ 4 = 16 by norm_num]
          exact Nat.pow_lt_pow_left (by norm_num) (by omega)
        exact Nat.log_lt_of_lt_pow (by omega) (lt_of_le_of_lt (hmN.trans hN) h10_lt)
      · have hm_ge_z : z ≤ m := by
          obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd hm_eq
          exact (hrough p hpp hpd).trans (Nat.le_of_dvd (by omega) hpd)
        have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
        have hz_le : z ≤ 2 ^ (Nat.log 2 m + 1) := by omega
        dsimp [block]; simp only [hz_le, ↓reduceIte, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.pow_log_le_self 2 (by omega), by omega⟩, (isRoughPF_iff_dvd (by omega)).mpr hrough⟩
  have h1 : ∑ m ∈ roughSet N z, (1 : ℝ) / (m : ℝ) ≤
      1 + ∑ j ∈ Finset.range (4 * k), ∑ m ∈ block j, (1 : ℝ) / (m : ℝ) := by
    calc ∑ m ∈ roughSet N z, (1 : ℝ) / (m : ℝ)
        ≤ ∑ m ∈ insert 1 ((Finset.range (4 * k)).biUnion block), (1 : ℝ) / (m : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ => by positivity
      _ ≤ (1 : ℝ) / (1 : ℝ) + ∑ m ∈ (Finset.range (4 * k)).biUnion block, (1 : ℝ) / (m : ℝ) := by
          by_cases h1in : (1 : ℕ) ∈ (Finset.range (4 * k)).biUnion block
          · rw [Finset.insert_eq_of_mem h1in]; linarith
          · rw [Finset.sum_insert h1in]; simp
      _ ≤ 1 + ∑ j ∈ Finset.range (4 * k), ∑ m ∈ block j, (1 : ℝ) / (m : ℝ) := by
          rw [div_one]
          linarith [sum_biUnion_le_sum_sum (Finset.range (4 * k)) block
            (fun m => (1 : ℝ) / (m : ℝ)) (fun _ => by positivity)]
  have hblock : ∀ j ∈ Finset.range (4 * k), ∑ m ∈ block j, (1 : ℝ) / (m : ℝ) ≤ 200000 / (k : ℝ) := by
    intro j _
    dsimp [block]; split_ifs with hjz
    · set S := (Finset.Icc (2 ^ j) (2 ^ (j + 1) - 1)).filter (isRoughPF z)
      have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
      have hpt : ∀ m ∈ S, (1 : ℝ) / (m : ℝ) ≤ 1 / ((2 ^ j : ℕ) : ℝ) := fun m hm =>
        one_div_le_one_div_of_le h2j_pos (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1)
      have hsum_le : ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ≤ (S.card : ℝ) / ((2 ^ j : ℕ) : ℝ) := by
        calc ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ≤ ∑ _m ∈ S, (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) := Finset.sum_le_sum hpt
          _ = (S.card : ℝ) / ((2 ^ j : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
      have h2j_ge1 : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
      have hAB : 2 ^ j ≤ 2 ^ (j + 1) - 1 := by rw [pow_succ]; omega
      have hcard := card_rough_Icc_uniform_le hk hz h2j_ge1 hAB
      have hlen : 2 ^ (j + 1) - 1 - 2 ^ j + 1 = 2 ^ j := by rw [pow_succ]; omega
      rw [hlen] at hcard
      have hX2_le : X ^ ((1 : ℝ) / 5000) ≤ ((2 ^ j : ℕ) : ℝ) / (k : ℝ) := by
        have h2j_ge : (z : ℝ) / 2 ≤ ((2 ^ j : ℕ) : ℝ) := by
          have : (z : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hjz
          rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat] at this; linarith
        have hk_le : 2 * (k : ℝ) ≤ X ^ ((1 : ℝ) / 5000) := two_mul_le_pow10_four_hundredths hk
        rw [le_div_iff₀ (by exact_mod_cast (show 0 < k by omega) : (0 : ℝ) < (k : ℝ))]
        have hmul : 2 * (X ^ ((1 : ℝ) / 5000) * (k : ℝ)) ≤ X ^ ((1 : ℝ) / 2500) := by
          calc 2 * (X ^ ((1 : ℝ) / 5000) * (k : ℝ)) = X ^ ((1 : ℝ) / 5000) * (2 * (k : ℝ)) := by ring
            _ ≤ X ^ ((1 : ℝ) / 5000) * X ^ ((1 : ℝ) / 5000) := mul_le_mul_of_nonneg_left hk_le (by positivity)
            _ = X ^ ((1 : ℝ) / 2500) := by rw [← Real.rpow_add hXpos]; congr 1; norm_num
        linarith only [hmul, hz, h2j_ge]
      have hS_le : (S.card : ℝ) ≤ 100001 * ((2 ^ j : ℕ) : ℝ) / (k : ℝ) := by
        have h100001 : 100000 * ((2 ^ j : ℕ) : ℝ) / (k : ℝ) + ((2 ^ j : ℕ) : ℝ) / (k : ℝ) =
            100001 * ((2 ^ j : ℕ) : ℝ) / (k : ℝ) := by ring
        linarith only [hcard, hX2_le, h100001]
      calc ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ≤ (S.card : ℝ) / ((2 ^ j : ℕ) : ℝ) := hsum_le
        _ ≤ (100001 * ((2 ^ j : ℕ) : ℝ) / (k : ℝ)) / ((2 ^ j : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hS_le h2j_pos.le
        _ = 100001 / (k : ℝ) := by field_simp [h2j_pos.ne']
        _ ≤ 200000 / (k : ℝ) := div_le_div_of_nonneg_right (by norm_num) (by positivity)
    · simp; positivity
  have hsum2 : ∑ j ∈ Finset.range (4 * k), ∑ m ∈ block j, (1 : ℝ) / (m : ℝ) ≤ 800000 := by
    calc _ ≤ ∑ _j ∈ Finset.range (4 * k), (200000 / (k : ℝ)) := Finset.sum_le_sum hblock
      _ = ((4 * k : ℕ) : ℝ) * (200000 / (k : ℝ)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = 800000 := by
          have hkpos : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
          push_cast; field_simp [hkpos]; ring
  linarith only [h1, hsum2]

end RoughSetCore

section PrimeAPHelpers

/-- Helper: `#((Finset.Icc 1 M).filter Nat.Prime) = Nat.primeCounting M`. -/
lemma card_Icc_prime_eq_primeCounting (M : ℕ) :
    ((Finset.Icc 1 M).filter Nat.Prime).card = Nat.primeCounting M := by
  rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
  congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, hpy⟩, hp⟩; exact ⟨by omega, hp⟩
  · rintro ⟨hpy, hp⟩; exact ⟨⟨hp.one_le, by omega⟩, hp⟩

/-- Uniform PNT-in-AP approximation over all coprime residues modulo a fixed `q ≥ 1`. -/
lemma eventually_prime_Icc_modEq_approx {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y₀ : ℕ, 4 ≤ Y₀ ∧
      ∀ a : ℕ, Nat.Coprime a q → ∀ y : ℕ, Y₀ ≤ y →
        |(((Finset.Icc 1 y).filter (fun p => p.Prime ∧ p ≡ a [MOD q])).card : ℝ) -
            (1 / (Nat.totient q : ℝ)) * (((Finset.Icc 1 y).filter Nat.Prime).card : ℝ)| ≤
          ε * (y : ℝ) / Real.log (y : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  have hpnt_all : Tendsto (fun y : ℕ =>
      (((Finset.Icc 1 y).filter Nat.Prime).card : ℝ) * Real.log (y : ℝ) / (y : ℝ)) atTop (𝓝 1) := by
    have h1 := ((Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_ne_zero (by linarith) (Real.log_pos hx).ne')).mp Nat.isEquivalent_primeCounting).comp
        tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with y _
    simp only [Function.comp_apply, Pi.div_apply, Nat.floor_natCast, div_div_eq_mul_div,
      card_Icc_prime_eq_primeCounting]
  have hres : ∀ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      ∃ Y_r : ℕ, ∀ y : ℕ, Y_r ≤ y →
        |(((Finset.Icc 1 y).filter (fun p => p.Prime ∧ p ≡ r [MOD q])).card : ℝ) -
            (1 / (Nat.totient q : ℝ)) * (((Finset.Icc 1 y).filter Nat.Prime).card : ℝ)| ≤
          ε * (y : ℝ) / Real.log (y : ℝ) := by
    intro r hr
    have hrcop : Nat.Coprime r q := (Finset.mem_filter.mp hr).2
    have hap := (Nat.tendsto_card_prime_modEq_mul_log_div_atTop hrcop).comp tendsto_natCast_atTop_atTop
    have hdiff : Tendsto (fun y : ℕ =>
        ((((Finset.Icc 1 y).filter (fun p => p.Prime ∧ p ≡ r [MOD q])).card : ℝ) -
          (1 / (Nat.totient q : ℝ)) * (((Finset.Icc 1 y).filter Nat.Prime).card : ℝ)) *
          Real.log (y : ℝ) / (y : ℝ)) atTop (𝓝 0) := by
      have hsub := hap.sub (hpnt_all.const_mul (1 / (Nat.totient q : ℝ)))
      rw [mul_one, one_div, sub_self] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with y _
      dsimp only [Function.comp_apply]
      rw [Nat.floor_natCast]
      have hcard_eq : (Finset.Ioc 0 y).filter (fun p => p.Prime ∧ p ≡ r [MOD q]) =
          (Finset.Icc 1 y).filter (fun p => p.Prime ∧ p ≡ r [MOD q]) := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
        constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by omega, h2⟩, h3⟩
      rw [hcard_eq]; ring
    rcases (Metric.tendsto_atTop.mp hdiff) ε hε with ⟨Y_r, hY_r⟩
    refine ⟨max Y_r 4, fun y hy => ?_⟩
    have hy4 : 4 ≤ y := le_trans (le_max_right _ _) hy
    have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
    have hlogpos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
    have hd := (hY_r y (le_trans (le_max_left _ _) hy)).le
    rw [Real.dist_eq, sub_zero, abs_div, abs_mul, abs_of_pos hlogpos, abs_of_pos hypos,
      div_le_iff₀ hypos, ← le_div_iff₀ hlogpos] at hd
    simpa [mul_div_assoc] using hd
  choose Y_fn hY_fn using hres
  set Y₀ : ℕ := max 4 (((Finset.range q).filter (fun r => Nat.Coprime r q)).sup (fun r =>
    if hr : r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q) then Y_fn r hr else 0))
  refine ⟨Y₀, le_max_left _ _, fun a ha y hy => ?_⟩
  set r : ℕ := a % q
  have hr_cop : Nat.Coprime r q := by
    dsimp [r, Nat.Coprime]
    have h1 : (a % q).gcd q = q.gcd a := (Nat.gcd_rec q a).symm
    rw [h1, Nat.gcd_comm]
    exact ha
  have hr_mem : r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q) :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a (by omega)), hr_cop⟩
  have hY_le : Y_fn r hr_mem ≤ Y₀ := by
    refine le_trans ?_ (le_max_right 4 _)
    have hle := Finset.le_sup (f := fun r =>
      if hr : r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q) then Y_fn r hr else 0) hr_mem
    simpa only [hr_mem, ↓reduceDIte] using hle
  have hmod_eq : (Finset.Icc 1 y).filter (fun p => p.Prime ∧ p ≡ a [MOD q]) =
      (Finset.Icc 1 y).filter (fun p => p.Prime ∧ p ≡ r [MOD q]) := by
    ext p; simp only [Finset.mem_filter]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    change p % q = a % q ↔ p % q = (a % q) % q
    rw [Nat.mod_mod_of_dvd a (dvd_refl q)]
  rw [hmod_eq]
  exact hY_fn r hr_mem y (le_trans hY_le hy)

/-- Uniform upper bound `π(y) ≤ 2 * y / log y` for all sufficiently large `y`. -/
lemma eventually_prime_Icc_upper :
    ∃ Y₀ : ℕ, 4 ≤ Y₀ ∧ ∀ y : ℕ, Y₀ ≤ y →
      (((Finset.Icc 1 y).filter Nat.Prime).card : ℝ) ≤ 2 * (y : ℝ) / Real.log (y : ℝ) := by
  have hev := ((Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne')).mp Nat.isEquivalent_primeCounting).comp
      tendsto_natCast_atTop_atTop
  rcases Metric.tendsto_atTop.mp hev 1 (by norm_num) with ⟨Y₀, hY₀⟩
  refine ⟨max Y₀ 4, le_max_right _ _, fun y hy => ?_⟩
  have hy4 : 4 ≤ y := le_trans (le_max_right _ _) hy
  have hd := (hY₀ y (le_trans (le_max_left _ _) hy)).le
  rw [Real.dist_eq] at hd
  have hle2 : (Nat.primeCounting y : ℝ) / ((y : ℝ) / Real.log (y : ℝ)) ≤ 2 := by
    have h1 := (abs_le.mp hd).2
    simp only [Function.comp_apply, Pi.div_apply, Nat.floor_natCast] at h1
    linarith
  have hpos : 0 < (y : ℝ) / Real.log (y : ℝ) :=
    div_pos (by exact_mod_cast (show 0 < y by omega)) (Real.log_pos (by exact_mod_cast (show 1 < y by omega)))
  have hpi := (div_le_iff₀ hpos).mp hle2
  rw [card_Icc_prime_eq_primeCounting]
  have : 2 * ((y : ℝ) / Real.log (y : ℝ)) = 2 * (y : ℝ) / Real.log (y : ℝ) := by ring
  linarith only [hpi, this]

/-- Uniform linear-in-`t` PNT scaling `|π(⌊t * y⌋) - t * π(y)| ≤ ε * y / log y` for fixed `0 < t ≤ 1`. -/
lemma eventually_prime_Icc_scaled_approx {t ε : ℝ} (ht0 : 0 < t) (hε : 0 < ε) :
    ∃ Y₀ : ℕ, 4 ≤ Y₀ ∧ ∀ y : ℕ, Y₀ ≤ y →
      |(((Finset.Icc 1 ⌊t * (y : ℝ)⌋₊).filter Nat.Prime).card : ℝ) -
          t * (((Finset.Icc 1 y).filter Nat.Prime).card : ℝ)| ≤
        ε * (y : ℝ) / Real.log (y : ℝ) := by
  have hpnt_R : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 1) := by
    have h := (Asymptotics.isEquivalent_iff_tendsto_one (by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_ne_zero (by linarith) (Real.log_pos hx).ne')).mp Nat.isEquivalent_primeCounting
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x _
    simp only [Pi.div_apply, div_div_eq_mul_div]
  have hlog_ratio : Tendsto (fun x : ℝ => Real.log x / Real.log (t * x)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ => Real.log t / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun x : ℝ => (1 + Real.log t / Real.log x)⁻¹) atTop (𝓝 1) := by
      simpa using (h1.const_add 1).inv₀ (by norm_num)
    refine h2.congr' ?_
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_gt_atTop (|Real.log t| + 1)),
      eventually_gt_atTop (1 : ℝ)] with x hlogx hx1
    have hlogx_pos : 0 < Real.log x := Real.log_pos hx1
    have hlogtx_pos : 0 < Real.log (t * x) := by
      rw [Real.log_mul ht0.ne' (by linarith)]
      linarith [(abs_le.mp (le_refl |Real.log t|)).1]
    rw [Real.log_mul ht0.ne' (by linarith)]
    field_simp [hlogx_pos.ne', hlogtx_pos.ne']; ring
  have hscaled : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊t * x⌋₊ : ℝ) * Real.log x / x) atTop (𝓝 t) := by
    have h1 := (hpnt_R.comp (tendsto_id.const_mul_atTop ht0)).mul hlog_ratio
    have h2 := h1.const_mul t
    rw [mul_one, mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 (2 / t))] with x hx
    have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
    have htx1 : 1 < t * x := by
      have := (div_lt_iff₀ ht0).mp (lt_of_le_of_lt (le_max_right _ _) hx); linarith
    have hlogtx_ne : Real.log (t * x) ≠ 0 := (Real.log_pos htx1).ne'
    dsimp only [Function.comp_apply, id_eq]
    field_simp [ht0.ne', (by linarith : x ≠ 0), hlogtx_ne]
  have hdiff : Tendsto (fun y : ℕ =>
      (((Nat.primeCounting ⌊t * (y : ℝ)⌋₊ : ℝ) - t * (Nat.primeCounting y : ℝ)) *
        Real.log (y : ℝ) / (y : ℝ))) atTop (𝓝 0) := by
    have hsub := (hscaled.sub (hpnt_R.const_mul t)).comp tendsto_natCast_atTop_atTop
    rw [mul_one, sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with y _
    dsimp only [Function.comp_apply]
    rw [Nat.floor_natCast]; ring
  rcases Metric.tendsto_atTop.mp hdiff ε hε with ⟨Y₀, hY₀⟩
  refine ⟨max Y₀ 4, le_max_right _ _, fun y hy => ?_⟩
  have hy4 : 4 ≤ y := le_trans (le_max_right _ _) hy
  have hypos : (0 : ℝ) < (y : ℝ) := by exact_mod_cast (show 0 < y by omega)
  have hlogpos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have hd := (hY₀ y (le_trans (le_max_left _ _) hy)).le
  rw [Real.dist_eq, sub_zero, abs_div, abs_mul, abs_of_pos hlogpos, abs_of_pos hypos,
    div_le_iff₀ hypos, ← le_div_iff₀ hlogpos] at hd
  rw [card_Icc_prime_eq_primeCounting, card_Icc_prime_eq_primeCounting]
  simpa [mul_div_assoc] using hd

end PrimeAPHelpers

section RoughSetModEq

/-- Helper: `k / 5000 ≤ Real.log (L - 1)` when `k ≥ 500000`, `z ≥ (10^k)^(1/2500)`, and `z ≤ L`. -/
lemma log_sub_one_ge_div_ten {k z L : ℕ} (hk : 500000 ≤ k)
    (hz : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ)) (hzL : z ≤ L) :
    (k : ℝ) / 5000 ≤ Real.log ((L - 1 : ℕ) : ℝ) := by
  have hz2 : 2 ≤ z := by
    have hX : (2 : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) := by
      have h2 := two_mul_le_pow10_four_hundredths hk
      have h1 : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 5000) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_pow k 10 (by norm_num)) (by norm_num)
      have hk500kR : (500000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h2z : (2 : ℝ) ≤ (z : ℝ) := hX.trans hz
    exact_mod_cast h2z
  have hlog10 := two_le_log_ten
  have h1 := Real.log_le_log (by positivity) hz
  rw [Real.log_rpow (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
  have hL1_ge_half : (z : ℝ) / 2 ≤ ((L - 1 : ℕ) : ℝ) := by
    have : z ≤ 2 * (L - 1) := by omega
    have hR : (z : ℝ) ≤ 2 * ((L - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  have h2 := Real.log_le_log (by positivity) hL1_ge_half
  rw [Real.log_div (by exact_mod_cast (show z ≠ 0 by omega)) (by norm_num)] at h2
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1 : ℝ)])
    rwa [Real.log_exp] at this
  have hk500kR : (500000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  nlinarith only [h1, h2, hlog10, hlog2_le, hk500kR]

/-- Modular inverse existence via Bézout's identity for any `m` coprime to `q ≥ 1`. -/
lemma exists_mul_modEq_one_of_coprime {m q : ℕ} (hq : 1 ≤ q) (hcop : Nat.Coprime m q) :
    ∃ u : ℕ, Nat.Coprime u q ∧ m * u ≡ 1 [MOD q] := by
  have hbez : (1 : ℤ) = (m : ℤ) * Nat.gcdA m q + (q : ℤ) * Nat.gcdB m q := by
    have h := Nat.gcd_eq_gcd_ab m q
    rw [hcop] at h; exact_mod_cast h
  have hqZ_ne : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  set a_int : ℤ := Nat.gcdA m q
  set u : ℕ := Int.toNat ((a_int % (q : ℤ) + (q : ℤ)) % (q : ℤ))
  have hu_nn : 0 ≤ (a_int % (q : ℤ) + (q : ℤ)) % (q : ℤ) := Int.emod_nonneg _ hqZ_ne
  have hu_mod : (u : ℤ) ≡ a_int [ZMOD (q : ℤ)] := by
    dsimp [u]; rw [Int.toNat_of_nonneg hu_nn]
    change ((a_int % (q : ℤ) + (q : ℤ)) % (q : ℤ)) % (q : ℤ) = a_int % (q : ℤ)
    rw [Int.emod_emod, Int.add_emod_right, Int.emod_emod]
  have hmuZ : ((m * u : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD (q : ℤ)] := by
    have h1 : (m : ℤ) * (u : ℤ) ≡ (m : ℤ) * a_int [ZMOD (q : ℤ)] := hu_mod.mul_left (m : ℤ)
    have h2 : (m : ℤ) * a_int ≡ (1 : ℤ) [ZMOD (q : ℤ)] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨Nat.gcdB m q, by linarith⟩
    simpa [Nat.cast_mul] using h1.trans h2
  have hmu : m * u ≡ 1 [MOD q] := Int.natCast_modEq_iff.mp hmuZ
  have hu_cop : Nat.Coprime u q := by
    refine Nat.coprime_of_dvd fun p hpp hpu hpq => ?_
    have hd1 : (p : ℤ) ∣ (1 : ℤ) - ((m * u : ℕ) : ℤ) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hpq) (Int.ModEq.dvd hmuZ)
    have hd2 : (p : ℤ) ∣ ((m * u : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hpu m)
    have hd3 : (p : ℤ) ∣ (1 : ℤ) := by simpa using dvd_add hd1 hd2
    exact hpp.not_dvd_one (Int.natCast_dvd_natCast.mp hd3)
  exact ⟨u, hu_cop, hmu⟩

/-- Uniform equidistribution of `roughSet N z` in coprime residue classes modulo a fixed `q ≥ 1`.
Holds for ALL `N ≤ 10^k` and ALL `z ≥ (10^k)^(1/2500)` with error `1 + ε * N / k`. -/
theorem roughSet_modEq_asymp {q : ℕ} (hq : 1 ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, 500000 ≤ K₀ ∧ ∀ k : ℕ, K₀ ≤ k →
      ∀ z N a : ℕ, ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z : ℝ) → N ≤ 10 ^ k →
        Nat.Coprime a q →
        |(((roughSet N z).filter (fun n => n ≡ a [MOD q])).card : ℝ) -
            (1 / (Nat.totient q : ℝ)) * ((roughSet N z).card : ℝ)| ≤
          1 + ε * (N : ℝ) / (k : ℝ) := by
  set ε' : ℝ := ε / (10 : ℝ) ^ 10
  have hε'_pos : 0 < ε' := by dsimp [ε']; positivity
  obtain ⟨Y₀, hY₀_4, hY₀⟩ := eventually_prime_Icc_modEq_approx hq hε'_pos
  set M_req : ℕ := max (Y₀ + 2) (q + 2)
  obtain ⟨K_z, hK_z⟩ := eventually_poly_le_pow10_rpow (M_req : ℝ) 0 (show (0 : ℝ) < 1 / 2500 by norm_num)
  refine ⟨max K_z 500000, le_max_right _ _, fun k hk z N a hz hN hacop => ?_⟩
  have hk300 : 500000 ≤ k := le_trans (le_max_right _ _) hk
  have hk_z : K_z ≤ k := le_trans (le_max_left _ _) hk
  have hz_ge : M_req ≤ z := by
    have h1 : (M_req : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) := by simpa using hK_z k hk_z
    exact_mod_cast h1.trans hz
  have hz_ge_Y₀ : Y₀ + 2 ≤ z := le_trans (le_max_left _ _) hz_ge
  have hz_gt_q : q + 2 ≤ z := le_trans (le_max_right _ _) hz_ge
  have hz2 : 2 ≤ z := by omega
  have hsplit_main :
      (((roughSet N z).filter (fun n => n ≡ a [MOD q])).card : ℝ) -
        (1 / (Nat.totient q : ℝ)) * ((roughSet N z).card : ℝ) =
      ((if 1 ∈ roughSet N z ∧ 1 ≡ a [MOD q] then (1 : ℝ) else 0) -
        (if 1 ∈ roughSet N z then (1 / (Nat.totient q : ℝ)) else 0)) +
      (((((roughSet N z).erase 1).filter (fun n => n ≡ a [MOD q])).card : ℝ) -
        (1 / (Nat.totient q : ℝ)) * (((roughSet N z).erase 1).card : ℝ)) := by
    by_cases h1 : 1 ∈ roughSet N z
    · have hc1 : ((roughSet N z).card : ℝ) = 1 + (((roughSet N z).erase 1).card : ℝ) := by
        have hnat := Finset.card_erase_add_one h1
        have hnat' : (roughSet N z).card = 1 + ((roughSet N z).erase 1).card := by omega
        exact_mod_cast hnat'
      by_cases h1a : 1 ≡ a [MOD q]
      · have h1f : 1 ∈ (roughSet N z).filter (fun n => n ≡ a [MOD q]) := Finset.mem_filter.mpr ⟨h1, h1a⟩
        have hc2 : (((roughSet N z).filter (fun n => n ≡ a [MOD q])).card : ℝ) =
            1 + ((((roughSet N z).erase 1).filter (fun n => n ≡ a [MOD q])).card : ℝ) := by
          have heq : ((roughSet N z).filter (fun n => n ≡ a [MOD q])).erase 1 =
              ((roughSet N z).erase 1).filter (fun n => n ≡ a [MOD q]) := by
            ext x; simp [Finset.mem_erase, Finset.mem_filter]; tauto
          have hnat := Finset.card_erase_add_one h1f
          rw [heq] at hnat
          have hnat' : ((roughSet N z).filter (fun n => n ≡ a [MOD q])).card =
              1 + (((roughSet N z).erase 1).filter (fun n => n ≡ a [MOD q])).card := by omega
          exact_mod_cast hnat'
        simp only [h1, h1a, and_self, ↓reduceIte]; rw [hc1, hc2]; ring
      · have heq : (roughSet N z).filter (fun n => n ≡ a [MOD q]) =
            ((roughSet N z).erase 1).filter (fun n => n ≡ a [MOD q]) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hx, hxa⟩; exact ⟨⟨by rintro rfl; exact h1a hxa, hx⟩, hxa⟩
          · rintro ⟨⟨_, hx⟩, hxa⟩; exact ⟨hx, hxa⟩
        rw [heq]; simp only [h1, h1a, and_false, ↓reduceIte]; rw [hc1]; ring
    · rw [Finset.erase_eq_of_notMem h1]; simp only [h1, false_and, ↓reduceIte]; ring
  have h1_bd : |(if 1 ∈ roughSet N z ∧ 1 ≡ a [MOD q] then (1 : ℝ) else 0) -
      (if 1 ∈ roughSet N z then (1 / (Nat.totient q : ℝ)) else 0)| ≤ 1 := by
    have hφ1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hinv_le : 1 / (Nat.totient q : ℝ) ≤ 1 := div_le_one_of_le₀ hφ1 (by positivity)
    have hinv_nn : 0 ≤ 1 / (Nat.totient q : ℝ) := by positivity
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have herase_eq :
      ((((roughSet N z).erase 1).filter (fun n => n ≡ a [MOD q])).card : ℝ) -
        (1 / (Nat.totient q : ℝ)) * (((roughSet N z).erase 1).card : ℝ) =
      ∑ m ∈ roughSet (N / z) z,
        (((((Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime).filter
            (fun p => m * p ≡ a [MOD q])).card : ℝ) -
          (1 / (Nat.totient q : ℝ)) *
            (((Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime).card : ℝ)) := by
    have hL : ((((roughSet N z).erase 1).filter (fun n => n ≡ a [MOD q])).card : ℝ) =
        ∑ n ∈ (roughSet N z).erase 1, if n ≡ a [MOD q] then (1 : ℝ) else 0 := by rw [Finset.sum_boole]
    have hR : (((roughSet N z).erase 1).card : ℝ) = ∑ _n ∈ (roughSet N z).erase 1, (1 : ℝ) := by simp
    rw [hL, hR, sum_roughSet_erase_one hz2, sum_roughSet_erase_one hz2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_boole, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hm_bd : ∀ m ∈ roughSet (N / z) z,
      |((((Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime).filter
            (fun p => m * p ≡ a [MOD q])).card : ℝ) -
          (1 / (Nat.totient q : ℝ)) *
            (((Finset.Icc (max z (maxPrimeFactor m)) (N / m)).filter Nat.Prime).card : ℝ)| ≤
        10000 * ε' * ((N : ℝ) / (m : ℝ)) / (k : ℝ) := by
    intro m hm
    rcases mem_roughSet.mp hm with ⟨hm1, _, hm_r⟩
    set L : ℕ := max z (maxPrimeFactor m)
    set R : ℕ := N / m
    by_cases hLR : R < L
    · rw [Finset.Icc_eq_empty (by omega)]
      simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, mul_zero, sub_self, abs_zero]
      positivity
    · push Not at hLR
      have hm_cop_q : Nat.Coprime m q := by
        refine Nat.coprime_of_dvd fun p hpp hpm hpq => ?_
        have hpz := hm_r p hpp hpm
        have hp_le_q := Nat.le_of_dvd (by omega) hpq
        omega
      obtain ⟨u, hu_cop, hmu_1⟩ := exists_mul_modEq_one_of_coprime hq hm_cop_q
      set a_m : ℕ := a * u
      have ham_cop : Nat.Coprime a_m q := hacop.mul_left hu_cop
      have hfilt1 : ∀ y : ℕ,
          (Finset.Icc 1 y).filter (fun p => p.Prime ∧ m * p ≡ a [MOD q]) =
          (Finset.Icc 1 y).filter (fun p => p.Prime ∧ p ≡ a_m [MOD q]) := by
        intro y; ext p; simp only [Finset.mem_filter]
        refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun hmp => ?_, fun hpa => ?_⟩
        · have h1 : (m * u) * p ≡ u * a [MOD q] := by
            simpa [mul_assoc, mul_left_comm, mul_comm] using hmp.mul_left u
          have h2 : (m * u) * p ≡ 1 * p [MOD q] := hmu_1.mul_right p
          simpa [one_mul, a_m, mul_comm] using h2.symm.trans h1
        · have h1 : m * p ≡ m * (a * u) [MOD q] := hpa.mul_left m
          have h3 : a * (m * u) ≡ a * 1 [MOD q] := hmu_1.mul_left a
          rw [show m * (a * u) = a * (m * u) by ring] at h1
          simpa [mul_one] using h1.trans h3
      have hL1 : 1 ≤ L := by have : z ≤ L := le_max_left z _; omega
      have hdiff_set : ∀ (P : ℕ → Prop) [DecidablePred P],
          (((Finset.Icc L R).filter P).card : ℝ) =
            (((Finset.Icc 1 R).filter P).card : ℝ) - (((Finset.Icc 1 (L - 1)).filter P).card : ℝ) := by
        intro P _
        have hsub : (Finset.Icc 1 (L - 1)).filter P ⊆ (Finset.Icc 1 R).filter P := fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1, by
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2; omega⟩, (Finset.mem_filter.mp hx).2⟩
        have hsdiff : (Finset.Icc L R).filter P = ((Finset.Icc 1 R).filter P) \ ((Finset.Icc 1 (L - 1)).filter P) := by
          ext x; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hxL, hxR⟩, hPx⟩; exact ⟨⟨⟨by omega, hxR⟩, hPx⟩, fun h => by omega⟩
          · rintro ⟨⟨⟨hx1, hxR⟩, hPx⟩, hnot⟩
            have hxL : L ≤ x := by by_contra hlt; exact hnot ⟨⟨hx1, by omega⟩, hPx⟩
            exact ⟨⟨hxL, hxR⟩, hPx⟩
        rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.cast_sub (Finset.card_le_card hsub)]
      have hcard1 : (((Finset.Icc L R).filter Nat.Prime).filter (fun p => m * p ≡ a [MOD q])).card =
          ((Finset.Icc L R).filter (fun p => p.Prime ∧ m * p ≡ a [MOD q])).card := by
        congr 1; ext p; simp [Finset.mem_filter, and_assoc]
      rw [hcard1, hdiff_set (fun p => p.Prime ∧ m * p ≡ a [MOD q]), hdiff_set Nat.Prime, hfilt1 R, hfilt1 (L - 1)]
      have hR_ge : Y₀ ≤ R := by have : z ≤ L := le_max_left z _; omega
      have hL1_ge : Y₀ ≤ L - 1 := by have : z ≤ L := le_max_left z _; omega
      have hbdR := hY₀ a_m ham_cop R hR_ge
      have hbdL := hY₀ a_m ham_cop (L - 1) hL1_ge
      have hlogL10 : (k : ℝ) / 5000 ≤ Real.log ((L - 1 : ℕ) : ℝ) := log_sub_one_ge_div_ten hk300 hz (le_max_left z _)
      have hlogR10 : (k : ℝ) / 5000 ≤ Real.log (R : ℝ) :=
        hlogL10.trans (Real.log_le_log (by exact_mod_cast (show 0 < L - 1 by omega)) (by exact_mod_cast (show L - 1 ≤ R by omega)))
      have hR_le : (R : ℝ) ≤ (N : ℝ) / (m : ℝ) :=
        (le_div_iff₀ (by exact_mod_cast hm1 : (0 : ℝ) < (m : ℝ))).mpr
          (by exact_mod_cast (by rw [mul_comm]; exact Nat.mul_div_le N m))
      have hL_le : ((L - 1 : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) :=
        (by exact_mod_cast (show L - 1 ≤ R by omega) : ((L - 1 : ℕ) : ℝ) ≤ (R : ℝ)).trans hR_le
      have hA : ε' * (R : ℝ) / Real.log (R : ℝ) ≤ 5000 * ε' * ((N : ℝ) / (m : ℝ)) / (k : ℝ) := by
        calc ε' * (R : ℝ) / Real.log (R : ℝ) ≤ ε' * ((N : ℝ) / (m : ℝ)) / ((k : ℝ) / 5000) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hR_le hε'_pos.le) (by positivity) hlogR10
          _ = 5000 * ε' * ((N : ℝ) / (m : ℝ)) / (k : ℝ) := by ring
      have hB : ε' * ((L - 1 : ℕ) : ℝ) / Real.log ((L - 1 : ℕ) : ℝ) ≤ 5000 * ε' * ((N : ℝ) / (m : ℝ)) / (k : ℝ) := by
        calc ε' * ((L - 1 : ℕ) : ℝ) / Real.log ((L - 1 : ℕ) : ℝ) ≤ ε' * ((N : ℝ) / (m : ℝ)) / ((k : ℝ) / 5000) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hL_le hε'_pos.le) (by positivity) hlogL10
          _ = 5000 * ε' * ((N : ℝ) / (m : ℝ)) / (k : ℝ) := by ring
      have hrew : (((Finset.Icc 1 R).filter (fun p => p.Prime ∧ p ≡ a_m [MOD q])).card : ℝ) -
            (((Finset.Icc 1 (L - 1)).filter (fun p => p.Prime ∧ p ≡ a_m [MOD q])).card : ℝ) -
            (1 / (Nat.totient q : ℝ)) * ((((Finset.Icc 1 R).filter Nat.Prime).card : ℝ) -
              (((Finset.Icc 1 (L - 1)).filter Nat.Prime).card : ℝ)) =
          ((((Finset.Icc 1 R).filter (fun p => p.Prime ∧ p ≡ a_m [MOD q])).card : ℝ) -
            (1 / (Nat.totient q : ℝ)) * (((Finset.Icc 1 R).filter Nat.Prime).card : ℝ)) -
          ((((Finset.Icc 1 (L - 1)).filter (fun p => p.Prime ∧ p ≡ a_m [MOD q])).card : ℝ) -
            (1 / (Nat.totient q : ℝ)) * (((Finset.Icc 1 (L - 1)).filter Nat.Prime).card : ℝ)) := by ring
      rw [hrew]
      have htri := (abs_sub _ _).trans (add_le_add hbdR hbdL)
      have h20 : 5000 * ε' * ((N : ℝ) / (m : ℝ)) / (k : ℝ) + 5000 * ε' * ((N : ℝ) / (m : ℝ)) / (k : ℝ) =
          10000 * ε' * ((N : ℝ) / (m : ℝ)) / (k : ℝ) := by ring
      linarith only [htri, hA, hB, h20]
  have herase_bd : |((((roughSet N z).erase 1).filter (fun n => n ≡ a [MOD q])).card : ℝ) -
      (1 / (Nat.totient q : ℝ)) * (((roughSet N z).erase 1).card : ℝ)| ≤ ε * (N : ℝ) / (k : ℝ) := by
    rw [herase_eq]
    calc |∑ m ∈ roughSet (N / z) z, _| ≤ ∑ m ∈ roughSet (N / z) z, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ roughSet (N / z) z, 10000 * ε' * ((N : ℝ) / (m : ℝ)) / (k : ℝ) := Finset.sum_le_sum hm_bd
      _ = (10000 * ε' * (N : ℝ) / (k : ℝ)) * ∑ m ∈ roughSet (N / z) z, (1 : ℝ) / (m : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
      _ ≤ (10000 * ε' * (N : ℝ) / (k : ℝ)) * 1000000 :=
          mul_le_mul_of_nonneg_left (sum_inv_roughSet_le hk300 hz ((Nat.div_le_self N z).trans hN)) (by positivity)
      _ = ε * (N : ℝ) / (k : ℝ) := by dsimp [ε']; ring
  rw [hsplit_main]
  exact (abs_add_le _ _).trans (add_le_add h1_bd herase_bd)

end RoughSetModEq

end Maynard2019PrimesMissingDecimalDigit
