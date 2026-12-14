import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.LowDefs

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/LowModulus.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# The two-congruence estimate below the square root

The divisor estimates and dyadic normalization follow logtrusoul's
Dyadic2kLitHighModulusGhClosure.Part005 (Apache-2.0), revision
ff8607e35d06ec684a7780f05b7d294d93a72f90. We use
GrhProgressionError in the reduced class modulo 120d obtained by CRT.
The bound for proper prime powers follows from the Chebyshev functions.
-/

noncomputable section
namespace HBFixedSieve
open Goldbach.Dyadic2k.HighModulus Filter Finset

theorem coprime120 {d : ℕ} (hd : Nat.Coprime 30 d) : Nat.Coprime 120 d :=
  Nat.Coprime.of_dvd_left (by decide : 120 ∣ 30 ^ 3) (hd.pow_left 3)

theorem pos_of_coprime30 {d : ℕ} (hd : Nat.Coprime 30 d) : 0 < d := by
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h] at hd
  exact (by decide : ¬ Nat.Coprime 30 0) hd

/-- The combined class is reduced, also for the modulus d = 1. -/
theorem exists_artin_class {d : ℕ} (hd : Nat.Coprime 30 d) :
    ∃ a : ℕ, Nat.Coprime a (120 * d) ∧ ∀ n : ℕ,
      (n % 120 = 53 ∧ n % d = 1 % d) ↔ n % (120 * d) = a % (120 * d) := by
  have h := coprime120 hd
  obtain ⟨a, ha, hb⟩ := Nat.chineseRemainder h 53 1
  refine ⟨a, Nat.coprime_mul_iff_right.mpr ⟨?_, ?_⟩, ?_⟩
  · exact ha.gcd_eq.trans (by decide : Nat.gcd 53 120 = 1)
  · exact hb.gcd_eq.trans (Nat.coprime_one_left d)
  intro n
  change (n ≡ 53 [MOD 120] ∧ n ≡ 1 [MOD d]) ↔ n ≡ a [MOD 120 * d]
  rw [← Nat.modEq_and_modEq_iff_modEq_mul h]
  exact ⟨fun ⟨hu, hv⟩ => ⟨hu.trans ha.symm, hv.trans hb.symm⟩,
         fun ⟨hu, hv⟩ => ⟨hu.trans ha, hv.trans hb⟩⟩

theorem artinError_as_ap {H d : ℕ} (hH : Even H) (hd : Nat.Coprime 30 d) :
    ∃ a : ℕ, Nat.Coprime a (120 * d) ∧ artinError H d =
      ((range (H + 1)).filter (fun n => n % (120 * d) = a % (120 * d))).sum
        (fun n => ArithmeticFunction.vonMangoldt n) - (H : ℝ) / ((120 * d).totient : ℝ) := by
  obtain ⟨a, hc, h⟩ := exists_artin_class hd
  refine ⟨a, hc, ?_⟩
  have hset : ((Ico 1 H).filter (fun n => n % 120 = 53 ∧ n % d = 1 % d)) =
      (range (H + 1)).filter (fun n => n % (120 * d) = a % (120 * d)) := by
    ext n
    rw [mem_filter, mem_filter, mem_range, mem_Ico, ← h]
    have he := Nat.even_iff.mp hH
    constructor
    · exact fun h => ⟨by omega, h.2⟩
    · rintro ⟨hn, hu, hv⟩
      exact ⟨⟨by omega, by omega⟩, hu, hv⟩
  rw [artinError, hset, Nat.totient_mul (coprime120 hd),
    show Nat.totient 120 = 32 by decide, Nat.cast_mul, Nat.cast_ofNat]

theorem grh_artin_error (hGRH : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H d : ℕ}, 2 ≤ H → Even H → Nat.Coprime 30 d → d ≤ H →
      |artinError H d| ≤ C * Real.sqrt H * (Real.log H)^2 := by
  obtain ⟨A, hA, hrow⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  refine ⟨100 * A, by positivity, ?_⟩
  intro H d hH he hd hdH
  have hd' := pos_of_coprime30 hd
  obtain ⟨a, hc, h⟩ := artinError_as_ap he hd
  rw [h]
  apply (hrow (120 * d) a H (by positivity) hc hH).trans
  have hH' : 2 ≤ (H : ℝ) := by exact_mod_cast hH
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd'
  have hdH' : (d : ℝ) ≤ H := by exact_mod_cast hdH
  have hlog : Real.log (2 * ((120 * d : ℕ) : ℝ) * H) ≤ 10 * Real.log H := by
    rw [← show Real.log ((H : ℝ)^10) = 10 * Real.log H by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    push_cast
    calc
      _ = 240 * (d : ℝ) * H := by ring
      _ ≤ (2 : ℝ) ^ 8 * H * H := by gcongr; norm_num
      _ ≤ (H : ℝ) ^ 8 * H * H := by gcongr
      _ = _ := by ring
  have hl0 : 0 ≤ Real.log (2 * ((120 * d : ℕ) : ℝ) * H) := by
    apply Real.log_nonneg
    push_cast
    calc
      _ ≤ 2 * (120 * (1 : ℝ)) * 2 := by norm_num
      _ ≤ _ := by gcongr
  calc
    _ ≤ A * Real.sqrt H * (10 * Real.log H)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hlog _) (by positivity)
    _ = _ := by ring

/-- Any fixed power of the divisor bound costs arbitrarily little in the exponent. -/
theorem divisor_weight_cap (J : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ M : ℝ, 0 < M ∧ ∀ {H d : ℕ}, 0 < d → d ≤ H →
      (J + 1 : ℝ) * (d.divisors.card : ℝ)^J ≤ M * (H : ℝ)^η := by
  obtain ⟨B, hB'⟩ := exists_nat_gt ((J : ℝ) / η)
  have hB : 0 < B := by
    exact_mod_cast (div_nonneg (Nat.cast_nonneg J) hη.le).trans_lt hB'
  let M : ℝ := (J + 1 : ℝ) * ((B : ℝ) ^ (2 ^ B : ℕ)) ^ J
  have hM : 0 < M := by unfold M; positivity
  refine ⟨M, hM, ?_⟩
  intro H d hd hdH
  have hH : 1 ≤ (H : ℝ) := by exact_mod_cast hd.trans_le hdH
  have hdH' : (d : ℝ) ≤ H := by exact_mod_cast hdH
  have hJ : 1 / (B : ℝ) * (J : ℝ) ≤ η := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < B), mul_comm]
    exact ((div_lt_iff₀ hη).mp hB').le
  calc
    _ ≤ (J + 1 : ℝ) * ((B : ℝ) ^ (2 ^ B : ℕ) * (H : ℝ) ^ (1 / (B : ℝ))) ^ J := by
      gcongr
      exact (card_divisors_le_rpow B d hB hd.ne').trans (by gcongr)
    _ = M * (H : ℝ) ^ (1 / (B : ℝ) * (J : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((H : ℝ) ^ (1 / (B : ℝ))),
        ← Real.rpow_mul (Nat.cast_nonneg _), ← mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH hJ) hM.le

theorem dyadic_power_log_small (C : ℝ) {α : ℝ} (hα : α < 1) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      C * ((2 ^ k : ℕ) : ℝ)^α * (Real.log (2 ^ k : ℕ)) ^ m ≤ ε * scale k := by
  have h := ((isLittleO_log_rpow_rpow_atTop ((m + 1 : ℕ) : ℝ)
    (sub_pos.mpr hα)).const_mul_left C).bound hε
  have h2 : Tendsto (fun k : ℕ => 2 ^ k : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [h2.eventually (tendsto_natCast_atTop_atTop.eventually h),
    eventually_gt_atTop 0] with k hX hk
  let H : ℝ := (2 ^ k : ℕ)
  have hH : 1 < H := by
    dsimp only [H]
    exact_mod_cast Nat.one_lt_pow hk.ne' (by decide : 1 < 2)
  have h0 := zero_lt_one.trans hH
  have hl := Real.log_pos hH
  change ‖C * Real.log H ^ ((m + 1 : ℕ) : ℝ)‖ ≤ ε * ‖H ^ (1 - α)‖ at hX
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos h0 (1 - α))] at hX
  change C * H ^ α * Real.log H ^ m ≤ ε * (H / Real.log H)
  rw [← mul_div_assoc, le_div_iff₀ hl]
  calc
    _ = C * Real.log H ^ (m + 1) * H ^ α := by rw [pow_succ]; ring
    _ ≤ ε * H ^ (1 - α) * H ^ α :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans hX) (Real.rpow_nonneg h0.le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add h0, sub_add_cancel, Real.rpow_one]

/-- Uniform estimate for any collection of admissible moduli up to a fixed
power strictly below the square root. -/
theorem grh_subroot_saving (hGRH : DirichletGRH) (J : ℕ) {σ ε : ℝ} (hσ : σ < 1 / 2)
    (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ (R : Finset ℕ) (c : ℕ → ℝ),
      (∀ d ∈ R, Nat.Coprime 30 d ∧ (d : ℝ) ≤ ((2 ^ k : ℕ) : ℝ)^σ ∧
        |c d| ≤ (J + 1 : ℝ) * (d.divisors.card : ℝ) ^ J) →
      |weightedError R c (artinError (2 ^ k))| ≤ ε * scale k := by
  let η := (1 / 2 - σ) / 2
  have hη : 0 < η := by unfold η; linarith
  have hexp : σ + η + 1 / 2 < 1 := by unfold η; linarith
  obtain ⟨A, hA, hrow⟩ := grh_artin_error hGRH
  obtain ⟨M, hM, hweight⟩ := divisor_weight_cap J hη
  filter_upwards [dyadic_power_log_small (M * A) hexp 2 hε, eventually_gt_atTop 0]
    with k hsmall hk
  intro R c hc
  let H : ℕ := 2 ^ k
  have hH : 2 ≤ H := Nat.one_lt_pow hk.ne' (by decide)
  have hH' : 1 < (H : ℝ) := by exact_mod_cast hH
  have hH0 := zero_lt_one.trans hH'
  have he : Even H := Nat.even_pow.mpr ⟨even_two, hk.ne'⟩
  have hcard : (R.card : ℝ) ≤ (H : ℝ)^σ := by
    have hs : R ⊆ Ioc 0 ⌊(H : ℝ)^σ⌋₊ := by
      intro d hd
      obtain ⟨hd', hle, _⟩ := hc d hd
      exact mem_Ioc.mpr ⟨pos_of_coprime30 hd', Nat.le_floor hle⟩
    have h := card_le_card hs
    rw [Nat.card_Ioc, Nat.sub_zero] at h
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (Real.rpow_nonneg hH0.le _))
  have hterm (d : ℕ) (hd : d ∈ R) :
      |c d * artinError H d| ≤ M * (H : ℝ)^η * (A * Real.sqrt H * (Real.log H)^2) := by
    obtain ⟨hd', hle, hw⟩ := hc d hd
    have hcap : d ≤ H := by
      have h := Real.rpow_le_rpow_of_exponent_le hH'.le (by linarith : σ ≤ 1)
      exact Nat.cast_le.mp (hle.trans (h.trans_eq (Real.rpow_one _)))
    rw [abs_mul]
    exact mul_le_mul (hw.trans (hweight (pos_of_coprime30 hd') hcap)) (hrow hH he hd' hcap)
      (abs_nonneg _) (by positivity)
  unfold weightedError
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _d ∈ R, M * (H : ℝ)^η * (A * Real.sqrt H * (Real.log H)^2) :=
      sum_le_sum hterm
    _ ≤ (H : ℝ)^σ * (M * (H : ℝ)^η * (A * Real.sqrt H * (Real.log H)^2)) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = M * A * (H : ℝ)^(σ + η + 1/2) * (Real.log H)^2 := by
      rw [Real.rpow_add hH0, Real.rpow_add hH0, Real.sqrt_eq_rpow]
      ring
    _ ≤ _ := hsmall

theorem grh_low_saving (hGRH : DirichletGRH) (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, 64 ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ c : ℕ → ℝ,
      (∀ r ∈ artinLow k, |c r| ≤ (J + 1 : ℝ) * (r.divisors.card : ℝ) ^ J) →
      |weightedError (artinLow k) c (artinError (2 ^ k))| ≤ ε * scale k := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (grh_subroot_saving hGRH J (σ := 499 / 1000) (by norm_num) hε)
  refine ⟨max 64 K, le_max_left _ _, fun k hk c hc =>
    hK k ((le_max_right _ _).trans hk) (artinLow k) c ?_⟩
  intro d hd
  obtain ⟨hI, hcop⟩ := mem_filter.mp hd
  have hd' : d ≤ lowCutoff k := (mem_Ioc.mp hI).2
  exact ⟨hcop, (Nat.cast_le.mpr hd').trans (Nat.floor_le (by positivity)), hc d hd⟩

/-- Total von Mangoldt weight of the proper prime powers below H. -/
theorem prime_power_weight {H : ℕ} (hH : 1 ≤ H) :
    (∑ n ∈ Ico 1 H with ¬n.Prime, ArithmeticFunction.vonMangoldt n) ≤
      2 * Real.sqrt H * Real.log H := by
  apply le_trans _ (Chebyshev.psi_sub_theta_le (x := H) (by exact_mod_cast hH))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_)
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  obtain ⟨hI, hnp⟩ := mem_filter.mp hn
  obtain ⟨hn, hnH⟩ := mem_Ico.mp hI
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn, hnH.le⟩, hnp⟩

theorem prime_power_tail {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      (∑ n ∈ Ico 1 (2^k) with ¬n.Prime, ArithmeticFunction.vonMangoldt n) ≤ ε * scale k := by
  filter_upwards [dyadic_power_log_small 2 (α := 1/2) (by norm_num) 1 hε] with k hk
  rw [pow_one, ← Real.sqrt_eq_rpow] at hk
  exact (prime_power_weight (one_le_pow₀ (by decide))).trans hk

end HBFixedSieve
