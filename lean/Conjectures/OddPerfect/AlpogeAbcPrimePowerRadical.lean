import Mathlib

namespace AlpogeAbcPrimePowerRadicalAux

private lemma geom_sum_nat {r : ℕ} (hr : 1 ≤ r) (e : ℕ) :
    (r - 1) * (∑ i ∈ Finset.range (e + 1), r ^ i) = r ^ (e + 1) - 1 := by
  induction e with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    have h1 : 1 ≤ r ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ r ^ (k + 2) := Nat.one_le_pow _ _ (by omega)
    zify [hr, h1, h2]
    ring

private lemma sigma_prime_pow_eq {r : ℕ} (hr : r.Prime) (e : ℕ) :
    ArithmeticFunction.sigma 1 (r ^ e) = ∑ i ∈ Finset.range (e + 1), r ^ i := by
  rw [ArithmeticFunction.sigma_apply]
  have hdiv : (r ^ e).divisors = (Finset.range (e + 1)).image (fun i => r ^ i) := by
    ext d
    simp only [Nat.mem_divisors_prime_pow hr, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by omega, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by omega, rfl⟩
  rw [hdiv, Finset.sum_image]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp
  · intro i _ j _ hij
    exact Nat.pow_right_injective hr.two_le hij

private lemma prod_le_mul_of_subset_union {S A B : Finset ℕ}
    (hsub : S ⊆ A ∪ B) (hA : ∀ p ∈ A, 1 ≤ p) (hB : ∀ p ∈ B, 1 ≤ p) :
    (∏ p ∈ S, p) ≤ (∏ p ∈ A, p) * (∏ p ∈ B, p) := by
  classical
  have hAB : ∀ p ∈ A ∪ B, 1 ≤ p := by
    intro p hp
    rcases Finset.mem_union.mp hp with ha | hb
    · exact hA p ha
    · exact hB p hb
  have h1 : (∏ p ∈ S, p) ≤ ∏ p ∈ A ∪ B, p :=
    Finset.prod_le_prod_of_subset_of_one_le hsub (fun p hp _ => hAB p hp)
  have h2 : (∏ p ∈ A ∪ B, p) * (∏ p ∈ A ∩ B, p) = (∏ p ∈ A, p) * (∏ p ∈ B, p) :=
    Finset.prod_union_inter
  have h3 : 1 ≤ ∏ p ∈ A ∩ B, p :=
    Finset.one_le_prod fun p hp => hA p (Finset.mem_inter.mp hp).1
  have h4 : (∏ p ∈ A ∪ B, p) ≤ (∏ p ∈ A ∪ B, p) * (∏ p ∈ A ∩ B, p) :=
    Nat.le_mul_of_pos_right _ h3
  exact h1.trans (h4.trans h2.le)

end AlpogeAbcPrimePowerRadicalAux

open AlpogeAbcPrimePowerRadicalAux

theorem Conjectures.OddPerfect.AlpogeAbcPrimePowerRadical :
(
  let tower : ℕ → ℕ → ℕ := ( fun h x => Nat.rec (motive := fun _ => ℕ) x (fun _ ih => 2 ^ ih) h); ∀ n : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c → (c : ℝ) ≤ (Nat.cast (tower 3 (12 * n + 90)) : ℝ) * (Nat.cast (∏ p ∈ Nat.primeFactors (a * b * c), p) : ℝ) ^ (1 + 1 / ((n : ℝ) + 1))
) → (
  let tower : ℕ → ℕ → ℕ := ( fun h x => Nat.rec (motive := fun _ => ℕ) x (fun _ ih => 2 ^ ih) h);
  let rad := fun a : ℕ => ∏ p ∈ a.primeFactors, p
  ∀ k N : ℕ, Odd N → N.Perfect → ∀ r ∈ N.primeFactors,
    ((r : ℝ) ^ (N.factorization r + 1)) ≤
      (Nat.cast (tower 3 (12*k+90)) : ℝ) * ((rad N * rad (r-1) : ℕ) : ℝ) ^
        (1 + 1 / ((k : ℝ)+1))
) := by
  intro habc
  dsimp only
  intro k N hOdd hPerf r hr
  have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hr_dvd : r ∣ N := Nat.dvd_of_mem_primeFactors hr
  have hN_pos : 0 < N := hPerf.2
  have hN_ne0 : N ≠ 0 := hN_pos.ne'
  have hr_odd : Odd r := hOdd.of_dvd_nat hr_dvd
  have hr_ge3 : 3 ≤ r := by
    have h2 : 2 ≤ r := hr_prime.two_le
    rcases hr_odd with ⟨t, ht⟩
    omega
  have hr1_ne0 : r - 1 ≠ 0 := by omega
  have h2_dvd_r1 : 2 ∣ r - 1 := by
    rcases hr_odd with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  set e : ℕ := N.factorization r
  have hre_dvd : r ^ e ∣ N := Nat.ordProj_dvd N r
  set m : ℕ := N / r ^ e
  have hN_eq : r ^ e * m = N := Nat.mul_div_cancel' hre_dvd
  have hr_not_dvd_m : ¬ r ∣ m := by
    intro hrm
    have hre1_dvd : r ^ (e + 1) ∣ N := by
      rw [pow_succ, ← hN_eq]
      exact mul_dvd_mul_left (r ^ e) hrm
    have hle : e + 1 ≤ N.factorization r := (hr_prime.pow_dvd_iff_le_factorization hN_ne0).mp hre1_dvd
    omega
  have hcop_re_m : (r ^ e).Coprime m := (hr_prime.coprime_iff_not_dvd.mpr hr_not_dvd_m).pow_left e
  have hsig_N : ArithmeticFunction.sigma 1 N = 2 * N := by
    rw [ArithmeticFunction.sigma_apply]
    simpa using (Nat.perfect_iff_sum_divisors_eq_two_mul hN_pos).mp hPerf
  have hsig_dvd : ArithmeticFunction.sigma 1 (r ^ e) ∣ 2 * N := by
    rw [← hsig_N, ← hN_eq, (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_re_m]
    exact dvd_mul_right _ _
  have hfac_eq : r ^ (e + 1) - 1 = (r - 1) * ArithmeticFunction.sigma 1 (r ^ e) := by
    rw [sigma_prime_pow_eq hr_prime e, geom_sum_nat (by omega : 1 ≤ r) e]
  have hre1_ge3 : 3 ≤ r ^ (e + 1) :=
    hr_ge3.trans (by simpa using Nat.pow_le_pow_right hr_prime.pos (show 1 ≤ e + 1 by omega))
  have habc_app := habc k 1 (r ^ (e + 1) - 1) (r ^ (e + 1)) (by omega) (by omega)
    (Nat.coprime_one_left _) (by omega)
  have hsub : (1 * (r ^ (e + 1) - 1) * r ^ (e + 1)).primeFactors ⊆
      N.primeFactors ∪ (r - 1).primeFactors := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ 1 * (r ^ (e + 1) - 1) * r ^ (e + 1) := Nat.dvd_of_mem_primeFactors hp
    rw [one_mul] at hp_dvd
    rw [Finset.mem_union]
    rcases hp_prime.dvd_mul.mp hp_dvd with hd1 | hd2
    · rw [hfac_eq] at hd1
      rcases hp_prime.dvd_mul.mp hd1 with hdr1 | hdsig
      · right
        exact Nat.mem_primeFactors.mpr ⟨hp_prime, hdr1, hr1_ne0⟩
      · have hd2N : p ∣ 2 * N := hdsig.trans hsig_dvd
        rcases hp_prime.dvd_mul.mp hd2N with hd2' | hdN
        · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hd2'
          subst hp2
          right
          exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2_dvd_r1, hr1_ne0⟩
        · left
          exact Nat.mem_primeFactors.mpr ⟨hp_prime, hdN, hN_ne0⟩
    · have hpr : p ∣ r := hp_prime.dvd_of_dvd_pow hd2
      have hpeq : p = r := (Nat.prime_dvd_prime_iff_eq hp_prime hr_prime).mp hpr
      subst hpeq
      left
      exact hr
  have hprod_le : (∏ p ∈ (1 * (r ^ (e + 1) - 1) * r ^ (e + 1)).primeFactors, p) ≤
      (∏ p ∈ N.primeFactors, p) * (∏ p ∈ (r - 1).primeFactors, p) :=
    prod_le_mul_of_subset_union hsub
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
      (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hprod_le_R : ((∏ p ∈ (1 * (r ^ (e + 1) - 1) * r ^ (e + 1)).primeFactors, p : ℕ) : ℝ) ≤
      (((∏ p ∈ N.primeFactors, p) * (∏ p ∈ (r - 1).primeFactors, p) : ℕ) : ℝ) := by
    exact_mod_cast hprod_le
  have hrpow_le := Real.rpow_le_rpow (Nat.cast_nonneg _) hprod_le_R
    (show (0 : ℝ) ≤ 1 + 1 / ((k : ℝ) + 1) by positivity)
  have hcast_lhs : ((r ^ (e + 1) : ℕ) : ℝ) = (r : ℝ) ^ (e + 1) := by push_cast; rfl
  rw [hcast_lhs] at habc_app
  exact habc_app.trans (mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg _))
