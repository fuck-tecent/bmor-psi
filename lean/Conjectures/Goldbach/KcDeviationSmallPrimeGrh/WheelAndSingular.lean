import Mathlib
import Conjectures.Goldbach.KcDeviationComparisonEquivalence.SingularWheel

namespace KcDeviationSmallPrimeGrh

open scoped BigOperators
open Finset KcDev.SingularWheel

noncomputable section

/-- Multiplying by a prime `p > 2` increases `CentralSelberg.singular` by at most a factor of `2`. -/
lemma singular_mul_prime_le {p m : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) (hm : 0 < m) :
    CentralSelberg.singular (p * m) ≤ 2 * CentralSelberg.singular m := by
  unfold CentralSelberg.singular
  let f : ℕ → ℝ := fun q => 1 + 1 / ((q : ℝ) - 2)
  let s1 := (p * m).primeFactors.filter (fun q => 2 < q)
  let s2 := insert p (m.primeFactors.filter (fun q => 2 < q))
  have hsub : s1 ⊆ s2 := by
    intro q hq
    simp only [s1, s2, Finset.mem_filter, Finset.mem_insert, Nat.mem_primeFactors] at hq ⊢
    obtain ⟨⟨hqpr, hqdvd, _⟩, hq2⟩ := hq
    rcases hqpr.dvd_mul.mp hqdvd with hqp | hqm
    · left
      exact (Nat.prime_dvd_prime_iff_eq hqpr hp).mp hqp
    · right
      exact ⟨⟨hqpr, hqm, hm.ne'⟩, hq2⟩
  have hge1 : ∀ q ∈ s2, (1 : ℝ) ≤ f q := by
    intro q hq
    have hq2 : 2 < q := by
      rcases Finset.mem_insert.mp hq with rfl | hqm
      · exact hp2
      · exact (Finset.mem_filter.mp hqm).2
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 3 ≤ q by omega)
    have : 0 ≤ 1 / ((q : ℝ) - 2) := div_nonneg zero_le_one (by linarith)
    dsimp only [f]; linarith
  have hprod_le : ∏ q ∈ s1, f q ≤ ∏ q ∈ s2, f q := by
    rw [← Finset.prod_sdiff hsub]
    have h1 : (1 : ℝ) ≤ ∏ q ∈ s2 \ s1, f q := by
      have hall : ∀ u : Finset ℕ, u ⊆ s2 → (1 : ℝ) ≤ ∏ q ∈ u, f q := by
        intro u
        induction u using Finset.induction_on with
        | empty => intro _; simp
        | @insert a t ha ih =>
          intro hu
          rw [Finset.prod_insert ha]
          have ha1 := hge1 a (hu (Finset.mem_insert_self a t))
          have ht1 := ih (Finset.Subset.trans (Finset.subset_insert a t) hu)
          nlinarith
      exact hall (s2 \ s1) Finset.sdiff_subset
    have hnn : 0 ≤ ∏ q ∈ s1, f q :=
      Finset.prod_nonneg (fun q hq => by linarith [hge1 q (hsub hq)])
    nlinarith
  have hpos_m : 0 ≤ ∏ q ∈ m.primeFactors.filter (fun q => 2 < q), f q :=
    Finset.prod_nonneg (fun q hq => by linarith [hge1 q (Finset.mem_insert_of_mem hq)])
  have hp_le2 : f p ≤ 2 := by
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
    have : 1 / ((p : ℝ) - 2) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    dsimp only [f]; linarith
  show ∏ q ∈ s1, f q ≤ 2 * ∏ q ∈ m.primeFactors.filter (fun q => 2 < q), f q
  by_cases hmem : p ∈ m.primeFactors.filter (fun q => 2 < q)
  · have heq : s2 = m.primeFactors.filter (fun q => 2 < q) := Finset.insert_eq_of_mem hmem
    rw [heq] at hprod_le
    linarith
  · have hins : ∏ q ∈ s2, f q = f p * ∏ q ∈ m.primeFactors.filter (fun q => 2 < q), f q :=
      Finset.prod_insert hmem
    rw [hins] at hprod_le
    exact hprod_le.trans (mul_le_mul_of_nonneg_right hp_le2 hpos_m)

/-- Tail sum of `1 / p^2` over primes `z < p ≤ B`. -/
lemma sum_primes_inv_sq_le {z B : ℕ} (hz : 2 ≤ z) :
    (∑ p ∈ B.primesLE.filter (fun p => z < p), (1 : ℝ) / ((p : ℝ) ^ 2)) ≤ 2 / (z : ℝ) := by
  have hsub : B.primesLE.filter (fun p => z < p) ⊆ Finset.Ioc z B := by
    intro p hp
    simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_Ioc] at hp ⊢
    exact ⟨hp.2, hp.1.1⟩
  calc
    ∑ p ∈ B.primesLE.filter (fun p => z < p), (1 : ℝ) / ((p : ℝ) ^ 2)
      ≤ ∑ k ∈ B.primesLE.filter (fun p => z < p), (1 : ℝ) / (((k : ℝ) - 1) ^ 2) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          have := (Finset.mem_filter.mp hp).2
          exact_mod_cast (show 2 ≤ p by omega)
        have hpos : (0 : ℝ) < ((p : ℝ) - 1) ^ 2 := by
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity
        exact one_div_le_one_div_of_le hpos (by nlinarith)
    _ ≤ ∑ k ∈ Finset.Ioc z B, (1 : ℝ) / (((k : ℝ) - 1) ^ 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => by positivity)
    _ ≤ 2 / (z : ℝ) := sum_inv_sub_one_sq_Ioc_le hz

/-- Weighted second moment of `singular n * sigmaZ z n` over `[1, B]`. -/
theorem sum_Icc_singular_sq_mul_sigmaZ_sq_le {z B : ℕ} (hz : 2 ≤ z) :
    (∑ n ∈ Finset.Icc 1 B, (CentralSelberg.singular n) ^ 2 * (sigmaZ z n) ^ 2) ≤
      72 * Real.exp 18 * (B : ℝ) / ((z : ℝ) ^ 2) := by
  let Pz := B.primesLE.filter (fun p => z < p)
  have hsig : ∀ n ∈ Finset.Icc 1 B,
      sigmaZ z n = ∑ p ∈ Pz, if p ∣ n then (1 : ℝ) / (p : ℝ) else 0 := by
    intro n hn
    obtain ⟨hn1, hnB⟩ := Finset.mem_Icc.mp hn
    unfold sigmaZ
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, Nat.mem_primesLE, Pz]
    constructor
    · rintro ⟨⟨hpr, hpn, _⟩, hgt⟩
      exact ⟨⟨⟨(Nat.le_of_dvd hn1 hpn).trans hnB, hpr⟩, hgt⟩, hpn⟩
    · rintro ⟨⟨⟨_, hpr⟩, hgt⟩, hpn⟩
      exact ⟨⟨hpr, hpn, by omega⟩, hgt⟩
  have hexpand : ∀ n ∈ Finset.Icc 1 B,
      (CentralSelberg.singular n) ^ 2 * (sigmaZ z n) ^ 2 =
        (∑ p ∈ Pz, if p ∣ n then (1 : ℝ) / ((p : ℝ) ^ 2) * (CentralSelberg.singular n) ^ 2 else 0) +
        (∑ p ∈ Pz, ∑ q ∈ Pz.erase p,
          if p * q ∣ n then (1 : ℝ) / ((p : ℝ) * (q : ℝ)) * (CentralSelberg.singular n) ^ 2 else 0) := by
    intro n hn
    rw [hsig n hn, pow_two (∑ p ∈ Pz, if p ∣ n then (1 : ℝ) / (p : ℝ) else 0), Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsplit : ∀ p ∈ Pz,
        (∑ q ∈ Pz,
          (CentralSelberg.singular n) ^ 2 *
            ((if p ∣ n then (1 : ℝ) / (p : ℝ) else 0) *
              (if q ∣ n then (1 : ℝ) / (q : ℝ) else 0))) =
        (if p ∣ n then (1 : ℝ) / ((p : ℝ) ^ 2) * (CentralSelberg.singular n) ^ 2 else 0) +
        (∑ q ∈ Pz.erase p,
          if p * q ∣ n then (1 : ℝ) / ((p : ℝ) * (q : ℝ)) * (CentralSelberg.singular n) ^ 2 else 0) := by
      intro p hp
      rw [← Finset.add_sum_erase _ _ hp]
      congr 1
      · by_cases hpn : p ∣ n <;> simp [hpn]; ring
      · refine Finset.sum_congr rfl fun q hq => ?_
        have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
        have hp_pr : Nat.Prime p := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
        have hq_pr : Nat.Prime q := (Nat.mem_primesLE.mp (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).1).2
        have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).mpr hqp.symm
        have hdvd : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
          ⟨fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩,
            fun ⟨h1, h2⟩ => hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
        by_cases hpn : p ∣ n <;> by_cases hqn : q ∣ n
        · have hpq : p * q ∣ n := hdvd.mpr ⟨hpn, hqn⟩
          simp [hpn, hqn, hpq]; ring
        · have hpq : ¬ p * q ∣ n := fun h => hqn (hdvd.mp h).2
          simp [hpn, hqn, hpq]
        · have hpq : ¬ p * q ∣ n := fun h => hpn (hdvd.mp h).1
          simp [hpn, hqn, hpq]
        · have hpq : ¬ p * q ∣ n := fun h => hpn (hdvd.mp h).1
          simp [hpn, hqn, hpq]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib]
  -- Bound first (diagonal) sum
  have hdiag :
      (∑ n ∈ Finset.Icc 1 B, ∑ p ∈ Pz,
        if p ∣ n then (1 : ℝ) / ((p : ℝ) ^ 2) * (CentralSelberg.singular n) ^ 2 else 0) ≤
      8 * Real.exp 18 * (B : ℝ) / ((z : ℝ) ^ 2) := by
    rw [Finset.sum_comm]
    have hterm : ∀ p ∈ Pz,
        (∑ n ∈ Finset.Icc 1 B,
          if p ∣ n then (1 : ℝ) / ((p : ℝ) ^ 2) * (CentralSelberg.singular n) ^ 2 else 0) ≤
        4 * Real.exp 18 * (B : ℝ) / (z : ℝ) * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by
      intro p hp
      have hp_pr : Nat.Prime p := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
      have hp_gt : z < p := (Finset.mem_filter.mp hp).2
      have hp2 : 2 < p := by omega
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
      have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      have hbij :
          ∑ n ∈ (Finset.Icc 1 B).filter (fun n => p ∣ n), (CentralSelberg.singular n) ^ 2 =
          ∑ m ∈ Finset.Icc 1 (B / p), (CentralSelberg.singular (p * m)) ^ 2 := by
        refine Finset.sum_bij (fun n _ => n / p) ?_ ?_ ?_ ?_
        · intro n hn
          simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
          rcases hn.2 with ⟨m, rfl⟩
          rw [Nat.mul_div_cancel_left _ hp_pr.pos]
          refine ⟨?_, ?_⟩
          · by_contra h0
            have hm0 : m = 0 := by omega
            subst hm0; omega
          · exact (Nat.le_div_iff_mul_le hp_pr.pos).mpr (by rw [mul_comm]; exact hn.1.2)
        · intro n₁ hn₁ n₂ hn₂ hdiv
          have e1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2
          have e2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2
          rw [← e1, ← e2, hdiv]
        · intro m hm
          simp only [Finset.mem_Icc] at hm
          refine ⟨p * m, ?_, Nat.mul_div_cancel_left m hp_pr.pos⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]
          have hleB : p * m ≤ B := by
            rw [mul_comm]
            exact (Nat.le_div_iff_mul_le hp_pr.pos).mp hm.2
          exact ⟨⟨by nlinarith [hp_pr.two_le], hleB⟩, dvd_mul_right p m⟩
        · intro n hn
          rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]
      rw [hbij]
      have hsum_m :
          ∑ m ∈ Finset.Icc 1 (B / p), (CentralSelberg.singular (p * m)) ^ 2 ≤
          4 * Real.exp 18 * ((B : ℝ) / (p : ℝ)) := by
        calc
          ∑ m ∈ Finset.Icc 1 (B / p), (CentralSelberg.singular (p * m)) ^ 2
            ≤ ∑ m ∈ Finset.Icc 1 (B / p), 4 * (CentralSelberg.singular m) ^ 2 := by
              refine Finset.sum_le_sum fun m hm => ?_
              have hm1 : 0 < m := (Finset.mem_Icc.mp hm).1
              have hle := singular_mul_prime_le hp_pr hp2 hm1
              have hnn : 0 ≤ CentralSelberg.singular (p * m) := by
                linarith [CentralSelberg.singular_one_le (p * m)]
              nlinarith
          _ = 4 * ∑ m ∈ Finset.Icc 1 (B / p), (CentralSelberg.singular m) ^ 2 := by
              rw [← Finset.mul_sum]
          _ ≤ 4 * (Real.exp 18 * ((B / p : ℕ) : ℝ)) := by
              gcongr
              exact sum_Icc_one_singular_sq_le (B / p)
          _ ≤ 4 * (Real.exp 18 * ((B : ℝ) / (p : ℝ))) := by
              gcongr
              exact Nat.cast_div_le
          _ = 4 * Real.exp 18 * ((B : ℝ) / (p : ℝ)) := by ring
      have hzp : (z : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_gt.le
      have hBp : (B : ℝ) / (p : ℝ) ≤ (B : ℝ) / (z : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg B) hz_pos hzp
      calc
        (1 : ℝ) / ((p : ℝ) ^ 2) * ∑ m ∈ Finset.Icc 1 (B / p), (CentralSelberg.singular (p * m)) ^ 2
          ≤ (1 : ℝ) / ((p : ℝ) ^ 2) * (4 * Real.exp 18 * ((B : ℝ) / (p : ℝ))) :=
            mul_le_mul_of_nonneg_left hsum_m (by positivity)
        _ ≤ (1 : ℝ) / ((p : ℝ) ^ 2) * (4 * Real.exp 18 * ((B : ℝ) / (z : ℝ))) := by
            gcongr
        _ = 4 * Real.exp 18 * (B : ℝ) / (z : ℝ) * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by ring
    calc
      (∑ p ∈ Pz, ∑ n ∈ Finset.Icc 1 B,
          if p ∣ n then (1 : ℝ) / ((p : ℝ) ^ 2) * (CentralSelberg.singular n) ^ 2 else 0)
        ≤ ∑ p ∈ Pz, 4 * Real.exp 18 * (B : ℝ) / (z : ℝ) * ((1 : ℝ) / ((p : ℝ) ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = 4 * Real.exp 18 * (B : ℝ) / (z : ℝ) * ∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ 4 * Real.exp 18 * (B : ℝ) / (z : ℝ) * (2 / (z : ℝ)) := by
          gcongr
          exact sum_primes_inv_sq_le hz
      _ = 8 * Real.exp 18 * (B : ℝ) / ((z : ℝ) ^ 2) := by ring
  -- Bound second (off-diagonal) sum
  have hoff :
      (∑ n ∈ Finset.Icc 1 B, ∑ p ∈ Pz, ∑ q ∈ Pz.erase p,
        if p * q ∣ n then (1 : ℝ) / ((p : ℝ) * (q : ℝ)) * (CentralSelberg.singular n) ^ 2 else 0) ≤
      64 * Real.exp 18 * (B : ℝ) / ((z : ℝ) ^ 2) := by
    rw [Finset.sum_comm]
    have hinner : ∀ p ∈ Pz,
        (∑ n ∈ Finset.Icc 1 B, ∑ q ∈ Pz.erase p,
          if p * q ∣ n then (1 : ℝ) / ((p : ℝ) * (q : ℝ)) * (CentralSelberg.singular n) ^ 2 else 0) ≤
        16 * Real.exp 18 * (B : ℝ) * ((1 : ℝ) / ((p : ℝ) ^ 2)) *
          (∑ q ∈ Pz, (1 : ℝ) / ((q : ℝ) ^ 2)) := by
      intro p hp
      rw [Finset.sum_comm]
      have hp_pr : Nat.Prime p := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2
      have hp_gt : z < p := (Finset.mem_filter.mp hp).2
      have hp2 : 2 < p := by omega
      have hterm_q : ∀ q ∈ Pz.erase p,
          (∑ n ∈ Finset.Icc 1 B,
            if p * q ∣ n then (1 : ℝ) / ((p : ℝ) * (q : ℝ)) * (CentralSelberg.singular n) ^ 2 else 0) ≤
          16 * Real.exp 18 * (B : ℝ) * ((1 : ℝ) / ((p : ℝ) ^ 2)) * ((1 : ℝ) / ((q : ℝ) ^ 2)) := by
        intro q hq
        have hq_mem : q ∈ Pz := Finset.mem_of_mem_erase hq
        have hq_pr : Nat.Prime q := (Nat.mem_primesLE.mp (Finset.mem_filter.mp hq_mem).1).2
        have hq_gt : z < q := (Finset.mem_filter.mp hq_mem).2
        have hq2 : 2 < q := by omega
        have hpq_pos : 0 < p * q := Nat.mul_pos hp_pr.pos hq_pr.pos
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        have hbij :
            ∑ n ∈ (Finset.Icc 1 B).filter (fun n => p * q ∣ n), (CentralSelberg.singular n) ^ 2 =
            ∑ m ∈ Finset.Icc 1 (B / (p * q)), (CentralSelberg.singular (p * (q * m))) ^ 2 := by
          refine Finset.sum_bij (fun n _ => n / (p * q)) ?_ ?_ ?_ ?_
          · intro n hn
            simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
            rcases hn.2 with ⟨m, rfl⟩
            rw [Nat.mul_div_cancel_left _ hpq_pos]
            refine ⟨?_, ?_⟩
            · by_contra h0
              have hm0 : m = 0 := by omega
              subst hm0; omega
            · exact (Nat.le_div_iff_mul_le hpq_pos).mpr (by rw [mul_comm]; exact hn.1.2)
          · intro n₁ hn₁ n₂ hn₂ hdiv
            have e1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₁).2
            have e2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hn₂).2
            rw [← e1, ← e2, hdiv]
          · intro m hm
            simp only [Finset.mem_Icc] at hm
            refine ⟨p * q * m, ?_, Nat.mul_div_cancel_left m hpq_pos⟩
            simp only [Finset.mem_filter, Finset.mem_Icc]
            have hleB : p * q * m ≤ B := by
              rw [mul_comm]
              exact (Nat.le_div_iff_mul_le hpq_pos).mp hm.2
            exact ⟨⟨by nlinarith [hpq_pos], hleB⟩, dvd_mul_right (p * q) m⟩
          · intro n hn
            rw [← mul_assoc, Nat.mul_div_cancel' (Finset.mem_filter.mp hn).2]
        rw [hbij]
        have hsum_m :
            ∑ m ∈ Finset.Icc 1 (B / (p * q)), (CentralSelberg.singular (p * (q * m))) ^ 2 ≤
            16 * Real.exp 18 * ((B : ℝ) / ((p : ℝ) * (q : ℝ))) := by
          calc
            ∑ m ∈ Finset.Icc 1 (B / (p * q)), (CentralSelberg.singular (p * (q * m))) ^ 2
              ≤ ∑ m ∈ Finset.Icc 1 (B / (p * q)), 16 * (CentralSelberg.singular m) ^ 2 := by
                refine Finset.sum_le_sum fun m hm => ?_
                have hm1 : 0 < m := (Finset.mem_Icc.mp hm).1
                have hqm1 : 0 < q * m := Nat.mul_pos hq_pr.pos hm1
                have h1 := singular_mul_prime_le hp_pr hp2 hqm1
                have h2 := singular_mul_prime_le hq_pr hq2 hm1
                have hnn : 0 ≤ CentralSelberg.singular (p * (q * m)) := by
                  linarith [CentralSelberg.singular_one_le (p * (q * m))]
                nlinarith
            _ = 16 * ∑ m ∈ Finset.Icc 1 (B / (p * q)), (CentralSelberg.singular m) ^ 2 := by
                rw [← Finset.mul_sum]
            _ ≤ 16 * (Real.exp 18 * ((B / (p * q) : ℕ) : ℝ)) := by
                gcongr
                exact sum_Icc_one_singular_sq_le (B / (p * q))
            _ ≤ 16 * (Real.exp 18 * ((B : ℝ) / ((p * q : ℕ) : ℝ))) := by
                gcongr
                exact Nat.cast_div_le
            _ = 16 * Real.exp 18 * ((B : ℝ) / ((p : ℝ) * (q : ℝ))) := by
                push_cast; ring
        calc
          (1 : ℝ) / ((p : ℝ) * (q : ℝ)) *
              ∑ m ∈ Finset.Icc 1 (B / (p * q)), (CentralSelberg.singular (p * (q * m))) ^ 2
            ≤ (1 : ℝ) / ((p : ℝ) * (q : ℝ)) *
                (16 * Real.exp 18 * ((B : ℝ) / ((p : ℝ) * (q : ℝ)))) :=
              mul_le_mul_of_nonneg_left hsum_m (by positivity)
          _ = 16 * Real.exp 18 * (B : ℝ) * ((1 : ℝ) / ((p : ℝ) ^ 2)) * ((1 : ℝ) / ((q : ℝ) ^ 2)) := by
              ring
      calc
        (∑ q ∈ Pz.erase p, ∑ n ∈ Finset.Icc 1 B,
            if p * q ∣ n then (1 : ℝ) / ((p : ℝ) * (q : ℝ)) * (CentralSelberg.singular n) ^ 2 else 0)
          ≤ ∑ q ∈ Pz.erase p,
              16 * Real.exp 18 * (B : ℝ) * ((1 : ℝ) / ((p : ℝ) ^ 2)) * ((1 : ℝ) / ((q : ℝ) ^ 2)) :=
            Finset.sum_le_sum hterm_q
        _ ≤ ∑ q ∈ Pz,
              16 * Real.exp 18 * (B : ℝ) * ((1 : ℝ) / ((p : ℝ) ^ 2)) * ((1 : ℝ) / ((q : ℝ) ^ 2)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p Pz) (fun _ _ _ => by positivity)
        _ = 16 * Real.exp 18 * (B : ℝ) * ((1 : ℝ) / ((p : ℝ) ^ 2)) *
              ∑ q ∈ Pz, (1 : ℝ) / ((q : ℝ) ^ 2) := by
            rw [← Finset.mul_sum]
    calc
      (∑ p ∈ Pz, ∑ n ∈ Finset.Icc 1 B, ∑ q ∈ Pz.erase p,
          if p * q ∣ n then (1 : ℝ) / ((p : ℝ) * (q : ℝ)) * (CentralSelberg.singular n) ^ 2 else 0)
        ≤ ∑ p ∈ Pz, 16 * Real.exp 18 * (B : ℝ) * ((1 : ℝ) / ((p : ℝ) ^ 2)) *
            (∑ q ∈ Pz, (1 : ℝ) / ((q : ℝ) ^ 2)) :=
          Finset.sum_le_sum hinner
      _ = 16 * Real.exp 18 * (B : ℝ) * (∑ p ∈ Pz, (1 : ℝ) / ((p : ℝ) ^ 2)) ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ 16 * Real.exp 18 * (B : ℝ) * (2 / (z : ℝ)) ^ 2 := by
          gcongr
          exact sum_primes_inv_sq_le hz
      _ = 64 * Real.exp 18 * (B : ℝ) / ((z : ℝ) ^ 2) := by ring
  have hsum_add : 8 * Real.exp 18 * (B : ℝ) / ((z : ℝ) ^ 2) +
      64 * Real.exp 18 * (B : ℝ) / ((z : ℝ) ^ 2) =
      72 * Real.exp 18 * (B : ℝ) / ((z : ℝ) ^ 2) := by ring
  linarith

/-- Mean-square singular series truncation error for `z ≥ 8`. -/
theorem sum_NS_S_sub_SV_sq_le_large {z : ℕ} (hz : 8 ≤ z) {N : ℝ} (hN : 3 ≤ N) :
    let NS := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n)
    ∑ n ∈ NS, (S n - SV z n) ^ 2 ≤ 20000 * Real.exp 18 * N / ((z : ℝ) ^ 2) := by
  intro NS
  have hsub : NS ⊆ Finset.Icc 1 (Nat.floor (2 * N)) := by
    intro n hn
    have h := (Finset.mem_filter.mp hn).1
    simp only [Finset.mem_Icc] at h ⊢
    omega
  have hterm : ∀ n ∈ NS,
      (S n - SV z n) ^ 2 ≤
        128 * (CentralSelberg.singular n) ^ 2 * (sigmaZ z n) ^ 2 +
        512 * (CentralSelberg.singular n) ^ 2 / ((z : ℝ) ^ 2) := by
    intro n hn
    have hmem := Finset.mem_filter.mp hn
    have hn_pos : 0 < n := by
      have := (Finset.mem_Icc.mp hmem.1).1
      omega
    have habs := (abs_SV_sub_S_le hz hmem.2 hn_pos).1
    have hS_le : S n ≤ 2 * CentralSelberg.singular n := by
      rw [S_eq_two_C2_singular]
      have hsing : 0 ≤ CentralSelberg.singular n := by
        linarith [CentralSelberg.singular_one_le n]
      nlinarith [C2_le_one]
    have hS_nn : 0 ≤ S n := by
      rw [S_eq_two_C2_singular]
      have hsing : 0 ≤ CentralSelberg.singular n := by
        linarith [CentralSelberg.singular_one_le n]
      have := C2_pos
      positivity
    have hsq : (S n - SV z n) ^ 2 ≤ (S n) ^ 2 * (4 * sigmaZ z n + 8 / (z : ℝ)) ^ 2 := by
      have h1 : |S n - SV z n| ^ 2 ≤ (S n * (4 * sigmaZ z n + 8 / (z : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at h1
      linarith [show (S n * (4 * sigmaZ z n + 8 / (z : ℝ))) ^ 2 =
        (S n) ^ 2 * (4 * sigmaZ z n + 8 / (z : ℝ)) ^ 2 by ring]
    have hcs : (4 * sigmaZ z n + 8 / (z : ℝ)) ^ 2 ≤ 32 * (sigmaZ z n) ^ 2 + 128 / ((z : ℝ) ^ 2) := by
      have h1 : (4 * sigmaZ z n + 8 / (z : ℝ)) ^ 2 ≤ 2 * (4 * sigmaZ z n) ^ 2 + 2 * (8 / (z : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg (4 * sigmaZ z n - 8 / (z : ℝ))]
      linarith [show 2 * (4 * sigmaZ z n) ^ 2 + 2 * (8 / (z : ℝ)) ^ 2 = 32 * (sigmaZ z n) ^ 2 + 128 / ((z : ℝ) ^ 2) by ring]
    have hS_sq : (S n) ^ 2 ≤ 4 * (CentralSelberg.singular n) ^ 2 := by nlinarith
    have hnn_rhs : 0 ≤ 32 * (sigmaZ z n) ^ 2 + 128 / ((z : ℝ) ^ 2) := by positivity
    calc
      (S n - SV z n) ^ 2
        ≤ (S n) ^ 2 * (4 * sigmaZ z n + 8 / (z : ℝ)) ^ 2 := hsq
      _ ≤ (S n) ^ 2 * (32 * (sigmaZ z n) ^ 2 + 128 / ((z : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ ≤ (4 * (CentralSelberg.singular n) ^ 2) * (32 * (sigmaZ z n) ^ 2 + 128 / ((z : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hS_sq hnn_rhs
      _ = 128 * (CentralSelberg.singular n) ^ 2 * (sigmaZ z n) ^ 2 +
          512 * (CentralSelberg.singular n) ^ 2 / ((z : ℝ) ^ 2) := by ring
  have hB : ((Nat.floor (2 * N) : ℕ) : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
  have h1 := sum_Icc_singular_sq_mul_sigmaZ_sq_le (z := z) (B := Nat.floor (2 * N)) (by omega)
  have h2 := sum_Icc_one_singular_sq_le (Nat.floor (2 * N))
  calc
    ∑ n ∈ NS, (S n - SV z n) ^ 2
      ≤ ∑ n ∈ NS,
          (128 * (CentralSelberg.singular n) ^ 2 * (sigmaZ z n) ^ 2 +
            512 * (CentralSelberg.singular n) ^ 2 / ((z : ℝ) ^ 2)) :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N)),
          (128 * (CentralSelberg.singular n) ^ 2 * (sigmaZ z n) ^ 2 +
            512 * (CentralSelberg.singular n) ^ 2 / ((z : ℝ) ^ 2)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 128 * (∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N)),
            (CentralSelberg.singular n) ^ 2 * (sigmaZ z n) ^ 2) +
        512 / ((z : ℝ) ^ 2) * (∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N)),
            (CentralSelberg.singular n) ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun _ _ => by ring
        · refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 128 * (72 * Real.exp 18 * ((Nat.floor (2 * N) : ℕ) : ℝ) / ((z : ℝ) ^ 2)) +
        512 / ((z : ℝ) ^ 2) * (Real.exp 18 * ((Nat.floor (2 * N) : ℕ) : ℝ)) := by
        gcongr
    _ = 9728 * Real.exp 18 * ((Nat.floor (2 * N) : ℕ) : ℝ) / ((z : ℝ) ^ 2) := by ring
    _ ≤ 9728 * Real.exp 18 * (2 * N) / ((z : ℝ) ^ 2) := by gcongr
    _ = 19456 * (Real.exp 18 * N / ((z : ℝ) ^ 2)) := by ring
    _ ≤ 20000 * (Real.exp 18 * N / ((z : ℝ) ^ 2)) := by
        have hpos : 0 ≤ Real.exp 18 * N / ((z : ℝ) ^ 2) := by positivity
        linarith
    _ = 20000 * Real.exp 18 * N / ((z : ℝ) ^ 2) := by ring

/-- Mean-square singular series difference for `z = 2`. -/
theorem sum_NS_S_sub_SV_sq_le_two {N : ℝ} (hN : 3 ≤ N) :
    let NS := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n)
    ∑ n ∈ NS, (S n - SV 2 n) ^ 2 ≤ (16 * Real.exp 18 + 16) * N := by
  intro NS
  have hsub : NS ⊆ Finset.Icc 1 (Nat.floor (2 * N)) := by
    intro n hn
    have h := (Finset.mem_filter.mp hn).1
    simp only [Finset.mem_Icc] at h ⊢
    omega
  have hV2 : V 2 = 2 := by
    rw [V_eq_prod_primesLE]
    decide
  have hSV2 : ∀ n, SV 2 n ≤ 2 := by
    intro n
    have hle := SV_le_ratio 2 n
    rw [hV2] at hle
    norm_num [Nat.totient_prime Nat.prime_two] at hle
    exact hle
  have hterm : ∀ n ∈ NS, (S n - SV 2 n) ^ 2 ≤ 8 * (CentralSelberg.singular n) ^ 2 + 8 := by
    intro n _
    have hS_le : S n ≤ 2 * CentralSelberg.singular n := by
      rw [S_eq_two_C2_singular]
      have hsing : 0 ≤ CentralSelberg.singular n := by linarith [CentralSelberg.singular_one_le n]
      nlinarith [C2_le_one]
    have hS_nn : 0 ≤ S n := by
      rw [S_eq_two_C2_singular]
      have hsing : 0 ≤ CentralSelberg.singular n := by linarith [CentralSelberg.singular_one_le n]
      have := C2_pos
      positivity
    have hSV_nn : 0 ≤ SV 2 n := SV_nonneg 2 n
    have hSV_le : SV 2 n ≤ 2 := hSV2 n
    nlinarith [sq_nonneg (S n + SV 2 n)]
  have hB : ((Nat.floor (2 * N) : ℕ) : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
  have hcard : ((Finset.Icc 1 (Nat.floor (2 * N))).card : ℝ) ≤ 2 * N := by
    rw [Nat.card_Icc]
    simp only [Nat.add_sub_cancel]
    exact hB
  calc
    ∑ n ∈ NS, (S n - SV 2 n) ^ 2
      ≤ ∑ n ∈ NS, (8 * (CentralSelberg.singular n) ^ 2 + 8) := Finset.sum_le_sum hterm
    _ ≤ ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N)), (8 * (CentralSelberg.singular n) ^ 2 + 8) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 8 * (∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N)), (CentralSelberg.singular n) ^ 2) +
        8 * ((Finset.Icc 1 (Nat.floor (2 * N))).card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ 8 * (Real.exp 18 * ((Nat.floor (2 * N) : ℕ) : ℝ)) + 8 * (2 * N) := by
        gcongr
        exact sum_Icc_one_singular_sq_le (Nat.floor (2 * N))
    _ ≤ 8 * (Real.exp 18 * (2 * N)) + 8 * (2 * N) := by gcongr
    _ = (16 * Real.exp 18 + 16) * N := by ring

/-- Elementary bound `Real.log y ≤ 4 * y ^ (1 / 4 : ℝ)` for `y > 0`. -/
lemma log_le_four_rpow_quarter {y : ℝ} (hy : 0 < y) :
    Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (y ^ (1 / 4 : ℝ)) ≤ y ^ (1 / 4 : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy (1 / 4 : ℝ))]
  rw [Real.log_rpow hy] at h1
  linarith

/-- Elementary numerical bound `Real.exp 2 ≤ 9`. -/
lemma exp_two_le_nine : Real.exp 2 ≤ 9 := by
  have h1 := Real.exp_one_lt_d9
  have hpos : 0 < Real.exp 1 := Real.exp_pos 1
  have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith

/-- Parameter selection for the wheel parameter `z` when `16 ≤ h`. -/
theorem choose_wheel_param {N h : ℝ} (hN : 3 ≤ N)
    (hh_lo : (Real.log (3 * N)) ^ 2 ≤ h) (hh_hi : h ≤ Real.sqrt N) (hh16 : 16 ≤ h) :
    let L := Real.log (3 * N)
    let M := min (h / L ^ 2) (Real.log h)
    let E := 1 / Real.log (2 + M)
    let NS := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n)
    ∃ z : ℕ, 2 ≤ z ∧
      (V z : ℝ) ≤ Real.log h ∧
      (V z : ℝ) ≤ N ∧
      ((V z).totient : ℝ) * Real.log N * Real.log h / h + 1 / (z : ℝ) ≤ 100 * E ∧
      (V z : ℝ) ^ 3 * L ^ 2 / h ≤ 1000 * E ∧
      ∑ n ∈ NS, (S n - SV z n) ^ 2 ≤ (40000 * Real.exp 18 + 2000) * N * E := by
  intro L M E NS
  have hN0 : 0 < N := by linarith
  have hh0 : 0 < h := by linarith
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  have hL_ge2 : 2 ≤ L := by
    have h1 : Real.exp 2 ≤ 3 * N := by linarith [exp_two_le_nine]
    have := Real.log_le_log (Real.exp_pos 2) h1
    rwa [Real.log_exp] at this
  have hlogh_ge2 : 2 ≤ Real.log h := by
    have h1 : Real.exp 2 ≤ h := by linarith [exp_two_le_nine]
    have := Real.log_le_log (Real.exp_pos 2) h1
    rwa [Real.log_exp] at this
  have hM_ge1 : 1 ≤ M := by
    refine le_min ?_ (by linarith)
    rw [one_le_div (by positivity)]
    exact hh_lo
  have hlog2M_pos : 0 < Real.log (2 + M) := Real.log_pos (by linarith)
  have hE_pos : 0 < E := div_pos one_pos hlog2M_pos
  have hlogN_le_L : Real.log N ≤ L := Real.log_le_log hN0 (by linarith)
  have hlogh_le_L : Real.log h ≤ L := by
    have hsqN : Real.sqrt N ≤ 3 * N := by
      have : Real.sqrt N ≤ N := by
        rw [Real.sqrt_le_left hN0.le]
        nlinarith
      linarith
    exact Real.log_le_log hh0 (hh_hi.trans hsqN)
  have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  set z_raw := Nat.floor ((1 / 8 : ℝ) * Real.log (2 + M)) with hz_raw_def
  by_cases hz8 : z_raw < 8
  · -- Subcase B1: z_raw < 8, so log(2 + M) < 64 and E > 1 / 64; choose z = 2.
    refine ⟨2, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
    · have hV2 : V 2 = 2 := by rw [V_eq_prod_primesLE]; decide
      rw [hV2]; push_cast; exact hlogh_ge2
    · have hV2 : V 2 = 2 := by rw [V_eq_prod_primesLE]; decide
      rw [hV2]; push_cast; linarith
    · have hlog_lt64 : Real.log (2 + M) < 64 := by
        have h1 : (1 / 8 : ℝ) * Real.log (2 + M) < (z_raw : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (z_raw : ℝ) ≤ 7 := by exact_mod_cast (show z_raw ≤ 7 by omega)
        linarith
      have hE_ge : (1 : ℝ) / 64 ≤ E := one_div_le_one_div_of_le hlog2M_pos hlog_lt64.le
      have hV2 : V 2 = 2 := by rw [V_eq_prod_primesLE]; decide
      have hphi2 : ((V 2).totient : ℝ) = 1 := by
        rw [hV2]; norm_num [Nat.totient_prime Nat.prime_two]
      rw [hphi2, one_mul]
      have hfrac : Real.log N * Real.log h / h ≤ 1 := by
        rw [div_le_one hh0]
        calc
          Real.log N * Real.log h ≤ L * L := mul_le_mul hlogN_le_L hlogh_le_L (by linarith) (by linarith)
          _ = L ^ 2 := by ring
          _ ≤ h := hh_lo
      push_cast
      linarith
    · have hlog_lt64 : Real.log (2 + M) < 64 := by
        have h1 : (1 / 8 : ℝ) * Real.log (2 + M) < (z_raw : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (z_raw : ℝ) ≤ 7 := by exact_mod_cast (show z_raw ≤ 7 by omega)
        linarith
      have hE_ge : (1 : ℝ) / 64 ≤ E := one_div_le_one_div_of_le hlog2M_pos hlog_lt64.le
      have hV2 : V 2 = 2 := by rw [V_eq_prod_primesLE]; decide
      rw [hV2]; push_cast
      have hL2h : L ^ 2 / h ≤ 1 := (div_le_one hh0).mpr hh_lo
      have h1 : (2 : ℝ) ^ 3 * L ^ 2 / h = 8 * (L ^ 2 / h) := by ring
      rw [h1]
      linarith
    · have hlog_lt64 : Real.log (2 + M) < 64 := by
        have h1 : (1 / 8 : ℝ) * Real.log (2 + M) < (z_raw : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (z_raw : ℝ) ≤ 7 := by exact_mod_cast (show z_raw ≤ 7 by omega)
        linarith
      have hE_ge : (1 : ℝ) / 64 ≤ E := one_div_le_one_div_of_le hlog2M_pos hlog_lt64.le
      have hsum := sum_NS_S_sub_SV_sq_le_two hN
      have hexp : 0 < Real.exp 18 := Real.exp_pos 18
      calc
        ∑ n ∈ NS, (S n - SV 2 n) ^ 2 ≤ (16 * Real.exp 18 + 16) * N := hsum
        _ ≤ (40000 * Real.exp 18 + 2000) * N * (1 / 64) := by nlinarith
        _ ≤ (40000 * Real.exp 18 + 2000) * N * E := by gcongr
  · -- Subcase B2: 8 ≤ z_raw.
    have hz8' : 8 ≤ z_raw := by omega
    have hz_pos : (0 : ℝ) < (z_raw : ℝ) := by exact_mod_cast (show 0 < z_raw by omega)
    have hlog_ge64 : 64 ≤ Real.log (2 + M) := by
      have h1 : (8 : ℝ) ≤ (z_raw : ℝ) := by exact_mod_cast hz8'
      have h2 : (z_raw : ℝ) ≤ (1 / 8 : ℝ) * Real.log (2 + M) := Nat.floor_le (by positivity)
      linarith
    have h2M_ge : Real.exp 64 ≤ 2 + M := by
      have := Real.exp_le_exp.mpr hlog_ge64
      rwa [Real.exp_log (by linarith)] at this
    have hM_ge2 : 2 ≤ M := by
      have he64 : (4 : ℝ) ≤ Real.exp 64 := by
        have := Real.add_one_le_exp (64 : ℝ)
        linarith
      linarith
    -- Primorial bound: V z_raw ≤ 4 ^ z_raw ≤ (2 + M) ^ (1 / 4 : ℝ)
    have hV_le_rpow : (V z_raw : ℝ) ≤ (2 + M) ^ (1 / 4 : ℝ) := by
      have h4 : V z_raw ≤ 4 ^ z_raw := primorial_le_four_pow z_raw
      have h4r : (V z_raw : ℝ) ≤ (4 : ℝ) ^ z_raw := by exact_mod_cast h4
      have hlog4 : Real.log 4 ≤ 2 := by
        have h1 : (4 : ℝ) ≤ Real.exp 2 := by
          have := Real.add_one_le_exp (1 : ℝ)
          have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith
        have := Real.log_le_log (by norm_num) h1
        rwa [Real.log_exp] at this
      have hz_le : (z_raw : ℝ) ≤ (1 / 8 : ℝ) * Real.log (2 + M) := Nat.floor_le (by positivity)
      calc
        (V z_raw : ℝ) ≤ (4 : ℝ) ^ z_raw := h4r
        _ = Real.exp ((z_raw : ℝ) * Real.log 4) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
        _ ≤ Real.exp ((1 / 8 : ℝ) * Real.log (2 + M) * 2) := by
            apply Real.exp_le_exp.mpr
            exact mul_le_mul hz_le hlog4 (Real.log_nonneg (by norm_num)) (by positivity)
        _ = Real.exp (Real.log (2 + M) * (1 / 4 : ℝ)) := by ring_nf
        _ = (2 + M) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_def_of_pos (by linarith)]
    have hrpow_le_M : (2 + M) ^ (1 / 4 : ℝ) ≤ M := by
      have hM2 : 4 ≤ M ^ 2 := by nlinarith
      have h1 : 2 + M ≤ M ^ (4 : ℕ) := by
        have : M ^ (4 : ℕ) = (M ^ 2) * (M ^ 2) := by ring
        nlinarith
      have h2 : 2 + M ≤ M ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact h1
      have h3 := Real.rpow_le_rpow (by linarith) h2 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_mul (by linarith)] at h3
      norm_num at h3
      exact h3
    have hV_le_logh : (V z_raw : ℝ) ≤ Real.log h :=
      hV_le_rpow.trans (hrpow_le_M.trans (min_le_right _ _))
    have hV_le_N : (V z_raw : ℝ) ≤ N := by
      have h3 : Real.log h ≤ h := by linarith [Real.log_le_sub_one_of_pos hh0]
      have h4 : Real.sqrt N ≤ N := by
        rw [Real.sqrt_le_left hN0.le]
        nlinarith
      exact hV_le_logh.trans (h3.trans (hh_hi.trans h4))
    have h1_div_z : 1 / (z_raw : ℝ) ≤ 9 * E := by
      have hlt : (1 / 8 : ℝ) * Real.log (2 + M) < (z_raw : ℝ) + 1 := Nat.lt_floor_add_one _
      have hz9 : (z_raw : ℝ) + 1 ≤ (9 / 8 : ℝ) * (z_raw : ℝ) := by
        have : (8 : ℝ) ≤ (z_raw : ℝ) := by exact_mod_cast hz8'
        linarith
      have hlog_le : Real.log (2 + M) ≤ 9 * (z_raw : ℝ) := by linarith
      show 1 / (z_raw : ℝ) ≤ 9 * (1 / Real.log (2 + M))
      rw [mul_one_div, div_le_div_iff₀ hz_pos hlog2M_pos]
      linarith
    have h8E : (V z_raw : ℝ) ^ 3 * L ^ 2 / h ≤ 8 * E := by
      have hL2h : L ^ 2 / h ≤ 1 / M := by
        have hM_le : M ≤ h / L ^ 2 := min_le_left _ _
        have h1 : M * L ^ 2 ≤ h := (le_div_iff₀ (by positivity)).mp hM_le
        rw [div_le_div_iff₀ hh0 (by linarith)]
        linarith
      have hV3 : (V z_raw : ℝ) ^ 3 ≤ (2 + M) ^ (3 / 4 : ℝ) := by
        calc
          (V z_raw : ℝ) ^ 3 ≤ ((2 + M) ^ (1 / 4 : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hV_le_rpow 3
          _ = ((2 + M) ^ (1 / 4 : ℝ)) ^ ((3 : ℕ) : ℝ) := by rw [Real.rpow_natCast]
          _ = (2 + M) ^ ((1 / 4 : ℝ) * ((3 : ℕ) : ℝ)) := by rw [← Real.rpow_mul (by linarith)]
          _ = (2 + M) ^ (3 / 4 : ℝ) := by norm_num
      have hquot : (2 + M) ^ (3 / 4 : ℝ) / M ≤ 2 / (2 + M) ^ (1 / 4 : ℝ) := by
        have hpos_q : 0 < (2 + M) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
        rw [div_le_div_iff₀ (by linarith) hpos_q]
        rw [← Real.rpow_add (by linarith)]
        norm_num
        linarith
      have hlog_rpow : Real.log (2 + M) ≤ 4 * (2 + M) ^ (1 / 4 : ℝ) :=
        log_le_four_rpow_quarter (by linarith)
      have hinv_rpow : 1 / (2 + M) ^ (1 / 4 : ℝ) ≤ 4 * E := by
        show 1 / (2 + M) ^ (1 / 4 : ℝ) ≤ 4 * (1 / Real.log (2 + M))
        rw [mul_one_div, div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _) hlog2M_pos]
        linarith
      calc
        (V z_raw : ℝ) ^ 3 * L ^ 2 / h
          = (V z_raw : ℝ) ^ 3 * (L ^ 2 / h) := by ring
        _ ≤ (2 + M) ^ (3 / 4 : ℝ) * (1 / M) :=
            mul_le_mul hV3 hL2h (by positivity) (Real.rpow_nonneg (by linarith) _)
        _ = (2 + M) ^ (3 / 4 : ℝ) / M := by ring
        _ ≤ 2 / (2 + M) ^ (1 / 4 : ℝ) := hquot
        _ = 2 * (1 / (2 + M) ^ (1 / 4 : ℝ)) := by ring
        _ ≤ 2 * (4 * E) := by gcongr
        _ = 8 * E := by ring
    refine ⟨z_raw, by omega, hV_le_logh, hV_le_N, ?_, by linarith, ?_⟩
    · have hphi_le : ((V z_raw).totient : ℝ) ≤ (V z_raw : ℝ) ^ 3 := by
        have h1 : (V z_raw).totient ≤ V z_raw := Nat.totient_le _
        have h2 : (1 : ℝ) ≤ (V z_raw : ℝ) := by exact_mod_cast V_pos z_raw
        have h1r : ((V z_raw).totient : ℝ) ≤ (V z_raw : ℝ) := by exact_mod_cast h1
        have hsq : (V z_raw : ℝ) ≤ (V z_raw : ℝ) ^ 2 := by nlinarith
        have hcu : (V z_raw : ℝ) ^ 2 ≤ (V z_raw : ℝ) ^ 3 := by
          have : (V z_raw : ℝ) ^ 3 = (V z_raw : ℝ) ^ 2 * (V z_raw : ℝ) := by ring
          nlinarith
        linarith
      have hterm1 : ((V z_raw).totient : ℝ) * Real.log N * Real.log h / h ≤
          (V z_raw : ℝ) ^ 3 * L ^ 2 / h := by
        have hlog_prod : Real.log N * Real.log h ≤ L ^ 2 := by
          rw [sq]
          exact mul_le_mul hlogN_le_L hlogh_le_L (by linarith) (by linarith)
        have hnum : ((V z_raw).totient : ℝ) * (Real.log N * Real.log h) ≤
            (V z_raw : ℝ) ^ 3 * L ^ 2 :=
          mul_le_mul hphi_le hlog_prod (by positivity) (by positivity)
        have hdiv := div_le_div_of_nonneg_right hnum hh0.le
        simpa only [mul_assoc] using hdiv
      linarith
    · have hsum := sum_NS_S_sub_SV_sq_le_large hz8' hN
      have hz_sq : 1 / ((z_raw : ℝ) ^ 2) ≤ 2 * E := by
        have h1 : 1 / (z_raw : ℝ) ≤ 1 / 8 :=
          one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hz8')
        have h2 : 1 / ((z_raw : ℝ) ^ 2) = (1 / (z_raw : ℝ)) * (1 / (z_raw : ℝ)) := by ring
        rw [h2]
        calc
          (1 / (z_raw : ℝ)) * (1 / (z_raw : ℝ)) ≤ (1 / 8) * (9 * E) :=
            mul_le_mul h1 h1_div_z (by positivity) (by norm_num)
          _ ≤ 2 * E := by linarith
      calc
        ∑ n ∈ NS, (S n - SV z_raw n) ^ 2
          ≤ 20000 * Real.exp 18 * N / ((z_raw : ℝ) ^ 2) := hsum
        _ = 20000 * Real.exp 18 * N * (1 / ((z_raw : ℝ) ^ 2)) := by ring
        _ ≤ 20000 * Real.exp 18 * N * (2 * E) := by gcongr
        _ = 40000 * Real.exp 18 * N * E := by ring
        _ ≤ (40000 * Real.exp 18 + 2000) * N * E := by
            have : 0 ≤ 2000 * N * E := by positivity
            linarith

/-- Trivial bound for Part (i) when `h < 16`. -/
theorem small_h_part_i {N h : ℝ} (hN : 3 ≤ N)
    (hh_lo : (Real.log (3 * N)) ^ 2 ≤ h) (hh_hi : h ≤ Real.sqrt N) (hh16 : h < 16)
    (lo hi : ℝ) (lc rc : Bool) (hlo : 0 ≤ lo) (hlohi : lo ≤ hi) (hhi : hi ≤ h) :
    let E := 1 / Real.log (2 + min (h / (Real.log (3 * N)) ^ 2) (Real.log h))
    let NS := (Finset.Icc (Nat.floor N + 1) (Nat.floor (2 * N))).filter (fun n : ℕ => Even n)
    let TS := (Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ =>
      (if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧
      (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi))
    (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n - t)) - (hi - lo) * S n) ^ 2) ≤
        (50000 * Real.exp 18 + 500000) * N * h ^ 2 * E ∧
    (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (n + t)) - (hi - lo) * S n) ^ 2) ≤
        (50000 * Real.exp 18 + 500000) * N * h ^ 2 * E := by
  intro E NS TS
  have hN0 : 0 < N := by linarith
  have hL_pos : 0 < Real.log (3 * N) := Real.log_pos (by linarith)
  have hL_lt4 : Real.log (3 * N) < 4 := by nlinarith
  have h3N_lt : 3 * N < Real.exp 4 := by
    have := Real.exp_lt_exp.mpr hL_lt4
    rwa [Real.exp_log (by linarith)] at this
  have hN_lt20 : N < 20 := by
    have he2 : Real.exp 2 < 7.5 := by
      have h1 := Real.exp_one_lt_d9
      have hpos : 0 < Real.exp 1 := Real.exp_pos 1
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have he4 : Real.exp 4 < 60 := by
      have hpos2 : 0 < Real.exp 2 := Real.exp_pos 2
      have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      nlinarith
    linarith
  have hh_pos : 0 < h := by nlinarith
  have hM_le : min (h / (Real.log (3 * N)) ^ 2) (Real.log h) ≤ Real.log h := min_le_right _ _
  have h2M_le : 2 + min (h / (Real.log (3 * N)) ^ 2) (Real.log h) ≤ 18 := by
    have hlh : Real.log h ≤ h := by linarith [Real.log_le_sub_one_of_pos hh_pos]
    linarith
  have hM_ge1 : 1 ≤ min (h / (Real.log (3 * N)) ^ 2) (Real.log h) := by
    refine le_min ((one_le_div (by positivity)).mpr hh_lo) ?_
    have hL2 : 2 ≤ Real.log (3 * N) := by
      have h1 : Real.exp 2 ≤ 3 * N := by linarith [exp_two_le_nine]
      have := Real.log_le_log (Real.exp_pos 2) h1
      rwa [Real.log_exp] at this
    have hh4 : 4 ≤ h := by nlinarith
    have h1 : Real.exp 1 ≤ h := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hlog2M_pos : 0 < Real.log (2 + min (h / (Real.log (3 * N)) ^ 2) (Real.log h)) :=
    Real.log_pos (by linarith)
  have hlog2M_le : Real.log (2 + min (h / (Real.log (3 * N)) ^ 2) (Real.log h)) ≤ 18 := by
    have h1 := Real.log_le_log (by linarith) h2M_le
    have h2 : Real.log 18 ≤ 18 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 18)]
    linarith
  have hE_ge : (1 : ℝ) / 18 ≤ E := one_div_le_one_div_of_le hlog2M_pos hlog2M_le
  have hTS_card : (TS.card : ℝ) ≤ h := by
    have hsub : TS ⊆ Finset.Icc 1 (Nat.floor h) := Finset.filter_subset _ _
    have hc : TS.card ≤ (Finset.Icc 1 (Nat.floor h)).card := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hh_pos.le)
  have hNS_sub : NS ⊆ Finset.Icc 1 (Nat.floor (2 * N)) := by
    intro n hn
    have h := (Finset.mem_filter.mp hn).1
    simp only [Finset.mem_Icc] at h ⊢
    omega
  have hNS_card : (NS.card : ℝ) ≤ 2 * N := by
    have hc : NS.card ≤ (Finset.Icc 1 (Nat.floor (2 * N))).card := Finset.card_le_card hNS_sub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
    exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (by linarith))
  have hw_le5 : ∀ m : ℕ, m ≤ 60 → w m ≤ 5 := by
    intro m hm
    have hm60 : (m : ℝ) ≤ 60 := by exact_mod_cast hm
    have h1 : w m ≤ Real.log 60 := w_le_log hm60 (by norm_num)
    have h60 : (60 : ℝ) ≤ Real.exp 5 := by
      have he1 : (2.5 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (6 : ℝ) ≤ Real.exp 2 := by
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have h4 : (36 : ℝ) ≤ Real.exp 4 := by
        have hsq : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
        nlinarith
      have h5 : Real.exp 5 = Real.exp 4 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith
    have hlog60 : Real.log 60 ≤ 5 := by
      have := Real.log_le_log (by norm_num) h60
      rwa [Real.log_exp] at this
    linarith
  have hbound : ∀ (sgn : Bool),
      (∑ n ∈ NS, ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) - (hi - lo) * S n) ^ 2) ≤
        (50000 * Real.exp 18 + 500000) * N * h ^ 2 * E := by
    intro sgn
    have hterm : ∀ n ∈ NS,
        ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) - (hi - lo) * S n) ^ 2 ≤
          2 * (25 * h) ^ 2 + 8 * h ^ 2 * (CentralSelberg.singular n) ^ 2 := by
      intro n hn
      have hn2N : n ≤ Nat.floor (2 * N) := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
      have hn40 : n ≤ 40 := by
        have : (n : ℝ) ≤ 2 * N := (Nat.cast_le.mpr hn2N).trans (Nat.floor_le (by linarith))
        exact_mod_cast (show (n : ℝ) ≤ 40 by linarith)
      have hR_le : ∑ t ∈ TS, w t * w (if sgn then n - t else n + t) ≤ 25 * h := by
        calc
          ∑ t ∈ TS, w t * w (if sgn then n - t else n + t)
            ≤ ∑ _t ∈ TS, (25 : ℝ) := by
              refine Finset.sum_le_sum fun t ht => ?_
              have ht_le : t ≤ Nat.floor h := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1).2
              have ht16 : t ≤ 16 := by
                have : (t : ℝ) ≤ h := (Nat.cast_le.mpr ht_le).trans (Nat.floor_le hh_pos.le)
                exact_mod_cast (show (t : ℝ) ≤ 16 by linarith)
              have hwt : w t ≤ 5 := hw_le5 t (by omega)
              have hwnt : w (if sgn then n - t else n + t) ≤ 5 := by
                apply hw_le5
                cases sgn <;> simp <;> omega
              have h1 := w_nonneg t
              have h2 := w_nonneg (if sgn then n - t else n + t)
              nlinarith
          _ = (TS.card : ℝ) * 25 := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ h * 25 := by gcongr
          _ = 25 * h := by ring
      have hR_nn : 0 ≤ ∑ t ∈ TS, w t * w (if sgn then n - t else n + t) :=
        Finset.sum_nonneg (fun t _ => mul_nonneg (w_nonneg _) (w_nonneg _))
      have hS_le : (hi - lo) * S n ≤ 2 * h * CentralSelberg.singular n := by
        have hS2 : S n ≤ 2 * CentralSelberg.singular n := by
          rw [S_eq_two_C2_singular]
          have hsing : 0 ≤ CentralSelberg.singular n := by linarith [CentralSelberg.singular_one_le n]
          nlinarith [C2_le_one]
        have hSnn : 0 ≤ S n := by
          rw [S_eq_two_C2_singular]
          have hsing : 0 ≤ CentralSelberg.singular n := by linarith [CentralSelberg.singular_one_le n]
          have := C2_pos; positivity
        have hlen : hi - lo ≤ h := by linarith
        calc
          (hi - lo) * S n ≤ h * (2 * CentralSelberg.singular n) :=
            mul_le_mul hlen hS2 hSnn hh_pos.le
          _ = 2 * h * CentralSelberg.singular n := by ring
      have hS_nn : 0 ≤ (hi - lo) * S n := by
        have hSnn : 0 ≤ S n := by
          rw [S_eq_two_C2_singular]
          have hsing : 0 ≤ CentralSelberg.singular n := by linarith [CentralSelberg.singular_one_le n]
          have := C2_pos; positivity
        exact mul_nonneg (by linarith) hSnn
      nlinarith [sq_nonneg ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) + (hi - lo) * S n)]
    calc
      ∑ n ∈ NS, ((∑ t ∈ TS, w t * w (if sgn then n - t else n + t)) - (hi - lo) * S n) ^ 2
        ≤ ∑ n ∈ NS, (2 * (25 * h) ^ 2 + 8 * h ^ 2 * (CentralSelberg.singular n) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (NS.card : ℝ) * (1250 * h ^ 2) +
          8 * h ^ 2 * ∑ n ∈ NS, (CentralSelberg.singular n) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ ≤ (2 * N) * (1250 * h ^ 2) +
          8 * h ^ 2 * ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N)), (CentralSelberg.singular n) ^ 2 := by
          have h1 : (NS.card : ℝ) * (1250 * h ^ 2) ≤ (2 * N) * (1250 * h ^ 2) := by gcongr
          have h2 : ∑ n ∈ NS, (CentralSelberg.singular n) ^ 2 ≤
              ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N)), (CentralSelberg.singular n) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hNS_sub (fun _ _ _ => sq_nonneg _)
          have h3 : 8 * h ^ 2 * ∑ n ∈ NS, (CentralSelberg.singular n) ^ 2 ≤
              8 * h ^ 2 * ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * N)), (CentralSelberg.singular n) ^ 2 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          linarith
      _ ≤ 2500 * N * h ^ 2 + 8 * h ^ 2 * (Real.exp 18 * ((Nat.floor (2 * N) : ℕ) : ℝ)) := by
          have h1 := sum_Icc_one_singular_sq_le (Nat.floor (2 * N))
          nlinarith [sq_nonneg h]
      _ ≤ 2500 * N * h ^ 2 + 8 * h ^ 2 * (Real.exp 18 * (2 * N)) := by
          have hB : ((Nat.floor (2 * N) : ℕ) : ℝ) ≤ 2 * N := Nat.floor_le (by linarith)
          have hexp : 0 < Real.exp 18 := Real.exp_pos 18
          have h1 : Real.exp 18 * ((Nat.floor (2 * N) : ℕ) : ℝ) ≤ Real.exp 18 * (2 * N) :=
            mul_le_mul_of_nonneg_left hB hexp.le
          have h2 : 8 * h ^ 2 * (Real.exp 18 * ((Nat.floor (2 * N) : ℕ) : ℝ)) ≤
              8 * h ^ 2 * (Real.exp 18 * (2 * N)) := mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith
      _ = (16 * Real.exp 18 + 2500) * N * h ^ 2 := by ring
      _ ≤ (50000 * Real.exp 18 + 500000) * N * h ^ 2 * (1 / 18) := by
          have hpos : 0 ≤ N * h ^ 2 := by positivity
          have hexp : 0 < Real.exp 18 := Real.exp_pos 18
          nlinarith
      _ ≤ (50000 * Real.exp 18 + 500000) * N * h ^ 2 * E := by
          have hpos : 0 ≤ (50000 * Real.exp 18 + 500000) * N * h ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left hE_ge hpos
  exact ⟨by simpa using hbound true, by simpa using hbound false⟩

end

end KcDeviationSmallPrimeGrh
