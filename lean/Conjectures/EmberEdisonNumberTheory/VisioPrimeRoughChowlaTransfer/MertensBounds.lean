import Conjectures.EmberEdisonNumberTheory.VisioPrimeRoughChowlaTransfer.Mertens

/-
SPDX-License-Identifier: Apache-2.0
Support module for the mathematics of Visio-Vanitas, adapted from the sieve
parity toolkit. The upstream namespaces, declarations and proofs are kept
verbatim; only comments, file level resource settings and upstream audit
commands were removed.
https://github.com/Visio-Vanitas/goldbach-sieve-parity-toolkit/blob/45d84ca2e8d1cbf91c205cdf0f42d087002edae4/lean/ZArith/MertensBounds.lean
-/

open scoped BigOperators

namespace ZArith

lemma pow_le_exp_mul_factorial (m : ℕ) :
    (m : ℝ) ^ m ≤ Real.exp (m : ℝ) * (m.factorial : ℝ) := by
  have hexp := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) by positivity) (m + 1)
  have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
  have hsingle : (m : ℝ) ^ m / (m.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (m + 1), (m : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (m : ℝ) ^ i / (i.factorial : ℝ)) (fun i _ => by positivity) hmem
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hle : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := hsingle.trans hexp
  rwa [div_le_iff₀ hfac_pos] at hle

lemma tail_series_bound (Λ : ℝ) (r M : ℕ) (hΛ_nn : 0 ≤ Λ) (hr : 5 * Λ ≤ (2 * r : ℝ)) :
    (∑ m ∈ Finset.Ioc (2 * r) M, Λ ^ m / (m.factorial : ℝ)) ≤
      3 * ((3 : ℝ) / 5) ^ (2 * r) := by
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hterm : ∀ m ∈ Finset.Ioc (2 * r) M, Λ ^ m / (m.factorial : ℝ) ≤ ((3 : ℝ) / 5) ^ m := by
    intro m hm
    have hm_gt : 2 * r < m := (Finset.mem_Ioc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    have hst := pow_le_exp_mul_factorial m
    have hexp_eq : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by
      rw [← Real.exp_nat_mul, mul_one]
    have hfac_ge : ((m : ℝ) / 3) ^ m ≤ (m.factorial : ℝ) := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      calc
        (m : ℝ) ^ m ≤ (Real.exp 1) ^ m * (m.factorial : ℝ) := by rwa [← hexp_eq]
        _ ≤ 3 ^ m * (m.factorial : ℝ) := by
              refine mul_le_mul_of_nonneg_right ?_ hfac_pos.le
              exact pow_le_pow_left₀ (Real.exp_pos 1).le he m
        _ = (m.factorial : ℝ) * 3 ^ m := by ring
    have h5Λ : 5 * Λ ≤ (m : ℝ) := by
      have : (2 * r : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_gt.le
      linarith
    have hratio : Λ / ((m : ℝ) / 3) ≤ 3 / 5 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc
      Λ ^ m / (m.factorial : ℝ)
          ≤ Λ ^ m / ((m : ℝ) / 3) ^ m :=
            div_le_div_of_nonneg_left (pow_nonneg hΛ_nn m) (by positivity) hfac_ge
      _ = (Λ / ((m : ℝ) / 3)) ^ m := (div_pow _ _ _).symm
      _ ≤ ((3 : ℝ) / 5) ^ m := pow_le_pow_left₀ (by positivity) hratio m
  calc
    (∑ m ∈ Finset.Ioc (2 * r) M, Λ ^ m / (m.factorial : ℝ))
        ≤ ∑ m ∈ Finset.Ioc (2 * r) M, ((3 : ℝ) / 5) ^ m := Finset.sum_le_sum hterm
    _ ≤ ∑ m ∈ (Finset.range (M + 1)).image (fun k => k + (2 * r + 1)), ((3 : ℝ) / 5) ^ m := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro m hm
          rcases Finset.mem_Ioc.mp hm with ⟨h1, h2⟩
          exact Finset.mem_image.mpr ⟨m - (2 * r + 1), Finset.mem_range.mpr (by omega), by omega⟩
    _ = ∑ k ∈ Finset.range (M + 1), ((3 : ℝ) / 5) ^ (k + (2 * r + 1)) := by
          rw [Finset.sum_image (fun _ _ _ _ h => by omega)]
    _ = ((3 : ℝ) / 5) ^ (2 * r + 1) * ∑ k ∈ Finset.range (M + 1), ((3 : ℝ) / 5) ^ k := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _; rw [pow_add, mul_comm]
    _ ≤ ((3 : ℝ) / 5) ^ (2 * r + 1) * (5 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [geom_sum_eq (by norm_num : (3 : ℝ) / 5 ≠ 1)]
          have hnn : (0 : ℝ) ≤ ((3 : ℝ) / 5) ^ (M + 1) := by positivity
          have heq : (((3 : ℝ) / 5) ^ (M + 1) - 1) / ((3 : ℝ) / 5 - 1) =
              (5 / 2) * (1 - ((3 : ℝ) / 5) ^ (M + 1)) := by ring
          linarith
    _ ≤ 3 * ((3 : ℝ) / 5) ^ (2 * r) := by
          rw [pow_succ]
          have hnn : (0 : ℝ) ≤ ((3 : ℝ) / 5) ^ (2 * r) := by positivity
          linarith

lemma card_subsets_lt (B m : ℕ) :
    ((Finset.range B).powerset.filter (fun S => S.card < m)).card ≤ m * (B + 1) ^ m := by
  have hsub : (Finset.range B).powerset.filter (fun S => S.card < m) ⊆
      (Finset.range m).biUnion (fun j => (Finset.range B).powersetCard j) := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hpow, hlt⟩
    exact Finset.mem_biUnion.mpr ⟨S.card, Finset.mem_range.mpr hlt,
      Finset.mem_powersetCard.mpr ⟨Finset.mem_powerset.mp hpow, rfl⟩⟩
  calc
    ((Finset.range B).powerset.filter (fun S => S.card < m)).card
        ≤ ((Finset.range m).biUnion (fun j => (Finset.range B).powersetCard j)).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range m, ((Finset.range B).powersetCard j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range m, B.choose j := by
          apply Finset.sum_congr rfl
          intro j _; rw [Finset.card_powersetCard, Finset.card_range]
    _ ≤ ∑ _j ∈ Finset.range m, (B + 1) ^ m := by
          apply Finset.sum_le_sum
          intro j hj
          have hjlt : j < m := Finset.mem_range.mp hj
          calc
            B.choose j ≤ B ^ j := Nat.choose_le_pow B j
            _ ≤ (B + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ B) j
            _ ≤ (B + 1) ^ m := Nat.pow_le_pow_right (Nat.succ_pos B) hjlt.le
    _ = m * (B + 1) ^ m := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

lemma interval_reciprocal_prime_bounds (lam : ℝ) (hlam : 100 ≤ lam) :
    Real.log 2 - 55 / lam ≤
      (∑ p ∈ (Finset.Ioc ⌊Real.exp lam⌋₊ ⌊Real.exp (2 * lam)⌋₊).filter Nat.Prime,
        (1 : ℝ) / (p : ℝ)) ∧
    (∑ p ∈ (Finset.Ioc ⌊Real.exp lam⌋₊ ⌊Real.exp (2 * lam)⌋₊).filter Nat.Prime,
      (1 : ℝ) / (p : ℝ)) ≤
      Real.log 2 + 55 / lam := by
  set N₁ := ⌊Real.exp lam⌋₊
  set N₂ := ⌊Real.exp (2 * lam)⌋₊
  have hexp_ge : 100 ≤ Real.exp lam := by
    have := Real.add_one_le_exp lam
    linarith
  have hexp2_ge : Real.exp lam * Real.exp lam = Real.exp (2 * lam) := by
    rw [← Real.exp_add]; congr 1; ring
  have hN1_le : (N₁ : ℝ) ≤ Real.exp lam := Nat.floor_le (Real.exp_pos lam).le
  have hN1_gt : Real.exp lam - 1 < (N₁ : ℝ) := Nat.sub_one_lt_floor (Real.exp lam)
  have hN2_le : (N₂ : ℝ) ≤ Real.exp (2 * lam) := Nat.floor_le (Real.exp_pos (2 * lam)).le
  have hN2_gt : Real.exp (2 * lam) - 1 < (N₂ : ℝ) := Nat.sub_one_lt_floor (Real.exp (2 * lam))
  have hN1_ge3 : 3 ≤ N₁ := Nat.le_floor (by linarith : (3 : ℝ) ≤ Real.exp lam)
  have hN1_lt_N2 : N₁ < N₂ := by
    have hlt : ((N₁ + 1 : ℕ) : ℝ) ≤ Real.exp (2 * lam) := by push_cast; nlinarith
    have h1 : N₁ + 1 ≤ N₂ := Nat.le_floor hlt
    omega
  have hN1_half : Real.exp lam / 2 ≤ (N₁ : ℝ) := by linarith
  have hN2_half : Real.exp (2 * lam) / 2 ≤ (N₂ : ℝ) := by nlinarith
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hlogN1_le : Real.log (N₁ : ℝ) ≤ lam := by
    calc
      Real.log (N₁ : ℝ) ≤ Real.log (Real.exp lam) :=
        Real.log_le_log (by linarith) hN1_le
      _ = lam := Real.log_exp lam
  have hlogN1_ge : lam - 1 ≤ Real.log (N₁ : ℝ) := by
    have h1 : lam - Real.log 2 ≤ Real.log (N₁ : ℝ) := by
      calc
        lam - Real.log 2 = Real.log (Real.exp lam / 2) := by
            rw [Real.log_div (Real.exp_pos lam).ne' (by norm_num), Real.log_exp]
        _ ≤ Real.log (N₁ : ℝ) := Real.log_le_log (by positivity) hN1_half
    linarith
  have hlogN2_le : Real.log (N₂ : ℝ) ≤ 2 * lam := by
    calc
      Real.log (N₂ : ℝ) ≤ Real.log (Real.exp (2 * lam)) :=
        Real.log_le_log (by nlinarith) hN2_le
      _ = 2 * lam := Real.log_exp (2 * lam)
  have hlogN2_ge : 2 * lam - 1 ≤ Real.log (N₂ : ℝ) := by
    have h1 : 2 * lam - Real.log 2 ≤ Real.log (N₂ : ℝ) := by
      calc
        2 * lam - Real.log 2 = Real.log (Real.exp (2 * lam) / 2) := by
            rw [Real.log_div (Real.exp_pos (2 * lam)).ne' (by norm_num), Real.log_exp]
        _ ≤ Real.log (N₂ : ℝ) := Real.log_le_log (by positivity) hN2_half
    linarith
  have h25_le : 25 / Real.log (N₁ : ℝ) ≤ 50 / lam := by
    have hhalf : lam / 2 ≤ Real.log (N₁ : ℝ) := by linarith
    calc
      25 / Real.log (N₁ : ℝ) ≤ 25 / (lam / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) hhalf
      _ = 50 / lam := by ring
  have hll_upper : Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)) ≤
      Real.log 2 + 2 / lam := by
    have h1 : Real.log (Real.log (N₂ : ℝ)) ≤ Real.log (2 * lam) :=
      Real.log_le_log (by linarith) hlogN2_le
    have h2 : Real.log (lam - 1) ≤ Real.log (Real.log (N₁ : ℝ)) :=
      Real.log_le_log (by linarith) hlogN1_ge
    have h3 : Real.log (2 * lam) - Real.log (lam - 1) =
        Real.log 2 + Real.log (lam / (lam - 1)) := by
      rw [Real.log_mul (by norm_num) (by linarith), Real.log_div (by linarith) (by linarith)]
      ring
    have h4 : Real.log (lam / (lam - 1)) ≤ 2 / lam := by
      have ha := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < lam) (by linarith : 0 < lam - 1))
      have hb : lam / (lam - 1) - 1 = 1 / (lam - 1) := by
        field_simp [(show lam - 1 ≠ 0 by linarith)]
        ring
      have hc : 1 / (lam - 1) ≤ 2 / lam := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      linarith
    linarith
  have hll_lower : Real.log 2 - 2 / lam ≤
      Real.log (Real.log (N₂ : ℝ)) - Real.log (Real.log (N₁ : ℝ)) := by
    have h1 : Real.log (2 * lam - 1) ≤ Real.log (Real.log (N₂ : ℝ)) :=
      Real.log_le_log (by linarith) hlogN2_ge
    have h2 : Real.log (Real.log (N₁ : ℝ)) ≤ Real.log lam :=
      Real.log_le_log (by linarith) hlogN1_le
    have h3 : Real.log (2 * lam - 1) - Real.log lam =
        Real.log 2 - Real.log ((2 * lam) / (2 * lam - 1)) := by
      rw [Real.log_div (by linarith) (by linarith), Real.log_mul (by norm_num) (by linarith)]
      ring
    have h4 : Real.log ((2 * lam) / (2 * lam - 1)) ≤ 2 / lam := by
      have ha := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 2 * lam) (by linarith : 0 < 2 * lam - 1))
      have hb : (2 * lam) / (2 * lam - 1) - 1 = 1 / (2 * lam - 1) := by
        field_simp [(show 2 * lam - 1 ≠ 0 by linarith)]
        ring
      have hc : 1 / (2 * lam - 1) ≤ 2 / lam := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      linarith
    linarith
  have hrec := reciprocal_prime_sum_interval N₁ N₂ hN1_ge3 hN1_lt_N2
  have h52 : 50 / lam + 2 / lam ≤ 55 / lam := by
    have : 50 / lam + 2 / lam = 52 / lam := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by norm_num) (by linarith)
  constructor
  · linarith only [hrec.1, hll_lower, h25_le, h52]
  · linarith only [hrec.2, hll_upper, h25_le, h52]

lemma excised_primes_sum_le (H : ℕ) (hH : 4 ≤ H) (u : ℝ) (hu : 1 ≤ u) :
    (∑ p ∈ (Finset.Icc 1 H).filter (fun p => Nat.Prime p ∧ p ∣ H ∧ Real.exp u < (p : ℝ)),
      (1 : ℝ) / (p : ℝ)) ≤
    (Real.log (H : ℝ) / u) * Real.exp (-u) := by
  set E := (Finset.Icc 1 H).filter (fun p => Nat.Prime p ∧ p ∣ H ∧ Real.exp u < (p : ℝ))
  have hprod_dvd : (∏ p ∈ E, p) ∣ H := by
    refine Finset.prod_primes_dvd H ?_ ?_
    · intro p hp; exact (Finset.mem_filter.mp hp).2.1.prime
    · intro p hp; exact (Finset.mem_filter.mp hp).2.2.1
  have hprod_le : ((∏ p ∈ E, p : ℕ) : ℝ) ≤ (H : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (by omega : 0 < H) hprod_dvd
  have hcard_bound : (E.card : ℝ) * u ≤ Real.log (H : ℝ) := by
    have h1 : (Real.exp u) ^ E.card ≤ ((∏ p ∈ E, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos u).le) ?_
      intro p hp
      exact (Finset.mem_filter.mp hp).2.2.2.le
    have h2 : Real.exp ((E.card : ℝ) * u) ≤ (H : ℝ) := by
      rw [mul_comm, Real.exp_mul, Real.rpow_natCast]
      exact h1.trans hprod_le
    have h3 := Real.log_le_log (Real.exp_pos _) h2
    rwa [Real.log_exp] at h3
  have hcard_le : (E.card : ℝ) ≤ Real.log (H : ℝ) / u := by
    rwa [le_div_iff₀ (by linarith)]
  calc
    (∑ p ∈ E, (1 : ℝ) / (p : ℝ))
        ≤ ∑ _p ∈ E, Real.exp (-u) := by
          apply Finset.sum_le_sum
          intro p hp
          have hgt : Real.exp u < (p : ℝ) := (Finset.mem_filter.mp hp).2.2.2
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (Real.exp_pos u) hgt.le
    _ = (E.card : ℝ) * Real.exp (-u) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.log (H : ℝ) / u) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le

end ZArith
