import Mathlib

-- Independent proof of the explicit divisor bound in Nero-17, GoldbachBelowTwo.
-- https://github.com/Nero-17/goldbach-below-two/blob/42aa1e5976dce65dc63631490c0f67958089c104/lean/GoldbachBelowTwo/Distribution/WP57/DivisorBound.lean#L86-L89

-- Bernoulli handles both sides of the cutoff, with a loss only for small primes.
private theorem divisor_factor_bound {b x : ℝ} (hb : 1 < b) (hx : b ≤ x) (k : ℕ) :
    (k : ℝ) + 1 ≤ (1 - b⁻¹)⁻¹ * x ^ k := by
  have bp : 0 < b := by linarith
  have hsmall : 0 < 1 - b⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)
  have hconst : 1 - b⁻¹ ≤ 1 := sub_le_self _ (by positivity)
  have hslope : 1 - b⁻¹ ≤ x - 1 := by
    have h : 2 - b ≤ b⁻¹ := by
      rw [← one_div, le_div_iff₀ bp]
      nlinarith [sq_nonneg (b - 1)]
    linarith
  apply (le_inv_mul_iff₀ hsmall).mpr
  refine le_trans ?_ (one_add_mul_sub_le_pow (show -1 ≤ x by linarith) k)
  linarith [mul_le_mul_of_nonneg_left hslope (Nat.cast_nonneg (α := ℝ) k)]

private theorem divisor_count_bound {t T : ℝ} (ht : 0 < t) (hT : 0 ≤ T)
    (hcut : T ^ t = 2) {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.card : ℝ) ≤ ((1 - ((2 : ℝ) ^ t)⁻¹)⁻¹) ^ ⌊T⌋₊ * (n : ℝ) ^ t := by
  classical
  let K := (1 - ((2 : ℝ) ^ t)⁻¹)⁻¹
  have hb : 1 < (2 : ℝ) ^ t := Real.one_lt_rpow (by norm_num) ht
  have hK : 1 ≤ K := (one_le_inv₀ (sub_pos.mpr (inv_lt_one_of_one_lt₀ hb))).mpr
    (sub_le_self _ (by positivity))
  have hcard : (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ T)).card ≤ ⌊T⌋₊ := by
    have hs : n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ T) ⊆ Finset.Ioc 0 ⌊T⌋₊ := by
      intro p hp
      obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Ioc.mpr ⟨(Nat.prime_of_mem_primeFactors hmem).pos, Nat.le_floor hle⟩
    simpa using Finset.card_le_card hs
  have hprod : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ t) = (n : ℝ) ^ t := by
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    have heq := congrArg (fun a : ℕ => (a : ℝ)) (Nat.prod_primeFactors_pow_factorization hn)
    push_cast at heq
    rw [← heq]
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn]
      push_cast
      rfl
    _ ≤ ∏ p ∈ n.primeFactors,
        (if (p : ℝ) ≤ T then K else 1) * ((p : ℝ) ^ n.factorization p) ^ t := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      rw [← Real.rpow_natCast_mul (by positivity), mul_comm _ t,
        Real.rpow_mul_natCast (by positivity)]
      split_ifs with h
      · exact divisor_factor_bound hb (Real.rpow_le_rpow (by norm_num) hp2 ht.le) _
      · have hx : 2 ≤ (p : ℝ) ^ t := hcut ▸
          Real.rpow_le_rpow hT (le_of_not_ge h) ht.le
        rw [one_mul]
        refine le_trans ?_ (one_add_mul_sub_le_pow (show -1 ≤ (p : ℝ) ^ t by linarith) _)
        linarith [mul_le_mul_of_nonneg_left hx
          (Nat.cast_nonneg (α := ℝ) (n.factorization p))]
    _ = K ^ (n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ T)).card * (n : ℝ) ^ t := by
      rw [Finset.prod_mul_distrib, hprod, ← Finset.prod_filter _ (fun _ => K), Finset.prod_const]
    _ ≤ K ^ ⌊T⌋₊ * (n : ℝ) ^ t :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK hcard) (by positivity)

theorem Conjectures.Goldbach.PortExplicitDivisorPowerGrowth : (by
  classical
  exact
    ∀ {c e : ℝ}, 0 < c → 0 < e → ∀ {n : ℕ}, n ≠ 0 →
      let D := (1 - (2 : ℝ) ^ (-e / c)) ^ (-(c * (⌊(2 : ℝ) ^ (c / e)⌋₊ : ℝ)))
      (n.divisors.card : ℝ) ^ c ≤ D * (n : ℝ) ^ e) := by
  intro c e hc he n hn
  dsimp only
  have ht : 0 < e / c := div_pos he hc
  have hcut : ((2 : ℝ) ^ (c / e)) ^ (e / c) = 2 := by
    rw [← Real.rpow_mul (by norm_num), show c / e * (e / c) = 1 by field_simp,
      Real.rpow_one]
  have hb := divisor_count_bound ht (by positivity) hcut hn
  have hpos : 0 < 1 - ((2 : ℝ) ^ (e / c))⁻¹ :=
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) ht))
  refine (Real.rpow_le_rpow (by positivity) hb hc.le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    div_mul_cancel₀ _ hc.ne', neg_div, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (e / c),
    ← Real.rpow_natCast_mul (by positivity), Real.inv_rpow hpos.le,
    Real.rpow_neg hpos.le, mul_comm _ c]
