import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.ErrD
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.KcShiftThm115RTupleAverage.LocalRoots

open Finset KcShiftP71.TypeI

namespace KcShiftTuple

/-- Group both Vaughan indices before applying Bombieri–Vinogradov. The
extra divisor factor in the summand allows for the reduced root classes. -/
theorem group_pair_moduli (U : ℝ) (D : Finset ℕ) (M : ℕ)
    (hM : ∀ i ∈ I12 U, ∀ j ∈ I12 U, ∀ e ∈ D, hS i * hS j * e ∈ Icc 1 M)
    (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ i ∈ I12 U, ∑ j ∈ I12 U, ∑ e ∈ D,
      ((hS i * hS j * e).divisors.card : ℝ) * f (hS i * hS j * e) ≤
      4 * ∑ m ∈ Icc 1 M, (m.divisors.card : ℝ) ^ 5 * f m := by
  classical
  let I := I12 U
  let h := fun p : (ℕ ⊕ (ℕ × ℕ)) × (ℕ ⊕ (ℕ × ℕ)) => hS p.1 * hS p.2
  have hb (m : ℕ) (hm : m ∈ Icc 1 M) :
      (((I ×ˢ I).filter (fun p => h p ∣ m)).card : ℝ) ≤ 4 * (m.divisors.card : ℝ) ^ 4 := by
    have h0 : m ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hm).1
    let J := I.filter (fun i => hS i ∣ m)
    have hs : (I ×ˢ I).filter (fun p => h p ∣ m) ⊆ J ×ˢ J := by
      intro p hp
      obtain ⟨hI, hd⟩ := mem_filter.mp hp
      obtain ⟨hi,hj⟩ := mem_product.mp hI
      exact mem_product.mpr ⟨mem_filter.mpr ⟨hi, (dvd_mul_right _ _).trans hd⟩,
        mem_filter.mpr ⟨hj, (dvd_mul_left _ _).trans hd⟩⟩
    have hc := card_le_card hs
    rw [card_product] at hc
    have hJ : (J.card : ℝ) ≤ 2 * (m.divisors.card : ℝ) ^ 2 := by
      exact_mod_cast card_I12_dvd_le U m h0
    calc _ ≤ (J.card : ℝ) * J.card := by exact_mod_cast hc
         _ ≤ (2 * (m.divisors.card : ℝ) ^ 2) * (2 * (m.divisors.card : ℝ) ^ 2) :=
           mul_le_mul hJ hJ (by positivity) (by positivity)
         _ = _ := by ring
  rw [← sum_product']
  have hs := sum_pairs_le (I ×ˢ I) h (fun p hp => mul_ne_zero
    (hS_ne_zero U p.1 (mem_product.mp hp).1) (hS_ne_zero U p.2 (mem_product.mp hp).2)) D M
    (fun p hp => hM p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2) _ hb
    (fun m => (m.divisors.card : ℝ) * f m) (fun m => mul_nonneg (by positivity) (hf m))
  refine hs.trans_eq ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro m _
  ring

/-- The prime progression error in the two-index expansion on page 59,
with all Vaughan pairs and every sieve divisor in the stated modulus range. -/
theorem pair_progression_error (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in Filter.atTop, ∀ (U : ℝ) (D : Finset ℕ),
      (∀ i ∈ I12 U, ∀ j ∈ I12 U, ∀ e ∈ D, hS i * hS j * e ∈ Icc 1 ⌊Y ^ (9 / 20 : ℝ)⌋₊) →
      ∑ i ∈ I12 U, ∑ j ∈ I12 U, ∑ e ∈ D,
        ((hS i * hS j * e).divisors.card : ℝ) * ChenCore.maxPrimeAPError Y (hS i * hS j * e) ≤
        C * Y * Real.log Y ^ (-A) := by
  obtain ⟨C, hC, hBV⟩ := PrimeBV.max_prime_bv_weighted (9 / 20 : ℝ) (by norm_num) 5 A hA
  refine ⟨4 * C, by positivity, ?_⟩
  filter_upwards [hBV] with Y hY
  intro U D hM
  exact (group_pair_moduli U D _ hM _ (PrimeBV.maxPrimeAPError_nonneg Y)).trans
    ((mul_le_mul_of_nonneg_left hY (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring))

/-- The modulus-one term arises when the main term uses the weighted count
of primes instead of the logarithmic integral. -/
theorem pair_normalization_error (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in Filter.atTop, ∀ (U : ℝ) (D : Finset ℕ),
      (∀ i ∈ I12 U, ∀ j ∈ I12 U, ∀ e ∈ D, hS i * hS j * e ∈ Icc 1 ⌊Y ^ (9 / 20 : ℝ)⌋₊) →
      ∑ i ∈ I12 U, ∑ j ∈ I12 U, ∑ e ∈ D,
        ((hS i * hS j * e).divisors.card : ℝ) *
          (ChenCore.maxPrimeAPError Y 1 / ((hS i * hS j * e).totient : ℝ)) ≤
        C * Y * Real.log Y ^ (-A) := by
  obtain ⟨C, hC, hE⟩ := PrimeBV.max_prime_bv_weighted 0 (by norm_num) 0 (A + 33) (by linarith)
  refine ⟨8 * 2 ^ (33 : ℕ) * C, by positivity, ?_⟩
  filter_upwards [hE, Filter.eventually_ge_atTop (Real.exp 1)] with Y hY hY0
  have hY1 : 1 ≤ Y := (Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hY0
  have hYpos : 0 < Y := lt_of_lt_of_le zero_lt_one hY1
  have hL : 1 ≤ Real.log Y := (Real.le_log_iff_exp_le hYpos).mpr hY0
  have hL0 : 0 < Real.log Y := by linarith
  have hE1 : ChenCore.maxPrimeAPError Y 1 ≤ C * Y * Real.log Y ^ (-(A + 33)) := by simpa using hY
  intro U D hM
  let M := ⌊Y ^ (9 / 20 : ℝ)⌋₊
  have hM1 : 1 ≤ M := Nat.le_floor (by simpa using Real.one_le_rpow hY1 (by norm_num : 0 ≤ (9 / 20 : ℝ)))
  have hMY : (M : ℝ) ≤ Y := (Nat.floor_le (Real.rpow_nonneg hYpos.le _)).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num : (9 / 20 : ℝ) ≤ 1))
  have ht := ExceptionalModuli.sum_divisors_pow_div_totient_le 5 M hM1
  norm_num only [Nat.reducePow, Nat.reduceAdd] at ht
  have hlM : Real.log (M : ℝ) ≤ Real.log Y := Real.log_le_log (by exact_mod_cast (show 0 < M from hM1)) hMY
  have hPow : (1 + Real.log (M : ℝ)) ^ 33 ≤ (2 * Real.log Y) ^ 33 :=
    pow_le_pow_left₀ (by have := Real.log_nonneg (by exact_mod_cast hM1 : (1 : ℝ) ≤ M); linarith) (by linarith) _
  have hnn := PrimeBV.maxPrimeAPError_nonneg Y 1
  have hG := group_pair_moduli U D M hM (fun m => ChenCore.maxPrimeAPError Y 1 / m.totient)
    (fun m => div_nonneg hnn (by positivity))
  refine hG.trans ?_
  calc 4 * ∑ m ∈ Icc 1 M, (m.divisors.card : ℝ) ^ 5 * (ChenCore.maxPrimeAPError Y 1 / (m.totient : ℝ))
      = 4 * (ChenCore.maxPrimeAPError Y 1 * (∑ m ∈ Icc 1 M, (m.divisors.card : ℝ) ^ 5 / m.totient)) := by
        congr 1
        rw [mul_sum]
        apply sum_congr rfl
        intros
        ring
    _ ≤ 4 * (C * Y * Real.log Y ^ (-(A + 33)) * (2 * (2 * Real.log Y) ^ 33)) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul hE1 (ht.trans (by linarith))
          (sum_nonneg fun m _ => by positivity) (by positivity)) (by norm_num)
    _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (Real.log Y) 33]
        have hp : Real.log Y ^ (-(A + 33)) * Real.log Y ^ (33 : ℝ) = Real.log Y ^ (-A) := by
          rw [← Real.rpow_add hL0]; congr 1; ring
        linear_combination (8 * (2 : ℝ) ^ (33 : ℕ) * C * Y) * hp

/-- At the sieving primes each of the two forms contributes at most one
reduced class. The product of the local cardinalities is bounded by τ(m). -/
theorem pair_root_multiplicity {e m : ℕ} (N : ℤ) (a : Fin 2 → ℕ) (he : e ∣ m)
    (hm : m ≠ 0) (hN : ∀ p ∈ e.primeFactors, ¬ (p : ℤ) ∣ N) :
    ∏ p ∈ e.primeFactors, (roots N a p).card ≤ m.divisors.card := by
  classical
  have he0 : e ≠ 0 := fun h => hm (by simpa [h] using he)
  have hc (p : ℕ) (hp : p ∈ e.primeFactors) : (roots N a p).card ≤ 2 := by
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    rw [roots_eq_image N a (hN p hp)]
    refine card_image_le.trans (card_filter_le _ _ |>.trans ?_)
    simp
  calc ∏ p ∈ e.primeFactors, (roots N a p).card ≤ ∏ _p ∈ e.primeFactors, 2 := prod_le_prod hc
       _ ≤ e.divisors.card := by
         rw [Nat.card_divisors he0]
         apply prod_le_prod
         intro p hp
         have := (Nat.Prime.dvd_iff_one_le_factorization (Nat.prime_of_mem_primeFactors hp) he0).mp
           (Nat.dvd_of_mem_primeFactors hp)
         omega
       _ ≤ m.divisors.card := card_le_card (fun d hd => Nat.mem_divisors.mpr
         ⟨(Nat.dvd_of_mem_divisors hd).trans he,hm⟩)

/-- Both AP error terms of `mixed_progressions`, summed over the actual pair
of Vaughan index sets. The estimate is uniform over the two coefficients. -/
theorem pair_sieve_ap_error (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y : ℝ in Filter.atTop, ∀ (U : ℝ) (D : Finset ℕ) (N : ℤ) (a : Fin 2 → ℕ),
      (∀ e ∈ D, ∀ p ∈ e.primeFactors, ¬ (p : ℤ) ∣ N) →
      (∀ i ∈ I12 U, ∀ j ∈ I12 U, ∀ e ∈ D, hS i * hS j * e ∈ Icc 1 ⌊Y ^ (9 / 20 : ℝ)⌋₊) →
      ∑ i ∈ I12 U, ∑ j ∈ I12 U, ∑ e ∈ D, ((∏ p ∈ e.primeFactors, (roots N a p).card : ℕ) : ℝ) *
        (ChenCore.maxPrimeAPError Y (hS i * hS j * e) +
          ChenCore.maxPrimeAPError Y 1 / ((hS i * hS j * e).totient : ℝ)) ≤ C * Y * Real.log Y ^ (-A) := by
  obtain ⟨C, hC, h₁⟩ := pair_progression_error A hA
  obtain ⟨C', hC', h₂⟩ := pair_normalization_error A hA
  refine ⟨C + C', by positivity, ?_⟩
  filter_upwards [h₁,h₂] with Y h₁Y h₂Y
  intro U D N a hN hM
  have hl := add_le_add (h₁Y U D hM) (h₂Y U D hM)
  simp_rw [← sum_add_distrib, ← mul_add] at hl
  refine (sum_le_sum (fun i hi => sum_le_sum (fun j hj => sum_le_sum (fun e he => ?_)))).trans
    (hl.trans_eq (by ring))
  have hm : hS i * hS j * e ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (hM i hi j hj e he)).1
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (PrimeBV.maxPrimeAPError_nonneg _ _)
    (div_nonneg (PrimeBV.maxPrimeAPError_nonneg _ _) (by positivity)))
  exact_mod_cast pair_root_multiplicity N a (dvd_mul_left _ _) hm (hN e he)

end KcShiftTuple
