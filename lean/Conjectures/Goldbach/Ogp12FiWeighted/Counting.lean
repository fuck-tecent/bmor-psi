import Conjectures.Goldbach.Ogp12FiWeighted.Core
import Conjectures.Goldbach.Jacobi1829TwoSquaresRepresentationFormula.AuthorJacobi
import Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.Helpers

namespace Conjectures.Goldbach.Ogp12FiWeighted_aux

open Finset ArithmeticFunction JacobiTwoSquaresPort
open Conjectures.Goldbach.SingleNPrimeSquareConditionalBridgeGrh.Helpers
noncomputable section

theorem rep_bound {n : ℕ} (hn : 1 ≤ n) : (repTwoSquaresFinset n).card ≤ 4 * n.divisors.card := by
  have hrep : (repTwoSquares n : ℤ) ≤ 4 * n.divisors.card := by
    rw [repTwoSquares_eq_four_mul_sum_chi4 hn]
    gcongr
    calc
      _ ≤ ∑ _d ∈ n.divisors, (1 : ℤ) := by
        apply sum_le_sum
        intro d _
        rw [ZMod.χ₄_nat_eq_if_mod_four]
        split_ifs <;> norm_num
      _ = _ := by simp
  rw [repTwoSquaresFinset_card]
  exact_mod_cast hrep

theorem fiber_card (S : Finset (ℕ × ℤ)) {n : ℕ} (hn : 1 ≤ n) :
    (S.filter fun z => normSq z = n).card ≤ 4 * n.divisors.card := by
  refine le_trans ?_ (rep_bound hn)
  refine card_le_card_of_injOn (fun z => ((z.1 : ℤ), z.2)) ?_ ?_
  · intro z hz
    have hh := (mem_filter.mp hz).2
    rw [normSq_eq] at hh
    apply mem_repTwoSquaresFinset.mpr
    simp only [← hh, Nat.cast_add, Nat.cast_pow, Int.natAbs_sq]
  · intro z _ w _ he
    exact Prod.ext (Int.ofNat_inj.mp (congrArg Prod.fst he)) (congrArg (@Prod.snd ℤ ℤ) he)

theorem tau_mangoldt_le (n : ℕ) : tau n * vonMangoldt n ≤ 2 * Real.log n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff _).mp hn
    rw [tau, Nat.divisors_prime_pow hp, card_map, card_range,
      vonMangoldt_apply_pow hk.ne', vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow,
      ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (Nat.one_le_cast.mpr hp.pos))
    exact_mod_cast (show k + 1 ≤ 2 * k by omega)
  · rw [vonMangoldt_eq_zero_iff.mpr hn, mul_zero]
    rcases n.eq_zero_or_pos with rfl | hn'
    · simp
    · exact mul_nonneg (by norm_num) (Real.log_nonneg (Nat.one_le_cast.mpr hn'))

lemma weight_le {X : ℝ} {q c : ℕ} (hX : 1 ≤ X) {z : ℕ × ℤ} (hz : z ∈ pairs X q c) :
    weight z ≤ Real.log X ^ 2 := by
  have hlog := Real.log_nonneg hX
  obtain ⟨⟨hu, hu'⟩, _⟩ := mem_product.mp (mem_filter.mp hz).1 |>.imp_left mem_Icc.mp
  have hcast : ∀ n ∈ Icc 1 ⌊X⌋₊, vonMangoldt n ≤ Real.log X := by
    intro n hn
    exact vonMangoldt_le_log.trans (Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hn).1)
      ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))))
  rw [weight, sq]
  exact mul_le_mul (hcast _ (mem_Icc.mpr ⟨hu, hu'⟩)) (hcast _ (norm_mem hz))
    vonMangoldt_nonneg hlog

lemma fiber_mass_le {X : ℝ} (hX : 1 ≤ X) (S : Finset (ℕ × ℤ))
    {n : ℕ} (hn : n ∈ Icc 1 ⌊X⌋₊) :
    (∑ z ∈ S with normSq z = n, weight z) ≤ 8 * Real.log X ^ 2 := by
  obtain ⟨hn₁, hnX⟩ := mem_Icc.mp hn
  have hlog := Real.log_nonneg hX
  have hm : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  have hn' : (n : ℝ) ≤ X := (Nat.cast_le.mpr hnX).trans (Nat.floor_le (by linarith))
  calc
    _ ≤ ∑ _z ∈ S with normSq _z = n, Real.log X * vonMangoldt n := by
      refine sum_le_sum fun z hz => ?_
      have hz' := (mem_filter.mp hz).2
      rw [weight, hz']
      refine mul_le_mul_of_nonneg_right (vonMangoldt_le_log.trans ?_) hm
      rcases z.1.eq_zero_or_pos with h | h
      · simpa only [h, Nat.cast_zero, Real.log_zero] using hlog
      apply Real.log_le_log (Nat.cast_pos.mpr h)
      exact le_trans (Nat.cast_le.mpr (by rw [normSq_eq] at hz'; nlinarith : z.1 ≤ n)) hn'
    _ ≤ (4 * tau n) * (Real.log X * vonMangoldt n) := by
      rw [sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      unfold tau
      exact_mod_cast fiber_card S hn₁
    _ = 4 * Real.log X * (tau n * vonMangoldt n) := by ring
    _ ≤ 4 * Real.log X * (2 * Real.log X) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (tau_mangoldt_le n).trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (Nat.cast_pos.mpr hn₁) hn') (by norm_num))
    _ = _ := by ring

lemma mass_on_norms {X : ℝ} (hX : 1 ≤ X) {S : Finset (ℕ × ℤ)} {T : Finset ℕ}
    (hT : T ⊆ Icc 1 ⌊X⌋₊) (h : ∀ z ∈ S, normSq z ∈ T) :
    (∑ z ∈ S, weight z) ≤ T.card * (8 * Real.log X ^ 2) := by
  rw [← sum_fiberwise_of_maps_to h weight, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun n hn => fiber_mass_le hX S (hT hn)

theorem mass_le {X : ℝ} {q : ℕ} (hX : 1 ≤ X) (hq : 1 ≤ q) (hqX : (q : ℝ) ≤ X) (c : ℕ) :
    mass X q c ≤ 16 * (Real.log X) ^ 2 * X / q := by
  let T := (Icc 1 ⌊X⌋₊).filter fun n => n % q = c % q
  have ht : T.card ≤ ⌊X⌋₊ / q + 1 := by
    rw [← card_range (⌊X⌋₊ / q + 1)]
    refine card_le_card_of_injOn (fun n => n / q) ?_ ?_
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
    · intro n hn m hm he
      have hr := (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm
      change n / q = m / q at he
      have h := Nat.div_add_mod n q
      rw [he, hr, Nat.div_add_mod] at h
      exact h.symm
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have ht' : (T.card : ℝ) ≤ X / q + X / q := by
    refine (Nat.cast_le.mpr ht).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.cast_div_le.trans (div_le_div_of_nonneg_right
      (Nat.floor_le (by linarith)) hq'.le)) ((one_le_div hq').mpr hqX)
  have hnorm : ∀ z ∈ pairs X q c, normSq z ∈ T :=
    fun _ hz => mem_filter.mpr ⟨norm_mem hz, (mem_pairs.mp hz).2.2⟩
  refine (mass_on_norms hX (filter_subset _ _) hnorm).trans ?_
  refine (mul_le_mul_of_nonneg_right ht' (by positivity : 0 ≤ 8 * Real.log X ^ 2)).trans_eq ?_
  ring

end
end Conjectures.Goldbach.Ogp12FiWeighted_aux
