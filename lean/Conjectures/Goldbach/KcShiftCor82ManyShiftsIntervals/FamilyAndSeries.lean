import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.Defs

open scoped BigOperators

namespace KcShiftCor82

theorem Ser_ge_one (N : ℤ) : (1 : ℝ) ≤ Ser N := by
  classical
  let f (p : ℕ) : ℝ :=
    if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hpart (n : ℕ) :
      ((n : ℝ) + 2) / (2 * ((n : ℝ) + 1)) ≤ ∏ p ∈ Finset.range (n + 3), f p := by
    induction n with
    | zero =>
      norm_num [f, Finset.prod_range_succ]
    | succ n ih =>
      rw [show n.succ + 3 = (n + 3) + 1 by omega, Finset.prod_range_succ]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hf : 1 - 1 / ((n : ℝ) + 2) ^ 2 ≤ f (n + 3) := by
        dsimp only [f]
        split_ifs
        · push_cast
          ring_nf <;> exact le_rfl
        · exact sub_le_self _ (by positivity)
      have hnn : 0 ≤ 1 - 1 / ((n : ℝ) + 2) ^ 2 := by
        exact sub_nonneg.mpr (div_le_one_of_le₀ (by nlinarith) (sq_nonneg _))
      calc
        ((n.succ : ℝ) + 2) / (2 * ((n.succ : ℝ) + 1)) =
            (((n : ℝ) + 2) / (2 * ((n : ℝ) + 1))) * (1 - 1 / ((n : ℝ) + 2) ^ 2) := by
              push_cast
              rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
              field_simp [h1.ne', h2.ne'] <;> ring
        _ ≤ _ := mul_le_mul ih hf hnn (le_trans (by positivity) ih)
  have hC : (1 / 2 : ℝ) ≤ ∏' p : ℕ, f p := by
    by_cases hm : Multipliable f
    · apply ge_of_tendsto' (hm.hasProd.tendsto_prod_nat.comp (Filter.tendsto_add_atTop_nat 3))
      intro n
      apply le_trans _ (hpart n)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith
    · rw [tprod_eq_one_of_not_multipliable hm]
      norm_num
  have hN : (1 : ℝ) ≤ ∏ p ∈ N.natAbs.primeFactors,
      if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
    apply Finset.one_le_prod₀
    intro p _
    split_ifs with h
    · have hp : (2 : ℝ) < p := by exact_mod_cast h
      exact (one_le_div (by linarith)).mpr (by linarith)
    · exact le_rfl
  change _ ≤ (2 * ∏' p : ℕ, f p) * _
  have h2 : (1 : ℝ) ≤ 2 * ∏' p : ℕ, f p := by linarith
  exact one_le_mul_of_one_le_of_one_le h2 hN

theorem Sa_ge_one (N : ℤ) (a : ℕ) : (1 : ℝ) ≤ Sa N a := by
  classical
  have hp : (1 : ℝ) ≤ ∏ p ∈ a.primeFactors,
      if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1 := by
    apply Finset.one_le_prod₀
    intro p _
    split_ifs with h
    · have hp : (2 : ℝ) < p := by exact_mod_cast h
      exact (one_le_div (by linarith)).mpr (by linarith)
    · exact le_rfl
  exact one_le_mul_of_one_le_of_one_le (Ser_ge_one N) hp

theorem Sa_pos (N : ℤ) (a : ℕ) : 0 < Sa N a :=
  lt_of_lt_of_le zero_lt_one (Sa_ge_one N a)

theorem positive_of_mem_mset {k a : ℕ} {B x : ℝ} (ha : a ∈ mset k B x) : 0 < a := by
  classical
  obtain ⟨f, hf, _, rfl⟩ := (Finset.mem_filter.mp ha).2
  exact Finset.prod_pos (fun i _ => (hf i).pos)

theorem Ser_le_two_natAbs {N : ℤ} (hN : N ≠ 0) :
    |Ser N| ≤ 2 * (N.natAbs : ℝ) := by
  classical
  have hSn : 0 ≤ Ser N := zero_le_one.trans (Ser_ge_one N)
  rw [abs_of_nonneg hSn]
  let f (p : ℕ) : ℝ :=
    if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
  have hC : (∏' p : ℕ, f p) ≤ 1 := by
    by_cases hm : Multipliable f
    · apply le_of_tendsto' hm.hasProd.tendsto_prod_nat
      intro n
      apply Finset.prod_le_one₀
      · intro p _
        dsimp only [f]
        split_ifs with hp
        · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
          apply sub_nonneg.mpr
          apply div_le_one_of_le₀ _ (sq_nonneg _)
          nlinarith
        · exact zero_le_one
      · intro p _
        dsimp only [f]
        split_ifs
        · exact sub_le_self _ (by positivity)
        · exact le_rfl
    · rw [tprod_eq_one_of_not_multipliable hm]
  let P : ℝ := ∏ p ∈ N.natAbs.primeFactors,
    if 2 < p then ((p : ℝ) - 1) / ((p : ℝ) - 2) else 1
  have hP0 : 0 ≤ P := by
    apply Finset.prod_nonneg
    intro p _
    split_ifs with h
    · have hp : (2 : ℝ) < p := by exact_mod_cast h
      exact div_nonneg (by linarith) (by linarith)
    · exact zero_le_one
  have hP : P ≤ ∏ p ∈ N.natAbs.primeFactors, (p : ℝ) := by
    apply Finset.prod_le_prod₀
    · intro p _
      split_ifs with h
      · have hp : (2 : ℝ) < p := by exact_mod_cast h
        exact div_nonneg (by linarith) (by linarith)
      · exact zero_le_one
    · intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
      split_ifs with h
      · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
        calc
          ((p : ℝ) - 1) / ((p : ℝ) - 2) ≤ 2 := by
            apply (div_le_iff₀ (by linarith : (0 : ℝ) < (p : ℝ) - 2)).2
            linarith
          _ ≤ (p : ℝ) := hp2
      · linarith
  have hrad : (∏ p ∈ N.natAbs.primeFactors, (p : ℝ)) ≤ (N.natAbs : ℝ) := by
    have hn : (∏ p ∈ N.natAbs.primeFactors, p) ≤ N.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hN) (Nat.prod_primeFactors_dvd N.natAbs)
    have hr : ((∏ p ∈ N.natAbs.primeFactors, p : ℕ) : ℝ) ≤ (N.natAbs : ℝ) :=
      Nat.cast_le.mpr hn
    simpa only [Nat.cast_prod] using hr
  calc
    Ser N = (2 * ∏' p : ℕ, f p) * P := rfl
    _ ≤ (2 * 1) * P :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (by norm_num)) hP0
    _ = 2 * P := by ring
    _ ≤ 2 * (N.natAbs : ℝ) := mul_le_mul_of_nonneg_left (hP.trans hrad) (by norm_num)

theorem Ser_mass_le {N : ℤ} (hN : N ≠ 0) (k : ℕ) (L H : ℝ)
    (hNL : (N.natAbs : ℝ) ≤ L ^ H) :
    |Ser N| * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) * L ^ H := by
  calc
    |Ser N| * (2 : ℝ) ^ k ≤ (2 * L ^ H) * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right
        ((Ser_le_two_natAbs hN).trans (mul_le_mul_of_nonneg_left hNL (by norm_num)))
        (pow_nonneg (by norm_num) k)
    _ = (2 : ℝ) ^ (k + 1) * L ^ H := by rw [pow_succ]; ring

end KcShiftCor82
