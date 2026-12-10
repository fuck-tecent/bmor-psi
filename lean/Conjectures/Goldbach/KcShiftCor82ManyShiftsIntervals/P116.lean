import Mathlib
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P115
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P033
import Conjectures.Goldbach.KcShiftCor82ManyShiftsIntervals.P106

/- Original component Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.PerA.
Source SHA256 1c380c2c891b346bf39ba1ad50e52b72f4e2fc92c24e170e6e13a0d73419bb33; Git blob 6b2ddd01fbe43dd6b636a01a038a0c4ff17b7e46.
Original notices remain below; full upstream license accompanies provenance. -/
section SourcePart001

/-!
# Type I part: proof of `PerAStmt` and `TypeIPartStmt`

Combines `gen_step23`, the Brun remainder (`count_le`, `sum_Deq_inv_le`), the Bombieri-Vinogradov
remainder (`sum_pairs_le`, `card_I12_dvd_le`, `PrimeBV.max_prime_bv_weighted`), the truncation of
`V_a` (`trunc_Va`), and the shifted main-term block `B5.b5_proof` to establish `PerAStmt`, and
deduces `TypeIPartStmt` via `typeI_of_perA`.
-/

namespace KcShiftP71.TypeI

open Finset

section Helpers

private lemma dvd_Pia_le_pow (z : ℝ) (hz : 1 ≤ z) (N : ℤ) (a e R : ℕ)
    (he : e ∣ Pia z N a) (hω : e.primeFactors.card ≤ R) : (e : ℝ) ≤ z ^ R := by
  have hsq : Squarefree e := (squarefree_Pia z N a).squarefree_of_dvd he
  have hprod : e = ∏ p ∈ e.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq).symm
  conv_lhs => rw [hprod]
  push_cast
  calc ∏ p ∈ e.primeFactors, (p : ℝ)
      ≤ ∏ _p ∈ e.primeFactors, z := by
        apply Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p)
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpd := (Nat.dvd_of_mem_primeFactors hp).trans he
        exact ((prime_dvd_Pia_iff z (by linarith) N a p hpr).mp hpd).1
    _ = z ^ e.primeFactors.card := by rw [Finset.prod_const]
    _ ≤ z ^ R := pow_le_pow_right₀ hz hω

private lemma card_Deq_le (z : ℝ) (hz : 1 ≤ z) (N : ℤ) (a R : ℕ) :
    ((Deq z N a R).card : ℝ) ≤ z ^ (R + 1) := by
  have hsub : Deq z N a R ⊆ Icc 1 (Nat.floor (z ^ (R + 1))) := by
    intro e he
    rw [Deq, Finset.mem_filter, Nat.mem_divisors] at he
    rw [Finset.mem_Icc]
    refine ⟨Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at he), Nat.le_floor ?_⟩
    exact dvd_Pia_le_pow z hz N a e (R + 1) he.1.1 he.2.le
  have hcard : (Deq z N a R).card ≤ Nat.floor (z ^ (R + 1)) := by
    refine le_trans (Finset.card_le_card hsub) ?_
    rw [Nat.card_Icc]
    omega
  exact le_trans (by exact_mod_cast hcard) (Nat.floor_le (by positivity))

private lemma card_I12_le (U : ℝ) (hU : 1 ≤ U) : ((I12 U).card : ℝ) ≤ 2 * U ^ 2 := by
  unfold I12
  rw [Finset.card_disjSum, Finset.card_product, Nat.card_Icc]
  have hf : (Nat.floor U : ℝ) ≤ U := Nat.floor_le (by linarith)
  have hf0 : (0 : ℝ) ≤ (Nat.floor U : ℝ) := Nat.cast_nonneg _
  have hsub : (Nat.floor U + 1 - 1 : ℕ) = Nat.floor U := by omega
  rw [hsub]
  push_cast
  nlinarith

private lemma hS_le_sq (U : ℝ) (hU : 1 ≤ U) {i : ℕ ⊕ (ℕ × ℕ)} (hi : i ∈ I12 U) :
    (hS i : ℝ) ≤ U ^ 2 := by
  unfold I12 at hi
  rcases i with d | ⟨d, ℓ⟩
  · rw [Finset.inl_mem_disjSum, Finset.mem_Icc] at hi
    simp only [hS, Sum.elim_inl]
    have hd : (d : ℝ) ≤ U := le_trans (by exact_mod_cast hi.2) (Nat.floor_le (by linarith))
    nlinarith
  · rw [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hi
    simp only [hS, Sum.elim_inr]
    push_cast
    have hd : (d : ℝ) ≤ U := le_trans (by exact_mod_cast hi.1.2) (Nat.floor_le (by linarith))
    have hℓ : (ℓ : ℝ) ≤ U := le_trans (by exact_mod_cast hi.2.2) (Nat.floor_le (by linarith))
    rw [sq]
    exact mul_le_mul hd hℓ (Nat.cast_nonneg _) (by linarith)

private lemma abs_κS_le (z U x : ℝ) (hx : 3 ≤ x) (hU1 : 1 ≤ U) (hU : U ≤ x) {i : ℕ ⊕ (ℕ × ℕ)} (hi : i ∈ I12 U) :
    |κS z i| ≤ Real.log x := by
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx
    linarith [one_lt_log_three]
  have hμ : ∀ d : ℕ, |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    intro d
    rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> rw [h] <;> norm_num
  have hRz : ∀ m : ℕ, |Rz z m| ≤ 1 := by
    intro m
    rcases Rz_eq_zero_or_one z m with h | h <;> rw [h] <;> norm_num
  unfold I12 at hi
  rcases i with d | ⟨d, ℓ⟩
  · simp only [κS, Sum.elim_inl, nuz, abs_mul]
    calc |(ArithmeticFunction.moebius d : ℝ)| * |Rz z d|
        ≤ 1 * 1 := mul_le_mul (hμ d) (hRz d) (abs_nonneg _) zero_le_one
      _ ≤ Real.log x := by linarith
  · rw [Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hi
    simp only [κS, Sum.elim_inr, abs_neg, abs_mul]
    have hℓ1 : 1 ≤ ℓ := hi.2.1
    have hℓx : (ℓ : ℝ) ≤ x :=
      le_trans (by exact_mod_cast hi.2.2) (le_trans (Nat.floor_le (by linarith)) hU)
    have hΛ0 : 0 ≤ ArithmeticFunction.vonMangoldt ℓ := ArithmeticFunction.vonMangoldt_nonneg
    have hΛL : ArithmeticFunction.vonMangoldt ℓ ≤ Real.log x :=
      le_trans ArithmeticFunction.vonMangoldt_le_log (Real.log_le_log (by exact_mod_cast hℓ1) hℓx)
    rw [abs_of_nonneg hΛ0]
    calc |(ArithmeticFunction.moebius d : ℝ)| * ArithmeticFunction.vonMangoldt ℓ * |Rz z (d * ℓ)|
        ≤ (1 * Real.log x) * 1 :=
          mul_le_mul (mul_le_mul (hμ d) hΛL hΛ0 zero_le_one) (hRz _) (abs_nonneg _) (by linarith)
      _ = Real.log x := by ring

private lemma ωS_bounds (U x : ℝ) (hx : 3 ≤ x) (hU1 : 1 ≤ U) {i : ℕ ⊕ (ℕ × ℕ)} (hi : i ∈ I12 U)
    {n : ℕ} (hnU : U ≤ (n : ℝ)) (hnx : (n : ℝ) ≤ x) :
    0 ≤ ωS i n ∧ ωS i n ≤ Real.log x := by
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx
    linarith [one_lt_log_three]
  unfold I12 at hi
  rcases i with d | ⟨d, ℓ⟩
  · rw [Finset.inl_mem_disjSum, Finset.mem_Icc] at hi
    simp only [ωS, Sum.elim_inl]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hi.1
    have hdU : (d : ℝ) ≤ U := le_trans (by exact_mod_cast hi.2) (Nat.floor_le (by linarith))
    have hlogd0 : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg hd1
    have hlogdn : Real.log (d : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by linarith) (le_trans hdU hnU)
    have hlognx : Real.log (n : ℝ) ≤ Real.log x := Real.log_le_log (by linarith) hnx
    exact ⟨by linarith, by linarith⟩
  · simp only [ωS, Sum.elim_inr]
    exact ⟨zero_le_one, hL1⟩

private lemma ωS_mono (U : ℝ) (hU1 : 1 ≤ U) {i : ℕ ⊕ (ℕ × ℕ)} (_hi : i ∈ I12 U)
    {n n' : ℕ} (hnU : U ≤ (n : ℝ)) (hnn : n ≤ n') : ωS i n ≤ ωS i n' := by
  rcases i with d | ⟨d, ℓ⟩
  · simp only [ωS, Sum.elim_inl]
    have hnn' : (n : ℝ) ≤ (n' : ℝ) := by exact_mod_cast hnn
    have := Real.log_le_log (by linarith : (0 : ℝ) < (n : ℝ)) hnn'
    linarith
  · simp only [ωS, Sum.elim_inr, le_rfl]

private lemma sum_I12_inv_totient_le_20 (U x : ℝ) (hx : 3 ≤ x) (hU1 : 1 ≤ U) (hU : U ≤ x) :
    ∑ i ∈ I12 U, (1 : ℝ) / ((hS i).totient : ℝ) ≤ 20 * Real.log x ^ 4 := by
  have hL1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hx
    linarith [one_lt_log_three]
  have hlogf : 1 + Real.log (Nat.floor U : ℝ) ≤ 2 * Real.log x := by
    rcases Nat.eq_zero_or_pos (Nat.floor U) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; linarith
    · have hfx : (Nat.floor U : ℝ) ≤ x := le_trans (Nat.floor_le (by linarith)) hU
      have := Real.log_le_log (by exact_mod_cast hpos) hfx
      linarith
  have hlogf0 : 0 ≤ 1 + Real.log (Nat.floor U : ℝ) := by
    rcases Nat.eq_zero_or_pos (Nat.floor U) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]; norm_num
    · have : (1 : ℝ) ≤ (Nat.floor U : ℝ) := by exact_mod_cast hpos
      linarith [Real.log_nonneg this]
  have hsq : (1 + Real.log (Nat.floor U : ℝ)) ^ 2 ≤ (2 * Real.log x) ^ 2 :=
    pow_le_pow_left₀ hlogf0 hlogf 2
  have hsq4 : ((1 + Real.log (Nat.floor U : ℝ)) ^ 2) ^ 2 ≤ ((2 * Real.log x) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) hsq 2
  have hL24 : Real.log x ^ 2 ≤ Real.log x ^ 4 := by
    have h1 : 1 ≤ Real.log x ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.log x)]
  refine (sum_I12_inv_totient_le U).trans ?_
  calc (1 + Real.log (Nat.floor U : ℝ)) ^ 2 + ((1 + Real.log (Nat.floor U : ℝ)) ^ 2) ^ 2
      ≤ (2 * Real.log x) ^ 2 + ((2 * Real.log x) ^ 2) ^ 2 := add_le_add hsq hsq4
    _ = 4 * Real.log x ^ 2 + 16 * Real.log x ^ 4 := by ring
    _ ≤ 20 * Real.log x ^ 4 := by linarith

private lemma abs_Bp_le (z U x : ℝ) (hx : 3 ≤ x) (hU1 : 1 ≤ U) (hUx : U ≤ x)
    {n : ℕ} (hnU : U ≤ (n : ℝ)) (hnx : (n : ℝ) ≤ x) :
    |Bp z U n| ≤ 20 * Real.log x ^ 6 := by
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  rw [← Bp_eq z U n]
  calc |∑ i ∈ I12 U, κS z i * ωS i n / ((hS i).totient : ℝ)|
      ≤ ∑ i ∈ I12 U, |κS z i * ωS i n / ((hS i).totient : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ I12 U, Real.log x ^ 2 * ((1 : ℝ) / ((hS i).totient : ℝ)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hκ := abs_κS_le z U x hx hU1 hUx hi
        have hω := ωS_bounds U x hx hU1 hi hnU hnx
        have hφ : 0 ≤ ((hS i).totient : ℝ) := Nat.cast_nonneg _
        rw [abs_div, abs_mul, abs_of_nonneg hφ, abs_of_nonneg hω.1]
        have hnum : |κS z i| * ωS i n ≤ Real.log x ^ 2 := by
          rw [sq]
          exact mul_le_mul hκ hω.2 hω.1 hL0
        rw [mul_one_div]
        exact div_le_div_of_nonneg_right hnum hφ
    _ = Real.log x ^ 2 * ∑ i ∈ I12 U, (1 : ℝ) / ((hS i).totient : ℝ) := by rw [← Finset.mul_sum]
    _ ≤ Real.log x ^ 2 * (20 * Real.log x ^ 4) :=
        mul_le_mul_of_nonneg_left (sum_I12_inv_totient_le_20 U x hx hU1 hUx) (sq_nonneg _)
    _ = 20 * Real.log x ^ 6 := by ring

private lemma errBrun_bound (x Y z U : ℝ) (hx : 3 ≤ x) (hY : 0 ≤ Y) (hz : 1 ≤ z)
    (hU1 : 1 ≤ U) (hUx : U ≤ x) (N : ℤ) (hN : N ≠ 0) (a : ℕ) (ha : 1 ≤ a)
    (haz : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z) (hNz : ∀ p ∈ N.natAbs.primeFactors, (p : ℝ) ≤ z)
    (W : ℝ → ℝ) (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) (u v : ℕ → ℝ)
    (hUu : U ≤ u a) (hv : v a ≤ x) (hu : (N : ℝ) < u a) (hu0 : 0 < u a)
    (hvx : (v a - N) / a ≤ x + (N.natAbs : ℝ)) (hvY : (v a - N) / a ≤ Y) (R : ℕ) :
    ∑ q ∈ rng x N, |Gw N W u v a q| * ∑ i ∈ I12 U, |κS z i| *
        ∑ e ∈ Deq z N a R, (if hS i * e ∣ nq N a q then |ωS i (nq N a q)| else 0) ≤
      Real.log x ^ 2 * (Y * (20 * Real.log x ^ 4) * ((Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ)) +
        (2 * U ^ 2) * z ^ (R + 1)) := by
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hpt : ∀ q ∈ rng x N,
      |Gw N W u v a q| * ∑ i ∈ I12 U, |κS z i| *
          ∑ e ∈ Deq z N a R, (if hS i * e ∣ nq N a q then |ωS i (nq N a q)| else 0) ≤
      Gw N W u v a q * ∑ i ∈ I12 U, |κS z i| *
          ∑ e ∈ Deq z N a R, (Real.log x * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0)) := by
    intro q _
    rw [abs_of_nonneg (Gw_nonneg N W hW0 u v a q)]
    by_cases hG : Gw N W u v a q = 0
    · rw [hG, zero_mul, zero_mul]
    · apply mul_le_mul_of_nonneg_left _ (Gw_nonneg N W hW0 u v a q)
      have hc : q.Prime ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧
          (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a := by
        unfold Gw at hG
        by_contra hc; simp [hc] at hG
      have hposZ : (0 : ℤ) ≤ (a : ℤ) * (q : ℤ) + N := by
        have : (0 : ℝ) ≤ (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by
          push_cast; linarith [hc.2.1, hu0]
        exact_mod_cast this
      have hnqR : ((nq N a q : ℕ) : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
        have hZ : ((nq N a q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N := Int.toNat_of_nonneg hposZ
        have : (((nq N a q : ℕ) : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by rw [hZ]
        push_cast at this; exact this
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply Finset.sum_le_sum
      intro e _
      have hω := ωS_bounds U x hx hU1 hi (by linarith [hc.2.1, hUu, hnqR])
        (by linarith [hc.2.2, hv, hnqR])
      split_ifs
      · rw [mul_one, abs_of_nonneg hω.1]; exact hω.2
      · rw [mul_zero]
  have hswap : ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I12 U, |κS z i| *
        ∑ e ∈ Deq z N a R, (Real.log x * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0)) =
      ∑ i ∈ I12 U, |κS z i| * Real.log x * ∑ e ∈ Deq z N a R,
        ∑ q ∈ rng x N, Gw N W u v a q * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    apply Finset.sum_congr rfl; intro q _
    ring
  have hcnt : ∑ i ∈ I12 U, |κS z i| * Real.log x * ∑ e ∈ Deq z N a R,
        ∑ q ∈ rng x N, Gw N W u v a q * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0) ≤
      Real.log x ^ 2 * ∑ i ∈ I12 U, ∑ e ∈ Deq z N a R, (Y / ((hS i * e : ℕ) : ℝ) + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    by_cases hκ : κS z i = 0
    · rw [hκ, abs_zero, zero_mul, zero_mul]
      exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun e _ => by positivity)
    · have hh0 := hS_ne_zero U i hi
      have hR := κS_rough z U i hi hκ
      have hκL := abs_κS_le z U x hx hU1 hUx hi
      have hinner : ∑ e ∈ Deq z N a R,
            ∑ q ∈ rng x N, Gw N W u v a q * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0) ≤
          ∑ e ∈ Deq z N a R, (Y / ((hS i * e : ℕ) : ℝ) + 1) := by
        apply Finset.sum_le_sum
        intro e he
        have hed : e ∣ Pia z N a := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
        have he1 : 1 ≤ e := Nat.pos_of_mem_divisors (Finset.mem_filter.mp he).1
        have hm1 : 1 ≤ hS i * e := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hh0 (by omega))
        exact count_le x Y hY N a ha W hW0 hW1 u v hu hu0 hvx hvY (hS i * e) hm1
          (coprime_a_he z (by linarith) N a (by omega) haz hh0 hR hed)
          (coprime_N_he z (by linarith) N hN a hNz hh0 hR hed)
      have hnn : 0 ≤ ∑ e ∈ Deq z N a R,
          ∑ q ∈ rng x N, Gw N W u v a q * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun q _ =>
          mul_nonneg (Gw_nonneg N W hW0 u v a q) (by split_ifs <;> norm_num)
      calc |κS z i| * Real.log x * ∑ e ∈ Deq z N a R,
              ∑ q ∈ rng x N, Gw N W u v a q * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0)
          ≤ (Real.log x * Real.log x) * ∑ e ∈ Deq z N a R, (Y / ((hS i * e : ℕ) : ℝ) + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hκL hL0) hinner hnn (by positivity)
        _ = Real.log x ^ 2 * ∑ e ∈ Deq z N a R, (Y / ((hS i * e : ℕ) : ℝ) + 1) := by ring
  have hsplit : ∑ i ∈ I12 U, ∑ e ∈ Deq z N a R, (Y / ((hS i * e : ℕ) : ℝ) + 1) =
      Y * (∑ i ∈ I12 U, (1 : ℝ) / (hS i : ℝ)) * (∑ e ∈ Deq z N a R, (1 : ℝ) / (e : ℝ)) +
        ((I12 U).card : ℝ) * ((Deq z N a R).card : ℝ) := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e _
    push_cast; ring
  have hinv_I12 : ∑ i ∈ I12 U, (1 : ℝ) / (hS i : ℝ) ≤ 20 * Real.log x ^ 4 := by
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) (sum_I12_inv_totient_le_20 U x hx hU1 hUx)
    exact inv_le_inv_totient (hS i) (Nat.pos_of_ne_zero (hS_ne_zero U i hi))
  have hDeq_inv := sum_Deq_inv_le z N a R
  have hDeq_nn : 0 ≤ ∑ e ∈ Deq z N a R, (1 : ℝ) / (e : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hterm1 : Y * (∑ i ∈ I12 U, (1 : ℝ) / (hS i : ℝ)) * (∑ e ∈ Deq z N a R, (1 : ℝ) / (e : ℝ)) ≤
      Y * (20 * Real.log x ^ 4) * ((Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ)) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hinv_I12 hY) hDeq_inv hDeq_nn (by positivity)
  have hterm2 : ((I12 U).card : ℝ) * ((Deq z N a R).card : ℝ) ≤ (2 * U ^ 2) * z ^ (R + 1) :=
    mul_le_mul (card_I12_le U hU1) (card_Deq_le z hz N a R) (Nat.cast_nonneg _) (by positivity)
  calc ∑ q ∈ rng x N, |Gw N W u v a q| * ∑ i ∈ I12 U, |κS z i| *
          ∑ e ∈ Deq z N a R, (if hS i * e ∣ nq N a q then |ωS i (nq N a q)| else 0)
      ≤ ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I12 U, |κS z i| *
          ∑ e ∈ Deq z N a R, (Real.log x * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum hpt
    _ = ∑ i ∈ I12 U, |κS z i| * Real.log x * ∑ e ∈ Deq z N a R,
          ∑ q ∈ rng x N, Gw N W u v a q * (if hS i * e ∣ nq N a q then (1 : ℝ) else 0) := hswap
    _ ≤ Real.log x ^ 2 * ∑ i ∈ I12 U, ∑ e ∈ Deq z N a R, (Y / ((hS i * e : ℕ) : ℝ) + 1) := hcnt
    _ = Real.log x ^ 2 *
          (Y * (∑ i ∈ I12 U, (1 : ℝ) / (hS i : ℝ)) * (∑ e ∈ Deq z N a R, (1 : ℝ) / (e : ℝ)) +
            ((I12 U).card : ℝ) * ((Deq z N a R).card : ℝ)) := by rw [hsplit]
    _ ≤ Real.log x ^ 2 *
          (Y * (20 * Real.log x ^ 4) * ((Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ)) +
            (2 * U ^ 2) * z ^ (R + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (sq_nonneg _)

private lemma errBV_bound (x Y z U : ℝ) (hx : 3 ≤ x) (hY1 : 1 ≤ Y) (hz : 1 ≤ z)
    (hU1 : 1 ≤ U) (hUx : U ≤ x) (N : ℤ) (a R : ℕ)
    (hmod : U ^ 2 * z ^ (R + 1) ≤ Y ^ (2 / 5 : ℝ)) :
    ∑ i ∈ I12 U, |κS z i| * ∑ e ∈ Dle z N a R, 4 * Real.log x *
        (ChenCore.maxPrimeAPError Y (hS i * e) +
          ChenCore.maxPrimeAPError Y 1 / ((hS i * e).totient : ℝ)) ≤
      (8 * Real.log x ^ 2 + 80 * Real.log x ^ 6 * Real.exp (Sz z)) *
        ∑ m ∈ Icc 1 (Nat.floor (Y ^ (2 / 5 : ℝ))),
          ((m.divisors.card : ℝ) ^ 2) * ChenCore.maxPrimeAPError Y m := by
  have hL0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  set M : ℕ := Nat.floor (Y ^ (2 / 5 : ℝ)) with hMdef
  set Sbv : ℝ := ∑ m ∈ Icc 1 M, ((m.divisors.card : ℝ) ^ 2) * ChenCore.maxPrimeAPError Y m with hSbv
  have hE1_le : ChenCore.maxPrimeAPError Y 1 ≤ Sbv := by
    have hM1 : 1 ≤ M := Nat.le_floor (by simpa using Real.one_le_rpow hY1 (by norm_num : (0 : ℝ) ≤ 2 / 5))
    have hmem : (1 : ℕ) ∈ Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, hM1⟩
    have h1 := Finset.single_le_sum
      (f := fun m => ((m.divisors.card : ℝ) ^ 2) * ChenCore.maxPrimeAPError Y m)
      (fun m _ => mul_nonneg (sq_nonneg _) (PrimeBV.maxPrimeAPError_nonneg Y m)) hmem
    simpa using h1
  have hstep1 : ∑ i ∈ I12 U, |κS z i| * ∑ e ∈ Dle z N a R, 4 * Real.log x *
        (ChenCore.maxPrimeAPError Y (hS i * e) +
          ChenCore.maxPrimeAPError Y 1 / ((hS i * e).totient : ℝ)) ≤
      4 * Real.log x ^ 2 *
        (∑ i ∈ I12 U, ∑ e ∈ Dle z N a R, ChenCore.maxPrimeAPError Y (hS i * e) +
          ChenCore.maxPrimeAPError Y 1 *
            ∑ i ∈ I12 U, ∑ e ∈ Dle z N a R, (1 : ℝ) / ((hS i * e).totient : ℝ)) := by
    have hsplit : 4 * Real.log x ^ 2 *
          (∑ i ∈ I12 U, ∑ e ∈ Dle z N a R, ChenCore.maxPrimeAPError Y (hS i * e) +
            ChenCore.maxPrimeAPError Y 1 *
              ∑ i ∈ I12 U, ∑ e ∈ Dle z N a R, (1 : ℝ) / ((hS i * e).totient : ℝ)) =
        ∑ i ∈ I12 U, Real.log x * ∑ e ∈ Dle z N a R, 4 * Real.log x *
          (ChenCore.maxPrimeAPError Y (hS i * e) +
            ChenCore.maxPrimeAPError Y 1 / ((hS i * e).totient : ℝ)) := by
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro e _
      ring
    rw [hsplit]
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_right (abs_κS_le z U x hx hU1 hUx hi)
    apply Finset.sum_nonneg; intro e _
    have h1 := PrimeBV.maxPrimeAPError_nonneg Y (hS i * e)
    have h2 := PrimeBV.maxPrimeAPError_nonneg Y 1
    positivity
  have hpart1 : ∑ i ∈ I12 U, ∑ e ∈ Dle z N a R, ChenCore.maxPrimeAPError Y (hS i * e) ≤ 2 * Sbv := by
    have hmaps : ∀ i ∈ I12 U, ∀ e ∈ Dle z N a R, hS i * e ∈ Icc 1 M := by
      intro i hi e he
      have hh0 := hS_ne_zero U i hi
      have he1 : 1 ≤ e := Nat.pos_of_mem_divisors (Finset.mem_filter.mp he).1
      have hed : e ∣ Pia z N a := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp he).1
      have hω : e.primeFactors.card ≤ R + 1 := Nat.le_succ_of_le (Finset.mem_filter.mp he).2
      rw [Finset.mem_Icc]
      refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hh0 (by omega)), Nat.le_floor ?_⟩
      push_cast
      have h1 := hS_le_sq U hU1 hi
      have h2 := dvd_Pia_le_pow z hz N a e (R + 1) hed hω
      exact le_trans (mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)) hmod
    have hgrp := sum_pairs_le (I12 U) hS (hS_ne_zero U) (Dle z N a R) M hmaps
      (fun m => 2 * (m.divisors.card : ℝ) ^ 2)
      (fun m hm => by
        have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
        exact_mod_cast card_I12_dvd_le U m hm0)
      (ChenCore.maxPrimeAPError Y) (PrimeBV.maxPrimeAPError_nonneg Y)
    refine hgrp.trans ?_
    rw [hSbv, Finset.mul_sum]
    apply le_of_eq
    apply Finset.sum_congr rfl; intro m _; ring
  have hpart2 : ∑ i ∈ I12 U, ∑ e ∈ Dle z N a R, (1 : ℝ) / ((hS i * e).totient : ℝ) ≤
      20 * Real.log x ^ 4 * Real.exp (Sz z) := by
    have hsup : ∑ i ∈ I12 U, ∑ e ∈ Dle z N a R, (1 : ℝ) / ((hS i * e).totient : ℝ) ≤
        (∑ i ∈ I12 U, (1 : ℝ) / ((hS i).totient : ℝ)) *
          (∑ e ∈ Dle z N a R, (1 : ℝ) / ((e.totient : ℕ) : ℝ)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum; intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro e he
      have hh1 : 1 ≤ hS i := Nat.pos_of_ne_zero (hS_ne_zero U i hi)
      have he1 : 1 ≤ e := Nat.pos_of_mem_divisors (Finset.mem_filter.mp he).1
      have hφ1 : (0 : ℝ) < (hS i).totient := by exact_mod_cast Nat.totient_pos.mpr hh1
      have hφ2 : (0 : ℝ) < e.totient := by exact_mod_cast Nat.totient_pos.mpr he1
      rw [one_div_mul_one_div]
      apply one_div_le_one_div_of_le (mul_pos hφ1 hφ2)
      exact_mod_cast Nat.totient_super_multiplicative (hS i) e
    exact hsup.trans (mul_le_mul (sum_I12_inv_totient_le_20 U x hx hU1 hUx)
      (sum_Dle_inv_totient_le z N a R) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
  have hpart2' : ChenCore.maxPrimeAPError Y 1 *
        ∑ i ∈ I12 U, ∑ e ∈ Dle z N a R, (1 : ℝ) / ((hS i * e).totient : ℝ) ≤
      20 * Real.log x ^ 4 * Real.exp (Sz z) * Sbv := by
    calc ChenCore.maxPrimeAPError Y 1 *
            ∑ i ∈ I12 U, ∑ e ∈ Dle z N a R, (1 : ℝ) / ((hS i * e).totient : ℝ)
        ≤ Sbv * (20 * Real.log x ^ 4 * Real.exp (Sz z)) :=
          mul_le_mul hE1_le hpart2 (Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => by positivity)
            (le_trans (PrimeBV.maxPrimeAPError_nonneg Y 1) hE1_le)
      _ = 20 * Real.log x ^ 4 * Real.exp (Sz z) * Sbv := by ring
  calc ∑ i ∈ I12 U, |κS z i| * ∑ e ∈ Dle z N a R, 4 * Real.log x *
          (ChenCore.maxPrimeAPError Y (hS i * e) +
            ChenCore.maxPrimeAPError Y 1 / ((hS i * e).totient : ℝ))
      ≤ 4 * Real.log x ^ 2 * (2 * Sbv + 20 * Real.log x ^ 4 * Real.exp (Sz z) * Sbv) :=
        hstep1.trans (mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2') (by positivity))
    _ = (8 * Real.log x ^ 2 + 80 * Real.log x ^ 6 * Real.exp (Sz z)) * Sbv := by ring

private lemma rpow_le_exp_half (α : ℝ) (_hα : 0 < α) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → 2 * L ^ α ≤ Real.exp (L / 2) := by
  let n : ℕ := Nat.ceil α
  let m : ℕ := n + 1
  let M : ℝ := 2 * (2 : ℝ) ^ m * (m.factorial : ℝ)
  refine ⟨max 1 M, le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLM : M ≤ L := le_trans (le_max_right _ _) hL
  have hfac : (0 : ℝ) < (2 : ℝ) ^ m * (m.factorial : ℝ) := by positivity
  have hexp : (L / 2) ^ m / (m.factorial : ℝ) ≤ Real.exp (L / 2) :=
    Real.pow_div_factorial_le_exp (L / 2) (by linarith) m
  have hrw : (L / 2) ^ m / (m.factorial : ℝ) =
      (L / ((2 : ℝ) ^ m * (m.factorial : ℝ))) * L ^ n := by
    rw [div_pow, div_div, show m = n + 1 from rfl, pow_succ]
    ring
  have hcoef : (2 : ℝ) ≤ L / ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by
    rw [le_div_iff₀ hfac]
    dsimp only [M] at hLM
    linarith
  have hpow : L ^ α ≤ L ^ n := by
    rw [← Real.rpow_natCast L n]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil α)
  calc 2 * L ^ α ≤ (L / ((2 : ℝ) ^ m * (m.factorial : ℝ))) * L ^ n :=
        mul_le_mul hcoef hpow (by positivity) (by positivity)
    _ = (L / 2) ^ m / (m.factorial : ℝ) := hrw.symm
    _ ≤ Real.exp (L / 2) := hexp

private lemma log_le_rpow_mul (c β : ℝ) (hc : 0 < c) (hβ : 0 < β) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → c * Real.log L ≤ (4 / 25 : ℝ) * L ^ β := by
  let ε : ℝ := β / 2
  have hε : 0 < ε := by positivity
  let B : ℝ := 25 * c / (4 * ε)
  have hB : 0 < B := by positivity
  refine ⟨max 1 (B ^ (1 / ε)), le_max_left _ _, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLB : B ^ (1 / ε) ≤ L := le_trans (le_max_right _ _) hL
  have hLpos : 0 < L := by linarith
  have hlog : Real.log L ≤ L ^ ε / ε := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hLpos ε)
    rw [Real.log_rpow hLpos] at h1
    rw [le_div_iff₀ hε]
    linarith
  have hLeps : B ≤ L ^ ε := by
    calc B = (B ^ (1 / ε)) ^ ε := by
          rw [← Real.rpow_mul hB.le, one_div_mul_cancel hε.ne', Real.rpow_one]
      _ ≤ L ^ ε := Real.rpow_le_rpow (by positivity) hLB hε.le
  have hLbeta : L ^ ε * L ^ ε = L ^ β := by
    rw [← Real.rpow_add hLpos]
    congr 1; dsimp only [ε]; ring
  calc c * Real.log L ≤ c * (L ^ ε / ε) := mul_le_mul_of_nonneg_left hlog hc.le
    _ = (4 / 25 : ℝ) * B * L ^ ε := by dsimp only [B]; field_simp
    _ ≤ (4 / 25 : ℝ) * L ^ ε * L ^ ε :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLeps (by norm_num)) (by positivity)
    _ = (4 / 25 : ℝ) * (L ^ ε * L ^ ε) := by ring
    _ = (4 / 25 : ℝ) * L ^ β := by rw [hLbeta]

private lemma primeFactor_gt_exp_lam1 {k : ℕ} {lam : ℕ → ℝ} (hAdm : Adm k lam) {a : ℕ}
    (ha : InA71 k lam a) {p : ℕ} (hp : p ∈ a.primeFactors) : Real.exp (lam 1) < (p : ℝ) := by
  rw [primeFactors_eq_image hAdm ha] at hp
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  have hm := pr_mem_markSet ha i
  simp only [markSet71, Finset.mem_filter] at hm
  refine lt_of_le_of_lt (Real.exp_le_exp.mpr ?_) hm.2.2.1
  rcases eq_or_lt_of_le (show 1 ≤ (i : ℕ) + 1 by omega) with h1 | h1
  · rw [← h1]
  · have := lam_mono hAdm 1 ((i : ℕ) + 1) le_rfl h1 i.isLt
    linarith [hAdm.1]

end Helpers

set_option maxHeartbeats 1200000 in
/-- Proof of the per-multiplier Type I estimate `PerAStmt`. -/
theorem perA_proof : PerAStmt := by
  classical
  intro θ₂ ζ' k hθ hθ2 hθζ hζ1 hk B₀ hB₀ A hA N hN hNe
  have hζ0 : 0 < ζ' := lt_trans hθ hθζ
  -- External inputs
  obtain ⟨Cm, hCm0, hMert⟩ := sum_prime_inv_pred_le
  obtain ⟨Cb5, hCb5, xb5, hxb5, hb5⟩ := B5.b5_proof ζ' hζ0 hζ1 A hA N hN hNe
  obtain ⟨Cbv, hCbv, hBVev⟩ := PrimeBV.max_prime_bv_weighted (2 / 5 : ℝ) (by norm_num) 2 (A + 7)
    (by linarith)
  obtain ⟨Ybv, hBV⟩ := Filter.eventually_atTop.mp hBVev
  -- Choice of truncation parameter K
  set K : ℝ := max (2 * Real.exp 2) (A + 6) with hKdef
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hKe2 : 2 * Real.exp 2 ≤ K := le_max_left _ _
  have hKA6 : A + 6 ≤ K := le_max_right _ _
  -- Asymptotic thresholds in L = log x
  obtain ⟨L_exp, hL_exp1, hL_exp⟩ := rpow_le_exp_half (A + 2) (by linarith)
  obtain ⟨L_zR, hL_zR1, hL_zR⟩ := log_le_rpow_mul (K + 2) (1 - ζ') (by positivity) (by linarith)
  set L1 : ℝ := max (max 10 (Real.exp Cm)) (max (Real.log xb5) (2 * Real.log (max Ybv 1) + 2))
  set L2 : ℝ := max (max (2 ^ (1 / (ζ' - θ₂))) ((20 * (k : ℝ)) ^ (1 / (1 - θ₂))))
    (max (2 * (N.natAbs : ℝ)) ((N.natAbs : ℝ) ^ (1 / ζ')))
  set L0 : ℝ := max (max L1 L2) (max L_exp L_zR)
  set C0 : ℝ := 41 + (16 + 160 * Real.exp Cm) * (2 : ℝ) ^ (A + 7) * Cbv + 160 + 4 * Cb5
  refine ⟨C0, by positivity, Real.exp L0, ?_, ?_⟩
  · have hL10 : (10 : ℝ) ≤ L0 :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_left _ _))
    have := Real.add_one_le_exp L0
    linarith
  intro x hx lam hFam W u v hWJ a haA
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set L : ℝ := Real.log x with hLdef
  have hL_ge : L0 ≤ L := by
    rw [hLdef, ← Real.log_exp L0]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hL1_le : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
  have hL2_le : L2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge
  have hL10 : 10 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1_le
  have hLCm : Real.exp Cm ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL1_le
  have hLxb5 : Real.log xb5 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL1_le
  have hLYbv : 2 * Real.log (max Ybv 1) + 2 ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL1_le
  have hL_diff : 2 ^ (1 / (ζ' - θ₂)) ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL2_le
  have hL_k : (20 * (k : ℝ)) ^ (1 / (1 - θ₂)) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL2_le
  have hL_2N : 2 * (N.natAbs : ℝ) ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL2_le
  have hL_Nζ : (N.natAbs : ℝ) ^ (1 / ζ') ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL2_le
  have hL_exp_le : L_exp ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
  have hL_zR_le : L_zR ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hx3 : 3 ≤ x := by
    have := Real.add_one_le_exp L
    rw [hLdef, Real.exp_log hxpos] at this; linarith
  have hx1 : 1 ≤ x := by linarith
  have hxb5_le : xb5 ≤ x := by
    have h1 := Real.exp_le_exp.mpr hLxb5
    rw [Real.exp_log (by linarith : 0 < xb5), hLdef, Real.exp_log hxpos] at h1
    exact h1
  have hlogL1 : 1 ≤ Real.log L := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ L)
    linarith [one_lt_log_three]
  have hlogL0 : 0 ≤ Real.log L := by linarith
  -- Set main quantities
  set z : ℝ := Real.exp (L ^ ζ') with hzdef
  set U : ℝ := x ^ (1 / 10 : ℝ) with hUdef
  set R : ℕ := Nat.ceil (K * Real.log L) with hRdef
  have hLζ1 : 1 ≤ L ^ ζ' := Real.one_le_rpow hL1 hζ0.le
  have hz2 : 2 ≤ z := by
    have := Real.add_one_le_exp (L ^ ζ'); linarith
  have hz1 : 1 ≤ z := by linarith
  have hU1 : 1 ≤ U := Real.one_le_rpow hx1 (by norm_num)
  have hUx : U ≤ x := by
    conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  -- Properties of a ∈ Aset71
  have haIn : InA71 k lam a := (Finset.mem_filter.mp haA).2
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp haA).1).1
  have ha0 : a ≠ 0 := by omega
  have haRpos : (0 : ℝ) < a := by exact_mod_cast ha1
  have hlam1 : 0 < lam 1 := by
    have := hFam.1; nlinarith
  have hAdm : Adm k lam := ⟨hlam1, hFam.2.2⟩
  have haz : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z := by
    intro p hp
    have h1 := primeFactor_le hAdm haIn hp
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have h2 : (2 : ℝ) ≤ L ^ (ζ' - θ₂) := by
      calc (2 : ℝ) = (2 ^ (1 / (ζ' - θ₂))) ^ (ζ' - θ₂) := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one]
        _ ≤ L ^ (ζ' - θ₂) := Real.rpow_le_rpow (by positivity) hL_diff (by linarith)
    have h3 : 2 * L ^ θ₂ ≤ L ^ ζ' := by
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hLpos.le θ₂)
      rw [← Real.rpow_add hLpos, show ζ' - θ₂ + θ₂ = ζ' by ring] at hmul
      exact hmul
    linarith [hFam.2.1]
  have hcop : Nat.Coprime a N.natAbs := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpN
    have hpf : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩
    have h1 := primeFactor_gt_exp_lam1 hAdm haIn hpf
    have h2 : L ≤ Real.exp (lam 1) := by
      rw [← Real.exp_log hLpos]
      exact Real.exp_le_exp.mpr (by nlinarith [hFam.1])
    have h3 : (p : ℝ) ≤ (N.natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hN) hpN
    linarith
  have hNz : ∀ p ∈ N.natAbs.primeFactors, (p : ℝ) ≤ z := by
    intro p hp
    have h1 : (p : ℝ) ≤ (N.natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hN) (Nat.dvd_of_mem_primeFactors hp)
    have h2 : (N.natAbs : ℝ) ≤ L ^ ζ' := by
      calc (N.natAbs : ℝ) = ((N.natAbs : ℝ) ^ (1 / ζ')) ^ ζ' := by
            rw [← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hζ0.ne', Real.rpow_one]
        _ ≤ L ^ ζ' := Real.rpow_le_rpow (by positivity) hL_Nζ hζ0.le
    have h3 := Real.add_one_le_exp (L ^ ζ')
    linarith
  have ha_le_U : (a : ℝ) ≤ U := by
    have h1 := le_exp_top hAdm haIn
    have h2 : 20 * (k : ℝ) ≤ L ^ (1 - θ₂) := by
      calc 20 * (k : ℝ) = ((20 * (k : ℝ)) ^ (1 / (1 - θ₂))) ^ (1 - θ₂) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
        _ ≤ L ^ (1 - θ₂) := Real.rpow_le_rpow (by positivity) hL_k (by linarith)
    have h3 : 2 * (k : ℝ) * lam k ≤ (1 / 10 : ℝ) * L := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hLpos.le θ₂)
      rw [← Real.rpow_add hLpos, show 1 - θ₂ + θ₂ = 1 by ring, Real.rpow_one] at hmul
      nlinarith [hFam.2.1]
    calc (a : ℝ) ≤ Real.exp (2 * (k : ℝ) * lam k) := h1
      _ ≤ Real.exp ((1 / 10 : ℝ) * L) := Real.exp_le_exp.mpr h3
      _ = U := by rw [hUdef, Real.rpow_def_of_pos hxpos, hLdef]; congr 1; ring
  -- Set Y = 2 x / a and check window bounds
  set Y : ℝ := 2 * x / (a : ℝ) with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have hY_ge_pow : x ^ (9 / 10 : ℝ) ≤ Y := by
    rw [hYdef, le_div_iff₀ haRpos]
    calc x ^ (9 / 10 : ℝ) * (a : ℝ) ≤ x ^ (9 / 10 : ℝ) * x ^ (1 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left ha_le_U (by positivity)
      _ = x := by rw [← Real.rpow_add hxpos]; norm_num
      _ ≤ 2 * x := by linarith
  have hY1 : 1 ≤ Y := le_trans (Real.one_le_rpow hx1 (by norm_num)) hY_ge_pow
  have hY_ge_Ybv : Ybv ≤ Y := by
    have hmax1 : 1 ≤ max Ybv 1 := le_max_right _ _
    have h1 : max Ybv 1 ≤ x ^ (9 / 10 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos, ← hLdef, ← Real.exp_log (by linarith : 0 < max Ybv 1)]
      apply Real.exp_le_exp.mpr
      have : 0 ≤ Real.log (max Ybv 1) := Real.log_nonneg hmax1
      linarith
    exact le_trans (le_max_left _ _) (le_trans h1 hY_ge_pow)
  have hlogY : L / 2 ≤ Real.log Y := by
    have h1 : Real.log (x ^ (9 / 10 : ℝ)) ≤ Real.log Y :=
      Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hY_ge_pow
    rw [Real.log_rpow hxpos, ← hLdef] at h1
    linarith
  obtain ⟨hu_ge, huv, hv_le⟩ := hWJ.2.2 a haA
  have hNabsR : (N.natAbs : ℝ) = |(N : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hN_le_half : (N.natAbs : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
    have h1 : Real.exp (L / 2) = x ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos, hLdef]; congr 1; ring
    rw [← h1]
    have := Real.add_one_le_exp (L / 2)
    linarith
  have hN_le_x : (N.natAbs : ℝ) ≤ x := by
    have := Real.add_one_le_exp L
    rw [hLdef, Real.exp_log hxpos] at this
    linarith
  have hUu : U ≤ u a := by
    have h1 : x ^ (1 / 10 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    linarith
  have hqN : (N.natAbs : ℝ) < (u a - N) / a := by
    rw [lt_div_iff₀ haRpos]
    have h1 : x ^ (1 / 2 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have h2 : (N : ℝ) ≤ (N.natAbs : ℝ) := by rw [hNabsR]; exact le_abs_self _
    have h3 : (N.natAbs : ℝ) * (a : ℝ) ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 10 : ℝ) :=
      mul_le_mul hN_le_half ha_le_U (Nat.cast_nonneg _) (by positivity)
    have h4 : x ^ (1 / 2 : ℝ) * x ^ (1 / 10 : ℝ) = x ^ (3 / 5 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have h5 : x ^ (3 / 5 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have h6 : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hxpos _
    linarith
  have hu : (N : ℝ) < u a := by
    have : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
    have h1 : 0 < (u a - N) / a := lt_of_le_of_lt this hqN
    have h2 := (div_pos_iff_of_pos_right haRpos).mp h1
    linarith
  have hu0 : 0 < u a := by linarith [Real.rpow_pos_of_pos hxpos (3 / 4 : ℝ)]
  have hvx : (v a - N) / a ≤ x + (N.natAbs : ℝ) := by
    have h1 : -(N.natAbs : ℝ) ≤ (N : ℝ) := by rw [hNabsR]; exact neg_abs_le _
    have h2 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    rw [div_le_iff₀ haRpos]
    nlinarith
  have hvY : (v a - N) / a ≤ Y := by
    have h1 : -(N.natAbs : ℝ) ≤ (N : ℝ) := by rw [hNabsR]; exact neg_abs_le _
    rw [hYdef]
    exact div_le_div_of_nonneg_right (by linarith) haRpos.le
  -- Mertens bound on Sz z and truncation parameter bounds
  have hSz_le : Sz z ≤ Real.log L + Cm := by
    have h1 := hMert z hz2
    have hlogz : Real.log z = L ^ ζ' := by rw [hzdef, Real.log_exp]
    have hloglogz : Real.log (Real.log z) = ζ' * Real.log L := by
      rw [hlogz, Real.log_rpow hLpos]
    have hζlog : ζ' * Real.log L ≤ Real.log L := by nlinarith
    unfold Sz
    linarith
  have hSz_2log : Sz z ≤ 2 * Real.log L := by
    have hCm_le : Cm ≤ Real.log L := by
      rw [← Real.log_exp Cm]
      exact Real.log_le_log (Real.exp_pos _) hLCm
    linarith
  have hSR : Real.exp 2 * Sz z ≤ (R : ℝ) + 1 := by
    have hRge : K * Real.log L ≤ (R : ℝ) := Nat.le_ceil _
    calc Real.exp 2 * Sz z ≤ Real.exp 2 * (2 * Real.log L) :=
          mul_le_mul_of_nonneg_left hSz_2log (Real.exp_pos _).le
      _ = (2 * Real.exp 2) * Real.log L := by ring
      _ ≤ K * Real.log L := mul_le_mul_of_nonneg_right hKe2 hlogL0
      _ ≤ (R : ℝ) + 1 := by linarith
  have hexpR : Real.exp (-((R : ℝ) + 1)) ≤ L ^ (-K) := by
    have hRge : K * Real.log L ≤ (R : ℝ) := Nat.le_ceil _
    rw [Real.rpow_def_of_pos hLpos]
    apply Real.exp_le_exp.mpr
    linarith
  have hLK : L ^ (6 - K) ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hzR_le : z ^ (R + 1) ≤ x ^ (4 / 25 : ℝ) := by
    have hRlt : (R : ℝ) < K * Real.log L + 1 := Nat.ceil_lt_add_one (by positivity)
    have hR1 : ((R : ℝ) + 1) ≤ (K + 2) * Real.log L := by nlinarith
    have hlogR := hL_zR L hL_zR_le
    have hmul : ((R : ℝ) + 1) * L ^ ζ' ≤ (4 / 25 : ℝ) * L := by
      calc ((R : ℝ) + 1) * L ^ ζ' ≤ ((K + 2) * Real.log L) * L ^ ζ' :=
            mul_le_mul_of_nonneg_right hR1 (by positivity)
        _ ≤ ((4 / 25 : ℝ) * L ^ (1 - ζ')) * L ^ ζ' :=
            mul_le_mul_of_nonneg_right hlogR (by positivity)
        _ = (4 / 25 : ℝ) * (L ^ (1 - ζ') * L ^ ζ') := by ring
        _ = (4 / 25 : ℝ) * L := by
            rw [← Real.rpow_add hLpos, show 1 - ζ' + ζ' = 1 by ring, Real.rpow_one]
    rw [hzdef, ← Real.exp_nat_mul, Real.rpow_def_of_pos hxpos, ← hLdef]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have hmod_le : U ^ 2 * z ^ (R + 1) ≤ Y ^ (2 / 5 : ℝ) := by
    have hU2 : U ^ 2 = x ^ (1 / 5 : ℝ) := by
      rw [hUdef, ← Real.rpow_natCast (x ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul hxpos.le]
      norm_num
    have hY25 : x ^ (9 / 25 : ℝ) ≤ Y ^ (2 / 5 : ℝ) := by
      calc x ^ (9 / 25 : ℝ) = (x ^ (9 / 10 : ℝ)) ^ (2 / 5 : ℝ) := by
            rw [← Real.rpow_mul hxpos.le]; norm_num
        _ ≤ Y ^ (2 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hY_ge_pow (by norm_num)
    calc U ^ 2 * z ^ (R + 1) ≤ x ^ (1 / 5 : ℝ) * x ^ (4 / 25 : ℝ) := by
          rw [hU2]; exact mul_le_mul_of_nonneg_left hzR_le (by positivity)
      _ = x ^ (9 / 25 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
      _ ≤ Y ^ (2 / 5 : ℝ) := hY25
  -- Apply gen_step23
  have hPhi_sum : ∑ q ∈ rng x N, Gw N W u v a q * Phi z U U (nq N a q) =
      ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I12 U, κS z i *
        (if hS i ∣ nq N a q then ωS i (nq N a q) * Rz z (nq N a q / hS i) else 0) := by
    apply Finset.sum_congr rfl; intro q _
    by_cases hG : Gw N W u v a q = 0
    · rw [hG, zero_mul, zero_mul]
    · have hc : q.Prime ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧
          (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a := by
        unfold Gw at hG; by_contra hc; simp [hc] at hG
      have hposZ : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
        have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by
          push_cast; linarith [hc.2.1, hu0]
        exact_mod_cast this
      have hnq0 : nq N a q ≠ 0 := by unfold nq; omega
      rw [Phi_eq z U (nq N a q) hnq0]
  have hS23 := gen_step23 x Y z hY0 (by linarith) N hN a ha1 hcop haz hNz W
    (fun t => (hWJ.1 t).1) (fun t => (hWJ.1 t).2) hWJ.2.1 u v hqN hvx hvY R
    (I12 U) hS (κS z) ωS (fun i hi => ⟨hS_ne_zero U i hi, κS_rough z U i hi⟩) L hLpos.le
    (fun i hi n hn1 hn2 => (ωS_bounds U x hx3 hU1 hi (le_trans hUu hn1) (le_trans hn2 hv_le)).1)
    (fun i hi n hn1 hn2 => (ωS_bounds U x hx3 hU1 hi (le_trans hUu hn1) (le_trans hn2 hv_le)).2)
    (fun i hi n n' hn1 hnn _ => ωS_mono U hU1 hi (le_trans hUu hn1) hnn)
  rw [← hPhi_sum] at hS23
  have hBp_sum : ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I12 U,
        κS z i * ωS i (nq N a q) / ((hS i).totient : ℝ) =
      ∑ q ∈ rng x N, Gw N W u v a q * Bp z U (nq N a q) :=
    Finset.sum_congr rfl fun q _ => by rw [Bp_eq z U (nq N a q)]
  rw [hBp_sum] at hS23
  set VaR : ℝ := ∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)
  set S_Bp : ℝ := ∑ q ∈ rng x N, Gw N W u v a q * Bp z U (nq N a q)
  -- Bound the four error pieces
  -- Piece 0: Σ_q Gw ≤ 2 Y
  have hsumGw : ∑ q ∈ rng x N, Gw N W u v a q ≤ 2 * Y := by
    have h1 := count_le x Y hY0 N a ha1 W (fun t => (hWJ.1 t).1) (fun t => (hWJ.1 t).2)
      u v hu hu0 hvx hvY 1 le_rfl (Nat.coprime_one_right a)
      (by unfold Int.gcd; exact Nat.coprime_one_right _)
    have heq : ∑ q ∈ rng x N, Gw N W u v a q =
        ∑ q ∈ rng x N, Gw N W u v a q * (if 1 ∣ nq N a q then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun q _ => by simp
    rw [heq]
    have : Y / (1 : ℕ) + 1 = Y + 1 := by simp
    linarith
  -- Piece 1: Brun remainder ≤ 41 x L^(-A) / a
  have hErr1 : ∑ q ∈ rng x N, |Gw N W u v a q| * ∑ i ∈ I12 U, |κS z i| *
        ∑ e ∈ Deq z N a R, (if hS i * e ∣ nq N a q then |ωS i (nq N a q)| else 0) ≤
      41 * x * L ^ (-A) / (a : ℝ) := by
    have hB := errBrun_bound x Y z U hx3 hY0 hz1 hU1 hUx N hN a ha1 haz hNz W
      (fun t => (hWJ.1 t).1) (fun t => (hWJ.1 t).2) u v hUu hv_le hu hu0 hvx hvY R
    have hfac : (Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ) ≤ L ^ (-K) := by
      have h1 := pow_div_factorial_le_exp_neg (Sz_nonneg z) (by omega : 1 ≤ R + 1)
        (by push_cast; exact hSR)
      refine h1.trans ?_
      push_cast; exact hexpR
    have hsub1 : L ^ 2 * (Y * (20 * L ^ 4) * ((Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ))) ≤
        40 * x * L ^ (-A) / (a : ℝ) := by
      calc L ^ 2 * (Y * (20 * L ^ 4) * ((Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ)))
          ≤ L ^ 2 * (Y * (20 * L ^ 4) * L ^ (-K)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac (by positivity)) (sq_nonneg _)
        _ = 20 * Y * (L ^ (6 : ℝ) * L ^ (-K)) := by
            rw [show L ^ (6 : ℝ) = L ^ (6 : ℕ) by norm_cast]; ring
        _ = 20 * Y * L ^ (6 - K) := by
            rw [← Real.rpow_add hLpos, sub_eq_add_neg]
        _ ≤ 20 * Y * L ^ (-A) := mul_le_mul_of_nonneg_left hLK (by positivity)
        _ = 40 * x * L ^ (-A) / (a : ℝ) := by rw [hYdef]; ring
    have hsub2 : L ^ 2 * ((2 * U ^ 2) * z ^ (R + 1)) ≤ x * L ^ (-A) / (a : ℝ) := by
      have hU2 : U ^ 2 = x ^ (1 / 5 : ℝ) := by
        rw [hUdef, ← Real.rpow_natCast (x ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul hxpos.le]
        norm_num
      have h2L : 2 * L ^ (A + 2) ≤ x ^ (27 / 50 : ℝ) := by
        have h1 := hL_exp L hL_exp_le
        have h2 : Real.exp (L / 2) = x ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_def_of_pos hxpos, hLdef]; congr 1; ring
        have h3 : x ^ (1 / 2 : ℝ) ≤ x ^ (27 / 50 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        linarith
      have hLA : 2 * L ^ 2 = (2 * L ^ (A + 2)) * L ^ (-A) := by
        rw [mul_assoc, ← Real.rpow_add hLpos, show A + 2 + -A = (2 : ℝ) by ring,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hxa : x ^ (9 / 10 : ℝ) ≤ x / (a : ℝ) := by
        rw [le_div_iff₀ haRpos]
        calc x ^ (9 / 10 : ℝ) * (a : ℝ) ≤ x ^ (9 / 10 : ℝ) * x ^ (1 / 10 : ℝ) :=
              mul_le_mul_of_nonneg_left ha_le_U (by positivity)
          _ = x := by rw [← Real.rpow_add hxpos]; norm_num
      calc L ^ 2 * ((2 * U ^ 2) * z ^ (R + 1))
          = (2 * L ^ 2) * (x ^ (1 / 5 : ℝ) * z ^ (R + 1)) := by rw [hU2]; ring
        _ ≤ ((2 * L ^ (A + 2)) * L ^ (-A)) * (x ^ (1 / 5 : ℝ) * x ^ (4 / 25 : ℝ)) := by
            rw [← hLA]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hzR_le (by positivity)) (by positivity)
        _ ≤ (x ^ (27 / 50 : ℝ) * L ^ (-A)) * x ^ (9 / 25 : ℝ) := by
            rw [← Real.rpow_add hxpos, show (1 / 5 : ℝ) + 4 / 25 = 9 / 25 by norm_num]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2L (Real.rpow_nonneg hLpos.le _)) (by positivity)
        _ = (x ^ (27 / 50 : ℝ) * x ^ (9 / 25 : ℝ)) * L ^ (-A) := by ring
        _ = x ^ (9 / 10 : ℝ) * L ^ (-A) := by rw [← Real.rpow_add hxpos]; norm_num
        _ ≤ (x / (a : ℝ)) * L ^ (-A) :=
            mul_le_mul_of_nonneg_right hxa (Real.rpow_nonneg hLpos.le _)
        _ = x * L ^ (-A) / (a : ℝ) := by ring
    refine hB.trans ?_
    rw [← hLdef, mul_add]
    have h41 : 41 * x * L ^ (-A) / (a : ℝ) =
        40 * x * L ^ (-A) / (a : ℝ) + x * L ^ (-A) / (a : ℝ) := by ring
    rw [h41]
    exact add_le_add hsub1 hsub2
  -- Piece 2: BV remainder
  have hErr2 : ∑ i ∈ I12 U, |κS z i| * ∑ e ∈ Dle z N a R, 4 * L *
        (ChenCore.maxPrimeAPError Y (hS i * e) +
          ChenCore.maxPrimeAPError Y 1 / ((hS i * e).totient : ℝ)) ≤
      ((16 + 160 * Real.exp Cm) * (2 : ℝ) ^ (A + 7) * Cbv) * x * L ^ (-A) / (a : ℝ) := by
    have hB := errBV_bound x Y z U hx3 hY1 hz1 hU1 hUx N a R hmod_le
    have hSbv := hBV Y hY_ge_Ybv
    have hexpSz : Real.exp (Sz z) ≤ Real.exp Cm * L := by
      calc Real.exp (Sz z) ≤ Real.exp (Real.log L + Cm) := Real.exp_le_exp.mpr hSz_le
        _ = Real.exp (Real.log L) * Real.exp Cm := Real.exp_add _ _
        _ = Real.exp Cm * L := by rw [Real.exp_log hLpos]; ring
    have hcoef : 8 * L ^ 2 + 80 * L ^ 6 * Real.exp (Sz z) ≤ (8 + 80 * Real.exp Cm) * L ^ 7 := by
      have hL27 : L ^ 2 ≤ L ^ 7 := by
        rw [← Real.rpow_natCast L 2, ← Real.rpow_natCast L 7]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      have h6 : 80 * L ^ 6 * Real.exp (Sz z) ≤ 80 * Real.exp Cm * L ^ 7 := by
        calc 80 * L ^ 6 * Real.exp (Sz z) ≤ 80 * L ^ 6 * (Real.exp Cm * L) :=
              mul_le_mul_of_nonneg_left hexpSz (by positivity)
          _ = 80 * Real.exp Cm * L ^ 7 := by ring
      linarith
    have hlogY_pow : (Real.log Y) ^ (-(A + 7)) ≤ (2 : ℝ) ^ (A + 7) * L ^ (-(A + 7)) := by
      have h1 : (Real.log Y) ^ (-(A + 7)) ≤ (L / 2) ^ (-(A + 7)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hlogY (by linarith)
      have h2 : (L / 2) ^ (-(A + 7)) = (2 : ℝ) ^ (A + 7) * L ^ (-(A + 7)) := by
        have h2pow : ((2 : ℝ) ^ (-(A + 7)))⁻¹ = (2 : ℝ) ^ (A + 7) := by
          rw [Real.rpow_neg (by norm_num), inv_inv]
        rw [div_eq_mul_inv, Real.mul_rpow hLpos.le (by norm_num),
          Real.inv_rpow (by norm_num), h2pow]
        ring
      linarith
    have hSbv2 : ∑ m ∈ Icc 1 (Nat.floor (Y ^ (2 / 5 : ℝ))),
          ((m.divisors.card : ℝ) ^ 2) * ChenCore.maxPrimeAPError Y m ≤
        (2 : ℝ) ^ (A + 7) * Cbv * Y * L ^ (-(A + 7)) := by
      calc _ ≤ Cbv * Y * (Real.log Y) ^ (-(A + 7)) := hSbv
        _ ≤ Cbv * Y * ((2 : ℝ) ^ (A + 7) * L ^ (-(A + 7))) :=
            mul_le_mul_of_nonneg_left hlogY_pow (by positivity)
        _ = (2 : ℝ) ^ (A + 7) * Cbv * Y * L ^ (-(A + 7)) := by ring
    have hSbv_nn : 0 ≤ ∑ m ∈ Icc 1 (Nat.floor (Y ^ (2 / 5 : ℝ))),
        ((m.divisors.card : ℝ) ^ 2) * ChenCore.maxPrimeAPError Y m :=
      Finset.sum_nonneg fun m _ => mul_nonneg (sq_nonneg _) (PrimeBV.maxPrimeAPError_nonneg Y m)
    refine hB.trans ?_
    calc (8 * L ^ 2 + 80 * L ^ 6 * Real.exp (Sz z)) *
            ∑ m ∈ Icc 1 (Nat.floor (Y ^ (2 / 5 : ℝ))),
              ((m.divisors.card : ℝ) ^ 2) * ChenCore.maxPrimeAPError Y m
        ≤ ((8 + 80 * Real.exp Cm) * L ^ 7) *
            ((2 : ℝ) ^ (A + 7) * Cbv * Y * L ^ (-(A + 7))) :=
          mul_le_mul hcoef hSbv2 hSbv_nn (by positivity)
      _ = (8 + 80 * Real.exp Cm) * (2 : ℝ) ^ (A + 7) * Cbv * Y * (L ^ (7 : ℝ) * L ^ (-(A + 7))) := by
          rw [show L ^ (7 : ℝ) = L ^ (7 : ℕ) by norm_cast]; ring
      _ = (8 + 80 * Real.exp Cm) * (2 : ℝ) ^ (A + 7) * Cbv * Y * L ^ (-A) := by
          rw [← Real.rpow_add hLpos]; congr 2; ring
      _ = ((16 + 160 * Real.exp Cm) * (2 : ℝ) ^ (A + 7) * Cbv) * x * L ^ (-A) / (a : ℝ) := by
          rw [hYdef]; ring
  -- Piece 3: truncation of V_a
  have hErr3 : |VaR - VaZ z N a| * |S_Bp| ≤ 160 * x * L ^ (-A) / (a : ℝ) := by
    have htr : |VaR - VaZ z N a| ≤ 2 * L ^ (-K) :=
      (trunc_Va z N a R hSR).trans (mul_le_mul_of_nonneg_left hexpR (by norm_num))
    have hSBp : |S_Bp| ≤ 40 * Y * L ^ 6 := by
      calc |S_Bp| ≤ ∑ q ∈ rng x N, |Gw N W u v a q * Bp z U (nq N a q)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ q ∈ rng x N, Gw N W u v a q * (20 * L ^ 6) := by
            apply Finset.sum_le_sum; intro q _
            rw [abs_mul, abs_of_nonneg (Gw_nonneg N W (fun t => (hWJ.1 t).1) u v a q)]
            by_cases hG : Gw N W u v a q = 0
            · rw [hG, zero_mul, zero_mul]
            · apply mul_le_mul_of_nonneg_left _ (Gw_nonneg N W (fun t => (hWJ.1 t).1) u v a q)
              have hc : q.Prime ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧
                  (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a := by
                unfold Gw at hG; by_contra hc; simp [hc] at hG
              have hposZ : (0 : ℤ) ≤ (a : ℤ) * (q : ℤ) + N := by
                have : (0 : ℝ) ≤ (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by
                  push_cast; linarith [hc.2.1, hu0]
                exact_mod_cast this
              have hnqR : ((nq N a q : ℕ) : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
                have hZ : ((nq N a q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N := Int.toNat_of_nonneg hposZ
                have : (((nq N a q : ℕ) : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by rw [hZ]
                push_cast at this; exact this
              exact abs_Bp_le z U x hx3 hU1 hUx (by linarith [hc.2.1, hUu, hnqR])
                (by linarith [hc.2.2, hv_le, hnqR])
        _ = (∑ q ∈ rng x N, Gw N W u v a q) * (20 * L ^ 6) := by rw [← Finset.sum_mul]
        _ ≤ (2 * Y) * (20 * L ^ 6) := mul_le_mul_of_nonneg_right hsumGw (by positivity)
        _ = 40 * Y * L ^ 6 := by ring
    calc |VaR - VaZ z N a| * |S_Bp|
        ≤ (2 * L ^ (-K)) * (40 * Y * L ^ 6) :=
          mul_le_mul htr hSBp (abs_nonneg _) (by positivity)
      _ = 80 * Y * (L ^ (6 : ℝ) * L ^ (-K)) := by
          rw [show L ^ (6 : ℝ) = L ^ (6 : ℕ) by norm_cast]; ring
      _ = 80 * Y * L ^ (6 - K) := by rw [← Real.rpow_add hLpos, sub_eq_add_neg]
      _ ≤ 80 * Y * L ^ (-A) := mul_le_mul_of_nonneg_left hLK (by positivity)
      _ = 160 * x * L ^ (-A) / (a : ℝ) := by rw [hYdef]; ring
  -- Piece 4: B5 main term
  have hErr4 : |∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * Bp z U (nq N a q) - Sa N a)| ≤
      4 * Cb5 * x * L ^ (-A) / (a : ℝ) := by
    calc |∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * Bp z U (nq N a q) - Sa N a)|
        ≤ ∑ q ∈ rng x N, |Gw N W u v a q * (VaZ z N a * Bp z U (nq N a q) - Sa N a)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ rng x N, Gw N W u v a q * (Cb5 * L ^ (-A)) := by
          apply Finset.sum_le_sum; intro q _
          rw [abs_mul, abs_of_nonneg (Gw_nonneg N W (fun t => (hWJ.1 t).1) u v a q)]
          by_cases hG : Gw N W u v a q = 0
          · rw [hG, zero_mul, zero_mul]
          · apply mul_le_mul_of_nonneg_left _ (Gw_nonneg N W (fun t => (hWJ.1 t).1) u v a q)
            have hc : q.Prime ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧
                (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a := by
              unfold Gw at hG; by_contra hc; simp [hc] at hG
            have hposZ : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
              have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by
                push_cast; linarith [hc.2.1, hu0]
              exact_mod_cast this
            have hnq1 : 1 ≤ nq N a q := by unfold nq; omega
            have hnqR : ((nq N a q : ℕ) : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
              have hZ : ((nq N a q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N := Int.toNat_of_nonneg hposZ.le
              have : (((nq N a q : ℕ) : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by rw [hZ]
              push_cast at this; exact this
            exact hb5 x hxb5_le a ha1 hcop haz (nq N a q) hnq1 (by linarith [hc.2.2, hv_le, hnqR])
      _ = (∑ q ∈ rng x N, Gw N W u v a q) * (Cb5 * L ^ (-A)) := by rw [← Finset.sum_mul]
      _ ≤ (2 * Y) * (Cb5 * L ^ (-A)) := mul_le_mul_of_nonneg_right hsumGw (by positivity)
      _ = 4 * Cb5 * x * L ^ (-A) / (a : ℝ) := by rw [hYdef]; ring
  -- Combine all four pieces
  have hdecomp : ∑ q ∈ rng x N, Gw N W u v a q * (Phi z U U (nq N a q) - Sa N a) =
      (∑ q ∈ rng x N, Gw N W u v a q * Phi z U U (nq N a q) - VaR * S_Bp) +
        (VaR - VaZ z N a) * S_Bp +
        ∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * Bp z U (nq N a q) - Sa N a) := by
    have h1 : ∑ q ∈ rng x N, Gw N W u v a q * (Phi z U U (nq N a q) - Sa N a) =
        (∑ q ∈ rng x N, Gw N W u v a q * Phi z U U (nq N a q)) -
        (∑ q ∈ rng x N, Gw N W u v a q * Sa N a) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    have h2 : ∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * Bp z U (nq N a q) - Sa N a) =
        VaZ z N a * S_Bp - ∑ q ∈ rng x N, Gw N W u v a q * Sa N a := by
      simp only [mul_sub, Finset.sum_sub_distrib, S_Bp, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro q _; ring
    rw [h1, h2]; ring
  change |∑ q ∈ rng x N, Gw N W u v a q * (Phi z U U (nq N a q) - Sa N a)| ≤
    C0 * x * L ^ (-A) / (a : ℝ)
  rw [hdecomp]
  have htri : ∀ a1 a2 a3 : ℝ, |a1 + a2 + a3| ≤ |a1| + |a2| + |a3| := fun a1 a2 a3 => by
    linarith [abs_add_le (a1 + a2) a3, abs_add_le a1 a2]
  calc |(∑ q ∈ rng x N, Gw N W u v a q * Phi z U U (nq N a q) - VaR * S_Bp) +
          (VaR - VaZ z N a) * S_Bp +
          ∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * Bp z U (nq N a q) - Sa N a)|
      ≤ |∑ q ∈ rng x N, Gw N W u v a q * Phi z U U (nq N a q) - VaR * S_Bp| +
          |(VaR - VaZ z N a) * S_Bp| +
          |∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * Bp z U (nq N a q) - Sa N a)| :=
        htri _ _ _
    _ = |∑ q ∈ rng x N, Gw N W u v a q * Phi z U U (nq N a q) - VaR * S_Bp| +
          |VaR - VaZ z N a| * |S_Bp| +
          |∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * Bp z U (nq N a q) - Sa N a)| := by
        rw [abs_mul]
    _ ≤ (41 * x * L ^ (-A) / (a : ℝ) +
          ((16 + 160 * Real.exp Cm) * (2 : ℝ) ^ (A + 7) * Cbv) * x * L ^ (-A) / (a : ℝ)) +
          160 * x * L ^ (-A) / (a : ℝ) +
          4 * Cb5 * x * L ^ (-A) / (a : ℝ) := by
        have h12 := hS23.trans (add_le_add hErr1 hErr2)
        linarith
    _ = C0 * x * L ^ (-A) / (a : ℝ) := by dsimp only [C0]; ring

/-- Proof of `TypeIPartStmt` (Proposition 7.1, Type I part (7.2)). -/
theorem typeI_proof : TypeIPartStmt := typeI_of_perA perA_proof

/- Uniform Type I extensions. The original private helpers remain in this file. -/
set_option maxHeartbeats 1200000 in
theorem perA_uniform_small_shift :
  ∀ (θ₂ ζ' : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ' → ζ' < 1 → 1 ≤ k →
  ∀ B₀ : ℝ, 2 ≤ B₀ → ∀ A : ℝ, 0 < A →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → Even N →
  ∀ lam : ℕ → ℝ, Fam71 x k lam B₀ θ₂ →
    (N.natAbs : ℝ) < Real.exp (lam 1) →
    (N.natAbs : ℝ) ≤ Real.exp (Real.log x ^ ζ') →
    (N.natAbs : ℝ) ≤ x ^ (1 / 10 : ℝ) →
  ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 x k lam W u v →
  ∀ a ∈ Aset71 k lam,
    |∑ q ∈ rng x N, Gw N W u v a q *
      (Phi (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
        (Int.toNat ((a : ℤ) * (q : ℤ) + N)) - Sa N a)| ≤
      C₀ * x * Real.log x ^ (-A) / (a : ℝ) := by
  classical
  intro θ₂ ζ' k hθ hθ2 hθζ hζ1 hk B₀ hB₀ A hA
  have hζ0 : 0 < ζ' := lt_trans hθ hθζ
  -- External inputs
  obtain ⟨Cm, hCm0, hMert⟩ := sum_prime_inv_pred_le
  obtain ⟨Cb5, hCb5, xb5, hxb5, hb5⟩ := B5.b5_uniform_small_shift ζ' hζ0 hζ1 A hA
  obtain ⟨Cbv, hCbv, hBVev⟩ := PrimeBV.max_prime_bv_weighted (2 / 5 : ℝ) (by norm_num) 2 (A + 7)
    (by linarith)
  obtain ⟨Ybv, hBV⟩ := Filter.eventually_atTop.mp hBVev
  -- Choice of truncation parameter K
  set K : ℝ := max (2 * Real.exp 2) (A + 6) with hKdef
  have hKpos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hKe2 : 2 * Real.exp 2 ≤ K := le_max_left _ _
  have hKA6 : A + 6 ≤ K := le_max_right _ _
  -- Asymptotic thresholds in L = log x
  obtain ⟨L_exp, hL_exp1, hL_exp⟩ := rpow_le_exp_half (A + 2) (by linarith)
  obtain ⟨L_zR, hL_zR1, hL_zR⟩ := log_le_rpow_mul (K + 2) (1 - ζ') (by positivity) (by linarith)
  set L1 : ℝ := max (max 10 (Real.exp Cm)) (max (Real.log xb5) (2 * Real.log (max Ybv 1) + 2))
  set L2 : ℝ := max (max (2 ^ (1 / (ζ' - θ₂))) ((20 * (k : ℝ)) ^ (1 / (1 - θ₂))))
    (max 1 1)
  set L0 : ℝ := max (max L1 L2) (max L_exp L_zR)
  set C0 : ℝ := 41 + (16 + 160 * Real.exp Cm) * (2 : ℝ) ^ (A + 7) * Cbv + 160 + 4 * Cb5
  refine ⟨C0, by positivity, Real.exp L0, ?_, ?_⟩
  · have hL10 : (10 : ℝ) ≤ L0 :=
      le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
        (le_trans (le_max_left _ _) (le_max_left _ _))
    have := Real.add_one_le_exp L0
    linarith
  intro x hx N hN hNe lam hFam hNlam hNsmallZ hNsmallX W u v hWJ a haA
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set L : ℝ := Real.log x with hLdef
  have hL_ge : L0 ≤ L := by
    rw [hLdef, ← Real.log_exp L0]
    exact Real.log_le_log (Real.exp_pos _) hx
  have hL1_le : L1 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL_ge
  have hL2_le : L2 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL_ge
  have hL10 : 10 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL1_le
  have hLCm : Real.exp Cm ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL1_le
  have hLxb5 : Real.log xb5 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL1_le
  have hLYbv : 2 * Real.log (max Ybv 1) + 2 ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL1_le
  have hL_diff : 2 ^ (1 / (ζ' - θ₂)) ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL2_le
  have hL_k : (20 * (k : ℝ)) ^ (1 / (1 - θ₂)) ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL2_le
  have hL_exp_le : L_exp ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL_ge
  have hL_zR_le : L_zR ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL_ge
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hx3 : 3 ≤ x := by
    have := Real.add_one_le_exp L
    rw [hLdef, Real.exp_log hxpos] at this; linarith
  have hx1 : 1 ≤ x := by linarith
  have hxb5_le : xb5 ≤ x := by
    have h1 := Real.exp_le_exp.mpr hLxb5
    rw [Real.exp_log (by linarith : 0 < xb5), hLdef, Real.exp_log hxpos] at h1
    exact h1
  have hlogL1 : 1 ≤ Real.log L := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ L)
    linarith [one_lt_log_three]
  have hlogL0 : 0 ≤ Real.log L := by linarith
  -- Set main quantities
  set z : ℝ := Real.exp (L ^ ζ') with hzdef
  set U : ℝ := x ^ (1 / 10 : ℝ) with hUdef
  set R : ℕ := Nat.ceil (K * Real.log L) with hRdef
  have hLζ1 : 1 ≤ L ^ ζ' := Real.one_le_rpow hL1 hζ0.le
  have hz2 : 2 ≤ z := by
    have := Real.add_one_le_exp (L ^ ζ'); linarith
  have hz1 : 1 ≤ z := by linarith
  have hU1 : 1 ≤ U := Real.one_le_rpow hx1 (by norm_num)
  have hUx : U ≤ x := by
    conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  -- Properties of a ∈ Aset71
  have haIn : InA71 k lam a := (Finset.mem_filter.mp haA).2
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (Finset.mem_filter.mp haA).1).1
  have ha0 : a ≠ 0 := by omega
  have haRpos : (0 : ℝ) < a := by exact_mod_cast ha1
  have hlam1 : 0 < lam 1 := by
    have := hFam.1; nlinarith
  have hAdm : Adm k lam := ⟨hlam1, hFam.2.2⟩
  have haz : ∀ p ∈ a.primeFactors, (p : ℝ) ≤ z := by
    intro p hp
    have h1 := primeFactor_le hAdm haIn hp
    refine le_trans h1 (Real.exp_le_exp.mpr ?_)
    have h2 : (2 : ℝ) ≤ L ^ (ζ' - θ₂) := by
      calc (2 : ℝ) = (2 ^ (1 / (ζ' - θ₂))) ^ (ζ' - θ₂) := by
            rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (by linarith), Real.rpow_one]
        _ ≤ L ^ (ζ' - θ₂) := Real.rpow_le_rpow (by positivity) hL_diff (by linarith)
    have h3 : 2 * L ^ θ₂ ≤ L ^ ζ' := by
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hLpos.le θ₂)
      rw [← Real.rpow_add hLpos, show ζ' - θ₂ + θ₂ = ζ' by ring] at hmul
      exact hmul
    linarith [hFam.2.1]
  have hcop : Nat.Coprime a N.natAbs := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpN
    have hpf : p ∈ a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩
    have h1 := primeFactor_gt_exp_lam1 hAdm haIn hpf
    have h3 : (p : ℝ) ≤ (N.natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hN) hpN
    linarith only [h1, h3, hNlam]
  have hNz : ∀ p ∈ N.natAbs.primeFactors, (p : ℝ) ≤ z := by
    intro p hp
    have h1 : (p : ℝ) ≤ (N.natAbs : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hN) (Nat.dvd_of_mem_primeFactors hp)
    exact h1.trans (by simpa only [z, hLdef] using hNsmallZ)
  have ha_le_U : (a : ℝ) ≤ U := by
    have h1 := le_exp_top hAdm haIn
    have h2 : 20 * (k : ℝ) ≤ L ^ (1 - θ₂) := by
      calc 20 * (k : ℝ) = ((20 * (k : ℝ)) ^ (1 / (1 - θ₂))) ^ (1 - θ₂) := by
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
        _ ≤ L ^ (1 - θ₂) := Real.rpow_le_rpow (by positivity) hL_k (by linarith)
    have h3 : 2 * (k : ℝ) * lam k ≤ (1 / 10 : ℝ) * L := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hmul := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hLpos.le θ₂)
      rw [← Real.rpow_add hLpos, show 1 - θ₂ + θ₂ = 1 by ring, Real.rpow_one] at hmul
      nlinarith [hFam.2.1]
    calc (a : ℝ) ≤ Real.exp (2 * (k : ℝ) * lam k) := h1
      _ ≤ Real.exp ((1 / 10 : ℝ) * L) := Real.exp_le_exp.mpr h3
      _ = U := by rw [hUdef, Real.rpow_def_of_pos hxpos, hLdef]; congr 1; ring
  -- Set Y = 2 x / a and check window bounds
  set Y : ℝ := 2 * x / (a : ℝ) with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have hY_ge_pow : x ^ (9 / 10 : ℝ) ≤ Y := by
    rw [hYdef, le_div_iff₀ haRpos]
    calc x ^ (9 / 10 : ℝ) * (a : ℝ) ≤ x ^ (9 / 10 : ℝ) * x ^ (1 / 10 : ℝ) :=
          mul_le_mul_of_nonneg_left ha_le_U (by positivity)
      _ = x := by rw [← Real.rpow_add hxpos]; norm_num
      _ ≤ 2 * x := by linarith
  have hY1 : 1 ≤ Y := le_trans (Real.one_le_rpow hx1 (by norm_num)) hY_ge_pow
  have hY_ge_Ybv : Ybv ≤ Y := by
    have hmax1 : 1 ≤ max Ybv 1 := le_max_right _ _
    have h1 : max Ybv 1 ≤ x ^ (9 / 10 : ℝ) := by
      rw [Real.rpow_def_of_pos hxpos, ← hLdef, ← Real.exp_log (by linarith : 0 < max Ybv 1)]
      apply Real.exp_le_exp.mpr
      have : 0 ≤ Real.log (max Ybv 1) := Real.log_nonneg hmax1
      linarith
    exact le_trans (le_max_left _ _) (le_trans h1 hY_ge_pow)
  have hlogY : L / 2 ≤ Real.log Y := by
    have h1 : Real.log (x ^ (9 / 10 : ℝ)) ≤ Real.log Y :=
      Real.log_le_log (Real.rpow_pos_of_pos hxpos _) hY_ge_pow
    rw [Real.log_rpow hxpos, ← hLdef] at h1
    linarith
  obtain ⟨hu_ge, huv, hv_le⟩ := hWJ.2.2 a haA
  have hNabsR : (N.natAbs : ℝ) = |(N : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  have hN_le_half : (N.natAbs : ℝ) ≤ x ^ (1 / 2 : ℝ) :=
    hNsmallX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hN_le_x : (N.natAbs : ℝ) ≤ x := by
    simpa only [Real.rpow_one] using hNsmallX.trans
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 10 : ℝ) ≤ 1))
  have hUu : U ≤ u a := by
    have h1 : x ^ (1 / 10 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    linarith
  have hqN : (N.natAbs : ℝ) < (u a - N) / a := by
    rw [lt_div_iff₀ haRpos]
    have h1 : x ^ (1 / 2 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have h2 : (N : ℝ) ≤ (N.natAbs : ℝ) := by rw [hNabsR]; exact le_abs_self _
    have h3 : (N.natAbs : ℝ) * (a : ℝ) ≤ x ^ (1 / 2 : ℝ) * x ^ (1 / 10 : ℝ) :=
      mul_le_mul hN_le_half ha_le_U (Nat.cast_nonneg _) (by positivity)
    have h4 : x ^ (1 / 2 : ℝ) * x ^ (1 / 10 : ℝ) = x ^ (3 / 5 : ℝ) := by
      rw [← Real.rpow_add hxpos]; norm_num
    have h5 : x ^ (3 / 5 : ℝ) ≤ x ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have h6 : 0 < x ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hxpos _
    linarith
  have hu : (N : ℝ) < u a := by
    have : (0 : ℝ) ≤ (N.natAbs : ℝ) := Nat.cast_nonneg _
    have h1 : 0 < (u a - N) / a := lt_of_le_of_lt this hqN
    have h2 := (div_pos_iff_of_pos_right haRpos).mp h1
    linarith
  have hu0 : 0 < u a := by linarith [Real.rpow_pos_of_pos hxpos (3 / 4 : ℝ)]
  have hvx : (v a - N) / a ≤ x + (N.natAbs : ℝ) := by
    have h1 : -(N.natAbs : ℝ) ≤ (N : ℝ) := by rw [hNabsR]; exact neg_abs_le _
    have h2 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    rw [div_le_iff₀ haRpos]
    nlinarith
  have hvY : (v a - N) / a ≤ Y := by
    have h1 : -(N.natAbs : ℝ) ≤ (N : ℝ) := by rw [hNabsR]; exact neg_abs_le _
    rw [hYdef]
    exact div_le_div_of_nonneg_right (by linarith) haRpos.le
  -- Mertens bound on Sz z and truncation parameter bounds
  have hSz_le : Sz z ≤ Real.log L + Cm := by
    have h1 := hMert z hz2
    have hlogz : Real.log z = L ^ ζ' := by rw [hzdef, Real.log_exp]
    have hloglogz : Real.log (Real.log z) = ζ' * Real.log L := by
      rw [hlogz, Real.log_rpow hLpos]
    have hζlog : ζ' * Real.log L ≤ Real.log L := by nlinarith
    unfold Sz
    linarith
  have hSz_2log : Sz z ≤ 2 * Real.log L := by
    have hCm_le : Cm ≤ Real.log L := by
      rw [← Real.log_exp Cm]
      exact Real.log_le_log (Real.exp_pos _) hLCm
    linarith
  have hSR : Real.exp 2 * Sz z ≤ (R : ℝ) + 1 := by
    have hRge : K * Real.log L ≤ (R : ℝ) := Nat.le_ceil _
    calc Real.exp 2 * Sz z ≤ Real.exp 2 * (2 * Real.log L) :=
          mul_le_mul_of_nonneg_left hSz_2log (Real.exp_pos _).le
      _ = (2 * Real.exp 2) * Real.log L := by ring
      _ ≤ K * Real.log L := mul_le_mul_of_nonneg_right hKe2 hlogL0
      _ ≤ (R : ℝ) + 1 := by linarith
  have hexpR : Real.exp (-((R : ℝ) + 1)) ≤ L ^ (-K) := by
    have hRge : K * Real.log L ≤ (R : ℝ) := Nat.le_ceil _
    rw [Real.rpow_def_of_pos hLpos]
    apply Real.exp_le_exp.mpr
    linarith
  have hLK : L ^ (6 - K) ≤ L ^ (-A) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hzR_le : z ^ (R + 1) ≤ x ^ (4 / 25 : ℝ) := by
    have hRlt : (R : ℝ) < K * Real.log L + 1 := Nat.ceil_lt_add_one (by positivity)
    have hR1 : ((R : ℝ) + 1) ≤ (K + 2) * Real.log L := by nlinarith
    have hlogR := hL_zR L hL_zR_le
    have hmul : ((R : ℝ) + 1) * L ^ ζ' ≤ (4 / 25 : ℝ) * L := by
      calc ((R : ℝ) + 1) * L ^ ζ' ≤ ((K + 2) * Real.log L) * L ^ ζ' :=
            mul_le_mul_of_nonneg_right hR1 (by positivity)
        _ ≤ ((4 / 25 : ℝ) * L ^ (1 - ζ')) * L ^ ζ' :=
            mul_le_mul_of_nonneg_right hlogR (by positivity)
        _ = (4 / 25 : ℝ) * (L ^ (1 - ζ') * L ^ ζ') := by ring
        _ = (4 / 25 : ℝ) * L := by
            rw [← Real.rpow_add hLpos, show 1 - ζ' + ζ' = 1 by ring, Real.rpow_one]
    rw [hzdef, ← Real.exp_nat_mul, Real.rpow_def_of_pos hxpos, ← hLdef]
    apply Real.exp_le_exp.mpr
    push_cast
    linarith
  have hmod_le : U ^ 2 * z ^ (R + 1) ≤ Y ^ (2 / 5 : ℝ) := by
    have hU2 : U ^ 2 = x ^ (1 / 5 : ℝ) := by
      rw [hUdef, ← Real.rpow_natCast (x ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul hxpos.le]
      norm_num
    have hY25 : x ^ (9 / 25 : ℝ) ≤ Y ^ (2 / 5 : ℝ) := by
      calc x ^ (9 / 25 : ℝ) = (x ^ (9 / 10 : ℝ)) ^ (2 / 5 : ℝ) := by
            rw [← Real.rpow_mul hxpos.le]; norm_num
        _ ≤ Y ^ (2 / 5 : ℝ) := Real.rpow_le_rpow (by positivity) hY_ge_pow (by norm_num)
    calc U ^ 2 * z ^ (R + 1) ≤ x ^ (1 / 5 : ℝ) * x ^ (4 / 25 : ℝ) := by
          rw [hU2]; exact mul_le_mul_of_nonneg_left hzR_le (by positivity)
      _ = x ^ (9 / 25 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
      _ ≤ Y ^ (2 / 5 : ℝ) := hY25
  -- Apply gen_step23
  have hPhi_sum : ∑ q ∈ rng x N, Gw N W u v a q * Phi z U U (nq N a q) =
      ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I12 U, κS z i *
        (if hS i ∣ nq N a q then ωS i (nq N a q) * Rz z (nq N a q / hS i) else 0) := by
    apply Finset.sum_congr rfl; intro q _
    by_cases hG : Gw N W u v a q = 0
    · rw [hG, zero_mul, zero_mul]
    · have hc : q.Prime ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧
          (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a := by
        unfold Gw at hG; by_contra hc; simp [hc] at hG
      have hposZ : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
        have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by
          push_cast; linarith [hc.2.1, hu0]
        exact_mod_cast this
      have hnq0 : nq N a q ≠ 0 := by unfold nq; omega
      rw [Phi_eq z U (nq N a q) hnq0]
  have hS23 := gen_step23 x Y z hY0 (by linarith) N hN a ha1 hcop haz hNz W
    (fun t => (hWJ.1 t).1) (fun t => (hWJ.1 t).2) hWJ.2.1 u v hqN hvx hvY R
    (I12 U) hS (κS z) ωS (fun i hi => ⟨hS_ne_zero U i hi, κS_rough z U i hi⟩) L hLpos.le
    (fun i hi n hn1 hn2 => (ωS_bounds U x hx3 hU1 hi (le_trans hUu hn1) (le_trans hn2 hv_le)).1)
    (fun i hi n hn1 hn2 => (ωS_bounds U x hx3 hU1 hi (le_trans hUu hn1) (le_trans hn2 hv_le)).2)
    (fun i hi n n' hn1 hnn _ => ωS_mono U hU1 hi (le_trans hUu hn1) hnn)
  rw [← hPhi_sum] at hS23
  have hBp_sum : ∑ q ∈ rng x N, Gw N W u v a q * ∑ i ∈ I12 U,
        κS z i * ωS i (nq N a q) / ((hS i).totient : ℝ) =
      ∑ q ∈ rng x N, Gw N W u v a q * Bp z U (nq N a q) :=
    Finset.sum_congr rfl fun q _ => by rw [Bp_eq z U (nq N a q)]
  rw [hBp_sum] at hS23
  set VaR : ℝ := ∑ e ∈ Dle z N a R, (ArithmeticFunction.moebius e : ℝ) / (e.totient : ℝ)
  set S_Bp : ℝ := ∑ q ∈ rng x N, Gw N W u v a q * Bp z U (nq N a q)
  -- Bound the four error pieces
  -- Piece 0: Σ_q Gw ≤ 2 Y
  have hsumGw : ∑ q ∈ rng x N, Gw N W u v a q ≤ 2 * Y := by
    have h1 := count_le x Y hY0 N a ha1 W (fun t => (hWJ.1 t).1) (fun t => (hWJ.1 t).2)
      u v hu hu0 hvx hvY 1 le_rfl (Nat.coprime_one_right a)
      (by unfold Int.gcd; exact Nat.coprime_one_right _)
    have heq : ∑ q ∈ rng x N, Gw N W u v a q =
        ∑ q ∈ rng x N, Gw N W u v a q * (if 1 ∣ nq N a q then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun q _ => by simp
    rw [heq]
    have : Y / (1 : ℕ) + 1 = Y + 1 := by simp
    linarith
  -- Piece 1: Brun remainder ≤ 41 x L^(-A) / a
  have hErr1 : ∑ q ∈ rng x N, |Gw N W u v a q| * ∑ i ∈ I12 U, |κS z i| *
        ∑ e ∈ Deq z N a R, (if hS i * e ∣ nq N a q then |ωS i (nq N a q)| else 0) ≤
      41 * x * L ^ (-A) / (a : ℝ) := by
    have hB := errBrun_bound x Y z U hx3 hY0 hz1 hU1 hUx N hN a ha1 haz hNz W
      (fun t => (hWJ.1 t).1) (fun t => (hWJ.1 t).2) u v hUu hv_le hu hu0 hvx hvY R
    have hfac : (Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ) ≤ L ^ (-K) := by
      have h1 := pow_div_factorial_le_exp_neg (Sz_nonneg z) (by omega : 1 ≤ R + 1)
        (by push_cast; exact hSR)
      refine h1.trans ?_
      push_cast; exact hexpR
    have hsub1 : L ^ 2 * (Y * (20 * L ^ 4) * ((Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ))) ≤
        40 * x * L ^ (-A) / (a : ℝ) := by
      calc L ^ 2 * (Y * (20 * L ^ 4) * ((Sz z) ^ (R + 1) / ((R + 1).factorial : ℝ)))
          ≤ L ^ 2 * (Y * (20 * L ^ 4) * L ^ (-K)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfac (by positivity)) (sq_nonneg _)
        _ = 20 * Y * (L ^ (6 : ℝ) * L ^ (-K)) := by
            rw [show L ^ (6 : ℝ) = L ^ (6 : ℕ) by norm_cast]; ring
        _ = 20 * Y * L ^ (6 - K) := by
            rw [← Real.rpow_add hLpos, sub_eq_add_neg]
        _ ≤ 20 * Y * L ^ (-A) := mul_le_mul_of_nonneg_left hLK (by positivity)
        _ = 40 * x * L ^ (-A) / (a : ℝ) := by rw [hYdef]; ring
    have hsub2 : L ^ 2 * ((2 * U ^ 2) * z ^ (R + 1)) ≤ x * L ^ (-A) / (a : ℝ) := by
      have hU2 : U ^ 2 = x ^ (1 / 5 : ℝ) := by
        rw [hUdef, ← Real.rpow_natCast (x ^ (1 / 10 : ℝ)) 2, ← Real.rpow_mul hxpos.le]
        norm_num
      have h2L : 2 * L ^ (A + 2) ≤ x ^ (27 / 50 : ℝ) := by
        have h1 := hL_exp L hL_exp_le
        have h2 : Real.exp (L / 2) = x ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_def_of_pos hxpos, hLdef]; congr 1; ring
        have h3 : x ^ (1 / 2 : ℝ) ≤ x ^ (27 / 50 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        linarith
      have hLA : 2 * L ^ 2 = (2 * L ^ (A + 2)) * L ^ (-A) := by
        rw [mul_assoc, ← Real.rpow_add hLpos, show A + 2 + -A = (2 : ℝ) by ring,
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      have hxa : x ^ (9 / 10 : ℝ) ≤ x / (a : ℝ) := by
        rw [le_div_iff₀ haRpos]
        calc x ^ (9 / 10 : ℝ) * (a : ℝ) ≤ x ^ (9 / 10 : ℝ) * x ^ (1 / 10 : ℝ) :=
              mul_le_mul_of_nonneg_left ha_le_U (by positivity)
          _ = x := by rw [← Real.rpow_add hxpos]; norm_num
      calc L ^ 2 * ((2 * U ^ 2) * z ^ (R + 1))
          = (2 * L ^ 2) * (x ^ (1 / 5 : ℝ) * z ^ (R + 1)) := by rw [hU2]; ring
        _ ≤ ((2 * L ^ (A + 2)) * L ^ (-A)) * (x ^ (1 / 5 : ℝ) * x ^ (4 / 25 : ℝ)) := by
            rw [← hLA]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hzR_le (by positivity)) (by positivity)
        _ ≤ (x ^ (27 / 50 : ℝ) * L ^ (-A)) * x ^ (9 / 25 : ℝ) := by
            rw [← Real.rpow_add hxpos, show (1 / 5 : ℝ) + 4 / 25 = 9 / 25 by norm_num]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2L (Real.rpow_nonneg hLpos.le _)) (by positivity)
        _ = (x ^ (27 / 50 : ℝ) * x ^ (9 / 25 : ℝ)) * L ^ (-A) := by ring
        _ = x ^ (9 / 10 : ℝ) * L ^ (-A) := by rw [← Real.rpow_add hxpos]; norm_num
        _ ≤ (x / (a : ℝ)) * L ^ (-A) :=
            mul_le_mul_of_nonneg_right hxa (Real.rpow_nonneg hLpos.le _)
        _ = x * L ^ (-A) / (a : ℝ) := by ring
    refine hB.trans ?_
    rw [← hLdef, mul_add]
    have h41 : 41 * x * L ^ (-A) / (a : ℝ) =
        40 * x * L ^ (-A) / (a : ℝ) + x * L ^ (-A) / (a : ℝ) := by ring
    rw [h41]
    exact add_le_add hsub1 hsub2
  -- Piece 2: BV remainder
  have hErr2 : ∑ i ∈ I12 U, |κS z i| * ∑ e ∈ Dle z N a R, 4 * L *
        (ChenCore.maxPrimeAPError Y (hS i * e) +
          ChenCore.maxPrimeAPError Y 1 / ((hS i * e).totient : ℝ)) ≤
      ((16 + 160 * Real.exp Cm) * (2 : ℝ) ^ (A + 7) * Cbv) * x * L ^ (-A) / (a : ℝ) := by
    have hB := errBV_bound x Y z U hx3 hY1 hz1 hU1 hUx N a R hmod_le
    have hSbv := hBV Y hY_ge_Ybv
    have hexpSz : Real.exp (Sz z) ≤ Real.exp Cm * L := by
      calc Real.exp (Sz z) ≤ Real.exp (Real.log L + Cm) := Real.exp_le_exp.mpr hSz_le
        _ = Real.exp (Real.log L) * Real.exp Cm := Real.exp_add _ _
        _ = Real.exp Cm * L := by rw [Real.exp_log hLpos]; ring
    have hcoef : 8 * L ^ 2 + 80 * L ^ 6 * Real.exp (Sz z) ≤ (8 + 80 * Real.exp Cm) * L ^ 7 := by
      have hL27 : L ^ 2 ≤ L ^ 7 := by
        rw [← Real.rpow_natCast L 2, ← Real.rpow_natCast L 7]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
      have h6 : 80 * L ^ 6 * Real.exp (Sz z) ≤ 80 * Real.exp Cm * L ^ 7 := by
        calc 80 * L ^ 6 * Real.exp (Sz z) ≤ 80 * L ^ 6 * (Real.exp Cm * L) :=
              mul_le_mul_of_nonneg_left hexpSz (by positivity)
          _ = 80 * Real.exp Cm * L ^ 7 := by ring
      linarith
    have hlogY_pow : (Real.log Y) ^ (-(A + 7)) ≤ (2 : ℝ) ^ (A + 7) * L ^ (-(A + 7)) := by
      have h1 : (Real.log Y) ^ (-(A + 7)) ≤ (L / 2) ^ (-(A + 7)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith) hlogY (by linarith)
      have h2 : (L / 2) ^ (-(A + 7)) = (2 : ℝ) ^ (A + 7) * L ^ (-(A + 7)) := by
        have h2pow : ((2 : ℝ) ^ (-(A + 7)))⁻¹ = (2 : ℝ) ^ (A + 7) := by
          rw [Real.rpow_neg (by norm_num), inv_inv]
        rw [div_eq_mul_inv, Real.mul_rpow hLpos.le (by norm_num),
          Real.inv_rpow (by norm_num), h2pow]
        ring
      linarith
    have hSbv2 : ∑ m ∈ Icc 1 (Nat.floor (Y ^ (2 / 5 : ℝ))),
          ((m.divisors.card : ℝ) ^ 2) * ChenCore.maxPrimeAPError Y m ≤
        (2 : ℝ) ^ (A + 7) * Cbv * Y * L ^ (-(A + 7)) := by
      calc _ ≤ Cbv * Y * (Real.log Y) ^ (-(A + 7)) := hSbv
        _ ≤ Cbv * Y * ((2 : ℝ) ^ (A + 7) * L ^ (-(A + 7))) :=
            mul_le_mul_of_nonneg_left hlogY_pow (by positivity)
        _ = (2 : ℝ) ^ (A + 7) * Cbv * Y * L ^ (-(A + 7)) := by ring
    have hSbv_nn : 0 ≤ ∑ m ∈ Icc 1 (Nat.floor (Y ^ (2 / 5 : ℝ))),
        ((m.divisors.card : ℝ) ^ 2) * ChenCore.maxPrimeAPError Y m :=
      Finset.sum_nonneg fun m _ => mul_nonneg (sq_nonneg _) (PrimeBV.maxPrimeAPError_nonneg Y m)
    refine hB.trans ?_
    calc (8 * L ^ 2 + 80 * L ^ 6 * Real.exp (Sz z)) *
            ∑ m ∈ Icc 1 (Nat.floor (Y ^ (2 / 5 : ℝ))),
              ((m.divisors.card : ℝ) ^ 2) * ChenCore.maxPrimeAPError Y m
        ≤ ((8 + 80 * Real.exp Cm) * L ^ 7) *
            ((2 : ℝ) ^ (A + 7) * Cbv * Y * L ^ (-(A + 7))) :=
          mul_le_mul hcoef hSbv2 hSbv_nn (by positivity)
      _ = (8 + 80 * Real.exp Cm) * (2 : ℝ) ^ (A + 7) * Cbv * Y * (L ^ (7 : ℝ) * L ^ (-(A + 7))) := by
          rw [show L ^ (7 : ℝ) = L ^ (7 : ℕ) by norm_cast]; ring
      _ = (8 + 80 * Real.exp Cm) * (2 : ℝ) ^ (A + 7) * Cbv * Y * L ^ (-A) := by
          rw [← Real.rpow_add hLpos]; congr 2; ring
      _ = ((16 + 160 * Real.exp Cm) * (2 : ℝ) ^ (A + 7) * Cbv) * x * L ^ (-A) / (a : ℝ) := by
          rw [hYdef]; ring
  -- Piece 3: truncation of V_a
  have hErr3 : |VaR - VaZ z N a| * |S_Bp| ≤ 160 * x * L ^ (-A) / (a : ℝ) := by
    have htr : |VaR - VaZ z N a| ≤ 2 * L ^ (-K) :=
      (trunc_Va z N a R hSR).trans (mul_le_mul_of_nonneg_left hexpR (by norm_num))
    have hSBp : |S_Bp| ≤ 40 * Y * L ^ 6 := by
      calc |S_Bp| ≤ ∑ q ∈ rng x N, |Gw N W u v a q * Bp z U (nq N a q)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ q ∈ rng x N, Gw N W u v a q * (20 * L ^ 6) := by
            apply Finset.sum_le_sum; intro q _
            rw [abs_mul, abs_of_nonneg (Gw_nonneg N W (fun t => (hWJ.1 t).1) u v a q)]
            by_cases hG : Gw N W u v a q = 0
            · rw [hG, zero_mul, zero_mul]
            · apply mul_le_mul_of_nonneg_left _ (Gw_nonneg N W (fun t => (hWJ.1 t).1) u v a q)
              have hc : q.Prime ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧
                  (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a := by
                unfold Gw at hG; by_contra hc; simp [hc] at hG
              have hposZ : (0 : ℤ) ≤ (a : ℤ) * (q : ℤ) + N := by
                have : (0 : ℝ) ≤ (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by
                  push_cast; linarith [hc.2.1, hu0]
                exact_mod_cast this
              have hnqR : ((nq N a q : ℕ) : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
                have hZ : ((nq N a q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N := Int.toNat_of_nonneg hposZ
                have : (((nq N a q : ℕ) : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by rw [hZ]
                push_cast at this; exact this
              exact abs_Bp_le z U x hx3 hU1 hUx (by linarith [hc.2.1, hUu, hnqR])
                (by linarith [hc.2.2, hv_le, hnqR])
        _ = (∑ q ∈ rng x N, Gw N W u v a q) * (20 * L ^ 6) := by rw [← Finset.sum_mul]
        _ ≤ (2 * Y) * (20 * L ^ 6) := mul_le_mul_of_nonneg_right hsumGw (by positivity)
        _ = 40 * Y * L ^ 6 := by ring
    calc |VaR - VaZ z N a| * |S_Bp|
        ≤ (2 * L ^ (-K)) * (40 * Y * L ^ 6) :=
          mul_le_mul htr hSBp (abs_nonneg _) (by positivity)
      _ = 80 * Y * (L ^ (6 : ℝ) * L ^ (-K)) := by
          rw [show L ^ (6 : ℝ) = L ^ (6 : ℕ) by norm_cast]; ring
      _ = 80 * Y * L ^ (6 - K) := by rw [← Real.rpow_add hLpos, sub_eq_add_neg]
      _ ≤ 80 * Y * L ^ (-A) := mul_le_mul_of_nonneg_left hLK (by positivity)
      _ = 160 * x * L ^ (-A) / (a : ℝ) := by rw [hYdef]; ring
  -- Piece 4: B5 main term
  have hErr4 : |∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * Bp z U (nq N a q) - Sa N a)| ≤
      4 * Cb5 * x * L ^ (-A) / (a : ℝ) := by
    calc |∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * Bp z U (nq N a q) - Sa N a)|
        ≤ ∑ q ∈ rng x N, |Gw N W u v a q * (VaZ z N a * Bp z U (nq N a q) - Sa N a)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q ∈ rng x N, Gw N W u v a q * (Cb5 * L ^ (-A)) := by
          apply Finset.sum_le_sum; intro q _
          rw [abs_mul, abs_of_nonneg (Gw_nonneg N W (fun t => (hWJ.1 t).1) u v a q)]
          by_cases hG : Gw N W u v a q = 0
          · rw [hG, zero_mul, zero_mul]
          · apply mul_le_mul_of_nonneg_left _ (Gw_nonneg N W (fun t => (hWJ.1 t).1) u v a q)
            have hc : q.Prime ∧ u a ≤ (a : ℝ) * (q : ℝ) + (N : ℝ) ∧
                (a : ℝ) * (q : ℝ) + (N : ℝ) ≤ v a := by
              unfold Gw at hG; by_contra hc; simp [hc] at hG
            have hposZ : (0 : ℤ) < (a : ℤ) * (q : ℤ) + N := by
              have : (0 : ℝ) < (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by
                push_cast; linarith [hc.2.1, hu0]
              exact_mod_cast this
            have hnq1 : 1 ≤ nq N a q := by unfold nq; omega
            have hnqR : ((nq N a q : ℕ) : ℝ) = (a : ℝ) * (q : ℝ) + (N : ℝ) := by
              have hZ : ((nq N a q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N := Int.toNat_of_nonneg hposZ.le
              have : (((nq N a q : ℕ) : ℤ) : ℝ) = (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by rw [hZ]
              push_cast at this; exact this
            exact hb5 x hxb5_le N hN hNe hNsmallZ a ha1 hcop haz (nq N a q) hnq1 (by linarith [hc.2.2, hv_le, hnqR])
      _ = (∑ q ∈ rng x N, Gw N W u v a q) * (Cb5 * L ^ (-A)) := by rw [← Finset.sum_mul]
      _ ≤ (2 * Y) * (Cb5 * L ^ (-A)) := mul_le_mul_of_nonneg_right hsumGw (by positivity)
      _ = 4 * Cb5 * x * L ^ (-A) / (a : ℝ) := by rw [hYdef]; ring
  -- Combine all four pieces
  have hdecomp : ∑ q ∈ rng x N, Gw N W u v a q * (Phi z U U (nq N a q) - Sa N a) =
      (∑ q ∈ rng x N, Gw N W u v a q * Phi z U U (nq N a q) - VaR * S_Bp) +
        (VaR - VaZ z N a) * S_Bp +
        ∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * Bp z U (nq N a q) - Sa N a) := by
    have h1 : ∑ q ∈ rng x N, Gw N W u v a q * (Phi z U U (nq N a q) - Sa N a) =
        (∑ q ∈ rng x N, Gw N W u v a q * Phi z U U (nq N a q)) -
        (∑ q ∈ rng x N, Gw N W u v a q * Sa N a) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    have h2 : ∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * Bp z U (nq N a q) - Sa N a) =
        VaZ z N a * S_Bp - ∑ q ∈ rng x N, Gw N W u v a q * Sa N a := by
      simp only [mul_sub, Finset.sum_sub_distrib, S_Bp, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro q _; ring
    rw [h1, h2]; ring
  change |∑ q ∈ rng x N, Gw N W u v a q * (Phi z U U (nq N a q) - Sa N a)| ≤
    C0 * x * L ^ (-A) / (a : ℝ)
  rw [hdecomp]
  have htri : ∀ a1 a2 a3 : ℝ, |a1 + a2 + a3| ≤ |a1| + |a2| + |a3| := fun a1 a2 a3 => by
    linarith [abs_add_le (a1 + a2) a3, abs_add_le a1 a2]
  calc |(∑ q ∈ rng x N, Gw N W u v a q * Phi z U U (nq N a q) - VaR * S_Bp) +
          (VaR - VaZ z N a) * S_Bp +
          ∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * Bp z U (nq N a q) - Sa N a)|
      ≤ |∑ q ∈ rng x N, Gw N W u v a q * Phi z U U (nq N a q) - VaR * S_Bp| +
          |(VaR - VaZ z N a) * S_Bp| +
          |∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * Bp z U (nq N a q) - Sa N a)| :=
        htri _ _ _
    _ = |∑ q ∈ rng x N, Gw N W u v a q * Phi z U U (nq N a q) - VaR * S_Bp| +
          |VaR - VaZ z N a| * |S_Bp| +
          |∑ q ∈ rng x N, Gw N W u v a q * (VaZ z N a * Bp z U (nq N a q) - Sa N a)| := by
        rw [abs_mul]
    _ ≤ (41 * x * L ^ (-A) / (a : ℝ) +
          ((16 + 160 * Real.exp Cm) * (2 : ℝ) ^ (A + 7) * Cbv) * x * L ^ (-A) / (a : ℝ)) +
          160 * x * L ^ (-A) / (a : ℝ) +
          4 * Cb5 * x * L ^ (-A) / (a : ℝ) := by
        have h12 := hS23.trans (add_le_add hErr1 hErr2)
        linarith
    _ = C0 * x * L ^ (-A) / (a : ℝ) := by dsimp only [C0]; ring

theorem typeI_uniform_small_shift :
  ∀ (θ₂ ζ' : ℝ) (k : ℕ), 0 < θ₂ → θ₂ < 1 / 2 → θ₂ < ζ' → ζ' < 1 → 1 ≤ k →
  ∀ B₀ : ℝ, 2 ≤ B₀ → ∀ A : ℝ, 0 < A →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ x₀ : ℝ, 3 ≤ x₀ ∧ ∀ x : ℝ, x₀ ≤ x →
  ∀ N : ℤ, N ≠ 0 → Even N →
  ∀ lam : ℕ → ℝ, Fam71 x k lam B₀ θ₂ →
    (N.natAbs : ℝ) < Real.exp (lam 1) →
    (N.natAbs : ℝ) ≤ Real.exp (Real.log x ^ ζ') →
    (N.natAbs : ℝ) ≤ x ^ (1 / 10 : ℝ) →
  ∀ W : ℝ → ℝ, ∀ u v : ℕ → ℝ, WJ71 x k lam W u v →
    |T1 (Nat.floor x) (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) (F71 x N k lam W u v) -
      T2 (Nat.floor x) (Real.exp (Real.log x ^ ζ')) (x ^ (1 / 10 : ℝ)) (x ^ (1 / 10 : ℝ))
        (F71 x N k lam W u v) -
      (1 / Vmass71 k lam) * main71 x N k lam W u v| ≤ C₀ * x * Real.log x ^ (-A) := by
  classical
  intro θ₂ ζ' k hθ hθ2 hθζ hζ1 hk B₀ hB₀ A hA
  obtain ⟨C₀, hC₀, x₀, hx₀, hP⟩ := perA_uniform_small_shift θ₂ ζ' k hθ hθ2 hθζ hζ1 hk B₀ hB₀ A hA
  refine ⟨C₀, hC₀, x₀, hx₀, ?_⟩
  intro x hx N hN hNe lam hFam hNlam hNsmallZ hNsmallX W u v hWJ
  have hx0 : 0 < x := by linarith
  set z := Real.exp (Real.log x ^ ζ')
  set U := x ^ (1 / 10 : ℝ)
  rw [T1_sub_T2_eq (Nat.floor x) z U U _ (F71_support hx0 hWJ), sum_F71_mul hx0 N k lam W u v hWJ]
  have hmain : (1 / Vmass71 k lam) * main71 x N k lam W u v =
      (1 / Vmass71 k lam) * ∑ a ∈ Aset71 k lam, ∑ q ∈ rng x N, Gw N W u v a q * Sa N a := by
    unfold main71 Gw
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    split_ifs <;> ring
  rw [hmain, ← mul_sub, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, ← mul_sub]
  have hV := Vmass71_nonneg k lam
  rcases hV.lt_or_eq with hVpos | hV0
  · have hlam1 : 0 < lam 1 := by
      have hll : 0 < Real.log (Real.log x) := by
        apply Real.log_pos
        have : Real.log 3 ≤ Real.log x := Real.log_le_log (by norm_num) (by linarith)
        linarith [one_lt_log_three]
      have := hFam.1
      nlinarith
    have hAdm : Adm k lam := ⟨hlam1, hFam.2.2⟩
    have hinv := sum_inv_le_V hAdm (Aset71 k lam) (fun a ha => (Finset.mem_filter.mp ha).2)
    have hL : 0 ≤ C₀ * x * Real.log x ^ (-A) := by
      have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
      positivity
    rw [abs_mul, abs_of_pos (by positivity)]
    calc 1 / Vmass71 k lam * |∑ a ∈ Aset71 k lam, ∑ q ∈ rng x N,
          Gw N W u v a q * (Phi z U U (Int.toNat ((a : ℤ) * (q : ℤ) + N)) - Sa N a)|
        ≤ 1 / Vmass71 k lam * ∑ a ∈ Aset71 k lam, C₀ * x * Real.log x ^ (-A) / (a : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
          intro a ha
          exact hP x hx N hN hNe lam hFam hNlam hNsmallZ hNsmallX W u v hWJ a ha
      _ = 1 / Vmass71 k lam * (C₀ * x * Real.log x ^ (-A) *
            ∑ a ∈ Aset71 k lam, (1 : ℝ) / (a : ℝ)) := by
          rw [Finset.mul_sum (a := C₀ * x * Real.log x ^ (-A))]
          congr 1
          apply Finset.sum_congr rfl
          intro a _
          ring
      _ ≤ 1 / Vmass71 k lam * (C₀ * x * Real.log x ^ (-A) * Vmass71 k lam) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left hinv hL
      _ = C₀ * x * Real.log x ^ (-A) := by
          field_simp
  · rw [← hV0, div_zero, zero_mul, abs_zero]
    have : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    positivity

end KcShiftP71.TypeI

end SourcePart001

