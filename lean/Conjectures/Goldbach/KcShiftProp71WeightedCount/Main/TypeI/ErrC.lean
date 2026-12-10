import Mathlib
import Conjectures.Goldbach.KcShiftProp71WeightedCount.Main.TypeI.ErrB

/-!
# The remainder of Brun's inequalities, by counting the primes of a progression

`#{q prime : a q + N ∈ J_a, m ∣ a q + N} ≤ Y/m + 1`, hence the Brun remainder of `gen_step23`
is at most `Σ_i |κ_i| Ω Σ_(e ∈ Deq) (Y/(h_i e) + 1)`.
-/

namespace KcShiftP71.TypeI

open Finset

theorem Gw_nonneg (N : ℤ) (W : ℝ → ℝ) (hW0 : ∀ t, 0 ≤ W t) (u v : ℕ → ℝ) (a q : ℕ) :
    0 ≤ Gw N W u v a q := by
  unfold Gw; split_ifs <;> simp [hW0]

theorem Gw_le_one (N : ℤ) (W : ℝ → ℝ) (hW1 : ∀ t, W t ≤ 1) (u v : ℕ → ℝ) (a q : ℕ) :
    Gw N W u v a q ≤ 1 := by
  unfold Gw; split_ifs <;> simp [hW1]

/-- Counting the primes of the window in one progression. -/
theorem count_le (x Y : ℝ) (hY : 0 ≤ Y) (N : ℤ) (a : ℕ) (ha : 1 ≤ a) (W : ℝ → ℝ)
    (hW0 : ∀ t, 0 ≤ W t) (hW1 : ∀ t, W t ≤ 1) (u v : ℕ → ℝ) (hu : (N : ℝ) < u a) (hu0 : 0 < u a)
    (hvx : (v a - N) / a ≤ x + (N.natAbs : ℝ)) (hvY : (v a - N) / a ≤ Y)
    (m : ℕ) (hm : 1 ≤ m) (ham : Nat.Coprime a m) (hNm : Int.gcd N m = 1) :
    ∑ q ∈ rng x N, Gw N W u v a q * (if m ∣ nq N a q then (1 : ℝ) else 0) ≤ Y / m + 1 := by
  obtain ⟨c, _, _, hres⟩ := residue_of_dvd a m N hm ham hNm
  rw [sum_rng_eq_Ioc x N a ha W u v hu hvx]
  set lo := Nat.ceil ((u a - N) / a) - 1
  set hi := Nat.floor ((v a - N) / a)
  have hle : ∀ q ∈ Ioc lo hi, (if q.Prime then W (q : ℝ) *
      (if m ∣ nq N a q then (1 : ℝ) else 0) else 0) ≤
        if q.Prime ∧ Nat.mod q m = c then (1 : ℝ) else 0 := by
    intro q hq
    have hw := (window_iff a ha N (u a) (v a) hu q).mpr hq
    have hposZ : (0 : ℤ) ≤ (a : ℤ) * (q : ℤ) + N := by
      have : (0 : ℝ) ≤ (((a : ℤ) * (q : ℤ) + N : ℤ) : ℝ) := by push_cast; linarith [hw.1, hu0]
      exact_mod_cast this
    have hZ : ((nq N a q : ℕ) : ℤ) = (a : ℤ) * (q : ℤ) + N := Int.toNat_of_nonneg hposZ
    have hd : (m ∣ nq N a q ↔ Nat.mod q m = c) := by
      rw [← hres q, ← hZ]
      exact Int.natCast_dvd_natCast.symm
    by_cases hp : q.Prime
    · by_cases hmq : m ∣ nq N a q
      · rw [if_pos hp, if_pos hmq, if_pos ⟨hp, hd.mp hmq⟩, mul_one]; exact hW1 _
      · rw [if_pos hp, if_neg hmq, mul_zero]; split_ifs <;> norm_num
    · rw [if_neg hp]; split_ifs <;> norm_num
  refine le_trans (Finset.sum_le_sum hle) ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  refine le_trans ?_ (PrimeBV.primeAPCount_le_div_add_one hY hm c)
  unfold ChenCore.primeAPCount
  have hsub : (Ioc lo hi).filter (fun q => q.Prime ∧ Nat.mod q m = c) ⊆
      (Icc 1 (Nat.floor Y)).filter (fun p => p.Prime ∧ Nat.mod p m = c) := by
    intro q hq
    rw [Finset.mem_filter, Finset.mem_Ioc] at hq
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hq.2.1.one_lt.le, le_trans hq.1.2 ?_⟩, hq.2⟩
    rcases le_or_gt 0 ((v a - N) / a) with h0 | h0
    · exact Nat.floor_le_floor hvY
    · rw [show hi = 0 from Nat.floor_eq_zero.mpr (by linarith)]; omega
  exact_mod_cast Finset.card_le_card hsub

end KcShiftP71.TypeI
