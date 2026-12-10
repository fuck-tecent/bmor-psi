import Conjectures.Goldbach.KcTargetThm12Existence.InteriorTypeDefs

namespace KcSieveInterior

open Finset Filter
open scoped Topology

theorem c1_norm_le_one (N n : ℕ) : ‖c1 N n‖ ≤ 1 := by
  unfold c1
  split_ifs with h
  · have hn : (1 : ℝ) < (n : ℝ) := by exact_mod_cast h.1.one_lt
    have hnN : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast h.2.2
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (hn.trans_le hnN)
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.log_pos hn).le hlogN.le)]
    exact (div_le_one hlogN).2 (Real.log_le_log (by positivity) hnN)
  · simp

theorem c2_norm_le_one (N n : ℕ) : ‖c2 N n‖ ≤ 1 := by
  unfold c2
  split_ifs <;> simp

theorem c1_eq_zero_of_not_coprime (N n : ℕ) (h : ¬ Nat.Coprime n N) : c1 N n = 0 := by
  unfold c1
  refine ite_eq_right ?_
  rintro ⟨hp, hdiv, _⟩
  exact h (hp.coprime_iff_not_dvd.mpr hdiv)

theorem c2_eq_zero_of_not_coprime (N n : ℕ) (h : ¬ Nat.Coprime n N) : c2 N n = 0 := by
  simp [c2, h]

private theorem prime_square_sum_le (c : ℕ → ℂ) (hnorm : ∀ n, ‖c n‖ ≤ 1)
    (hprime : ∀ n, ¬ n.Prime → c n = 0) (U : ℕ) :
    ∑ n ∈ Finset.Icc 1 U, ‖c n‖ ^ 2 ≤ (U.primeCounting : ℝ) := by
  have hset : (Finset.Icc 1 U).filter Nat.Prime = U.primesLE := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    constructor
    · exact fun h => ⟨h.1.2, h.2⟩
    · exact fun h => ⟨⟨h.2.one_lt.le, h.1⟩, h.2⟩
  calc
    ∑ n ∈ Finset.Icc 1 U, ‖c n‖ ^ 2 = ∑ n ∈ (Finset.Icc 1 U).filter Nat.Prime, ‖c n‖ ^ 2 := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun n _ => by by_cases h : n.Prime <;> simp [h, hprime])
    _ ≤ ∑ _n ∈ (Finset.Icc 1 U).filter Nat.Prime, (1 : ℝ) :=
      Finset.sum_le_sum (fun n _ => by nlinarith [norm_nonneg (c n), hnorm n])
    _ = (U.primeCounting : ℝ) := by
      rw [hset, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.primesLE_card_eq_primeCounting]

/-- The prime coefficient has a uniform logarithmic mean-square saving on prefixes
long enough for the bilinear Cauchy step. -/
theorem eventually_c1_mean_square : ∀ᶠ N : ℕ in atTop, ∀ U : ℕ,
    (N : ℝ) ^ (1 / 2 : ℝ) ≤ (U : ℝ) →
    ∑ n ∈ Finset.Icc 1 U, ‖c1 N n‖ ^ 2 ≤
      (2 * (Real.log 4 + 1)) * (U : ℝ) / Real.log (N : ℝ) := by
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop X₀, eventually_ge_atTop (2 : ℕ)] with N hX hN U hNU
  have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast show 1 < N by omega)
  have hlogU : Real.log (N : ℝ) / 2 ≤ Real.log (U : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) hNU
    rwa [Real.log_rpow (by positivity : 0 < (N : ℝ)), one_div, inv_mul_eq_div] at h
  have hcount := hX₀ (U : ℝ) (hX.trans hNU)
  rw [Nat.floor_natCast] at hcount
  calc
    ∑ n ∈ Finset.Icc 1 U, ‖c1 N n‖ ^ 2 ≤ (U.primeCounting : ℝ) :=
      prime_square_sum_le (c1 N) (c1_norm_le_one N) (fun n hn => by simp [c1, hn]) U
    _ ≤ (Real.log 4 + 1) * (U : ℝ) / Real.log (U : ℝ) := hcount
    _ ≤ (Real.log 4 + 1) * (U : ℝ) / (Real.log (N : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hlogU
    _ = (2 * (Real.log 4 + 1)) * (U : ℝ) / Real.log (N : ℝ) := by ring

theorem c2_mean_square (N U : ℕ) : ∑ n ∈ Finset.Icc 1 U, ‖c2 N n‖ ^ 2 ≤ (U : ℝ) := by
  calc
    ∑ n ∈ Finset.Icc 1 U, ‖c2 N n‖ ^ 2 ≤ ∑ _n ∈ Finset.Icc 1 U, (1 : ℝ) :=
      Finset.sum_le_sum (fun n _ => by nlinarith [norm_nonneg (c2 N n), c2_norm_le_one N n])
    _ = (U : ℝ) := by simp [Nat.card_Icc]

end KcSieveInterior
