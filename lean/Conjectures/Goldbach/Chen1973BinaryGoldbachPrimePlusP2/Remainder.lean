import Mathlib
import Conjectures.Goldbach.ChenProgressionsNThirtieth.Core
import Conjectures.Goldbach.ChenProgressionsNThirtieth.BjsBridge
import Conjectures.Goldbach.ChenProgressionsNThirtieth.ExceptionalModuli
import Conjectures.Goldbach.ChenProgressionsNThirtieth.PrimeBV
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SwitchBoxes
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveDirect
import Conjectures.Goldbach.ChenProgressionsNThirtieth.SieveEval
import Conjectures.Goldbach.ChenProgressionsNThirtieth.CoarseAnalyticBridge

open scoped BigOperators Classical

namespace ChenModOne

/-! 总余项估计及两个辅助引理取自已收录的 ChenProgressionsNThirtieth.Assembly（84d77e25）。 -/
private lemma prod_floor_le_floor_σBV {N : ℕ} (hN : 1 ≤ N) :
    ⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊ * ⌊(N : ℝ) ^ ChenCore.θ⌋₊ ≤ ⌊(N : ℝ) ^ ChenCore.σBV⌋₊ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  refine Nat.le_floor ?_
  rw [Nat.cast_mul]
  calc (⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊ : ℝ) * (⌊(N : ℝ) ^ ChenCore.θ⌋₊ : ℝ)
      ≤ (N : ℝ) ^ (1 / 30 : ℝ) * (N : ℝ) ^ ChenCore.θ :=
        mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
          (Nat.cast_nonneg _) (by positivity)
    _ = (N : ℝ) ^ ((1 / 30 : ℝ) + ChenCore.θ) := (Real.rpow_add hNpos _ _).symm
    _ ≤ (N : ℝ) ^ ChenCore.σBV :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by unfold ChenCore.θ ChenCore.σBV; norm_num)

private lemma rpow_neg_nine_eq_div {x : ℝ} (hx : 0 < x) :
    x ^ (-(9 : ℝ)) = 1 / x ^ (9 : ℕ) := by
  rw [Real.rpow_neg hx.le, one_div, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem total_rem_sum_bound {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) :
    ∃ C : ℝ, 0 < C ∧ ∃ N_bv : ℕ, 4 ≤ N_bv ∧ ∀ N : ℕ, N_bv ≤ N →
      ∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊,
        (C₁ * SieveDirect.directRemError N d + C₂ * SieveEval.switchRemError N d) ≤
      C * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 := by
  have hσ : ChenCore.σBV < 1 / 2 := by unfold ChenCore.σBV; norm_num
  obtain ⟨C_p, hCp, hBVp⟩ := PrimeBV.max_prime_bv_weighted ChenCore.σBV hσ 4 9 (by norm_num)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hBVp
  obtain ⟨C_s, hCs, hBVs⟩ := SwitchBoxes.switch_box_conv_bv_sum ChenCore.σBV hσ 1 9 (by norm_num)
  obtain ⟨N_s, hNs⟩ := Filter.eventually_atTop.mp hBVs
  refine ⟨C₁ * C_p + C₂ * C_s, by positivity, max 4 (max (Nat.ceil X₀) N_s), le_max_left _ _, ?_⟩
  intro N hN
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN_X : X₀ ≤ (N : ℝ) :=
    (Nat.le_ceil X₀).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hN)
  have hN_s : N_s ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hprod_le : ⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊ * ⌊(N : ℝ) ^ ChenCore.θ⌋₊ ≤
      ⌊(N : ℝ) ^ ChenCore.σBV⌋₊ := prod_floor_le_floor_σBV (by omega)
  have hsub : Finset.Icc 1 (⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊ * ⌊(N : ℝ) ^ ChenCore.θ⌋₊) ⊆
      Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.σBV⌋₊ :=
    Finset.Icc_subset_Icc_right hprod_le
  have hdir_sum :
      ∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊, SieveDirect.directRemError N d ≤
        C_p * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 := by
    have hreg := ExceptionalModuli.regroup_modulus_errors_tau
      ⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊ ⌊(N : ℝ) ^ ChenCore.θ⌋₊ 3
      (fun m => ChenCore.maxPrimeAPError (N : ℝ) m)
      (fun m => PrimeBV.maxPrimeAPError_nonneg (N : ℝ) m)
    have hmono :
        ∑ m ∈ Finset.Icc 1 (⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊ * ⌊(N : ℝ) ^ ChenCore.θ⌋₊),
          ((m.divisors.card : ℝ) ^ 4) * ChenCore.maxPrimeAPError (N : ℝ) m ≤
        ∑ m ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.σBV⌋₊,
          ((m.divisors.card : ℝ) ^ 4) * ChenCore.maxPrimeAPError (N : ℝ) m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
        mul_nonneg (by positivity) (PrimeBV.maxPrimeAPError_nonneg (N : ℝ) m)
    have hbv := hX₀ (N : ℝ) hN_X
    rw [rpow_neg_nine_eq_div hlog_pos, mul_one_div] at hbv
    exact (hreg.trans hmono).trans hbv
  have hsw_sum :
      ∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊, SieveEval.switchRemError N d ≤
        C_s * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 := by
    have hrew :
        ∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊, SieveEval.switchRemError N d =
        ∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊,
          ∑ k ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.θ⌋₊,
            ((k.divisors.card : ℝ) ^ 0) * SwitchBoxes.switchBoxErrorSum N (d * k) := by
      unfold SieveEval.switchRemError
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun k _ => by simp
    rw [hrew]
    have hreg := ExceptionalModuli.regroup_modulus_errors_tau
      ⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊ ⌊(N : ℝ) ^ ChenCore.θ⌋₊ 0
      (fun m => SwitchBoxes.switchBoxErrorSum N m)
      (fun m => SwitchBoxes.switchBoxErrorSum_nonneg N m)
    have hmono :
        ∑ m ∈ Finset.Icc 1 (⌊(N : ℝ) ^ (1 / 30 : ℝ)⌋₊ * ⌊(N : ℝ) ^ ChenCore.θ⌋₊),
          ((m.divisors.card : ℝ) ^ 1) * SwitchBoxes.switchBoxErrorSum N m ≤
        ∑ m ∈ Finset.Icc 1 ⌊(N : ℝ) ^ ChenCore.σBV⌋₊,
          ((m.divisors.card : ℝ) ^ 1) * SwitchBoxes.switchBoxErrorSum N m :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
        mul_nonneg (by positivity) (SwitchBoxes.switchBoxErrorSum_nonneg N m)
    have hbv := hNs N hN_s
    rw [rpow_neg_nine_eq_div hlog_pos, mul_one_div] at hbv
    exact (hreg.trans hmono).trans hbv
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left hdir_sum hC₁.le
  have h2 := mul_le_mul_of_nonneg_left hsw_sum hC₂.le
  have hring : C₁ * (C_p * (N : ℝ) / (Real.log (N : ℝ)) ^ 9) +
      C₂ * (C_s * (N : ℝ) / (Real.log (N : ℝ)) ^ 9) =
      (C₁ * C_p + C₂ * C_s) * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 := by ring
  linarith only [h1, h2, hring]


end ChenModOne
