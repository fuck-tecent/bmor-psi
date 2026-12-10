import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Power.WeylDifferenceV1

open Finset
open scoped Classical

noncomputable section
namespace KcNpcShift

theorem many_large_values (S : Finset ℕ) (N : ℕ) (c : ℕ → ℝ) (T : ℝ)
    (hcard : S.card = N) (hT : 0 < T) (hN : 4 * T ^ 2 ≤ (N : ℝ))
    (hc : ∀ i ∈ S, c i ≤ (N : ℝ))
    (he : (N : ℝ) ^ 2 / T ^ 2 ≤ (N : ℝ) + 2 * ∑ i ∈ S, c i) :
    (N : ℝ) / (4 * T ^ 2) ≤
      ((S.filter (fun i => (N : ℝ) / (8 * T ^ 2) ≤ c i)).card : ℝ) := by
  let G := S.filter (fun i => (N : ℝ) / (8 * T ^ 2) ≤ c i)
  have hT2 : 0 < T ^ 2 := sq_pos_of_pos hT
  have hNr : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hN
  have ha : 0 ≤ (N : ℝ) / (8 * T ^ 2) := by positivity
  have hp : ∀ i ∈ S, c i ≤ (N : ℝ) / (8 * T ^ 2) +
      (if (N : ℝ) / (8 * T ^ 2) ≤ c i then (N : ℝ) else 0) := by
    intro i hi
    by_cases ht : (N : ℝ) / (8 * T ^ 2) ≤ c i
    · simp only [if_pos ht]
      linarith [hc i hi]
    · simp only [if_neg ht, add_zero]
      exact (lt_of_not_ge ht).le
  have hs : (∑ i ∈ S, c i) ≤
      (N : ℝ) * ((N : ℝ) / (8 * T ^ 2)) + (G.card : ℝ) * (N : ℝ) := by
    calc
      _ ≤ ∑ i ∈ S, ((N : ℝ) / (8 * T ^ 2) +
          (if (N : ℝ) / (8 * T ^ 2) ≤ c i then (N : ℝ) else 0)) :=
        Finset.sum_le_sum hp
      _ = _ := by
        rw [Finset.sum_add_distrib]
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul, hcard, G]
  have he' : (N : ℝ) ^ 2 / T ^ 2 ≤ (N : ℝ) +
      2 * ((N : ℝ) * ((N : ℝ) / (8 * T ^ 2)) + (G.card : ℝ) * (N : ℝ)) := by
    exact he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by norm_num)))
  have he'' := (div_le_iff₀ hT2).mp he'
  have hid : ((N : ℝ) + 2 * ((N : ℝ) * ((N : ℝ) / (8 * T ^ 2)) +
      (G.card : ℝ) * (N : ℝ))) * T ^ 2 =
      (N : ℝ) * T ^ 2 + (N : ℝ) ^ 2 / 4 +
        2 * (G.card : ℝ) * (N : ℝ) * T ^ 2 := by
    field_simp [ne_of_gt hT]
    ring
  rw [hid] at he''
  have hnb : (N : ℝ) * T ^ 2 ≤ (N : ℝ) ^ 2 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hN hNr.le]
  have hprod : (N : ℝ) ^ 2 ≤
      (N : ℝ) * (4 * (G.card : ℝ) * T ^ 2) := by
    nlinarith [he'', hnb]
  have hcancel : (N : ℝ) ≤ 4 * (G.card : ℝ) * T ^ 2 := by
    apply (mul_le_mul_iff_right₀ hNr).mp
    nlinarith [hprod]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * T ^ 2)).mpr
  dsimp only [G] at hcancel
  nlinarith [hcancel]

theorem phaseWave_norm_le_card (A : Finset ℕ) (P : ℕ → ℝ) :
    ‖phaseWave KcNpc.eK A P‖ ≤ (A.card : ℝ) := by
  unfold phaseWave
  calc
    _ ≤ ∑ n ∈ A, ‖KcNpc.eK (P n)‖ := norm_sum_le _ _
    _ = _ := by simp only [KcNpc.parseval_norm_eK, Finset.sum_const,
      nsmul_eq_mul, mul_one]

theorem many_good_differences (A : Finset ℕ) (N : ℕ) (P : ℕ → ℝ)
    (ξ T : ℝ) (hA : A ⊆ Icc 1 N) (hT : 0 < T)
    (hN : 4 * T ^ 2 ≤ (N : ℝ))
    (hlarge : (N : ℝ) / T ≤
      ‖phaseWave KcNpc.eK A (fun j => P j + ξ * (j : ℝ))‖) :
    (N : ℝ) / (4 * T ^ 2) ≤
      (((Icc 1 N).filter (fun h => (N : ℝ) / (8 * T ^ 2) ≤
        ‖phaseWave KcNpc.eK (diffChild A h) (phaseDiff P h)‖)).card : ℝ) := by
  have hcard : (Icc 1 N).card = N := by simp [Nat.card_Icc]
  have hAc : A.card ≤ N := (Finset.card_le_card hA).trans_eq hcard
  have hAcR : (A.card : ℝ) ≤ N := by exact_mod_cast hAc
  have hbound (h : ℕ) :
      ‖phaseWave KcNpc.eK (diffChild A h) (phaseDiff P h)‖ ≤ (N : ℝ) := by
    refine (phaseWave_norm_le_card _ _).trans ?_
    have hh : (diffChild A h).card ≤ N :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans hAc
    exact_mod_cast hh
  have hsq : (N : ℝ) ^ 2 / T ^ 2 ≤
      ‖phaseWave KcNpc.eK A (fun j => P j + ξ * (j : ℝ))‖ ^ 2 := by
    simpa only [div_pow] using
      pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) hT.le) hlarge 2
  have he := hsq.trans (norm_sq_linear_twist_le_differences A N P ξ
    (fun x hx => (Finset.mem_Icc.mp (hA hx)).2))
  apply many_large_values (Icc 1 N) N
    (fun h => ‖phaseWave KcNpc.eK (diffChild A h) (phaseDiff P h)‖)
    T hcard hT hN (fun h _ => hbound h)
  exact he.trans (add_le_add hAcR le_rfl)

end KcNpcShift
