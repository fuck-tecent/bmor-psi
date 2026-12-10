import Mathlib

open Finset

namespace SqrtLogPostprocess

noncomputable def exceptional (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 4 N).filter (fun n => Even n ∧
    ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)

noncomputable def dyadicExceptional (D : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc D (2 * D)).filter (fun n => Even n ∧
    ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)

theorem global_of_dyadic (C : ℝ) (hC : 0 < C)
    (hdyadic : ∀ D : ℕ, 3 ≤ D →
      ((dyadicExceptional D).card : ℝ) ≤ C * (D : ℝ) ^ ((49 : ℝ) / 100)) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ,
      ((exceptional N).card : ℝ) ≤ K * (N : ℝ) ^ ((49 : ℝ) / 100) := by
  classical
  let α : ℝ := 49 / 100
  let κ : ℝ := (1 / 2 : ℝ) ^ α
  have hα : 0 < α := by norm_num [α]
  have hκ0 : 0 ≤ κ := Real.rpow_nonneg (by norm_num) _
  have hκ1 : κ < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hα
  let K : ℝ := C / (1 - κ)
  have hK : 0 < K := div_pos hC (sub_pos.mpr hκ1)
  have hbal : K * κ + C = K := by
    have hmul : K * (1 - κ) = C := by
      dsimp [K]
      exact div_mul_cancel₀ C (ne_of_gt (sub_pos.mpr hκ1))
    nlinarith
  refine ⟨K, hK, ?_⟩
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hsmall : N ≤ 3
    · have hempty : exceptional N = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        have hnI := (Finset.mem_filter.mp hn).1
        have hnB := Finset.mem_Icc.mp hnI
        omega
      rw [hempty]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hK.le (Real.rpow_nonneg (Nat.cast_nonneg N) _)
    · have hN4 : 4 ≤ N := by omega
      let m : ℕ := N / 2
      let D : ℕ := m + 1
      have hm_lt : m < N := by
        dsimp [m]
        exact Nat.div_lt_self (by omega) (by omega)
      have hD3 : 3 ≤ D := by dsimp [D, m]; omega
      have hDN : D ≤ N := by dsimp [D]; omega
      have hN2D : N ≤ 2 * D := by dsimp [D, m]; omega
      have hmhalf : (m : ℝ) ≤ (N : ℝ) * (1 / 2 : ℝ) := by
        have hh : 2 * m ≤ N := by dsimp [m]; omega
        have hhR : (2 : ℝ) * m ≤ N := by exact_mod_cast hh
        linarith
      have hcover : exceptional N ⊆ exceptional m ∪ dyadicExceptional D := by
        intro n hn
        obtain ⟨hnI, hnP⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn4, hnN⟩ := Finset.mem_Icc.mp hnI
        apply Finset.mem_union.mpr
        by_cases hnm : n ≤ m
        · exact Or.inl (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hn4, hnm⟩, hnP⟩)
        · exact Or.inr (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by dsimp [D]; omega, by omega⟩, hnP⟩)
      have hcard : ((exceptional N).card : ℝ) ≤
          ((exceptional m).card : ℝ) + ((dyadicExceptional D).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcover).trans
          (Finset.card_union_le (exceptional m) (dyadicExceptional D))
      have hmPow : (m : ℝ) ^ α ≤ (N : ℝ) ^ α * κ := by
        calc
          (m : ℝ) ^ α ≤ ((N : ℝ) * (1 / 2 : ℝ)) ^ α :=
            Real.rpow_le_rpow (Nat.cast_nonneg m) hmhalf hα.le
          _ = (N : ℝ) ^ α * κ := by
            rw [Real.mul_rpow (Nat.cast_nonneg N) (by norm_num)]
      have hDPow : (D : ℝ) ^ α ≤ (N : ℝ) ^ α :=
        Real.rpow_le_rpow (Nat.cast_nonneg D) (by exact_mod_cast hDN) hα.le
      have hIH := ih m hm_lt
      have hDY := hdyadic D hD3
      change ((exceptional m).card : ℝ) ≤ K * (m : ℝ) ^ α at hIH
      change ((dyadicExceptional D).card : ℝ) ≤ C * (D : ℝ) ^ α at hDY
      change ((exceptional N).card : ℝ) ≤ K * (N : ℝ) ^ α
      calc
        ((exceptional N).card : ℝ)
            ≤ K * (m : ℝ) ^ α + C * (D : ℝ) ^ α := hcard.trans (add_le_add hIH hDY)
        _ ≤ K * ((N : ℝ) ^ α * κ) + C * (N : ℝ) ^ α := add_le_add (mul_le_mul_of_nonneg_left hmPow hK.le)
            (mul_le_mul_of_nonneg_left hDPow hC.le)
        _ = (K * κ + C) * (N : ℝ) ^ α := by ring
        _ = K * (N : ℝ) ^ α := by rw [hbal]

theorem power_le_sqrt_log (X : ℝ) (hX : 3 ≤ X) :
    X ^ ((49 : ℝ) / 100) ≤ Real.sqrt X *
      Real.exp (-(1 / 100 : ℝ) * Real.sqrt (Real.log X)) := by
  have hXp : 0 < X := by linarith
  have hy1 : 1 < Real.log X :=
    (Real.lt_log_iff_exp_lt hXp).mpr (Real.exp_one_lt_three.trans_le hX)
  have hyp : 0 < Real.log X := by linarith
  have hsqrt : Real.sqrt (Real.log X) ≤ Real.log X := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hyp.le, ?_⟩
    have hm := mul_nonneg hyp.le (sub_nonneg.mpr hy1.le)
    nlinarith
  calc
    X ^ ((49 : ℝ) / 100) =
        Real.exp (Real.log X * ((49 : ℝ) / 100)) := Real.rpow_def_of_pos hXp _
    _ ≤ Real.exp (Real.log X * (1 / 2 : ℝ) +
        (-(1 / 100 : ℝ) * Real.sqrt (Real.log X))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hsqrt]
    _ = Real.sqrt X * Real.exp (-(1 / 100 : ℝ) * Real.sqrt (Real.log X)) := by
      rw [Real.exp_add, ← Real.rpow_def_of_pos hXp, ← Real.sqrt_eq_rpow]

open scoped Classical in
theorem sqrt_log_of_dyadic (C : ℝ) (hC : 0 < C)
    (hdyadic : ∀ D : ℕ, 3 ≤ D →
      ((dyadicExceptional D).card : ℝ) ≤ C * (D : ℝ) ^ ((49 : ℝ) / 100)) :
    ∃ c C' : ℝ, 0 < c ∧ 0 < C' ∧ ∀ X : ℝ, 3 ≤ X →
      ((Finset.Icc 4 (Nat.floor X)).filter (fun n : ℕ => Even n ∧
        ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n)).card ≤
      C' * Real.sqrt X * Real.exp (-c * Real.sqrt (Real.log X)) := by
  obtain ⟨K, hK, hglobal⟩ := global_of_dyadic C hC hdyadic
  refine ⟨1 / 100, K, by norm_num, hK, ?_⟩
  intro X hX
  have hX0 : 0 ≤ X := by linarith
  have hfloor : (Nat.floor X : ℝ) ≤ X := Nat.floor_le hX0
  have hfloorPow : (Nat.floor X : ℝ) ^ ((49 : ℝ) / 100) ≤
      X ^ ((49 : ℝ) / 100) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hfloor (by norm_num)
  change ((exceptional (Nat.floor X)).card : ℝ) ≤ _
  calc
    _ ≤ K * (Nat.floor X : ℝ) ^ ((49 : ℝ) / 100) := hglobal _
    _ ≤ K * X ^ ((49 : ℝ) / 100) := mul_le_mul_of_nonneg_left hfloorPow hK.le
    _ ≤ K * (Real.sqrt X * Real.exp (-(1 / 100 : ℝ) * Real.sqrt (Real.log X))) :=
      mul_le_mul_of_nonneg_left (power_le_sqrt_log X hX) hK.le
    _ = _ := by ring

end SqrtLogPostprocess
