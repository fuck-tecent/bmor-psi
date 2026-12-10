import Conjectures.Goldbach.KcDeviationGlobalFormV2.Model.DeviationEvent

open Finset

namespace Goldbach.GlobalDeviation

private noncomputable def signedPrefix (σ : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 4 N).filter (fun n =>
    Even n ∧ σ * (Rprime n - (n : ℝ) * S n) > (n : ℝ) * endpoint n)

private theorem global_of_dyadic (σ : ℝ) (C : ℝ) (hC : 0 < C)
    (hdyadic : ∀ D : ℕ, 3 ≤ D →
      ((deviationSet σ D).card : ℝ) ≤ C * (D : ℝ) ^ ((49 : ℝ) / 100)) :
    ∃ K : ℝ, 0 < K ∧ ∀ N : ℕ,
      ((signedPrefix σ N).card : ℝ) ≤ K * (N : ℝ) ^ ((49 : ℝ) / 100) := by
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
    · have hempty : signedPrefix σ N = ∅ := by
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
      have hcover : signedPrefix σ N ⊆ signedPrefix σ m ∪ deviationSet σ D := by
        intro n hn
        obtain ⟨hnI, hnP⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn4, hnN⟩ := Finset.mem_Icc.mp hnI
        apply Finset.mem_union.mpr
        by_cases hnm : n ≤ m
        · exact Or.inl (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hn4, hnm⟩, hnP⟩)
        · exact Or.inr (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by dsimp [D]; omega, by omega⟩, hnP⟩)
      have hcard : ((signedPrefix σ N).card : ℝ) ≤
          ((signedPrefix σ m).card : ℝ) + ((deviationSet σ D).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcover).trans
          (Finset.card_union_le (signedPrefix σ m) (deviationSet σ D))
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
      change ((signedPrefix σ m).card : ℝ) ≤ K * (m : ℝ) ^ α at hIH
      change ((deviationSet σ D).card : ℝ) ≤ C * (D : ℝ) ^ α at hDY
      change ((signedPrefix σ N).card : ℝ) ≤ K * (N : ℝ) ^ α
      calc
        ((signedPrefix σ N).card : ℝ)
            ≤ K * (m : ℝ) ^ α + C * (D : ℝ) ^ α := hcard.trans (add_le_add hIH hDY)
        _ ≤ K * ((N : ℝ) ^ α * κ) + C * (N : ℝ) ^ α := add_le_add (mul_le_mul_of_nonneg_left hmPow hK.le)
            (mul_le_mul_of_nonneg_left hDPow hC.le)
        _ = (K * κ + C) * (N : ℝ) ^ α := by ring
        _ = K * (N : ℝ) ^ α := by rw [hbal]

private theorem power_le_exp_loglog (X : ℝ) (hX : 3 ≤ X) :
    X ^ ((49 : ℝ) / 100) ≤ Real.sqrt X *
      Real.exp (-(1 / 100 : ℝ) * Real.sqrt (Real.log X * Real.log (Real.log X))) := by
  have hXp : 0 < X := by linarith
  have hy1 : 1 < Real.log X :=
    (Real.lt_log_iff_exp_lt hXp).mpr (Real.exp_one_lt_three.trans_le hX)
  have hyp : 0 < Real.log X := by linarith
  have hsqrt : Real.sqrt (Real.log X * Real.log (Real.log X)) ≤ Real.log X := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨hyp.le, ?_⟩
    have hm := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hyp) hyp.le
    nlinarith
  calc
    X ^ ((49 : ℝ) / 100) =
        Real.exp (Real.log X * ((49 : ℝ) / 100)) := Real.rpow_def_of_pos hXp _
    _ ≤ Real.exp (Real.log X * (1 / 2 : ℝ) +
        (-(1 / 100 : ℝ) * Real.sqrt (Real.log X * Real.log (Real.log X)))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hsqrt]
    _ = Real.sqrt X * Real.exp (-(1 / 100 : ℝ) * Real.sqrt (Real.log X * Real.log (Real.log X))) := by
      rw [Real.exp_add, ← Real.rpow_def_of_pos hXp, ← Real.sqrt_eq_rpow]

open scoped Classical in
private theorem deviation_cover {γ : ℝ} (hγ : γ < 1 / 2) (N : ℕ) :
    ((Finset.Icc 4 N).filter (fun n : ℕ => Even n ∧
      |Rprime n - (n : ℝ) * S n| > (n : ℝ) * Real.exp (-(Real.log (n : ℝ)) ^ γ))) ⊆
      signedPrefix 1 N ∪ signedPrefix (-1) N := by
  intro n hn
  obtain ⟨hnI, heven, hdev⟩ := Finset.mem_filter.mp hn
  have hn4 : 4 ≤ n := (Finset.mem_Icc.mp hnI).1
  have hn4R : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hlog : 1 ≤ Real.log (n : ℝ) :=
    (Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < n)).mpr
      (Real.exp_one_lt_three.le.trans (by linarith))
  have hp : Real.log (n : ℝ) ^ γ ≤ Real.sqrt (Real.log (n : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hlog hγ.le
  have hweak : (n : ℝ) * endpoint n < |Rprime n - (n : ℝ) * S n| :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hp))
      (Nat.cast_nonneg n)).trans_lt hdev
  apply Finset.mem_union.mpr
  by_cases hs : 0 ≤ Rprime n - (n : ℝ) * S n
  · rw [abs_of_nonneg hs] at hweak
    exact Or.inl (Finset.mem_filter.mpr
      ⟨hnI, heven, by simpa only [one_mul] using hweak⟩)
  · rw [abs_of_neg (lt_of_not_ge hs)] at hweak
    exact Or.inr (Finset.mem_filter.mpr
      ⟨hnI, heven, by simpa only [neg_one_mul] using hweak⟩)

open scoped Classical in
theorem global_of_signed
    (hpos : ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 3 ≤ D →
      ((deviationSet 1 D).card : ℝ) ≤ C * (D : ℝ) ^ ((49 : ℝ) / 100))
    (hneg : ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 3 ≤ D →
      ((deviationSet (-1) D).card : ℝ) ≤ C * (D : ℝ) ^ ((49 : ℝ) / 100)) :
    ∀ γ : ℝ, 0 < γ → γ < 1/2 → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ X : ℝ, 4 ≤ X →
      ((Finset.Icc 4 (Nat.floor X)).filter (fun n : ℕ => Even n ∧
        |Rprime n - (n : ℝ) * S n| > (n : ℝ) * Real.exp (-(Real.log (n : ℝ)) ^ γ))).card ≤
        C * Real.sqrt X * Real.exp (-c * Real.sqrt (Real.log X * Real.log (Real.log X))) := by
  obtain ⟨Cpos, hCpos, hdpos⟩ := hpos
  obtain ⟨Cneg, hCneg, hdneg⟩ := hneg
  obtain ⟨Kpos, hKpos, hgpos⟩ := global_of_dyadic 1 Cpos hCpos hdpos
  obtain ⟨Kneg, hKneg, hgneg⟩ := global_of_dyadic (-1) Cneg hCneg hdneg
  intro γ _ hγ
  refine ⟨1 / 100, Kpos + Kneg, by norm_num, add_pos hKpos hKneg, ?_⟩
  intro X hX
  have hcard := (Finset.card_le_card (deviation_cover hγ (Nat.floor X))).trans
    (Finset.card_union_le _ _)
  have hc := (Nat.cast_le (α := ℝ)).mpr hcard
  rw [Nat.cast_add] at hc
  have hpair := hc.trans (add_le_add (hgpos _) (hgneg _))
  rw [← add_mul] at hpair
  have hfloor : (Nat.floor X : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hp : (Nat.floor X : ℝ) ^ ((49 : ℝ) / 100) ≤ X ^ ((49 : ℝ) / 100) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hfloor (by norm_num)
  have hbound := hp.trans (power_le_exp_loglog X (by linarith))
  exact (hpair.trans (mul_le_mul_of_nonneg_left hbound (add_pos hKpos hKneg).le)).trans_eq
    (mul_assoc _ _ _).symm

end Goldbach.GlobalDeviation
