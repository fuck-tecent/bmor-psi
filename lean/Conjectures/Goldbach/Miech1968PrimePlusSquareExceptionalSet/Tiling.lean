import Conjectures.Goldbach.Miech1968PrimePlusSquareExceptionalSet.CircleMethod
import Mathlib

namespace Conjectures.Goldbach.Miech1968

open scoped BigOperators Classical
open Finset

noncomputable section

private def badPrimeSquare (n : ℕ) : Prop :=
  ¬∃ p m : ℕ, Nat.Prime p ∧ p + m ^ 2 = n

private lemma block_dyadic_step {A C_blk : ℝ} {N_blk : ℕ}
    (hA : 0 < A) (hC_blk : 0 < C_blk)
    (hblk : ∀ X : ℕ, N_blk ≤ X →
      (((Finset.Icc (X / 2 + 1) (11 * X / 20)).filter badPrimeSquare).card : ℝ) ≤
        C_blk * (X : ℝ) / (Real.log (X : ℝ)) ^ A)
    {Y : ℕ} (hY : max 1000 N_blk ≤ Y) :
    (((Finset.Ioc (20 * Y / 21) Y).filter badPrimeSquare).card : ℝ) ≤
      2 * C_blk * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A := by
  let X : ℕ := 20 * Y / 11 + 2
  have hY1000 : 1000 ≤ Y := (le_max_left _ _).trans hY
  have hY_blk : N_blk ≤ Y := (le_max_right _ _).trans hY
  have hX_ge_Y : Y ≤ X := by dsimp only [X]; omega
  have hX_le_2Y : X ≤ 2 * Y := by dsimp only [X]; omega
  have hX_blk : N_blk ≤ X := hY_blk.trans hX_ge_Y
  have hsub : (Finset.Ioc (20 * Y / 21) Y).filter badPrimeSquare ⊆
      (Finset.Icc (X / 2 + 1) (11 * X / 20)).filter badPrimeSquare := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, hn.2⟩
    · dsimp only [X]; omega
    · dsimp only [X]; omega
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hlog_le : Real.log (Y : ℝ) ≤ Real.log (X : ℝ) :=
    Real.log_le_log hY_pos (by exact_mod_cast hX_ge_Y)
  have hpow_le : (Real.log (Y : ℝ)) ^ A ≤ (Real.log (X : ℝ)) ^ A :=
    Real.rpow_le_rpow hlogY_pos.le hlog_le hA.le
  have hcard : (((Finset.Ioc (20 * Y / 21) Y).filter badPrimeSquare).card : ℝ) ≤
      (((Finset.Icc (X / 2 + 1) (11 * X / 20)).filter badPrimeSquare).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  calc (((Finset.Ioc (20 * Y / 21) Y).filter badPrimeSquare).card : ℝ)
      ≤ C_blk * (X : ℝ) / (Real.log (X : ℝ)) ^ A := hcard.trans (hblk X hX_blk)
    _ ≤ C_blk * (2 * (Y : ℝ)) / (Real.log (Y : ℝ)) ^ A := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hX_le_2Y) hC_blk.le)
          (Real.rpow_pos_of_pos hlogY_pos A) hpow_le
    _ = 2 * C_blk * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A := by ring

theorem miech_main
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    (letI := Classical.propDecidable;
    ∀ A : ℝ, 0 < A →
      ∃ C : ℝ, 0 < C ∧
        ∀ N : ℕ, 3 ≤ N →
          (((Finset.Icc 1 N).filter (fun n : ℕ =>
            ¬∃ p m : ℕ, Nat.Prime p ∧ p + m ^ 2 = n)).card : ℝ) ≤
            C * (N : ℝ) / ((Real.log (N : ℝ)) ^ A)) := by
  intro A hA
  obtain ⟨C_blk, N_blk, hC_blk, _, hblk_raw⟩ := block_exceptional_count hGRH A hA
  have hblk : ∀ X : ℕ, N_blk ≤ X →
      (((Finset.Icc (X / 2 + 1) (11 * X / 20)).filter badPrimeSquare).card : ℝ) ≤
        C_blk * (X : ℝ) / (Real.log (X : ℝ)) ^ A := fun X hX => by
    have heq : (Finset.Icc (X / 2 + 1) (11 * X / 20)).filter badPrimeSquare =
        (Finset.Icc (X / 2 + 1) (11 * X / 20)).filter (fun n => ¬∃ p m : ℕ, Nat.Prime p ∧ p + m ^ 2 = n) := by
      ext n; simp [badPrimeSquare]
    rw [heq]
    exact hblk_raw X hX
  obtain ⟨C_lg, hC_lg, hlg⟩ := rpow_log_le_rpow_mul A (1 / 4 : ℝ) hA (by norm_num)
  let Y₀ : ℕ := max 1000 N_blk
  let N₁ : ℕ := max (max (Y₀ ^ 2 + 1) (Nat.ceil ((2 * C_lg) ^ 4) + 1)) 16
  let K : ℝ := 21 * (2 : ℝ) ^ (A + 1) * C_blk
  have hK_pos : 0 < K := by positivity
  let C_small : ℝ := (N₁ : ℝ) * (Real.log (N₁ : ℝ)) ^ A
  have hN1_ge16 : 16 ≤ N₁ := le_max_right _ _
  have hC_small_pos : 0 < C_small := by
    have h1 : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (show 0 < N₁ by omega)
    have h2 : 0 < Real.log (N₁ : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N₁ by omega))
    exact mul_pos h1 (Real.rpow_pos_of_pos h2 A)
  refine ⟨max (1 + K) C_small, by positivity, fun N hN => ?_⟩
  change (((Finset.Icc 1 N).filter badPrimeSquare).card : ℝ) ≤ _
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  by_cases hbig : N₁ ≤ N
  · have hN_ge_Y0sq : Y₀ ^ 2 + 1 ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hbig
    have hN_ge_Clg : Nat.ceil ((2 * C_lg) ^ 4) + 1 ≤ N :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hbig
    let L : ℕ := Nat.floor ((N : ℝ) / (Real.log (N : ℝ)) ^ A)
    have hL_le : (L : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ A := Nat.floor_le (by positivity)
    have hL_ge_sqrt : Real.sqrt (N : ℝ) ≤ (L : ℝ) := by
      have h1 : (Real.log (N : ℝ)) ^ A ≤ C_lg * (N : ℝ) ^ (1 / 4 : ℝ) :=
        hlg (N : ℝ) (by exact_mod_cast (show 2 ≤ N by omega))
      have h2 : 2 * C_lg ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have hceil : (2 * C_lg) ^ 4 ≤ (N : ℝ) := by
          have ha : (Nat.ceil ((2 * C_lg) ^ 4) : ℝ) ≤ (N : ℝ) := by
            have : Nat.ceil ((2 * C_lg) ^ 4) ≤ N := by omega
            exact_mod_cast this
          exact (Nat.le_ceil _).trans ha
        have hr := Real.rpow_le_rpow (by positivity) hceil (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hr
        norm_num at hr
        exact hr
      have hlog_le_half_sqrt : (Real.log (N : ℝ)) ^ A ≤ Real.sqrt (N : ℝ) / 2 := by
        have hsq : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (N : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]; norm_num
        have h3 : 2 * C_lg * (N : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
          rw [← hsq]
          exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hNpos.le _)
        linarith
      have hdiv_ge : 2 * Real.sqrt (N : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogN_pos A)]
        calc 2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ A
            ≤ 2 * Real.sqrt (N : ℝ) * (Real.sqrt (N : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hlog_le_half_sqrt (by positivity)
          _ = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by ring
          _ = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      have hsqrt_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ N by omega))
      linarith [Nat.lt_floor_add_one ((N : ℝ) / (Real.log (N : ℝ)) ^ A)]
    have hL_ge_Y0 : Y₀ ≤ L := by
      have hY0_le : (Y₀ : ℝ) ≤ Real.sqrt (N : ℝ) := by
        have hsq : (Y₀ : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast (show Y₀ ^ 2 ≤ N by omega)
        rw [← Real.sqrt_sq (Nat.cast_nonneg Y₀)]
        exact Real.sqrt_le_sqrt hsq
      exact_mod_cast hY0_le.trans hL_ge_sqrt
    -- Strong induction for Ioc L Y when Y <= N
    have htail : ∀ Y : ℕ, Y ≤ N →
        (((Finset.Ioc L Y).filter badPrimeSquare).card : ℝ) ≤ K * (Y : ℝ) / (Real.log (N : ℝ)) ^ A := by
      intro Y
      induction Y using Nat.strong_induction_on with
      | ind Y ih =>
        intro hYN
        by_cases hYL : Y ≤ L
        · have hempty : Finset.Ioc L Y = ∅ := Finset.Ioc_eq_empty (by omega)
          rw [hempty]; simp; positivity
        · have hY_gt_L : L < Y := by omega
          have hY_ge_Y0 : Y₀ ≤ Y := hL_ge_Y0.trans hY_gt_L.le
          have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
          have hlogY_ge : Real.log (N : ℝ) / 2 ≤ Real.log (Y : ℝ) := by
            have hsqrt_le_Y : Real.sqrt (N : ℝ) ≤ (Y : ℝ) := hL_ge_sqrt.trans (by exact_mod_cast hY_gt_L.le)
            have h := Real.log_le_log (Real.sqrt_pos.mpr hNpos) hsqrt_le_Y
            rwa [Real.log_sqrt hNpos.le] at h
          have hpowY_ge : (Real.log (N : ℝ)) ^ A / (2 : ℝ) ^ A ≤ (Real.log (Y : ℝ)) ^ A := by
            rw [← Real.div_rpow hlogN_pos.le (by norm_num)]
            exact Real.rpow_le_rpow (by positivity) hlogY_ge hA.le
          let Y' : ℕ := 20 * Y / 21
          have hY'_lt : Y' < Y := by dsimp only [Y']; omega
          have hY'_le_N : Y' ≤ N := hY'_lt.le.trans hYN
          have hsplit : (Finset.Ioc L Y).filter badPrimeSquare ⊆
              (Finset.Ioc L Y').filter badPrimeSquare ∪ (Finset.Ioc Y' Y).filter badPrimeSquare := by
            intro n hn
            rw [Finset.mem_filter, Finset.mem_Ioc] at hn
            by_cases hle : n ≤ Y'
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hn.1.1, hle⟩, hn.2⟩)
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hn.1.2⟩, hn.2⟩)
          have hcard_split : (((Finset.Ioc L Y).filter badPrimeSquare).card : ℝ) ≤
              (((Finset.Ioc L Y').filter badPrimeSquare).card : ℝ) +
              (((Finset.Ioc Y' Y).filter badPrimeSquare).card : ℝ) := by
            have h1 := (Finset.card_le_card hsplit).trans (Finset.card_union_le _ _)
            exact_mod_cast h1
          have hih := ih Y' hY'_lt hY'_le_N
          have hstep := block_dyadic_step hA hC_blk hblk hY_ge_Y0
          have hstep_N : 2 * C_blk * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A ≤
              (2 : ℝ) ^ (A + 1) * C_blk * (Y : ℝ) / (Real.log (N : ℝ)) ^ A := by
            have h1 : 2 * C_blk * (Y : ℝ) / (Real.log (Y : ℝ)) ^ A ≤
                2 * C_blk * (Y : ℝ) / ((Real.log (N : ℝ)) ^ A / (2 : ℝ) ^ A) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hpowY_ge
            refine h1.trans_eq ?_
            rw [div_div_eq_mul_div, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
            ring
          have hY'_real : (Y' : ℝ) ≤ (20 / 21 : ℝ) * (Y : ℝ) := by
            have hnat : 21 * Y' ≤ 20 * Y := by dsimp only [Y']; omega
            have hreal : (21 : ℝ) * (Y' : ℝ) ≤ 20 * (Y : ℝ) := by exact_mod_cast hnat
            linarith
          have hih' : K * (Y' : ℝ) / (Real.log (N : ℝ)) ^ A ≤ (20 / 21 : ℝ) * (K * (Y : ℝ) / (Real.log (N : ℝ)) ^ A) := by
            have h1 : K * (Y' : ℝ) / (Real.log (N : ℝ)) ^ A ≤
                K * ((20 / 21 : ℝ) * (Y : ℝ)) / (Real.log (N : ℝ)) ^ A :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY'_real hK_pos.le) (by positivity)
            exact h1.trans_eq (by ring)
          have hstep_K : (2 : ℝ) ^ (A + 1) * C_blk * (Y : ℝ) / (Real.log (N : ℝ)) ^ A =
              (1 / 21 : ℝ) * (K * (Y : ℝ) / (Real.log (N : ℝ)) ^ A) := by
            dsimp only [K]; ring
          linarith
    -- Combine Icc 1 L and Ioc L N
    have hsplitN : (Finset.Icc 1 N).filter badPrimeSquare ⊆
        Finset.Icc 1 L ∪ (Finset.Ioc L N).filter badPrimeSquare := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      by_cases hle : n ≤ L
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨hn.1.1, hle⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hn.1.2⟩, hn.2⟩)
    have hcardN : (((Finset.Icc 1 N).filter badPrimeSquare).card : ℝ) ≤
        (L : ℝ) + (((Finset.Ioc L N).filter badPrimeSquare).card : ℝ) := by
      have h1 := (Finset.card_le_card hsplitN).trans (Finset.card_union_le _ _)
      have hcardL : (Finset.Icc 1 L).card = L := by simp
      rw [hcardL] at h1
      exact_mod_cast h1
    have htN := htail N le_rfl
    have hsum : (L : ℝ) + K * (N : ℝ) / (Real.log (N : ℝ)) ^ A ≤
        (1 + K) * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
      have : (1 + K) * (N : ℝ) / (Real.log (N : ℝ)) ^ A =
          (N : ℝ) / (Real.log (N : ℝ)) ^ A + K * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by ring
      linarith
    calc (((Finset.Icc 1 N).filter badPrimeSquare).card : ℝ)
        ≤ (1 + K) * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by linarith
      _ ≤ max (1 + K) C_small * (N : ℝ) / (Real.log (N : ℝ)) ^ A :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hNpos.le) (by positivity)
  · have hlt : N < N₁ := Nat.lt_of_not_le hbig
    have hcard_le : (((Finset.Icc 1 N).filter badPrimeSquare).card : ℝ) ≤ (N : ℝ) := by
      have h1 : ((Finset.Icc 1 N).filter badPrimeSquare).card ≤ (Finset.Icc 1 N).card :=
        Finset.card_filter_le _ _
      rw [Nat.card_Icc] at h1
      have h2 : ((Finset.Icc 1 N).filter badPrimeSquare).card ≤ N := by omega
      exact_mod_cast h2
    have hlog_le : (Real.log (N : ℝ)) ^ A ≤ (Real.log (N₁ : ℝ)) ^ A :=
      Real.rpow_le_rpow hlogN_pos.le (Real.log_le_log hNpos (by exact_mod_cast hlt.le)) hA.le
    have hN1_ge1 : (1 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast (show 1 ≤ N₁ by omega)
    have htriv : (N : ℝ) ≤ C_small * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogN_pos A)]
      dsimp only [C_small]
      calc (N : ℝ) * (Real.log (N : ℝ)) ^ A
          ≤ (N : ℝ) * (Real.log (N₁ : ℝ)) ^ A := mul_le_mul_of_nonneg_left hlog_le hNpos.le
        _ ≤ (N₁ : ℝ) * ((N : ℝ) * (Real.log (N₁ : ℝ)) ^ A) :=
            le_mul_of_one_le_left (by positivity) hN1_ge1
        _ = (N₁ : ℝ) * (Real.log (N₁ : ℝ)) ^ A * (N : ℝ) := by ring
    calc (((Finset.Icc 1 N).filter badPrimeSquare).card : ℝ)
        ≤ C_small * (N : ℝ) / (Real.log (N : ℝ)) ^ A := hcard_le.trans htriv
      _ ≤ max (1 + K) C_small * (N : ℝ) / (Real.log (N : ℝ)) ^ A :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hNpos.le) (by positivity)

end

end Conjectures.Goldbach.Miech1968
