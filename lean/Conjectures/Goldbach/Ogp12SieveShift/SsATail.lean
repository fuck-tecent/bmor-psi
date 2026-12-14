import Conjectures.Goldbach.Ogp12SieveShift.SsAMean

-- Portions adapted from Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.BorelCaratheodoryPerron.
namespace Conjectures.Goldbach.Ogp12SieveShift_aux
open scoped BigOperators Classical Topology
open Complex MeasureTheory Metric Set
noncomputable section


def perronCosts (n : ℕ) : ℝ := 4 * Real.log (n : ℝ) / (n:ℝ)^2

lemma perronCosts_summable : Summable perronCosts := by
  have hS32 : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    summable_rpow_neg_succ (by norm_num)
  apply (summable_nat_add_iff 1).mp
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hS32.mul_left 8)
  · unfold perronCosts
    have : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.succ_pos n)
    positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  -- log (n + 1) ≤ 2 * (n + 1)^(1/2)
  have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn1 (1 / 2))
    have h2 : Real.log (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) = (1 / 2) * Real.log ((n : ℝ) + 1) :=
      Real.log_rpow hn1 (1 / 2)
    push_cast; linarith
  have hpow_eq : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 2 = ((n : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast ((n : ℝ) + 1) 2, ← Real.rpow_sub hn1]; norm_num
  unfold perronCosts
  calc
    _ ≤ 4 * (2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ)) / ((n : ℝ) + 1) ^ 2 := by
      rw [Nat.cast_add, Nat.cast_one] at hlog_le ⊢
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = 8 * (((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) ^ 2) := by ring
    _ = _ := by rw [hpow_eq]

lemma perron_denom {X n : ℕ} (hx : 2 ≤ X) (hn : 1 ≤ n) :
    let x := (X : ℝ) + 1/2
    x^2 ≤ Real.pi * (4 * x^3) * |Real.log (x / (n : ℝ))| := by
  intro x
  have hx2 : (2 : ℝ) ≤ X := by exact_mod_cast hx
  have h1 : 1 ≤ x := by dsimp [x]; linarith
  have hp : 0 < x := by linarith
  have hq : 0 < (n : ℝ) := by exact_mod_cast hn
  have hlog : 1 / (4 * x) ≤ |Real.log (x / (n:ℝ))| := by
    by_cases hle : n ≤ X
    · have hn' : (n : ℝ) ≤ X := by exact_mod_cast hle
      refine le_trans ?_ ((Real.one_sub_inv_le_log_of_pos (div_pos hp hq)).trans (le_abs_self _))
      rw [inv_div]
      field_simp
      dsimp [x]
      linarith
    · have hn' : (X : ℝ) + 1 ≤ n := by exact_mod_cast (Nat.lt_of_not_le hle)
      refine le_trans ?_ (neg_le_abs _)
      rw [← Real.log_inv, inv_div]
      have hsmall : x + 1 / 2 ≤ n := by dsimp [x]; linarith
      refine le_trans ?_ (Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right hsmall hp.le))
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
      rw [inv_div]
      field_simp
      linarith
  calc
    _ = 1 * (4 * x^3) * (1 / (4 * x)) := by field_simp
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) (by positivity))
      hlog (by positivity) (by positivity)

theorem perronMean_tail {D : ℂ → ℂ} {a : ℕ → ℂ} {X : ℕ}
    (hx : 2 ≤ X)
    (hdCoeff_bd : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ 4 * Real.log (n : ℝ))
    (hSeries : ∀ s : ℂ, 1 < s.re → LSeriesSummable a s ∧ D s = LSeries a s) :
    let X0 := (X : ℝ) + 1 / 2
    ‖perronMean D X0 (4 * X0^3) - ∑ n ∈ Finset.Icc 1 X, a n‖ ≤ ∑' n, perronCosts n := by
  intro X0
  let σ0 : ℝ := 2
  let T := 4 * X0^3
  have hX0_pos : 0 < X0 := by dsimp [X0]; positivity
  have hT_pos : 0 < T := by dsimp [T]; positivity
  let I_main := perronMean D X0 T
  have hhasSum_I := perronMean_hasSum (T := T) hX0_pos hdCoeff_bd hSeries
  let errTerm : ℕ → ℂ := fun n =>
    if n = 0 then 0
    else if n ≤ X then a n * (perronIntegral (X0 / (n : ℝ)) σ0 T - 1)
    else a n * perronIntegral (X0 / (n : ℝ)) σ0 T
  have hhasSum_err : HasSum errTerm (I_main - ∑ n ∈ Finset.Icc 1 X, a n) := by
    have hfin : HasSum (fun n : ℕ => if n ∈ Finset.Icc 1 X then a n else 0)
        (∑ n ∈ Finset.Icc 1 X, a n) := by
      have h : HasSum (fun n : ℕ => if n ∈ Finset.Icc 1 X then a n else 0)
          (∑ n ∈ Finset.Icc 1 X, if n ∈ Finset.Icc 1 X then a n else 0) :=
        hasSum_sum_of_ne_finset_zero (s := Finset.Icc 1 X) (fun n hn => by simp [hn])
      have hsum_eq : (∑ n ∈ Finset.Icc 1 X, if n ∈ Finset.Icc 1 X then a n else 0) =
          ∑ n ∈ Finset.Icc 1 X, a n :=
        Finset.sum_congr rfl fun n hn => by simp [hn]
      rwa [hsum_eq] at h
    refine (hhasSum_I.sub hfin).congr_fun fun n => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [errTerm]
    · by_cases hle : n ≤ X
      · have hmem : n ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, hle⟩
        simp only [errTerm, hn0, hle, hmem, ↓reduceIte]; ring
      · have hnot : n ∉ Finset.Icc 1 X := fun h => hle (Finset.mem_Icc.mp h).2
        simp only [errTerm, σ0, hn0, hle, hnot, ↓reduceIte, sub_zero]
  -- Pointwise norm bound on errTerm n for every n ≥ 1!
  have herr_pt : ∀ n : ℕ, 1 ≤ n →
      ‖errTerm n‖ ≤ 4 * Real.log (n : ℝ) * (X0 / (n : ℝ)) ^ 2 / (Real.pi * T * |Real.log (X0 / (n : ℝ))|) := by
    intro n hn
    have hn0 : n ≠ 0 := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hy_pos : 0 < X0 / (n : ℝ) := div_pos hX0_pos hn_pos
    by_cases hle : n ≤ X
    · have hy1 : 1 < X0 / (n : ℝ) := by
        rw [one_lt_div hn_pos]; dsimp [X0]
        have : (n : ℝ) ≤ (X : ℝ) := by exact_mod_cast hle
        linarith
      have hlog_pos : 0 < Real.log (X0 / (n : ℝ)) := Real.log_pos hy1
      simp only [errTerm, hn0, hle, ↓reduceIte, norm_mul]
      have h1 := hdCoeff_bd n hn
      have h2 := norm_perronIntegral_gt_one hy1 (show (0 : ℝ) < σ0 by dsimp [σ0]; norm_num) hT_pos
      have hpow2 : (X0 / (n : ℝ)) ^ σ0 = (X0 / (n : ℝ)) ^ 2 := Real.rpow_two _
      rw [hpow2] at h2
      rw [abs_of_pos hlog_pos]
      calc _ ≤ (4 * Real.log (n : ℝ)) * ((X0 / (n : ℝ)) ^ 2 / (Real.pi * T * Real.log (X0 / (n : ℝ)))) :=
            mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn)))
        _ = _ := by ring
    · have hy1 : X0 / (n : ℝ) < 1 := by
        rw [div_lt_one hn_pos]; dsimp [X0]
        have : (X : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show X + 1 ≤ n by omega)
        linarith
      simp only [errTerm, hn0, hle, ↓reduceIte, norm_mul]
      have h1 := hdCoeff_bd n hn
      have h2 := norm_perronIntegral_lt_one hy_pos hy1 (show (0 : ℝ) < σ0 by dsimp [σ0]; norm_num) hT_pos
      have hpow2 : (X0 / (n : ℝ)) ^ σ0 = (X0 / (n : ℝ)) ^ 2 := Real.rpow_two _
      rw [hpow2] at h2
      calc _ ≤ (4 * Real.log (n : ℝ)) * ((X0 / (n : ℝ)) ^ 2 / (Real.pi * T * |Real.log (X0 / (n : ℝ))|)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast hn)))
        _ = _ := by ring

  rw [← hhasSum_err.tsum_eq]
  refine le_trans (norm_tsum_le_tsum_norm hhasSum_err.summable.norm)
    (hhasSum_err.summable.norm.tsum_le_tsum (fun n => ?_) perronCosts_summable)
  by_cases hn : n = 0
  · simp [hn, errTerm, perronCosts]
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn1)
  calc
    _ ≤ _ := herr_pt n hn1
    _ ≤ 4 * Real.log (n : ℝ) * (X0 / (n : ℝ))^2 / X0^2 :=
      div_le_div₀ (by positivity) le_rfl (by positivity) (perron_denom hx hn1)
    _ = perronCosts n := by
      unfold perronCosts
      have hnp : 0 < (n : ℝ) := by exact_mod_cast hn1
      field_simp

end
end Conjectures.Goldbach.Ogp12SieveShift_aux
