import Mathlib

open Finset MeasureTheory

theorem Conjectures.TriangleLogSaving.D02c : (∀ (X : ℝ) (L : ℕ) (F : ℝ → ℝ → ℝ),
  0 < X → X ^ 2 ≤ (2 : ℝ) ^ L → (2 : ℝ) ^ L < 2 * X ^ 2 →
  (∀ Y t, 0 ≤ F Y t) →
  let Ψ : ℝ → ℝ → ℝ := fun Y T =>
    (F Y (2 * T) + F Y T) / T + ∫ t in T..(2 * T), (F Y t + F Y T) / t ^ 2
  let Q : ℝ → ℕ → ℝ := fun Y m =>
    F Y ((2 : ℝ) ^ m) / (2 : ℝ) ^ m +
      ∑ j ∈ Finset.range (L - m), (1 / Real.sqrt 2) ^ j * Ψ Y ((2 : ℝ) ^ (m + j))
  let S : ℝ → ℝ := fun Y =>
    (∑ n ∈ Finset.range (L + 1), F Y ((2 : ℝ) ^ n) / (2 : ℝ) ^ n) +
      ∑ n ∈ Finset.range L, ∫ t in ((2 : ℝ) ^ n)..((2 : ℝ) ^ (n + 1)), F Y t / t ^ 2
  (∑ m ∈ Finset.range L, (Q X m + Q (2 * X) m)) ≤ 17 * (S X + S (2 * X))) := by
  intro X L F _ _ _ hf Ψ Q S
  have one (Y : ℝ) : (∑ m ∈ range L, Q Y m) ≤ 17 * S Y := by
    let A := fun n : ℕ => F Y (2^n) / 2^n
    let I := fun n : ℕ => ∫ t in ((2:ℝ)^n)..((2:ℝ)^(n+1)), F Y t / t^2
    let P := fun n : ℕ => Ψ Y (2^n)
    have ha (n : ℕ) : 0 ≤ A n := div_nonneg (hf _ _) (by positivity)
    have hi (n : ℕ) : 0 ≤ I n := by
      apply intervalIntegral.integral_nonneg (pow_le_pow_right₀ (by norm_num) (by omega))
      exact fun t _ => div_nonneg (hf _ _) (sq_nonneg t)
    have hpsi (T : ℝ) (ht : 0 < T) : Ψ Y T ≤
        2 * (F Y (2*T) / (2*T)) + 2 * (F Y T / T) +
          ∫ t in T..(2*T), F Y t / t^2 := by
      have hle : T ≤ 2*T := by linarith
      have ci : IntervalIntegrable (fun t : ℝ => F Y T / t^2) volume T (2*T) := by
        apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hle]
        apply continuousOn_const.div (continuousOn_id.pow 2)
        intro t h
        exact pow_ne_zero _ (ne_of_gt (ht.trans_le h.1))
      have hb : (∫ t in T..(2*T), F Y T / t^2) ≤ F Y T / T := by
        calc
          _ ≤ ∫ _t in T..(2*T), F Y T / T^2 :=
            intervalIntegral.integral_mono_on hle ci intervalIntegrable_const
              fun t h => div_le_div_of_nonneg_left (hf _ _) (by positivity)
                (pow_le_pow_left₀ ht.le h.1 2)
          _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp; ring
      have hbase : (F Y (2*T) + F Y T) / T =
          2 * (F Y (2*T) / (2*T)) + F Y T / T := by ring
      unfold Ψ
      rw [hbase]
      by_cases h : IntervalIntegrable (fun t => (F Y t + F Y T) / t^2) volume T (2*T)
      · have he := intervalIntegral.integral_sub h ci
        have heq : (fun t : ℝ => (F Y t + F Y T) / t^2 - F Y T / t^2) =
            (fun t => F Y t / t^2) := by funext t; ring
        rw [heq] at he
        linarith
      · rw [intervalIntegral.integral_undef h]
        have hn : 0 ≤ ∫ t in T..(2*T), F Y t / t^2 :=
          intervalIntegral.integral_nonneg hle fun t _ => div_nonneg (hf _ _) (sq_nonneg t)
        linarith [div_nonneg (hf Y T) ht.le]
    have hp (n : ℕ) : 0 ≤ P n := by
      unfold P Ψ
      apply add_nonneg (div_nonneg (add_nonneg (hf _ _) (hf _ _)) (by positivity))
      apply intervalIntegral.integral_nonneg (by linarith [show (0:ℝ) < 2^n by positivity])
      exact fun t _ => div_nonneg (add_nonneg (hf _ _) (hf _ _)) (sq_nonneg t)
    have hpt (n : ℕ) : P n ≤ 2*A (n+1) + 2*A n + I n := by
      unfold A I P
      rw [pow_succ']
      exact hpsi _ (by positivity)
    let r := 1 / Real.sqrt 2
    let G := fun m => ∑ j ∈ range (L-m), r^j * P (m+j)
    have hG (m : ℕ) : 0 ≤ G m := sum_nonneg fun j _ =>
      mul_nonneg (pow_nonneg (by unfold r; positivity) _) (hp _)
    have recG (m : ℕ) (hm : m ∈ range L) : G m = P m + r * G (m+1) := by
      have := mem_range.mp hm
      unfold G
      rw [show L-m = L-(m+1)+1 by omega, sum_range_succ', mul_sum, add_comm]
      simp only [pow_zero, Nat.add_zero, one_mul]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [pow_succ', show m+(i+1) = m+1+i by omega, mul_assoc]
    have hstep : (∑ m ∈ range L, G m) ≤ 4 * ∑ m ∈ range L, P m := by
      have hr : r ≤ 3/4 := by
        unfold r
        apply (div_le_iff₀ (by positivity : 0 < Real.sqrt 2)).mpr
        nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
      have hne := sum_range_sub G L
      have hlast : G L = 0 := by simp [G]
      rw [sum_sub_distrib, hlast] at hne
      have hsum : (∑ m ∈ range L, G m) ≤
          ∑ m ∈ range L, (P m + (3/4) * G (m+1)) := by
        apply sum_le_sum
        intro m hm
        exact (recG m hm).le.trans (add_le_add_right
          (mul_le_mul_of_nonneg_right hr (hG (m+1))) _)
      rw [sum_add_distrib, ← mul_sum] at hsum
      linarith [hG 0]
    have hmain : (∑ m ∈ range L, P m) ≤ 4 * ∑ n ∈ range (L+1), A n + ∑ n ∈ range L, I n := by
      have hsum := sum_le_sum (s := range L) (fun i _ => hpt i)
      simp only [sum_add_distrib, ← mul_sum] at hsum
      linarith [sum_range_succ A L, sum_range_succ' A L, ha 0, ha L]
    change (∑ m ∈ range L, (A m + G m)) ≤
      17 * ((∑ n ∈ range (L+1), A n) + ∑ n ∈ range L, I n)
    rw [sum_add_distrib]
    have hn : 0 ≤ ∑ n ∈ range L, I n := sum_nonneg fun i _ => hi i
    linarith [sum_range_succ A L, ha L]
  rw [sum_add_distrib]
  linarith [one X, one (2*X)]
