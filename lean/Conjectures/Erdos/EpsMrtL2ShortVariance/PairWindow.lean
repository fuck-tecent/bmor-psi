import Conjectures.Erdos.EpsMrtL2ShortVariance.Windows

namespace MrtShortVariance

open Finset MeasureTheory OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical

noncomputable section

private def windowIndicator (H : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (Set.Ico ((n : ℝ) - H) n).indicator (fun _ => 1) x

private theorem windowIndicator_nonneg (H : ℝ) (n : ℕ) (x : ℝ) :
    0 ≤ windowIndicator H n x := Set.indicator_nonneg (fun _ _ => zero_le_one) x

private theorem windowIndicator_measurable (H : ℝ) (n : ℕ) :
    Measurable (windowIndicator H n) := measurable_const.indicator measurableSet_Ico

private theorem windowIndicator_integrable (H : ℝ) (n : ℕ) :
    Integrable (windowIndicator H n) := by
  unfold windowIndicator
  apply (integrable_indicator_iff measurableSet_Ico).mpr
  exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

private theorem windowPair_interval_bound {H a b : ℝ} (hH : 0 ≤ H) (hab : a ≤ b) (m n : ℕ) :
    (∫ x in a..b, windowIndicator H m x * windowIndicator H n x) ≤
      if |(m : ℝ) - n| ≤ H then H else 0 := by
  let I := Set.Ico ((m : ℝ) - H) m ∩ Set.Ico ((n : ℝ) - H) n
  have he : (fun x => windowIndicator H m x * windowIndicator H n x) =
      I.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hm : x ∈ Set.Ico ((m : ℝ) - H) m <;>
      by_cases hn : x ∈ Set.Ico ((n : ℝ) - H) n <;>
      simp [I, windowIndicator, Set.indicator, hm, hn]
  by_cases hm : |(m : ℝ) - n| ≤ H
  · rw [ite_eq_left hm, intervalIntegral.integral_of_le hab, he]
    calc
      _ ≤ ∫ x in Set.Ioc a b, windowIndicator H m x :=
        setIntegral_mono_of_nonneg (fun x _ => Set.indicator_nonneg (fun _ _ => zero_le_one) x)
          (fun x _ => Set.indicator_le_indicator_of_subset Set.inter_subset_left (fun _ => zero_le_one) x)
          (windowIndicator_integrable H m).integrableOn
      _ ≤ ∫ x : ℝ, windowIndicator H m x := integral_mono_measure
        Measure.restrict_le_self (Filter.Eventually.of_forall (windowIndicator_nonneg H m))
        (windowIndicator_integrable H m)
      _ = _ := by
        unfold windowIndicator
        rw [integral_indicator measurableSet_Ico, integral_const]
        simp [hH]
  · rw [ite_eq_right hm, he]
    have hIempty : I = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, hy⟩
      exact hm (abs_le.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩)
    rw [hIempty]
    simp

theorem shortMean_supported_pair_bound (f : ℕ → ℂ) (hf : OneBounded f)
    (S : Finset ℕ) {a b H : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hH : 0 < H)
    (hcover : ∀ x ∈ Set.Icc a b, ∀ n ∈ Ioc ⌊x⌋₊ ⌊x + H⌋₊, f n ≠ 0 → n ∈ S) :
    (∫ x in a..b, ‖shortMean f x H‖ ^ 2) ≤
      (1 / H) * ∑ m ∈ S, ∑ n ∈ S, if |(m : ℝ) - n| ≤ H then 1 else 0 := by
  let V := fun x => ∑ n ∈ S, windowIndicator H n x
  have hV (x : ℝ) : 0 ≤ V x := sum_nonneg (fun n _ => windowIndicator_nonneg H n x)
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc a b) : ‖shortMean f x H‖ ^ 2 ≤ (V x / H) ^ 2 := by
    have hx0 := ha.trans hx.1
    let U := Ioc ⌊x⌋₊ ⌊x + H⌋₊
    have hmem (n : ℕ) : n ∈ U ↔ x ∈ Set.Ico ((n : ℝ) - H) n := by
      rw [← Nat.cast_mem_Ioc_iff hx0]
      change (x < (n : ℝ) ∧ (n : ℝ) ≤ x + H) ↔ (n : ℝ) - H ≤ x ∧ x < (n : ℝ)
      exact ⟨fun h => ⟨by linarith [h.2], h.1⟩, fun h => ⟨h.2, by linarith [h.1]⟩⟩
    have hsum : (∑ n ∈ U, ‖f n‖) ≤ V x := by
      calc
        _ = ∑ n ∈ U ∩ S, ‖f n‖ := by
          symm
          apply sum_subset inter_subset_left
          intro n hn hnot
          have hns : n ∉ S := fun hh => hnot (mem_inter.mpr ⟨hn, hh⟩)
          have hn0 : f n = 0 := by
            by_contra hne
            exact hns (hcover x hx n hn hne)
          simp [hn0]
        _ ≤ ∑ n ∈ U ∩ S, windowIndicator H n x := by
          apply sum_le_sum
          intro n hn
          have hnU := (mem_inter.mp hn).1
          rw [windowIndicator, Set.indicator_of_mem ((hmem n).mp hnU)]
          exact hf n (Nat.zero_le _ |>.trans_lt (mem_Ioc.mp hnU).1)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right
          (fun n _ _ => windowIndicator_nonneg H n x)
    unfold shortMean
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / H), one_div_mul_eq_div]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right ((norm_sum_le _ _).trans hsum) hH.le) 2
  have hi := intervalIntegrable_residual_sq f hf 0 0 hH ha (ha.trans hab)
  have hfi : IntervalIntegrable (fun x => ‖shortMean f x H‖ ^ 2) volume a b := by
    simpa only [residual, mul_zero, sub_zero] using hi
  have hij (m n : ℕ) : Integrable (fun x => windowIndicator H m x * windowIndicator H n x) := by
    apply (windowIndicator_integrable H m).mono'
      (((windowIndicator_measurable H m).mul (windowIndicator_measurable H n)).aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun x => by
      change ‖windowIndicator H m x * windowIndicator H n x‖ ≤ windowIndicator H m x
      rw [Real.norm_of_nonneg (mul_nonneg (windowIndicator_nonneg H m x)
        (windowIndicator_nonneg H n x))]
      exact mul_le_of_le_one_right (windowIndicator_nonneg H m x) (by
        unfold windowIndicator Set.indicator
        split_ifs <;> norm_num))
  have hidentity (x : ℝ) : (V x / H) ^ 2 =
      (1 / H ^ 2) * ∑ m ∈ S, ∑ n ∈ S, windowIndicator H m x * windowIndicator H n x := by
    rw [div_pow, sq (V x), ← one_div_mul_eq_div]
    congr 1
    exact Finset.sum_mul_sum S S _ _
  have hsumint : ∫ x in a..b, (V x / H) ^ 2 =
      (1 / H ^ 2) * ∑ m ∈ S, ∑ n ∈ S, ∫ x in a..b,
        windowIndicator H m x * windowIndicator H n x := by
    simp_rw [hidentity]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun m _ =>
        (integrable_finsetSum S (fun n _ => hij m n)).intervalIntegrable)]
    simp_rw [intervalIntegral.integral_finsetSum (fun n _ => (hij _ n).intervalIntegrable)]
  have hall : IntervalIntegrable (fun x => (V x / H) ^ 2) volume a b := by
    simp_rw [hidentity]
    exact ((integrable_finsetSum S (fun m _ =>
      integrable_finsetSum S (fun n _ => hij m n))).const_mul _).intervalIntegrable
  apply (intervalIntegral.integral_mono_on hab hfi hall hpoint).trans
  rw [hsumint]
  calc
    _ ≤ (1 / H ^ 2) * ∑ m ∈ S, ∑ n ∈ S, if |(m : ℝ) - n| ≤ H then H else 0 :=
      mul_le_mul_of_nonneg_left (sum_le_sum (fun m _ => sum_le_sum (fun n _ =>
        windowPair_interval_bound hH.le hab m n))) (by positivity)
    _ = _ := by
      simp only [mul_sum]
      apply sum_congr rfl
      intro m _
      apply sum_congr rfl
      intro n _
      split_ifs <;> simp [hH.ne', div_eq_mul_inv, pow_succ, ← mul_assoc]

end

end MrtShortVariance
