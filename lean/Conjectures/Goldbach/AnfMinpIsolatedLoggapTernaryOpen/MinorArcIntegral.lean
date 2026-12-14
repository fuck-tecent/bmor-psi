import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.MinorArcProjection

open MeasureTheory Set Filter
open scoped BigOperators

namespace Goldbach.IsolatedLoggap.MinorArc

theorem continuous_restrictedSum {W : ℕ} (b : ZMod W) (A : Finset ℕ) (c : ℕ → ℂ) :
    Continuous (restrictedSum b A c) := by
  unfold restrictedSum
  apply continuous_finsetSum
  intro n _
  by_cases hn : (n : ZMod W) = b
  · simp only [hn, ite_true, phase]
    fun_prop
  · simp only [hn, ite_false]
    exact continuous_const

theorem measurableSet_majorArcs (W P X : ℕ) : MeasurableSet (majorArcs W P X) := by
  have hset : majorArcs W P X =
      ⋃ r : ℚ, ⋃ _ : r.den ≤ P, {t : ℝ | |t - (r : ℝ)| ≤ (W : ℝ) * P / X} := by
    ext t
    simp [majorArcs]
  rw [hset]
  refine MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ => ?_
  exact measurableSet_le ((continuous_id.sub continuous_const).abs.measurable) measurable_const


theorem residue_energy_le {W : ℕ} (b : ZMod W) (A : Finset ℕ) (X : ℕ)
    (hA : ∀ n ∈ A, n ≤ X) (c : ℕ → ℂ) {C : ℝ} (hc : ∀ n ∈ A, ‖c n‖ ≤ C) :
    ∑ n ∈ A.filter (fun n : ℕ => (n : ZMod W) = b), ‖c n‖ ^ 2 ≤
      ((X / W + 1 : ℕ) : ℝ) * C ^ 2 := by
  let B := A.filter (fun n : ℕ => (n : ZMod W) = b)
  calc
    _ ≤ ∑ _ ∈ B, C ^ 2 := Finset.sum_le_sum fun n hn =>
      pow_le_pow_left₀ (norm_nonneg _) (hc n (Finset.mem_filter.mp hn).1) 2
    _ = (B.card : ℝ) * C ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_residue_le b A X hA)) (sq_nonneg C)



theorem norm_minor_integral_le {a : ℝ} {s : Set ℝ} (hs : MeasurableSet s) (hsI : s ⊆ Icc a (a + 1))
    {f g h : ℝ → ℂ} (hfc : Continuous f) (hgc : Continuous g) (hhc : Continuous h)
    (N : ℕ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ x ∈ s, ‖f x‖ ≤ M) :
    ‖∫ x in s, f x * g x * h x * phase (-(N : ℝ) * x)‖ ≤
      (M / 2) * ((∫ x in a..a + 1, ‖g x‖ ^ 2) + (∫ x in a..a + 1, ‖h x‖ ^ 2)) := by
  let F (x : ℝ) := f x * g x * h x * phase (-(N : ℝ) * x)
  let H (x : ℝ) := (M / 2) * (‖g x‖ ^ 2 + ‖h x‖ ^ 2)
  have hFc : Continuous F := by
    unfold F phase
    fun_prop
  have hgc2 : Continuous (fun x => ‖g x‖ ^ 2) := hgc.norm.pow 2
  have hhc2 : Continuous (fun x => ‖h x‖ ^ 2) := hhc.norm.pow 2
  have hHc : Continuous H := continuous_const.mul (hgc2.add hhc2)
  have hH0 (x : ℝ) : 0 ≤ H x := by dsimp [H]; positivity
  have hFI := hFc.norm.integrableOn_Icc (μ := volume) (a := a) (b := a + 1)
  have hHI := hHc.integrableOn_Icc (μ := volume) (a := a) (b := a + 1)
  have hdom (x : ℝ) (hx : x ∈ s) : ‖F x‖ ≤ H x := by
    dsimp [F, H]
    simp only [norm_mul, norm_phase, mul_one]
    calc
      _ ≤ (M * ‖g x‖) * ‖h x‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hf x hx) (norm_nonneg _))
          (norm_nonneg _)
      _ ≤ _ := by nlinarith only [mul_nonneg hM (sq_nonneg (‖g x‖ - ‖h x‖))]
  change ‖∫ x in s, F x‖ ≤ _
  calc
    _ ≤ ∫ x in s, ‖F x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in s, H x := setIntegral_mono_on (hFI.mono_set hsI) (hHI.mono_set hsI) hs hdom
    _ ≤ ∫ x in Icc a (a + 1), H x :=
      setIntegral_mono_set hHI (ae_of_all _ hH0) (ae_of_all _ hsI)
    _ = _ := by
      simp only [H, integral_const_mul,
        integral_add (hgc2.integrableOn_Icc (μ := volume)) (hhc2.integrableOn_Icc (μ := volume)),
        intervalIntegral.integral_of_le (show a ≤ a + 1 by linarith),
        integral_Icc_eq_integral_Ioc]

end Goldbach.IsolatedLoggap.MinorArc
