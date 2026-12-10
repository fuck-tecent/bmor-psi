import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.BlockFourier

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

/-- Removing the truncation in the autocorrelation costs at most `2 |r| A K`. -/
theorem edge_bound {g k : ℝ → ℂ} (hg : Continuous g) (hk : Continuous k) {a b r A K : ℝ}
    (hab : a ≤ b) (hA : ∀ t ∈ Set.Icc a b, ‖g t‖ ≤ A) (hK : ∀ t ∈ Set.Icc a b, ‖k (t - r)‖ ≤ K)
    (hA0 : 0 ≤ A) (hK0 : 0 ≤ K) :
    ‖(∫ t in a..b, g t * (starRingEnd ℂ) (k (t - r))) -
      ∫ t in a..b, g t * (starRingEnd ℂ) (Set.indicator (Set.Ioc a b) k (t - r))‖ ≤
      2 * |r| * (A * K) := by
  set φ₁ : ℝ → ℂ := fun t => g t * (starRingEnd ℂ) (k (t - r)) with hφ₁
  set S : Set ℝ := (fun t : ℝ => t - r) ⁻¹' Set.Ioc a b with hS
  have hSm : MeasurableSet S := (measurable_id.sub_const r) measurableSet_Ioc
  have hφ₁c : Continuous φ₁ :=
    hg.mul (Complex.continuous_conj.comp (hk.comp (continuous_id.sub continuous_const)))
  have h2 : (fun t => g t * (starRingEnd ℂ) (Set.indicator (Set.Ioc a b) k (t - r))) =
      Set.indicator S φ₁ := by
    funext t
    by_cases ht : t - r ∈ Set.Ioc a b
    · have hts : t ∈ S := ht
      rw [Set.indicator_of_mem hts, Set.indicator_of_mem ht]
    · have hts : t ∉ S := ht
      rw [Set.indicator_of_notMem hts, Set.indicator_of_notMem ht]
      simp
  rw [h2]
  have hI1 : ∀ x y : ℝ, IntervalIntegrable φ₁ volume x y := fun x y =>
    hφ₁c.intervalIntegrable x y
  have hI2 : ∀ x y : ℝ, IntervalIntegrable (Set.indicator S φ₁) volume x y := by
    intro x y
    rw [intervalIntegrable_iff]
    exact (intervalIntegrable_iff.mp (hI1 x y)).indicator hSm
  rw [← intervalIntegral.integral_sub (hI1 a b) (hI2 a b)]
  set h : ℝ → ℂ := fun t => φ₁ t - Set.indicator S φ₁ t with hh
  have hhI : ∀ x y : ℝ, IntervalIntegrable h volume x y := fun x y => (hI1 x y).sub (hI2 x y)
  have hAK : 0 ≤ A * K := mul_nonneg hA0 hK0
  have hhb : ∀ t ∈ Set.Icc a b, ‖h t‖ ≤ A * K := by
    intro t ht
    simp only [hh]
    by_cases hts : t ∈ S
    · rw [Set.indicator_of_mem hts]
      simpa using hAK
    · rw [Set.indicator_of_notMem hts, sub_zero]
      simp only [hφ₁, norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hA t ht) (hK t ht) (norm_nonneg _) hA0
  have hρ : 0 ≤ |r| := abs_nonneg r
  by_cases hcase : b - a ≤ 2 * |r|
  · calc ‖∫ t in a..b, h t‖ ≤ (A * K) * |b - a| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro t ht
          rw [Set.uIoc_of_le hab] at ht
          exact hhb t ⟨ht.1.le, ht.2⟩
      _ = (A * K) * (b - a) := by rw [abs_of_nonneg (by linarith)]
      _ ≤ 2 * |r| * (A * K) := by nlinarith
  · rw [not_le] at hcase
    have e1 := intervalIntegral.integral_add_adjacent_intervals (hhI a (a + |r|)) (hhI (a + |r|) b)
    have e2 := intervalIntegral.integral_add_adjacent_intervals (hhI (a + |r|) (b - |r|))
      (hhI (b - |r|) b)
    have hmid : ∫ t in (a + |r|)..(b - |r|), h t = 0 := by
      apply intervalIntegral.integral_zero_ae
      refine Filter.Eventually.of_forall (fun t ht => ?_)
      rw [Set.uIoc_of_le (by linarith)] at ht
      have hts : t ∈ S := by
        show t - r ∈ Set.Ioc a b
        constructor
        · have := le_abs_self r
          linarith [ht.1]
        · have := neg_abs_le r
          linarith [ht.2]
      simp only [hh]
      rw [Set.indicator_of_mem hts, sub_self]
    have b1 : ‖∫ t in a..(a + |r|), h t‖ ≤ (A * K) * |a + |r| - a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      exact hhb t ⟨ht.1.le, by linarith [ht.2]⟩
    have b2 : ‖∫ t in (b - |r|)..b, h t‖ ≤ (A * K) * |b - (b - |r|)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      exact hhb t ⟨by linarith [ht.1], ht.2⟩
    rw [← e1, ← e2, hmid, zero_add]
    calc ‖(∫ t in a..(a + |r|), h t) + ∫ t in (b - |r|)..b, h t‖
        ≤ ‖∫ t in a..(a + |r|), h t‖ + ‖∫ t in (b - |r|)..b, h t‖ := norm_add_le _ _
      _ ≤ (A * K) * |a + |r| - a| + (A * K) * |b - (b - |r|)| := add_le_add b1 b2
      _ = 2 * |r| * (A * K) := by
          rw [show a + |r| - a = |r| by ring, show b - (b - |r|) = |r| by ring, abs_abs]
          ring

/-- Trivial bound for the truncated autocorrelation. -/
theorem autoC_norm_le {g : ℝ → ℂ} (hg : Continuous g) {a b A : ℝ} (hab : a ≤ b)
    (hA : ∀ t ∈ Set.Icc a b, ‖g t‖ ≤ A) (hA0 : 0 ≤ A) (r : ℝ) :
    ‖autoC g a b r‖ ≤ (b - a) * (A * A) := by
  unfold autoC
  have hb : ∀ t ∈ Set.uIoc a b,
      ‖g t * (starRingEnd ℂ) (Set.indicator (Set.Ioc a b) g (t - r))‖ ≤ A * A := by
    intro t ht
    rw [Set.uIoc_of_le hab] at ht
    rw [norm_mul, RCLike.norm_conj]
    have h1 : ‖g t‖ ≤ A := hA t ⟨ht.1.le, ht.2⟩
    have h2 : ‖Set.indicator (Set.Ioc a b) g (t - r)‖ ≤ A := by
      by_cases hm : t - r ∈ Set.Ioc a b
      · rw [Set.indicator_of_mem hm]
        exact hA _ ⟨hm.1.le, hm.2⟩
      · rw [Set.indicator_of_notMem hm]
        simpa using hA0
    exact mul_le_mul h1 h2 (norm_nonneg _) hA0
  have := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [abs_of_nonneg (by linarith)] at this
  linarith [this]

end

end GouLegendre
