import Mathlib

open scoped BigOperators
open MeasureTheory

namespace IsolatedGoldbach.TernaryMajor

private theorem norm_triple_sub_le {s₁ s₂ s₃ m₁ m₂ m₃ : ℂ} {M E : ℝ}
    (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hh₁ : ‖m₁‖ ≤ M) (hh₂ : ‖m₂‖ ≤ M) (hh₃ : ‖m₃‖ ≤ M)
    (he₁ : ‖s₁ - m₁‖ ≤ E) (he₂ : ‖s₂ - m₂‖ ≤ E) (he₃ : ‖s₃ - m₃‖ ≤ E) :
    ‖s₁ * s₂ * s₃ - m₁ * m₂ * m₃‖ ≤ 3 * E * (M + E) ^ 2 := by
  have hsum {s m : ℂ} (hs : ‖s - m‖ ≤ E) (hm : ‖m‖ ≤ M) : ‖s‖ ≤ M + E := by
    calc
      ‖s‖ = ‖(s - m) + m‖ := by rw [sub_add_cancel]
      _ ≤ ‖s - m‖ + ‖m‖ := norm_add_le _ _
      _ ≤ M + E := by linarith
  have hdiff : s₁ * s₂ * s₃ - m₁ * m₂ * m₃ =
      (s₁ - m₁) * s₂ * s₃ + m₁ * (s₂ - m₂) * s₃ + m₁ * m₂ * (s₃ - m₃) := by ring
  rw [hdiff]
  have hME : M ≤ M + E := le_add_of_nonneg_right hE
  have hterm₁ : ‖(s₁ - m₁) * s₂ * s₃‖ ≤ E * (M + E) * (M + E) := by
    simp only [norm_mul]
    gcongr
    · exact hsum he₂ hh₂
    · exact hsum he₃ hh₃
  have hterm₂ : ‖m₁ * (s₂ - m₂) * s₃‖ ≤ (M + E) * E * (M + E) := by
    simp only [norm_mul]
    gcongr
    · exact hh₁.trans hME
    · exact hsum he₃ hh₃
  have hterm₃ : ‖m₁ * m₂ * (s₃ - m₃)‖ ≤ (M + E) * (M + E) * E := by
    simp only [norm_mul]
    gcongr
    · exact hh₁.trans hME
    · exact hh₂.trans hME
  have hbound := norm_add_le ((s₁ - m₁) * s₂ * s₃ + m₁ * (s₂ - m₂) * s₃)
    (m₁ * m₂ * (s₃ - m₃))
  have hfirst := norm_add_le ((s₁ - m₁) * s₂ * s₃) (m₁ * (s₂ - m₂) * s₃)
  linarith only [hbound, hfirst, hterm₁, hterm₂, hterm₃]



theorem major_arc_integral_error {ι : Type*} {T : Finset ι}
    {S₁ S₂ S₃ U₁ U₂ U₃ : ι → ℝ → ℂ} {P : ι → ℝ → ℂ}
    {a b M E : ℝ} (hM : 0 ≤ M) (hE : 0 ≤ E)
    (hS : ∀ i ∈ T, IntervalIntegrable (fun t => S₁ i t * S₂ i t * S₃ i t * P i t) volume a b)
    (hU : ∀ i ∈ T, IntervalIntegrable (fun t => U₁ i t * U₂ i t * U₃ i t * P i t) volume a b)
    (hP : ∀ i ∈ T, ∀ t ∈ Set.uIoc a b, ‖P i t‖ ≤ 1)
    (hmain : ∀ i ∈ T, ∀ t ∈ Set.uIoc a b,
      ‖U₁ i t‖ ≤ M ∧ ‖U₂ i t‖ ≤ M ∧ ‖U₃ i t‖ ≤ M)
    (herr : ∀ i ∈ T, ∀ t ∈ Set.uIoc a b,
      ‖S₁ i t - U₁ i t‖ ≤ E ∧ ‖S₂ i t - U₂ i t‖ ≤ E ∧ ‖S₃ i t - U₃ i t‖ ≤ E) :
    ‖(∑ i ∈ T, ∫ t in a..b, S₁ i t * S₂ i t * S₃ i t * P i t) -
      (∑ i ∈ T, ∫ t in a..b, U₁ i t * U₂ i t * U₃ i t * P i t)‖ ≤
        (T.card : ℝ) * (3 * E * (M + E) ^ 2 * |b - a|) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ : ι =>
    3 * E * (M + E) ^ 2 * |b - a|) ?_).trans_eq ?_)
  · intro i hi
    rw [← intervalIntegral.integral_sub (hS i hi) (hU i hi)]
    refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
    intro t ht
    rw [← sub_mul, norm_mul]
    obtain ⟨hU₁, hU₂, hU₃⟩ := hmain i hi t ht
    obtain ⟨hE₁, hE₂, hE₃⟩ := herr i hi t ht
    exact (mul_le_mul (norm_triple_sub_le hM hE hU₁ hU₂ hU₃ hE₁ hE₂ hE₃)
      (hP i hi t ht) (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  · rw [Finset.sum_const, nsmul_eq_mul]


theorem model_arc_integral {ι : Type*} (T : Finset ι)
    (c₁ c₂ c₃ P₀ : ι → ℂ) (V P₁ : ℝ → ℂ) (a b : ℝ) :
    (∑ i ∈ T, ∫ t in a..b,
      (c₁ i * V t) * (c₂ i * V t) * (c₃ i * V t) * (P₀ i * P₁ t)) =
      (∑ i ∈ T, c₁ i * c₂ i * c₃ i * P₀ i) * (∫ t in a..b, V t ^ 3 * P₁ t) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  ring



theorem model_arc_re_lower {A J : ℂ} {a j ε : ℝ}
    (hj : 0 ≤ j) (hJ : J.re ≥ j) (hIm : J.im = 0)
    (hA : ‖A - (a : ℂ)‖ ≤ ε) (ha : ε ≤ a) :
    (a - ε) * j ≤ (A * J).re := by
  have h := (Complex.abs_re_le_norm (A - (a : ℂ))).trans hA
  rw [Complex.sub_re, Complex.ofReal_re] at h
  have hRe : a - ε ≤ A.re := by linarith [neg_abs_le (A.re - a)]
  rw [Complex.mul_re, hIm, mul_zero, sub_zero]
  exact mul_le_mul hRe hJ hj (by linarith)

end IsolatedGoldbach.TernaryMajor
