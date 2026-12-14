import Conjectures.Goldbach.Ogp02GowersShort.Band

noncomputable section
namespace OGPWindow.High
open Finset
open scoped BigOperators Classical

theorem threshold {K : ℕ} (hk : 1 ≤ K) :
    ∃ d : ℝ, 128 ≤ d ∧ ∀ D : ℝ, d ≤ D → (K : ℝ) ≤ D ∧
      (12 * Real.log D ≤ mass D ∧ mass D ≤ D ^ 2) ∧
      D ^ 14 ≤ Real.exp D ∧ 2 * (D ^ 70) ^ K ≤ Real.exp D := by
  obtain ⟨d, hd, hm⟩ := mass_estimate
  obtain ⟨d', ht⟩ := Filter.eventually_atTop.mp
    ((Real.tendsto_exp_div_pow_atTop (70 * K)).eventually_ge_atTop 2)
  refine ⟨max d (max d' K), hd.trans (le_max_left _ _), ?_⟩
  intro D hD
  obtain ⟨hd1, hd2⟩ := max_le_iff.mp hD
  obtain ⟨he, hk'⟩ := max_le_iff.mp hd2
  have h1 : 1 ≤ D := by linarith
  have h := (le_div_iff₀ (by positivity : 0 < D ^ (70 * K))).mp (ht D he)
  refine ⟨hk', hm D hd1, ?_, ?_⟩
  · have hh := pow_le_pow_right₀ h1 (by omega : 14 ≤ 70 * K)
    linarith [show 0 ≤ D ^ (70 * K) by positivity]
  · rw [← pow_mul]
    exact h

theorem shape {K A M X : ℕ} {D : ℝ} (hd : 128 ≤ D)
    (hX : 1 ≤ X) (hl : D ^ 50 ≤ Real.log X)
    (hk : (K : ℝ) ≤ D) (he : 2 * (D ^ 70) ^ K ≤ Real.exp D)
    (hm : X ≤ A * M) (ha : Real.exp D < 2 * (A : ℝ)) (hu : (A : ℝ) ≤ Real.exp (D ^ 24)) :
    ((5 * X : ℕ) : ℝ) ≤ 16 * ((A : ℝ) * M) ∧ (D ^ 70) ^ K ≤ A ∧
      (A : ℝ) ^ K ≤ ((5 * X : ℕ) : ℝ) := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have h1 : 1 ≤ D := by linarith
  refine ⟨?_, by linarith, ?_⟩
  · exact_mod_cast (by omega : 5 * X ≤ 16 * (A * M))
  calc
    _ ≤ Real.exp (D ^ 24) ^ K := pow_le_pow_left₀ (by positivity) hu _
    _ = Real.exp ((K : ℝ) * D ^ 24) := (Real.exp_nat_mul _ _).symm
    _ ≤ (X : ℝ) := by
      rw [← Real.le_log_iff_exp_le hx]
      refine (mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ D ^ 24)).trans ?_
      rw [← pow_succ']
      exact (pow_le_pow_right₀ h1 (by decide : (24 + 1 : ℕ) ≤ 50)).trans hl
    _ ≤ _ := by exact_mod_cast (by omega : X ≤ 5 * X)

end OGPWindow.High
