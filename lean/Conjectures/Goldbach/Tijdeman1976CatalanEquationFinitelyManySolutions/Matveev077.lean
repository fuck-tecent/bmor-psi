import Conjectures.Goldbach.Tijdeman1976CatalanEquationFinitelyManySolutions.Matveev076

/- Adapted from Javier Cobos del Álamo and the lean-matveev-theorem contributors.
Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0
E. M. Matveev, An explicit lower bound for a homogeneous rational linear form
in the logarithms of algebraic numbers II (2000). Proof modules regrouped.
https://github.com/jcobosmeta/lean-matveev-theorem/tree/4ecdc9f1dc6bac40a7f61ca41f620b176704e550
-/

/- Matveev.StatementSigned -/
section
open NumberField Height Real Finset

namespace Matveev

theorem matveev_real_signed {K : Type*} [Field K] [NumberField K] (σ : K →+* ℝ)
    {n : ℕ} (hn : 0 < n) (α : Fin n → K) (hα : ∀ i, α i ≠ 0) (b : Fin n → ℤ)
    (A : Fin n → ℝ)
    (hA : ∀ i, logHeight₁ (α i) ≤ A i ∧ |log (σ (α i))| ≤ A i ∧ 0.16 ≤ A i)
    (B : ℝ) (hB : ∀ i, (|b i| : ℝ) ≤ B)
    (hΛ : ∏ i, α i ^ b i ≠ 1) :
    let D : ℝ := Module.finrank ℚ K;
    -(CReal n * D ^ 2 * (1 + log D) * (1 + log B) * ∏ i, A i)
      < log |σ (∏ i, α i ^ b i) - 1| := by
  classical
  intro D
  have hD1 : (1 : ℝ) ≤ D := by
    show (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ)
    exact_mod_cast Module.finrank_pos
  have hσ0 : ∀ i, σ (α i) ≠ 0 := fun i h ↦ hα i (σ.injective (by rw [h, map_zero]))
  set α' : Fin n → K := fun i ↦ if 0 < σ (α i) then α i else -α i with hα'def
  have hα'pos : ∀ i, 0 < σ (α' i) := by
    intro i
    simp only [hα'def]
    split_ifs with h
    · exact h
    · rw [map_neg]; exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) (hσ0 i))
  have hA' : ∀ i, logHeight₁ (α' i) ≤ A i ∧ |log (σ (α' i))| ≤ A i ∧ 0.16 ≤ A i := by
    intro i
    refine ⟨?_, ?_, (hA i).2.2⟩
    · simp only [hα'def]
      split_ifs
      · exact (hA i).1
      · rw [logHeight₁_neg]; exact (hA i).1
    · simp only [hα'def]
      split_ifs
      · exact (hA i).2.1
      · rw [map_neg, Real.log_neg_eq_log]; exact (hA i).2.1
  have habs : ∀ i, |σ (α' i)| = |σ (α i)| := by
    intro i
    simp only [hα'def]
    split_ifs <;> simp
  set y := σ (∏ i, α i ^ b i) with hy
  set y' := σ (∏ i, α' i ^ b i) with hy'
  have hy'pos : 0 < y' := by
    rw [hy', map_prod]
    exact prod_pos fun i _ ↦ by rw [map_zpow₀]; exact zpow_pos (hα'pos i) _
  have hyy : |y| = y' := by
    have : |y| = |y'| := by
      rw [hy, hy', map_prod, map_prod, abs_prod, abs_prod]
      refine prod_congr rfl fun i _ ↦ ?_
      rw [map_zpow₀, map_zpow₀, abs_zpow, abs_zpow, habs]
    rw [this, abs_of_pos hy'pos]
  rcases abs_cases y with ⟨hya, -⟩ | ⟨hya, hyneg⟩
  · 
    have hyeq : y = y' := by rw [← hyy, hya]
    have hΛ' : ∏ i, α' i ^ b i ≠ 1 := by
      intro h
      apply hΛ
      apply σ.injective
      rw [map_one, ← hy, hyeq, hy', h, map_one]
    have h := matveev_real σ hn α' hα'pos b A hA' B hB hΛ'
    simp only at h
    rw [← hy', ← hyeq] at h
    exact h
  · 
    obtain ⟨i₀, hi₀⟩ : ∃ i, b i ≠ 0 := by
      by_contra h
      push Not at h
      exact hΛ (by simp [h])
    have hB1 : (1 : ℝ) ≤ B :=
      (by exact_mod_cast Int.one_le_abs hi₀ : (1 : ℝ) ≤ |(b i₀ : ℝ)|).trans (hB i₀)
    have hP0 : 0 ≤ ∏ i, A i :=
      prod_nonneg fun i _ ↦ (by norm_num : (0 : ℝ) ≤ 0.16).trans (hA i).2.2
    have hC : 0 ≤ CReal n := by unfold CReal; positivity
    have hLD : 0 ≤ 1 + log D := by have := log_nonneg hD1; linarith
    have hLB : 0 ≤ 1 + log B := by have := log_nonneg hB1; linarith
    have hT : 0 ≤ CReal n * D ^ 2 * (1 + log D) * (1 + log B) * ∏ i, A i := by positivity
    have hy1 : 1 < |y - 1| := by
      rw [abs_of_neg (by linarith)]
      linarith
    have := log_pos hy1
    linarith

end Matveev
end
