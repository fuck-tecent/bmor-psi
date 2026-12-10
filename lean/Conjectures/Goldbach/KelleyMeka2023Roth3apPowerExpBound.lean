import Conjectures.Erdos.P160

/- The verified P160 development gives the Bloom–Sisask exponent one ninth and its explicit constant. -/

theorem Conjectures.Goldbach.KelleyMeka2023Roth3apPowerExpBound : (letI := Classical.propDecidable;
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N0 : ℕ, 3 ≤ N0 ∧
      ∀ N : ℕ, N0 ≤ N →
        ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
          (∀ a ∈ A, ∀ b ∈ A, ∀ d ∈ A, a < b → b < d → a + d ≠ 2 * b) →
            (A.card : ℝ) ≤
              C * (N : ℝ) * Real.exp (-c * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 12))) := by
  classical
  refine ⟨6, OMA.Fin160.kmC, by norm_num, OMA.Fin160.kmC_pos, 3, by norm_num, ?_⟩
  intro N hN A hA hfree
  have hf : ThreeAPFree (A : Set ℕ) := by
    intro a ha b hb d hd he
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact hfree a ha b hb d hd hab (by omega) (by omega)
    · exact hfree d hd b hb a ha (by omega) hba (by omega)
  have hlog : 1 ≤ Real.log (N:ℝ) := by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast (show 0<N by omega))]
    exact (by linarith only [Real.exp_one_lt_d9] : Real.exp 1 ≤ 3).trans (by exact_mod_cast hN)
  calc
    (A.card:ℝ) ≤ (addRothNumber (Finset.Icc 1 N):ℝ) := by exact_mod_cast hf.le_addRothNumber hA
    _ ≤ _ := (OMA.Fin160.roth_le N (by omega)).trans (by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (Real.rpow_le_rpow_of_exponent_le hlog (by norm_num : (1:ℝ)/12 ≤ 1/9)) (neg_nonpos.mpr OMA.Fin160.kmC_pos.le))
