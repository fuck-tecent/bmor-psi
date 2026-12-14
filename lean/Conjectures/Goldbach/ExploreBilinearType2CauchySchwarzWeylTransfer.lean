import Mathlib

theorem Conjectures.Goldbach.ExploreBilinearType2CauchySchwarzWeylTransfer : (letI := Classical.propDecidable;
∀ (M K : Finset ℕ) (α β : ℕ → ℂ) (θ : ℝ),
  ‖∑ m ∈ M, ∑ k ∈ K, α m * β k * Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((m : ℂ) * (k : ℂ)))‖ ^ 2 ≤
    (∑ m ∈ M, ‖α m‖ ^ 2) *
      ∑ k₁ ∈ K, ∑ k₂ ∈ K,
        ‖β k₁‖ * ‖β k₂‖ *
          ‖∑ m ∈ M, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ) * ((k₁ : ℂ) - (k₂ : ℂ)))‖) := by
  classical
  intro M K α β θ
  let e (m k : ℕ) := Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * ((m : ℂ) * (k : ℂ)))
  let F (m : ℕ) := ∑ k ∈ K, β k * e m k
  have hphase (m k l : ℕ) : e m k * star (e m l) =
      Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ) * ((k : ℂ) - (l : ℂ))) := by
    simp only [e, Complex.star_def, ← Complex.exp_conj, map_mul, map_ofNat,
      Complex.conj_ofReal, Complex.conj_I, Complex.conj_natCast, ← Complex.exp_add]
    congr 1
    ring
  have hlocal (m : ℕ) : ((‖F m‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ K, ∑ l ∈ K, (β k * star (β l)) * (e m k * star (e m l)) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp only [F, Complex.star_def, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    ring
  have henergy : (∑ m ∈ M, ‖F m‖ ^ 2) ≤
      ∑ k ∈ K, ∑ l ∈ K, ‖β k‖ * ‖β l‖ *
        ‖∑ m ∈ M, Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ) * (m : ℂ) * ((k : ℂ) - (l : ℂ)))‖ := by
    have hsum : ((↑(∑ m ∈ M, ‖F m‖ ^ 2 : ℝ)) : ℂ) =
        ∑ k ∈ K, ∑ l ∈ K, (β k * star (β l)) * ∑ m ∈ M, e m k * star (e m l) := by
      rw [Complex.ofReal_sum]
      simp only [hlocal]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    calc
      _ = ‖((↑(∑ m ∈ M, ‖F m‖ ^ 2 : ℝ)) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ _ := by
        rw [hsum]
        refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro k _
        refine (norm_sum_le _ _).trans ?_
        apply Finset.sum_le_sum
        intro l _
        simp only [norm_mul, norm_star, hphase, le_refl]
  have hrewrite : (∑ m ∈ M, ∑ k ∈ K, α m * β k * e m k) =
      ∑ m ∈ M, α m * F m := by
    simp only [F, Finset.mul_sum, mul_assoc]
  change ‖∑ m ∈ M, ∑ k ∈ K, α m * β k * e m k‖ ^ 2 ≤ _
  rw [hrewrite]
  calc
    _ ≤ (∑ m ∈ M, ‖α m‖ * ‖F m‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [norm_mul] using norm_sum_le M (fun m => α m * F m)
    _ ≤ (∑ m ∈ M, ‖α m‖ ^ 2) * (∑ m ∈ M, ‖F m‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq M _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left henergy (by positivity)
