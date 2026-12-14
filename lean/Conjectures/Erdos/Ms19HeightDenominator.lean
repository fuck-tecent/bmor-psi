import Mathlib
theorem Conjectures.Erdos.Ms19HeightDenominator : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ D : ℕ, 1 ≤ D → Module.finrank ℚ K ≤ D →
    ∀ M : ℝ, 0 ≤ M → ∀ x : K,
    Height.logHeight₁ x / (Module.finrank ℚ K : ℝ) ≤ M →
    ∃ n : ℕ, 1 ≤ n ∧ (n : ℝ) ≤ Real.exp (D * M) ∧
      IsIntegral ℤ ((n : K) * x) ∧
      ∀ σ : K →ₐ[ℚ] ℂ, ‖σ ((n : K) * x)‖ ≤ Real.exp (2 * D * M)) := by

  classical
  intro K _ _ D _ hd M hm x h
  have he : Height.mulHeight₁ x ≤ Real.exp ((D:ℝ)*M) := by
    rw [← Real.log_le_iff_le_exp (Height.mulHeight₁_pos x)]
    have hK : (0:ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
    exact ((div_le_iff₀ hK).mp h).trans (by
      rw [mul_comm M]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hm)
  obtain ⟨n,hn,hb,hi⟩ := NumberField.exists_nat_le_mulHeight₁ x
  refine ⟨n,Nat.pos_of_ne_zero hn,hb.trans he,hi,fun σ => ?_⟩
  have hσ : ‖σ x‖ ≤ Height.mulHeight₁ x := by
    let w := NumberField.InfinitePlace.mk σ.toRingHom
    change w x ≤ _
    rw [NumberField.mulHeight₁_eq]
    have hw : 1 ≤ max (w x) 1 := le_max_right _ _
    refine le_trans (le_max_left _ 1) ?_
    refine le_trans (le_self_pow₀ hw (NumberField.InfinitePlace.mult_ne_zero (w := w))) ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
    rw [mul_assoc]
    apply le_mul_of_one_le_right (by positivity)
    exact one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun _ _ =>
      one_le_pow₀ (le_max_right _ _)) (one_le_finprod fun _ => le_max_right _ _)
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast, show 2*(D:ℝ)*M = D*M + D*M by ring,
    Real.exp_add]
  exact mul_le_mul (hb.trans he) (hσ.trans he) (norm_nonneg _) (Real.exp_pos _).le
