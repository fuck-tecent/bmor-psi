import Mathlib

/-
Independent proof of a statement motivated by Visio-Vanitas and collaborators.
Visio-Vanitas/buchstab-switching/blob/e870018b3dc75018e084ed2c03aa9fd69e69e429/twin-ourproof/TwinSections/SwitchedRect.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.BuchstabMovingResidueRectangle :
    (by
  classical
  exact
    ∀ (d : ℕ) [NeZero d] (a : ℕ) (A B : Finset ℕ), a.Coprime d →
      let P := A.product B
      let T := P.filter (fun v => Nat.ModEq d a (v.1*v.2))
      let U := P.filter (fun v => (v.1*v.2).Coprime d)
      let E := ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
        ‖∑ x ∈ A, χ (x : ZMod d)‖ * ‖∑ y ∈ B, χ (y : ZMod d)‖
      |(d.totient : ℝ)*(T.card : ℝ) - (P.card : ℝ)| ≤ E + ((P \ U).card : ℝ)) := by
  classical
  intro d inst a A B hCoprime P T U E
  have hUnit : IsUnit (a : ZMod d) := (ZMod.isUnit_iff_coprime a d).mpr hCoprime
  let F := fun χ : DirichletCharacter ℂ d =>
    χ ((a : ZMod d)⁻¹) * (∑ x ∈ A, χ (x : ZMod d)) * (∑ y ∈ B, χ (y : ZMod d))
  have hExpand (χ : DirichletCharacter ℂ d) :
      F χ = ∑ v ∈ P, χ ((a : ZMod d)⁻¹) * χ ((v.1*v.2 : ℕ) : ZMod d) := by
    calc
      F χ = (∑ x ∈ A, χ ((a : ZMod d)⁻¹) * χ (x : ZMod d)) *
          (∑ y ∈ B, χ (y : ZMod d)) := by rw [← Finset.mul_sum]
      _ = ∑ x ∈ A, ∑ y ∈ B,
          χ ((a : ZMod d)⁻¹) * χ ((x*y : ℕ) : ZMod d) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Nat.cast_mul, map_mul, mul_assoc]
      _ = ∑ v ∈ P, χ ((a : ZMod d)⁻¹) * χ ((v.1*v.2 : ℕ) : ZMod d) := by
        change _ = ∑ v ∈ A.product B,
          χ ((a : ZMod d)⁻¹) * χ ((v.1*v.2 : ℕ) : ZMod d)
        rw [Finset.product_eq_sprod]
        exact (Finset.sum_product' A B
          (fun x y : ℕ => χ ((a : ZMod d)⁻¹) * χ ((x*y : ℕ) : ZMod d))).symm
  have hAll : (∑ χ, F χ) = (T.card : ℂ) * (d.totient : ℂ) := by
    simp_rw [hExpand]
    rw [Finset.sum_comm]
    simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hUnit, ZMod.natCast_eq_natCast_iff]
    rw [← Finset.sum_filter]
    simp [T, nsmul_eq_mul]
  have hInvUnit : IsUnit ((a : ZMod d)⁻¹) := by
    have h := (hUnit.unit⁻¹).isUnit
    rwa [← ZMod.inv_coe_unit, hUnit.unit_spec] at h
  have hPrincipal : F 1 = (U.card : ℂ) := by
    rw [hExpand, MulChar.one_apply hInvUnit]
    simp only [one_mul]
    have hApply (z : ℕ) :
        (1 : DirichletCharacter ℂ d) (z : ZMod d) =
          if z.Coprime d then 1 else 0 := by
      by_cases h : z.Coprime d
      · rw [if_pos h]
        exact MulChar.one_apply ((ZMod.isUnit_iff_coprime z d).mpr h)
      · rw [if_neg h]
        exact MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime z d).mp hu))
    simp_rw [hApply]
    rw [← Finset.sum_filter]
    simp [U]
  have hSplit := Finset.sum_erase_add Finset.univ F (Finset.mem_univ (1 : DirichletCharacter ℂ d))
  rw [hAll, hPrincipal] at hSplit
  have hIdentity :
      (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1, F χ) =
        (((d.totient : ℝ)*(T.card : ℝ)-(U.card : ℝ) : ℝ) : ℂ) := by
    push_cast
    linear_combination hSplit
  have hBound : |(d.totient : ℝ)*(T.card : ℝ)-(U.card : ℝ)| ≤ E := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hIdentity]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
    simp only [F, norm_mul]
    have hs : ‖χ ((a : ZMod d)⁻¹)‖ ≤ 1 := χ.norm_le_one _
    calc
      ‖χ ((a : ZMod d)⁻¹)‖ * ‖∑ x ∈ A, χ (x : ZMod d)‖ *
          ‖∑ y ∈ B, χ (y : ZMod d)‖ ≤
        (1 * ‖∑ x ∈ A, χ (x : ZMod d)‖) * ‖∑ y ∈ B, χ (y : ZMod d)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hs (norm_nonneg _)) (norm_nonneg _)
      _ = ‖∑ x ∈ A, χ (x : ZMod d)‖ * ‖∑ y ∈ B, χ (y : ZMod d)‖ := by
          rw [one_mul]
  have hSub : U ⊆ P := Finset.filter_subset _ _
  have hCount : ((P \ U).card : ℝ) + (U.card : ℝ) = (P.card : ℝ) := by
    exact_mod_cast Finset.card_sdiff_add_card_eq_card hSub
  calc
    _ = |((d.totient : ℝ)*(T.card : ℝ)-(U.card : ℝ)) - ((P \ U).card : ℝ)| := by
      congr 1
      linarith
    _ ≤ E + ((P \ U).card : ℝ) := by
      refine (abs_sub_le ((d.totient : ℝ)*(T.card : ℝ)-(U.card : ℝ)) 0
        ((P \ U).card : ℝ)).trans ?_
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((P \ U).card : ℝ))]
      exact add_le_add hBound le_rfl
