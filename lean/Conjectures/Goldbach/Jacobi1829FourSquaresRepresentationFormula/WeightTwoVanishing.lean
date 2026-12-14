import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

namespace GoldbachJacobiFourSquares

open Complex Filter ModularForm ModularGroup UpperHalfPlane
open scoped MatrixGroups Manifold Topology

private theorem slash_two_neg_matrix (f : ℍ → ℂ) (A : SL(2, ℤ)) :
    f ∣[(2 : ℤ)] (-A) = f ∣[(2 : ℤ)] A := by
  ext z
  rw [SL_slash_apply, SL_slash_apply, SL_neg_smul]
  norm_num [denom, zpow_neg]
  exact Or.inl (by ring)

private theorem tst_relation : T * S * T = -(S * T⁻¹ * S) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem slash_two_S_squared (f : ℍ → ℂ) :
    (f ∣[(2 : ℤ)] S) ∣[(2 : ℤ)] S = f := by
  rw [← SlashAction.slash_mul, S_mul_S_eq, slash_two_neg_matrix, SlashAction.slash_one]

private theorem slash_two_eq_zero {f : ℍ → ℂ} {A : SL(2, ℤ)}
    (h : f ∣[(2 : ℤ)] A = 0) : f = 0 := by
  have e := congrArg (fun g : ℍ → ℂ => g ∣[(2 : ℤ)] A⁻¹) h
  simpa [← SlashAction.slash_mul] using e

private theorem weight_twelve_product_invariant
    (f : ℍ → ℂ) (hS : f ∣[(2 : ℤ)] S = -f)
    (hTT : (f ∣[(2 : ℤ)] T) ∣[(2 : ℤ)] T = f) :
    ∀ A : SL(2, ℤ),
      (((f * (f ∣[(2 : ℤ)] T)) * ((f ∣[(2 : ℤ)] T) ∣[(2 : ℤ)] S)) ^ 2)
        ∣[(12 : ℤ)] A =
      (((f * (f ∣[(2 : ℤ)] T)) * ((f ∣[(2 : ℤ)] T) ∣[(2 : ℤ)] S)) ^ 2) := by
  let g := f ∣[(2 : ℤ)] T
  let h := g ∣[(2 : ℤ)] S
  have hTinverse : f ∣[(2 : ℤ)] T⁻¹ = g := by
    have e := congrArg (fun u : ℍ → ℂ => u ∣[(2 : ℤ)] T⁻¹) hTT
    simpa [g, ← SlashAction.slash_mul, mul_assoc] using e.symm
  have hGS : g ∣[(2 : ℤ)] S = h := rfl
  have hGT : g ∣[(2 : ℤ)] T = f := hTT
  have hHS : h ∣[(2 : ℤ)] S = g := slash_two_S_squared g
  have hHT : h ∣[(2 : ℤ)] T = -h := by
    dsimp only [h, g]
    simp only [← SlashAction.slash_mul]
    rw [tst_relation, slash_two_neg_matrix,
      SlashAction.slash_mul, SlashAction.slash_mul, hS, SlashAction.neg_slash,
      SlashAction.neg_slash, hTinverse, SlashAction.slash_mul]
  change ∀ A : SL(2, ℤ), ((f * g * h) ^ 2) ∣[(12 : ℤ)] A = (f * g * h) ^ 2
  apply SlashInvariantForm.slash_action_generators_SL2Z
  · rw [show (12 : ℤ) = (2 : ℕ) * ((2 + 2) + 2 : ℤ) by norm_num,
      pow_slash_SL2, mul_slash_SL2, mul_slash_SL2, hS, hGS, hHS]
    ring
  · rw [show (12 : ℤ) = (2 : ℕ) * ((2 + 2) + 2 : ℤ) by norm_num,
      pow_slash_SL2, mul_slash_SL2, mul_slash_SL2, hGT, hHT]
    change (g * f * (-h)) ^ 2 = (f * g * h) ^ 2
    ring

theorem weight_two_vanishes
    (f : ℍ → ℂ) (hf : MDiff f)
    (hS : f ∣[(2 : ℤ)] S = -f)
    (hTT : (f ∣[(2 : ℤ)] T) ∣[(2 : ℤ)] T = f)
    (hlim : Tendsto (fun z : ℍ =>
      (f z * (f ∣[(2 : ℤ)] T) z * ((f ∣[(2 : ℤ)] T) ∣[(2 : ℤ)] S) z) ^ 2 /
        ModularForm.discriminant z) atImInfty (𝓝 0)) :
    f = 0 := by
  let g := f ∣[(2 : ℤ)] T
  let h := g ∣[(2 : ℤ)] S
  let P : ℍ → ℂ := (f * g * h) ^ 2
  have hg : MDiff g := hf.slash _ _
  have hh : MDiff h := hg.slash _ _
  have hP : MDiff P := ((hf.mul hg).mul hh).pow _
  have hslash : ∀ A : SL(2, ℤ), P ∣[(12 : ℤ)] A = P :=
    weight_twelve_product_invariant f hS hTT
  have hP0 : IsZeroAtImInfty P := by
    have hΔ := ModularForm.discriminant_isZeroAtImInfty
    have e := hlim.mul hΔ
    rw [mul_zero] at e
    refine e.congr (fun z => ?_)
    change (P z / ModularForm.discriminant z) * ModularForm.discriminant z = P z
    exact div_mul_cancel₀ _ (ModularForm.discriminant_ne_zero z)
  let F : CuspForm 𝒮ℒ 12 :=
    { toFun := P
      slash_action_eq' := fun A hA => by
        obtain ⟨A, rfl⟩ := hA
        exact hslash A
      holo' := hP
      zero_at_cusps' := fun hc => by
        rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
        intro A _
        rw [hslash]
        exact hP0 }
  let G : ModularForm 𝒮ℒ 0 := F.discriminantEquiv
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const G
  have hCG (z : ℍ) : P z / ModularForm.discriminant z = c := by
    have e := congrFun hc z
    exact e
  have hc0 : c = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := c))
    (hlim.congr fun z => hCG z)
  have hp0 : f * g * h = 0 := by
    ext z
    have e := (hCG z).trans hc0
    have hz := (div_eq_zero_iff.mp e).resolve_right (ModularForm.discriminant_ne_zero z)
    simpa [P] using hz
  rcases (UpperHalfPlane.mul_eq_zero_iff (hf.mul hg) hh).mp hp0 with hp | hp
  · rcases (UpperHalfPlane.mul_eq_zero_iff hf hg).mp hp with hp | hp
    · exact hp
    · exact slash_two_eq_zero hp
  · exact slash_two_eq_zero (slash_two_eq_zero hp)

end GoldbachJacobiFourSquares
