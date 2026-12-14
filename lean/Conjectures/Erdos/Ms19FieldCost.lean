import Mathlib
import Conjectures.Erdos.SkolemTupleDiscriminant
import Conjectures.Erdos.Ms19ShortGenerators
import Conjectures.Erdos.Ms19HeightDenominator


namespace M19

theorem num (D : ℕ) (hD : 1 ≤ D) (b H : ℝ) (hb : 1 ≤ b) (hh : 1 ≤ H) :
    let L := (D : ℝ) * (b + 2 * Real.log (D + 1)) + Real.log (D + 1)
    let C := ((D : ℝ) - 1) * (Real.log 2 + 2 * (D + 1) * L)
    0 ≤ C ∧ ((D : ℝ)-1) * Real.log (2 * (D:ℝ) * (D : ℝ)^2 * Real.exp (2 * D * (b * H))) ≤ C * H := by
  dsimp only
  have hd : (1:ℝ) ≤ D := by exact_mod_cast hD
  have hd0 : 0 < (D:ℝ) := by linarith
  have hb0 : 0 < b := by linarith
  have hh0 : 0 < H := by linarith
  have ht : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hs : 0 ≤ Real.log ((D:ℝ)+1) := Real.log_nonneg (by linarith)
  have hm : Real.log (D:ℝ) ≤ Real.log ((D:ℝ)+1) := Real.log_le_log hd0 (by linarith)
  refine ⟨mul_nonneg (sub_nonneg.mpr hd) (by positivity), ?_⟩
  rw [mul_assoc ((D:ℝ)-1)]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hd)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_mul (by positivity) hd0.ne']
  have h₁ := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ Real.log 2 + 3 * Real.log ((D:ℝ)+1) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right
    (show Real.log 2 + 3 * Real.log ((D:ℝ)+1) + 2 * D * b ≤
      Real.log 2 + 2 * (D+1) * ((D:ℝ) * (b + 2 * Real.log (D + 1)) + Real.log (D + 1)) by
      linarith only [hs, hb0, mul_nonneg (sub_nonneg.mpr hd) hs,
        mul_nonneg (sq_nonneg (D:ℝ)) hs, mul_nonneg ((show 0 ≤ (D:ℝ) by positivity)) hs,
        mul_nonneg (sq_nonneg (D:ℝ)) hb0.le]) hh0.le
  push_cast
  linarith only [hm, h₁, h₂]

end M19

theorem Conjectures.Erdos.Ms19FieldCost : (by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ D : ℕ, 1 ≤ D → Module.finrank ℚ K ≤ D →
    ∀ b H : ℝ, 1 ≤ b → 1 ≤ H → ∀ T : Finset K,
    (∀ x ∈ T, Height.logHeight₁ x / (Module.finrank ℚ K : ℝ) ≤ b * H) →
    let E := IntermediateField.adjoin ℚ (T : Set K)
    let L := (D : ℝ) * (b + 2 * Real.log (D + 1)) + Real.log (D + 1)
    let C := ((D : ℝ) - 1) * (Real.log 2 + 2 * (D + 1) * L)
    0 ≤ C ∧ Real.log |(NumberField.discr E : ℝ)| / (Module.finrank ℚ E : ℝ) ≤ C * H) := by

  classical
  intro K _ _ D hD hd b H hb hH T ht E L C
  have hm : 0 ≤ b * H := mul_nonneg (by linarith) (by linarith)
  have hed : Module.finrank ℚ E ≤ D := (LinearMap.finrank_le_finrank_of_injective (f := E.val.toLinearMap) E.val.injective).trans hd
  obtain ⟨y,_,hy,hsep⟩ := Conjectures.Erdos.Ms19ShortGenerators K D hD hd (b*H) hm T ht
  choose n hn _ hi hσ using fun i =>
    Conjectures.Erdos.Ms19HeightDenominator E D hD hed (b*H) hm (y i) (hy i)
  let x : Fin D → E := fun i => (n i : E)*y i
  have hx : Function.Injective (fun σ : E →ₐ[ℚ] ℂ => fun i => σ (x i)) := by
    intro σ τ h
    apply hsep
    funext i
    have hi' : σ ((n i : E)*y i) = τ ((n i : E)*y i) := congrFun h i
    rw [map_mul,map_mul,map_natCast,map_natCast] at hi'
    exact mul_left_cancel₀ (by exact_mod_cast (show n i ≠ 0 from Nat.ne_of_gt (hn i)) :
        (n i : ℂ) ≠ 0) hi'
  obtain ⟨hc,hu⟩ := M19.num D hD b H hb hH
  have hr : 1 ≤ Real.exp (2 * D * (b * H)) := Real.one_le_exp (by positivity)
  exact ⟨hc, (Conjectures.Erdos.SkolemTupleDiscriminant E D D hD hed x _ hr hi hx
    (fun σ i => hσ i σ)).trans hu⟩
