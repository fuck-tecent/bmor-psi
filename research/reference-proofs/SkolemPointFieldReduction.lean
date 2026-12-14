import Mathlib

/-!
# Reduction of the Skolem radical bound to the projective point field

The two desk statements below are copied verbatim. The proof is conditional
on the accepted transfer lemma, so this file checks with Mathlib alone.
The remaining point-field inequality still needs the geometric argument in
Section 6 of the general Skolem manuscript, lines 449–471.

* AllFields is L-erdos-skolem-uniform-radical.
* Transfer is L-erdos-skolem-point-field-transfer.
* PointInput asks only for tuples with one coordinate equal to one that
  generate their field. The very same computable A and B work in both directions.
-/

namespace SkolemPointFieldReduction

def AllFields : Prop := (
by
  classical
  exact
    ∃ A B : ℕ × ℕ → ℕ, Computable A ∧ Computable B ∧
    ∀ m b : ℕ, 2 ≤ m → 1 ≤ b → ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K ≤ b → ∀ y : Fin m → K, (∀ i, y i ≠ 0) →
    (∑ i, y i) = 0 →
    (∀ I : Finset (Fin m), I.Nonempty → I ≠ Finset.univ → (∑ i ∈ I, y i) ≠ 0) →
    let e := (Module.finrank ℚ K : ℝ)
    ∃ T : Finset (NumberField.FinitePlace K),
      (∀ w, w ∈ T ↔ ∃ i j, w (y i) ≠ w (y j)) ∧
      Height.logHeight y / e ≤ (A (m,b) : ℝ) *
        (Real.log |(NumberField.discr K : ℝ)| / e +
        ∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) / e) + (B (m,b) : ℝ)
)

def PointInput : Prop := (
by
  classical
  exact
    ∃ A B : ℕ × ℕ → ℕ, Computable A ∧ Computable B ∧
    ∀ m b : ℕ, 2 ≤ m → 1 ≤ b → ∀ (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K ≤ b → ∀ y : Fin m → K, (∀ i, y i ≠ 0) →
    (∃ i, y i = 1) → IntermediateField.adjoin ℚ (Set.range y) = ⊤ →
    (∑ i, y i) = 0 →
    (∀ I : Finset (Fin m), I.Nonempty → I ≠ Finset.univ → (∑ i ∈ I, y i) ≠ 0) →
    let e := (Module.finrank ℚ K : ℝ)
    ∀ T : Finset (NumberField.FinitePlace K),
      (∀ w, w ∈ T ↔ ∃ i j, w (y i) ≠ w (y j)) →
      Height.logHeight y / e ≤ (A (m,b) : ℝ) *
        (Real.log |(NumberField.discr K : ℝ)| / e +
        ∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ) / e) + (B (m,b) : ℝ)
)

def Transfer : Prop := (
by
  classical
  exact
    ∀ (K : Type) [Field K] [NumberField K],
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L],
    ∀ (m : ℕ) (y : Fin m → K), (∀ i, y i ≠ 0) →
    ∀ A B : ℝ, 0 ≤ A →
    (∀ S : Finset (NumberField.FinitePlace K),
    (∀ v, v ∈ S ↔ ∃ i j, v (y i) ≠ v (y j)) →
      Height.logHeight y / (Module.finrank ℚ K : ℝ) ≤ A *
        ((Real.log |(NumberField.discr K : ℝ)| + ∑ v ∈ S, Real.log (v.maximalIdeal.asIdeal.absNorm : ℝ))
          / (Module.finrank ℚ K : ℝ)) + B) →
    ∃ T : Finset (NumberField.FinitePlace L),
    (∀ w, w ∈ T ↔ ∃ i j, w (algebraMap K L (y i)) ≠ w (algebraMap K L (y j))) ∧
      Height.logHeight (fun i => algebraMap K L (y i)) / (Module.finrank ℚ L : ℝ) ≤ A *
        ((Real.log |(NumberField.discr L : ℝ)| + ∑ w ∈ T, Real.log (w.maximalIdeal.asIdeal.absNorm : ℝ))
          / (Module.finrank ℚ L : ℝ)) + B
)

/-- Normalize at a nonzero coordinate, descend to the ratio field and transfer back. -/
theorem reduceToPoint (tr : Transfer) : AllFields ↔ PointInput := by
  classical
  constructor
  · rintro ⟨A,B,hA,hB,h⟩
    refine ⟨A,B,hA,hB,?_⟩
    intro m b hm hb K _ _ hd y hy _ _ hsum hsub
    dsimp only
    intro T hT
    obtain ⟨S,hS,hbound⟩ := h m b hm hb K hd y hy hsum hsub
    have : S = T := Finset.ext fun v => (hS v).trans (hT v).symm
    subst T
    exact hbound
  · rintro ⟨A,B,hA,hB,h⟩
    refine ⟨A,B,hA,hB,?_⟩
    intro m b hm hb K _ _ hd y hy hsum hsub
    let i₀ : Fin m := ⟨0, by omega⟩
    let c := (y i₀)⁻¹
    have hc : c ≠ 0 := inv_ne_zero (hy i₀)
    let E := IntermediateField.adjoin ℚ (Set.range (c • y))
    let z : Fin m → E := fun i => ⟨(c • y) i, IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)⟩
    have he : Module.finrank ℚ E ≤ b :=
      (LinearMap.finrank_le_finrank_of_injective (f := E.val.toLinearMap) E.val.injective).trans hd
    have hz : ∀ i, z i ≠ 0 := by
      intro i hi
      exact mul_ne_zero hc (hy i) (congrArg E.val hi)
    have hone : ∃ i, z i = 1 := by
      refine ⟨i₀,E.val.injective ?_⟩
      exact inv_mul_cancel₀ (hy i₀)
    have gen : IntermediateField.adjoin ℚ (Set.range z) = ⊤ := by
      apply IntermediateField.lift_injective E
      rw [IntermediateField.lift_adjoin, ← Set.range_comp, IntermediateField.lift_top]
      rfl
    have eqs (I : Finset (Fin m)) : E.val (∑ i ∈ I, z i) = c * ∑ i ∈ I, y i := by
      rw [map_sum,Finset.mul_sum]
      rfl
    have hzero : ∑ i, z i = 0 := by
      apply E.val.injective
      change E.val (∑ i, z i) = E.val 0
      rw [eqs,hsum,mul_zero,map_zero]
    have hnd : ∀ I : Finset (Fin m), I.Nonempty → I ≠ Finset.univ → (∑ i ∈ I, z i) ≠ 0 := by
      intro I hi hu hn
      have hh := eqs I
      rw [hn,map_zero] at hh
      exact mul_ne_zero hc (hsub I hi hu) hh.symm
    have hp := h m b hm hb E he z hz hone gen hzero hnd
    have ht := tr E K m z hz (A (m,b)) (B (m,b)) (by positivity)
    obtain ⟨T,hT,hw⟩ := ht (by
      intro S hS
      simpa only [add_div,Finset.sum_div] using hp S hS)
    refine ⟨T,?_,?_⟩
    · intro w
      rw [hT]
      change (∃ i j, w (c * y i) ≠ w (c * y j)) ↔ _
      have hwc : w c ≠ 0 := by simpa using hc
      simp only [map_mul, ne_eq, mul_right_inj' hwc]
    · change Height.logHeight (c • y) / _ ≤ _ at hw
      rw [Height.logHeight_smul_eq_logHeight y hc,add_div,Finset.sum_div] at hw
      exact hw
#print axioms reduceToPoint

end SkolemPointFieldReduction
