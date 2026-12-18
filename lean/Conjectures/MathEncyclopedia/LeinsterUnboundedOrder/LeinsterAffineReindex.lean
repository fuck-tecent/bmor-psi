import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterAffineClassify

namespace SelectionLeinster

open BigOperators Polynomial

variable {V Z : Type*} [AddCommGroup V] [AddCommGroup Z]
    [Module (ZMod 2) V] [Module (ZMod 2) Z] [Fintype V] [Fintype Z]

open scoped Classical in
theorem affine_line_weighted_reindex [FiniteDimensional (ZMod 2) V]
    (w : CoordinateSubspace (V := V) (Z := Z) → Polynomial ℚ)
    (hzero : ∀ A, FirstCoordinateZero A → w A=0)
    (htwo : ∀ A, TwoLineCoordinates A → w A=0) :
    (∑ A : {A : CoordinateSubspace (V := V) (Z := Z) // A≠⊥},
      w A.1*X^(Module.finrank (ZMod 2) A.1)) =
      ∑ z : Z, ∑ L : NonemptyAffineSubspaces (V := V),
        w (affineLineSubspace z L)*X^(Module.finrank (ZMod 2) L.1.direction+1) := by
  let f := fun A : CoordinateSubspace (V := V) (Z := Z) =>
    w A*X^(Module.finrank (ZMod 2) A)
  have hbad : (∑ A : {A : CoordinateSubspace (V := V) (Z := Z) // ¬IsAffineLine A}, f A.1)=0 := by
    apply Finset.sum_eq_zero
    intro A _
    have hw : w A.1=0 := by
      rcases coordinate_subspace_trichotomy A.1 with h | h | h
      · exact hzero A.1 h
      · exact htwo A.1 h
      · exact (A.2 h).elim
    simp only [f,hw,zero_mul]
  have hgood := Fintype.sum_subtype_add_sum_subtype
    (IsAffineLine (V := V) (Z := Z)) f
  rw [hbad,add_zero] at hgood
  have hbot : (∑ A : {A : CoordinateSubspace (V := V) (Z := Z) // ¬ A≠⊥}, f A.1)=0 := by
    apply Finset.sum_eq_zero
    intro A _
    have ha : A.1=⊥ := not_not.mp A.2
    have hz : FirstCoordinateZero A.1 := by
      rw [ha]
      intro a ha
      rw [Submodule.mem_bot] at ha
      simp only [ha,Prod.fst_zero]
    simp only [f,hzero A.1 hz,zero_mul]
  have hnonbot := Fintype.sum_subtype_add_sum_subtype
    (fun A : CoordinateSubspace (V := V) (Z := Z) => A≠⊥) f
  rw [hbot,add_zero] at hnonbot
  change (∑ A : {A : CoordinateSubspace (V := V) (Z := Z) // A≠⊥}, f A.1)=_
  rw [hnonbot,← hgood]
  have he := Fintype.sum_equiv (affineLineSigmaEquiv (V := V) (Z := Z))
    (fun p : Σ z : Z, NonemptyAffineSubspaces (V := V) =>
      w (affineLineSubspace p.1 p.2)*X^(Module.finrank (ZMod 2) p.2.1.direction+1))
    (fun A : {A : CoordinateSubspace (V := V) (Z := Z) // IsAffineLine A} => f A.1) (by
      intro p
      change w (affineLineSubspace p.1 p.2)*X^(Module.finrank (ZMod 2) p.2.1.direction+1)=
        w (affineLineSubspace p.1 p.2)*X^(Module.finrank (ZMod 2) (affineLineSubspace p.1 p.2))
      rw [finrank_affineLineSubspace])
  rw [← he,Fintype.sum_sigma]

open scoped Classical in
theorem affine_line_weighted_within_reindex [FiniteDimensional (ZMod 2) V]
    (w : CoordinateSubspace (V := V) (Z := Z) → Polynomial ℚ)
    (W : Z → Submodule (ZMod 2) V)
    (hzero : ∀ A, FirstCoordinateZero A → w A=0)
    (htwo : ∀ A, TwoLineCoordinates A → w A=0)
    (hout : ∀ z (L : NonemptyAffineSubspaces (V := V)),
      ¬(∀ v ∈ L.1, v ∈ W z) → w (affineLineSubspace z L)=0) :
    (∑ A : {A : CoordinateSubspace (V := V) (Z := Z) // A≠⊥},
      w A.1*X^(Module.finrank (ZMod 2) A.1)) =
      ∑ z : Z, ∑ L : NonemptyAffineWithin (W z),
        w (affineLineSubspace z L.1)*X^(Module.finrank (ZMod 2) L.1.1.direction+1) := by
  rw [affine_line_weighted_reindex w hzero htwo]
  apply Finset.sum_congr rfl
  intro z _
  let f := fun L : NonemptyAffineSubspaces (V := V) =>
    w (affineLineSubspace z L)*X^(Module.finrank (ZMod 2) L.1.direction+1)
  have hbad : (∑ L : {L : NonemptyAffineSubspaces (V := V) // ¬(∀ v ∈ L.1, v ∈ W z)}, f L.1)=0 := by
    apply Finset.sum_eq_zero
    intro L _
    simp only [f,hout z L.1 L.2,zero_mul]
  have hs := Fintype.sum_subtype_add_sum_subtype
    (fun L : NonemptyAffineSubspaces (V := V) => ∀ v ∈ L.1, v ∈ W z) f
  rw [hbad,add_zero] at hs
  exact hs.symm

open scoped Classical in
theorem affine_line_weighted_polynomial [FiniteDimensional (ZMod 2) V]
    (w : CoordinateSubspace (V := V) (Z := Z) → Polynomial ℚ)
    (W : Z → Submodule (ZMod 2) V) (j : Z → ℕ)
    (e : ∀ z, LeinsterLattice.BinarySpace (j z) ≃ₗ[ZMod 2] W z)
    (c : Z → Polynomial ℚ)
    (hzero : ∀ A, FirstCoordinateZero A → w A=0)
    (htwo : ∀ A, TwoLineCoordinates A → w A=0)
    (hout : ∀ z (L : NonemptyAffineSubspaces (V := V)),
      ¬(∀ v ∈ L.1, v ∈ W z) → w (affineLineSubspace z L)=0)
    (hin : ∀ z (L : NonemptyAffineWithin (W z)), w (affineLineSubspace z L.1)=c z) :
    (∑ A : {A : CoordinateSubspace (V := V) (Z := Z) // A≠⊥},
      w A.1*X^(Module.finrank (ZMod 2) A.1)) =
      ∑ z : Z, c z*LeinsterLattice.affinePolynomial (j z) := by
  rw [affine_line_weighted_within_reindex w W hzero htwo hout]
  apply Finset.sum_congr rfl
  intro z _
  simp_rw [hin z]
  rw [← Finset.mul_sum,affine_within_polynomial (W z) (j z) (e z)]

end SelectionLeinster
