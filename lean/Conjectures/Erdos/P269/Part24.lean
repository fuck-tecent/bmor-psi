import Conjectures.Erdos.P269.Part23
noncomputable section
/- Inlined local module NormalizedSourceRows. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Normalize a finite separating family of source rows in a fixed Euclidean space. -/

namespace Erdos269Proof

open Matrix

noncomputable def sourceRowNormalization {m n : ℕ}
    (rows : Fin n → (Fin m → ℝ) →ₗ[ℝ] ℝ) (width : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.comp
    ((LinearMap.pi (fun i => (width i)⁻¹ • rows i)).comp
      (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap)

theorem sourceRowNormalization_apply {m n : ℕ}
    (rows : Fin n → (Fin m → ℝ) →ₗ[ℝ] ℝ) (width : Fin n → ℝ)
    (x : Fin m → ℝ) (i : Fin n) :
    sourceRowNormalization rows width (WithLp.toLp 2 x) i = rows i x / width i := by
  simp [sourceRowNormalization, div_eq_mul_inv, mul_comm]

theorem sourceRowNormalization_injective {m n : ℕ}
    (rows : Fin n → (Fin m → ℝ) →ₗ[ℝ] ℝ) (width : Fin n → ℝ)
    (hwidth : ∀ i, 0 < width i)
    (hrows : ∀ x : Fin m → ℝ, (∀ i, rows i x = 0) → x = 0) :
    Function.Injective (sourceRowNormalization rows width) := by
  intro x y hxy
  have hzero : WithLp.ofLp (x - y) = 0 := by
    apply hrows
    intro i
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z i)
      (show sourceRowNormalization rows width (x - y) = 0 by
        rw [map_sub, hxy, sub_self])
    change sourceRowNormalization rows width
      (WithLp.toLp 2 (WithLp.ofLp (x - y))) i = 0 at h
    rw [sourceRowNormalization_apply] at h
    exact (div_eq_zero_iff.mp h).resolve_right (ne_of_gt (hwidth i))
  have hdiff : x - y = 0 := by
    exact (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).injective hzero
  exact sub_eq_zero.mp hdiff

theorem sourceRowNormalization_row_bound {m n : ℕ}
    (rows : Fin n → (Fin m → ℝ) →ₗ[ℝ] ℝ) (width : Fin n → ℝ)
    (hwidth : ∀ i, 0 < width i) (x : Fin m → ℝ) (i : Fin n) :
    |rows i x| ≤ width i * ‖sourceRowNormalization rows width (WithLp.toLp 2 x)‖ := by
  have h := PiLp.norm_apply_le (sourceRowNormalization rows width (WithLp.toLp 2 x)) i
  rw [sourceRowNormalization_apply, Real.norm_eq_abs, abs_div,
    abs_of_pos (hwidth i)] at h
  exact (div_le_iff₀ (hwidth i)).mp h |>.trans_eq (mul_comm _ _)

theorem euclidean_norm_le_sum_abs {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ≤ ∑ i, |x i| := by
  classical
  have hsum : x = ∑ i, PiLp.single 2 i (x i) := by
    ext j
    simp
  calc
    ‖x‖ = ‖∑ i, PiLp.single 2 i (x i)‖ := congrArg norm hsum
    _ ≤ ∑ i, ‖(PiLp.single 2 i (x i) : EuclideanSpace ℝ (Fin n))‖ :=
      norm_sum_le Finset.univ (fun i => (PiLp.single 2 i (x i) : EuclideanSpace ℝ (Fin n)))
    _ = ∑ i, |x i| := by simp

theorem sourceRowNormalization_norm_bound {m n : ℕ}
    (rows : Fin n → (Fin m → ℝ) →ₗ[ℝ] ℝ) (width : Fin n → ℝ)
    (hwidth : ∀ i, 0 < width i) (x : Fin m → ℝ) :
    ‖sourceRowNormalization rows width (WithLp.toLp 2 x)‖ ≤
      ∑ i, |rows i x| / width i := by
  simpa only [sourceRowNormalization_apply, abs_div, abs_of_pos (hwidth _)] using
    euclidean_norm_le_sum_abs (sourceRowNormalization rows width (WithLp.toLp 2 x))

theorem exists_fixed_dimension_source_normalization {m n : ℕ}
    (rows : Fin n → (Fin m → ℝ) →ₗ[ℝ] ℝ) (width : Fin n → ℝ)
    (hwidth : ∀ i, 0 < width i)
    (hrows : ∀ x : Fin m → ℝ, (∀ i, rows i x = 0) → x = 0) :
    ∃ D : EuclideanSpace ℝ (Fin m) ≃L[ℝ] EuclideanSpace ℝ (Fin m),
      ∀ x : Fin m → ℝ,
        ‖D (WithLp.toLp 2 x)‖ = ‖sourceRowNormalization rows width (WithLp.toLp 2 x)‖ := by
  let f := sourceRowNormalization rows width
  have hf : Function.Injective f := sourceRowNormalization_injective rows width hwidth hrows
  let e : EuclideanSpace ℝ (Fin m) ≃L[ℝ] f.range :=
    (LinearEquiv.ofInjective f hf).toContinuousLinearEquiv
  have hdimension : Module.finrank ℝ f.range = m := by
    simpa only [finrank_euclideanSpace_fin] using e.toLinearEquiv.finrank_eq.symm
  let b := (stdOrthonormalBasis ℝ f.range).reindex (finCongr hdimension)
  refine ⟨e.trans b.repr.toContinuousLinearEquiv, ?_⟩
  intro x
  change ‖b.repr (e (WithLp.toLp 2 x))‖ = _
  rw [b.repr.norm_map]
  rfl

theorem source_rows_separate_of_coordinate_rows {m n : ℕ}
    (rows : Fin n → (Fin m → ℝ) →ₗ[ℝ] ℝ) (coordinate : Fin m → Fin n)
    (hcoordinate : ∀ j, rows (coordinate j) = LinearMap.proj j) :
    ∀ x : Fin m → ℝ, (∀ i, rows i x = 0) → x = 0 := by
  intro x hx
  ext j
  have h := hx (coordinate j)
  simpa only [hcoordinate j, LinearMap.proj_apply, Pi.zero_apply] using h

end Erdos269Proof

end

/- Inlined local module IntegralRealMatrix. -/
section


/-! Recover an exact integer matrix from a real linear map integral on the coordinate vectors. -/

namespace Erdos269Proof

open Matrix

noncomputable def integerMatrixOfRealMap {m q : ℕ}
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ)) : Matrix (Fin q) (Fin m) ℤ :=
  fun i j => Int.floor (f (Pi.single j 1) i)

theorem integerMatrixOfRealMap_entry {m q : ℕ}
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (hinteger : ∀ i j, ∃ a : ℤ, (a : ℝ) = f (Pi.single j 1) i) (i : Fin q) (j : Fin m) :
    (integerMatrixOfRealMap f i j : ℝ) = f (Pi.single j 1) i := by
  obtain ⟨a, ha⟩ := hinteger i j
  change (Int.floor (f (Pi.single j 1) i) : ℝ) = f (Pi.single j 1) i
  rw [← ha, Int.floor_intCast]

theorem integerMatrixOfRealMap_real {m q : ℕ}
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (hinteger : ∀ i j, ∃ a : ℤ, (a : ℝ) = f (Pi.single j 1) i) :
    (integerMatrixOfRealMap f).map (Int.castRingHom ℝ) = LinearMap.toMatrix' f := by
  ext i j
  exact integerMatrixOfRealMap_entry f hinteger i j

theorem integerMatrixOfRealMap_mulVec {m q : ℕ}
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (hinteger : ∀ i j, ∃ a : ℤ, (a : ℝ) = f (Pi.single j 1) i) (x : Fin m → ℝ) :
    (integerMatrixOfRealMap f).map (Int.castRingHom ℝ) *ᵥ x = f x := by
  rw [integerMatrixOfRealMap_real f hinteger, LinearMap.toMatrix'_mulVec]

theorem integerMatrixOfRealMap_cast_mulVec {m q : ℕ}
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (hinteger : ∀ i j, ∃ a : ℤ, (a : ℝ) = f (Pi.single j 1) i) (z : Fin m → ℤ) :
    integerVectorCast (Fin q) (integerMatrixOfRealMap f *ᵥ z) =
      f (integerVectorCast (Fin m) z) := by
  rw [← integerMatrixOfRealMap_mulVec f hinteger]
  funext i
  exact (Int.castRingHom ℝ).map_mulVec (integerMatrixOfRealMap f) z i

theorem integerMatrixOfRealMap_surjective {m q : ℕ}
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (hinteger : ∀ i j, ∃ a : ℤ, (a : ℝ) = f (Pi.single j 1) i)
    (hsurjective : ∀ a : Fin q → ℤ, ∃ z : Fin m → ℤ,
      f (integerVectorCast (Fin m) z) = integerVectorCast (Fin q) a) :
    Function.Surjective (integerMatrixOfRealMap f).mulVec := by
  intro a
  obtain ⟨z, hz⟩ := hsurjective a
  refine ⟨z, ?_⟩
  have h := (integerMatrixOfRealMap_cast_mulVec f hinteger z).trans hz
  funext i
  have hi := congrFun h i
  change ((integerMatrixOfRealMap f *ᵥ z) i : ℝ) = (a i : ℝ) at hi
  exact_mod_cast hi

theorem integerMatrixOfRealMap_kernel_iff {m q : ℕ}
    (f : (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (hinteger : ∀ i j, ∃ a : ℤ, (a : ℝ) = f (Pi.single j 1) i) (z : Fin m → ℤ) :
    integerMatrixOfRealMap f *ᵥ z = 0 ↔ f (integerVectorCast (Fin m) z) = 0 := by
  rw [integer_matrix_kernel_cast, integerMatrixOfRealMap_mulVec f hinteger]
  rfl

end Erdos269Proof

end

/- Inlined local module NormalizedSourceQuotient. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Recover the exact integer source quotient from normalized geometric coordinates. -/

namespace Erdos269Proof

open Submodule Matrix

variable {m q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def normalizedQuotientMap (D : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E)
    (U : Submodule ℝ E) (basis : Module.Basis (Fin q) ℝ Uᗮ) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin q → ℝ) :=
  basis.equivFun.toLinearMap.comp (Uᗮ.orthogonalProjectionOnto.toLinearMap.comp
    (D.toLinearMap.comp (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap))

theorem normalizedQuotientMap_apply (D : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E)
    (U : Submodule ℝ E) (basis : Module.Basis (Fin q) ℝ Uᗮ) (x : Fin m → ℝ) (i : Fin q) :
    normalizedQuotientMap D U basis x i =
      basis.repr (Uᗮ.orthogonalProjectionOnto (D (WithLp.toLp 2 x))) i := rfl

theorem normalizedQuotientMap_integer_units (D : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E)
    (U : Submodule ℝ E) (basis : Module.Basis (Fin q) ℝ Uᗮ)
    (hspan : Submodule.span ℤ (Set.range basis) =
      orthogonalQuotientLattice (normalizedIntegerLattice D) U) :
    ∀ i j, ∃ a : ℤ, (a : ℝ) = normalizedQuotientMap D U basis (Pi.single j 1) i := by
  intro i j
  have hmem : D (WithLp.toLp 2 (Pi.single j (1 : ℝ))) ∈ normalizedIntegerLattice D := by
    rw [← integerEuclideanCast_single]
    exact normalized_integer_vector_mem D _
  exact quotient_basis_coordinates_integral (normalizedIntegerLattice D) U basis hspan _ hmem i

theorem normalizedQuotientMap_integer_surjective (D : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E)
    (U : Submodule ℝ E) (basis : Module.Basis (Fin q) ℝ Uᗮ)
    (hspan : Submodule.span ℤ (Set.range basis) =
      orthogonalQuotientLattice (normalizedIntegerLattice D) U) :
    ∀ a : Fin q → ℤ, ∃ z : Fin m → ℤ,
      normalizedQuotientMap D U basis (integerVectorCast (Fin m) z) = integerVectorCast (Fin q) a := by
  intro a
  obtain ⟨x, hx, hcoordinates⟩ := quotient_basis_coordinates_integer_surjective
    (normalizedIntegerLattice D) U basis hspan a
  obtain ⟨z, rfl⟩ := (mem_normalizedIntegerLattice D x).mp hx
  refine ⟨z, ?_⟩
  funext i
  exact hcoordinates i

theorem normalizedQuotientMap_zero_iff (D : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E)
    (U : Submodule ℝ E) (basis : Module.Basis (Fin q) ℝ Uᗮ) (x : Fin m → ℝ) :
    normalizedQuotientMap D U basis x = 0 ↔ D (WithLp.toLp 2 x) ∈ U := by
  let y := D (WithLp.toLp 2 x)
  change basis.equivFun (Uᗮ.orthogonalProjectionOnto y) = 0 ↔ y ∈ U
  constructor
  · intro hzero
    have hprojection : Uᗮ.orthogonalProjectionOnto y = 0 :=
      basis.equivFun.injective (hzero.trans (map_zero basis.equivFun).symm)
    have hstar : Uᗮ.starProjection y = 0 := by
      change ((Uᗮ.orthogonalProjectionOnto y : Uᗮ) : E) = 0
      rw [hprojection]
      rfl
    have hdecompose := U.starProjection_add_starProjection_orthogonal y
    rw [hstar, add_zero] at hdecompose
    rw [← hdecompose]
    exact (U.orthogonalProjectionOnto y).property
  · intro hy
    rw [U.orthogonalProjectionOnto_orthogonal_apply_eq_zero hy, map_zero]

theorem normalized_source_integer_quotient (D : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E)
    (U : Submodule ℝ E) (basis : Module.Basis (Fin q) ℝ Uᗮ)
    (hspan : Submodule.span ℤ (Set.range basis) =
      orthogonalQuotientLattice (normalizedIntegerLattice D) U)
    {K : ℝ} (hbound : ∀ x : E, ∀ i, |basis.repr (Uᗮ.orthogonalProjectionOnto x) i| ≤ K * ‖x‖) :
    ∃ Q : Matrix (Fin q) (Fin m) ℤ,
      Function.Surjective Q.mulVec ∧
      (∀ x : Fin m → ℝ, Q.map (Int.castRingHom ℝ) *ᵥ x = normalizedQuotientMap D U basis x) ∧
      (∀ z : Fin m → ℤ, Q *ᵥ z = 0 ↔ D (integerEuclideanCast m z) ∈ U) ∧
      (∀ i j, |(Q i j : ℝ)| ≤ K * ‖D (WithLp.toLp 2 (Pi.single j (1 : ℝ)))‖) ∧
      ∀ x p : Fin m → ℝ, ∀ i,
        |(Q.map (Int.castRingHom ℝ) *ᵥ x) i - (Q.map (Int.castRingHom ℝ) *ᵥ p) i| ≤
          K * ‖D (WithLp.toLp 2 (x - p))‖ := by
  let f := normalizedQuotientMap D U basis
  have hint := normalizedQuotientMap_integer_units D U basis hspan
  let Q := integerMatrixOfRealMap f
  refine ⟨Q, integerMatrixOfRealMap_surjective f hint
    (normalizedQuotientMap_integer_surjective D U basis hspan),
    integerMatrixOfRealMap_mulVec f hint, ?_, ?_, ?_⟩
  · intro z
    rw [integerMatrixOfRealMap_kernel_iff f hint]
    exact normalizedQuotientMap_zero_iff D U basis (integerVectorCast (Fin m) z)
  · intro i j
    rw [integerMatrixOfRealMap_entry f hint]
    exact hbound _ i
  · intro x p i
    rw [integerMatrixOfRealMap_mulVec f hint, integerMatrixOfRealMap_mulVec f hint]
    have h := hbound (D (WithLp.toLp 2 (x - p))) i
    change |f (x - p) i| ≤ _ at h
    simpa only [map_sub, Pi.sub_apply] using h

end Erdos269Proof

end

/- Inlined local module NormalizedShortBasis. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Recover integral source vectors from a short basis in normalized coordinates. -/

namespace Erdos269Proof

theorem normalized_short_source_basis {m : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (D : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E) {H : ℝ}
    (hshort : ∀ i : Fin (Module.finrank ℝ E),
      ‖greedyLatticeBasis (normalizedIntegerLattice D) i‖ ≤ H) :
    ∃ vectors : Fin m → (Fin m → ℤ), ∃ basis : Module.Basis (Fin m) ℝ (Fin m → ℝ),
      (∀ j, basis j = integerVectorCast (Fin m) (vectors j)) ∧
      ∀ j, ‖D (integerEuclideanCast m (vectors j))‖ ≤ H := by
  classical
  have hdimension : Module.finrank ℝ E = m := by
    simpa using D.toLinearEquiv.finrank_eq.symm
  let b := (greedyLatticeBasis (normalizedIntegerLattice D)).reindex (finCongr hdimension)
  have hbmem (j : Fin m) : b j ∈ normalizedIntegerLattice D := by
    simpa only [b, Module.Basis.reindex_apply] using
      greedyLatticeBasis_mem (normalizedIntegerLattice D) ((finCongr hdimension).symm j)
  have hbnorm (j : Fin m) : ‖b j‖ ≤ H := by
    simpa only [b, Module.Basis.reindex_apply] using hshort ((finCongr hdimension).symm j)
  have hinteger (j : Fin m) : ∃ z : Fin m → ℤ, b j = D (integerEuclideanCast m z) :=
    (mem_normalizedIntegerLattice D (b j)).mp (hbmem j)
  choose vectors hvectors using hinteger
  let e : (Fin m → ℝ) ≃ₗ[ℝ] E :=
    (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.trans D.toLinearEquiv
  refine ⟨vectors, b.map e.symm, ?_, ?_⟩
  · intro j
    simp only [Module.Basis.map_apply]
    rw [hvectors]
    change (WithLp.linearEquiv 2 ℝ (Fin m → ℝ))
      (D.symm (D (integerEuclideanCast m (vectors j)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply]
    rfl
  · intro j
    rw [← hvectors]
    exact hbnorm j

end Erdos269Proof

end

/- Inlined local module UniformSourceQuotient. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The thin-coordinate choiceCase produces a genuine integer source quotient. -/

namespace Erdos269Proof

open Submodule Matrix Filter

theorem eventually_uniform_integer_source_quotient (m : ℕ)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop, ∀ D : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E,
      (∃ vectors : Fin m → (Fin m → ℤ), ∃ basis : Module.Basis (Fin m) ℝ (Fin m → ℝ),
        (∀ j, basis j = integerVectorCast (Fin m) (vectors j)) ∧
        ∀ j, ‖D (integerEuclideanCast m (vectors j))‖ ≤ Y ^ η) ∨
      ∃ q : ℕ, 0 < q ∧ q ≤ m ∧ ∃ Q : Matrix (Fin q) (Fin m) ℤ,
        ∃ U : Submodule ℝ E, Module.finrank ℝ U + q = m ∧
        Function.Surjective Q.mulVec ∧
        (∀ z : Fin m → ℤ, Q *ᵥ z = 0 ↔ D (integerEuclideanCast m z) ∈ U) ∧
        (∀ i j, |(Q i j : ℝ)| ≤
          (2 * latticeCoordinateConstantSum m) * Y ^ (-(η / 2)) *
            ‖D (WithLp.toLp 2 (Pi.single j (1 : ℝ)))‖) ∧
        ∀ x p : Fin m → ℝ, ∀ i,
          |(Q.map (Int.castRingHom ℝ) *ᵥ x) i - (Q.map (Int.castRingHom ℝ) *ᵥ p) i| ≤
            (2 * latticeCoordinateConstantSum m) * Y ^ (-(η / 2)) *
              ‖D (WithLp.toLp 2 (x - p))‖ := by
  filter_upwards [eventually_uniform_thin_quotient_coordinates E hη] with Y hY
  intro D
  have hdimension : Module.finrank ℝ E = m := by
    simpa using D.toLinearEquiv.finrank_eq.symm
  rcases hY (normalizedIntegerLattice D) with hshort | ⟨U, hU, basis, hspan, hbound⟩
  · exact Or.inl (normalized_short_source_basis D hshort)
  · right
    let q := Module.finrank ℝ Uᗮ
    have htotal : Module.finrank ℝ U + q = m := by
      simpa only [hdimension] using U.finrank_add_finrank_orthogonal
    have hqpos : 0 < q := by omega
    have hqm : q ≤ m := by omega
    have hbound' : ∀ x : E, ∀ i, |basis.repr (Uᗮ.orthogonalProjectionOnto x) i| ≤
        ((2 * latticeCoordinateConstantSum m) * Y ^ (-(η / 2))) * ‖x‖ := by
      simpa only [hdimension] using hbound
    obtain ⟨Q, hsurjective, _, hkernel, hcolumns, haffine⟩ :=
      normalized_source_integer_quotient D U basis hspan hbound'
    exact ⟨q, hqpos, hqm, Q, U, htotal, hsurjective, hkernel, hcolumns, haffine⟩

end Erdos269Proof

end

/- Inlined local module UniformSourceCharts. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A bounded rank-reducing integer chart from the normalized source choiceCase. -/

namespace Erdos269Proof

open Submodule Matrix Filter

theorem eventually_uniform_bounded_source_chart (m : ℕ)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop, ∀ D : EuclideanSpace ℝ (Fin m) ≃L[ℝ] E,
      ∀ B : ℝ, 0 ≤ B → (∀ j, ‖D (WithLp.toLp 2 (Pi.single j (1 : ℝ)))‖ ≤ B) →
      let C := (2 * latticeCoordinateConstantSum m) * Y ^ (-(η / 2))
      (∃ vectors : Fin m → (Fin m → ℤ), ∃ basis : Module.Basis (Fin m) ℝ (Fin m → ℝ),
        (∀ j, basis j = integerVectorCast (Fin m) (vectors j)) ∧
        ∀ j, ‖D (integerEuclideanCast m (vectors j))‖ ≤ Y ^ η) ∨
      ∃ q : ℕ, 0 < q ∧ q ≤ m ∧ ∃ k < m, ∃ Q : Matrix (Fin q) (Fin m) ℤ,
        ∃ sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin m → ℤ),
        ∃ basis : Module.Basis (Fin k) ℤ Q.mulVecLin.ker,
        k + q = m ∧ Function.Surjective Q.mulVec ∧ Q.mulVecLin.comp sectionMap = LinearMap.id ∧
        (∀ i j, |(Q i j : ℝ)| ≤ C * B) ∧
        (∀ j i, |(sectionMap (Pi.basisFun ℤ (Fin q) j) i : ℝ)| ≤
          integerMatrixRepresentativeBound m q (C * B) 1) ∧
        (∀ j i, |(basis j : Fin m → ℤ) i| ≤ integerKernelBasisBound m q (C * B)) ∧
        ∀ x p : Fin m → ℝ, ∀ i,
          |(Q.map (Int.castRingHom ℝ) *ᵥ x) i - (Q.map (Int.castRingHom ℝ) *ᵥ p) i| ≤
            C * ‖D (WithLp.toLp 2 (x - p))‖ := by
  filter_upwards [eventually_uniform_integer_source_quotient m E hη,
    eventually_gt_atTop (0 : ℝ)] with Y hY hpositive
  intro D B hB hD
  let C := (2 * latticeCoordinateConstantSum m) * Y ^ (-(η / 2))
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg (by norm_num) (latticeCoordinateConstantSum_pos m).le)
      (Real.rpow_nonneg hpositive.le _)
  rcases hY D with hshort | ⟨q, hqpos, hqm, Q, U, _, hsurjective, _, hcolumns, haffine⟩
  · exact Or.inl hshort
  · right
    have hQ : ∀ i j, |(Q i j : ℝ)| ≤ C * B := fun i j =>
      (hcolumns i j).trans (mul_le_mul_of_nonneg_left (hD j) hC)
    have hCB : 0 ≤ C * B := mul_nonneg hC hB
    obtain ⟨sectionMap, hsection, hsectionBound⟩ := bounded_integer_matrix_section Q hsurjective hCB hQ
    obtain ⟨k, basis, hdimension, hbasis⟩ := bounded_integer_matrix_kernel_basis Q hsurjective hCB hQ
    have hdim : k + q = m := by simpa only [Fintype.card_fin] using hdimension
    refine ⟨q, hqpos, hqm, k, by omega, Q, sectionMap, basis, hdim,
      hsurjective, hsection, hQ, ?_, ?_, haffine⟩
    · simpa only [Fintype.card_fin] using hsectionBound
    · simpa only [Fintype.card_fin] using hbasis

end Erdos269Proof

end

/- Inlined local module UniformRowSource. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! One threshold for source rows and widths that may vary with the scale. -/

namespace Erdos269Proof

open Matrix Filter

theorem eventually_uniform_row_source_chart (m : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ n : ℕ,
      ∀ (rows : Fin n → (Fin m → ℝ) →ₗ[ℝ] ℝ) (width : Fin n → ℝ),
      (∀ i, 0 < width i) →
      (∀ x : Fin m → ℝ, (∀ i, rows i x = 0) → x = 0) →
      ∀ B : ℝ, 0 ≤ B → (∀ i j, |rows i (Pi.single j 1)| ≤ width i * B) →
      let C := (2 * latticeCoordinateConstantSum m) * Y ^ (-(η / 2))
      (∃ vectors : Fin m → (Fin m → ℤ), ∃ basis : Module.Basis (Fin m) ℝ (Fin m → ℝ),
        (∀ j, basis j = integerVectorCast (Fin m) (vectors j)) ∧
        ∀ i j, |rows i (basis j)| ≤ width i * Y ^ η) ∨
      ∃ q : ℕ, 0 < q ∧ q ≤ m ∧ ∃ k < m, ∃ Q : Matrix (Fin q) (Fin m) ℤ,
        ∃ sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin m → ℤ),
        ∃ basis : Module.Basis (Fin k) ℤ Q.mulVecLin.ker,
        k + q = m ∧ Function.Surjective Q.mulVec ∧ Q.mulVecLin.comp sectionMap = LinearMap.id ∧
        (∀ i j, |(Q i j : ℝ)| ≤ C * (n * B)) ∧
        (∀ j i, |(sectionMap (Pi.basisFun ℤ (Fin q) j) i : ℝ)| ≤
          integerMatrixRepresentativeBound m q (C * (n * B)) 1) ∧
        (∀ j i, |(basis j : Fin m → ℤ) i| ≤ integerKernelBasisBound m q (C * (n * B))) ∧
        ∀ x p : Fin m → ℝ, ∀ i,
          |(Q.map (Int.castRingHom ℝ) *ᵥ x) i - (Q.map (Int.castRingHom ℝ) *ᵥ p) i| ≤
            C * ∑ a, |rows a (x - p)| / width a := by
  filter_upwards [eventually_uniform_bounded_source_chart m (EuclideanSpace ℝ (Fin m)) hη,
    eventually_gt_atTop (0 : ℝ)] with Y hY hpositive
  intro n rows width hwidth hrows B hB hentries
  let C := (2 * latticeCoordinateConstantSum m) * Y ^ (-(η / 2))
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg (by norm_num) (latticeCoordinateConstantSum_pos m).le)
      (Real.rpow_nonneg hpositive.le _)
  obtain ⟨D, hDnorm⟩ := exists_fixed_dimension_source_normalization rows width hwidth hrows
  have hunit (j : Fin m) : ‖D (WithLp.toLp 2 (Pi.single j (1 : ℝ)))‖ ≤ n * B := by
    rw [hDnorm]
    calc
      _ ≤ ∑ a, |rows a (Pi.single j 1)| / width a :=
        sourceRowNormalization_norm_bound rows width hwidth _
      _ ≤ ∑ _a : Fin n, B := by
        apply Finset.sum_le_sum
        intro a ha
        apply (div_le_iff₀ (hwidth a)).mpr
        simpa only [mul_comm] using hentries a j
      _ = n * B := by simp
  rcases hY D (n * B) (mul_nonneg (Nat.cast_nonneg n) hB) hunit with
    ⟨vectors, basis, hbasis, hnorm⟩ | ⟨q, hqpos, hqm, k, hkm, Q, sectionMap, basis,
      hdim, hsurjective, hsection, hQ, hsectionBound, hkernelBound, haffine⟩
  · left
    refine ⟨vectors, basis, hbasis, ?_⟩
    intro i j
    have hrow := sourceRowNormalization_row_bound rows width hwidth (basis j) i
    rw [← hDnorm] at hrow
    apply hrow.trans
    apply mul_le_mul_of_nonneg_left _ (hwidth i).le
    rw [hbasis j]
    exact hnorm j
  · right
    refine ⟨q, hqpos, hqm, k, hkm, Q, sectionMap, basis, hdim, hsurjective, hsection,
      hQ, hsectionBound, hkernelBound, ?_⟩
    intro x p i
    calc
      _ ≤ C * ‖D (WithLp.toLp 2 (x - p))‖ := haffine x p i
      _ = C * ‖sourceRowNormalization rows width (WithLp.toLp 2 (x - p))‖ := by rw [hDnorm]
      _ ≤ C * ∑ a, |rows a (x - p)| / width a :=
        mul_le_mul_of_nonneg_left (sourceRowNormalization_norm_bound rows width hwidth _) hC

theorem source_quotient_box_bound {m n q : ℕ}
    (rows : Fin n → (Fin m → ℝ) →ₗ[ℝ] ℝ) (width : Fin n → ℝ)
    (hwidth : ∀ i, 0 < width i) (Q : Matrix (Fin q) (Fin m) ℤ)
    {C R : ℝ} (hC : 0 ≤ C)
    (haffine : ∀ x p : Fin m → ℝ, ∀ i,
      |(Q.map (Int.castRingHom ℝ) *ᵥ x) i - (Q.map (Int.castRingHom ℝ) *ᵥ p) i| ≤
        C * ∑ a, |rows a (x - p)| / width a)
    (x p : Fin m → ℝ) (hbox : ∀ a, |rows a (x - p)| ≤ width a * R) :
    ∀ i, |(Q.map (Int.castRingHom ℝ) *ᵥ x) i - (Q.map (Int.castRingHom ℝ) *ᵥ p) i| ≤
      C * (n * R) := by
  intro i
  apply (haffine x p i).trans
  apply mul_le_mul_of_nonneg_left _ hC
  calc
    _ ≤ ∑ _a : Fin n, R := by
      apply Finset.sum_le_sum
      intro a ha
      apply (div_le_iff₀ (hwidth a)).mpr
      simpa only [mul_comm] using hbox a
    _ = n * R := by simp

end Erdos269Proof

end

/- Inlined local module SourceStageThin. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A stopped width tuple gives the thin quotient about its actual homogeneous center. -/

namespace Erdos269Proof

open Matrix Filter

theorem SourceStageRows.width_affine_center {X : Type*} {k : ℕ}
    (R : SourceStageRows X k k) (allowed : ℤ → Prop)
    (B : SourceStageBands k) (width : Fin k → ℝ)
    (normal : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ))
    (hnormal : ∀ z i, normal z i = R.row i z)
    (hw : ∀ i, R.hasWidth allowed i (B i) (width i)) :
    ∃ center : X → Fin k → ℝ, ∃ own scale : Fin k → ℝ,
      ∀ x h m, allowed m → ∀ z ∈ R.clip x m,
        (∀ i, sourceStageBandHolds (B i) (R.raw i x z h) m) →
        ∀ i, |R.row i ((fun j => (z j : ℝ)) -
          (center x + (h : ℝ) • own + (m : ℝ) • scale))| ≤ width i := by
  classical
  have hcenters := fun i => R.width_center (hw i)
  choose center own scale hbound using hcenters
  refine ⟨fun x => normal.symm (fun i => center i x), normal.symm own, normal.symm scale, ?_⟩
  intro x h m hm z hz hb i
  have hcenter :
      normal ((fun j => (z j : ℝ)) -
          (normal.symm (fun j => center j x) + (h : ℝ) • normal.symm own +
            (m : ℝ) • normal.symm scale)) i =
       R.row i (fun j => (z j : ℝ)) - (center i x + own i * (h : ℝ) + scale i * (m : ℝ)) := by
    simp only [map_sub, map_add, map_smul, LinearEquiv.apply_symm_apply, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hnormal]
    ring
  rw [← hnormal, hcenter]
  exact hbound i x h m hm z hz (hb i)

theorem eventually_sourceStage_thin {X : Type*} (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (R : SourceStageRows X k k) (allowed : ℤ → Prop) (B : SourceStageBands k)
        (width : Fin k → ℝ),
      (∀ i, 0 < width i) →
      ∀ (normal : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)),
      (∀ z i, normal z i = R.row i z) →
      (∀ i, R.hasWidth allowed i (B i) (width i)) →
      ¬ SourceStageShort R Y η width →
      ∀ M : ℝ, 0 ≤ M → (∀ i j, |R.row i (Pi.single j 1)| ≤ width i * M) →
      let C := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2))
      ∃ q : ℕ, 0 < q ∧ q ≤ k ∧ ∃ l < k, ∃ Q : Matrix (Fin q) (Fin k) ℤ,
        ∃ sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ),
        ∃ basis : Module.Basis (Fin l) ℤ Q.mulVecLin.ker,
        l + q = k ∧ Function.Surjective Q.mulVec ∧ Q.mulVecLin.comp sectionMap = LinearMap.id ∧
        (∀ i j, |(Q i j : ℝ)| ≤ C * (k * M)) ∧
        (∀ j i, |(sectionMap (Pi.basisFun ℤ (Fin q) j) i : ℝ)| ≤
          integerMatrixRepresentativeBound k q (C * (k * M)) 1) ∧
        (∀ j i, |(basis j : Fin k → ℤ) i| ≤ integerKernelBasisBound k q (C * (k * M))) ∧
        ∃ (L : X → Fin q → ℝ) (β θ : Fin q → ℝ),
          ∀ x h m, allowed m → ∀ z ∈ R.clip x m,
          (∀ i, sourceStageBandHolds (B i) (R.raw i x z h) m) →
          ∀ j, |((Q *ᵥ z) j : ℝ) - (L x j + β j * (h : ℝ) + θ j * (m : ℝ))| ≤ C * k := by
  filter_upwards [eventually_uniform_row_source_chart k hη,
    eventually_gt_atTop (0 : ℝ)] with Y hY hpos
  intro R allowed B width hw normal hnormal hwidth hthin M hM hrowM
  let C := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2))
  have hC : 0 ≤ C := by
    exact mul_nonneg (mul_nonneg (by norm_num) (latticeCoordinateConstantSum_pos k).le)
      (Real.rpow_nonneg hpos.le _)
  have hker : ∀ z : Fin k → ℝ, (∀ i, R.row i z = 0) → z = 0 := by
    intro z hz
    apply normal.injective
    funext i
    simpa [hnormal] using hz i
  rcases hY k R.row width hw hker M hM hrowM with hshort | hquot
  · exact False.elim (hthin hshort)
  obtain ⟨q, hq, hqk, l, hl, Q, sectionMap, basis, hd, hsurj, hsec,
    hQ, hsection, hbasis, herror⟩ := hquot
  obtain ⟨center, own, scale, hcenter⟩ := R.width_affine_center allowed B width normal hnormal hwidth
  let QR := Q.map (Int.castRingHom ℝ)
  refine ⟨q, hq, hqk, l, hl, Q, sectionMap, basis, hd, hsurj, hsec, hQ, hsection, hbasis,
    (fun x => QR *ᵥ center x), QR *ᵥ own, QR *ᵥ scale, ?_⟩
  intro x h m hm z hz hb j
  have hbox := source_quotient_box_bound R.row width hw Q hC herror
    (integerVectorCast (Fin k) z) (center x + (h : ℝ) • own + (m : ℝ) • scale)
    (R := 1) (fun i => by simpa [integerVectorCast_apply] using hcenter x h m hm z hz hb i) j
  have hcast : (QR *ᵥ integerVectorCast (Fin k) z) j = ((Q *ᵥ z) j : ℝ) := by
    simp [QR, Matrix.mulVec, dotProduct, integerVectorCast_apply]
  change |(QR *ᵥ integerVectorCast (Fin k) z) j -
    (QR *ᵥ (center x + (h : ℝ) • own + (m : ℝ) • scale)) j| ≤ C * (k * 1) at hbox
  rw [hcast, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at hbox
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (_ : ℝ) (h : ℝ),
    mul_comm (_ : ℝ) (m : ℝ), mul_one] using hbox

end Erdos269Proof

end

/- Inlined local module SourceStageHomogeneous. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Homogeneous centers in a reflected integer cap, with the original linear strip bases. -/

namespace Erdos269Proof

open Matrix Filter

theorem sourceStage_homogeneous_box_reflection {k : ℕ} (low high z : Fin k → ℤ) (m : ℤ)
    (hz : ∀ i, m * low i ≤ z i ∧ z i ≤ m * high i) :
    ∀ i, m * low i ≤ (m • (low + high) - z) i ∧
      (m • (low + high) - z) i ≤ m * high i := by
  intro i
  rcases hz i with ⟨hl, hh⟩
  change m * low i ≤ m * (low i + high i) - z i ∧
    m * (low i + high i) - z i ≤ m * high i
  rw [mul_add]
  constructor <;> linarith

theorem sourceStage_homogeneous_cells_reflection {X T : Type*} {k n : ℕ}
    (R : SourceStageRows X k n) (allowed : ℤ → Prop) (cells : Finset T) (hcell : cells.Nonempty)
    (low high : T → Fin k → ℤ) (hm : ∀ m, allowed m → 0 ≤ m)
    (hbox : ∀ x m z, allowed m → (z ∈ R.clip x m ↔
      ∀ j ∈ cells, ∀ i, m * low j i ≤ z i ∧ z i ≤ m * high j i)) :
    ∃ centerTwice : Fin k → ℤ, ∀ x m, allowed m → ∀ z ∈ R.clip x m,
      m • centerTwice - z ∈ R.clip x m := by
  let lo : Fin k → ℤ := fun i => cells.sup' hcell (fun j => low j i)
  let hi : Fin k → ℤ := fun i => cells.inf' hcell (fun j => high j i)
  refine ⟨lo + hi, fun x m hma z hz => ?_⟩
  have hin := (hbox x m z hma).mp hz
  have hext (i : Fin k) : m * lo i ≤ z i ∧ z i ≤ m * hi i := by
    obtain ⟨jl, hjl, hl⟩ := cells.exists_mem_eq_sup' hcell (fun j => low j i)
    obtain ⟨jh, hjh, hh⟩ := cells.exists_mem_eq_inf' hcell (fun j => high j i)
    exact ⟨by simpa only [lo, hl] using (hin jl hjl i).1,
      by simpa only [hi, hh] using (hin jh hjh i).2⟩
  have hr := sourceStage_homogeneous_box_reflection lo hi z m hext
  refine (hbox x m _ hma).mpr (fun j hj i => ⟨?_, ?_⟩)
  · exact (mul_le_mul_of_nonneg_left (Finset.le_sup' (fun j => low j i) hj) (hm m hma)).trans (hr i).1
  · exact (hr i).2.trans (mul_le_mul_of_nonneg_left
      (Finset.inf'_le (fun j => high j i) hj) (hm m hma))

theorem SourceStageRows.width_homogeneous_row_center {X : Type*}
    [AddCommGroup X] [Module ℝ X] {k n : ℕ}
    (R : SourceStageRows X k n) (allowed : ℤ → Prop) (centerTwice : Fin k → ℤ)
    (hreflect : ∀ x m, allowed m → ∀ z ∈ R.clip x m, m • centerTwice - z ∈ R.clip x m)
    (base : Fin n → X →ₗ[ℝ] ℝ) (hbase : ∀ x i, base i x = R.base i x)
    (i : Fin n) (B : List SourceStageEndpoint) (width : ℝ)
    (hw : R.hasWidth allowed i B width) :
    ∃ (L : X →ₗ[ℝ] ℝ) (own scale : ℝ), ∀ x h m, allowed m →
      ∀ z ∈ R.clip x m, sourceStageBandHolds B (R.raw i x z h) m →
      |R.row i (fun j => (z j : ℝ)) - (L x + own * (h : ℝ) + scale * (m : ℝ))| ≤ width := by
  rcases hw with ⟨center, c, hcap⟩ | ⟨c, hband⟩
  · refine ⟨0, 0, R.row i (fun j => (centerTwice j : ℝ)) / 2, ?_⟩
    intro x h m hm z hz _
    have hcast :
        (fun j => (((m • centerTwice - z) j : ℤ) : ℝ)) =
          (m : ℝ) • (fun j => (centerTwice j : ℝ)) - (fun j => (z j : ℝ)) := by
      funext j
      simp
    have htrue := abs_le.mp (hcap x m hm z hz)
    have hmirror := hcap x m hm (m • centerTwice - z) (hreflect x m hm z hz)
    rw [hcast, map_sub, map_smul, smul_eq_mul] at hmirror
    have hflip := abs_le.mp hmirror
    simp only [LinearMap.zero_apply, zero_mul, add_zero, zero_add]
    apply abs_le.mpr
    constructor <;> linarith [htrue.1, htrue.2, hflip.1, hflip.2]
  · refine ⟨base i, R.own i, c, fun x h m hm z _ hz => ?_⟩
    rw [hbase]
    simpa only [SourceStageRows.raw, ← sub_sub, mul_comm c] using hband (R.raw i x z h) m hm hz

theorem SourceStageRows.width_homogeneous_center {X : Type*}
    [AddCommGroup X] [Module ℝ X] {k : ℕ} (R : SourceStageRows X k k)
    (allowed : ℤ → Prop) (centerTwice : Fin k → ℤ)
    (hreflect : ∀ x m, allowed m → ∀ z ∈ R.clip x m, m • centerTwice - z ∈ R.clip x m)
    (base : Fin k → X →ₗ[ℝ] ℝ) (hbase : ∀ x i, base i x = R.base i x)
    (B : SourceStageBands k) (width : Fin k → ℝ)
    (normal : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)) (hnormal : ∀ z i, normal z i = R.row i z)
    (hw : ∀ i, R.hasWidth allowed i (B i) (width i)) :
    ∃ (center : X →ₗ[ℝ] (Fin k → ℝ)) (own scale : Fin k → ℝ),
      ∀ x h m, allowed m → ∀ z ∈ R.clip x m,
        (∀ i, sourceStageBandHolds (B i) (R.raw i x z h) m) →
        ∀ i, |R.row i ((fun j => (z j : ℝ)) -
          (center x + (h : ℝ) • own + (m : ℝ) • scale))| ≤ width i := by
  classical
  choose center own scale hbound using
    fun i => R.width_homogeneous_row_center allowed centerTwice hreflect base hbase i (B i) (width i) (hw i)
  refine ⟨normal.symm.toLinearMap.comp (LinearMap.pi center), normal.symm own, normal.symm scale, ?_⟩
  intro x h m hm z hz hb i
  have heq :
      normal ((fun j => (z j : ℝ)) -
          (normal.symm (fun j => center j x) + (h : ℝ) • normal.symm own +
            (m : ℝ) • normal.symm scale)) i =
       R.row i (fun j => (z j : ℝ)) - (center i x + own i * (h : ℝ) + scale i * (m : ℝ)) := by
    simp only [map_sub, map_add, map_smul, LinearEquiv.apply_symm_apply, Pi.sub_apply,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hnormal]
    ring
  have hpi : (LinearMap.pi center) x = fun j => center j x := rfl
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hpi]
  rw [← hnormal, heq]
  exact hbound i x h m hm z hz (hb i)

theorem eventually_sourceStage_thin_linear {X : Type*} [AddCommGroup X] [Module ℝ X]
    (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (R : SourceStageRows X k k) (allowed : ℤ → Prop) (B : SourceStageBands k)
        (width : Fin k → ℝ),
      (∀ i, 0 < width i) →
      ∀ (centerTwice : Fin k → ℤ),
      (∀ x m, allowed m → ∀ z ∈ R.clip x m, m • centerTwice - z ∈ R.clip x m) →
      ∀ (base : Fin k → X →ₗ[ℝ] ℝ), (∀ x i, base i x = R.base i x) →
      ∀ (normal : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ)),
      (∀ z i, normal z i = R.row i z) →
      (∀ i, R.hasWidth allowed i (B i) (width i)) →
      ¬ SourceStageShort R Y η width →
      ∀ M : ℝ, 0 ≤ M → (∀ i j, |R.row i (Pi.single j 1)| ≤ width i * M) →
      let C := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2))
      ∃ q : ℕ, 0 < q ∧ q ≤ k ∧ ∃ l < k, ∃ Q : Matrix (Fin q) (Fin k) ℤ,
        ∃ sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ),
        ∃ basis : Module.Basis (Fin l) ℤ Q.mulVecLin.ker,
        l + q = k ∧ Function.Surjective Q.mulVec ∧ Q.mulVecLin.comp sectionMap = LinearMap.id ∧
        (∀ i j, |(Q i j : ℝ)| ≤ C * (k * M)) ∧
        (∀ j i, |(sectionMap (Pi.basisFun ℤ (Fin q) j) i : ℝ)| ≤
          integerMatrixRepresentativeBound k q (C * (k * M)) 1) ∧
        (∀ j i, |(basis j : Fin k → ℤ) i| ≤ integerKernelBasisBound k q (C * (k * M))) ∧
        ∃ (L : X →ₗ[ℝ] (Fin q → ℝ)) (β θ : Fin q → ℝ),
          ∀ x h m, allowed m → ∀ z ∈ R.clip x m,
          (∀ i, sourceStageBandHolds (B i) (R.raw i x z h) m) →
          ∀ j, |((Q *ᵥ z) j : ℝ) - (L x j + β j * (h : ℝ) + θ j * (m : ℝ))| ≤ C * k := by
  filter_upwards [eventually_uniform_row_source_chart k hη,
    eventually_gt_atTop (0 : ℝ)] with Y hY hpos
  intro R allowed B width hw twice hreflect base hbase normal hnormal hwidth hthin M hM hrowM
  let C := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2))
  have hC : 0 ≤ C := by
    exact mul_nonneg (mul_nonneg (by norm_num) (latticeCoordinateConstantSum_pos k).le)
      (Real.rpow_nonneg hpos.le _)
  have hker : ∀ z : Fin k → ℝ, (∀ i, R.row i z = 0) → z = 0 := by
    intro z hz
    apply normal.injective
    funext i
    simpa [hnormal] using hz i
  rcases hY k R.row width hw hker M hM hrowM with hshort | hquot
  · exact False.elim (hthin hshort)
  obtain ⟨q, hq, hqk, l, hl, Q, sectionMap, basis, hd, hsurj, hsec,
    hQ, hsection, hbasis, herror⟩ := hquot
  obtain ⟨center, own, scale, hcenter⟩ :=
    R.width_homogeneous_center allowed twice hreflect base hbase B width normal hnormal hwidth
  let QR := Q.map (Int.castRingHom ℝ)
  refine ⟨q, hq, hqk, l, hl, Q, sectionMap, basis, hd, hsurj, hsec, hQ, hsection, hbasis,
    QR.mulVecLin.comp center, QR *ᵥ own, QR *ᵥ scale, ?_⟩
  intro x h m hm z hz hb j
  have hbox := source_quotient_box_bound R.row width hw Q hC herror
    (integerVectorCast (Fin k) z) (center x + (h : ℝ) • own + (m : ℝ) • scale)
    (R := 1) (fun i => by simpa [integerVectorCast_apply] using hcenter x h m hm z hz hb i) j
  have hcast : (QR *ᵥ integerVectorCast (Fin k) z) j = ((Q *ᵥ z) j : ℝ) := by
    simp [QR, Matrix.mulVec, dotProduct, integerVectorCast_apply]
  change |(QR *ᵥ integerVectorCast (Fin k) z) j -
    (QR *ᵥ (center x + (h : ℝ) • own + (m : ℝ) • scale)) j| ≤ C * (k * 1) at hbox
  rw [hcast, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul] at hbox
  simpa only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm (_ : ℝ) (h : ℝ), mul_comm (_ : ℝ) (m : ℝ), mul_one] using hbox

end Erdos269Proof

end

/- Inlined local module SourcePolarityPlanCells. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Signed aligned cells and translation-independent widths of homogeneous boxes. -/
namespace Erdos269Proof

open scoped BigOperators

noncomputable def sourceStageClipCells {ι : Type*} (U : Finset ι) : Finset (Finset (Finset ι)) := by
  classical
  exact U.powerset.powerset.filter Finset.Nonempty

abbrev SourceStageClipCell {ι : Type*} (U : Finset ι) := ↥(sourceStageClipCells U)

private theorem sourceStageClipCell_nonempty {ι : Type*} {U : Finset ι}
    (C : SourceStageClipCell U) : C.val.Nonempty := by
  classical
  exact (Finset.mem_filter.mp C.property).2

noncomputable def sourceStageAlignedBoxCell {ι : Type*} {k : ℕ} {U : Finset ι} (C : SourceStageClipCell U)
    (low high : Fin k → ℤ) (d : ι → Fin k → ℤ) (m : ℤ) : Finset (Fin k → ℤ) :=
  C.val.inf' (sourceStageClipCell_nonempty C) (fun S =>
    (sourceStageIntegerBox low high m).image (fun z => z - m • sourceStageOffset d S))

theorem sourceStageClipCells_card {ι : Type*} (U : Finset ι) :
    (sourceStageClipCells U).card ≤ 2 ^ (2 ^ U.card) := by
  classical
  unfold sourceStageClipCells
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)

theorem sourceStage_aligned_box_sum {ι : Type*} {k : ℕ} (U : Finset ι)
    (low high : Fin k → ℤ) (d : ι → Fin k → ℤ) (m : ℤ) (f : (Fin k → ℤ) → ℤ) :
    (∑ z ∈ commonSourceClip (sourceStageIntegerBox low high m) (fun a => m • d a) U.powerset, f z) =
      ∑ C : SourceStageClipCell U, (-1 : ℤ) ^ (C.val.card + 1) *
        ∑ z ∈ sourceStageAlignedBoxCell C low high d m, f z := by
  classical
  rw [sourceStage_common_clip_cells]
  unfold SourceStageClipCell sourceStageClipCells
  apply Finset.sum_congr rfl
  intro C _
  congr 1
  unfold sourceStageAlignedBoxCell
  simp only [sourceStageOffset, Finset.smul_sum]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext z
  simp only [← Finset.singleton_subset_iff, Finset.le_inf'_iff]
  simp only [Finset.le_eq_subset, Finset.singleton_subset_iff, Finset.mem_image]

theorem sourceStage_aligned_box_cell_mem {ι : Type*} {k : ℕ} {U : Finset ι} (C : SourceStageClipCell U)
    (low high z : Fin k → ℤ) (d : ι → Fin k → ℤ) (m : ℤ) :
    z ∈ sourceStageAlignedBoxCell C low high d m ↔
      ∀ S ∈ C.val, ∀ i, m * (low i - sourceStageOffset d S i) ≤ z i ∧
        z i ≤ m * (high i - sourceStageOffset d S i) :=
  sourceStage_box_cell_membership C.val (sourceStageClipCell_nonempty C) _ low high z
    (sourceStageOffset d) m (fun w => mem_sourceStageIntegerBox low high w m)

theorem sourceStage_aligned_box_cell_reflection {X ι : Type*} {k n : ℕ} {U : Finset ι}
    (C : SourceStageClipCell U) (low high : Fin k → ℤ) (d : ι → Fin k → ℤ)
    (rows : SourceStageRows X k n) (allowed : ℤ → Prop) (hnonneg : ∀ m, allowed m → 0 ≤ m) :
    ∃ centerTwice : Fin k → ℤ, ∀ x m, allowed m →
      ∀ z ∈ ({ rows with clip := fun _ m => sourceStageAlignedBoxCell C low high d m }).clip x m,
        m • centerTwice - z ∈ sourceStageAlignedBoxCell C low high d m := by
  exact sourceStage_homogeneous_cells_reflection
    { rows with clip := fun _ m => sourceStageAlignedBoxCell C low high d m }
    allowed C.val (sourceStageClipCell_nonempty C)
    (fun S => low - sourceStageOffset d S) (fun S => high - sourceStageOffset d S) hnonneg
    (fun _ m z _ => sourceStage_aligned_box_cell_mem C low high z d m)

theorem sourceStage_integer_box_scaled {k : ℕ} (low high : Fin k → ℤ) (a m : ℤ) :
    sourceStageIntegerBox low high (a * m) = sourceStageIntegerBox (a • low) (a • high) m := by
  ext z
  rw [mem_sourceStageIntegerBox, mem_sourceStageIntegerBox]
  change (∀ i, (a * m) * low i ≤ z i ∧ z i ≤ (a * m) * high i) ↔
    ∀ i, m * (a * low i) ≤ z i ∧ z i ≤ m * (a * high i)
  simp only [mul_assoc, mul_left_comm a m]

noncomputable def sourceStageBoxRowRadius {k : ℕ}
    (row : (Fin k → ℝ) →ₗ[ℝ] ℝ) (low high : Fin k → ℤ) : ℝ :=
  ∑ j, |row (Pi.single j 1)| * (|(high j : ℝ) - low j| / 2)

theorem sourceStageBoxRowRadius_nonneg {k : ℕ}
    (row : (Fin k → ℝ) →ₗ[ℝ] ℝ) (low high : Fin k → ℤ) :
    0 ≤ sourceStageBoxRowRadius row low high := by
  unfold sourceStageBoxRowRadius
  exact Finset.sum_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (div_nonneg (abs_nonneg _) (by norm_num)))

theorem sourceStage_box_row_radius {k : ℕ}
    (row : (Fin k → ℝ) →ₗ[ℝ] ℝ) (low high : Fin k → ℤ) (m : ℤ) (hm : 0 ≤ m)
    (z : Fin k → ℤ) (hz : z ∈ sourceStageIntegerBox low high m) :
    |row (fun j => (z j : ℝ)) - (m : ℝ) * row (fun j => ((low j : ℝ) + high j) / 2)| ≤
      (m : ℝ) * sourceStageBoxRowRadius row low high := by
  let v (j : Fin k) : ℝ := (z j : ℝ) - (m : ℝ) * (((low j : ℝ) + high j) / 2)
  have hcoord (j : Fin k) : |v j| ≤ (m : ℝ) * (|(high j : ℝ) - low j| / 2) := by
    have hb := (mem_sourceStageIntegerBox low high z m).mp hz j
    have hlo : (m : ℝ) * (low j : ℝ) ≤ (z j : ℝ) := by exact_mod_cast hb.1
    have hhi : (z j : ℝ) ≤ (m : ℝ) * (high j : ℝ) := by exact_mod_cast hb.2
    have h := mul_le_mul_of_nonneg_left (le_abs_self ((high j : ℝ) - low j))
      (show (0 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm)
    apply abs_le.mpr
    dsimp only [v]
    constructor <;> nlinarith
  have hrep : v = ∑ j, v j • Pi.single j (1 : ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul, mul_ite]
  have hv : row v = row (fun j => (z j : ℝ)) -
      (m : ℝ) * row (fun j => ((low j : ℝ) + high j) / 2) := by
    change row ((fun j => (z j : ℝ)) - (m : ℝ) • (fun j => ((low j : ℝ) + high j) / 2)) = _
    rw [map_sub, map_smul, smul_eq_mul]
  rw [← hv, hrep, map_sum]
  calc
    _ ≤ ∑ j, |row (v j • Pi.single j (1 : ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (m : ℝ) * sourceStageBoxRowRadius row low high := by
      rw [sourceStageBoxRowRadius, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro j _
      rw [map_smul, smul_eq_mul, abs_mul, mul_comm |v j|, ← mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hcoord j) (abs_nonneg _)

theorem sourceStage_aligned_box_cell_hasWidth {X ι : Type*} {k n : ℕ} {U : Finset ι}
    (C : SourceStageClipCell U) (low high : Fin k → ℤ) (d : ι → Fin k → ℤ)
    (rows : SourceStageRows X k n) (allowed : ℤ → Prop) (envelope : ℝ)
    (hm : ∀ m, allowed m → 0 ≤ m ∧ (m : ℝ) ≤ envelope)
    (i : Fin n) (B : List SourceStageEndpoint) (W : ℝ)
    (hW : envelope * sourceStageBoxRowRadius (rows.row i) low high ≤ W) :
    ({ rows with clip := fun _ m => sourceStageAlignedBoxCell C low high d m }).hasWidth allowed i B W := by
  obtain ⟨S, hS⟩ := sourceStageClipCell_nonempty C
  let original : SourceStageRows X k n := { rows with clip := fun _ m => sourceStageIntegerBox low high m }
  apply sourceStage_shifted_clip_width original (sourceStageOffset d S)
    (fun _ m => sourceStageAlignedBoxCell C low high d m) ?_ ?_ B
  · intro x m
    simpa only [sourceStageAlignedBoxCell, original, sourceStageOffset, Finset.smul_sum] using
      sourceStage_clip_cell_subset (sourceStageIntegerBox low high m) (fun a => m • d a)
        C.val (sourceStageClipCell_nonempty C) S hS
  · refine ⟨fun _ => 0, rows.row i (fun j => ((low j : ℝ) + high j) / 2), ?_⟩
    intro x m ha z hz
    rw [sub_zero]
    exact (sourceStage_box_row_radius (rows.row i) low high m (hm m ha).1 z hz).trans
      ((mul_le_mul_of_nonneg_right (hm m ha).2 (sourceStageBoxRowRadius_nonneg _ _ _)).trans hW)

end Erdos269Proof

end

/- Inlined local module SourcePolarityStage. -/
section




/-! Enumerate the independent active rows as the initial bands of a source stage. -/

open scoped BigOperators

namespace Erdos269Proof

noncomputable def sourceStagePolarBands {R : Type*} {n : ℕ} {I : Finset R}
    (index : Fin n ≃ I) (positive : R → Prop) (tag : R → GateBoundary)
    (scale : R → ℝ) : SourceStageBands n := by
  classical
  exact fun j =>
    let endpoint : SourceStageEndpoint := ⟨false, tag (index j), scale (index j)⟩
    [if positive (index j) then endpoint else endpoint.complement]

noncomputable def sourceStagePolarSign {R : Type*} {n : ℕ} {I : Finset R}
    (index : Fin n ≃ I) (positive : R → Prop) : ℤ := by
  classical
  exact ∏ j, if positive (index j) then 1 else -1

theorem polarizedBasis_eq_sourceStageBandProduct {R : Type*} {n : ℕ} (I : Finset R)
    (index : Fin n ≃ I) (positive : R → Prop) (tag : R → GateBoundary)
    (scale value : R → ℝ) (m : ℝ) :
    polarizedBasis I positive (fun i => upperCondition (tag i) (m * scale i) (value i)) =
      sourceStagePolarSign index positive * sourceStageBandProduct
        (sourceStagePolarBands index positive tag scale) (fun j => value (index j)) m := by
  classical
  unfold polarizedBasis sourceStagePolarSign sourceStageBandProduct
  rw [← Finset.prod_mul_distrib, ← Finset.prod_coe_sort]
  symm
  apply Fintype.prod_equiv index
  intro j
  let a : SourceStageEndpoint := ⟨false, tag (index j), scale (index j)⟩
  have ha : a.holds (value (index j)) m = upperCondition (tag (index j))
      (m * scale (index j)) (value (index j)) := rfl
  have hsingleton (b : SourceStageEndpoint) : sourceStageBandValue [b] (value (index j)) m =
      predicateBit (b.holds (value (index j)) m) := by
    simp [sourceStageBandValue, sourceStageBandHolds]
  by_cases h : positive (index j)
  · simp [sourceStagePolarBands, h, hsingleton, ← ha, a, polarizedRow]
  · have hcomp : a.complement.holds (value (index j)) m ↔
        ¬ upperCondition (tag (index j)) (m * scale (index j)) (value (index j)) := by
      rw [SourceStageEndpoint.holds_complement, ha]
    change (if positive (index j) then 1 else -1) *
        sourceStageBandValue [if positive (index j) then a else a.complement] (value (index j)) m = _
    simp only [ite_eq_right h, hsingleton, hcomp, polarizedRow, neg_one_mul]
    by_cases hgate : upperCondition (tag (index j)) (m * scale (index j)) (value (index j)) <;>
      simp [predicateBit, hgate]

noncomputable def sourceBasisEnumeration {R : Type*} {k : ℕ} (I : Finset R)
    (rows : R → (Fin k → ℝ) →ₗ[ℝ] ℝ) (hI : Function.Bijective (sourceRowMap rows I)) :
    Fin k ≃ I := by
  classical
  have hcard := (LinearEquiv.ofBijective (sourceRowMap rows I) hI).finrank_eq
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hcard
  exact (finCongr hcard).trans (Fintype.equivFin I).symm

def sourceStagePolarRows {R X : Type*} {k n : ℕ} {I : Finset R} (index : Fin n ≃ I)
    (rows : R → (Fin k → ℝ) →ₗ[ℝ] ℝ) (base : R → X → ℝ) (own : R → ℝ)
    (clip : X → ℤ → Finset (Fin k → ℤ)) : SourceStageRows X k n where
  row j := rows (index j)
  base j := base (index j)
  own j := own (index j)
  clip := clip

theorem polarizedBasis_eq_sourceStageAlignedCount {R X : Type*} {k n : ℕ} (I : Finset R)
    (index : Fin n ≃ I) (positive : R → Prop) (tag : R → GateBoundary)
    (rows : R → (Fin k → ℝ) →ₗ[ℝ] ℝ) (base : R → X → ℝ) (own scale : R → ℝ)
    (clip : X → ℤ → Finset (Fin k → ℤ)) (masks : SourceStageMasks X)
    (x : X) (h m e : ℤ) (d : Fin k → ℤ) :
    sourceStageMaskValue masks x (h + m * e) m *
      (∑ z ∈ clip x m, polarizedBasis I positive (fun i => upperCondition (tag i)
        (base i x + own i * ((h + m * e : ℤ) : ℝ) + (m : ℝ) * scale i)
        (rows i (fun j => ((z + m • d) j : ℝ))))) =
      sourceStagePolarSign index positive * sourceStageAlignedCount
        (sourceStagePolarRows index rows base own clip) masks
        (sourceStagePolarBands index positive tag scale) x h m e d := by
  classical
  have hrewrite (z : Fin k → ℤ) :
      (fun i => upperCondition (tag i) (base i x + own i * ((h + m * e : ℤ) : ℝ) + (m : ℝ) * scale i)
        (rows i (fun j => ((z + m • d) j : ℝ)))) =
      (fun i => upperCondition (tag i) ((m : ℝ) * scale i)
        (rows i (fun j => ((z + m • d) j : ℝ)) - base i x - own i * ((h + m * e : ℤ) : ℝ))) := by
    funext i
    apply propext
    cases tag i <;> simp only [upperCondition] <;> constructor <;> intro ht <;> linarith
  have hterm (z : Fin k → ℤ) : polarizedBasis I positive (fun i => upperCondition (tag i)
      (base i x + own i * ((h + m * e : ℤ) : ℝ) + (m : ℝ) * scale i)
      (rows i (fun j => ((z + m • d) j : ℝ)))) =
      sourceStagePolarSign index positive * sourceStageBandProduct
        (sourceStagePolarBands index positive tag scale)
        (fun j => (sourceStagePolarRows index rows base own clip).raw j x (z + m • d) (h + m * e)) m := by
    rw [hrewrite z]
    exact polarizedBasis_eq_sourceStageBandProduct I index positive tag scale
      (fun i => rows i (fun j => ((z + m • d) j : ℝ)) - base i x - own i * ((h + m * e : ℤ) : ℝ)) m
  unfold sourceStageAlignedCount
  simp only [hterm, ← Finset.mul_sum, sourceStagePolarRows]
  ac_rfl

end Erdos269Proof

end

/- Inlined local module SourcePolarityPlanData. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Read the frozen packet as a signed list of square, clipped source-stage components. -/
namespace Erdos269Proof

open scoped BigOperators

structure SourceFrozenPolarData (X F P R : Type*) (k : ℕ)
    [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P] where
  normals : R → (Fin k → ℝ) →L[ℝ] ℝ
  forms : R → SourceChamberForm P
  tag : R → GateBoundary
  time : F →ₗ[ℝ] ℝ
  phase : F →ₗ[ℝ] P
  embed : X → F
  low : Fin k → ℤ
  high : Fin k → ℤ
  amplifier : ℕ
  shift : R → ℝ
  height : (Fin k → ℝ) →L[ℝ] ℝ
  integrality : SourceStageMasks X
  inherited : List (SourceStageFrozenGuard F)

namespace SourceFrozenPolarData

variable {X F P R ι : Type*} {k : ℕ}
  [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype R] [DecidableEq R]

variable (D : SourceFrozenPolarData X F P R k)

abbrev Basis := ↥(sourceActiveRowBases D.normals)

noncomputable def basisIndex (I : D.Basis) : Fin k ≃ I.val :=
  sourceBasisEnumeration I.val (fun j => (D.normals j).toLinearMap)
    ((mem_sourceActiveRowBases D.normals).mp I.property)

def baseLinear (j : R) : F →ₗ[ℝ] ℝ :=
  (D.forms j).time • D.time + (D.forms j).phase.toLinearMap.comp D.phase

omit [Fintype R] [DecidableEq R] in
theorem baseLinear_apply (j : R) (x : F) :
    D.baseLinear j x = (D.forms j).horizontal (D.time x) (D.phase x) := rfl

def parentGate (j : R) : SourceStageGate X k :=
  ⟨(D.normals j).toLinearMap, fun x => D.baseLinear j (D.embed x), (D.forms j).own,
    (D.forms j).scale, D.tag j⟩

def parentMasks : SourceStageMasks X :=
  sourceStageSeparateMasks D.embed D.integrality D.inherited

noncomputable def parentChart : SourceStageRawChart X k :=
  ⟨(Finset.univ : Finset R).toList.map D.parentGate, D.parentMasks,
    fun _ _ m => sourceStageIntegerBox D.low D.high m⟩

def lowScaled : Fin k → ℤ := (D.amplifier : ℤ) • D.low

def highScaled : Fin k → ℤ := (D.amplifier : ℤ) • D.high

def positive (I : D.Basis) (j : R) : Prop :=
  0 < D.height (sourceRay (fun t => (D.normals t).toLinearMap) I.val j)

noncomputable def polarBands (I : D.Basis) : SourceStageBands k :=
  sourceStagePolarBands (D.basisIndex I) (D.positive I) D.tag
    (fun j => (D.forms j).scale * (D.amplifier : ℝ))

noncomputable def polarRows (I : D.Basis) (clip : X → ℤ → Finset (Fin k → ℤ)) :
    SourceStageRows X k k :=
  sourceStagePolarRows (D.basisIndex I) (fun j => (D.normals j).toLinearMap)
    (fun j x => D.baseLinear j (D.embed x)) (fun j => (D.forms j).own) clip

noncomputable def polarNormal (I : D.Basis) : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
  (LinearEquiv.ofBijective (sourceRowMap (fun j => (D.normals j).toLinearMap) I.val)
    ((mem_sourceActiveRowBases D.normals).mp I.property)).trans
      (LinearEquiv.funCongrLeft ℝ ℝ (D.basisIndex I))

omit [DecidableEq R] in
theorem polarNormal_apply (I : D.Basis) (clip : X → ℤ → Finset (Fin k → ℤ)) (z : Fin k → ℝ) (j : Fin k) :
    D.polarNormal I z j = (D.polarRows I clip).row j z := rfl

noncomputable def vertexGuards (I : D.Basis) : List (SourceStageFrozenGuard F) :=
  sourceFrozenVertexGuards D.normals D.time D.phase D.forms D.amplifier D.shift I.val

def amplifiedIntegrality : SourceStageMasks X :=
  D.integrality.map (fun f x h m => f x h ((D.amplifier : ℤ) * m))

noncomputable def polarGuards (I : D.Basis) : List (SourceStageFrozenGuard F) :=
  D.inherited.map (·.translate (D.amplifier : ℤ)) ++ D.vertexGuards I

noncomputable def polarMasks (I : D.Basis) : SourceStageMasks X :=
  sourceStageSeparateMasks D.embed D.amplifiedIntegrality (D.polarGuards I)

theorem polarMasks_value (I : D.Basis) (x : X) (h m : ℤ) :
    sourceStageMaskValue (D.polarMasks I) x h m =
      predicateBit (∀ g ∈ D.vertexGuards I, g.holds (D.embed x) m) *
        sourceStageMaskValue D.parentMasks x h ((D.amplifier : ℤ) * m) := by
  simp only [polarMasks, amplifiedIntegrality, polarGuards, parentMasks, sourceStageMaskValue,
    sourceStageSeparateMasks, List.forall_mem_append, List.forall_mem_map,
    SourceStageFrozenGuard.translate_holds, ← predicateBit_and]
  ac_rfl

noncomputable def clippedRows {U : Finset ι} (I : D.Basis) (C : SourceStageClipCell U)
    (d : ι → Fin k → ℤ) : SourceStageRows X k k :=
  D.polarRows I (fun _ m => sourceStageAlignedBoxCell C D.lowScaled D.highScaled d m)

noncomputable def clippedSign {U : Finset ι} (I : D.Basis) (C : SourceStageClipCell U) : ℤ :=
  (-1 : ℤ) ^ (C.val.card + 1) * sourceStagePolarSign (D.basisIndex I) (D.positive I)

-- The raw count and the frozen packet use the same cutoffs, including all zero-slack conventions.
omit [Fintype R] [DecidableEq R] in
private theorem parentGate_holds (j : R) (x : X) (z : Fin k → ℤ) (h m : ℤ) :
    (D.parentGate j).holds x z h m ↔
      upperCondition (D.tag j) ((D.forms j).value (D.time (D.embed x)) (D.phase (D.embed x))
        (h : ℝ) (m : ℝ)) (D.normals j (fun i => (z i : ℝ))) := by
  unfold parentGate SourceStageGate.holds sourceRowValue SourceChamberForm.value
  dsimp only
  rw [D.baseLinear_apply]
  simp only [ContinuousLinearMap.coe_coe]
  cases D.tag j <;> simp only [upperCondition] <;> constructor <;> intro hh <;> linarith

omit [Fintype R] [DecidableEq R] in
private theorem source_polar_scale (j : R) (x : X) (h m : ℤ) :
    (D.forms j).value (D.time (D.embed x)) (D.phase (D.embed x)) (h : ℝ)
        ((D.amplifier : ℝ) * (m : ℝ)) =
      D.baseLinear j (D.embed x) + (D.forms j).own * (h : ℝ) +
        (m : ℝ) * ((D.forms j).scale * (D.amplifier : ℝ)) := by
  rw [D.baseLinear_apply]
  unfold SourceChamberForm.value
  ring

/-- A checked frozen corner for the original chart and the actual shared source reindexing. -/
abbrev Corner (U : Finset ι) (e : ι → ℤ) (d : ι → Fin k → ℤ)
    (S : Finset ι) (x : X) (h m : ℤ) :=
  SourceFrozenChamberCorner D.normals D.forms D.time D.phase (D.embed x)
    (h + m * sourceStageOffset e S) m D.amplifier D.tag (fun z j => (z j : ℝ))
    (sourceStageIntegerBox D.lowScaled D.highScaled m) (fun a => m • d a)
    U.powerset S (∀ f ∈ D.parentMasks, f x (h + m * sourceStageOffset e S) ((D.amplifier : ℤ) * m))
    D.shift D.height

theorem aligned_count {U : Finset ι} (e : ι → ℤ) (d : ι → Fin k → ℤ)
    (S : Finset ι) (x : X) (h m : ℤ) (corner : D.Corner U e d S x h m) :
    D.parentChart.count x (h + m * sourceStageOffset e S) ((D.amplifier : ℤ) * m) =
      ∑ I : D.Basis, ∑ C : SourceStageClipCell U,
        D.clippedSign I C * sourceStageAlignedCount (D.clippedRows I C d)
          (D.polarMasks I) (D.polarBands I) x h m (sourceStageOffset e S) (sourceStageOffset d S) := by
  classical
  let H := h + m * sourceStageOffset e S
  let M := (D.amplifier : ℤ) * m
  let raw (j : R) := (D.forms j).value (D.time (D.embed x)) (D.phase (D.embed x))
    (H : ℝ) ((D.amplifier : ℝ) * (m : ℝ))
  let inside (z : Fin k → ℤ) (j : R) := upperCondition (D.tag j) (raw j)
    (D.normals j (fun i => (z i : ℝ)))
  have hgates (z : Fin k → ℤ) : (∀ g ∈ D.parentChart.gates, g.holds x z H M) ↔ ∀ j, inside z j := by
    simp only [parentChart, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, true_implies,
      parentGate_holds, inside, raw, M, Int.cast_mul, Int.cast_natCast]
  have hparent :
      D.parentChart.count x H M = sourceStageMaskValue D.parentMasks x H M *
        ∑ z ∈ sourceStageIntegerBox D.lowScaled D.highScaled m, predicateBit (∀ j, inside z j) := by
    unfold SourceStageRawChart.count
    change _ * (∑ z ∈ sourceStageIntegerBox D.low D.high M, _) = _
    rw [sourceStage_integer_box_scaled D.low D.high]
    congr 1
    exact Finset.sum_congr rfl (fun z _ => (sourceStageGate_product_eq _ _ _ _ _).trans
      (congrArg predicateBit (propext (hgates z))))
  change D.parentChart.count x H M = _
  rw [hparent, sourceStageMaskValue]
  have hp := corner.signed_count
  change _ = ∑ I ∈ sourceActiveRowBases D.normals,
    predicateBit (∀ g ∈ sourceFrozenVertexGuards D.normals D.time D.phase D.forms D.amplifier D.shift I,
      g.holds (D.embed x) m) *
      (predicateBit (∀ f ∈ D.parentMasks, f x H M) *
        (∑ z ∈ commonSourceClip (sourceStageIntegerBox D.lowScaled D.highScaled m)
          (fun a => m • d a) U.powerset,
          polarizedBasis I (fun j => 0 < D.height (sourceRay (fun i => (D.normals i).toLinearMap) I j))
            (inside (z + ∑ a ∈ S, m • d a)))) at hp
  rw [hp, ← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro I _
  change predicateBit (∀ g ∈ D.vertexGuards I, g.holds (D.embed x) m) *
    (sourceStageMaskValue D.parentMasks x H M *
      (∑ z ∈ commonSourceClip (sourceStageIntegerBox D.lowScaled D.highScaled m)
        (fun a => m • d a) U.powerset, polarizedBasis I.val (D.positive I)
          (inside (z + ∑ a ∈ S, m • d a)))) = _
  rw [sourceStage_aligned_box_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro C _
  let clip := fun (_ : X) m => sourceStageAlignedBoxCell C D.lowScaled D.highScaled d m
  have hc := polarizedBasis_eq_sourceStageAlignedCount I.val (D.basisIndex I) (D.positive I) D.tag
    (fun i => (D.normals i).toLinearMap) (fun i y => D.baseLinear i (D.embed y))
    (fun i => (D.forms i).own) (fun i => (D.forms i).scale * (D.amplifier : ℝ))
    clip (D.polarMasks I) x h m (sourceStageOffset e S) (sourceStageOffset d S)
  change _ = sourceStagePolarSign (D.basisIndex I) (D.positive I) *
    sourceStageAlignedCount (D.clippedRows I C d) (D.polarMasks I) (D.polarBands I) x h m
      (sourceStageOffset e S) (sourceStageOffset d S) at hc
  simp only [clippedSign, mul_assoc, ← hc]
  rw [D.polarMasks_value]
  have hshift : (∑ a ∈ S, m • d a) = m • sourceStageOffset d S := by
    rw [sourceStageOffset, Finset.smul_sum]
  simp only [inside, raw, D.source_polar_scale, hshift, H, M, clip, ContinuousLinearMap.coe_coe]
  ac_rfl

end SourceFrozenPolarData

end Erdos269Proof

end

/- Inlined local module SourceStageChartPolarData. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Every gate of the actual homogeneous continued chart enters its frozen polar data. -/

namespace Erdos269Proof

open scoped BigOperators

section Physical

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {k : ℕ}

noncomputable def SourceStageGate.physicalForm (g : SourceStageGate X k)
    (L : E →ₗ[ℝ] ℝ) (time : E →L[ℝ] ℝ) (direction : E) :
    SourceChamberForm time.toLinearMap.ker :=
  ⟨L direction, (L.comp time.toLinearMap.ker.subtype).toContinuousLinearMap, g.own, g.scale⟩

theorem SourceStageGate.physicalForm_horizontal (g : SourceStageGate X k)
    (L : E →ₗ[ℝ] ℝ) (time : E →L[ℝ] ℝ) (direction : E) (hdir : time direction = 1) (x : E) :
    (g.physicalForm L time direction).horizontal (time x) (sourceChamberPhaseCoordinate time direction hdir x) =
      L x := by
  change L direction * time x + L (x - (time x) • direction) = L x
  simp only [map_sub, map_smul, smul_eq_mul]
  ring

noncomputable def SourceStageRawChart.frozenPolarData (chart : SourceStageRawChart X k)
    (time : E →L[ℝ] ℝ) (direction : E) (hdir : time direction = 1) (embed : X → E)
    (linear : Fin chart.gates.length → E →ₗ[ℝ] ℝ)
    (low high : Fin k → ℤ) (integrality : SourceStageMasks X) (frozen : List (SourceStageFrozenGuard E))
    (amp : ℕ) (shift : Fin chart.gates.length → ℝ) (height : (Fin k → ℝ) →L[ℝ] ℝ) :
    SourceFrozenPolarData X E time.toLinearMap.ker (Fin chart.gates.length) k where
  normals i := (chart.gates.get i).row.toContinuousLinearMap
  forms i := (chart.gates.get i).physicalForm (linear i) time direction
  tag i := (chart.gates.get i).boundary
  time := time.toLinearMap
  phase := sourceChamberPhaseCoordinate time direction hdir
  embed := embed
  low := low
  high := high
  amplifier := amp
  shift := shift
  height := height
  integrality := integrality
  inherited := frozen

theorem SourceStageRawChart.frozenPolarData_parentGate (chart : SourceStageRawChart X k)
    (time : E →L[ℝ] ℝ) (direction : E) (hdir : time direction = 1) (embed : X → E)
    (linear : Fin chart.gates.length → E →ₗ[ℝ] ℝ)
    (low high : Fin k → ℤ) (integrality : SourceStageMasks X) (frozen : List (SourceStageFrozenGuard E))
    (amp : ℕ) (shift : Fin chart.gates.length → ℝ) (height : (Fin k → ℝ) →L[ℝ] ℝ)
    (hbase : ∀ i x, (chart.gates.get i).base x = linear i (embed x)) (i : Fin chart.gates.length) :
    (chart.frozenPolarData time direction hdir embed linear low high integrality frozen amp shift height).parentGate i =
      chart.gates.get i := by
  let D := chart.frozenPolarData time direction hdir embed linear low high integrality frozen amp shift height
  have hb : (D.parentGate i).base = (chart.gates.get i).base := by
    funext x
    rw [show (D.parentGate i).base x = D.baseLinear i (D.embed x) from rfl, D.baseLinear_apply, hbase]
    exact (chart.gates.get i).physicalForm_horizontal (linear i) time direction hdir (embed x)
  change SourceStageGate.mk (chart.gates.get i).row _ (chart.gates.get i).own
      (chart.gates.get i).scale (chart.gates.get i).boundary = _
  rw [show (fun x => D.baseLinear i (D.embed x)) = (chart.gates.get i).base from hb]

theorem SourceStageRawChart.frozenPolarData_parent_count (chart : SourceStageRawChart X k)
    (time : E →L[ℝ] ℝ) (direction : E) (hdir : time direction = 1) (embed : X → E)
    (linear : Fin chart.gates.length → E →ₗ[ℝ] ℝ)
    (low high : Fin k → ℤ) (integrality : SourceStageMasks X) (frozen : List (SourceStageFrozenGuard E))
    (amp : ℕ) (shift : Fin chart.gates.length → ℝ) (height : (Fin k → ℝ) →L[ℝ] ℝ)
    (hbase : ∀ i x, (chart.gates.get i).base x = linear i (embed x))
    (hmasks : chart.masks = sourceStageSeparateMasks embed integrality frozen)
    (hbox : ∀ x h m, chart.points x h m = sourceStageIntegerBox low high m) (x : X) (h m : ℤ) :
    (chart.frozenPolarData time direction hdir embed linear low high integrality frozen amp shift height).parentChart.count x h m = chart.count x h m := by
  classical
  let D := chart.frozenPolarData time direction hdir embed linear low high integrality frozen amp shift height
  unfold SourceStageRawChart.count
  have hMask : D.parentChart.masks = chart.masks := hmasks.symm
  have hPoint : D.parentChart.points x h m = chart.points x h m := (hbox x h m).symm
  rw [hMask, hPoint]
  congr 1
  apply Finset.sum_congr rfl
  intro z hz
  rw [sourceStageGate_product_eq, sourceStageGate_product_eq]
  congr 1
  apply propext
  change (∀ g ∈ (Finset.univ : Finset (Fin chart.gates.length)).toList.map D.parentGate,
    g.holds x z h m) ↔ ∀ g ∈ chart.gates, g.holds x z h m
  simp only [List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, true_implies,
    show ∀ i, D.parentGate i = chart.gates.get i from
      chart.frozenPolarData_parentGate time direction hdir embed linear low high integrality frozen amp shift height hbase]
  constructor
  · intro all g hg
    obtain ⟨i, rfl⟩ := List.mem_iff_get.1 hg
    exact all i
  · intro all i
    exact all _ (List.get_mem _ _)

end Physical

end Erdos269Proof

end

/- Inlined local module SourceStageContinueClipped. -/
section




/-! Continued charts retain every old gate and carry a homogeneous finite ambient box. -/

namespace Erdos269Proof

def SourceStageGate.HasLinearBase {X F : Type*} [AddCommGroup F] [Module ℝ F] {k : ℕ}
    (g : SourceStageGate X k) (embed : X → F) : Prop :=
  ∃ base : F →ₗ[ℝ] ℝ, ∀ x, g.base x = base (embed x)

theorem SourceStageGate.pullback_hasLinearBase {X F : Type*} [AddCommGroup F] [Module ℝ F]
    {k l q : ℕ} (g : SourceStageGate X k) (embed : X → F)
    (hg : g.HasLinearBase embed) (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ)) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (base : X → Fin q → ℚ) (own scale : Fin q → ℚ) (P : F →ₗ[ℝ] (Fin q → ℝ))
    (hP : ∀ x j, (base x j : ℝ) = P (embed x) j) :
    (g.pullback Q sectionMap basis base own scale).HasLinearBase embed := by
  obtain ⟨L, hL⟩ := hg
  refine ⟨L - g.row.comp ((realExtensionIntegerMap sectionMap).comp P), fun x => ?_⟩
  have heq : (fun j => (base x j : ℝ)) = P (embed x) := funext (hP x)
  simp only [SourceStageGate.pullback, LinearMap.sub_apply, LinearMap.comp_apply, heq, hL x]

noncomputable def SourceStageAffineFit.clippedChild {X : Type*} {k : ℕ}
    {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) (cap : List (SourceStageGate X k)) (B : ℤ) :
    SourceStageRawChart X fit.rank :=
  let next := fit.child
  let T := sourceStageFiberCoordinateMap fit.quotientMap fit.sectionMap fit.sectionRight fit.basis
  let radius := sourceStageBoxImageRadius T B
  ⟨next.gates ++ cap.map (fun g => g.pullback fit.quotientMap fit.sectionMap fit.basis fit.base fit.own fit.scale),
    next.masks, fun _ _ m => sourceStageIntegerBox (-radius) radius m⟩

theorem SourceStageAffineFit.clipped_child_count {X : Type*} {k : ℕ}
    {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) (cap : List (SourceStageGate X k)) (B : ℤ)
    (x : X) (h m : ℤ) (hd : domain x h m)
    (hcap : ∀ z, z ∈ chart.points x h m ↔ ∀ g ∈ cap, g.holds x z h m)
    (hbox : chart.points x h m ⊆ sourceStageIntegerBox (fun _ => -B) (fun _ => B) m) :
    (fit.clippedChild cap B).count x h m = chart.count x h m := by
  calc
    (fit.clippedChild cap B).count x h m = fit.child.count x h m :=
      (chart.quotient_explicit_clip_count fit.quotientMap fit.sectionMap fit.sectionRight fit.basis
        fit.base fit.own fit.scale x h m cap hcap (fit.clippedChild cap B).points
        (chart.quotient_subset_homogeneous_box fit.quotientMap fit.sectionMap fit.sectionRight fit.basis
          fit.base fit.own fit.scale x h m B hbox)).symm
    _ = chart.count x h m := fit.child_count x h m hd

theorem SourceStageAffineFit.clipped_child_all_gated_in_box {X : Type*} {k : ℕ}
    {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) (cap : List (SourceStageGate X k)) (B : ℤ)
    (x : X) (h m : ℤ)
    (hcap : ∀ z, z ∈ chart.points x h m ↔ ∀ g ∈ cap, g.holds x z h m)
    (hbox : chart.points x h m ⊆ sourceStageIntegerBox (fun _ => -B) (fun _ => B) m)
    (hi : integralRationalVector (fit.base x + h • fit.own + m • fit.scale))
    (c : Fin fit.rank → ℤ)
    (hg : ∀ g ∈ (fit.clippedChild cap B).gates, g.holds x c h m) :
    c ∈ (fit.clippedChild cap B).points x h m := by
  apply chart.quotient_subset_homogeneous_box fit.quotientMap fit.sectionMap fit.sectionRight fit.basis
    fit.base fit.own fit.scale x h m B hbox
  have hmem := chart.quotient_mem_points fit.quotientMap fit.sectionMap fit.sectionRight fit.basis
    fit.base fit.own fit.scale x h m c
  dsimp only at hmem
  apply hmem.mpr
  apply (hcap _).mpr
  intro g hgm
  have hmove := g.pullback_holds fit.quotientMap fit.sectionMap fit.sectionRight fit.basis
    fit.base fit.own fit.scale x h m c hi
  dsimp only at hmove
  apply hmove.mp
  apply hg
  exact List.mem_append.mpr (Or.inr (List.mem_map_of_mem hgm))

theorem SourceStageAffineFit.clipped_child_period {X : Type*} {k : ℕ}
    {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) (cap : List (SourceStageGate X k)) (B : ℤ)
    {Q P : ℕ} (hp : chart.masks.HasOwnPeriod Q) (hden : ∀ j, (fit.own j).den ∣ P) :
    (fit.clippedChild cap B).masks.HasOwnPeriod (Q * P) :=
  fit.child_own_period hp hden

theorem SourceStageAffineFit.clipped_child_linear_base {X F : Type*} [AddCommGroup F] [Module ℝ F]
    {k : ℕ} {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}
    (fit : SourceStageAffineFit chart domain) (cap : List (SourceStageGate X k)) (B : ℤ)
    (embed : X → F) (P : F →ₗ[ℝ] (Fin fit.q → ℝ)) (hP : ∀ x j, (fit.base x j : ℝ) = P (embed x) j)
    (hrow : ∀ g ∈ chart.gates, g.HasLinearBase embed) (hcap : ∀ g ∈ cap, g.HasLinearBase embed) :
    ∀ g ∈ (fit.clippedChild cap B).gates, g.HasLinearBase embed := by
  intro g hg
  let pull := fun (g : SourceStageGate X k) =>
    g.pullback fit.quotientMap fit.sectionMap fit.basis fit.base fit.own fit.scale
  change g ∈ chart.gates.map pull ++ cap.map pull at hg
  rw [← List.map_append] at hg
  obtain ⟨row, hrowMem, rfl⟩ := List.mem_map.mp hg
  have hlinear : row.HasLinearBase embed := by
    rcases List.mem_append.mp hrowMem with horig | hclip
    · exact hrow row horig
    · exact hcap row hclip
  exact row.pullback_hasLinearBase embed hlinear fit.quotientMap fit.sectionMap fit.basis
    fit.base fit.own fit.scale P hP

end Erdos269Proof

end

/- Inlined local module SourceStageFrozenTerminalLeaf. -/
section




/-! Terminalize a fitted chart while keeping integrality masks separate from affine guards. -/

namespace Erdos269Proof

def SourceStageAffineFit.asTerminal {X : Type*} {k : ℕ} {chart : SourceStageRawChart X k}
    {domain : SourceStageDomain X} (fit : SourceStageAffineFit chart domain) (small : fit.rank ≤ 1) :
    SourceStageTerminalFit chart domain where
  rank := fit.rank
  small := small
  q := fit.q
  quotientMap := fit.quotientMap
  sectionMap := fit.sectionMap
  sectionRight := fit.sectionRight
  basis := fit.basis
  base := fit.base
  intercept h m := h • fit.own + m • fit.scale
  exactGraph x h m hd z hz hg := by
    simpa only [add_assoc] using fit.exactGraph x h m hd z hz hg

namespace SourceStageTerminalFit

variable {X F : Type*} [AddCommGroup F] [Module ℝ F] {k : ℕ}
variable {chart : SourceStageRawChart X k} {domain : SourceStageDomain X}

noncomputable def frozenChildAt (fit : SourceStageTerminalFit chart domain)
    (cap : List (SourceStageGate X k)) (B : ℤ) (embed : X → F) (integrality : SourceStageMasks X)
    (frozen : List (SourceStageFrozenGuard F)) (h m : ℤ) : SourceStageRawChart X fit.rank :=
  let child := fit.clippedChildAt cap B h m
  ⟨child.gates ++ frozen.map (·.toGate embed),
    (fun x _ _ => integralRationalVector (fit.labelBase h m x)) :: integrality, child.points⟩

theorem frozenChildAt_all_gated_in_box (fit : SourceStageTerminalFit chart domain)
    (cap : List (SourceStageGate X k)) (B : ℤ) (embed : X → F) (integrality : SourceStageMasks X)
    (frozen : List (SourceStageFrozenGuard F)) (labelH labelM : ℤ) (x : X) (h m : ℤ)
    (z : Fin fit.rank → ℤ)
    (hold : ∀ g ∈ (fit.frozenChildAt cap B embed integrality frozen labelH labelM).gates, g.holds x z h m) :
    z ∈ (fit.frozenChildAt cap B embed integrality frozen labelH labelM).points x h m :=
  fit.clippedChildAt_all_gated_in_box cap B labelH labelM x h m z
    (fun g hg => hold g (List.mem_append.mpr (Or.inl hg)))

theorem frozenChildAt_count (fit : SourceStageTerminalFit chart domain)
    (cap : List (SourceStageGate X k)) (B : ℤ) (embed : X → F) (integrality : SourceStageMasks X)
    (frozen : List (SourceStageFrozenGuard F)) (hmasks : chart.masks = sourceStageSeparateMasks embed integrality frozen)
    (x : X) (h m : ℤ) (hd : domain x h m)
    (hcap : ∀ z, z ∈ chart.points x h m ↔ ∀ g ∈ cap, g.holds x z h m)
    (hbox : chart.points x h m ⊆ sourceStageIntegerBox (fun _ => -B) (fun _ => B) m) :
    (fit.frozenChildAt cap B embed integrality frozen h m).count x h m = chart.count x h m := by
  let child := fit.clippedChildAt cap B h m
  let masked : SourceStageMasks X := (fun x _ _ => integralRationalVector (fit.labelBase h m x)) :: integrality
  have hm : child.masks = sourceStageSeparateMasks embed masked frozen := by
    rw [show child.masks = _ from fit.clippedChildAt_masks cap B h m, hmasks]; rfl
  calc
    _ = SourceStageRawChart.count ⟨child.gates, sourceStageSeparateMasks embed masked frozen, child.points⟩ x h m :=
      (sourceStage_count_move_frozen_guards embed child.gates masked frozen child.points x h m).symm
    _ = child.count x h m := by rw [← hm]
    _ = _ := fit.clippedChildAt_count cap B x h m hd hcap hbox

theorem frozenChildAt_gate_affine (fit : SourceStageTerminalFit chart domain)
    (cap : List (SourceStageGate X k)) (B : ℤ) (embed : X → F) (integrality : SourceStageMasks X)
    (frozen : List (SourceStageFrozenGuard F)) (h m : ℤ) (P : F →ₗ[ℝ] (Fin fit.q → ℝ))
    (hP : ∀ x j, (fit.base x j : ℝ) = P (embed x) j)
    (hrow : ∀ g ∈ chart.gates ++ cap, g.HasLinearBase embed) :
    ∀ g ∈ (fit.frozenChildAt cap B embed integrality frozen h m).gates,
      ∃ (L : F →ₗ[ℝ] ℝ) (c : ℝ), ∀ x, g.base x = L (embed x) + c := by
  intro g hg
  rcases List.mem_append.mp hg with hold | hfrozen
  · apply fit.clippedChildAt_gate_affine cap B h m embed P hP _ g hold
    intro row hrow'
    obtain ⟨L, hL⟩ := hrow row hrow'
    exact ⟨L, 0, fun x => by simpa only [add_zero] using hL x⟩
  · obtain ⟨guard, _, rfl⟩ := List.mem_map.mp hfrozen
    exact ⟨-guard.linear, -guard.offsetTerm, fun x => by simp [SourceStageFrozenGuard.toGate, add_comm]⟩

end SourceStageTerminalFit

end Erdos269Proof

end

/- Inlined local module SourceStagePreparedLeaf. -/
section



/-! Use the actual stopped forecast to construct the exact chart saved at that leaf. -/

namespace Erdos269Proof

inductive SourceStagePreparedLeaf {X F : Type*} [AddCommGroup F] [Module ℝ F] {k : ℕ}
    (chart : SourceStageRawChart X k) (outer : Set X) (M U : ℕ) (A H : ℤ)
    (embed : X → F) (cap : List (SourceStageGate X k)) (B : ℤ)
    (integrality : SourceStageMasks X) (frozen : List (SourceStageFrozenGuard F))
    (Q : ℕ) (Dmax : ℝ) (sparse : Prop) : RecursiveSourceChart X → Prop
  | sparse (hs : sparse) : SourceStagePreparedLeaf chart outer M U A H embed cap B integrality frozen Q Dmax sparse
      (.deferred k chart)
  | ratio (f : SourceStageLongLabel → ℚ)
      (h : ∀ w : SourceStageForecastWitness chart outer M U A H, (w.short : ℚ) = f w.long * (w.μ : ℚ)) :
      SourceStagePreparedLeaf chart outer M U A H embed cap B integrality frozen Q Dmax sparse (.deferred k chart)
  | terminal (fit : SourceStageTerminalFit chart (sourceStageForecastDomain outer M U A H))
      (D : ℕ) (hD : 0 < D) (hDmax : (D : ℝ) ≤ Dmax)
      (P : F →ₗ[ℝ] (Fin fit.q → ℝ)) (hP : ∀ x j, (fit.base x j : ℝ) = P (embed x) j)
      (hbaseDen : ∀ x j, (fit.base x j).den ∣ D)
      (affineGates : ∀ h m g, g ∈ (fit.frozenChildAt cap B embed integrality frozen h m).gates →
        ∃ (L : F →ₗ[ℝ] ℝ) (c : ℝ), ∀ x, g.base x = L (embed x) + c) :
      SourceStagePreparedLeaf chart outer M U A H embed cap B integrality frozen Q Dmax sparse
        (.terminal fit.rank fit.small (fit.frozenChildAt cap B embed integrality frozen))
  | continued (fit : SourceStageAffineFit chart (sourceStageForecastDomain outer M U A H))
      (large : 1 < fit.rank) (D : ℕ) (hD : 0 < D) (hDmax : (D : ℝ) ≤ Dmax)
      (P : F →ₗ[ℝ] (Fin fit.q → ℝ)) (hP : ∀ x j, (fit.base x j : ℝ) = P (embed x) j)
      (hbaseDen : ∀ x j, (fit.base x j).den ∣ D)
      (period : ℕ) (hp : 0 < period) (hbound : period ≤ D * (4 * M * U))
      (hownDen : ∀ j, (fit.own j).den ∣ period)
      (hnewPeriod : 0 < Q * period) (hnewOwn : (fit.clippedChild cap B).masks.HasOwnPeriod (Q * period))
      (hlinear : ∀ g ∈ (fit.clippedChild cap B).gates, g.HasLinearBase embed)
      (hmasks : (fit.clippedChild cap B).masks = sourceStageSeparateMasks embed
        ((fun x (h m : ℤ) => integralRationalVector (fit.base x + h • fit.own + m • fit.scale)) :: integrality)
        frozen) :
      SourceStagePreparedLeaf chart outer M U A H embed cap B integrality frozen Q Dmax sparse
        (.continued fit.rank (fit.clippedChild cap B))

theorem sourceStage_prepare_lifted_forecast_leaf {X F : Type*} [AddCommGroup F] [Module ℝ F] {k : ℕ}
    (chart : SourceStageRawChart X k) (outer : Set X) (M U : ℕ) (A H : ℤ)
    (embed : X → F) (cap : List (SourceStageGate X k)) (B : ℤ)
    (integrality : SourceStageMasks X) (frozen : List (SourceStageFrozenGuard F))
    (Q : ℕ) (hQ : 0 < Q) (hp : integrality.HasOwnPeriod Q) (Dmax : ℝ) (sparse : Prop)
    (hmasks : chart.masks = sourceStageSeparateMasks embed integrality frozen)
    (hrow : ∀ g ∈ chart.gates ++ cap, g.HasLinearBase embed)
    (hcap : ∀ x h m, sourceStageForecastDomain outer M U A H x h m →
      (∀ z, z ∈ chart.points x h m ↔ ∀ g ∈ cap, g.holds x z h m) ∧
      (chart.points x h m ⊆ sourceStageIntegerBox (fun _ => -B) (fun _ => B) m)) :
    let domain := sourceStageForecastDomain outer M U A H
    (sparse ∨ ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ Dmax ∧
      ((∃ fit : SourceStageTerminalFit chart domain,
        (∃ P : F →ₗ[ℝ] (Fin fit.q → ℝ), ∀ x j, (fit.base x j : ℝ) = P (embed x) j) ∧
        ∀ x j, (fit.base x j).den ∣ D) ∨
      (∃ fit : SourceStageAffineFit chart domain,
        (∃ P : F →ₗ[ℝ] (Fin fit.q → ℝ), ∀ x j, (fit.base x j : ℝ) = P (embed x) j) ∧
        (∀ x j, (fit.base x j).den ∣ D) ∧
        ∃ period : ℕ, 0 < period ∧ period ≤ D * (4 * M * U) ∧ ∀ j, (fit.own j).den ∣ period) ∨
      (∃ f : SourceStageLongLabel → ℚ, ∀ w : SourceStageForecastWitness chart outer M U A H,
        (w.short : ℚ) = f w.long * (w.μ : ℚ)))) →
    ∃ out : RecursiveSourceChart X, out.continuedRanksBelow k ∧
      SourceStagePreparedLeaf chart outer M U A H embed cap B integrality frozen Q Dmax sparse out ∧
      ∀ x h m, domain x h m → chart.count x h m = out.count x h m := by
  dsimp only
  intro hcase
  let domain := sourceStageForecastDomain outer M U A H
  let prepared := SourceStagePreparedLeaf chart outer M U A H embed cap B integrality frozen Q Dmax sparse
  have emit (fit : SourceStageTerminalFit chart domain) (D : ℕ) (hD : 0 < D) (hDmax : (D : ℝ) ≤ Dmax)
      (P : F →ₗ[ℝ] (Fin fit.q → ℝ)) (hP : ∀ x j, (fit.base x j : ℝ) = P (embed x) j)
      (hden : ∀ x j, (fit.base x j).den ∣ D) :
      ∃ out : RecursiveSourceChart X, out.continuedRanksBelow k ∧ prepared out ∧
        ∀ x h m, domain x h m → chart.count x h m = out.count x h m := by
    refine ⟨.terminal fit.rank fit.small (fit.frozenChildAt cap B embed integrality frozen), trivial, ?_, ?_⟩
    · exact .terminal fit D hD hDmax P hP hden
        (fun h m => fit.frozenChildAt_gate_affine cap B embed integrality frozen h m P hP hrow)
    · intro x h m hd
      exact (fit.frozenChildAt_count cap B embed integrality frozen hmasks x h m hd
        (hcap x h m hd).1 (hcap x h m hd).2).symm
  rcases hcase with hs | ⟨D, hD, hDmax, (⟨fit, ⟨P, hP⟩, hden⟩ | ⟨fit, ⟨P, hP⟩, hden, per, hper, hbound, hown⟩ | ⟨f, hf⟩)⟩
  · exact ⟨.deferred k chart, trivial, .sparse hs, fun _ _ _ _ => rfl⟩
  · exact emit fit D hD hDmax P hP hden
  · by_cases hsmall : fit.rank ≤ 1
    · exact emit (fit.asTerminal hsmall) D hD hDmax P hP hden
    have hp' : chart.masks.HasOwnPeriod Q := by
      rw [hmasks]
      exact sourceStage_separate_masks_own_period embed integrality frozen hp
    have hlinear := fit.clipped_child_linear_base cap B embed P hP
      (fun g hg => hrow g (List.mem_append.mpr (Or.inl hg)))
      (fun g hg => hrow g (List.mem_append.mpr (Or.inr hg)))
    have hsplit := sourceStage_quotient_retains_frozen_masks chart embed integrality frozen hmasks
      fit.quotientMap fit.sectionMap fit.sectionRight fit.basis fit.base fit.own fit.scale
    refine ⟨.continued fit.rank (fit.clippedChild cap B), fit.fewer, ?_, ?_⟩
    · exact .continued fit (lt_of_not_ge hsmall) D hD hDmax P hP hden per hper hbound hown
        (Nat.mul_pos hQ hper) (fit.clipped_child_period cap B hp' hown) hlinear hsplit
    · intro x h m hd
      exact (fit.clipped_child_count cap B x h m hd (hcap x h m hd).1 (hcap x h m hd).2).symm
  · exact ⟨.deferred k chart, trivial, .ratio f hf, fun _ _ _ _ => rfl⟩

end Erdos269Proof

end

/- Inlined local module SourceStageContinuedData. -/
section


/-! The exact fitted child certifies the geometry and period needed by the next source stage. -/

namespace Erdos269Proof

structure SourceStageContinuedData {X F : Type*} [AddCommGroup F] [Module ℝ F] {k : ℕ}
    (chart : SourceStageRawChart X k) (embed : X → F) where
  low : Fin k → ℤ
  high : Fin k → ℤ
  points : ∀ x h m, chart.points x h m = sourceStageIntegerBox low high m
  linear : ∀ g ∈ chart.gates, g.HasLinearBase embed
  integrality : SourceStageMasks X
  frozen : List (SourceStageFrozenGuard F)
  masks : chart.masks = sourceStageSeparateMasks embed integrality frozen
  period : ℕ
  positive_period : 0 < period
  own_period : integrality.HasOwnPeriod period

theorem SourceStageMasks.HasOwnPeriod.left {X : Type*} {a b : SourceStageMasks X} {Q : ℕ}
    (h : SourceStageMasks.HasOwnPeriod (a ++ b) Q) : a.HasOwnPeriod Q :=
  fun f hf => h f (List.mem_append.mpr (Or.inl hf))

theorem SourceStagePreparedLeaf.continued_data {X F : Type*} [AddCommGroup F] [Module ℝ F]
    {k l : ℕ} {chart : SourceStageRawChart X k} {outer : Set X} {M U : ℕ} {A H : ℤ}
    {embed : X → F} {cap : List (SourceStageGate X k)} {B : ℤ}
    {integrality : SourceStageMasks X} {frozen : List (SourceStageFrozenGuard F)}
    {Q : ℕ} {Dmax : ℝ} {sparse : Prop} {child : SourceStageRawChart X l}
    (leaf : SourceStagePreparedLeaf chart outer M U A H embed cap B integrality frozen Q Dmax sparse (.continued l child)) :
    ∃ data : SourceStageContinuedData child embed, 1 < l ∧ data.frozen = frozen ∧
      data.integrality.length = integrality.length + 1 ∧
      (data.period : ℝ) ≤ Q * Dmax * (4 * M * U) := by
  cases leaf with
  | continued fit large D hD hDmax P hP hbaseDen per hper hbound hownDen hnewPeriod hnewOwn hlinear hmasks =>
    let T := sourceStageFiberCoordinateMap fit.quotientMap fit.sectionMap fit.sectionRight fit.basis
    let radius := sourceStageBoxImageRadius T B
    let tests : SourceStageMasks X :=
      (fun x (h m : ℤ) => integralRationalVector (fit.base x + h • fit.own + m • fit.scale)) :: integrality
    let data : SourceStageContinuedData (fit.clippedChild cap B) embed :=
      ⟨-radius, radius, fun _ _ _ => rfl, hlinear, tests, frozen, hmasks, Q * per, hnewPeriod, by
        apply SourceStageMasks.HasOwnPeriod.left (b := frozen.map (fun guard x _ m => guard.holds (embed x) m))
        rw [← show (fit.clippedChild cap B).masks = tests ++ _ from hmasks]
        exact hnewOwn⟩
    refine ⟨data, large, rfl, by simp [data, tests, Nat.add_comm], ?_⟩
    have hper' : (per : ℝ) ≤ D * (4 * M * U) := by exact_mod_cast hbound
    change ((Q * per : ℕ) : ℝ) ≤ Q * Dmax * (4 * M * U)
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hper'.trans (mul_le_mul_of_nonneg_right hDmax (by positivity))) (by positivity)

end Erdos269Proof

end

/- Inlined local module SourceStageCertifiedPolarData. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Use the exact certification of a continued chart as its next physical polar input. -/

namespace Erdos269Proof

namespace SourceStageContinuedData

variable {X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ} {chart : SourceStageRawChart X k} {embed : X → E}
    (data : SourceStageContinuedData chart embed)

noncomputable def gateLinear (i : Fin chart.gates.length) : E →ₗ[ℝ] ℝ :=
  (data.linear (chart.gates.get i) (List.get_mem _ _)).choose

theorem gateLinear_apply (i : Fin chart.gates.length) (x : X) :
    data.gateLinear i (embed x) = (chart.gates.get i).base x :=
  ((data.linear (chart.gates.get i) (List.get_mem _ _)).choose_spec x).symm

noncomputable def polarData (time : E →L[ℝ] ℝ) (direction : E) (hdir : time direction = 1)
    (amp : ℕ) (shift : Fin chart.gates.length → ℝ) (height : (Fin k → ℝ) →L[ℝ] ℝ) :
    SourceFrozenPolarData X E time.toLinearMap.ker (Fin chart.gates.length) k :=
  chart.frozenPolarData time direction hdir embed data.gateLinear data.low data.high
    data.integrality data.frozen amp shift height

theorem polarData_parent_count (time : E →L[ℝ] ℝ) (direction : E) (hdir : time direction = 1)
    (amp : ℕ) (shift : Fin chart.gates.length → ℝ) (height : (Fin k → ℝ) →L[ℝ] ℝ)
    (x : X) (h m : ℤ) :
    (data.polarData time direction hdir amp shift height).parentChart.count x h m = chart.count x h m :=
  chart.frozenPolarData_parent_count time direction hdir embed data.gateLinear data.low data.high
    data.integrality data.frozen amp shift height (fun i y => (data.gateLinear_apply i y).symm)
    data.masks data.points x h m

theorem polarData_own_period (time : E →L[ℝ] ℝ) (direction : E) (hdir : time direction = 1)
    (amp : ℕ) (shift : Fin chart.gates.length → ℝ) (height : (Fin k → ℝ) →L[ℝ] ℝ) :
    (data.polarData time direction hdir amp shift height).integrality.HasOwnPeriod data.period :=
  data.own_period

end SourceStageContinuedData

end Erdos269Proof

end

/- Inlined local module SourcePolarityPreclockPlan. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The initial width tuple is chosen from the unshifted box before the stage clocks. -/
namespace Erdos269Proof

open scoped BigOperators

namespace SourceFrozenPolarData

variable {X F P R ι : Type*} {k : ℕ}
  [AddCommGroup F] [Module ℝ F] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype R]

variable (D : SourceFrozenPolarData X F P R k)

noncomputable def rowRadius (I : D.Basis) (j : Fin k) : ℝ :=
  sourceStageBoxRowRadius (D.normals (D.basisIndex I j)).toLinearMap D.lowScaled D.highScaled

structure PreclockGrid (Y η L envelope : ℝ) (top : ℕ) where
  tuple : D.Basis → Fin k → Fin (top + 1)
  covers : ∀ I j, envelope * D.rowRadius I j ≤ sourceStageWidth Y η (-L - 2 * η) (tuple I j).val

theorem preclock_grid {η L W : ℝ} (hη : 0 < η) :
    ∃ top : ℕ, ∀ Y ≥ (1 : ℝ), ∀ envelope : ℝ,
      (∀ I j, envelope * D.rowRadius I j ≤ Y ^ W) →
      Nonempty (D.PreclockGrid Y η L envelope top) := by
  classical
  obtain ⟨top, htop⟩ := sourceStage_width_grid_top (L := L) (W := W) hη
  refine ⟨top, fun Y hY envelope hcap => ?_⟩
  have hslot (I : D.Basis) (j : Fin k) :
      ∃ b : ℕ, b ≤ top ∧ envelope * D.rowRadius I j ≤ sourceStageWidth Y η (-L - 2 * η) b :=
    ⟨top, le_rfl, (hcap I j).trans (htop Y hY)⟩
  exact ⟨⟨fun I j => ⟨Nat.find (hslot I j), Nat.lt_succ_of_le (Nat.find_spec (hslot I j)).1⟩,
    fun I j => (Nat.find_spec (hslot I j)).2⟩⟩

variable {D}

noncomputable def PreclockGrid.width {Y η L envelope : ℝ} {top : ℕ}
    (_ : D.PreclockGrid Y η L envelope top) (b : ℕ) : ℝ :=
  sourceStageWidth Y η (-L - 2 * η) b

def PreclockGrid.initial {Y η L envelope : ℝ} {top : ℕ}
    (grid : D.PreclockGrid Y η L envelope top) (I : D.Basis) (j : Fin k) : ℕ :=
  (grid.tuple I j).val

def PreclockGrid.short {Y η L envelope : ℝ} {top : ℕ}
    (grid : D.PreclockGrid Y η L envelope top) (I : D.Basis) (t : Fin k → ℕ) : Prop :=
  SourceStageShort (D.polarRows I (fun _ _ => ∅)) Y η (fun j => grid.width (t j))

variable [DecidableEq R]

theorem PreclockGrid.initialWidths {Y η L envelope : ℝ} {top : ℕ}
    (grid : D.PreclockGrid Y η L envelope top)
    {U : Finset ι} (I : D.Basis) (C : SourceStageClipCell U) (d : ι → Fin k → ℤ)
    (allowed : ℤ → Prop) (hm : ∀ m, allowed m → 0 ≤ m ∧ (m : ℝ) ≤ envelope) (j : Fin k) :
    (D.clippedRows I C d).hasWidth allowed j (D.polarBands I j) (grid.width (grid.initial I j)) := by
  let rows := D.polarRows I (fun _ m => sourceStageIntegerBox D.lowScaled D.highScaled m)
  exact sourceStage_aligned_box_cell_hasWidth C D.lowScaled D.highScaled d rows allowed envelope hm j
    (D.polarBands I j) (grid.width (grid.initial I j)) (grid.covers I j)

theorem PreclockGrid.short_clipped {Y η L envelope : ℝ} {top : ℕ}
    (grid : D.PreclockGrid Y η L envelope top) {U : Finset ι} (I : D.Basis)
    (C : SourceStageClipCell U) (d : ι → Fin k → ℤ) (t : Fin k → ℕ) :
    grid.short I t ↔ SourceStageShort (D.clippedRows I C d) Y η (fun j => grid.width (t j)) := Iff.rfl

noncomputable def ownSource (D : SourceFrozenPolarData X F P R k) (I : D.Basis) : Fin k → ℝ :=
  (D.polarNormal I).symm (fun j => (D.forms (D.basisIndex I j)).own)

omit [DecidableEq R] in
theorem ownSource_rows (D : SourceFrozenPolarData X F P R k)
    (I : D.Basis) (clip : X → ℤ → Finset (Fin k → ℤ)) (j : Fin k) :
    (D.polarRows I clip).own j = (D.polarRows I clip).row j (D.ownSource I) := by
  rw [← D.polarNormal_apply]
  exact (congrFun ((D.polarNormal I).apply_symm_apply _) j).symm

theorem polarMasks_own_period (D : SourceFrozenPolarData X F P R k)
    (I : D.Basis) {Q : ℕ} (hQ : D.integrality.HasOwnPeriod Q) :
    (D.polarMasks I).HasOwnPeriod Q := by
  apply sourceStage_separate_masks_own_period
  simpa only [amplifiedIntegrality, zero_add, mul_zero, add_zero] using
    hQ.translate 0 (D.amplifier : ℤ)

end SourceFrozenPolarData

end Erdos269Proof

end

/- Inlined local module SourceStageLinearFit. -/
section


/-! Exact graph certificates preserve the real linear lift of the trained rational base. -/

namespace Erdos269Proof

theorem sourceStage_affine_fit_with_linear_base {X F : Type*} [AddCommGroup F] [Module ℝ F]
    {k l q : ℕ} (chart : SourceStageRawChart X k) (domain : SourceStageDomain X)
    (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ)) (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsec : Q.comp sectionMap = LinearMap.id) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (hl : l < k) (D : ℕ) (hD : 0 < D)
    (embed : X → F) (P : F →ₗ[ℝ] (Fin q → ℝ)) (Pq : X → Fin q → ℚ)
    (hPq : ∀ x j, (Pq x j : ℝ) = P (embed x) j) (hden : ∀ x j, (Pq x j).den ∣ D)
    (β C : Fin q → ℝ) {E Bh Bm : ℝ}
    (hh : ∀ a : SourceStageFitWitness chart domain, |(a.h : ℝ)| ≤ Bh)
    (hm : ∀ a : SourceStageFitWitness chart domain, |(a.m : ℝ)| ≤ Bm)
    (hresidual : ∀ (a : SourceStageFitWitness chart domain) j,
      |(D : ℝ) * ((Q a.z j : ℝ) - (Pq a.x j : ℝ)) -
        ((D : ℝ) * β j) * (a.h : ℝ) - ((D : ℝ) * C j) * (a.m : ℝ)| ≤ E)
    (hsmall : 6 * E * Bh * Bm < 1)
    (a₁ a₂ : SourceStageFitWitness chart domain) (A c u₁ u₂ μ₁ μ₂ : ℤ)
    (h₁ : a₁.h = u₁ + μ₁ * c) (h₂ : a₂.h = u₂ + μ₂ * c)
    (m₁ : a₁.m = A * μ₁) (m₂ : a₂.m = A * μ₂) (hA : A ≠ 0)
    (hminor : μ₂ * u₁ - μ₁ * u₂ ≠ 0) :
    ∃ fit : SourceStageAffineFit chart domain,
      (∃ P' : F →ₗ[ℝ] (Fin fit.q → ℝ), ∀ x j, (fit.base x j : ℝ) = P' (embed x) j) ∧
      (∀ x j, (fit.base x j).den ∣ D) ∧
      ∀ j, ((fit.own j).den : ℤ) ∣ (D : ℤ) * (μ₂ * u₁ - μ₁ * u₂) := by
  let I := SourceStageFitWitness chart domain
  obtain ⟨own, scale, hfit, hperiod⟩ :=
    sourceStage_trained_affine_fit D hD (fun a : I => Pq a.x) (fun a => hden a.x)
      (fun a => Q a.z) SourceStageFitWitness.h SourceStageFitWitness.m β C hh hm hresidual hsmall
      a₁ a₂ A c u₁ u₂ μ₁ μ₂ h₁ h₂ m₁ m₂ hA hminor
  let fit : SourceStageAffineFit chart domain := ⟨l, hl, q, Q, sectionMap, hsec, basis, Pq, own, scale,
    fun x h m hd z hz hg => hfit ⟨x, h, m, z, hd, hz, hg⟩⟩
  exact ⟨fit, ⟨P, hPq⟩, hden, hperiod⟩

theorem sourceStage_terminal_fit_with_linear_base {X F : Type*} [AddCommGroup F] [Module ℝ F]
    {k l q : ℕ} (chart : SourceStageRawChart X k) (domain : SourceStageDomain X)
    (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ)) (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsec : Q.comp sectionMap = LinearMap.id) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (hl : l ≤ 1) (D : ℕ) (hD : 0 < D)
    (embed : X → F) (P : F →ₗ[ℝ] (Fin q → ℝ)) (Pq : X → Fin q → ℚ)
    (hPq : ∀ x j, (Pq x j : ℝ) = P (embed x) j) (hden : ∀ x j, (Pq x j).den ∣ D)
    (β C : Fin q → ℝ) {E : ℝ} (hsmall : E < 1 / 2)
    (hresidual : ∀ (a : SourceStageFitWitness chart domain) j,
      |(D : ℝ) * ((Q a.z j : ℝ) - (Pq a.x j : ℝ)) -
        ((D : ℝ) * β j) * (a.h : ℝ) - ((D : ℝ) * C j) * (a.m : ℝ)| ≤ E) :
    ∃ fit : SourceStageTerminalFit chart domain,
      (∃ P' : F →ₗ[ℝ] (Fin fit.q → ℝ), ∀ x j, (fit.base x j : ℝ) = P' (embed x) j) ∧
      ∀ x j, (fit.base x j).den ∣ D := by
  let I := SourceStageFitWitness chart domain
  obtain ⟨intercept, hfit⟩ :=
    sourceStage_trained_terminal_fit D hD (fun a : I => Pq a.x) (fun a => hden a.x)
      (fun a => Q a.z) SourceStageFitWitness.h SourceStageFitWitness.m β C hsmall hresidual
  let fit : SourceStageTerminalFit chart domain := ⟨l, hl, q, Q, sectionMap, hsec, basis, Pq, intercept,
    fun x h m hd z hz hg => hfit ⟨x, h, m, z, hd, hz, hg⟩⟩
  exact ⟨fit, ⟨P, hPq⟩, hden⟩

end Erdos269Proof

end

/- Inlined local module SourceRootIndex. -/
section



/-! The projected root period or the exact short-ratio choiceCase. -/

namespace Erdos269Proof

theorem sourceRoot_vertical_generator {X : Type*} [AddCommGroup X]
    (H : Submodule ℤ (X × ℤ)) :
    ∃ v : ℤ, 0 ≤ v ∧ ∀ z : ℤ, (∃ x : X, (x, z) ∈ H) ↔ v ∣ z := by
  let image := H.map (LinearMap.snd ℤ X ℤ)
  let v := Submodule.IsPrincipal.generator image
  refine ⟨|v|, abs_nonneg _, fun z => ?_⟩
  have hmem : (∃ x : X, (x, z) ∈ H) ↔ z ∈ image := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨(x, z), hx, rfl⟩
    · rintro ⟨⟨x, y⟩, hxy, rfl⟩
      exact ⟨x, hxy⟩
  rw [hmem, Submodule.IsPrincipal.mem_iff_generator_dvd image]
  simpa only [v] using (abs_dvd (a := v) (b := z)).symm

theorem sourceRoot_fixed_base_generator {X : Type*} [AddCommGroup X]
    (H : Submodule ℤ (X × ℤ)) :
    ∃ q : ℤ, 0 ≤ q ∧ ∀ z : ℤ, (0, z) ∈ H ↔ q ∣ z := by
  let fixedBase := H.comap (LinearMap.inr ℤ X ℤ)
  let q := Submodule.IsPrincipal.generator fixedBase
  refine ⟨|q|, abs_nonneg _, fun z => ?_⟩
  change z ∈ fixedBase ↔ |q| ∣ z
  rw [Submodule.IsPrincipal.mem_iff_generator_dvd fixedBase]
  exact (abs_dvd (a := q) (b := z)).symm

theorem sourceRoot_short_ratio_det {μ μ' u u' c : ℤ} :
    μ' * (u + μ * c) - μ * (u' + μ' * c) = μ' * u - μ * u' := by ring

theorem sourceRoot_short_ratio_det_bound {μ μ' u u' M U : ℤ}
    (hμ0 : 0 ≤ μ) (hμ'0 : 0 ≤ μ') (hμ : μ < 2 * M) (hμ' : μ' < 2 * M)
    (hU : 0 < U) (hu : |u| ≤ U) (hu' : |u'| ≤ U) :
    |μ' * u - μ * u'| < 4 * M * U := by
  refine (abs_sub _ _).trans_lt ?_
  simp only [abs_mul, abs_of_nonneg hμ0, abs_of_nonneg hμ'0]
  have h₁ := mul_le_mul_of_nonneg_left hu hμ'0
  have h₂ := mul_le_mul_of_nonneg_left hu' hμ0
  have h₃ := mul_lt_mul_of_pos_right hμ hU
  have h₄ := mul_lt_mul_of_pos_right hμ' hU
  linarith

/-- In a dense family the vertical projection either centralizes every short
ratio at a fixed long label or supplies a positive fixed-base period. -/
theorem sourceRoot_period_or_ratio {X : Type*} [AddCommGroup X]
    (H : Submodule ℤ (X × ℤ))
    (D : ℕ) (hD : D = (H.comap (LinearMap.inl ℤ X ℤ)).toAddSubgroup.index)
    (hD0 : 0 < D) {M U : ℤ} (hM : 0 < M) (hU : 0 < U) :
    (∀ {x : X} {μ μ' u u' c : ℤ},
      0 ≤ μ → 0 ≤ μ' → μ < 2 * M → μ' < 2 * M → |u| ≤ U → |u'| ≤ U →
      (x, μ' * (u + μ * c) - μ * (u' + μ' * c)) ∈ H → μ' * u = μ * u') ∨
    ∃ q : ℤ, 0 < q ∧ q ≤ (D : ℤ) * (4 * M * U) ∧ (0, q) ∈ H := by
  obtain ⟨v, hv0, hv⟩ := sourceRoot_vertical_generator H
  by_cases hvLarge : v = 0 ∨ 4 * M * U ≤ v
  · left
    intro x μ μ' u u' c hμ0 hμ'0 hμ hμ' hu hu' hx
    have hdiv := (hv _).mp ⟨x, hx⟩
    rw [sourceRoot_short_ratio_det] at hdiv
    apply sub_eq_zero.mp
    rcases hvLarge with rfl | hlarge
    · simpa using hdiv
    · by_contra hn
      have hle := Int.le_of_dvd (abs_pos.mpr hn) ((dvd_abs v _).mpr hdiv)
      exact (not_lt_of_ge (hlarge.trans hle))
        (sourceRoot_short_ratio_det_bound hμ0 hμ'0 hμ hμ' hU hu hu')
  · right
    obtain ⟨q, hq0, hq⟩ := sourceRoot_fixed_base_generator H
    have hvPos : 0 < v := lt_of_le_of_ne hv0 (Ne.symm fun h => hvLarge (Or.inl h))
    have hvUpper : v < 4 * M * U := lt_of_not_ge fun h => hvLarge (Or.inr h)
    obtain ⟨x, hx⟩ := (hv v).mpr (dvd_refl v)
    have hqDiv := projected_period_divides H q hq x v hx
    rw [← hD] at hqDiv
    have hprod : 0 < (D : ℤ) * v := mul_pos (by exact_mod_cast hD0) hvPos
    have hqPos : 0 < q := by
      by_contra hn
      have hqZero : q = 0 := le_antisymm (le_of_not_gt hn) hq0
      rw [hqZero, zero_dvd_iff] at hqDiv
      exact hprod.ne' hqDiv
    refine ⟨q, hqPos, ?_, (hq q).mpr (dvd_refl q)⟩
    exact (Int.le_of_dvd hprod hqDiv).trans
      (mul_le_mul_of_nonneg_left hvUpper.le (by positivity))

end Erdos269Proof

end

/- Inlined local module SourceStageForecastFit. -/
section



/-! A trained slope resolves all forecast labels at once, or records one ratio per long key. -/

namespace Erdos269Proof

theorem sourceStage_forecast_real_label_bounds {X : Type*} {outer : Set X} {M U : ℕ} (hM : 0 < M)
    {A H : ℤ} {x : X} {h m : ℤ} (hw : sourceStageForecastDomain outer M U A H x h m) :
    |(h : ℝ)| ≤ (U : ℝ) + 2 * (M : ℝ) * (H : ℝ) ∧ |(m : ℝ)| ≤ 2 * (M : ℝ) * (A : ℝ) := by
  obtain ⟨hl, hu, hm, hm'⟩ := sourceStageForecastDomain_bounds hM hw
  rw [abs_of_nonpos (by exact_mod_cast show h ≤ 0 by omega),
    abs_of_nonneg (by exact_mod_cast hm.le)]
  constructor <;> push_cast
  · have h₀ : -(U : ℝ) - 2 * (M : ℝ) * (H : ℝ) ≤ (h : ℝ) := by exact_mod_cast hl
    linarith
  · exact_mod_cast hm'

theorem sourceStage_resolve_trained_forecast {X F : Type*} [AddCommGroup F] [Module ℝ F]
    {k l q : ℕ} (chart : SourceStageRawChart X k) (outer : Set X) {M U : ℕ} (hM : 0 < M)
    (A H : ℤ)
    (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ)) (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsec : Q.comp sectionMap = LinearMap.id) (kernelBasis : Module.Basis (Fin l) ℤ Q.ker)
    (hl : l < k) (D : ℕ) (hD : 0 < D)
    (embed : X → F) (L P : F →ₗ[ℝ] (Fin q → ℝ)) (Pq : X → Fin q → ℚ)
    (hPq : ∀ x j, (Pq x j : ℝ) = P (embed x) j) (hden : ∀ x j, (Pq x j).den ∣ D)
    (β C : Fin q → ℝ) {T : Set F} {K δ B : ℝ} (hK : 0 ≤ K)
    (hslope : ∀ y ∈ T, ∀ j, (D : ℝ) * |P y j - L y j| ≤ B)
    (hcover : ∀ x ∈ outer, ∃ y ∈ T, embed x = K • y)
    (hthin : ∀ (a : SourceStageFitWitness chart (sourceStageForecastDomain outer M U A H)) (j : Fin q),
      |(Q a.z j : ℝ) - (L (embed a.x) j + β j * (a.h : ℝ) + C j * (a.m : ℝ))| ≤ δ)
    (hterminal : (D : ℝ) * δ + K * B < 1 / 2)
    (hcramer : 6 * ((D : ℝ) * δ + K * B) * ((U : ℝ) + 2 * (M : ℝ) * (H : ℝ)) *
      (2 * (M : ℝ) * (A : ℝ)) < 1) :
    let domain := sourceStageForecastDomain outer M U A H
    Nonempty (SourceStageTerminalFit chart domain) ∨
      (∃ fit : SourceStageAffineFit chart domain, ∃ period : ℕ,
        0 < period ∧ period ≤ D * (4 * M * U) ∧ ∀ j, (fit.own j).den ∣ period) ∨
      (∃ ratio : SourceStageLongLabel → ℚ, ∀ w : SourceStageForecastWitness chart outer M U A H,
        (w.short : ℚ) = ratio w.long * (w.μ : ℚ)) := by
  dsimp only
  let domain := sourceStageForecastDomain outer M U A H
  have hcover' (a : SourceStageFitWitness chart domain) := hcover a.x a.inDomain.1
  by_cases hk : l ≤ 1
  · exact Or.inl (sourceStage_resolve_trained_terminal chart domain Q sectionMap hsec kernelBasis hk
      D hD embed L P Pq hPq hden β C hK hslope hcover' hthin hterminal)
  right
  rcases sourceStage_forecast_ratio_or_pair chart outer (A := A) (H := H) (U := U) hM with
    ⟨w, w', hkey, hminor⟩ | hratio
  · left
    have hh (a : SourceStageFitWitness chart domain) := (sourceStage_forecast_real_label_bounds hM a.inDomain).1
    have hm (a : SourceStageFitWitness chart domain) := (sourceStage_forecast_real_label_bounds hM a.inDomain).2
    have hwOwn : w.toFit.h = w.short + (w.μ : ℤ) * w.long.shift := rfl
    have hw'Own : w'.toFit.h = w'.short + (w'.μ : ℤ) * w.long.shift := by
      rw [hkey]
      rfl
    have hwScale : w.toFit.m = w.long.amplifier * (w.μ : ℤ) := rfl
    have hw'Scale : w'.toFit.m = w.long.amplifier * (w'.μ : ℤ) := by
      rw [hkey]
      rfl
    obtain ⟨fit, _, _, hdvd⟩ := sourceStage_resolve_trained_affine chart domain Q sectionMap hsec kernelBasis hl
      D hD embed L P Pq hPq hden β C hK hslope hcover' hthin hh hm hcramer
      w.toFit w'.toFit w.long.amplifier w.long.shift w.short w'.short w.μ w'.μ
      hwOwn hw'Own hwScale hw'Scale w.longBound.1.1.ne' hminor
    let det := (w'.μ : ℤ) * w.short - (w.μ : ℤ) * w'.short
    have hU : 0 < (U : ℤ) := by linarith [w.shortLower, w.shortUpper]
    have hu : |w.short| ≤ (U : ℤ) := abs_le.mpr ⟨w.shortLower, by linarith [w.shortUpper]⟩
    have hu' : |w'.short| ≤ (U : ℤ) := abs_le.mpr ⟨w'.shortLower, by linarith [w'.shortUpper]⟩
    have hdet : |det| < 4 * (M : ℤ) * (U : ℤ) :=
      sourceRoot_short_ratio_det_bound (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by exact_mod_cast w.μUpper) (by exact_mod_cast w'.μUpper) hU hu hu'
    have hdetCast : (det.natAbs : ℤ) ≤ ((4 * M * U : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      push_cast
      exact hdet.le
    have hdet' : det.natAbs ≤ 4 * M * U := by exact_mod_cast hdetCast
    refine ⟨fit, D * det.natAbs, Nat.mul_pos hD (Int.natAbs_pos.mpr hminor),
      Nat.mul_le_mul_left D hdet', ?_⟩
    intro j
    have hj := (dvd_abs ((fit.own j).den : ℤ) ((D : ℤ) * det)).mpr (hdvd j)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg D), ← Int.natCast_natAbs] at hj
    exact_mod_cast hj
  · exact Or.inr hratio

end Erdos269Proof

end

/- Inlined local module SourceStageLiftedForecast. -/
section



/-! Forecast branch selection retaining the trained horizontal lift used by later source stages. -/

namespace Erdos269Proof

theorem sourceStage_forecast_branches_with_linear_base {X F : Type*} [AddCommGroup F] [Module ℝ F]
    {k l q : ℕ} (chart : SourceStageRawChart X k) (outer : Set X) {M U : ℕ} (hM : 0 < M) (A H : ℤ)
    (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ)) (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsec : Q.comp sectionMap = LinearMap.id) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (hl : l < k) (D : ℕ) (hD : 0 < D)
    (embed : X → F) (P : F →ₗ[ℝ] (Fin q → ℝ)) (Pq : X → Fin q → ℚ)
    (hPq : ∀ x j, (Pq x j : ℝ) = P (embed x) j) (hden : ∀ x j, (Pq x j).den ∣ D)
    (β C : Fin q → ℝ) {E : ℝ}
    (hresidual : ∀ (a : SourceStageFitWitness chart (sourceStageForecastDomain outer M U A H)) j,
      |(D : ℝ) * ((Q a.z j : ℝ) - (Pq a.x j : ℝ)) -
        ((D : ℝ) * β j) * (a.h : ℝ) - ((D : ℝ) * C j) * (a.m : ℝ)| ≤ E)
    (hterminal : E < 1 / 2)
    (hcramer : 6 * E * ((U : ℝ) + 2 * (M : ℝ) * (H : ℝ)) * (2 * (M : ℝ) * (A : ℝ)) < 1) :
    let domain := sourceStageForecastDomain outer M U A H
    (∃ fit : SourceStageTerminalFit chart domain,
      (∃ P' : F →ₗ[ℝ] (Fin fit.q → ℝ), ∀ x j, (fit.base x j : ℝ) = P' (embed x) j) ∧
      ∀ x j, (fit.base x j).den ∣ D) ∨
    (∃ fit : SourceStageAffineFit chart domain,
      (∃ P' : F →ₗ[ℝ] (Fin fit.q → ℝ), ∀ x j, (fit.base x j : ℝ) = P' (embed x) j) ∧
      (∀ x j, (fit.base x j).den ∣ D) ∧
      ∃ period : ℕ, 0 < period ∧ period ≤ D * (4 * M * U) ∧ ∀ j, (fit.own j).den ∣ period) ∨
    (∃ ratio : SourceStageLongLabel → ℚ, ∀ w : SourceStageForecastWitness chart outer M U A H,
      (w.short : ℚ) = ratio w.long * (w.μ : ℚ)) := by
  dsimp only
  let domain := sourceStageForecastDomain outer M U A H
  by_cases hk : l ≤ 1
  · exact Or.inl (sourceStage_terminal_fit_with_linear_base chart domain Q sectionMap hsec basis hk
      D hD embed P Pq hPq hden β C hterminal hresidual)
  right
  rcases sourceStage_forecast_ratio_or_pair chart outer (A := A) (H := H) (U := U) hM with
    ⟨w, w', hkey, hminor⟩ | hratio
  · left
    have hh (a : SourceStageFitWitness chart domain) := (sourceStage_forecast_real_label_bounds hM a.inDomain).1
    have hm (a : SourceStageFitWitness chart domain) := (sourceStage_forecast_real_label_bounds hM a.inDomain).2
    have hown' : w'.toFit.h = w'.short + (w'.μ : ℤ) * w.long.shift := by rw [hkey]; rfl
    have hscale' : w'.toFit.m = w.long.amplifier * (w'.μ : ℤ) := by rw [hkey]; rfl
    obtain ⟨fit, hp, hfitDen, hownDen⟩ :=
      sourceStage_affine_fit_with_linear_base chart domain Q sectionMap hsec basis hl
        D hD embed P Pq hPq hden β C hh hm hresidual hcramer
        w.toFit w'.toFit w.long.amplifier w.long.shift w.short w'.short w.μ w'.μ
        rfl hown' rfl hscale' w.longBound.1.1.ne' hminor
    let d := (w'.μ : ℤ) * w.short - (w.μ : ℤ) * w'.short
    have hU : 0 < (U : ℤ) := by linarith [w.shortLower, w.shortUpper]
    have hu : |w.short| ≤ (U : ℤ) := abs_le.mpr ⟨w.shortLower, by linarith [w.shortUpper]⟩
    have hu' : |w'.short| ≤ (U : ℤ) := abs_le.mpr ⟨w'.shortLower, by linarith [w'.shortUpper]⟩
    have hdet : |d| < 4 * (M : ℤ) * (U : ℤ) :=
      sourceRoot_short_ratio_det_bound (Int.natCast_nonneg _) (Int.natCast_nonneg _)
        (by exact_mod_cast w.μUpper) (by exact_mod_cast w'.μUpper) hU hu hu'
    have hdetCast : (d.natAbs : ℤ) ≤ ((4 * M * U : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]
      push_cast
      exact hdet.le
    have hdet' : d.natAbs ≤ 4 * M * U := by exact_mod_cast hdetCast
    refine ⟨fit, hp, hfitDen, D * d.natAbs, Nat.mul_pos hD (Int.natAbs_pos.mpr hminor),
      Nat.mul_le_mul_left D hdet', ?_⟩
    intro j
    have hj := (dvd_abs ((fit.own j).den : ℤ) ((D : ℤ) * d)).mpr (hownDen j)
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg D), ← Int.natCast_natAbs] at hj
    exact_mod_cast hj
  · exact Or.inr hratio

end Erdos269Proof

end

/- Inlined local module SourceStageActualLiftedForecast. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The actual pre-multiplier forecast chooses a sparse branch, an exact lifted fit, or a ratio. -/

namespace Erdos269Proof

open MeasureTheory



theorem sourceStage_resolve_actual_lifted_forecast
    {r k l q : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    [IsZLattice ℝ (witnessIntegerLattice W)]
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1)
    (family : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir))
    (chart : SourceStageRawChart W k)
    (Q : (Fin k → ℤ) →ₗ[ℤ] (Fin q → ℤ))
    (sectionMap : (Fin q → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (hsec : Q.comp sectionMap = LinearMap.id) (basis : Module.Basis (Fin l) ℤ Q.ker)
    (hl : l < k) (L : W →L[ℝ] EuclideanSpace ℝ (Fin q)) (β C : Fin q → ℝ)
    (M U : ℕ) (A H : ℤ) (hM : 0 < M) (hA : 0 ≤ A) (hH : 0 ≤ H)
    {σ density T₀ P₀ K : ℝ} (hσ : 0 < σ) (hq : 0 < q) (hdensity : 0 < density) (hK : 0 < K)
    (hradii : ∀ v ∈ family, T₀ ≤ 2 * K * v.T ∧ P₀ ≤ 2 * K * v.P)
    (hmesh : ∀ v ∈ family, v.ε *
      (2 + (Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) : ℝ) * v.ε) ^
        Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) * density < 1)
    (hsmall : 4 * (2 * (q : ℝ) * σ) ≤ 1)
    (hgraph : (2 + ((r + q : ℕ) : ℝ)) ^ (r + q) * (4 * (2 * (q : ℝ) * σ)) *
      ((2 : ℝ) ^ Module.finrank ℝ W * density) < 1)
    (hthin : ∀ h m, sourceStageForecastLabelAt M U A H h m →
      ∀ (x : witnessIntegerLattice W) (z : Fin k → ℤ), z ∈ chart.points x h m →
        (∀ g ∈ chart.gates, g.holds x z h m) →
        ∀ j, |(Q z j : ℝ) - (L (x : W) j + β j * (h : ℝ) + C j * (m : ℝ))| ≤ σ)
    (hterminal : sourceStageIndexCap (Module.finrank ℝ W) density * σ +
      K * sourceStageSlopeCap (Module.finrank ℝ W) q density σ < 1 / 2)
    (hcramer : 6 * (sourceStageIndexCap (Module.finrank ℝ W) density * σ +
      K * sourceStageSlopeCap (Module.finrank ℝ W) q density σ) *
        ((U : ℝ) + 2 * (M : ℝ) * (H : ℝ)) * (2 * (M : ℝ) * (A : ℝ)) < 1) :
    let pure := chart.restrictBase (fun x : witnessIntegerLattice W => (x : W))
    let outer := {x : witnessIntegerLattice W |
      (x : W) ∈ sourceChamberPhysicalTube time direction hdir 0 T₀ P₀}
    let domain := sourceStageForecastDomain outer M U A H
    (∀ v ∈ family, ∀ h m, sourceStageForecastLabelAt M U A H h m →
      ((sourceStageFixedLabelOccupied W chart v.bases h m).card : ℝ) < v.nominalPopulation / density) ∨
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ sourceStageIndexCap (Module.finrank ℝ W) density ∧
      ((∃ fit : SourceStageTerminalFit pure domain,
        (∃ P' : W →ₗ[ℝ] (Fin fit.q → ℝ), ∀ x j, (fit.base x j : ℝ) = P' (x : W) j) ∧
        ∀ x j, (fit.base x j).den ∣ D) ∨
      (∃ fit : SourceStageAffineFit pure domain,
        (∃ P' : W →ₗ[ℝ] (Fin fit.q → ℝ), ∀ x j, (fit.base x j : ℝ) = P' (x : W) j) ∧
        (∀ x j, (fit.base x j).den ∣ D) ∧
        ∃ period : ℕ, 0 < period ∧ period ≤ D * (4 * M * U) ∧ ∀ j, (fit.own j).den ∣ period) ∨
      (∃ ratio : SourceStageLongLabel → ℚ, ∀ w : SourceStageForecastWitness pure outer M U A H,
        (w.short : ℚ) = ratio w.long * (w.μ : ℚ))) := by
  dsimp only
  rcases sourceStage_select_forecast_training W time direction hdir family chart Q L β C M U A H
    hσ hq hdensity hK hradii hmesh hsmall hgraph hthin with hsparse | htrain
  · exact Or.inl hsparse
  obtain ⟨P, D, Pq, hD, hindex, hrat, hden, hslope⟩ := htrain
  refine Or.inr ⟨D, hD, hindex, ?_⟩
  let embed := fun (x : witnessIntegerLattice W) => (x : W)
  let pure := chart.restrictBase embed
  let T := sourceChamberPhysicalTube time direction hdir 0 T₀ P₀
  let outer := embed ⁻¹' T
  let I := SourceStageFitWitness pure (sourceStageForecastDomain outer M U A H)
  let coordinates := (WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).toLinearMap
  let Lreal := coordinates.comp L.toLinearMap
  let Preal := coordinates.comp P
  let B := K * sourceStageSlopeCap (Module.finrank ℝ W) q density σ
  have hthin' (a : I) (j : Fin q) :
      |(Q a.z j : ℝ) - (Lreal (embed a.x) j + β j * (a.h : ℝ) + C j * (a.m : ℝ))| ≤ σ := by
    have hg := (chart.restrictBase_raw embed a.x a.z a.h a.m).mp a.gatesHold
    exact hthin a.h a.m a.inDomain.label a.x a.z a.inPoints hg j
  have hcover (a : I) : ∃ y ∈ T, embed a.x = (1 : ℝ) • y :=
    ⟨embed a.x, a.inDomain.1, (one_smul ℝ (embed a.x)).symm⟩
  have hresidual := sourceStage_trained_residual D hD Lreal Preal (fun a : I => embed a.x)
    (fun a => Pq a.x) (fun a => hrat a.x) (fun a => Q a.z) SourceStageFitWitness.h
    SourceStageFitWitness.m β C (T := T) (B := B) (by norm_num : (0 : ℝ) ≤ 1) hslope hcover hthin'
  have hE : (D : ℝ) * σ + 1 * B ≤ sourceStageIndexCap (Module.finrank ℝ W) density * σ + B := by
    simpa only [one_mul] using add_le_add (mul_le_mul_of_nonneg_right hindex hσ.le) (le_refl B)
  have hown : 0 ≤ (U : ℝ) + 2 * (M : ℝ) * (H : ℝ) := by positivity
  have hscale : 0 ≤ 2 * (M : ℝ) * (A : ℝ) := by positivity
  have hcramer' : 6 * ((D : ℝ) * σ + 1 * B) * ((U : ℝ) + 2 * (M : ℝ) * (H : ℝ)) *
      (2 * (M : ℝ) * (A : ℝ)) < 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE (by norm_num))
      hown) hscale).trans_lt hcramer
  exact sourceStage_forecast_branches_with_linear_base pure outer hM A H Q sectionMap hsec basis hl
    D hD embed Preal Pq hrat hden β C hresidual (hE.trans_lt hterminal) hcramer'

end Erdos269Proof

end

/- Inlined local module SourceStageStoppedLiftedForecast. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Resolve the actual rank and raw witnesses of a stopped width tuple before the multiplier is chosen. -/

namespace Erdos269Proof

open Filter



theorem eventually_sourceStage_resolve_lifted_stopped_forecast {r k : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) [IsZLattice ℝ (witnessIntegerLattice W)]
    (time : W →L[ℝ] ℝ) (direction : W) (hdir : time direction = 1) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ (R : SourceStageRows W k k) (allowed : ℤ → Prop) (bands : SourceStageBands k)
        (width : Fin k → ℝ) (masks : SourceStageMasks W),
      (∀ j, 0 < width j) →
      ∀ centerTwice : Fin k → ℤ,
      (∀ x m, allowed m → ∀ z ∈ R.clip x m, m • centerTwice - z ∈ R.clip x m) →
      ∀ base : Fin k → W →ₗ[ℝ] ℝ, (∀ x i, base i x = R.base i x) →
      ∀ normal : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ), (∀ z i, normal z i = R.row i z) →
      (∀ i, R.hasWidth allowed i (bands i) (width i)) → ¬ SourceStageShort R Y η width →
      ∀ B : ℝ, 0 ≤ B → (∀ i j, |R.row i (Pi.single j 1)| ≤ width i * B) →
      ∀ (family : Set (SourceStageProspectiveTube (witnessIntegerLattice W) time direction hdir))
        (M U : ℕ) (A H : ℤ) (density T₀ P₀ K : ℝ),
      0 < M → 0 ≤ A → 0 ≤ H → 0 < density → 0 < K →
      (∀ h m, sourceStageForecastLabelAt M U A H h m → allowed m) →
      (∀ v ∈ family, T₀ ≤ 2 * K * v.T ∧ P₀ ≤ 2 * K * v.P) →
      (∀ v ∈ family, v.ε *
        (2 + (Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) : ℝ) * v.ε) ^
          Module.finrank ℝ (WithLp 2 (ℝ × time.toLinearMap.ker)) * density < 1) →
      let σ := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * k
      (∀ q : ℕ, 0 < q → q ≤ k →
        let error := sourceStageIndexCap (Module.finrank ℝ W) density * σ +
          K * sourceStageSlopeCap (Module.finrank ℝ W) q density σ
        4 * (2 * (q : ℝ) * σ) ≤ 1 ∧
          (2 + ((r + q : ℕ) : ℝ)) ^ (r + q) * (4 * (2 * (q : ℝ) * σ)) *
            ((2 : ℝ) ^ Module.finrank ℝ W * density) < 1 ∧
          error < 1 / 2 ∧
          6 * error * ((U : ℝ) + 2 * (M : ℝ) * (H : ℝ)) * (2 * (M : ℝ) * (A : ℝ)) < 1) →
      let chart : SourceStageRawChart W k := ⟨R.endpointGates bands, masks, fun x _ m => R.clip x m⟩
      let pure := chart.restrictBase (fun x : witnessIntegerLattice W => (x : W))
      let outer := {x : witnessIntegerLattice W |
        (x : W) ∈ sourceChamberPhysicalTube time direction hdir 0 T₀ P₀}
      let domain := sourceStageForecastDomain outer M U A H
      (∀ v ∈ family, ∀ h m, sourceStageForecastLabelAt M U A H h m →
        ((sourceStageFixedLabelOccupied W chart v.bases h m).card : ℝ) < v.nominalPopulation / density) ∨
      ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ sourceStageIndexCap (Module.finrank ℝ W) density ∧
        ((∃ fit : SourceStageTerminalFit pure domain,
          (∃ P' : W →ₗ[ℝ] (Fin fit.q → ℝ), ∀ x j, (fit.base x j : ℝ) = P' (x : W) j) ∧
          ∀ x j, (fit.base x j).den ∣ D) ∨
        (∃ fit : SourceStageAffineFit pure domain,
          (∃ P' : W →ₗ[ℝ] (Fin fit.q → ℝ), ∀ x j, (fit.base x j : ℝ) = P' (x : W) j) ∧
          (∀ x j, (fit.base x j).den ∣ D) ∧
          ∃ period : ℕ, 0 < period ∧ period ≤ D * (4 * M * U) ∧ ∀ j, (fit.own j).den ∣ period) ∨
        (∃ ratio : SourceStageLongLabel → ℚ, ∀ w : SourceStageForecastWitness pure outer M U A H,
          (w.short : ℚ) = ratio w.long * (w.μ : ℚ))) := by
  filter_upwards [eventually_sourceStage_thin_linear (X := W) k hη, eventually_gt_atTop (0 : ℝ)] with Y hY hpos
  intro R allowed bands width masks hw centerTwice hreflect base hbase normal hnormal hwidth hstop
    B hB hrow family M U A H density T₀ P₀ K hM hA hH hdensity hK hallowed hradii hmesh
  dsimp only
  intro hmargins
  let chart : SourceStageRawChart W k := ⟨R.endpointGates bands, masks, fun x _ m => R.clip x m⟩
  obtain ⟨q, hq, hqk, l, hl, Q, sectionMap, basis, _, _, hsec, _, _, _, L, β, C, hthin⟩ :=
    hY R allowed bands width hw centerTwice hreflect base hbase normal hnormal hwidth hstop B hB hrow
  let σ := (2 * latticeCoordinateConstantSum k) * Y ^ (-(η / 2)) * k
  have hk : 0 < k := hq.trans_le hqk
  have hσ : 0 < σ := mul_pos (mul_pos (mul_pos (by norm_num) (latticeCoordinateConstantSum_pos k))
    (Real.rpow_pos_of_pos hpos _)) (by exact_mod_cast hk)
  obtain ⟨hsmall, hgraph, hterminal, hcramer⟩ := hmargins q hq hqk
  let Lreal : W →L[ℝ] EuclideanSpace ℝ (Fin q) :=
    ((WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm.toLinearMap.comp L).toContinuousLinearMap
  apply sourceStage_resolve_actual_lifted_forecast W time direction hdir family chart Q.mulVecLin sectionMap
    hsec basis hl Lreal β C M U A H hM hA hH hσ hq hdensity hK hradii hmesh hsmall hgraph _ hterminal hcramer
  intro h m hlabel x z hz hg j
  exact hthin (x : W) h m (hallowed h m hlabel) z hz ((R.endpointGates_holds bands x z h m).mp hg) j

end Erdos269Proof

end
