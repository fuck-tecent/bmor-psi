import Mathlib

namespace ParshinSmoothChart

open MvPolynomial

noncomputable section

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}

abbrev jac (r : Fin n → MvPolynomial (Fin (n + 1)) A)
    (p : MvPolynomial (Fin (n + 1)) A) :=
  (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p r i)).det

private def cofactor (r : Fin n → MvPolynomial (Fin (n + 1)) A) (j : Fin (n + 1)) :=
  (-1 : MvPolynomial (Fin (n + 1)) A) ^ (j : ℕ) *
    (Matrix.of fun (i k : Fin n) => pderiv (j.succAbove k) (r i)).det

private def polyDeriv (r : Fin n → MvPolynomial (Fin (n + 1)) A) :
    Derivation A (MvPolynomial (Fin (n + 1)) A) (MvPolynomial (Fin (n + 1)) A) :=
  ∑ j, cofactor r j • pderiv j

private theorem polyDeriv_apply (r : Fin n → MvPolynomial (Fin (n + 1)) A)
    (p : MvPolynomial (Fin (n + 1)) A) : polyDeriv r p = jac r p := by
  rw [jac, Matrix.det_succ_row_zero]
  simp [polyDeriv, cofactor, smul_eq_mul, mul_right_comm,
    Matrix.submatrix, Matrix.of_apply]

private theorem polyDeriv_rel (r : Fin n → MvPolynomial (Fin (n + 1)) A)
    (i : Fin n) : polyDeriv r (r i) = 0 := by
  rw [polyDeriv_apply]
  apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm
  ext; simp

private theorem descends (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)) :
    ∃ d : Derivation A B B, ∀ p, d (aeval P.val p) = aeval P.val (jac P.relation p) := by
  let e : MvPolynomial (Fin (n + 1)) A →ₐ[A] B := aeval P.val
  let D := polyDeriv P.relation
  have hκ : ∀ x, e x = 0 → e (D x) = 0 := by
    intro x hx
    have hm : x ∈ Ideal.span (Set.range P.relation) := by
      rw [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val]
      exact hx
    suffices e x = 0 ∧ e (D x) = 0 from this.2
    refine Submodule.span_induction (p := fun y _ => e y = 0 ∧ e (D y) = 0) ?_ ?_ ?_ ?_ hm
    · rintro _ ⟨i, rfl⟩
      exact ⟨P.aeval_val_relation i, by simp [D, polyDeriv_rel]⟩
    · simp
    · rintro u v _ _ ⟨hu, hud⟩ ⟨hv, hvd⟩
      simp [map_add, hu, hud, hv, hvd]
    · rintro u v _ ⟨hv, hvd⟩
      simp [smul_eq_mul, Derivation.leibniz, hv, hvd]
  have he : Function.Surjective e := fun b => ⟨P.σ b, P.aeval_val_σ b⟩
  exact ⟨Derivation.liftOfSurjective he hκ, fun p =>
    (Derivation.liftOfSurjective_apply he hκ p).trans (congrArg e (polyDeriv_apply P.relation p))⟩

private theorem jac_free_var (P : Algebra.SubmersivePresentation A B (Fin (n + 1)) (Fin n))
    (hm : ∀ i, P.map i = i.succ) :
    aeval P.val (jac P.relation (MvPolynomial.X 0)) = P.jacobian := by
  rw [P.jacobian_eq_jacobiMatrix_det, P.algebraMap_apply]
  congr 1
  have he : (Matrix.of fun (i k : Fin n) => pderiv k.succ (P.relation i)) =
      P.jacobiMatrix.transpose := by
    ext i k
    simp [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, hm]
  calc
    _ = (Matrix.of fun (i k : Fin n) => pderiv k.succ (P.relation i)).det := by
      rw [jac, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
      simp [MvPolynomial.pderiv_X, Matrix.submatrix]
    _ = P.jacobiMatrix.det := by rw [he, Matrix.det_transpose]

private theorem normalPresentation (h : Algebra.IsStandardSmoothOfRelativeDimension 1 A B) :
    ∃ n, ∃ P : Algebra.SubmersivePresentation A B (Fin (n + 1)) (Fin n),
      ∀ i, P.map i = i.succ := by
  classical
  obtain ⟨ι, σ, hσ, hι, P, hd⟩ := h.out
  let : Fintype ι := Fintype.ofFinite ι
  let : Fintype σ := Fintype.ofFinite σ
  have hdim : Fintype.card ι = Fintype.card σ + 1 := by
    have : Fintype.card ι - Fintype.card σ = 1 := by
      simpa [Algebra.Presentation.dimension, Nat.card_eq_fintype_card] using hd
    omega
  have hn : ¬ Function.Surjective P.map := by
    intro hs
    have hh := Fintype.card_le_of_surjective _ hs
    omega
  unfold Function.Surjective at hn
  push Not at hn
  obtain ⟨a, ha⟩ := hn
  let eσ := (Fintype.equivFin σ).symm
  let v : Fin (Fintype.card σ + 1) → ι := Fin.cons a (P.map ∘ eσ)
  have hinj : Function.Injective v := by
    intro i j
    refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
    · simp
    · intro h
      exact (ha _ h.symm).elim
    · intro h
      exact (ha _ h).elim
    · intro h
      exact congrArg Fin.succ (eσ.injective (P.map_inj h))
  let e := Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card v).2
    ⟨hinj, by simpa using hdim.symm⟩)
  refine ⟨_, P.reindex e eσ, fun i => ?_⟩
  change e.symm (P.map (eσ i)) = i.succ
  apply e.injective
  rw [e.apply_symm_apply]
  rfl

/-- The Jacobian derivation of a relative-dimension-one standard smooth chart takes
its free coordinate to a unit. Its image therefore generates the unit ideal. -/
theorem algebra_chart (h : Algebra.IsStandardSmoothOfRelativeDimension 1 A B) :
    ∃ (d : Derivation A B B) (n : ℕ)
      (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)),
      (∀ p, d (aeval P.val p) = aeval P.val (jac P.relation p)) ∧
      Ideal.span (Set.range d) = ⊤ ∧
      Algebra.FormallyUnramified A (B ⧸ Ideal.span (Set.range d)) := by
  obtain ⟨n, P, hP⟩ := normalPresentation h
  obtain ⟨d, hd⟩ := descends P.toPresentation
  have hv : d (P.val 0) = P.jacobian := by
    simpa only [aeval_X] using (hd (MvPolynomial.X 0)).trans (jac_free_var P hP)
  have ht : Ideal.span (Set.range d) = ⊤ := Ideal.eq_top_of_isUnit_mem _
    (Ideal.subset_span ⟨P.val 0, rfl⟩) (hv ▸ P.jacobian_isUnit)
  let : Subsingleton (B ⧸ Ideal.span (Set.range d)) :=
    Ideal.Quotient.subsingleton_iff.mpr ht
  refine ⟨d, n, P.toPresentation, hd, ht, ?_⟩
  exact Algebra.FormallyUnramified.of_surjective (Algebra.ofId A _) fun x =>
    ⟨0, Subsingleton.elim _ x⟩

open AlgebraicGeometry CategoryTheory Opposite

/-- Every smooth relative curve has the affine Jacobian charts used by the model predicate. -/
theorem exists_affine_chart {X T : Scheme.{0}} (f : X ⟶ T)
    [SmoothOfRelativeDimension 1 f] (x : X) :
    ∃ (U : X.Opens) (δ : X.presheaf.obj (op U) → X.presheaf.obj (op U)), x ∈ U ∧
      ∃ (V : T.Opens) (e : U ≤ (TopologicalSpace.Opens.map f.base).obj V),
        IsAffineOpen U ∧ IsAffineOpen V ∧
        letI := (f.appLE V U e).hom.toAlgebra
        ∃ (d : Derivation (T.presheaf.obj (op V)) (X.presheaf.obj (op U))
          (X.presheaf.obj (op U))), (∀ a, d a = δ a) ∧
          (∃ (n : ℕ) (P : Algebra.Presentation (T.presheaf.obj (op V))
            (X.presheaf.obj (op U)) (Fin (n + 1)) (Fin n)),
            ∀ p, d (aeval P.val p) = aeval P.val (jac P.relation p)) ∧
          Algebra.FormallyUnramified (T.presheaf.obj (op V))
            ((X.presheaf.obj (op U)) ⧸ Ideal.span (Set.range d)) := by
  obtain ⟨V, hV, U, hU, hx, e, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := f) x
  let := (f.appLE V U e).hom.toAlgebra
  obtain ⟨d, n, P, hd, _, hur⟩ := algebra_chart hs
  exact ⟨U, d, hx, V, e, hU, hV, d, fun _ => rfl, ⟨n, P, hd⟩, hur⟩

end
end ParshinSmoothChart
