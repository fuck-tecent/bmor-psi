import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Unramified.Basic
import Mathlib.Tactic.Ring

open MvPolynomial
open scoped BigOperators

namespace ParshinJacobian

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n : ℕ}

noncomputable def determinant (f : Fin n → MvPolynomial (Fin (n+1)) R)
    (p : MvPolynomial (Fin (n+1)) R) :=
  (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p f i)).det

noncomputable def polynomialDerivation (f : Fin n → MvPolynomial (Fin (n+1)) R) :
    Derivation R (MvPolynomial (Fin (n+1)) R) (MvPolynomial (Fin (n+1)) R) :=
  ∑ j : Fin (n+1), ((-1) ^ (j : ℕ) *
    (Matrix.of fun (i k : Fin n) => pderiv (j.succAbove k) (f i)).det) • pderiv j

theorem polynomialDerivation_apply (f : Fin n → MvPolynomial (Fin (n+1)) R)
    (p : MvPolynomial (Fin (n+1)) R) : polynomialDerivation f p = determinant f p := by
  classical
  rw [determinant, Matrix.det_succ_row_zero]
  simp only [polynomialDerivation, sum_apply, smul_apply, smul_eq_mul,
    Matrix.of_apply, Fin.cons_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have h : (Matrix.of fun i k => pderiv k (Fin.cons (α := fun _ => _) p f i)).submatrix
      Fin.succ j.succAbove = (Matrix.of fun (i k : Fin n) => pderiv (j.succAbove k) (f i)) := by
    ext i k; simp
  rw [h]
  ring

theorem determinant_relation (f : Fin n → MvPolynomial (Fin (n+1)) R) (i : Fin n) :
    determinant f (f i) = 0 := by
  apply Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm
  ext k
  simp

theorem respects_ker (P : Algebra.Presentation R S (Fin (n+1)) (Fin n))
    {p : MvPolynomial (Fin (n+1)) R} (hp : aeval P.val p = 0) :
    aeval P.val (polynomialDerivation P.relation p) = 0 := by
  have hp' : p ∈ Ideal.span (Set.range P.relation) := by
    rwa [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val, RingHom.mem_ker]
  clear hp
  induction hp' using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    simp [polynomialDerivation_apply, determinant_relation]
  | zero => simp
  | add a b ha hb ia ib => simp [map_add, ia, ib]
  | smul a b hb ih =>
    have hb' : aeval P.val b = 0 := by
      change b ∈ Ideal.span (Set.range P.relation) at hb
      rwa [P.span_range_relation_eq_ker, P.ker_eq_ker_aeval_val, RingHom.mem_ker] at hb
    simp [smul_eq_mul, Derivation.leibniz, ih, hb']

noncomputable def descended (P : Algebra.Presentation R S (Fin (n+1)) (Fin n)) :
    Derivation R S S :=
  Derivation.liftOfSurjective P.aeval_val_surjective (d := polynomialDerivation P.relation)
    (fun _ h => respects_ker P h)

theorem descended_aeval (P : Algebra.Presentation R S (Fin (n+1)) (Fin n))
    (p : MvPolynomial (Fin (n+1)) R) :
    descended P (aeval P.val p) = aeval P.val (determinant P.relation p) := by
  rw [descended, Derivation.liftOfSurjective_apply, polynomialDerivation_apply]

theorem determinant_X_zero (f : Fin n → MvPolynomial (Fin (n+1)) R) :
    determinant f (X 0) = (Matrix.of fun i j : Fin n => pderiv j.succ (f i)).det := by
  classical
  rw [determinant, Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp only [Matrix.of_apply, Fin.cons_zero, pderiv_X_self, Fin.val_zero, pow_zero,
      one_mul]
    congr 1
  · intro j hj hj0
    simp [pderiv_X_of_ne hj0.symm]
  · simp

theorem jacobian_range_top (P : Algebra.SubmersivePresentation R S (Fin (n+1)) (Fin n))
    (hmap : ∀ i, P.map i = i.succ) :
    Ideal.span (Set.range (descended P.toPresentation)) = ⊤ := by
  classical
  have hval : descended P.toPresentation (P.val 0) = P.jacobian := by
    calc
      _ = aeval P.val (determinant P.relation (X 0)) := by
        simpa using descended_aeval P.toPresentation (X 0)
      _ = P.jacobian := by
        rw [determinant_X_zero, P.jacobian_eq_jacobiMatrix_det, P.algebraMap_apply,
          ← Matrix.det_transpose]
        apply congrArg (aeval (R := R) P.val)
        apply congrArg Matrix.det
        ext i j
        simp [Algebra.PreSubmersivePresentation.jacobiMatrix_apply, hmap]
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨P.val 0, hval⟩) P.jacobian_isUnit

theorem normalized_presentation [H : Algebra.IsStandardSmoothOfRelativeDimension 1 R S] :
    ∃ (n : ℕ) (P : Algebra.SubmersivePresentation R S (Fin (n+1)) (Fin n)),
      ∀ i, P.map i = i.succ := by
  classical
  obtain ⟨ι, σ, hσ, hι, P, hdim⟩ := H.out
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite σ
  have hc : Fintype.card ι = Fintype.card σ + 1 := by
    change Nat.card ι - Nat.card σ = 1 at hdim
    simp only [Nat.card_eq_fintype_card] at hdim
    omega
  obtain ⟨v, hv⟩ : ∃ v, v ∉ Set.range P.map := by
    by_contra! h
    have hle := Fintype.card_le_of_surjective P.map (fun v => h v)
    omega
  let f := (Fintype.equivFin σ).symm
  let a : Fin (Fintype.card σ + 1) → ι := Fin.cons v (P.map ∘ f)
  have ha : Function.Injective a := Fin.cons_injective_of_injective
    (fun ⟨j, hj⟩ => hv ⟨f j, hj⟩) (P.map_inj.comp f.injective)
  let e := Equiv.ofBijective a ((Fintype.bijective_iff_injective_and_card a).mpr
    ⟨ha, by simpa using hc.symm⟩)
  refine ⟨Fintype.card σ, P.reindex e f, ?_⟩
  intro i
  change e.symm (P.map (f i)) = i.succ
  apply e.injective
  rw [e.apply_symm_apply]
  change P.map (f i) = Fin.cons (α := fun _ => ι) v (P.map ∘ f) i.succ
  simp

open CategoryTheory AlgebraicGeometry

theorem curve_chart {X Y : Scheme} (f : X ⟶ Y) [SmoothOfRelativeDimension 1 f] (y : X) :
    ∃ (U : X.Opens) (δ : X.presheaf.obj (Opposite.op U) → X.presheaf.obj (Opposite.op U)),
      y ∈ U ∧ ∃ (V : Y.Opens) (h : U ≤ (TopologicalSpace.Opens.map f.base).obj V),
        IsAffineOpen U ∧ IsAffineOpen V ∧
        letI := (f.appLE V U h).hom.toAlgebra
        ∃ d : Derivation (Y.presheaf.obj (Opposite.op V)) (X.presheaf.obj (Opposite.op U))
          (X.presheaf.obj (Opposite.op U)), (∀ a, d a = δ a) ∧
          (∃ (n : ℕ) (P : Algebra.Presentation (Y.presheaf.obj (Opposite.op V))
            (X.presheaf.obj (Opposite.op U)) (Fin (n + 1)) (Fin n)),
            ∀ p, d (aeval P.val p) = aeval P.val (determinant P.relation p)) ∧
          Algebra.FormallyUnramified (Y.presheaf.obj (Opposite.op V))
            (X.presheaf.obj (Opposite.op U) ⧸ Ideal.span (Set.range d)) := by
  obtain ⟨V, hV, U, hU, hy, e, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := f) y
  let := (f.appLE V U e).hom.toAlgebra
  let : Algebra.IsStandardSmoothOfRelativeDimension 1 _ _ := hs
  obtain ⟨n, P, hP⟩ := normalized_presentation
    (R := Y.presheaf.obj (Opposite.op V)) (S := X.presheaf.obj (Opposite.op U))
  refine ⟨U, descended P.toPresentation, hy, V, e, hU, hV, descended P.toPresentation,
    fun _ => rfl, ⟨n, P.toPresentation, descended_aeval P.toPresentation⟩, ?_⟩
  rw [jacobian_range_top P hP]
  exact Algebra.FormallyUnramified.of_surjective
    (Algebra.ofId _ _) (fun y => ⟨0, Subsingleton.elim _ _⟩)

end ParshinJacobian
