import Mathlib

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinGlobalSectionFiniteSpan.Defs at 47fa4090b. -/

namespace PsiFibreParshinGSFS

open CategoryTheory AlgebraicGeometry

noncomputable section

/-- The chart predicate of the frozen statement. -/
def jacP {A : Type} [CommRing A] {n : ℕ} (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    (p : MvPolynomial (Fin (n + 1)) A) : MvPolynomial (Fin (n + 1)) A :=
  (Matrix.of fun i j => MvPolynomial.pderiv j (Fin.cons (α := fun _ => _) p f i)).det

/-- The chart predicate of the frozen statement. -/
def chartP {X T : Scheme.{0}} (f : X ⟶ T) (U : X.Opens) (δ : Γ(X, U) → Γ(X, U)) : Prop :=
  ∃ (V : T.Opens) (h : U ≤ f ⁻¹ᵁ V), IsAffineOpen U ∧ IsAffineOpen V ∧
    letI := (f.appLE V U h).hom.toAlgebra
    ∃ d : Derivation Γ(T, V) Γ(X, U) Γ(X, U), (∀ a, d a = δ a) ∧
      (∃ (n : ℕ) (P : Algebra.Presentation Γ(T, V) Γ(X, U) (Fin (n + 1)) (Fin n)),
        ∀ p, d (MvPolynomial.aeval P.val p) = MvPolynomial.aeval P.val (jacP P.relation p)) ∧
      Algebra.FormallyUnramified Γ(T, V) (Γ(X, U) ⧸ Ideal.span (Set.range d))

/-- Restriction of sections to the function field. -/
abbrev resP {C X : Scheme.{0}} [IsIntegral C] (i : C ⟶ X) (U : X.Opens)
    (h : genericPoint C ∈ i ⁻¹ᵁ U) : Γ(X, U) →+* C.functionField :=
  (i.app U ≫ C.presheaf.germ _ _ h).hom

/-- The local ring `O_{C,y}` inside the function field. -/
abbrev stalkRange {C : Scheme.{0}} [IsIntegral C] (y : C) : Subring C.functionField :=
  (algebraMap (C.presheaf.stalk y) C.functionField).range

lemma res_mem_stalk {C X : Scheme.{0}} [IsIntegral C] (i : C ⟶ X) (U : X.Opens)
    (h : genericPoint C ∈ i ⁻¹ᵁ U) (y : C) (hy : i y ∈ U) (a : Γ(X, U)) :
    resP i U h a ∈ stalkRange y := by
  have hy' : y ∈ i ⁻¹ᵁ U := hy
  refine ⟨C.presheaf.germ (i ⁻¹ᵁ U) y hy' (i.app U a), ?_⟩
  have := TopCat.Presheaf.germ_stalkSpecializes C.presheaf (U := i ⁻¹ᵁ U) hy'
    ((genericPoint_spec C).specializes trivial)
  show (C.presheaf.germ (i ⁻¹ᵁ U) y hy' ≫ C.presheaf.stalkSpecializes
    ((genericPoint_spec C).specializes trivial)).hom (i.app U a) = _
  rw [this]
  rfl

end

end PsiFibreParshinGSFS
