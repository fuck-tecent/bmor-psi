import Conjectures.JoshiAbc.AlpogeParshinGeometricFibreCriterion.NodeChartShell

/-!
# PG3 interface: sub-blocks of `ParshinFibre.nodeChart` (frozen sub-block statements)

Blocks:
* N1 `GeomToAlgStmt`   : scheme data → ring data on an affine open around a non-smooth point.
* N2 `LciStmt`         : ring version: at a geometric node, `B[1/g]` has an `(n+1, n)` presentation.
* N3 `UnramStmt`       : ring version: Jacobian quotient of any `(n+1, n)` presentation of `B[1/g]`
                         is formally unramified, if every prime of `B[1/g]` is smooth or a node.
* N0 (PG3)             : assembly `nodeChart_of_blocks` and the base-ring transfer `A ≅ Γ(Spec A, ⊤)`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace ParshinFibre.NodeSpec

/-- Ring-level split node in a geometric fibre at the prime `P` of the `A`-algebra `B`:
some algebraically closed `k` over `A`, a prime `P'` of `k ⊗[A] B` over `P`, and a common
étale neighbourhood of `P'` and of the origin of `k[x0,x1]/(x0 x1)`. -/
def GeomNodeAt (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (P : Ideal B) : Prop :=
  ∃ (k : Type) (_ : Field k) (_ : IsAlgClosed k) (_ : Algebra A k)
    (P' : Ideal (TensorProduct A k B)), P'.IsPrime ∧
    P'.comap (Algebra.TensorProduct.includeRight.toRingHom) = P ∧
    ∃ (C : Type) (_ : CommRing C) (φ : TensorProduct A k B →+* C) (ψ : NodeRing (0 : k) →+* C)
      (Q : Ideal C), Q.IsPrime ∧ φ.Etale ∧ ψ.Etale ∧
      (∀ a : k, φ (algebraMap k _ a) = ψ (algebraMap k _ a)) ∧
      Q.comap φ = P' ∧ ∀ j, Ideal.Quotient.mk _ (MvPolynomial.X j) ∈ Q.comap ψ

/-- Smooth point of relative dimension at most one:
formally smooth and `Ω ⊗ κ(Q)` of dimension at most one. -/
def SmoothDimLeOne (A B : Type) [CommRing A] [CommRing B] [Algebra A B] (Q : Ideal B)
    [Q.IsPrime] : Prop :=
  Algebra.FormallySmooth A (Localization.AtPrime Q) ∧
    Module.finrank Q.ResidueField
      (TensorProduct (Localization.AtPrime Q) Q.ResidueField
        Ω[Localization.AtPrime Q⁄A]) ≤ 1

/-- Common setting for N2 and N3: Dedekind base with number-field fraction field
(so every residue field is perfect), `B` flat and finitely presented. -/
abbrev Setting (E A B : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A]
    [Algebra A E] [IsFractionRing A E] [CommRing B] [Algebra A B] : Prop :=
  Module.Flat A B ∧ Algebra.FinitePresentation A B

/-- N2: local complete intersection presentation at a geometric node. -/
def LciStmt : Prop :=
  ∀ (E A B : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] [CommRing B] [Algebra A B],
    Setting E A B →
    ∀ (P : Ideal B) [P.IsPrime],
      ¬ Algebra.FormallySmooth A (Localization.AtPrime P) → GeomNodeAt A B P →
      ∃ g ∉ P, ∃ n : ℕ,
        Nonempty (Algebra.Presentation A (Localization.Away g) (Fin (n + 1)) (Fin n))

/-- N3: the Jacobian quotient is unramified when every point is smooth or a geometric node. -/
def UnramStmt : Prop :=
  ∀ (E A B : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] [CommRing B] [Algebra A B],
    Setting E A B →
    ∀ (g : B) (n : ℕ) (Pr : Algebra.Presentation A (Localization.Away g) (Fin (n + 1)) (Fin n)),
      (∀ (Q : Ideal B) [Q.IsPrime], g ∉ Q →
        SmoothDimLeOne A B Q ∨ GeomNodeAt A B Q) →
      Algebra.FormallyUnramified A
        (Localization.Away g ⧸ Ideal.span (Set.range (ParshinJacobian.descended Pr)))

/-- Algebra structure `A → Γ(X, U)` through `Γ(Spec A, ⊤) ≅ A`. -/
noncomputable abbrev sectionsAlgebra {A : Type} [CommRing A] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of A)) (U : X.Opens) : Algebra A Γ(X, U) :=
  ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appLE ⊤ U le_top).hom.toAlgebra

/-- N1: from the scheme hypotheses to ring data around a non-smooth point. -/
def GeomToAlgStmt : Prop :=
  ∀ (E A : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] (C : Scheme.{0}) (t : C ⟶ Spec (.of E))
    [SmoothOfRelativeDimension 1 t] [IsProper t] [GeometricallyIntegral t]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of A)) (i : C ⟶ X),
    Cart t f i → IsProper f → Flat f → GeomFibres f →
    ∀ y : X, ¬ (f.stalkMap y).hom.FormallySmooth →
      ∃ (U : X.Opens) (hU : IsAffineOpen U) (hy : y ∈ U),
        letI := sectionsAlgebra f U
        Setting E A Γ(X, U) ∧
        (∀ (Q : Ideal Γ(X, U)) [Q.IsPrime],
          SmoothDimLeOne A Γ(X, U) Q ∨ GeomNodeAt A Γ(X, U) Q) ∧
        ¬ Algebra.FormallySmooth A (Localization.AtPrime (hU.primeIdealOf ⟨y, hy⟩).asIdeal) ∧
        GeomNodeAt A Γ(X, U) (hU.primeIdealOf ⟨y, hy⟩).asIdeal


/-- N2f (fibre part of N2): for any presentation `π : A[x₀..x_m] → B` with kernel `I`,
at a non-smooth geometric node `P`, the kernel is generated near `q = π⁻¹P` by `m`
elements of `I`, modulo `pA[x]` (i.e. on the fibre over `p = P ∩ A`).
PG3 lifts this to `A` with flatness (`NodeChartLift`) and builds the presentation. -/
def FibreGenStmt : Prop :=
  ∀ (E A B : Type) [Field E] [NumberField E] [CommRing A] [IsDedekindDomain A] [Algebra A E]
    [IsFractionRing A E] [CommRing B] [Algebra A B],
    Setting E A B →
    ∀ (P : Ideal B) [P.IsPrime],
      ¬ Algebra.FormallySmooth A (Localization.AtPrime P) → GeomNodeAt A B P →
      ∀ (m : ℕ) (π : MvPolynomial (Fin (m + 1)) A →ₐ[A] B), Function.Surjective π →
        ∃ (h : MvPolynomial (Fin (m + 1)) A) (f : Fin m → MvPolynomial (Fin (m + 1)) A),
          h ∉ P.comap π ∧ (∀ i, π (f i) = 0) ∧
          ∀ x, π x = 0 → h * x ∈ Ideal.span (Set.range f) ⊔
            (P.comap (algebraMap A B)).map (algebraMap A (MvPolynomial (Fin (m + 1)) A))

end ParshinFibre.NodeSpec
