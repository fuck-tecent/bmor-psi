import Mathlib
import Conjectures.EmberEdisonNumberTheory.OeisBombieriLangAffineNondensity.AffineNonDensity

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of markprizmic1-source.
https://github.com/markprizmic1-source/oeis-conjecture-proofs/blob/b8bf9bcef11f6832802cbbe1bedb9827433b5bf3/paper/erdos212_erdos_ulam.tex
-/

theorem Conjectures.EmberEdisonNumberTheory.OeisBombieriLangAffineNondensity : (∀ {K A : Type} [Field K] [CommRing A] [Algebra K A] [IsDomain A],
  ¬ IsField A →
  ∀ {X : AlgebraicGeometry.Scheme.{0}} [IrreducibleSpace X]
  (π : Quiver.Hom X (AlgebraicGeometry.Spec (CommRingCat.of K)))
  (j : Quiver.Hom (AlgebraicGeometry.Spec (CommRingCat.of A)) X)
  [AlgebraicGeometry.IsOpenImmersion j],
  CategoryTheory.CategoryStruct.comp j π = AlgebraicGeometry.Spec.algebraMap K A →
  ∀ E : Set X, IsClosed E → E ≠ Set.univ →
  Set.Finite {x : Quiver.Hom (AlgebraicGeometry.Spec (CommRingCat.of K)) X |
    CategoryTheory.CategoryStruct.comp x π = AlgebraicGeometry.Spec.algebraMap K K ∧
      Set.range x ⊆ Eᶜ} →
  ¬ Dense (Set.range (fun φ : A →ₐ[K] K =>
    PrimeSpectrum.comap φ.toRingHom (IsLocalRing.closedPoint K)))) := by
  intro K A _ _ _ _ hA X _ π j _ hbase E hclosed hproper hfinite
  exact BombieriLangTransfer.not_zariskiDense_of_finite_good_morphisms
    π hA j hbase E hclosed hproper hfinite
