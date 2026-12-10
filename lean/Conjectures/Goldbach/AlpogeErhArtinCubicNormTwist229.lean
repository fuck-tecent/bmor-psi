import Mathlib
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.Assembly

theorem Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229 : ((
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)
) → (
  (
    ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
      [IsGalois K L] (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (L ≃ₐ[K] L) V), Nontrivial V →
      (∀ W : Submodule ℂ V, (∀ g, ∀ x ∈ W, ρ g x ∈ W) → W = ⊥ ∨ W = ⊤) →
      (∃ g, ρ g ≠ 1) →
      (∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K), ∃ P : ℂ → ℂ,
        ∃ Q : Ideal (NumberField.RingOfIntegers L), Q.IsPrime ∧
          Q.comap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L)) = v.asIdeal ∧
          ∃ σ : L ≃ₐ[K] L,
            (∀ x : NumberField.RingOfIntegers L,
              σ • x - x ^ Nat.card (NumberField.RingOfIntegers K ⧸ v.asIdeal) ∈ Q) ∧
            ∃ A : Module.End ℂ (Representation.invariants (ρ.comp (Q.inertia (L ≃ₐ[K] L)).subtype)),
              (∀ x : Representation.invariants (ρ.comp (Q.inertia (L ≃ₐ[K] L)).subtype), (A x : V) = ρ σ x) ∧
              ∀ z : ℂ, P z = LinearMap.det (1 - z • A)) ∧
      ∀ P : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → ℂ → ℂ,
        (∀ v, ∃ Q : Ideal (NumberField.RingOfIntegers L), Q.IsPrime ∧
          Q.comap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L)) = v.asIdeal ∧
          ∃ σ : L ≃ₐ[K] L,
            (∀ x : NumberField.RingOfIntegers L,
              σ • x - x ^ Nat.card (NumberField.RingOfIntegers K ⧸ v.asIdeal) ∈ Q) ∧
            ∃ A : Module.End ℂ (Representation.invariants (ρ.comp (Q.inertia (L ≃ₐ[K] L)).subtype)),
              (∀ x : Representation.invariants (ρ.comp (Q.inertia (L ≃ₐ[K] L)).subtype), (A x : V) = ρ σ x) ∧
              ∀ z : ℂ, P v z = LinearMap.det (1 - z • A)) →
        ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
          HasProd (fun v => (P v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s)
  ) → (
    by
      classical
      exact
        let rootCount : ℕ → ℕ := fun p =>
          ((Finset.range p).filter (fun a => (a ^ 3 + 1) % p = (4 * a) % p)).card
        let normTwistError : Prop :=
          ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (chi : DirichletCharacter ℂ q)
            (X : ℕ), 2 ≤ X → (q : ℝ) ≤ (Real.log X) ^ 8 →
            ‖∑ p ∈ (Finset.Icc 2 X).filter (fun p => p.Prime ∧ p ≠ 229),
              (↑(((rootCount p : ℝ) - 1) * Real.log p) : ℂ) * chi p‖ ≤
                C * Real.rpow (X : ℝ) (3 / 4) * Real.log (2 * (q : ℝ) * X) ^ 4
        normTwistError
  )
)) := fun hERH hArtin => AlpogeCubic229.main_alpoge_erh_artin_cubic_norm_twist_229 hERH hArtin
