import Mathlib
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.CubicField229
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.AnalyticContinuationL
import Conjectures.Goldbach.AlpogeErhArtinCubicNormTwist229.EulerAndLogDeriv

/-!
# Nonvanishing of `LK_ext`, `LK_star`, `Lrat_ext`, `Lrat_star` on `Re s > 2/3` from ERH + Artin

This module proves that under the frozen hypotheses `ERHHyp` and `ArtinHyp`:
1. For every `q ≥ 1`, `Polynomial.cyclotomic q K229` is irreducible over `K229` (using
   `not_isGalois_K229` and abelianness of `Gal(CyclotomicField q ℚ / ℚ)`), so
   `Gal(CyclotomicField q K229 / K229) ≃* (ZMod q)ˣ`.
2. For any number field `K` with `Irreducible (Polynomial.cyclotomic q K)` and any nontrivial
   `ψ : (ZMod q)ˣ →* ℂˣ`, the 1-dimensional Artin L-function `f_ψ` is entire (by `ArtinHyp`)
   and satisfies `Z_K * ∏_{ψ ≠ 1} f_ψ = Z_{L_q}` on `ℂ`, hence `f_ψ s ≠ 0` on `1/2 < s.re`
   (by `ERHHyp`).
3. Matching the Euler products at all primes `v` coprime to `q` and isolating the finitely many
   primes dividing `q` yields nonvanishing of `LK_ext`, `LK_star`, `Lrat_ext`, and `Lrat_star`
   on `{s : ℂ | 2 / 3 < s.re}`.
-/

namespace AlpogeCubic229

open scoped BigOperators Classical NumberField Polynomial Topology

noncomputable section

/-- Exact frozen ERH hypothesis from the target theorem. -/
def ERHHyp : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ Z : ℂ → ℂ, Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta F s) ∧
      (∀ s : ℂ, 0 < s.re → Z s = 0 → s.re = 1 / 2)

/-- Exact frozen Artin holomorphy hypothesis from the target theorem. -/
def ArtinHyp : Prop :=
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

/-! ### Helper lemmas -/

theorem differentiableOn_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) (U : Set ℂ)
    (hf : ∀ i ∈ S, DifferentiableOn ℂ (f i) U) :
    DifferentiableOn ℂ (fun s => ∏ i ∈ S, f i s) U := by
  induction S using Finset.induction_on with
  | empty => simpa using differentiableOn_const (1 : ℂ)
  | insert a S ha ih =>
    have heq : (fun s => ∏ i ∈ insert a S, f i s) = fun s => f a s * ∏ i ∈ S, f i s := by
      ext s; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a S)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem differentiable_finset_prod {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ S, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun s => ∏ i ∈ S, f i s) := by
  induction S using Finset.induction_on with
  | empty => simpa using differentiable_const (1 : ℂ)
  | insert a S ha ih =>
    have heq : (fun s => ∏ i ∈ insert a S, f i s) = fun s => f a s * ∏ i ∈ S, f i s := by
      ext s; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a S)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Factorization `X ^ n - 1 = ∏ k ∈ Finset.range n, (X - C (ζ ^ k))` over any field
containing a primitive `n`-th root of unity `ζ`. -/
theorem X_pow_sub_one_eq_prod_range {R : Type*} [Field R] {ζ : R} {n : ℕ}
    (hn : 0 < n) (hζ : IsPrimitiveRoot ζ n) :
    (Polynomial.X ^ n - 1 : R[X]) =
      ∏ k ∈ Finset.range n, (Polynomial.X - Polynomial.C (ζ ^ k)) := by
  have h1 : (Polynomial.X ^ n - 1 : R[X]) =
      ∏ μ ∈ Polynomial.nthRootsFinset n (1 : R), (Polynomial.X - Polynomial.C μ) :=
    Polynomial.X_pow_sub_one_eq_prod hn hζ
  rw [h1]
  refine (Finset.prod_bij (fun k _ => ζ ^ k) ?_ ?_ ?_ ?_).symm
  · intro k _
    rw [Polynomial.mem_nthRootsFinset hn, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · intro k1 hk1 k2 hk2 heq
    exact hζ.injOn_pow hk1 hk2 heq
  · intro μ hμ
    rw [Polynomial.mem_nthRootsFinset hn] at hμ
    haveI : NeZero n := ⟨hn.ne'⟩
    obtain ⟨k, hk, hkeq⟩ := hζ.eq_pow_of_pow_eq_one hμ
    exact ⟨k, Finset.mem_range.mpr hk, hkeq⟩
  · intro _ _; rfl

/-! ### Part 1: Irreducibility of `Polynomial.cyclotomic q K229` for all `q ≥ 1` -/

/-- Bridges the `Algebra ℚ` instance diamond on `CyclotomicField q ℚ`. -/
theorem isCyclotomicExtension_cyclotomicField_rat (q : ℕ) [NeZero q] :
    IsCyclotomicExtension {q} ℚ (CyclotomicField q ℚ) := by
  have : NeZero (q : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne q)⟩
  have h : @IsCyclotomicExtension {q} ℚ (CyclotomicField q ℚ) _ _ (CyclotomicField.algebra q ℚ) :=
    @CyclotomicField.isCyclotomicExtension q ‹NeZero q› ℚ _ _
  have halg : CyclotomicField.algebra q ℚ = (inferInstance : Algebra ℚ (CyclotomicField q ℚ)) := by
    apply Algebra.algebra_ext
    intro r
    exact RingHom.congr_fun (Subsingleton.elim _ _) r
  exact Eq.mp (congrArg (fun a => @IsCyclotomicExtension {q} ℚ (CyclotomicField q ℚ) _ _ a) halg) h

/-- `f229` has no root in `CyclotomicField q ℚ`, because `K229` is not Galois over `ℚ`
whereas every intermediate field of the abelian extension `CyclotomicField q ℚ / ℚ` is Galois. -/
theorem f229_no_root_in_cyclotomic_rat (q : ℕ) [NeZero q] :
    ∀ r : CyclotomicField q ℚ, Polynomial.aeval r f229 ≠ 0 := by
  intro r hr
  have : IsCyclotomicExtension {q} ℚ (CyclotomicField q ℚ) :=
    isCyclotomicExtension_cyclotomicField_rat q
  have : IsGalois ℚ (CyclotomicField q ℚ) :=
    IsCyclotomicExtension.isGalois {q} ℚ (CyclotomicField q ℚ)
  let φ : K229 →ₐ[ℚ] CyclotomicField q ℚ :=
    AdjoinRoot.liftAlgHom f229 (Algebra.ofId ℚ (CyclotomicField q ℚ)) r
      (by simpa [Polynomial.aeval_def] using hr)
  let F : IntermediateField ℚ (CyclotomicField q ℚ) := φ.fieldRange
  have hnorm_sub : F.fixingSubgroup.Normal := by
    let eQ : (CyclotomicField q ℚ ≃ₐ[ℚ] CyclotomicField q ℚ) ≃* (ZMod q)ˣ :=
      IsCyclotomicExtension.Rat.galEquivZMod q (CyclotomicField q ℚ)
    refine ⟨fun n hn g => ?_⟩
    have hcomm : g * n * g⁻¹ = n := by
      apply eQ.injective
      rw [map_mul, map_mul, map_inv, mul_comm (eQ g) (eQ n), mul_assoc, mul_inv_cancel, mul_one]
    rwa [hcomm]
  have hgalF : IsGalois ℚ F := (InfiniteGalois.normal_iff_isGalois F).mp hnorm_sub
  let eKF : K229 ≃ₐ[ℚ] F := AlgEquiv.ofInjectiveField φ
  have hnormK : Normal ℚ K229 := Normal.of_algEquiv eKF.symm
  have hgalK : IsGalois ℚ K229 := { to_isSeparable := inferInstance, to_normal := hnormK }
  exact not_isGalois_K229 hgalK

/-- `f229` remains irreducible over `CyclotomicField q ℚ` (since it is a cubic with no root). -/
theorem f229_irreducible_over_cyclotomic_rat (q : ℕ) [NeZero q] :
    Irreducible (f229.map (algebraMap ℚ (CyclotomicField q ℚ))) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ (CyclotomicField q ℚ)).injective,
      f229_natDegree]
    decide
  · intro r hr
    apply f229_no_root_in_cyclotomic_rat q r
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
    exact hr

set_option maxHeartbeats 800000 in
/-- For every `q ≥ 1`, `Polynomial.cyclotomic q K229` is irreducible over `K229`. -/
theorem irreducible_cyclotomic_K229 (q : ℕ) [NeZero q] :
    Irreducible (Polynomial.cyclotomic q K229) := by
  have : IsCyclotomicExtension {q} ℚ (CyclotomicField q ℚ) :=
    isCyclotomicExtension_cyclotomicField_rat q
  have : NeZero (q : K229) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne q)⟩
  have hζ_spec : IsPrimitiveRoot (IsCyclotomicExtension.zeta q K229 (CyclotomicField q K229)) q :=
    IsCyclotomicExtension.zeta_spec q K229 (CyclotomicField q K229)
  -- Embed CyclotomicField q ℚ into CyclotomicField q K229 as a ℚ-algebra
  have hsplits : ((Polynomial.X ^ q - 1 : ℚ[X]).map (algebraMap ℚ (CyclotomicField q K229))).Splits := by
    have hspK : ((Polynomial.X ^ q - 1 : K229[X]).map (algebraMap K229 (CyclotomicField q K229))).Splits :=
      IsCyclotomicExtension.splits_X_pow_sub_one K229 (CyclotomicField q K229) (Set.mem_singleton q)
    simpa using hspK
  have : Polynomial.IsSplittingField ℚ (CyclotomicField q ℚ) (Polynomial.X ^ q - 1) :=
    IsCyclotomicExtension.isSplittingField_X_pow_sub_one q ℚ (CyclotomicField q ℚ)
  let ι : CyclotomicField q ℚ →ₐ[ℚ] CyclotomicField q K229 :=
    Polynomial.IsSplittingField.lift (CyclotomicField q ℚ) (Polynomial.X ^ q - 1) hsplits
  letI : Algebra (CyclotomicField q ℚ) (CyclotomicField q K229) := ι.toAlgebra
  have : IsScalarTower ℚ (CyclotomicField q ℚ) (CyclotomicField q K229) :=
    IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  -- αL := algebraMap K229 (CyclotomicField q K229) αK is a root of the irreducible cubic over CyclotomicField q ℚ
  let αL : CyclotomicField q K229 := algebraMap K229 (CyclotomicField q K229) αK
  have hα_root : Polynomial.aeval αL (f229.map (algebraMap ℚ (CyclotomicField q ℚ))) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    change Polynomial.aeval (algebraMap K229 (CyclotomicField q K229) αK) f229 = 0
    rw [Polynomial.aeval_algebraMap_apply]
    have hroot : Polynomial.aeval αK f229 = 0 := by
      unfold αK
      rw [Polynomial.aeval_def]
      exact AdjoinRoot.eval₂_root f229
    rw [hroot, map_zero]
  have hirr_Qq : Irreducible (f229.map (algebraMap ℚ (CyclotomicField q ℚ))) :=
    f229_irreducible_over_cyclotomic_rat q
  have hminpoly_α : minpoly (CyclotomicField q ℚ) αL = f229.map (algebraMap ℚ (CyclotomicField q ℚ)) :=
    (minpoly.eq_of_irreducible_of_monic hirr_Qq hα_root (f229_monic.map _)).symm
  have hdeg_min : (minpoly (CyclotomicField q ℚ) αL).natDegree = 3 := by
    rw [hminpoly_α, Polynomial.natDegree_map_eq_of_injective (algebraMap ℚ (CyclotomicField q ℚ)).injective]
    exact f229_natDegree
  haveI : FiniteDimensional (CyclotomicField q ℚ) (CyclotomicField q K229) :=
    FiniteDimensional.right ℚ (CyclotomicField q ℚ) (CyclotomicField q K229)
  have hfin_Qq_Lq : 3 ≤ Module.finrank (CyclotomicField q ℚ) (CyclotomicField q K229) := by
    have hint : IsIntegral (CyclotomicField q ℚ) αL :=
      ⟨f229.map (algebraMap ℚ (CyclotomicField q ℚ)), f229_monic.map _, hα_root⟩
    have h1 : Module.finrank (CyclotomicField q ℚ)
        (IntermediateField.adjoin (CyclotomicField q ℚ) ({αL} : Set (CyclotomicField q K229))) = 3 := by
      rw [IntermediateField.adjoin.finrank hint, hdeg_min]
    have h2 : Module.finrank (CyclotomicField q ℚ)
        (IntermediateField.adjoin (CyclotomicField q ℚ) ({αL} : Set (CyclotomicField q K229))).toSubmodule ≤
        Module.finrank (CyclotomicField q ℚ) (CyclotomicField q K229) :=
      Submodule.finrank_le _
    exact h1.symm.le.trans h2
  -- Compare finranks over ℚ using the two towers
  have hfin_K : Module.finrank ℚ K229 = 3 := finrank_K229
  have hfin_Qq : Module.finrank ℚ (CyclotomicField q ℚ) = q.totient :=
    IsCyclotomicExtension.Rat.finrank q (CyclotomicField q ℚ)
  have hmul1 : Module.finrank ℚ K229 * Module.finrank K229 (CyclotomicField q K229) =
      Module.finrank ℚ (CyclotomicField q K229) :=
    Module.finrank_mul_finrank ℚ K229 (CyclotomicField q K229)
  have hmul2 : Module.finrank ℚ (CyclotomicField q ℚ) *
      Module.finrank (CyclotomicField q ℚ) (CyclotomicField q K229) =
      Module.finrank ℚ (CyclotomicField q K229) :=
    Module.finrank_mul_finrank ℚ (CyclotomicField q ℚ) (CyclotomicField q K229)
  have htot_le : q.totient ≤ Module.finrank K229 (CyclotomicField q K229) := by
    rw [hfin_K] at hmul1
    rw [hfin_Qq] at hmul2
    nlinarith
  -- Upper bound via minimal polynomial of ζ
  let ζ := IsCyclotomicExtension.zeta q K229 (CyclotomicField q K229)
  have hζ_int : IsIntegral K229 ζ := (hζ_spec.isIntegral (NeZero.pos q)).tower_top
  have hζ_cycl : Polynomial.aeval ζ (Polynomial.cyclotomic q K229) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      Polynomial.map_cyclotomic q (algebraMap K229 (CyclotomicField q K229))]
    exact hζ_spec.isRoot_cyclotomic (NeZero.pos q)
  have hdvd : minpoly K229 ζ ∣ Polynomial.cyclotomic q K229 := minpoly.dvd K229 ζ hζ_cycl
  have hgen : IntermediateField.adjoin K229 ({ζ} : Set (CyclotomicField q K229)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Algebra.adjoin K229 ({ζ} : Set (CyclotomicField q K229)) := by
      have htop := IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := K229) hζ_spec
      rw [htop]; trivial
    exact IntermediateField.algebra_adjoin_le_adjoin K229 ({ζ} : Set (CyclotomicField q K229)) hx
  have hfin_eq : Module.finrank K229 (CyclotomicField q K229) = (minpoly K229 ζ).natDegree := by
    have h1 := IntermediateField.adjoin.finrank hζ_int
    rw [hgen] at h1
    rw [← h1]
    exact (LinearEquiv.finrank_eq IntermediateField.topEquiv.toLinearEquiv).symm
  have hdeg_le : (minpoly K229 ζ).natDegree ≤ (Polynomial.cyclotomic q K229).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd (Polynomial.cyclotomic_ne_zero q K229)
  have hdeg_cycl : (Polynomial.cyclotomic q K229).natDegree = q.totient :=
    Polynomial.natDegree_cyclotomic q K229
  have hdeg_eq : (minpoly K229 ζ).natDegree = (Polynomial.cyclotomic q K229).natDegree := by omega
  have heq_poly : Polynomial.cyclotomic q K229 = minpoly K229 ζ :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hζ_int)
      (Polynomial.cyclotomic.monic q K229) hdvd hdeg_eq.ge
  rw [heq_poly]
  exact minpoly.irreducible hζ_int

/-! ### Part 2: Finite abelian character product & local Euler factor identity -/

/-- Polynomial identity `∏_{k < f} (1 - exp(2π i k / f) * z) = 1 - z ^ f` for `f ≥ 1`. -/
theorem prod_one_sub_rootOfUnity_mul (f : ℕ) (hf : 1 ≤ f) (z : ℂ) :
    ∏ k ∈ Finset.range f,
      (1 - Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (f : ℂ)) * z) = 1 - z ^ f := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (f : ℂ))
  have hω : IsPrimitiveRoot ω f := Complex.isPrimitiveRoot_exp f (by omega)
  have hpow : ∀ k : ℕ, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (f : ℂ)) = ω ^ k := fun k => by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hprod_eq : ∏ k ∈ Finset.range f, (1 - ω ^ k * z) = 1 - z ^ f := by
    by_cases hz : z = 0
    · subst hz
      have hf0 : f ≠ 0 := by omega
      simp [zero_pow hf0]
    · have hX := X_pow_sub_one_eq_prod_range (by omega : 0 < f) hω
      have heval := congrArg (Polynomial.eval z⁻¹) hX
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_prod, Polynomial.eval_C] at heval
      have hmul : (z ^ f) * ((z⁻¹) ^ f - 1) = 1 - z ^ f := by
        rw [mul_sub, mul_one, ← mul_pow, mul_inv_cancel₀ hz, one_pow]
      have hmul_prod : (z ^ f) * ∏ k ∈ Finset.range f, (z⁻¹ - ω ^ k) =
          ∏ k ∈ Finset.range f, (1 - ω ^ k * z) := by
        have hzf : z ^ f = ∏ _k ∈ Finset.range f, z := by simp
        rw [hzf, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [mul_sub, mul_inv_cancel₀ hz, mul_comm z (ω ^ k)]
      rw [← hmul_prod, ← heval, hmul]
  simpa [hpow] using hprod_eq

/-- For a finite cyclic group `H` generated by `g` of order `f ≥ 1`, the product over all
characters `η : H →* ℂˣ` of `(1 - (η g : ℂ) * z)` equals `1 - z ^ f`. -/
theorem prod_cyclic_chars_one_sub {A : Type*} [CommGroup A] [Fintype A]
    (g : A) (z : ℂ) :
    let H := Subgroup.zpowers g
    letI : Fintype (H →* ℂˣ) := Fintype.ofFinite _
    (∏ η : H →* ℂˣ, (1 - (η ⟨g, Subgroup.mem_zpowers g⟩ : ℂ) * z)) = 1 - z ^ orderOf g := by
  intro H
  letI : Fintype (H →* ℂˣ) := Fintype.ofFinite _
  let f := orderOf g
  have hf_pos : 0 < f := orderOf_pos g
  have hf1 : 1 ≤ f := hf_pos
  haveI : NeZero f := ⟨hf_pos.ne'⟩
  let ω : ℕ → ℂˣ := fun k =>
    Units.mk0 (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (f : ℂ))) (Complex.exp_ne_zero _)
  have hω_pow : ∀ k : ℕ, (ω k) ^ f = 1 := fun k => by
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, ω, Units.val_mk0]
    rw [← Complex.exp_nat_mul]
    have hfC : (f : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hf_pos.ne'
    have harg : (f : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (f : ℂ)) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by field_simp
    rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  -- Pick integer exponent for each h ∈ H
  let expOf : H → ℤ := fun h => Classical.choose (Subgroup.mem_zpowers_iff.mp h.2)
  have hexpOf : ∀ h : H, g ^ (expOf h) = h.1 := fun h =>
    Classical.choose_spec (Subgroup.mem_zpowers_iff.mp h.2)
  -- Character η_k : H →* ℂˣ sending g^m ↦ (ω k)^m
  let charOf : ℕ → (H →* ℂˣ) := fun k =>
    { toFun := fun h => (ω k) ^ (expOf h)
      map_one' := by
        have h1 : g ^ (expOf 1) = g ^ (0 : ℤ) := by simpa using hexpOf 1
        have hmod : expOf 1 ≡ (0 : ℤ) [ZMOD (f : ℤ)] := zpow_eq_zpow_iff_modEq.mp h1
        have hord : (orderOf (ω k) : ℤ) ∣ (f : ℤ) := Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one (hω_pow k))
        have hmod' : expOf 1 ≡ (0 : ℤ) [ZMOD (orderOf (ω k) : ℤ)] := hmod.of_dvd hord
        simpa using zpow_eq_zpow_iff_modEq.mpr hmod'
      map_mul' := fun x y => by
        rw [← zpow_add]
        have h1 : g ^ (expOf (x * y)) = g ^ (expOf x + expOf y) := by
          rw [zpow_add, hexpOf, hexpOf, hexpOf]; rfl
        have hmod : expOf (x * y) ≡ expOf x + expOf y [ZMOD (f : ℤ)] := zpow_eq_zpow_iff_modEq.mp h1
        have hord : (orderOf (ω k) : ℤ) ∣ (f : ℤ) := Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one (hω_pow k))
        exact zpow_eq_zpow_iff_modEq.mpr (hmod.of_dvd hord) }
  have hchar_g : ∀ k : ℕ, charOf k ⟨g, Subgroup.mem_zpowers g⟩ = ω k := fun k => by
    dsimp [charOf]
    have h1 : g ^ (expOf ⟨g, Subgroup.mem_zpowers g⟩) = g ^ (1 : ℤ) := by
      simpa using hexpOf ⟨g, Subgroup.mem_zpowers g⟩
    have hmod : expOf ⟨g, Subgroup.mem_zpowers g⟩ ≡ (1 : ℤ) [ZMOD (f : ℤ)] := zpow_eq_zpow_iff_modEq.mp h1
    have hord : (orderOf (ω k) : ℤ) ∣ (f : ℤ) := Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one (hω_pow k))
    simpa using zpow_eq_zpow_iff_modEq.mpr (hmod.of_dvd hord)
  -- Show charOf maps Finset.range f bijectively onto Finset.univ : Finset (H →* ℂˣ)
  have hbij : (∏ η : H →* ℂˣ, (1 - (η ⟨g, Subgroup.mem_zpowers g⟩ : ℂ) * z)) =
      ∏ k ∈ Finset.range f, (1 - (ω k : ℂ) * z) := by
    refine (Finset.prod_bij (fun k _ => charOf k) ?_ ?_ ?_ ?_).symm
    · intro k _; exact Finset.mem_univ _
    · intro k1 hk1 k2 hk2 heq
      have h1 : ω k1 = ω k2 := by
        rw [← hchar_g k1, ← hchar_g k2, heq]
      have h2 : Complex.exp (2 * Real.pi * Complex.I * (k1 : ℂ) / (f : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (k2 : ℂ) / (f : ℂ)) :=
        congrArg Units.val h1
      have hω_prim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (f : ℂ))) f :=
        Complex.isPrimitiveRoot_exp f hf_pos.ne'
      have hpow_eq : (Complex.exp (2 * Real.pi * Complex.I / (f : ℂ))) ^ k1 =
          (Complex.exp (2 * Real.pi * Complex.I / (f : ℂ))) ^ k2 := by
        simpa [← Complex.exp_nat_mul, mul_div_assoc, mul_comm, mul_left_comm, mul_assoc] using h2
      exact hω_prim.injOn_pow hk1 hk2 hpow_eq
    · intro η _
      have hpow1 : ((η ⟨g, Subgroup.mem_zpowers g⟩ : ℂ)) ^ f = 1 := by
        have hg_pow : (⟨g, Subgroup.mem_zpowers g⟩ : H) ^ f = 1 := by
          apply Subtype.ext; exact pow_orderOf_eq_one g
        have := congrArg (fun u : ℂˣ => (u : ℂ)) (map_pow η ⟨g, Subgroup.mem_zpowers g⟩ f)
        rw [hg_pow, map_one, Units.val_one] at this
        exact this.symm
      have hω_prim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (f : ℂ))) f :=
        Complex.isPrimitiveRoot_exp f hf_pos.ne'
      obtain ⟨k, hk, hkeq⟩ := hω_prim.eq_pow_of_pow_eq_one hpow1
      refine ⟨k, Finset.mem_range.mpr hk, ?_⟩
      ext h
      have hgen : ∃ m : ℤ, (⟨g, Subgroup.mem_zpowers g⟩ : H) ^ m = h := by
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp h.2
        exact ⟨m, Subtype.ext hm⟩
      obtain ⟨m, rfl⟩ := hgen
      have hbase : ω k = η ⟨g, Subgroup.mem_zpowers g⟩ := by
        apply Units.ext
        have hω_val : ((ω k : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (f : ℂ)) := rfl
        rw [hω_val, ← hkeq, ← Complex.exp_nat_mul]
        congr 1; ring
      rw [map_zpow, map_zpow, hchar_g k, hbase]
    · intro k _
      rw [hchar_g k]
  rw [hbij]
  simpa [ω] using prod_one_sub_rootOfUnity_mul f hf1 z

/-- For a finite abelian group `A`, subgroup `I ≤ A`, and element `σ : A`:
`∏_{ψ : A →* ℂˣ} (if ∀ u ∈ I, ψ u = 1 then 1 - ψ σ * z else 1) = (1 - z ^ f) ^ g`,
where `f = orderOf (QuotientGroup.mk σ : A ⧸ I)` and `g = Nat.card (A ⧸ I) / f`. -/
theorem prod_abelian_local_factors {A : Type*} [CommGroup A] [Fintype A]
    (I : Subgroup A) (σ : A) (z : ℂ) :
    letI : Fintype (A →* ℂˣ) := Fintype.ofFinite _
    let σbar : A ⧸ I := QuotientGroup.mk σ
    let f : ℕ := orderOf σbar
    let g : ℕ := Nat.card (A ⧸ I) / f
    (∏ ψ : A →* ℂˣ, if ∀ u ∈ I, ψ u = 1 then 1 - (ψ σ : ℂ) * z else 1) =
      (1 - z ^ f) ^ g := by
  letI : Fintype (A →* ℂˣ) := Fintype.ofFinite _
  let Q := A ⧸ I
  letI : Fintype Q := Fintype.ofFinite _
  letI : Fintype (Q →* ℂˣ) := Fintype.ofFinite _
  let σbar : Q := QuotientGroup.mk σ
  let f : ℕ := orderOf σbar
  let H : Subgroup Q := Subgroup.zpowers σbar
  letI : Fintype H := Fintype.ofFinite _
  letI : Fintype (H →* ℂˣ) := Fintype.ofFinite _
  -- Step 1: Restrict product to {ψ | ∀ u ∈ I, ψ u = 1} ≃ (Q →* ℂˣ)
  have hstep1 : (∏ ψ : A →* ℂˣ, if ∀ u ∈ I, ψ u = 1 then 1 - (ψ σ : ℂ) * z else 1) =
      ∏ φ : Q →* ℂˣ, (1 - (φ σbar : ℂ) * z) := by
    rw [← Finset.prod_filter]
    refine (Finset.prod_bij (fun (φ : Q →* ℂˣ) _ => φ.comp (QuotientGroup.mk' I)) ?_ ?_ ?_ ?_).symm
    · intro φ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hu => ?_⟩
      change φ (QuotientGroup.mk u) = 1
      rw [(QuotientGroup.eq_one_iff u).mpr hu, map_one]
    · intro φ1 _ φ2 _ heq
      ext a
      exact congrArg (fun f : A →* ℂˣ => (f a : ℂ)) heq
    · intro ψ hψ
      have hker : I ≤ ψ.ker := fun u hu => (Finset.mem_filter.mp hψ).2 u hu
      refine ⟨QuotientGroup.lift I ψ hker, Finset.mem_univ _, ?_⟩
      ext a; rfl
    · intro φ _; rfl
  rw [hstep1]
  -- Step 2: Fiber (Q →* ℂˣ) over (H →* ℂˣ) via domRestrictHom H ℂˣ
  let res : (Q →* ℂˣ) →* (H →* ℂˣ) := MonoidHom.domRestrictHom H ℂˣ
  have hsurj : Function.Surjective res := MonoidHom.domRestrict_surjective (G := Q) (M := ℂ) H
  have hker_card : Nat.card res.ker = Nat.card (Q ⧸ H) := CommGroup.card_domRestrictHom_ker (G := Q) (M := ℂ) H
  have hQH_card : Nat.card (Q ⧸ H) = Nat.card Q / f := by
    have hmul := H.card_eq_card_quotient_mul_card_subgroup
    have hH_card : Nat.card H = f := Nat.card_zpowers σbar
    rw [hH_card] at hmul
    exact Nat.eq_div_of_mul_eq_left (orderOf_pos σbar).ne' hmul.symm
  have hfib_card : ∀ η : H →* ℂˣ, (Finset.univ.filter (fun φ : Q →* ℂˣ => res φ = η)).card =
      Nat.card Q / f := by
    intro η
    obtain ⟨φ0, rfl⟩ := hsurj η
    have heqv : {φ : Q →* ℂˣ // res φ = res φ0} ≃ res.ker :=
      { toFun := fun φ => ⟨φ.1 * φ0⁻¹, by
          rw [MonoidHom.mem_ker]
          ext x
          have hx : φ.1 x.1 = φ0 x.1 := congrArg (fun f : H →* ℂˣ => f x) φ.2
          change ((φ.1 x.1 * (φ0 x.1)⁻¹ : ℂˣ) : ℂ) = 1
          rw [hx, mul_inv_cancel, Units.val_one]⟩
        invFun := fun k => ⟨k.1 * φ0, by rw [map_mul, MonoidHom.mem_ker.mp k.2, one_mul]⟩
        left_inv := fun φ => Subtype.ext (inv_mul_cancel_right φ.1 φ0)
        right_inv := fun k => Subtype.ext (mul_inv_cancel_right k.1 φ0) }
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr heqv, hker_card, hQH_card]
  have hfib_prod : (∏ φ : Q →* ℂˣ, (1 - (φ σbar : ℂ) * z)) =
      ∏ η : H →* ℂˣ, ∏ φ ∈ Finset.univ.filter (fun φ : Q →* ℂˣ => res φ = η),
        (1 - (φ σbar : ℂ) * z) :=
    (Finset.prod_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
  rw [hfib_prod]
  have hinner : ∀ η : H →* ℂˣ,
      (∏ φ ∈ Finset.univ.filter (fun φ : Q →* ℂˣ => res φ = η), (1 - (φ σbar : ℂ) * z)) =
        (1 - (η ⟨σbar, Subgroup.mem_zpowers σbar⟩ : ℂ) * z) ^ (Nat.card Q / f) := by
    intro η
    have hconst : ∀ φ ∈ Finset.univ.filter (fun φ : Q →* ℂˣ => res φ = η),
        (1 - (φ σbar : ℂ) * z) = (1 - (η ⟨σbar, Subgroup.mem_zpowers σbar⟩ : ℂ) * z) := by
      intro φ hφ
      have hres : res φ = η := (Finset.mem_filter.mp hφ).2
      have hval : φ σbar = η ⟨σbar, Subgroup.mem_zpowers σbar⟩ := by
        rw [← hres]; rfl
      rw [hval]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hfib_card η]
  rw [Finset.prod_congr rfl fun η _ => hinner η, Finset.prod_pow, prod_cyclic_chars_one_sub σbar z]

/-! ### Part 3: General cyclotomic Artin–ERH nonvanishing over a number field `K` -/

/-- Helper: finite-fiber grouping for `HasProd` over `ℂ`. -/
theorem hasProd_of_finite_fibers {α β : Type*} [DecidableEq α] [DecidableEq β]
    (π : β → α) (fiber : α → Finset β) (hfiber : ∀ a b, b ∈ fiber a ↔ π b = a)
    {g : β → ℂ} {P : ℂ} (hg : HasProd g P) :
    HasProd (fun a => ∏ b ∈ fiber a, g b) P := by
  unfold HasProd at hg ⊢
  have hbi : ∀ S : Finset α, (∏ a ∈ S, ∏ b ∈ fiber a, g b) = ∏ b ∈ S.biUnion fiber, g b := fun S => by
    refine (Finset.prod_biUnion ?_).symm
    intro a1 _ a2 _ hne
    change Disjoint (fiber a1) (fiber a2)
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    exact hne (((hfiber a1 b).mp hb1).symm.trans ((hfiber a2 b).mp hb2))
  have hfun : (fun S : Finset α => ∏ a ∈ S, ∏ b ∈ fiber a, g b) =
      (fun S : Finset β => ∏ b ∈ S, g b) ∘ (fun S : Finset α => S.biUnion fiber) := by
    ext S; exact hbi S
  rw [hfun]
  refine hg.comp ?_
  change Filter.Tendsto (fun S : Finset α => S.biUnion fiber) Filter.atTop Filter.atTop
  rw [Filter.tendsto_atTop_atTop]
  intro T
  refine ⟨T.image π, fun S hS => ?_⟩
  intro b hb
  exact Finset.mem_biUnion.mpr ⟨π b, hS (Finset.mem_image_of_mem π hb), (hfiber (π b) b).mpr rfl⟩

/-- Helper: `σ` satisfying `∀ x, σ • x - x^q ∈ Q` fixes `Q` and satisfies
`σ^k • x - x^(q^k) ∈ Q` for all `k : ℕ`, hence `orderOf (σ mod inertia) = Q.inertiaDeg (𝓞 K)`. -/
theorem orderOf_frob_mod_inertia {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    (Q : Ideal (NumberField.RingOfIntegers L)) (hQ_prime : Q.IsPrime)
    (hQ_over : Q.comap (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L)) = v.asIdeal)
    [hnorm : (Q.inertia (L ≃ₐ[K] L)).Normal]
    (σ : L ≃ₐ[K] L)
    (hσ : ∀ x : NumberField.RingOfIntegers L,
      σ • x - x ^ Nat.card (NumberField.RingOfIntegers K ⧸ v.asIdeal) ∈ Q) :
    orderOf (QuotientGroup.mk σ : (L ≃ₐ[K] L) ⧸ Q.inertia (L ≃ₐ[K] L)) =
      Q.inertiaDeg (NumberField.RingOfIntegers K) := by
  haveI : Q.IsPrime := hQ_prime
  haveI : Q.LiesOver v.asIdeal := ⟨hQ_over.symm⟩
  let qv := Nat.card (NumberField.RingOfIntegers K ⧸ v.asIdeal)
  have hqv_eq : qv = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have hqv2 : 2 ≤ qv := by rw [hqv_eq]; exact two_le_absNorm_heightOne K v
  -- Step 1: σ maps Q into Q
  have hσ_mem : ∀ x ∈ Q, σ • x ∈ Q := by
    intro x hx
    have hpow : x ^ qv ∈ Q := by
      have : qv = (qv - 1) + 1 := by omega
      rw [this, pow_succ]
      exact Q.mul_mem_left _ hx
    have hsub := hσ x
    have hadd := Q.add_mem hsub hpow
    simpa [qv] using hadd
  -- Step 2: By induction, σ^k • x - x^(qv^k) ∈ Q for all k : ℕ
  have hσ_pow : ∀ (k : ℕ) (x : NumberField.RingOfIntegers L),
      (σ ^ k) • x - x ^ (qv ^ k) ∈ Q := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', mul_smul, pow_succ, pow_mul]
      have h1 : σ • ((σ ^ k) • x - x ^ (qv ^ k)) ∈ Q := hσ_mem _ (ih x)
      rw [smul_sub] at h1
      have h2 : σ • (x ^ (qv ^ k)) - (x ^ (qv ^ k)) ^ qv ∈ Q := hσ (x ^ (qv ^ k))
      have hsum := Q.add_mem h1 h2
      simpa [sub_add_sub_cancel] using hsum
  -- Step 3: Card of residue field 𝓞 L ⧸ Q is qv ^ f
  have : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  have halg_inj : Function.Injective (algebraMap (NumberField.RingOfIntegers K) (NumberField.RingOfIntegers L)) :=
    fun x y h => Subtype.ext ((algebraMap K L).injective (congrArg Subtype.val h))
  have hQ_ne_bot : Q ≠ ⊥ := by
    intro hbot
    apply v.ne_bot
    rw [← hQ_over, hbot]
    exact Ideal.comap_bot_of_injective _ halg_inj
  have : Q.IsMaximal := hQ_prime.isMaximal hQ_ne_bot
  letI : Field (NumberField.RingOfIntegers K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  letI : Field (NumberField.RingOfIntegers L ⧸ Q) := Ideal.Quotient.field Q
  have hcard_L : Nat.card (NumberField.RingOfIntegers L ⧸ Q) =
      qv ^ Q.inertiaDeg (NumberField.RingOfIntegers K) := by
    have habs : Ideal.absNorm Q = (Ideal.absNorm v.asIdeal) ^ Q.inertiaDeg (NumberField.RingOfIntegers K) :=
      (Ideal.absNorm_pow_inertiaDeg v.asIdeal Q).symm
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply] at habs
    exact habs
  let f := Q.inertiaDeg (NumberField.RingOfIntegers K)
  have hf_pos : 0 < f := by
    by_contra h0
    have hf0 : Q.inertiaDeg (NumberField.RingOfIntegers K) = 0 := by dsimp [f] at h0; omega
    rw [hf0, pow_zero] at hcard_L
    have hcard_ge2 : 2 ≤ Nat.card (NumberField.RingOfIntegers L ⧸ Q) := by
      let w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L) :=
        ⟨Q, hQ_prime, hQ_ne_bot⟩
      have h2 := two_le_absNorm_heightOne L w
      rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h2
    omega
  -- Step 4: σ^f ∈ Q.inertia G
  have hpow_f : (QuotientGroup.mk σ : (L ≃ₐ[K] L) ⧸ Q.inertia (L ≃ₐ[K] L)) ^ f = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Ideal.mem_inertia]
    intro x
    have h1 := hσ_pow f x
    have h2 : x ^ (qv ^ f) - x ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
      haveI : Fintype (NumberField.RingOfIntegers L ⧸ Q) := Fintype.ofFinite _
      have hcard_ft : Fintype.card (NumberField.RingOfIntegers L ⧸ Q) = qv ^ f := by
        rw [← Nat.card_eq_fintype_card]; exact hcard_L
      rw [← hcard_ft]
      exact FiniteField.pow_card (Ideal.Quotient.mk Q x)
    have hadd := Q.add_mem h1 h2
    simpa [sub_add_sub_cancel] using hadd
  -- Step 5: For 1 ≤ k < f, σ^k ∉ Q.inertia G
  have hmin : ∀ k : ℕ, 0 < k → k < f →
      (QuotientGroup.mk σ : (L ≃ₐ[K] L) ⧸ Q.inertia (L ≃ₐ[K] L)) ^ k ≠ 1 := by
    intro k hk_pos hk_lt heq
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Ideal.mem_inertia] at heq
    let FL := NumberField.RingOfIntegers L ⧸ Q
    haveI : Fintype FL := Fintype.ofFinite _
    have hroot : ∀ y : FL, y ^ (qv ^ k) = y := by
      intro y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      have h1 := hσ_pow k x
      have h2 := heq x
      have hdiff := Q.sub_mem h2 h1
      have hsub : x ^ (qv ^ k) - x ∈ Q := by
        simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hdiff
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] at hsub
      exact hsub
    let P : FL[X] := Polynomial.X ^ (qv ^ k) - Polynomial.X
    have hqvk_ge2 : 2 ≤ qv ^ k := by
      calc 2 ≤ qv := hqv2
        _ = qv ^ 1 := (pow_one _).symm
        _ ≤ qv ^ k := Nat.pow_le_pow_right (by omega) hk_pos
    have hP_deg : P.natDegree = qv ^ k := by
      dsimp [P]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow (qv ^ k)
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
    have hP_ne0 : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hP_deg
      omega
    have hcard_le : Fintype.card FL ≤ P.natDegree := by
      have hsub : (Finset.univ : Finset FL) ⊆ P.roots.toFinset := by
        intro y _
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne0, Polynomial.IsRoot.def]
        simp [P, hroot y]
      calc Fintype.card FL = (Finset.univ : Finset FL).card := rfl
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
    rw [hP_deg, ← Nat.card_eq_fintype_card, hcard_L] at hcard_le
    have hlt : qv ^ k < qv ^ Q.inertiaDeg (NumberField.RingOfIntegers K) :=
      Nat.pow_lt_pow_right (by omega) hk_lt
    omega
  have hdvd : orderOf (QuotientGroup.mk σ : (L ≃ₐ[K] L) ⧸ Q.inertia (L ≃ₐ[K] L)) ∣ f :=
    orderOf_dvd_of_pow_eq_one hpow_f
  have hle : orderOf (QuotientGroup.mk σ : (L ≃ₐ[K] L) ⧸ Q.inertia (L ≃ₐ[K] L)) ≤ f :=
    Nat.le_of_dvd hf_pos hdvd
  rcases eq_or_lt_of_le hle with h | h
  · exact h
  · exfalso
    exact hmin _ (orderOf_pos _) h (pow_orderOf_eq_one _)

/-- Helper: the set of primes `v` of `𝓞 K` with `¬ Nat.Coprime (Ideal.absNorm v.asIdeal) q` is finite. -/
theorem finite_primes_not_coprime (K : Type) [Field K] [NumberField K] (q : ℕ) [NeZero q] :
    Set.Finite {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) |
      ¬ Nat.Coprime (Ideal.absNorm v.asIdeal) q} := by
  have hbound : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      ¬ Nat.Coprime (Ideal.absNorm v.asIdeal) q →
      Ideal.absNorm v.asIdeal ≤ q ^ Module.finrank ℚ K := by
    intro v hncop
    have hgcd_gt1 : 1 < Nat.gcd (Ideal.absNorm v.asIdeal) q := by
      have hpos : 0 < Nat.gcd (Ideal.absNorm v.asIdeal) q :=
        Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
      have hne1 : Nat.gcd (Ideal.absNorm v.asIdeal) q ≠ 1 := hncop
      omega
    let p := (Nat.gcd (Ideal.absNorm v.asIdeal) q).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_dvd_v : p ∣ Ideal.absNorm v.asIdeal := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
    have hp_dvd_q : p ∣ q := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
    have hp_le_q : p ≤ q := Nat.le_of_dvd (NeZero.pos q) hp_dvd_q
    haveI : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
    letI : Field (NumberField.RingOfIntegers K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
    haveI : Fintype (NumberField.RingOfIntegers K ⧸ v.asIdeal) := Fintype.ofFinite _
    have hp_dvd_card : p ∣ Fintype.card (NumberField.RingOfIntegers K ⧸ v.asIdeal) := by
      rw [← Nat.card_eq_fintype_card, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]; exact hp_dvd_v
    have hp_in_v : (p : NumberField.RingOfIntegers K) ∈ v.asIdeal := by
      have hchar : ringChar (NumberField.RingOfIntegers K ⧸ v.asIdeal) = p := by
        obtain ⟨k, _, hcard⟩ := FiniteField.card (NumberField.RingOfIntegers K ⧸ v.asIdeal)
          (ringChar (NumberField.RingOfIntegers K ⧸ v.asIdeal))
        have hp_char : p ∣ ringChar (NumberField.RingOfIntegers K ⧸ v.asIdeal) :=
          hp.dvd_of_dvd_pow (hcard ▸ hp_dvd_card)
        have hrc_prime : (ringChar (NumberField.RingOfIntegers K ⧸ v.asIdeal)).Prime :=
          CharP.char_is_prime (NumberField.RingOfIntegers K ⧸ v.asIdeal)
            (ringChar (NumberField.RingOfIntegers K ⧸ v.asIdeal))
        exact ((hrc_prime.eq_one_or_self_of_dvd p hp_char).resolve_left hp.ne_one).symm
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, ← hchar]
      exact ringChar.Nat.cast_ringChar
    have hdvd_v : v.asIdeal ∣ Ideal.span {(p : NumberField.RingOfIntegers K)} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hp_in_v)
    have hdvd_norm : Ideal.absNorm v.asIdeal ∣ p ^ Module.finrank ℚ K := by
      have habs_p : Ideal.absNorm (Ideal.span {(p : NumberField.RingOfIntegers K)}) =
          p ^ Module.finrank ℚ K := by
        rw [Ideal.absNorm_span_singleton]
        have hnormQ : Algebra.norm ℚ ((p : ℕ) : K) = ((p : ℚ) ^ Module.finrank ℚ K) := by
          simpa using Algebra.norm_algebraMap (R := ℚ) (S := K) ((p : ℕ) : ℚ)
        have hnormZ : Algebra.norm ℤ (p : NumberField.RingOfIntegers K) = (p : ℤ) ^ Module.finrank ℚ K := by
          have h1 : ((Algebra.norm ℤ (p : NumberField.RingOfIntegers K) : ℤ) : ℚ) =
              Algebra.norm ℚ ((p : ℕ) : K) :=
            Algebra.coe_norm_int (K := K) (p : NumberField.RingOfIntegers K)
          rw [hnormQ] at h1
          exact_mod_cast h1
        rw [hnormZ, Int.natAbs_pow, Int.natAbs_natCast]
      rw [← habs_p]
      obtain ⟨J, hJ⟩ := hdvd_v
      rw [hJ, map_mul]; exact dvd_mul_right _ _
    exact (Nat.le_of_dvd (pow_pos hp.pos _) hdvd_norm).trans (Nat.pow_le_pow_left hp_le_q _)
  have hsub : {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) |
      ¬ Nat.Coprime (Ideal.absNorm v.asIdeal) q} ⊆
      ⋃ n ∈ Finset.range (q ^ Module.finrank ℚ K + 1),
        {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) | Ideal.absNorm v.asIdeal = n} := by
    intro v hv
    exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound v hv))) rfl
  refine (Set.Finite.biUnion (Finset.finite_toSet _) fun n _ => ?_).subset hsub
  have hfinI : Set.Finite {I : Ideal (NumberField.RingOfIntegers K) | Ideal.absNorm I = n} :=
    Ring.HasFiniteQuotients.finite_absNorm_eq n
  exact Set.Finite.of_finite_image (f := fun v => v.asIdeal)
    (hfinI.subset (by rintro I ⟨v, hv, rfl⟩; exact hv))
    (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn)

set_option maxHeartbeats 1200000 in
/-- **Core Artin–ERH Nonvanishing Theorem for Cyclotomic Twists**:
For ANY number field `K : Type` with `Irreducible (Polynomial.cyclotomic q K)` and ANY
nontrivial `chi : DirichletCharacter ℂ q`, there exist an entire function `f_chi : ℂ → ℂ`
nonvanishing on `{s | 1/2 < s.re}` and a finite set `S_bad` of primes `v` of `𝓞 K` dividing `q`
with nonvanishing local factors `E_v : ℂ → ℂ` on `{s | 0 < s.re}` such that on `1 < s.re`,
`LSeries (twisted Dedekind of K by chi) s = f_chi s * ∏ v ∈ S_bad, E_v s`. -/
theorem exists_entire_nonvanishing_artin_twist
    (K : Type) [Field K] [NumberField K]
    (q : ℕ) [NeZero q] (hirr : Irreducible (Polynomial.cyclotomic q K))
    (chi : DirichletCharacter ℂ q) (hchi_ne1 : chi ≠ 1)
    (hERH : ERHHyp) (hArtin : ArtinHyp) :
    ∃ (f_chi : ℂ → ℂ) (S_bad : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)))
      (E : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → ℂ → ℂ),
      Differentiable ℂ f_chi ∧
      (∀ s : ℂ, 1 / 2 < s.re → f_chi s ≠ 0) ∧
      (∀ v ∈ S_bad, DifferentiableOn ℂ (E v) {s : ℂ | 0 < s.re} ∧
        ∀ s : ℂ, 0 < s.re → E v s ≠ 0) ∧
      (∀ s : ℂ, 1 < s.re →
        HasProd (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
          (1 - chi (Ideal.absNorm v.asIdeal) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
          (f_chi s * ∏ v ∈ S_bad, E v s)) := by
  haveI : NeZero (q : K) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne q)⟩
  haveI : IsGalois K (CyclotomicField q K) :=
    IsCyclotomicExtension.isGalois {q} K (CyclotomicField q K)
  let e_gal : (CyclotomicField q K ≃ₐ[K] CyclotomicField q K) ≃* (ZMod q)ˣ :=
    IsCyclotomicExtension.autEquivPow (CyclotomicField q K) hirr
  letI : Fintype ((ZMod q)ˣ →* ℂˣ) := Fintype.ofFinite _
  -- Every subgroup of Gal(CyclotomicField q K / K) is normal because Gal ≃* (ZMod q)ˣ is abelian
  have hgal_normal : ∀ H : Subgroup (CyclotomicField q K ≃ₐ[K] CyclotomicField q K), H.Normal := by
    intro H
    refine ⟨fun n hn g => ?_⟩
    have hcomm : g * n * g⁻¹ = n := by
      apply e_gal.injective
      rw [map_mul, map_mul, map_inv, mul_comm (e_gal g) (e_gal n), mul_assoc, mul_inv_cancel, mul_one]
    rwa [hcomm]
  -- Helper: convert any ψ : (ZMod q)ˣ →* ℂˣ to a 1D irreducible representation on ℂ
  let repOf : ((ZMod q)ˣ →* ℂˣ) → Representation ℂ (CyclotomicField q K ≃ₐ[K] CyclotomicField q K) ℂ :=
    fun ψ =>
      { toFun := fun g => ((ψ (e_gal g) : ℂ) • LinearMap.id)
        map_one' := by simp [Module.End.one_eq_id]
        map_mul' := fun g1 g2 => by
          ext
          simp only [mul_apply_eq_comp, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul,
            map_mul, Units.val_mul]
          ring }
  have hrep_irred : ∀ ψ : (ZMod q)ˣ →* ℂˣ,
      ∀ W : Submodule ℂ ℂ, (∀ g, ∀ x ∈ W, repOf ψ g x ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro _ W _
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      rw [eq_top_iff]
      obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      intro z _
      have : z = (z * w⁻¹) • w := by simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hw0]
      rw [this]
      exact W.smul_mem _ hwW
  have hrep_nontriv : ∀ ψ : (ZMod q)ˣ →* ℂˣ, ψ ≠ 1 →
      ∃ g : CyclotomicField q K ≃ₐ[K] CyclotomicField q K, repOf ψ g ≠ 1 := by
    intro ψ hψ
    have hex : ∃ u : (ZMod q)ˣ, ψ u ≠ 1 := by
      by_contra hall
      push_neg at hall
      exact hψ (MonoidHom.ext hall)
    obtain ⟨u, hu⟩ := hex
    refine ⟨e_gal.symm u, fun h => hu ?_⟩
    have h1 := congrArg (fun f : Module.End ℂ ℂ => f 1) h
    simp only [repOf, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.apply_symm_apply,
      LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, mul_one, Module.End.one_apply] at h1
    exact Units.ext h1
  -- Convert chi to ψ_chi : (ZMod q)ˣ →* ℂˣ using MulChar.toUnitHom
  let ψ_chi : (ZMod q)ˣ →* ℂˣ := MulChar.toUnitHom chi
  have hψ_chi_apply : ∀ u : (ZMod q)ˣ, (ψ_chi u : ℂ) = chi (u : ZMod q) := fun _ => rfl
  have hψ_chi_ne1 : ψ_chi ≠ 1 := by
    intro h1
    apply hchi_ne1
    apply MulChar.ext
    intro u
    simpa [hψ_chi_apply] using congrArg (fun f : (ZMod q)ˣ →* ℂˣ => (f u : ℂ)) h1
  -- Step 1: Use first conjunct of hArtin on ψ_chi to get (Qv v, σv v) for every v
  have hArtin_chi := hArtin K (CyclotomicField q K) ℂ (repOf ψ_chi) inferInstance
    (hrep_irred ψ_chi) (hrep_nontriv ψ_chi hψ_chi_ne1)
  choose _P0 Qv hQv_prime hQv_over σv hσv _A0 _hA0 _hP0 using hArtin_chi.1
  -- Step 2: For every ψ : (ZMod q)ˣ →* ℂˣ, define local factor P_of ψ v z
  let P_of : ((ZMod q)ˣ →* ℂˣ) → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → ℂ → ℂ :=
    fun ψ v z =>
      if ∀ τ ∈ (Qv v).inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K), ψ (e_gal τ) = 1
      then 1 - (ψ (e_gal (σv v)) : ℂ) * z else 1
  have hP_valid : ∀ ψ : (ZMod q)ˣ →* ℂˣ, ∀ v,
      ∃ Q : Ideal (NumberField.RingOfIntegers (CyclotomicField q K)), Q.IsPrime ∧
        Q.comap (algebraMap (NumberField.RingOfIntegers K)
          (NumberField.RingOfIntegers (CyclotomicField q K))) = v.asIdeal ∧
        ∃ σ : CyclotomicField q K ≃ₐ[K] CyclotomicField q K,
          (∀ x : NumberField.RingOfIntegers (CyclotomicField q K),
            σ • x - x ^ Nat.card (NumberField.RingOfIntegers K ⧸ v.asIdeal) ∈ Q) ∧
          ∃ A : Module.End ℂ (Representation.invariants ((repOf ψ).comp
              (Q.inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)).subtype)),
            (∀ x : Representation.invariants ((repOf ψ).comp
              (Q.inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)).subtype),
              (A x : ℂ) = repOf ψ σ x) ∧
            ∀ z : ℂ, P_of ψ v z = LinearMap.det (1 - z • A) := by
    intro ψ v
    refine ⟨Qv v, hQv_prime v, hQv_over v, σv v, hσv v, ?_⟩
    let ρI := (repOf ψ).comp ((Qv v).inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)).subtype
    by_cases htriv : ∀ τ ∈ (Qv v).inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K), ψ (e_gal τ) = 1
    · have htop : Representation.invariants ρI = ⊤ := by
        rw [eq_top_iff]
        intro x _ ⟨τ, hτ⟩
        change repOf ψ τ x = x
        simp [repOf, htriv τ hτ]
      let A : Module.End ℂ (Representation.invariants ρI) := (ψ (e_gal (σv v)) : ℂ) • LinearMap.id
      refine ⟨A, fun x => by simp [A, repOf], fun z => ?_⟩
      simp only [P_of, htriv, ↓reduceIte]
      have h1 : (1 - z • A : Module.End ℂ (Representation.invariants ρI)) =
          (1 - (ψ (e_gal (σv v)) : ℂ) * z) • LinearMap.id := by
        ext ⟨x, hx⟩
        simp only [A, LinearMap.sub_apply, one_apply_eq_self, LinearMap.smul_apply,
          LinearMap.id_apply, Submodule.coe_sub, Submodule.coe_smul, smul_eq_mul]
        ring
      rw [h1, LinearMap.det_smul, LinearMap.det_id, mul_one]
      have hrank : Module.finrank ℂ (Representation.invariants ρI) = 1 := by
        rw [htop]
        exact (LinearEquiv.finrank_eq Submodule.topEquiv).trans (Module.finrank_self ℂ)
      rw [hrank, pow_one]
      exact if_pos htriv
    · push_neg at htriv
      obtain ⟨τ, hτ_mem, hτ_ne⟩ := htriv
      have hbot : Representation.invariants ρI = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        have hxτ : repOf ψ τ x = x := hx ⟨τ, hτ_mem⟩
        simp only [repOf, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply,
          LinearMap.id_apply, smul_eq_mul] at hxτ
        have hsub : ((ψ (e_gal τ) : ℂ) - 1) * x = 0 := by linear_combination hxτ
        have hne0 : (ψ (e_gal τ) : ℂ) - 1 ≠ 0 :=
          sub_ne_zero.mpr (fun h => hτ_ne (Units.ext h))
        exact (mul_eq_zero.mp hsub).resolve_left hne0
      haveI : Subsingleton (Representation.invariants ρI) := by
        rw [hbot]; infer_instance
      refine ⟨0, fun x => ?_, fun z => ?_⟩
      · have hx0 : (x : ℂ) = 0 := by
          have : x = 0 := Subsingleton.elim x 0
          rw [this]; rfl
        simp [hx0, repOf]
      · have hnot : ¬ ∀ τ ∈ (Qv v).inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K),
            ψ (e_gal τ) = 1 := fun h => hτ_ne (h τ hτ_mem)
        simp only [P_of, hnot, ↓reduceIte, smul_zero, sub_zero]
        exact (map_one LinearMap.det).symm
  -- Step 3: For every ψ ≠ 1, apply hArtin to obtain entire f_ψ
  have hex_f : ∀ ψ : (ZMod q)ˣ →* ℂˣ, ψ ≠ 1 →
      ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ s : ℂ, 1 < s.re →
        HasProd (fun v => (P_of ψ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f s) := by
    intro ψ hψ
    exact (hArtin K (CyclotomicField q K) ℂ (repOf ψ) inferInstance
      (hrep_irred ψ) (hrep_nontriv ψ hψ)).2 (P_of ψ) (hP_valid ψ)
  let f_of : ((ZMod q)ˣ →* ℂˣ) → ℂ → ℂ := fun ψ =>
    if h : ψ ≠ 1 then (hex_f ψ h).choose else NumberField.dedekindZeta K
  have hf_diff : ∀ ψ : (ZMod q)ˣ →* ℂˣ, ψ ≠ 1 → Differentiable ℂ (f_of ψ) := fun ψ hψ => by
    dsimp only [f_of]
    rw [dif_pos hψ]
    exact (hex_f ψ hψ).choose_spec.1
  have hf_prod : ∀ (ψ : (ZMod q)ˣ →* ℂˣ) (s : ℂ), 1 < s.re →
      HasProd (fun v => (P_of ψ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (f_of ψ s) := by
    intro ψ s hs
    by_cases hψ : ψ = 1
    · subst hψ
      simp only [f_of, ne_eq, not_true_eq_false, ↓reduceDIte, P_of, MonoidHom.one_apply,
        implies_true, ↓reduceIte, Units.val_one, one_mul]
      exact hasProd_dedekindZeta K hs
    · dsimp only [f_of]
      rw [dif_pos hψ]
      exact (hex_f ψ hψ).choose_spec.2 s hs
  -- Step 4: Multiply over ALL ψ : (ZMod q)ˣ →* ℂˣ and show ∏_ψ f_of ψ s = dedekindZeta L s on 1 < s.re
  have hprod_zeta_L : ∀ s : ℂ, 1 < s.re →
      (∏ ψ : (ZMod q)ˣ →* ℂˣ, f_of ψ s) = NumberField.dedekindZeta (CyclotomicField q K) s := by
    intro s hs
    have hLHS : HasProd (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
        ∏ ψ : (ZMod q)ˣ →* ℂˣ, (P_of ψ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
        (∏ ψ : (ZMod q)ˣ →* ℂˣ, f_of ψ s) :=
      hasProd_prod fun ψ _ => hf_prod ψ s hs
    let π : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers (CyclotomicField q K)) →
        IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) := fun w =>
      ⟨w.asIdeal.comap (algebraMap (NumberField.RingOfIntegers K)
          (NumberField.RingOfIntegers (CyclotomicField q K))),
        Ideal.IsPrime.comap _, by
          intro h0
          have hbot : w.asIdeal = ⊥ :=
            Ideal.eq_bot_of_comap_eq_bot (R := NumberField.RingOfIntegers K) h0
          exact w.ne_bot hbot⟩
    have hfib_fin : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
        Set.Finite {w : IsDedekindDomain.HeightOneSpectrum
          (NumberField.RingOfIntegers (CyclotomicField q K)) | π w = v} := by
      intro v
      have hfin : (v.asIdeal.primesOver (NumberField.RingOfIntegers (CyclotomicField q K))).Finite :=
        Algebra.QuasiFinite.finite_primesOver v.asIdeal
      refine Set.Finite.of_finite_image (f := fun w => w.asIdeal) ?_
        (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn)
      refine hfin.subset ?_
      rintro P ⟨w, hw, rfl⟩
      exact ⟨w.isPrime, ⟨(congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hw).symm⟩⟩
    let fiber : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) →
        Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers (CyclotomicField q K))) :=
      fun v => (hfib_fin v).toFinset
    have hRHS : HasProd (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
        ∏ w ∈ fiber v, (1 - (Ideal.absNorm w.asIdeal : ℂ) ^ (-s))⁻¹)
        (NumberField.dedekindZeta (CyclotomicField q K) s) :=
      hasProd_of_finite_fibers π fiber (fun v w => Set.Finite.mem_toFinset _)
        (hasProd_dedekindZeta (CyclotomicField q K) hs)
    have hlocal_eq : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
        (∏ ψ : (ZMod q)ˣ →* ℂˣ, (P_of ψ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
        (∏ w ∈ fiber v, (1 - (Ideal.absNorm w.asIdeal : ℂ) ^ (-s))⁻¹) := by
      intro v
      rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib]
      congr 1
      let I_A : Subgroup (ZMod q)ˣ :=
        ((Qv v).inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)).map e_gal.toMonoidHom
      let σ_A : (ZMod q)ˣ := e_gal (σv v)
      have hP_rewrite : ∀ ψ : (ZMod q)ˣ →* ℂˣ,
          P_of ψ v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) =
          if ∀ u ∈ I_A, ψ u = 1 then 1 - (ψ σ_A : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) else 1 := by
        intro ψ
        dsimp [P_of, I_A, σ_A]
        have hiff : (∀ τ ∈ (Qv v).inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K),
              ψ (e_gal τ) = 1) ↔
            (∀ u ∈ ((Qv v).inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)).map e_gal.toMonoidHom,
              ψ u = 1) := by
          constructor
          · rintro h u ⟨τ, hτ, rfl⟩; exact h τ hτ
          · intro h τ hτ; exact h (e_gal τ) ⟨τ, hτ, rfl⟩
        simp [hiff]
      simp_rw [hP_rewrite]
      rw [prod_abelian_local_factors I_A σ_A ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))]
      haveI : (Qv v).IsPrime := hQv_prime v
      haveI : (Qv v).LiesOver v.asIdeal := ⟨(hQv_over v).symm⟩
      haveI : ((Qv v).inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)).Normal :=
        hgal_normal _
      let eqvQ : ((CyclotomicField q K ≃ₐ[K] CyclotomicField q K) ⧸
          (Qv v).inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)) ≃* ((ZMod q)ˣ ⧸ I_A) :=
        QuotientGroup.congr ((Qv v).inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)) I_A e_gal rfl
      have hord_eq : orderOf (QuotientGroup.mk σ_A : (ZMod q)ˣ ⧸ I_A) =
          (Qv v).inertiaDeg (NumberField.RingOfIntegers K) := by
        have h1 : (QuotientGroup.mk σ_A : (ZMod q)ˣ ⧸ I_A) = eqvQ (QuotientGroup.mk (σv v)) := rfl
        rw [h1, MulEquiv.orderOf_eq]
        exact orderOf_frob_mod_inertia v (Qv v) (hQv_prime v) (hQv_over v) (σv v) (hσv v)
      have hfund : (v.asIdeal.primesOver (NumberField.RingOfIntegers (CyclotomicField q K))).ncard *
          Nat.card ((Qv v).inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)) *
          (Qv v).inertiaDeg (NumberField.RingOfIntegers K) =
          Nat.card (CyclotomicField q K ≃ₐ[K] CyclotomicField q K) :=
        Ideal.ncard_primesOver_mul_card_inertia_mul_finrank
          (G := CyclotomicField q K ≃ₐ[K] CyclotomicField q K) v.asIdeal (Qv v)
      have hcard_Q : Nat.card ((ZMod q)ˣ ⧸ I_A) =
          (v.asIdeal.primesOver (NumberField.RingOfIntegers (CyclotomicField q K))).ncard *
            (Qv v).inertiaDeg (NumberField.RingOfIntegers K) := by
        have h1 : Nat.card ((ZMod q)ˣ ⧸ I_A) =
            Nat.card ((CyclotomicField q K ≃ₐ[K] CyclotomicField q K) ⧸
              (Qv v).inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)) :=
          (Nat.card_congr eqvQ.toEquiv).symm
        have h2 := ((Qv v).inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)).card_eq_card_quotient_mul_card_subgroup
        have hI_pos : 0 < Nat.card ((Qv v).inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)) :=
          Nat.card_pos
        rw [h1]
        have hmul : Nat.card ((CyclotomicField q K ≃ₐ[K] CyclotomicField q K) ⧸
              (Qv v).inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)) *
            Nat.card ((Qv v).inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)) =
            ((v.asIdeal.primesOver (NumberField.RingOfIntegers (CyclotomicField q K))).ncard *
              (Qv v).inertiaDeg (NumberField.RingOfIntegers K)) *
            Nat.card ((Qv v).inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K)) := by
          rw [← h2, ← hfund]; ring
        exact Nat.eq_of_mul_eq_mul_right hI_pos hmul
      have hf_pos : 0 < (Qv v).inertiaDeg (NumberField.RingOfIntegers K) := by
        haveI : Fintype ((ZMod q)ˣ ⧸ I_A) := Fintype.ofFinite _
        rw [← hord_eq]; exact orderOf_pos (QuotientGroup.mk σ_A : (ZMod q)ˣ ⧸ I_A)
      have hg_eq : Nat.card ((ZMod q)ˣ ⧸ I_A) / orderOf (QuotientGroup.mk σ_A : (ZMod q)ˣ ⧸ I_A) =
          (fiber v).card := by
        rw [hord_eq, hcard_Q, Nat.mul_div_cancel _ hf_pos]
        have hset : (fiber v : Set (IsDedekindDomain.HeightOneSpectrum
            (NumberField.RingOfIntegers (CyclotomicField q K)))) = {w | π w = v} :=
          Set.Finite.coe_toFinset _
        have hbij_card : (fiber v).card =
            (v.asIdeal.primesOver (NumberField.RingOfIntegers (CyclotomicField q K))).ncard := by
          rw [← Set.ncard_coe_finset, hset]
          have himg : IsDedekindDomain.HeightOneSpectrum.asIdeal '' {w | π w = v} =
              v.asIdeal.primesOver (NumberField.RingOfIntegers (CyclotomicField q K)) := by
            ext P
            constructor
            · rintro ⟨w, hw, rfl⟩
              exact ⟨w.isPrime, ⟨(congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hw).symm⟩⟩
            · rintro ⟨hP_prime, hP_over⟩
              have halg_inj : Function.Injective (algebraMap (NumberField.RingOfIntegers K)
                  (NumberField.RingOfIntegers (CyclotomicField q K))) :=
                fun x y h => Subtype.ext ((algebraMap K (CyclotomicField q K)).injective (congrArg Subtype.val h))
              have hP_ne_bot : P ≠ ⊥ := by
                intro hbot
                apply v.ne_bot
                rw [hP_over.over, hbot]
                exact Ideal.comap_bot_of_injective _ halg_inj
              refine ⟨⟨P, hP_prime, hP_ne_bot⟩, ?_, rfl⟩
              apply IsDedekindDomain.HeightOneSpectrum.ext
              exact hP_over.over.symm
          rw [← himg]
          exact (Set.ncard_image_of_injective _ IsDedekindDomain.HeightOneSpectrum.asIdeal_injective).symm
        exact hbij_card.symm
      rw [hg_eq, hord_eq]
      have hterm : ∀ w ∈ fiber v,
          (1 - (Ideal.absNorm w.asIdeal : ℂ) ^ (-s)) =
            (1 - ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ (Qv v).inertiaDeg (NumberField.RingOfIntegers K)) := by
        intro w hw
        have hwv : π w = v := (Set.Finite.mem_toFinset _).mp hw
        haveI : w.asIdeal.IsPrime := w.isPrime
        haveI : w.asIdeal.LiesOver v.asIdeal :=
          ⟨(congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hwv).symm⟩
        have hf_eq : w.asIdeal.inertiaDeg (NumberField.RingOfIntegers K) =
            (Qv v).inertiaDeg (NumberField.RingOfIntegers K) := by
          rw [← Ideal.inertiaDegIn_eq_inertiaDeg (G := CyclotomicField q K ≃ₐ[K] CyclotomicField q K)
              v.asIdeal w.asIdeal,
            Ideal.inertiaDegIn_eq_inertiaDeg (G := CyclotomicField q K ≃ₐ[K] CyclotomicField q K)
              v.asIdeal (Qv v)]
        have habs : Ideal.absNorm w.asIdeal =
            (Ideal.absNorm v.asIdeal) ^ (Qv v).inertiaDeg (NumberField.RingOfIntegers K) := by
          rw [← hf_eq]; exact (Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal).symm
        rw [habs]
        congr 1
        have hpow_cp : ∀ k : ℕ, (((Ideal.absNorm v.asIdeal) ^ k : ℕ) : ℂ) ^ (-s) =
            ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ, pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
              Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
              Complex.ofReal_natCast, Complex.ofReal_natCast, ih]
        exact hpow_cp _
      rw [Finset.prod_congr rfl hterm, Finset.prod_const]
    have hLHS' : HasProd (fun v => ∏ w ∈ fiber v, (1 - (Ideal.absNorm w.asIdeal : ℂ) ^ (-s))⁻¹)
        (∏ ψ : (ZMod q)ˣ →* ℂˣ, f_of ψ s) := by
      simpa only [hlocal_eq] using hLHS
    exact hLHS'.unique hRHS
  -- Step 5: Apply hERH K and hERH L + identity theorem to conclude f_of ψ_chi s ≠ 0 on 1/2 < s.re
  obtain ⟨ZK, hZK_diff, hZK_eq, _⟩ := hERH K
  obtain ⟨ZL, hZL_diff, hZL_eq, hZL_zero⟩ := hERH (CyclotomicField q K)
  let prodNonTriv : ℂ → ℂ := fun s =>
    ∏ ψ ∈ Finset.univ.erase (1 : (ZMod q)ˣ →* ℂˣ), f_of ψ s
  have hprod_diff : Differentiable ℂ prodNonTriv :=
    differentiable_finset_prod _ _ fun ψ hψ => hf_diff ψ (Finset.mem_erase.mp hψ).1
  have heq_right : ∀ s : ℂ, 1 < s.re → ZK s * prodNonTriv s = ZL s := by
    intro s hs
    rw [hZK_eq s hs, hZL_eq s hs, mul_assoc]
    congr 1
    have h1 : NumberField.dedekindZeta K s * prodNonTriv s = ∏ ψ : (ZMod q)ˣ →* ℂˣ, f_of ψ s := by
      rw [← Finset.mul_prod_erase Finset.univ (fun ψ => f_of ψ s) (Finset.mem_univ 1)]
      congr 1
      simp [f_of]
    rw [h1, hprod_zeta_L s hs]
  have heq_all : ∀ s : ℂ, ZK s * prodNonTriv s = ZL s := by
    have hLHS_an : AnalyticOnNhd ℂ (fun s => ZK s * prodNonTriv s) Set.univ :=
      (hZK_diff.mul hprod_diff).differentiableOn.analyticOnNhd isOpen_univ
    have hRHS_an : AnalyticOnNhd ℂ ZL Set.univ := hZL_diff.differentiableOn.analyticOnNhd isOpen_univ
    have hev : (fun s => ZK s * prodNonTriv s) =ᶠ[𝓝 (2 : ℂ)] ZL := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (2 : ℂ) ∈ {w : ℂ | (1 : ℝ) < w.re} by change (1 : ℝ) < (2 : ℂ).re; norm_num)] with s hs
      exact heq_right s hs
    intro s
    exact congrFun (AnalyticOnNhd.eq_of_eventuallyEq hLHS_an hRHS_an hev) s
  have hf_chi_ne0 : ∀ s : ℂ, 1 / 2 < s.re → f_of ψ_chi s ≠ 0 := by
    intro s hs hzero
    have hZL0 : ZL s = 0 := by
      rw [← heq_all s]
      have hprod0 : prodNonTriv s = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hψ_chi_ne1, Finset.mem_univ _⟩) hzero
      rw [hprod0, mul_zero]
    have hre := hZL_zero s (by linarith) hZL0
    linarith
  -- Step 6: Identify P_of ψ_chi v z = 1 - chi (absNorm v) * z for all v with Coprime (absNorm v) q
  have hgood_v : ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      Nat.Coprime (Ideal.absNorm v.asIdeal) q →
      ∀ z : ℂ, P_of ψ_chi v z = 1 - chi (Ideal.absNorm v.asIdeal) * z := by
    intro v hcop z
    let ζL : CyclotomicField q K := IsCyclotomicExtension.zeta q K (CyclotomicField q K)
    have hζ_prim : IsPrimitiveRoot ζL q := IsCyclotomicExtension.zeta_spec q K (CyclotomicField q K)
    have hζ_int_Z : IsIntegral ℤ ζL := hζ_prim.isIntegral (NeZero.pos q)
    let ζO : NumberField.RingOfIntegers (CyclotomicField q K) := ⟨ζL, hζ_int_Z⟩
    have hζO_pow : ζO ^ q = 1 := by
      apply Subtype.ext
      change (ζL ^ q : CyclotomicField q K) = 1
      exact hζ_prim.pow_eq_one
    have hζ_inj : ∀ a b : ℕ, ζO ^ a - ζO ^ b ∈ Qv v → (a : ZMod q) = (b : ZMod q) := by
      intro a b hab
      by_contra hne
      have hmod : ∀ n : ℕ, ζO ^ n = ζO ^ (n % q) := fun n => by
        conv_lhs => rw [← Nat.div_add_mod n q, pow_add, pow_mul, hζO_pow, one_pow, one_mul]
      rw [hmod a, hmod b] at hab
      set r1 := a % q
      set r2 := b % q
      have hr1 : r1 < q := Nat.mod_lt a (NeZero.pos q)
      have hr2 : r2 < q := Nat.mod_lt b (NeZero.pos q)
      have hr_ne : r1 ≠ r2 := by
        intro h; apply hne; rw [ZMod.natCast_eq_natCast_iff]; exact h
      have hpoly := X_pow_sub_one_eq_prod_range (NeZero.pos q) hζ_prim
      have hderiv := congrArg Polynomial.derivative hpoly
      rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_one,
        sub_zero, Polynomial.derivative_prod_finset] at hderiv
      have heval := congrArg (Polynomial.eval (ζL ^ r1)) hderiv
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        ← Polynomial.coe_evalRingHom, map_sum] at heval
      simp only [Polynomial.coe_evalRingHom] at heval
      have hsum_single : (∑ i ∈ Finset.range q,
          Polynomial.eval (ζL ^ r1) ((∏ j ∈ (Finset.range q).erase i,
            (Polynomial.X - Polynomial.C (ζL ^ j))) *
              Polynomial.derivative (Polynomial.X - Polynomial.C (ζL ^ i)))) =
          ∏ j ∈ (Finset.range q).erase r1, (ζL ^ r1 - ζL ^ j) := by
        rw [Finset.sum_eq_single r1]
        · rw [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
            mul_one, Polynomial.eval_prod]
          refine Finset.prod_congr rfl fun j _ => by simp
        · intro i _ hne_i
          rw [Polynomial.eval_mul, Polynomial.eval_prod]
          have hzero : (∏ j ∈ (Finset.range q).erase i, Polynomial.eval (ζL ^ r1) (Polynomial.X - Polynomial.C (ζL ^ j))) = 0 :=
            Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne_i.symm, Finset.mem_range.mpr hr1⟩) (by simp)
          rw [hzero, zero_mul]
        · intro hnot; exact absurd (Finset.mem_range.mpr hr1) hnot
      rw [hsum_single] at heval
      have hq_mem_Q : (q : NumberField.RingOfIntegers (CyclotomicField q K)) * (ζO ^ r1) ^ (q - 1) ∈ Qv v := by
        have hlift : (q : NumberField.RingOfIntegers (CyclotomicField q K)) * (ζO ^ r1) ^ (q - 1) =
            ∏ j ∈ (Finset.range q).erase r1, (ζO ^ r1 - ζO ^ j) := by
          apply FaithfulSMul.algebraMap_injective (NumberField.RingOfIntegers (CyclotomicField q K))
            (CyclotomicField q K)
          simp only [map_mul, map_natCast, map_pow, map_prod, map_sub]
          exact heval
        rw [hlift]
        have hr2_mem : r2 ∈ (Finset.range q).erase r1 :=
          Finset.mem_erase.mpr ⟨hr_ne.symm, Finset.mem_range.mpr hr2⟩
        rw [← Finset.mul_prod_erase _ _ hr2_mem]
        exact (Qv v).mul_mem_right _ hab
      have hq_in_Q : (q : NumberField.RingOfIntegers (CyclotomicField q K)) ∈ Qv v := by
        have hmul := (Qv v).mul_mem_right (ζO ^ r1) hq_mem_Q
        have hpow_q : ((ζO ^ r1) ^ (q - 1)) * (ζO ^ r1) = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel (NeZero.one_le), ← pow_mul, mul_comm, pow_mul,
            hζO_pow, one_pow]
        simpa [mul_assoc, hpow_q] using hmul
      have hq_in_v : (q : NumberField.RingOfIntegers K) ∈ v.asIdeal := by
        rw [← hQv_over v, Ideal.mem_comap, map_natCast]
        exact hq_in_Q
      have hdvd_v : v.asIdeal ∣ Ideal.span {(q : NumberField.RingOfIntegers K)} :=
        Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hq_in_v)
      have hdvd_norm : Ideal.absNorm v.asIdeal ∣ Ideal.absNorm (Ideal.span {(q : NumberField.RingOfIntegers K)}) := by
        obtain ⟨J, hJ⟩ := hdvd_v
        rw [hJ, map_mul]; exact dvd_mul_right _ _
      have habs_q : Ideal.absNorm (Ideal.span {(q : NumberField.RingOfIntegers K)}) =
          q ^ Module.finrank ℚ K := by
        rw [Ideal.absNorm_span_singleton]
        have hnormQ : Algebra.norm ℚ ((q : ℕ) : K) = ((q : ℚ) ^ Module.finrank ℚ K) := by
          simpa using Algebra.norm_algebraMap (R := ℚ) (S := K) ((q : ℕ) : ℚ)
        have hnormZ : Algebra.norm ℤ (q : NumberField.RingOfIntegers K) = (q : ℤ) ^ Module.finrank ℚ K := by
          have h1 : ((Algebra.norm ℤ (q : NumberField.RingOfIntegers K) : ℤ) : ℚ) =
              Algebra.norm ℚ ((q : ℕ) : K) :=
            Algebra.coe_norm_int (K := K) (q : NumberField.RingOfIntegers K)
          rw [hnormQ] at h1
          exact_mod_cast h1
        rw [hnormZ, Int.natAbs_pow, Int.natAbs_natCast]
      rw [habs_q] at hdvd_norm
      have hcop_pow : Nat.Coprime (Ideal.absNorm v.asIdeal) (q ^ Module.finrank ℚ K) :=
        hcop.pow_right _
      have h1 : Ideal.absNorm v.asIdeal = 1 :=
        Nat.eq_one_of_dvd_one (hcop_pow ▸ Nat.dvd_gcd dvd_rfl hdvd_norm)
      have h2 := two_le_absNorm_heightOne K v
      omega
    have hinert_triv : ∀ τ ∈ (Qv v).inertia (CyclotomicField q K ≃ₐ[K] CyclotomicField q K),
        ψ_chi (e_gal τ) = 1 := by
      intro τ hτ
      have hτ_mem : τ • ζO - ζO ∈ Qv v := (Ideal.mem_inertia.mp hτ) ζO
      have hτ_pow : τ • ζO = ζO ^ (e_gal τ : ZMod q).val := by
        apply Subtype.ext
        change τ ζL = ζL ^ (e_gal τ : ZMod q).val
        exact IsCyclotomicExtension.autEquivPow_spec (CyclotomicField q K) hirr τ
      rw [hτ_pow] at hτ_mem
      have h1 : ((e_gal τ : ZMod q).val : ZMod q) = ((1 : ℕ) : ZMod q) := by
        simpa using hζ_inj (e_gal τ : ZMod q).val 1 (by simpa using hτ_mem)
      have heq1 : e_gal τ = 1 := Units.ext (by simpa [ZMod.natCast_zmod_val] using h1)
      rw [heq1, map_one]
    have hσ_val : (e_gal (σv v) : ZMod q) = (Ideal.absNorm v.asIdeal : ZMod q) := by
      have hσ_mem : σv v • ζO - ζO ^ (Ideal.absNorm v.asIdeal) ∈ Qv v := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]; exact hσv v ζO
      have hσ_pow : σv v • ζO = ζO ^ (e_gal (σv v) : ZMod q).val := by
        apply Subtype.ext
        change σv v ζL = ζL ^ (e_gal (σv v) : ZMod q).val
        exact IsCyclotomicExtension.autEquivPow_spec (CyclotomicField q K) hirr (σv v)
      rw [hσ_pow] at hσ_mem
      have h1 := hζ_inj (e_gal (σv v) : ZMod q).val (Ideal.absNorm v.asIdeal) hσ_mem
      simpa [ZMod.natCast_zmod_val] using h1
    dsimp only [P_of]
    rw [if_pos hinert_triv, hψ_chi_apply, hσ_val]
  -- Step 7: Isolate finitely many primes dividing q
  let S_bad := (finite_primes_not_coprime K q).toFinset
  let E : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) → ℂ → ℂ :=
    fun v s => P_of ψ_chi v ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
  have hE_ne0 : ∀ v, ∀ s : ℂ, 0 < s.re → E v s ≠ 0 := by
    intro v s hs
    dsimp [E, P_of]
    split_ifs with htriv
    · have hu_norm : ‖(ψ_chi (e_gal (σv v)) : ℂ)‖ = 1 := by
        have hpow1 : (ψ_chi (e_gal (σv v)) : ℂ) ^ (orderOf (e_gal (σv v))) = 1 := by
          have := congrArg (fun u : ℂˣ => (u : ℂ)) (map_pow ψ_chi (e_gal (σv v)) (orderOf (e_gal (σv v))))
          rw [pow_orderOf_eq_one, map_one, Units.val_one] at this
          exact this.symm
        have hnorm_pow : ‖(ψ_chi (e_gal (σv v)) : ℂ)‖ ^ (orderOf (e_gal (σv v))) = 1 := by
          rw [← norm_pow, hpow1, norm_one]
        rcases lt_trichotomy ‖(ψ_chi (e_gal (σv v)) : ℂ)‖ 1 with hlt | heq1 | hgt
        · exfalso
          exact (pow_lt_one₀ (norm_nonneg _) hlt (orderOf_pos _).ne').ne hnorm_pow
        · exact heq1
        · exfalso
          exact (one_lt_pow₀ hgt (orderOf_pos _).ne').ne' hnorm_pow
      have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_absNorm_heightOne K v))
      have hge2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
        exact_mod_cast two_le_absNorm_heightOne K v
      have hcp_lt1 : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
        rw [← Complex.ofReal_natCast, norm_ofReal_cpow_of_pos hpos (-s), Complex.neg_re]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
      intro h0
      have heq : (ψ_chi (e_gal (σv v)) : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) = 1 :=
        (sub_eq_zero.mp h0).symm
      have hnorm1 : ‖(ψ_chi (e_gal (σv v)) : ℂ) * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ = 1 := by
        rw [heq, norm_one]
      rw [norm_mul, hu_norm, one_mul] at hnorm1
      linarith
    · exact one_ne_zero
  refine ⟨f_of ψ_chi, S_bad, E, hf_diff ψ_chi hψ_chi_ne1, hf_chi_ne0, ?_, ?_⟩
  · intro v _
    refine ⟨?_, hE_ne0 v⟩
    dsimp [E, P_of]
    split_ifs with htriv
    · have hne : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := two_le_absNorm_heightOne K v; omega)
      have hcp : Differentiable ℂ (fun s : ℂ => ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) := fun s =>
        ((hasDerivAt_id s).neg.const_cpow (Or.inl hne)).differentiableAt
      exact (differentiable_const 1 |>.sub ((differentiable_const _).mul hcp)).differentiableOn
    · exact differentiableOn_const 1
  · intro s hs
    have h1 := hf_prod ψ_chi s hs
    have hfin_prod : HasProd (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
        if v ∈ S_bad then E v s else 1) (∏ v ∈ S_bad, E v s) := by
      have h := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional _)
        (f := fun v => if v ∈ S_bad then E v s else 1)
        (s := S_bad) (fun v hv => by simp [hv])
      simpa using h
    refine (h1.mul hfin_prod).congr_fun fun v => ?_
    by_cases hv : v ∈ S_bad
    · have hncop : ¬ Nat.Coprime (Ideal.absNorm v.asIdeal) q := (Set.Finite.mem_toFinset _).mp hv
      have hnonunit : ¬ IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime]; exact hncop
      have hchi0 : chi (Ideal.absNorm v.asIdeal) = 0 := chi.map_nonunit hnonunit
      simp [hv, hchi0, E, inv_mul_cancel₀ (hE_ne0 v s (by linarith))]
    · have hcop : Nat.Coprime (Ideal.absNorm v.asIdeal) q := by
        by_contra hncop
        exact hv ((Set.Finite.mem_toFinset _).mpr hncop)
      simp [hv, hgood_v v hcop]

/-! ### Part 4: Nonvanishing of `LK_ext`, `LK_star`, `Lrat_ext`, `Lrat_star` on `{s | 2/3 < s.re}` -/

/-- Helper: identity theorem on the open right half-plane `{s : ℂ | 2 / 3 < s.re}`. -/
theorem eqOn_halfPlane_of_eq_re_gt_one {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {s : ℂ | 2 / 3 < s.re})
    (hg : DifferentiableOn ℂ g {s : ℂ | 2 / 3 < s.re})
    (heq : ∀ s : ℂ, 1 < s.re → f s = g s) :
    ∀ s : ℂ, 2 / 3 < s.re → f s = g s := by
  have hopen : IsOpen {s : ℂ | (2 : ℝ) / 3 < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ {s : ℂ | (2 : ℝ) / 3 < s.re} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
  have hpre : IsPreconnected {s : ℂ | (2 : ℝ) / 3 < s.re} := hconv.isPreconnected
  have hf_an : AnalyticOnNhd ℂ f {s : ℂ | 2 / 3 < s.re} := hf.analyticOnNhd hopen
  have hg_an : AnalyticOnNhd ℂ g {s : ℂ | 2 / 3 < s.re} := hg.analyticOnNhd hopen
  have hev : f =ᶠ[𝓝 (2 : ℂ)] g := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {w : ℂ | (1 : ℝ) < w.re} by change (1 : ℝ) < (2 : ℂ).re; norm_num)] with s hs
    exact heq s hs
  intro s hs
  exact hf_an.eqOn_of_preconnected_of_eventuallyEq hg_an hpre
    (show (2 : ℂ) ∈ {w : ℂ | (2 : ℝ) / 3 < w.re} by change (2 : ℝ) / 3 < (2 : ℂ).re; norm_num) hev hs

/-- Nonvanishing of `LK_ext q chi` for nontrivial `chi ≠ 1` on `{s | 2/3 < s.re}`. -/
theorem LK_ext_ne_zero {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    (hERH : ERHHyp) (hArtin : ArtinHyp) {s : ℂ} (hs : 2 / 3 < s.re) :
    LK_ext q chi s ≠ 0 := by
  obtain ⟨f_chi, S_bad, E, hf_diff, hf_ne0, hE_prop, hprod⟩ :=
    exists_entire_nonvanishing_artin_twist K229 q (irreducible_cyclotomic_K229 q) chi hchi hERH hArtin
  let G : ℂ → ℂ := fun s => f_chi s * ∏ v ∈ S_bad, E v s
  have hG_diff : DifferentiableOn ℂ G {s : ℂ | 2 / 3 < s.re} :=
    hf_diff.differentiableOn.mul (differentiableOn_finset_prod S_bad E _ fun v hv =>
      (hE_prop v hv).1.mono (fun w hw => by simp only [Set.mem_setOf_eq] at hw ⊢; linarith))
  have heq_gt1 : ∀ w : ℂ, 1 < w.re → LK_ext q chi w = G w := by
    intro w hw
    rw [LK_ext_eq_LSeries hchi hw]
    exact (hasProd_LSeries_aK_chi chi hw).unique (hprod w hw)
  have heq : LK_ext q chi s = G s :=
    eqOn_halfPlane_of_eq_re_gt_one (differentiableOn_LK_ext q chi hchi) hG_diff heq_gt1 s hs
  rw [heq]
  refine mul_ne_zero (hf_ne0 s (by linarith)) ?_
  exact Finset.prod_ne_zero_iff.mpr fun v hv => (hE_prop v hv).2 s (by linarith)

/-- Nonvanishing of `Lrat_ext q chi` for nontrivial `chi ≠ 1` on `{s | 2/3 < s.re}`. -/
theorem Lrat_ext_ne_zero {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) (hchi : chi ≠ 1)
    (hERH : ERHHyp) (hArtin : ArtinHyp) {s : ℂ} (hs : 2 / 3 < s.re) :
    Lrat_ext q chi s ≠ 0 := by
  obtain ⟨f_chi, S_bad, E, hf_diff, hf_ne0, hE_prop, hprod⟩ :=
    exists_entire_nonvanishing_artin_twist ℚ q (Polynomial.cyclotomic.irreducible_rat (NeZero.pos q))
      chi hchi hERH hArtin
  let G : ℂ → ℂ := fun s => f_chi s * ∏ v ∈ S_bad, E v s
  have hG_diff : DifferentiableOn ℂ G {s : ℂ | 2 / 3 < s.re} :=
    hf_diff.differentiableOn.mul (differentiableOn_finset_prod S_bad E _ fun v hv =>
      (hE_prop v hv).1.mono (fun w hw => by simp only [Set.mem_setOf_eq] at hw ⊢; linarith))
  have heq_gt1 : ∀ w : ℂ, 1 < w.re → Lrat_ext q chi w = G w := by
    intro w hw
    rw [Lrat_ext_eq_LSeries hchi hw]
    exact (hasProd_LSeries_aRat_chi chi hw).unique (hprod w hw)
  have heq : Lrat_ext q chi s = G s :=
    eqOn_halfPlane_of_eq_re_gt_one (differentiableOn_Lrat_ext q chi hchi) hG_diff heq_gt1 s hs
  rw [heq]
  refine mul_ne_zero (hf_ne0 s (by linarith)) ?_
  exact Finset.prod_ne_zero_iff.mpr fun v hv => (hE_prop v hv).2 s (by linarith)

/-- Helper: principal character Euler factor identity for any `NumberField K` from `hERH K` alone. -/
theorem principal_euler_factor_identity (K : Type) [Field K] [NumberField K]
    (q : ℕ) [NeZero q] (hERH : ERHHyp) :
    ∃ (Z : ℂ → ℂ)
      (S_bad : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))),
      Differentiable ℂ Z ∧
      (∀ s : ℂ, 1 / 2 < s.re → Z s ≠ 0) ∧
      (∀ s : ℂ, 1 < s.re →
        HasProd (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
          (1 - (1 : DirichletCharacter ℂ q) (Ideal.absNorm v.asIdeal) *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹)
          (NumberField.dedekindZeta K s *
            ∏ v ∈ S_bad, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))) ∧
      (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * NumberField.dedekindZeta K s) := by
  obtain ⟨Z, hZ_diff, hZ_eq, hZ_zero⟩ := hERH K
  let S_bad := (finite_primes_not_coprime K q).toFinset
  refine ⟨Z, S_bad, hZ_diff, fun s hs h0 => by linarith [hZ_zero s (by linarith) h0], ?_, hZ_eq⟩
  intro s hs
  have h1 := hasProd_dedekindZeta K hs
  have hfin : HasProd (fun v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K) =>
      if v ∈ S_bad then (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) else 1)
      (∏ v ∈ S_bad, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))) := by
    have h := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional _)
      (f := fun v => if v ∈ S_bad then (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) else 1)
      (s := S_bad) (fun v hv => by simp [hv])
    simpa using h
  refine (h1.mul hfin).congr_fun fun v => ?_
  by_cases hv : v ∈ S_bad
  · have hncop : ¬ Nat.Coprime (Ideal.absNorm v.asIdeal) q := (Set.Finite.mem_toFinset _).mp hv
    have hnonunit : ¬ IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod q) := by
      rw [ZMod.isUnit_iff_coprime]; exact hncop
    have hchi0 : (1 : DirichletCharacter ℂ q) (Ideal.absNorm v.asIdeal) = 0 :=
      (1 : DirichletCharacter ℂ q).map_nonunit hnonunit
    have hne0 : (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)) ≠ 0 := by
      have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_absNorm_heightOne K v))
      have hge2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
        exact_mod_cast two_le_absNorm_heightOne K v
      have hlt1 : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
        rw [← Complex.ofReal_natCast, norm_ofReal_cpow_of_pos hpos (-s), Complex.neg_re]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
      intro h0
      have : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ = 1 := by
        rw [(sub_eq_zero.mp h0).symm, norm_one]
      linarith
    simp [hv, hchi0, inv_mul_cancel₀ hne0]
  · have hcop : Nat.Coprime (Ideal.absNorm v.asIdeal) q := by
      by_contra hncop; exact hv ((Set.Finite.mem_toFinset _).mpr hncop)
    have hunit : IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod q) :=
      (ZMod.isUnit_iff_coprime _ _).mpr hcop
    have hchi1 : (1 : DirichletCharacter ℂ q) (Ideal.absNorm v.asIdeal) = 1 :=
      MulChar.one_apply hunit
    simp [hv, hchi1]

/-- Nonvanishing of `LK_star q 1` on `{s | 2/3 < s.re}` from `hERH K229`. -/
theorem LK_star_one_ne_zero {q : ℕ} [NeZero q] (hERH : ERHHyp) {s : ℂ} (hs : 2 / 3 < s.re) :
    LK_star q 1 s ≠ 0 := by
  obtain ⟨Z, S_bad, hZ_diff, hZ_ne0, hprod, hZ_eq⟩ := principal_euler_factor_identity K229 q hERH
  let G : ℂ → ℂ := fun s => Z s * ∏ v ∈ S_bad, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
  have hG_diff : DifferentiableOn ℂ G {s : ℂ | 2 / 3 < s.re} :=
    hZ_diff.differentiableOn.mul (differentiableOn_finset_prod S_bad _ _ fun v _ => by
      have hne : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := two_le_absNorm_heightOne K229 v; omega)
      exact ((differentiable_const 1).sub fun w =>
        ((hasDerivAt_id w).neg.const_cpow (Or.inl hne)).differentiableAt).differentiableOn)
  have heq_gt1 : ∀ w : ℂ, 1 < w.re → LK_star q 1 w = G w := by
    intro w hw
    rw [LK_star_eq_mul_LSeries q 1 hw]
    have hL : LSeries (aK_chi q 1) w = NumberField.dedekindZeta K229 w *
        ∏ v ∈ S_bad, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-w)) :=
      (hasProd_LSeries_aK_chi (1 : DirichletCharacter ℂ q) hw).unique (hprod w hw)
    rw [hL, ← mul_assoc, ← hZ_eq w hw]
  have heq := eqOn_halfPlane_of_eq_re_gt_one (differentiableOn_LK_star q 1) hG_diff heq_gt1 s hs
  rw [heq]
  refine mul_ne_zero (hZ_ne0 s (by linarith)) (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
  have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_absNorm_heightOne K229 v))
  have hge2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast two_le_absNorm_heightOne K229 v
  have hlt1 : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
    rw [← Complex.ofReal_natCast, norm_ofReal_cpow_of_pos hpos (-s), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  intro h0
  have : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
  linarith

/-- Nonvanishing of `Lrat_star q 1` on `{s | 2/3 < s.re}` from `hERH ℚ`. -/
theorem Lrat_star_one_ne_zero {q : ℕ} [NeZero q] (hERH : ERHHyp) {s : ℂ} (hs : 2 / 3 < s.re) :
    Lrat_star q 1 s ≠ 0 := by
  obtain ⟨Z, S_bad, hZ_diff, hZ_ne0, hprod, hZ_eq⟩ := principal_euler_factor_identity ℚ q hERH
  let G : ℂ → ℂ := fun s => Z s * ∏ v ∈ S_bad, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
  have hG_diff : DifferentiableOn ℂ G {s : ℂ | 2 / 3 < s.re} :=
    hZ_diff.differentiableOn.mul (differentiableOn_finset_prod S_bad _ _ fun v _ => by
      have hne : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := two_le_absNorm_heightOne ℚ v; omega)
      exact ((differentiable_const 1).sub fun w =>
        ((hasDerivAt_id w).neg.const_cpow (Or.inl hne)).differentiableAt).differentiableOn)
  have heq_gt1 : ∀ w : ℂ, 1 < w.re → Lrat_star q 1 w = G w := by
    intro w hw
    rw [Lrat_star_eq_mul_LSeries q 1 hw]
    have hL : LSeries (aRat_chi q 1) w = NumberField.dedekindZeta ℚ w *
        ∏ v ∈ S_bad, (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-w)) :=
      (hasProd_LSeries_aRat_chi (1 : DirichletCharacter ℂ q) hw).unique (hprod w hw)
    rw [hL, ← mul_assoc, ← hZ_eq w hw]
  have heq := eqOn_halfPlane_of_eq_re_gt_one (differentiableOn_Lrat_star q 1) hG_diff heq_gt1 s hs
  rw [heq]
  refine mul_ne_zero (hZ_ne0 s (by linarith)) (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
  have hpos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) (two_le_absNorm_heightOne ℚ v))
  have hge2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
    exact_mod_cast two_le_absNorm_heightOne ℚ v
  have hlt1 : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ < 1 := by
    rw [← Complex.ofReal_natCast, norm_ofReal_cpow_of_pos hpos (-s), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  intro h0
  have : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
  linarith

end

end AlpogeCubic229
