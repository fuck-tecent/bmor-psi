import Mathlib
import Conjectures.Erdos.P1083.Part055
import Conjectures.Erdos.P1083.Part056

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackA.PointProjectionAux
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
local instance ddLocal731x6z0part1 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
namespace PointProjection
theorem actualMultiplicity_zero_of_prime_lt {n : ℕ} (P J : Ideal (Poly n))
    (hP : P.IsPrime)
    (hPh : P.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ))
    (hJh : J.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ))
    (hPJ : P < J) (k : ℕ) (hk : 1 ≤ k)
    (hdegree : (OAI.PiExponentJets.W22.actualHP P hPh).natDegree = k) :
    OAI.PiExponentJets.W22.actualMultiplicity J hJh k = 0 := by
  obtain ⟨g, hgJ, hgP⟩ : ∃ g : Poly n, g ∈ J ∧ g ∉ P := by
    by_contra h
    push_neg at h
    exact hPJ.ne (le_antisymm hPJ.le (fun g hg => h g hg))
  obtain ⟨d, hd, hfP⟩ : ∃ d ∈ Finset.range (g.totalDegree+1),
      MvPolynomial.homogeneousComponent d g ∉ P := by
    by_contra h
    push_neg at h
    apply hgP
    rw [← MvPolynomial.sum_homogeneousComponent g]
    exact Ideal.sum_mem P (fun d hd => h d hd)
  let f := MvPolynomial.homogeneousComponent d g
  have hfJ : f ∈ J := homogeneous_component_mem J hJh g hgJ d
  have hfhom : f.IsHomogeneous d := MvPolynomial.homogeneousComponent_isHomogeneous d g
  have hfne : f ≠ 0 := by
    intro hf
    apply hfP
    change f ∈ P
    rw [hf]
    exact P.zero_mem
  by_cases hd0 : d = 0
  · have htd : f.totalDegree = 0 := Nat.eq_zero_of_le_zero (by simpa [hd0] using hfhom.totalDegree_le)
    have hfc : f = MvPolynomial.C f.constantCoeff :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd
    have hc : f.constantCoeff ≠ 0 := by
      intro hz
      apply hfne
      rw [hfc, hz, map_zero]
    have huC : IsUnit (MvPolynomial.C f.constantCoeff : Poly n) :=
      (isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C
    have hu : IsUnit f := hfc.symm ▸ huC
    have hJtop : J = ⊤ := Ideal.eq_top_of_isUnit_mem J hfJ hu
    simpa only [hJtop] using
      OAI.PiExponentJets.W22.actualMultiplicity_top (hJtop ▸ hJh) k
  · letI := hP
    have hks : k = (k-1)+1 := by omega
    have hcutdegree := (OAI.PiExponentJets.W22.actualHP_prime_cut_degree_multiplicity
      P hPh f hfhom hfP (by omega) (k-1) (hdegree.trans hks)).1
    have hle : Ideal.span {f} ⊔ P ≤ J := sup_le
      (Ideal.span_le.mpr (by rintro a rfl; exact hfJ)) hPJ.le
    have hJdegree := OAI.PiExponentJets.W22.actualHP_natDegree_antitone
      (OAI.PiExponentJets.W22.primeCut_isHomogeneous P hPh f hfhom) hJh hle
    rw [hcutdegree] at hJdegree
    unfold OAI.PiExponentJets.W22.actualMultiplicity
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp
theorem projection_degree_of_elimination_threshold {n : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible) (k : ℕ) (hk : 1 ≤ k) (hdim : X.dimension = k)
    (himage : (OAI.PiExponentJets.W22.actualHP (partialElimination X.ideal 0)
      (partialElimination_homogeneous X.ideal X.isHomogeneous 0)).natDegree = k)
    (s r : ℕ) (hs : partialElimination X.ideal s = stableElimination X.ideal)
    (hrs : r ≤ s)
    (hr : ∀ i : ℕ, partialElimination X.ideal i = partialElimination X.ideal 0 ↔ i < r) :
    (r : ℚ) * OAI.PiExponentJets.W22.actualMultiplicity (partialElimination X.ideal 0)
      (partialElimination_homogeneous X.ideal X.isHomogeneous 0) k =
      X.degree - (X.affineChart 0).multiplicity (0 : Point n) := by
  have htail (i : ℕ) (hi : r ≤ i) :
      OAI.PiExponentJets.W22.actualMultiplicity (partialElimination X.ideal i)
        (partialElimination_homogeneous X.ideal X.isHomogeneous i) k = 0 := by
    apply actualMultiplicity_zero_of_prime_lt _ _ (partialElimination_zero_isPrime X.ideal hX)
      (partialElimination_homogeneous X.ideal X.isHomogeneous 0)
      (partialElimination_homogeneous X.ideal X.isHomogeneous i) _ k hk himage
    exact lt_of_le_of_ne (partialElimination_mono X.ideal (Nat.zero_le i))
      (Ne.symm (by intro he; have := (hr i).mp he; omega))
  have hhead (i : ℕ) (hi : i < r) :
      OAI.PiExponentJets.W22.actualMultiplicity (partialElimination X.ideal i)
        (partialElimination_homogeneous X.ideal X.isHomogeneous i) k =
      OAI.PiExponentJets.W22.actualMultiplicity (partialElimination X.ideal 0)
        (partialElimination_homogeneous X.ideal X.isHomogeneous 0) k :=
    OAI.PiExponentJets.W22.actualMultiplicity_congr _ _ ((hr i).mpr hi) k
  have hsum : (∑ i ∈ Finset.range s,
      OAI.PiExponentJets.W22.actualMultiplicity (partialElimination X.ideal i)
        (partialElimination_homogeneous X.ideal X.isHomogeneous i) k) =
      (r : ℚ) * OAI.PiExponentJets.W22.actualMultiplicity (partialElimination X.ideal 0)
        (partialElimination_homogeneous X.ideal X.isHomogeneous 0) k := by
    rw [show s = r+(s-r) by omega, Finset.sum_range_add]
    have hz : (∑ i ∈ Finset.range (s-r),
        OAI.PiExponentJets.W22.actualMultiplicity (partialElimination X.ideal (r+i))
          (partialElimination_homogeneous X.ideal X.isHomogeneous (r+i)) k) = 0 :=
      Finset.sum_eq_zero (fun i _ => htail (r+i) (by omega))
    rw [hz, add_zero]
    calc
      _ = ∑ _i ∈ Finset.range r,
          OAI.PiExponentJets.W22.actualMultiplicity (partialElimination X.ideal 0)
            (partialElimination_homogeneous X.ideal X.isHomogeneous 0) k :=
        Finset.sum_congr rfl (fun i hi => hhead i (Finset.mem_range.mp hi))
      _ = _ := by simp
  have hdeg := projection_multiplicity_decomposition X hX k hdim himage s hs
  rw [hsum] at hdeg
  linarith
theorem projectiveImage_ideal {a b : ℕ} (X : ProjectiveVariety a)
    (hX : X.IsIrreducible) (φ : LinearProjection a b)
    (hactual : ∃ x ∈ X.affineCone.points, φ x ≠ 0) :
    (projectiveImage φ X).ideal = X.ideal.comap
      (AffineProjection.pullback (⟨φ, 0⟩ : AffineProjection a b)).toRingHom := by
  let ψ : AffineProjection a b := ⟨φ, 0⟩
  have hψ (x : Point a) (f : Poly b) :
      MvPolynomial.eval x (ψ.pullback f) = MvPolynomial.eval (φ x) f := by
    simpa only [ψ, AffineProjection.apply, add_zero, MvPolynomial.aeval_eq_eval] using
      ψ.eval_pullback x f
  obtain ⟨x0, hx0, hxφ⟩ := hactual
  obtain ⟨j, hj⟩ : ∃ j : Fin b, φ x0 j ≠ 0 := by
    by_contra h
    push Not at h
    exact hxφ (funext h)
  let ℓ := ψ.pullback (MvPolynomial.X j)
  have hℓ : ℓ ∉ X.ideal := by
    intro hf
    apply hj
    have hz := hx0 ℓ hf
    change MvPolynomial.eval x0 (ψ.pullback (MvPolynomial.X j)) = 0 at hz
    simpa only [hψ, MvPolynomial.eval_X] using hz
  apply le_antisymm
  · intro f hf
    change ψ.pullback f ∈ X.ideal
    have hprod : ℓ * ψ.pullback f ∈ X.ideal := by
      change ℓ * ψ.pullback f ∈ X.affineCone.ideal
      rw [← AffineVariety.vanishingIdeal_points]
      intro x hx
      change MvPolynomial.eval x (ℓ * ψ.pullback f) = 0
      rw [map_mul, hψ x f]
      by_cases hφx : φ x = 0
      · have hz : MvPolynomial.eval x ℓ = 0 := by
          rw [hψ x (MvPolynomial.X j), MvPolynomial.eval_X, hφx]
          rfl
        rw [hz, zero_mul]
      · have hxne : x ≠ 0 := by intro he; exact hφx (he ▸ φ.map_zero)
        have hxproj := (ProjectiveVariety.mem_points_mk_iff X x hxne).mpr hx
        have him : Projectivization.mk ℂ (φ x) hφx ∈ (projectiveImage φ X).points :=
          ProjectiveVariety.subset_closure _ ⟨x, hxne, hxproj, hφx, rfl⟩
        have hz := him (φ x) hφx rfl f hf
        rw [show MvPolynomial.eval (φ x) f = 0 from hz, mul_zero]
    exact (hX.mem_or_mem hprod).resolve_left hℓ
  · intro f hf
    change ψ.pullback f ∈ X.ideal at hf
    change f ∈ MvPolynomial.vanishingIdeal ℂ
      (ProjectiveVariety.nonzeroRepresentatives {p | ∃ x : Point a, ∃ hx : x ≠ 0,
        Projectivization.mk ℂ x hx ∈ X ∧ ∃ hφ : φ x ≠ 0,
          Projectivization.mk ℂ (φ x) hφ = p})
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro w ⟨hw, x, hx, hxX, hφ, he⟩
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ w (φ x) hw hφ).mp he.symm
    have hxcone := (ProjectiveVariety.mem_points_mk_iff X x hx).mp hxX
    have hz := (cone_smul_mem X x hxcone c) (ψ.pullback f) hf
    change MvPolynomial.eval (c • x) (ψ.pullback f) = 0 at hz
    rw [hψ, φ.map_smul, hc] at hz
    exact hz
def coordinateProjection (n : ℕ) : LinearProjection (n+1) n where
  toFun := Fin.tail
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem coordinateProjection_pullback (n : ℕ) :
    AffineProjection.pullback (⟨coordinateProjection n, 0⟩ : AffineProjection (n+1) n) =
      MvPolynomial.rename Fin.succ := by
  apply MvPolynomial.algHom_ext
  intro j
  have hcoord (x : Point (n+1)) (a : Fin n) : coordinateProjection n x a = x a.succ := rfl
  simp [AffineProjection.pullback, linearCoordinate, hcoord, Pi.single_apply]
theorem coordinateImage_ideal {n : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible)
    (hactual : ∃ x ∈ X.affineCone.points, coordinateProjection n x ≠ 0) :
    (projectiveImage (coordinateProjection n) X).ideal = partialElimination X.ideal 0 := by
  rw [projectiveImage_ideal X hX _ hactual, coordinateProjection_pullback,
    partialElimination_zero]
  rfl
theorem projectiveImage_actual {a b : ℕ} (X : ProjectiveVariety a)
    (φ : LinearProjection a b) (g : Poly b) (hg : g ∉ (projectiveImage φ X).ideal) :
    ∃ x ∈ X.affineCone.points, φ x ≠ 0 := by
  by_contra hactual
  apply hg
  change g ∈ MvPolynomial.vanishingIdeal ℂ
    (ProjectiveVariety.nonzeroRepresentatives {p | ∃ x : Point a, ∃ hx : x ≠ 0,
      Projectivization.mk ℂ x hx ∈ X ∧ ∃ hφ : φ x ≠ 0,
        Projectivization.mk ℂ (φ x) hφ = p})
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  rintro w ⟨hw, x, hx, hxX, hφ, he⟩
  exact False.elim (hactual ⟨x,
    (ProjectiveVariety.mem_points_mk_iff X x hx).mp hxX, hφ⟩)
theorem coordinate_degree_of_elimination_threshold {n : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible) (k : ℕ) (hk : 1 ≤ k) (hdim : X.dimension = k)
    (himage : (projectiveImage (coordinateProjection n) X).dimension = k)
    (hactual : ∃ x ∈ X.affineCone.points, coordinateProjection n x ≠ 0)
    (s r : ℕ) (hs : partialElimination X.ideal s = stableElimination X.ideal)
    (hrs : r ≤ s)
    (hr : ∀ i : ℕ, partialElimination X.ideal i = partialElimination X.ideal 0 ↔ i < r) :
    (r : ℚ) * (projectiveImage (coordinateProjection n) X).degree =
      X.degree - (X.affineChart 0).multiplicity (0 : Point n) := by
  let Y := projectiveImage (coordinateProjection n) X
  have hI := coordinateImage_ideal X hX hactual
  have hP := OAI.PiExponentJets.W22.actualHP_congr Y.isHomogeneous
    (partialElimination_homogeneous X.ideal X.isHomogeneous 0) hI
  have hdimP : (OAI.PiExponentJets.W22.actualHP (partialElimination X.ideal 0)
      (partialElimination_homogeneous X.ideal X.isHomogeneous 0)).natDegree = k := by
    rw [← hP]
    exact himage
  have hdeg : Y.degree = OAI.PiExponentJets.W22.actualMultiplicity
      (partialElimination X.ideal 0)
      (partialElimination_homogeneous X.ideal X.isHomogeneous 0) k := by
    unfold ProjectiveVariety.degree
    rw [himage]
    exact OAI.PiExponentJets.W22.actualMultiplicity_congr _ _ hI k
  rw [show (projectiveImage (coordinateProjection n) X).degree = _ from hdeg]
  exact projection_degree_of_elimination_threshold X hX k hk hdim hdimP s r hs hrs hr
theorem algebraic_field_hom_fibers_rank (R B : Type*)
    [CommRing R] [IsDomain R] [CharZero R] [IsNoetherianRing R]
    [CommRing B] [IsDomain B] [Algebra R B] [Algebra.FiniteType R B]
    [Algebra.IsAlgebraic R B] [Module.IsTorsionFree R B] :
    ∃ g : R, g ≠ 0 ∧ 0 < Module.finrank R B ∧
      ∀ (K : Type*) [Field K] [Algebra R K] [IsAlgClosed K],
        algebraMap R K g ≠ 0 → Finite (B →ₐ[R] K) ∧ Nat.card (B →ₐ[R] K) = Module.finrank R B := by
  obtain ⟨g, hg, hf, he⟩ := algebraic_finiteType_finite_etale_base_open R B
  let Rg := Localization (Submonoid.powers g)
  let Bg := Localization (Algebra.algebraMapSubmonoid B (Submonoid.powers g))
  have hM : Submonoid.powers g ≤ nonZeroDivisors R := Submonoid.powers_le.mpr
    (mem_nonZeroDivisors_of_ne_zero hg)
  have hMB : Algebra.algebraMapSubmonoid B (Submonoid.powers g) ≤ nonZeroDivisors B :=
    Submonoid.map_le_of_le_comap _ (hM.trans
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (FaithfulSMul.algebraMap_injective R B)))
  haveI : IsDomain Rg := IsLocalization.isDomain_of_le_nonZeroDivisors Rg hM
  haveI : IsDomain Bg := IsLocalization.isDomain_of_le_nonZeroDivisors Bg hMB
  haveI : Module.IsTorsionFree Rg Bg := Module.IsTorsionFree.of_isLocalization R B hM
  haveI : IsLocalization.Away (algebraMap R B g) Bg := by
    change IsLocalization (Submonoid.powers (algebraMap R B g)) Bg
    rw [show Submonoid.powers (algebraMap R B g) =
      Algebra.algebraMapSubmonoid B (Submonoid.powers g) by
      simp [Algebra.algebraMapSubmonoid, Submonoid.map_powers]]
    infer_instance
  haveI : Module.Finite Rg Bg := hf
  haveI : Algebra.Etale Rg Bg := he
  haveI : FaithfulSMul R Rg := (faithfulSMul_iff_algebraMap_injective R Rg).mpr
    (IsLocalization.injective Rg hM)
  have hbc : IsBaseChange Rg (IsScalarTower.toAlgHom R B Bg).toLinearMap :=
    (Algebra.isPushout_of_isLocalization (Submonoid.powers g) Rg B Bg).symm.out
  have hfr : Module.finrank Rg Bg = Module.finrank R B := hbc.finrank_eq
  refine ⟨g, hg, by rw [← hfr]; exact Module.finrank_pos, ?_⟩
  intro K _ _ _ hgK
  let hunit : IsUnit (algebraMap R K g) := isUnit_iff_ne_zero.mpr hgK
  letI : Algebra Rg K := (IsLocalization.Away.lift (S := Rg) g hunit).toAlgebra
  haveI : IsScalarTower R Rg K := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.Away.lift_eq g hunit a).symm
  obtain ⟨_, hfinite, hcard⟩ := finite_etale_domain_field_hom_count Rg Bg K
  let e := localized_base_field_hom_equiv R B Rg Bg K g hgK
  letI := hfinite
  exact ⟨Finite.of_equiv _ e, (Nat.card_congr e.symm).trans (hcard.trans hfr)⟩
theorem monogenic_fraction_adjoin (R F A L : Type*)
    [CommRing R] [Field F] [CommRing A] [Field L]
    [Algebra R A] [Algebra R F] [Algebra A L] [Algebra R L] [Algebra F L]
    [IsScalarTower R A L] [IsScalarTower R F L]
    [IsFractionRing R F] [IsFractionRing A L]
    (a : A) (ha : Algebra.adjoin R ({a} : Set A) = ⊤) :
    IntermediateField.adjoin F ({algebraMap A L a} : Set L) = ⊤ := by
  let S := IntermediateField.adjoin F ({algebraMap A L a} : Set L)
  let ι : A →ₐ[R] L := IsScalarTower.toAlgHom R A L
  have hsub : Algebra.adjoin R ({a} : Set A) ≤
      (S.toSubalgebra.restrictScalars R).comap ι := by
    apply Algebra.adjoin_le
    rintro x rfl
    exact IntermediateField.subset_adjoin F _ (Set.mem_singleton _)
  have hA (x : A) : algebraMap A L x ∈ S := by
    exact hsub (ha.symm ▸ (show x ∈ (⊤ : Subalgebra R A) from trivial))
  apply top_unique
  intro z _
  obtain ⟨x, y, _, hxy⟩ := IsFractionRing.div_surjective A z
  rw [← hxy]
  exact S.div_mem (hA x) (hA y)
theorem monogenic_fraction_minpoly_rank (R F A L : Type*)
    [CommRing R] [Field F] [CommRing A] [Field L]
    [Algebra R A] [Algebra R F] [Algebra A L] [Algebra R L] [Algebra F L]
    [IsScalarTower R A L] [IsScalarTower R F L]
    [IsFractionRing R F] [IsFractionRing A L]
    (a : A) (ha : Algebra.adjoin R ({a} : Set A) = ⊤)
    (hi : IsIntegral F (algebraMap A L a)) :
    (minpoly F (algebraMap A L a)).natDegree = Module.finrank R A := by
  have h := IntermediateField.adjoin.finrank hi
  rw [monogenic_fraction_adjoin R F A L a ha] at h
  rw [(IntermediateField.topEquiv : (⊤ : IntermediateField F L) ≃ₐ[F] L).toLinearEquiv.finrank_eq] at h
  exact h.symm.trans (IsFractionRing.finrank_eq R F A L)
theorem monogenic_minimal_relation (R F A L : Type*)
    [CommRing R] [IsDomain R] [Field F] [CommRing A] [IsDomain A] [Field L]
    [Algebra R A] [Algebra R F] [Algebra A L] [Algebra R L] [Algebra F L]
    [IsScalarTower R A L] [IsScalarTower R F L]
    [IsFractionRing R F] [IsFractionRing A L]
    (a : A) (ha : Algebra.adjoin R ({a} : Set A) = ⊤)
    (hi : IsIntegral F (algebraMap A L a)) :
    ∃ p : Polynomial R, Polynomial.aeval a p = 0 ∧
      p.natDegree = Module.finrank R A ∧ p.coeff (Module.finrank R A) ≠ 0 := by
  let q := minpoly F (algebraMap A L a)
  let p := IsLocalization.integerNormalization (nonZeroDivisors R) q
  have hroot : Polynomial.aeval (algebraMap A L a) p = 0 :=
    IsLocalization.integerNormalization_aeval_eq_zero (nonZeroDivisors R) q
      (minpoly.aeval F (algebraMap A L a))
  have hrootA : Polynomial.aeval a p = 0 := by
    apply IsFractionRing.injective A L
    rw [map_zero]
    have he := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom R A L) a p
    change Polynomial.aeval (algebraMap A L a) p = algebraMap A L (Polynomial.aeval a p) at he
    exact he.symm.trans hroot
  obtain ⟨c, hc, hp⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) q
  have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
  have hdeg : p.natDegree = q.natDegree := by
    rw [← Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R F), hp,
      Polynomial.natDegree_smul q hc0]
  have hrank : p.natDegree = Module.finrank R A := hdeg.trans
    (monogenic_fraction_minpoly_rank R F A L a ha hi)
  have hp0 : p ≠ 0 := by
    exact mt (IsLocalization.integerNormalization_eq_zero_iff le_rfl q).mp (minpoly.ne_zero hi)
  refine ⟨p, hrootA, hrank, ?_⟩
  rw [← hrank]
  rw [Polynomial.coeff_natDegree]
  exact Polynomial.leadingCoeff_ne_zero.mpr hp0
theorem monogenic_relation_rank_le (R F A L : Type*)
    [CommRing R] [IsDomain R] [Field F] [CommRing A] [IsDomain A] [Field L]
    [Algebra R A] [Algebra R F] [Algebra A L] [Algebra R L] [Algebra F L]
    [IsScalarTower R A L] [IsScalarTower R F L]
    [IsFractionRing R F] [IsFractionRing A L]
    (a : A) (ha : Algebra.adjoin R ({a} : Set A) = ⊤)
    (hi : IsIntegral F (algebraMap A L a))
    (p : Polynomial R) (hp : p ≠ 0) (hroot : Polynomial.aeval a p = 0) :
    Module.finrank R A ≤ p.natDegree := by
  rw [← monogenic_fraction_minpoly_rank R F A L a ha hi]
  let q := p.map (algebraMap R F)
  have hq : q ≠ 0 := by
    exact fun hz => hp ((Polynomial.map_injective (algebraMap R F) (IsFractionRing.injective R F))
      (hz.trans (Polynomial.map_zero _).symm))
  have hrootL : Polynomial.aeval (algebraMap A L a) q = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    have he := Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom R A L) a p
    change Polynomial.aeval (algebraMap A L a) p = algebraMap A L (Polynomial.aeval a p) at he
    rw [he, hroot, map_zero]
  have hd := minpoly.degree_le_of_ne_zero F (algebraMap A L a) hq hrootL
  have hn := Polynomial.natDegree_le_natDegree hd
  rwa [Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective R F)] at hn
theorem monogenic_algebraic_rank_relations (R A : Type*)
    [CommRing R] [IsDomain R] [CommRing A] [IsDomain A]
    [Algebra R A] [FaithfulSMul R A] [Algebra.IsAlgebraic R A]
    (a : A) (ha : Algebra.adjoin R ({a} : Set A) = ⊤) :
    (∃ p : Polynomial R, Polynomial.aeval a p = 0 ∧
      p.natDegree = Module.finrank R A ∧ p.coeff (Module.finrank R A) ≠ 0) ∧
    (∀ p : Polynomial R, p ≠ 0 → Polynomial.aeval a p = 0 →
      Module.finrank R A ≤ p.natDegree) := by
  let F := FractionRing R
  let L := Localization.AtPrime (⊥ : Ideal A)
  haveI : IsFractionRing A L := by
    simpa [Ideal.primeCompl_bot] using Localization.isLocalization (M := (⊥ : Ideal A).primeCompl)
  letI : Field L := IsFractionRing.toField A
  haveI : FaithfulSMul R L := by
    rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq R A L]
    exact (IsFractionRing.injective A L).comp (FaithfulSMul.algebraMap_injective R A)
  letI := FractionRing.liftAlgebra R L
  haveI : Algebra.IsAlgebraic R L := (IsFractionRing.isAlgebraic_iff' R A L).mp inferInstance
  haveI : Algebra.IsAlgebraic F L :=
    (IsFractionRing.comap_isAlgebraic_iff (A := R) (K := F)).mp inferInstance
  have hi : IsIntegral F (algebraMap A L a) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := F) (algebraMap A L a)).isIntegral
  exact ⟨monogenic_minimal_relation R F A L a ha hi,
    fun p hp hroot => monogenic_relation_rank_le R F A L a ha hi p hp hroot⟩
abbrev CoordinateBase {n : ℕ} (X : ProjectiveVariety (n+1)) :=
  Poly n ⧸ partialElimination X.ideal 0
abbrev CoordinateAlgebra {n : ℕ} (X : ProjectiveVariety (n+1)) := Poly (n+1) ⧸ X.ideal
def coordinateInclusion {n : ℕ} (X : ProjectiveVariety (n+1)) :
    CoordinateBase X →ₐ[ℂ] CoordinateAlgebra X :=
  Ideal.Quotient.liftₐ (partialElimination X.ideal 0)
    ((Ideal.Quotient.mkₐ ℂ X.ideal).comp (MvPolynomial.rename Fin.succ)) (by
      intro f hf
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      rwa [partialElimination_zero, Ideal.mem_comap] at hf)
theorem coordinateInclusion_mk {n : ℕ} (X : ProjectiveVariety (n+1)) (f : Poly n) :
    coordinateInclusion X (Ideal.Quotient.mk (partialElimination X.ideal 0) f) =
      Ideal.Quotient.mk X.ideal (MvPolynomial.rename Fin.succ f) := rfl
theorem coordinateInclusion_injective {n : ℕ} (X : ProjectiveVariety (n+1)) :
    Function.Injective (coordinateInclusion X) := by
  apply (RingHom.injective_iff_ker_eq_bot (coordinateInclusion X).toRingHom).mpr
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  change coordinateInclusion X (Ideal.Quotient.mk (partialElimination X.ideal 0) f) = 0 at hx
  rw [coordinateInclusion_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rwa [partialElimination_zero, Ideal.mem_comap]
abbrev coordinateAlgebra {n : ℕ} (X : ProjectiveVariety (n+1)) :
    Algebra (CoordinateBase X) (CoordinateAlgebra X) :=
  (coordinateInclusion X).toRingHom.toAlgebra
def coordinateRank {n : ℕ} (X : ProjectiveVariety (n+1)) : ℕ :=
  letI := coordinateAlgebra X
  letI : Module (CoordinateBase X) (CoordinateAlgebra X) := (coordinateAlgebra X).toModule
  Module.finrank (CoordinateBase X) (CoordinateAlgebra X)
def coordinateGenerator {n : ℕ} (X : ProjectiveVariety (n+1)) : CoordinateAlgebra X :=
  Ideal.Quotient.mk X.ideal (MvPolynomial.X 0)
theorem coordinateAlgebra_adjoin {n : ℕ} (X : ProjectiveVariety (n+1)) :
    letI := coordinateAlgebra X
    Algebra.adjoin (CoordinateBase X) ({coordinateGenerator X} : Set (CoordinateAlgebra X)) = ⊤ := by
  letI := coordinateAlgebra X
  let S := Algebra.adjoin (CoordinateBase X) ({coordinateGenerator X} : Set (CoordinateAlgebra X))
  have hbase (f : Poly n) : Ideal.Quotient.mk X.ideal (MvPolynomial.rename Fin.succ f) ∈ S := by
    change algebraMap (CoordinateBase X) (CoordinateAlgebra X)
      (Ideal.Quotient.mk (partialElimination X.ideal 0) f) ∈ S
    exact S.algebraMap_mem _
  have hgen : coordinateGenerator X ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have hall (F : Poly (n+1)) : Ideal.Quotient.mk X.ideal F ∈ S := by
    induction F using MvPolynomial.induction_on with
    | C c => simpa using hbase (MvPolynomial.C c)
    | add f g hf hg => simpa only [map_add] using S.add_mem hf hg
    | mul_X f j hf =>
      rw [map_mul]
      apply S.mul_mem hf
      cases j using Fin.cases with
      | zero => exact hgen
      | succ j => simpa using hbase (MvPolynomial.X j)
  apply top_unique
  intro z _
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact hall F
theorem coordinateGenerator_eval {n : ℕ} (X : ProjectiveVariety (n+1)) (F : Poly (n+1)) :
    letI := coordinateAlgebra X
    letI : Module (CoordinateBase X) (CoordinateAlgebra X) := (coordinateAlgebra X).toModule
    letI : SMul (CoordinateBase X) (CoordinateAlgebra X) := (coordinateAlgebra X).toSMul
    Polynomial.aeval (coordinateGenerator X)
      ((MvPolynomial.finSuccEquiv ℂ n F).map (Ideal.Quotient.mk (partialElimination X.ideal 0))) =
      Ideal.Quotient.mk X.ideal F := by
  letI := coordinateAlgebra X
  letI : Module (CoordinateBase X) (CoordinateAlgebra X) := (coordinateAlgebra X).toModule
  letI : SMul (CoordinateBase X) (CoordinateAlgebra X) := (coordinateAlgebra X).toSMul
  have hc : (algebraMap (CoordinateBase X) (CoordinateAlgebra X)).comp
      (Ideal.Quotient.mk (partialElimination X.ideal 0)) =
      (Ideal.Quotient.mk X.ideal).comp (MvPolynomial.rename Fin.succ).toRingHom := by
    apply RingHom.ext
    intro f
    exact coordinateInclusion_mk X f
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc]
  have hvar (j : Fin (n+1)) : Polynomial.eval₂
      ((Ideal.Quotient.mk X.ideal).comp (MvPolynomial.rename Fin.succ).toRingHom)
      (coordinateGenerator X) (MvPolynomial.finSuccEquiv ℂ n (MvPolynomial.X j)) =
      Ideal.Quotient.mk X.ideal (MvPolynomial.X j) := by
    cases j using Fin.cases with
    | zero => simp only [MvPolynomial.finSuccEquiv_X_zero, Polynomial.eval₂_X,
        coordinateGenerator]
    | succ j => simp [MvPolynomial.finSuccEquiv_X_succ]
  induction F using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.finSuccEquiv_apply]
  | add f g hf hg => simp only [map_add, Polynomial.eval₂_add, hf, hg]
  | mul_X f j hf =>
    rw [map_mul, Polynomial.eval₂_mul, hf, hvar, map_mul]
set_option maxHeartbeats 800000 in
theorem partialElimination_eq_zero_iff_rank {n : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible)
    (halg : letI := coordinateAlgebra X
      Algebra.IsAlgebraic (CoordinateBase X) (CoordinateAlgebra X)) (j : ℕ) :
    letI := coordinateAlgebra X
    letI : Module (CoordinateBase X) (CoordinateAlgebra X) := (coordinateAlgebra X).toModule
    letI : SMul (CoordinateBase X) (CoordinateAlgebra X) := (coordinateAlgebra X).toSMul
    partialElimination X.ideal j = partialElimination X.ideal 0 ↔
      j < Module.finrank (CoordinateBase X) (CoordinateAlgebra X) := by
  let R := CoordinateBase X
  let A := CoordinateAlgebra X
  letI : X.ideal.IsPrime := hX
  letI : (partialElimination X.ideal 0).IsPrime := partialElimination_zero_isPrime X.ideal hX
  letI := coordinateAlgebra X
  letI : Module R A := (coordinateAlgebra X).toModule
  letI : SMul R A := (coordinateAlgebra X).toSMul
  haveI : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr
    (coordinateInclusion_injective X)
  haveI : Algebra.IsAlgebraic R A := halg
  let a := coordinateGenerator X
  let r := Module.finrank R A
  have ha : Algebra.adjoin R ({a} : Set A) = ⊤ := coordinateAlgebra_adjoin X
  obtain ⟨hminimal, hbound⟩ := monogenic_algebraic_rank_relations R A a ha
  change partialElimination X.ideal j = partialElimination X.ideal 0 ↔ j < r
  constructor
  · intro heq
    by_contra hj
    have hrj : r ≤ j := by omega
    obtain ⟨p, hp, hpdeg, hpcoeff⟩ := hminimal
    obtain ⟨q, hqmap, hqdeg⟩ := Polynomial.exists_natDegree_eq_of_mem_lifts
      (Polynomial.mem_lifts_of_surjective
        (Ideal.Quotient.mk_surjective (I := partialElimination X.ideal 0)) p)
    let G := (MvPolynomial.finSuccEquiv ℂ n).symm q
    have hGq : MvPolynomial.finSuccEquiv ℂ n G = q :=
      (MvPolynomial.finSuccEquiv ℂ n).apply_symm_apply q
    have hGI : G ∈ X.ideal := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [← coordinateGenerator_eval X G, hGq, hqmap]
      exact hp
    have hqrank : q.natDegree = r := hqdeg.trans hpdeg
    have hcoeff : q.coeff r ∈ partialElimination X.ideal r :=
      (mem_partialElimination_iff X.ideal r _).mpr ⟨G, hGI, by
        rw [hGq]
        exact Polynomial.degree_le_of_natDegree_le hqrank.le, by rw [hGq]⟩
    have hcoeff0 : q.coeff r ∈ partialElimination X.ideal 0 := by
      rw [← heq]
      exact partialElimination_mono X.ideal hrj hcoeff
    have hecoeff := congrArg (fun f : Polynomial R => f.coeff r) hqmap
    rw [Polynomial.coeff_map, Ideal.Quotient.eq_zero_iff_mem.mpr hcoeff0] at hecoeff
    exact hpcoeff hecoeff.symm
  · intro hj
    apply le_antisymm _ (partialElimination_mono X.ideal (Nat.zero_le j))
    intro f hf
    by_contra hf0
    obtain ⟨G, hGI, hGdeg, hGcoeff⟩ := (mem_partialElimination_iff X.ideal j f).mp hf
    let q := (MvPolynomial.finSuccEquiv ℂ n G).map (Ideal.Quotient.mk (partialElimination X.ideal 0))
    have hqne : q ≠ 0 := by
      intro hz
      have hc := congrArg (fun f : Polynomial R => f.coeff j) hz
      rw [Polynomial.coeff_map, hGcoeff, Polynomial.coeff_zero] at hc
      exact hf0 (Ideal.Quotient.eq_zero_iff_mem.mp hc)
    have hroot : Polynomial.aeval a q = 0 :=
      (coordinateGenerator_eval X G).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hGI)
    have hrank := hbound q hqne hroot
    have hqdeg : q.natDegree ≤ j :=
      (Polynomial.natDegree_map_le).trans (Polynomial.natDegree_le_of_degree_le hGdeg)
    exact (Nat.not_le_of_gt hj) (hrank.trans hqdeg)
set_option maxHeartbeats 800000 in
theorem coordinateAlgebra_scalarTower {n : ℕ} (X : ProjectiveVariety (n+1)) :
    letI := coordinateAlgebra X
    letI : Module (CoordinateBase X) (CoordinateAlgebra X) := (coordinateAlgebra X).toModule
    letI : SMul (CoordinateBase X) (CoordinateAlgebra X) := (coordinateAlgebra X).toSMul
    IsScalarTower ℂ (CoordinateBase X) (CoordinateAlgebra X) := by
  letI := coordinateAlgebra X
  letI : Module (CoordinateBase X) (CoordinateAlgebra X) := (coordinateAlgebra X).toModule
  letI : SMul (CoordinateBase X) (CoordinateAlgebra X) := (coordinateAlgebra X).toSMul
  exact IsScalarTower.of_algebraMap_eq (R := ℂ) (S := CoordinateBase X)
    (A := CoordinateAlgebra X) fun c => (coordinateInclusion X).commutes c |>.symm
theorem coordinateAlgebra_isAlgebraic {n : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible) (k : ℕ) (hdim : X.dimension = k)
    (himage : (projectiveImage (coordinateProjection n) X).dimension = k)
    (hactual : ∃ x ∈ X.affineCone.points, coordinateProjection n x ≠ 0) :
    letI := coordinateAlgebra X
    Algebra.IsAlgebraic (CoordinateBase X) (CoordinateAlgebra X) := by
  let R := CoordinateBase X
  let A := CoordinateAlgebra X
  let Y := projectiveImage (coordinateProjection n) X
  letI : X.ideal.IsPrime := hX
  letI : (partialElimination X.ideal 0).IsPrime := partialElimination_zero_isPrime X.ideal hX
  letI := coordinateAlgebra X
  letI : Module R A := (coordinateAlgebra X).toModule
  letI : SMul R A := (coordinateAlgebra X).toSMul
  haveI : IsScalarTower ℂ R A := coordinateAlgebra_scalarTower X
  haveI : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr
    (coordinateInclusion_injective X)
  have hI : Y.ideal = partialElimination X.ideal 0 := coordinateImage_ideal X hX hactual
  have hY : Y.IsIrreducible := by
    change Y.ideal.IsPrime
    rw [hI]
    infer_instance
  letI : Y.ideal.IsPrime := hY
  have hR : Algebra.trdeg ℂ R = ((k+1 : ℕ) : Cardinal) := by
    change Algebra.trdeg ℂ (Poly n ⧸ partialElimination X.ideal 0) = _
    rw [← hI, ← GenericFiber.affineDimension_eq_trdeg]
    change ((Y.affineCone.dimension : ℕ) : Cardinal) = _
    rw [ProjectiveVariety.dimension_cone Y (ProjectiveFamily.irreducible_points_nonempty Y hY), himage]
  have hA : Algebra.trdeg ℂ A = ((k+1 : ℕ) : Cardinal) := by
    change Algebra.trdeg ℂ (Poly (n+1) ⧸ X.ideal) = _
    rw [← GenericFiber.affineDimension_eq_trdeg]
    change ((X.affineCone.dimension : ℕ) : Cardinal) = _
    rw [ProjectiveVariety.dimension_cone X (ProjectiveFamily.irreducible_points_nonempty X hX), hdim]
  exact algebraic_of_equal_finite_trdeg ℂ R A (k+1) hR hA
def coneFiberProjectiveEquiv {a b : ℕ} (X : ProjectiveVariety a)
    (φ : LinearProjection a b) (y : Point b) (hy : y ≠ 0) :
    {x : Point a // x ∈ X.affineCone.points ∧ φ x = y} ≃
      projectiveFiber φ X (Projectivization.mk ℂ y hy) := by
  let toProj (x : {x : Point a // x ∈ X.affineCone.points ∧ φ x = y}) :
      projectiveFiber φ X (Projectivization.mk ℂ y hy) := by
    have hx : x.1 ≠ 0 := by intro h; exact hy (x.2.2.symm.trans (by rw [h, map_zero]))
    let q := Projectivization.mk ℂ x.1 hx
    refine ⟨q, (ProjectiveVariety.mem_points_mk_iff X x.1 hx).mpr x.2.1, ?_⟩
    obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ x.1 hx
    change (u : ℂ) • x.1 = q.rep at hu
    have hφ : φ q.rep = (u : ℂ) • y := by rw [← hu, map_smul, x.2.2]
    have hφne : φ q.rep ≠ 0 := by rw [hφ]; exact smul_ne_zero (Units.ne_zero u) hy
    refine ⟨hφne, ?_⟩
    change Projectivization.mk ℂ (φ q.rep) hφne = Projectivization.mk ℂ y hy
    exact (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨u, hφ.symm⟩
  apply Equiv.ofBijective toProj
  constructor
  · intro x w h
    have hm := congrArg Subtype.val h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ x.1 w.1 _ _).mp hm
    have hcy : c • y = y := by
      simpa only [map_smul, w.2.2, x.2.2] using congrArg φ hc
    have hc1 : c = 1 := smul_left_injective ℂ hy (hcy.trans (one_smul ℂ y).symm)
    apply Subtype.ext
    rw [hc1, one_smul] at hc
    exact hc.symm
  · intro q
    obtain ⟨hqX, hφq, hmap⟩ := q.2
    change Projectivization.mk ℂ (φ q.1.rep) hφq = Projectivization.mk ℂ y hy at hmap
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ y (φ q.1.rep) hy hφq).mp hmap.symm
    have hc0 : c ≠ 0 := by intro hz; rw [hz, zero_smul] at hc; exact hy hc.symm
    have hqcone : q.1.rep ∈ X.affineCone.points :=
      (ProjectiveVariety.mem_points_mk_iff X q.1.rep q.1.rep_nonzero).mp
        (by simpa only [Projectivization.mk_rep] using hqX)
    let x : {x : Point a // x ∈ X.affineCone.points ∧ φ x = y} :=
      ⟨c • q.1.rep, cone_smul_mem X q.1.rep hqcone c, by rw [map_smul, hc]⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    change Projectivization.mk ℂ (c • q.1.rep) _ = q.1
    exact ((Projectivization.mk_eq_mk_iff' ℂ _ q.1.rep _ q.1.rep_nonzero).mpr
      ⟨c, rfl⟩).trans (Projectivization.mk_rep q.1)
def coordinateBasePoint {n : ℕ} (X : ProjectiveVariety (n+1)) (y : Point n)
    (hy : ∀ f ∈ partialElimination X.ideal 0, MvPolynomial.aeval y f = 0) :
    CoordinateBase X →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ (partialElimination X.ideal 0) (MvPolynomial.aeval y) hy
def coordinateHomEquivFiber {n : ℕ} (X : ProjectiveVariety (n+1)) (y : Point n)
    (hy : ∀ f ∈ partialElimination X.ideal 0, MvPolynomial.aeval y f = 0) :
    letI := coordinateAlgebra X
    letI : Module (CoordinateBase X) (CoordinateAlgebra X) := (coordinateAlgebra X).toModule
    letI : SMul (CoordinateBase X) (CoordinateAlgebra X) := (coordinateAlgebra X).toSMul
    letI := (coordinateBasePoint X y hy).toRingHom.toAlgebra
    letI : Module (CoordinateBase X) ℂ := (coordinateBasePoint X y hy).toRingHom.toAlgebra.toModule
    letI : SMul (CoordinateBase X) ℂ := (coordinateBasePoint X y hy).toRingHom.toAlgebra.toSMul
    (CoordinateAlgebra X →ₐ[CoordinateBase X] ℂ) ≃
      {x : Point (n+1) // x ∈ X.affineCone.points ∧ coordinateProjection n x = y} := by
  let R := CoordinateBase X
  let A := CoordinateAlgebra X
  letI := coordinateAlgebra X
  letI : Module R A := (coordinateAlgebra X).toModule
  letI : SMul R A := (coordinateAlgebra X).toSMul
  haveI : IsScalarTower ℂ R A := coordinateAlgebra_scalarTower X
  letI := (coordinateBasePoint X y hy).toRingHom.toAlgebra
  letI : Module R ℂ := (coordinateBasePoint X y hy).toRingHom.toAlgebra.toModule
  letI : SMul R ℂ := (coordinateBasePoint X y hy).toRingHom.toAlgebra.toSMul
  haveI : IsScalarTower ℂ R ℂ := IsScalarTower.of_algHom (coordinateBasePoint X y hy)
  let point (h : A →ₐ[R] ℂ) : Point (n+1) :=
    fun i => h (Ideal.Quotient.mk X.ideal (MvPolynomial.X i))
  have hpoint (h : A →ₐ[R] ℂ) : MvPolynomial.aeval (point h) =
      (h.restrictScalars ℂ).comp (Ideal.Quotient.mkₐ ℂ X.ideal) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rfl
  let fromPoint (x : {x : Point (n+1) // x ∈ X.affineCone.points ∧ coordinateProjection n x = y}) :
      A →ₐ[R] ℂ :=
    { __ := (Ideal.Quotient.liftₐ X.ideal (MvPolynomial.aeval x.1) x.2.1).toRingHom
      commutes' r := by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
        change (Ideal.Quotient.liftₐ X.ideal (MvPolynomial.aeval x.1) x.2.1)
          (coordinateInclusion X (Ideal.Quotient.mk (partialElimination X.ideal 0) f)) =
          coordinateBasePoint X y hy (Ideal.Quotient.mk (partialElimination X.ideal 0) f)
        rw [coordinateInclusion_mk]
        simp only [coordinateBasePoint, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk,
          ]
        change MvPolynomial.eval x.1 (MvPolynomial.rename Fin.succ f) = MvPolynomial.eval y f
        rw [MvPolynomial.eval_rename]
        have htail : (fun j => x.1 j.succ) = y := x.2.2
        change x.1 ∘ Fin.succ = y at htail
        rw [htail] }
  refine
    { toFun := fun h => ⟨point h, ?_⟩
      invFun := fromPoint
      left_inv := ?_
      right_inv := ?_ }
  · constructor
    · intro f hf
      change f ∈ X.ideal at hf
      change MvPolynomial.aeval (point h) f = 0
      rw [hpoint, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
    · funext j
      change h (Ideal.Quotient.mk X.ideal (MvPolynomial.X j.succ)) = y j
      have hc := h.commutes (Ideal.Quotient.mk (partialElimination X.ideal 0) (MvPolynomial.X j))
      change h (coordinateInclusion X (Ideal.Quotient.mk (partialElimination X.ideal 0)
        (MvPolynomial.X j))) = MvPolynomial.aeval y (MvPolynomial.X j) at hc
      simpa only [coordinateInclusion_mk, MvPolynomial.rename_X, MvPolynomial.aeval_X] using hc
  · intro h
    apply AlgHom.ext
    intro z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    change (Ideal.Quotient.liftₐ X.ideal (MvPolynomial.aeval (point h)) _)
      (Ideal.Quotient.mk X.ideal f) = _
    erw [Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk, hpoint]
    rfl
  · intro x
    apply Subtype.ext
    funext i
    change (Ideal.Quotient.liftₐ X.ideal (MvPolynomial.aeval x.1) x.2.1)
      (Ideal.Quotient.mk X.ideal (MvPolynomial.X i)) = x.1 i
    erw [Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
    exact MvPolynomial.aeval_X x.1 i
theorem coordinate_genericDegree_eq_rank {n : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible) (k : ℕ) (hdim : X.dimension = k)
    (himage : (projectiveImage (coordinateProjection n) X).dimension = k) (r : ℕ)
    (hr : GenericallyFiniteProjectiveDegree (coordinateProjection n) X r) :
    coordinateRank X = r := by
  obtain ⟨_, G, D, hGhom, hGnot, hGfib⟩ := hr
  have hactual := projectiveImage_actual X (coordinateProjection n) G hGnot
  let R := CoordinateBase X
  let A := CoordinateAlgebra X
  let Y := projectiveImage (coordinateProjection n) X
  letI : X.ideal.IsPrime := hX
  letI : (partialElimination X.ideal 0).IsPrime := partialElimination_zero_isPrime X.ideal hX
  letI := coordinateAlgebra X
  letI : Module R A := (coordinateAlgebra X).toModule
  letI : SMul R A := (coordinateAlgebra X).toSMul
  haveI : IsScalarTower ℂ R A := coordinateAlgebra_scalarTower X
  haveI : Module.IsTorsionFree R A := Module.isTorsionFree_iff_algebraMap_injective.mpr
    (coordinateInclusion_injective X)
  haveI : Algebra.FiniteType R A := Algebra.FiniteType.of_restrictScalars_finiteType ℂ R A
  haveI : Algebra.IsAlgebraic R A := coordinateAlgebra_isAlgebraic X hX k hdim himage hactual
  haveI : CharZero R := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  obtain ⟨g, hg, _, hcount⟩ := algebraic_field_hom_fibers_rank R A
  obtain ⟨H, hH⟩ := Ideal.Quotient.mk_surjective g
  have hHnot : H ∉ partialElimination X.ideal 0 := by
    intro h
    exact hg (hH.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr h))
  have hI : Y.ideal = partialElimination X.ideal 0 := coordinateImage_ideal X hX hactual
  have hY : Y.IsIrreducible := by
    change Y.ideal.IsPrime
    rw [hI]
    infer_instance
  have hHY : H ∉ Y.ideal := by rwa [hI]
  obtain ⟨q, hq⟩ := ProjectiveFamily.irreducible_points_nonempty Y hY
  obtain ⟨j, hj⟩ := exists_nonzero_coordinate q
  have hqcone : q.rep ∈ Y.affineCone.points :=
    (ProjectiveVariety.mem_points_mk_iff Y q.rep q.rep_nonzero).mp
      (by simpa only [Projectivization.mk_rep] using hq)
  have hjY : MvPolynomial.X j ∉ Y.ideal := by
    intro h
    exact hj (by simpa only [MvPolynomial.aeval_X] using hqcone (MvPolynomial.X j) h)
  have hFnot : H * G * MvPolynomial.X j ∉ Y.ideal := by
    intro h
    rcases hY.mem_or_mem h with hHG | hj
    · exact (hY.mem_or_mem hHG).elim hHY hGnot
    · exact hjY hj
  obtain ⟨y, hyY, hyF⟩ : ∃ y ∈ Y.affineCone.points,
      MvPolynomial.eval y (H * G * MvPolynomial.X j) ≠ 0 := by
    by_contra h
    push Not at h
    apply hFnot
    change H * G * MvPolynomial.X j ∈ Y.affineCone.ideal
    rw [← AffineVariety.vanishingIdeal_points]
    intro y hy
    simpa only [MvPolynomial.aeval_eq_eval] using h y hy
  have hyHGj : (MvPolynomial.eval y H * MvPolynomial.eval y G) * y j ≠ 0 := by
    simpa only [map_mul, MvPolynomial.eval_X] using hyF
  have hyH : MvPolynomial.eval y H ≠ 0 := (mul_ne_zero_iff.mp
    (mul_ne_zero_iff.mp hyHGj).1).1
  have hyG : MvPolynomial.eval y G ≠ 0 := (mul_ne_zero_iff.mp
    (mul_ne_zero_iff.mp hyHGj).1).2
  have hy0 : y ≠ 0 := by
    intro h
    exact (mul_ne_zero_iff.mp hyHGj).2 (congrFun h j)
  have hy : ∀ f ∈ partialElimination X.ideal 0, MvPolynomial.aeval y f = 0 := by
    intro f hf
    exact hyY f (by change f ∈ Y.ideal; rwa [hI])
  letI := (coordinateBasePoint X y hy).toRingHom.toAlgebra
  letI : Module R ℂ := (coordinateBasePoint X y hy).toRingHom.toAlgebra.toModule
  letI : SMul R ℂ := (coordinateBasePoint X y hy).toRingHom.toAlgebra.toSMul
  have hgval : algebraMap R ℂ g ≠ 0 := by
    change coordinateBasePoint X y hy g ≠ 0
    rw [← hH]
    exact hyH
  obtain ⟨hfinite, hcard⟩ := hcount ℂ hgval
  letI := hfinite
  let e := (coordinateHomEquivFiber X y hy).trans
    (coneFiberProjectiveEquiv X (coordinateProjection n) y hy0)
  haveI : Finite (projectiveFiber (coordinateProjection n) X (Projectivization.mk ℂ y hy0)) :=
    Finite.of_equiv _ e
  have hprojcount : (projectiveFiber (coordinateProjection n) X
      (Projectivization.mk ℂ y hy0)).ncard = coordinateRank X :=
    (Nat.card_congr e.symm).trans hcard
  have hyproj : Projectivization.mk ℂ y hy0 ∈ Y.points :=
    (ProjectiveVariety.mem_points_mk_iff Y y hy0).mpr hyY
  have hyGrep : MvPolynomial.eval (Projectivization.mk ℂ y hy0).rep G ≠ 0 := by
    exact fun h => hyG ((Bridges.homogeneous_eval_zero_mk_iff G hGhom y hy0).mp h)
  exact hprojcount.symm.trans (hGfib _ hyproj hyGrep).2
theorem coordinate_projection_point {n : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible) (k : ℕ) (hk : 1 ≤ k) (hdim : X.dimension = k)
    (himage : (projectiveImage (coordinateProjection n) X).dimension = k) (r : ℕ)
    (hr : GenericallyFiniteProjectiveDegree (coordinateProjection n) X r) :
    (r : ℚ) * (projectiveImage (coordinateProjection n) X).degree =
      X.degree - (X.affineChart 0).multiplicity (0 : Point n) := by
  have hrank := coordinate_genericDegree_eq_rank X hX k hdim himage r hr
  obtain ⟨_, G, _, _, hG, _⟩ := hr
  have hactual := projectiveImage_actual X (coordinateProjection n) G hG
  have halg := coordinateAlgebra_isAlgebraic X hX k hdim himage hactual
  obtain ⟨s, hs⟩ := partialElimination_stabilizes X.ideal
  apply coordinate_degree_of_elimination_threshold X hX k hk hdim himage hactual (max s r) r
    (hs (max s r) (le_max_left s r)) (le_max_right s r)
  intro i
  have ht := partialElimination_eq_zero_iff_rank X hX halg i
  change partialElimination X.ideal i = partialElimination X.ideal 0 ↔ i < coordinateRank X at ht
  rwa [hrank] at ht
theorem linearPullback_eval {a b : ℕ} (φ : LinearProjection a b)
    (x : Point a) (f : Poly b) :
    MvPolynomial.eval x (linearPullback φ f) = MvPolynomial.eval (φ x) f := by
  change MvPolynomial.aeval x (MvPolynomial.aeval (linearCoordinate φ) f) = _
  rw [MvPolynomial.comp_aeval_apply]
  have h : (fun j => MvPolynomial.aeval x (linearCoordinate φ j)) = φ x := by
    funext j
    exact TrackA.linearCoordinate_eval φ x j
  rw [h, MvPolynomial.aeval_eq_eval]
theorem linearPullback_eq_affine {a b : ℕ} (φ : LinearProjection a b) :
    linearPullback φ =
      AffineProjection.pullback (⟨φ, 0⟩ : AffineProjection a b) := by
  ext j
  simp [linearPullback, AffineProjection.pullback]
theorem linearPullback_homogeneous {a b d : ℕ} (φ : LinearProjection a b)
    (f : Poly b) (hf : f.IsHomogeneous d) : (linearPullback φ f).IsHomogeneous d := by
  change (MvPolynomial.aeval (linearCoordinate φ) f).IsHomogeneous d
  simpa only [one_mul] using hf.aeval (linearCoordinate φ)
    (TrackA.linearCoordinate_homogeneous φ)
def polynomialLinearEquiv {n : ℕ} (e : Point n ≃ₗ[ℂ] Point n) :
    Poly n ≃ₐ[ℂ] Poly n where
  __ := linearPullback e.toLinearMap
  invFun := linearPullback e.symm.toLinearMap
  left_inv f := by
    apply MvPolynomial.funext
    intro x
    change MvPolynomial.eval x (linearPullback e.symm.toLinearMap
      (linearPullback e.toLinearMap f)) = MvPolynomial.eval x f
    rw [linearPullback_eval, linearPullback_eval]
    simp only [LinearEquiv.coe_coe, e.apply_symm_apply]
  right_inv f := by
    apply MvPolynomial.funext
    intro x
    change MvPolynomial.eval x (linearPullback e.toLinearMap
      (linearPullback e.symm.toLinearMap f)) = MvPolynomial.eval x f
    rw [linearPullback_eval, linearPullback_eval]
    simp only [LinearEquiv.coe_coe, e.symm_apply_apply]
@[simp] theorem polynomialLinearEquiv_apply {n : ℕ} (e : Point n ≃ₗ[ℂ] Point n)
    (f : Poly n) : polynomialLinearEquiv e f = linearPullback e.toLinearMap f := rfl
@[simp] theorem polynomialLinearEquiv_symm_apply {n : ℕ} (e : Point n ≃ₗ[ℂ] Point n)
    (f : Poly n) : (polynomialLinearEquiv e).symm f = linearPullback e.symm.toLinearMap f := rfl
theorem linearEquiv_image_ideal {n : ℕ} (X : ProjectiveVariety n)
    (hX : X.IsIrreducible) (e : Point n ≃ₗ[ℂ] Point n) :
    (projectiveImage e.toLinearMap X).ideal =
      X.ideal.comap (polynomialLinearEquiv e).toRingHom := by
  obtain ⟨q, hq⟩ := ProjectiveFamily.irreducible_points_nonempty X hX
  have hx := (ProjectiveVariety.mem_points_mk_iff X q.rep q.rep_nonzero).mp
    (by simpa only [Projectivization.mk_rep] using hq)
  have he : e q.rep ≠ 0 := fun h => q.rep_nonzero (e.injective (h.trans e.map_zero.symm))
  change (projectiveImage e.toLinearMap X).ideal = X.ideal.comap (linearPullback e.toLinearMap).toRingHom
  simpa only [← linearPullback_eq_affine] using
    projectiveImage_ideal X hX e.toLinearMap ⟨q.rep, hx, he⟩
theorem linearEquiv_image_irreducible {n : ℕ} (X : ProjectiveVariety n)
    (hX : X.IsIrreducible) (e : Point n ≃ₗ[ℂ] Point n) :
    (projectiveImage e.toLinearMap X).IsIrreducible := by
  change (projectiveImage e.toLinearMap X).ideal.IsPrime
  rw [linearEquiv_image_ideal X hX e]
  letI : X.ideal.IsPrime := hX
  infer_instance
theorem linearPullback_aeval {a b : ℕ} (φ : LinearProjection a b)
    (x : Point a) (f : Poly b) :
    MvPolynomial.aeval x (linearPullback φ f) = MvPolynomial.aeval (φ x) f := by
  change MvPolynomial.eval x (linearPullback φ f) = MvPolynomial.eval (φ x) f
  exact linearPullback_eval φ x f
theorem polynomialEquiv_zeroLocus_comap {n : ℕ} (I : Ideal (Poly n))
    (P : Poly n ≃ₐ[ℂ] Poly n) (x y : Point n)
    (heval : ∀ f, MvPolynomial.aeval x (P f) = MvPolynomial.aeval y f) :
    y ∈ MvPolynomial.zeroLocus ℂ (I.comap P.toRingHom) ↔
      x ∈ MvPolynomial.zeroLocus ℂ I := by
  constructor
  · intro hx f hf
    have hg : P.symm f ∈ I.comap P.toRingHom := by
      change P (P.symm f) ∈ I
      rw [P.apply_symm_apply]
      exact hf
    calc
      MvPolynomial.aeval x f = MvPolynomial.aeval x (P (P.symm f)) :=
        congrArg (fun g : Poly n => MvPolynomial.aeval x g) (P.apply_symm_apply f).symm
      _ = MvPolynomial.aeval y (P.symm f) := heval _
      _ = 0 := hx _ hg
  · intro hx f hf
    exact (heval f).symm.trans (hx _ hf)
theorem linearEquiv_zeroLocus_comap {n : ℕ} (I : Ideal (Poly n))
    (e : Point n ≃ₗ[ℂ] Point n) (x : Point n) :
    e x ∈ MvPolynomial.zeroLocus ℂ (I.comap (linearPullback e.toLinearMap).toRingHom) ↔
      x ∈ MvPolynomial.zeroLocus ℂ I :=
  polynomialEquiv_zeroLocus_comap I (polynomialLinearEquiv e) x (e x)
    (linearPullback_aeval e.toLinearMap x)
theorem linearEquiv_cone_mem {n : ℕ} (X : ProjectiveVariety n)
    (hX : X.IsIrreducible) (e : Point n ≃ₗ[ℂ] Point n) (x : Point n) :
    e x ∈ (projectiveImage e.toLinearMap X).affineCone.points ↔ x ∈ X.affineCone.points := by
  have hI := linearEquiv_image_ideal X hX e
  change (projectiveImage e.toLinearMap X).ideal =
    X.ideal.comap (linearPullback e.toLinearMap).toRingHom at hI
  change e x ∈ MvPolynomial.zeroLocus ℂ (projectiveImage e.toLinearMap X).ideal ↔
    x ∈ MvPolynomial.zeroLocus ℂ X.ideal
  rw [hI]
  exact linearEquiv_zeroLocus_comap X.ideal e x
def projectionCoordinates {n : ℕ} (i : Fin (n+1)) (φ : LinearProjection (n+1) n) :
    Point (n+1) →ₗ[ℂ] Point (n+1) where
  toFun x := Fin.cons (x i) (φ x)
  map_add' _ _ := by ext j; cases j using Fin.cases <;> simp
  map_smul' _ _ := by ext j; cases j using Fin.cases <;> simp
theorem projectionCoordinates_injective {n : ℕ} (p : ProjectivePoint (n+1))
    (i : Fin (n+1)) (hi : p.rep i ≠ 0) (φ : LinearProjection (n+1) n)
    (hkernel : LinearMap.ker φ = p.submodule) :
    Function.Injective (projectionCoordinates i φ) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro x hx
  change Fin.cons (α := fun _ => ℂ) (x i) (φ x) = 0 at hx
  have hxi : x i = 0 := by
    simpa only [Fin.cons_zero, Pi.zero_apply]
      using congrFun hx (0 : Fin (n+1))
  have hφx : φ x = 0 := by
    funext j
    simpa only [Fin.cons_succ, Pi.zero_apply]
      using congrFun hx j.succ
  have hspan : x ∈ ℂ ∙ p.rep := by
    rw [← Projectivization.submodule_eq, ← hkernel]
    exact hφx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
  have hc0 : c = 0 := by
    have hz : c * p.rep i = 0 := by
      simpa only [Pi.smul_apply, smul_eq_mul, hxi] using congrFun hc i
    exact (mul_eq_zero.mp hz).resolve_right hi
  change x = 0
  rw [← hc, hc0, zero_smul]
def projectionCoordinateEquiv {n : ℕ} (p : ProjectivePoint (n+1))
    (i : Fin (n+1)) (hi : p.rep i ≠ 0) (φ : LinearProjection (n+1) n)
    (hkernel : LinearMap.ker φ = p.submodule) : Point (n+1) ≃ₗ[ℂ] Point (n+1) :=
  LinearEquiv.ofBijective (projectionCoordinates i φ)
    ⟨projectionCoordinates_injective p i hi φ hkernel,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
        (projectionCoordinates_injective p i hi φ hkernel)⟩
theorem linearEquiv_image_hilbert {n : ℕ} (X : ProjectiveVariety n)
    (hX : X.IsIrreducible) (e : Point n ≃ₗ[ℂ] Point n) (D : ℕ) :
    (projectiveImage e.toLinearMap X).hilbert D = X.hilbert D := by
  let Y := projectiveImage e.toLinearMap X
  let P := polynomialLinearEquiv e
  have hI : X.ideal = Y.ideal.map P.toRingHom := by
    rw [linearEquiv_image_ideal X hX e]
    exact (Ideal.map_comap_of_surjective P.toRingHom P.surjective X.ideal).symm
  let Q := Ideal.quotientEquivAlg Y.ideal X.ideal P hI
  have hmap : (Y.restrictionSpace D).map Q.toLinearMap = X.restrictionSpace D := by
    ext q
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨f, hf, hfz⟩ := Submodule.mem_map.mp hz
      refine Submodule.mem_map.mpr ⟨P f, linearPullback_homogeneous e.toLinearMap f hf, ?_⟩
      change Ideal.Quotient.mk X.ideal (P f) = Q z
      rw [← hfz]
      rfl
    · rintro ⟨f, hf, rfl⟩
      refine Submodule.mem_map.mpr ⟨Ideal.Quotient.mk Y.ideal (P.symm f), ?_, ?_⟩
      · exact Submodule.mem_map.mpr ⟨P.symm f,
          linearPullback_homogeneous e.symm.toLinearMap f hf, rfl⟩
      · change Ideal.Quotient.mk X.ideal (P (P.symm f)) = Ideal.Quotient.mk X.ideal f
        rw [P.apply_symm_apply]
  exact (Q.toLinearEquiv.ofSubmodules _ _ hmap).finrank_eq
theorem linearEquiv_image_hilbertPolynomial {n : ℕ} (X : ProjectiveVariety n)
    (hX : X.IsIrreducible) (e : Point n ≃ₗ[ℂ] Point n) :
    (projectiveImage e.toLinearMap X).hilbertPolynomial = X.hilbertPolynomial := by
  apply OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
  obtain ⟨NX, hNX⟩ := X.hilbert_eventually
  obtain ⟨NY, hNY⟩ := (projectiveImage e.toLinearMap X).hilbert_eventually
  filter_upwards [Filter.eventually_gt_atTop (max NX NY)] with D hD
  rw [← hNX D (lt_of_le_of_lt (le_max_left _ _) hD),
    ← hNY D (lt_of_le_of_lt (le_max_right _ _) hD), linearEquiv_image_hilbert X hX e]
theorem linearEquiv_image_dimension {n : ℕ} (X : ProjectiveVariety n)
    (hX : X.IsIrreducible) (e : Point n ≃ₗ[ℂ] Point n) :
    (projectiveImage e.toLinearMap X).dimension = X.dimension := by
  unfold ProjectiveVariety.dimension
  rw [linearEquiv_image_hilbertPolynomial X hX e]
theorem linearEquiv_image_degree {n : ℕ} (X : ProjectiveVariety n)
    (hX : X.IsIrreducible) (e : Point n ≃ₗ[ℂ] Point n) :
    (projectiveImage e.toLinearMap X).degree = X.degree := by
  change (projectiveImage e.toLinearMap X).hilbertPolynomial.coeff
      (projectiveImage e.toLinearMap X).dimension *
      ((projectiveImage e.toLinearMap X).dimension.factorial : ℚ) =
    X.hilbertPolynomial.coeff X.dimension * (X.dimension.factorial : ℚ)
  rw [linearEquiv_image_hilbertPolynomial X hX e, linearEquiv_image_dimension X hX e]
theorem linearEquiv_projectiveImage_comp {a b : ℕ} (X : ProjectiveVariety a)
    (hX : X.IsIrreducible) (e : Point a ≃ₗ[ℂ] Point a)
    (ψ φ : LinearProjection a b) (hcomp : ∀ x, ψ (e x) = φ x)
    (hactual : ∃ x ∈ X.affineCone.points, φ x ≠ 0) :
    projectiveImage ψ (projectiveImage e.toLinearMap X) = projectiveImage φ X := by
  let Y := projectiveImage e.toLinearMap X
  have hY := linearEquiv_image_irreducible X hX e
  have hactualY : ∃ x ∈ Y.affineCone.points, ψ x ≠ 0 := by
    obtain ⟨x, hx, hφx⟩ := hactual
    exact ⟨e x, (linearEquiv_cone_mem X hX e x).mpr hx, by rwa [hcomp]⟩
  have hpb : (polynomialLinearEquiv e).toRingHom.comp
      (linearPullback ψ).toRingHom = (linearPullback φ).toRingHom := by
    apply RingHom.ext
    intro f
    apply MvPolynomial.funext
    intro x
    change MvPolynomial.eval x (linearPullback e.toLinearMap (linearPullback ψ f)) =
      MvPolynomial.eval x (linearPullback φ f)
    rw [linearPullback_eval, linearPullback_eval, linearPullback_eval]
    change MvPolynomial.eval (ψ (e x)) f = _
    rw [hcomp]
  apply ProjectiveVariety.ext
  rw [projectiveImage_ideal Y hY ψ hactualY,
    projectiveImage_ideal X hX φ hactual, ← linearPullback_eq_affine,
    ← linearPullback_eq_affine, linearEquiv_image_ideal X hX e,
    Ideal.comap_comap, hpb]
def linearEquiv_coneFiberEquiv {a b : ℕ} (X : ProjectiveVariety a)
    (hX : X.IsIrreducible) (e : Point a ≃ₗ[ℂ] Point a)
    (ψ φ : LinearProjection a b) (hcomp : ∀ x, ψ (e x) = φ x) (y : Point b) :
    {x : Point a // x ∈ X.affineCone.points ∧ φ x = y} ≃
      {x : Point a // x ∈ (projectiveImage e.toLinearMap X).affineCone.points ∧ ψ x = y} where
  toFun x := ⟨e x.1, (linearEquiv_cone_mem X hX e x.1).mpr x.2.1,
    (hcomp x.1).trans x.2.2⟩
  invFun x := ⟨e.symm x.1,
    (linearEquiv_cone_mem X hX e (e.symm x.1)).mp (by simpa only [e.apply_symm_apply] using x.2.1),
    by rw [← hcomp, e.apply_symm_apply]; exact x.2.2⟩
  left_inv x := by apply Subtype.ext; exact e.symm_apply_apply x.1
  right_inv x := by apply Subtype.ext; exact e.apply_symm_apply x.1
def linearEquiv_projectiveFiberEquiv {a b : ℕ} (X : ProjectiveVariety a)
    (hX : X.IsIrreducible) (e : Point a ≃ₗ[ℂ] Point a)
    (ψ φ : LinearProjection a b) (hcomp : ∀ x, ψ (e x) = φ x) (z : ProjectivePoint b) :
    projectiveFiber φ X z ≃ projectiveFiber ψ (projectiveImage e.toLinearMap X) z := by
  simpa only [Projectivization.mk_rep] using
    (coneFiberProjectiveEquiv X φ z.rep z.rep_nonzero).symm.trans
      ((linearEquiv_coneFiberEquiv X hX e ψ φ hcomp z.rep).trans
        (coneFiberProjectiveEquiv (projectiveImage e.toLinearMap X) ψ z.rep z.rep_nonzero))
theorem linearEquiv_genericDegree {a b : ℕ} (X : ProjectiveVariety a)
    (hX : X.IsIrreducible) (e : Point a ≃ₗ[ℂ] Point a)
    (ψ φ : LinearProjection a b) (hcomp : ∀ x, ψ (e x) = φ x) (r : ℕ)
    (hr : GenericallyFiniteProjectiveDegree φ X r) :
    GenericallyFiniteProjectiveDegree ψ (projectiveImage e.toLinearMap X) r := by
  obtain ⟨hrpos, G, D, hhom, hGnot, hGfib⟩ := hr
  have hactual := projectiveImage_actual X φ G hGnot
  have himage := linearEquiv_projectiveImage_comp X hX e ψ φ hcomp hactual
  refine ⟨hrpos, G, D, hhom, by rwa [himage], ?_⟩
  intro z hz hG
  rw [himage] at hz
  obtain ⟨hfin, hcard⟩ := hGfib z hz hG
  letI := hfin.to_subtype
  let E := linearEquiv_projectiveFiberEquiv X hX e ψ φ hcomp z
  haveI : Finite (projectiveFiber ψ (projectiveImage e.toLinearMap X) z) :=
    Finite.of_equiv _ E
  exact ⟨Set.toFinite _, (Nat.card_congr E.symm).trans hcard⟩
theorem chartPoint_mem_iff {n : ℕ} (X : ProjectiveVariety (n+1))
    (i : Fin (n+1)) (z : Point n) :
    z ∈ (X.affineChart i).points ↔ Fin.insertNth i 1 z ∈ X.affineCone.points := by
  constructor
  · intro hz f hf
    have hmap : chartPullback i f ∈ (X.affineChart i).ideal := by
      rw [affineChart_ideal_exact]
      exact Ideal.mem_map_of_mem _ hf
    have he := hz _ hmap
    change MvPolynomial.eval z (chartPullback i f) = 0 at he
    simpa only [chartPullback_eval, MvPolynomial.aeval_eq_eval] using he
  · intro hz
    simpa only [Fin.insertNth_apply_succAbove] using
      chart_points_from_cone X i (Fin.insertNth i 1 z) hz (by simp)
def chartForwardPullback {n : ℕ} (i : Fin (n+1)) (φ : LinearProjection (n+1) n) :
    Poly n →ₐ[ℂ] Poly n := (chartPullback i).comp (linearPullback φ)
def chartInversePullback {n : ℕ} (i : Fin (n+1))
    (e : Point (n+1) ≃ₗ[ℂ] Point (n+1)) : Poly n →ₐ[ℂ] Poly n :=
  (chartPullback 0).comp ((linearPullback e.symm.toLinearMap).comp
    (MvPolynomial.rename i.succAbove))
theorem chartForwardPullback_eval {n : ℕ} (i : Fin (n+1))
    (φ : LinearProjection (n+1) n) (z : Point n) (f : Poly n) :
    MvPolynomial.eval z (chartForwardPullback i φ f) =
      MvPolynomial.eval (φ (Fin.insertNth i 1 z)) f := by
  change MvPolynomial.eval z (chartPullback i (linearPullback φ f)) = _
  rw [chartPullback_eval, linearPullback_eval]
theorem chartInversePullback_eval {n : ℕ} (i : Fin (n+1))
    (e : Point (n+1) ≃ₗ[ℂ] Point (n+1)) (w : Point n) (f : Poly n) :
    MvPolynomial.eval w (chartInversePullback i e f) =
      MvPolynomial.eval (fun j => e.symm (Fin.cons 1 w) (i.succAbove j)) f := by
  change MvPolynomial.eval w (chartPullback 0
    (linearPullback e.symm.toLinearMap (MvPolynomial.rename i.succAbove f))) = _
  rw [chartPullback_eval, Fin.insertNth_zero', linearPullback_eval, MvPolynomial.eval_rename]
  rfl
theorem chartTransport_inverse_normalization {n : ℕ} (i : Fin (n+1))
    (e : Point (n+1) ≃ₗ[ℂ] Point (n+1)) (φ : LinearProjection (n+1) n)
    (he : ∀ x, e x = Fin.cons (x i) (φ x)) (w : Point n) :
    Fin.insertNth i 1 (fun j => e.symm (Fin.cons 1 w) (i.succAbove j)) =
      e.symm (Fin.cons 1 w) := by
  have h := congrFun (he (e.symm (Fin.cons 1 w))) 0
  rw [e.apply_symm_apply] at h
  change 1 = e.symm (Fin.cons 1 w) i at h
  exact Fin.insertNth_eq_iff.mpr ⟨h, rfl⟩
theorem chartTransport_forward_normalization {n : ℕ} (i : Fin (n+1))
    (e : Point (n+1) ≃ₗ[ℂ] Point (n+1)) (φ : LinearProjection (n+1) n)
    (he : ∀ x, e x = Fin.cons (x i) (φ x)) (z : Point n) :
    e (Fin.insertNth i 1 z) = Fin.cons 1 (φ (Fin.insertNth i 1 z)) := by
  rw [he]
  simp only [Fin.insertNth_apply_same]
theorem chartTransport_forward_inverse {n : ℕ} (i : Fin (n+1))
    (e : Point (n+1) ≃ₗ[ℂ] Point (n+1)) (φ : LinearProjection (n+1) n)
    (he : ∀ x, e x = Fin.cons (x i) (φ x)) (w : Point n) :
    φ (Fin.insertNth i 1 (fun j => e.symm (Fin.cons 1 w) (i.succAbove j))) = w := by
  rw [chartTransport_inverse_normalization i e φ he]
  have h := congrArg Fin.tail (he (e.symm (Fin.cons 1 w)))
  simpa only [e.apply_symm_apply, Fin.tail_cons] using h.symm
theorem chartTransport_inverse_forward {n : ℕ} (i : Fin (n+1))
    (e : Point (n+1) ≃ₗ[ℂ] Point (n+1)) (φ : LinearProjection (n+1) n)
    (he : ∀ x, e x = Fin.cons (x i) (φ x)) (z : Point n) :
    (fun j => e.symm (Fin.cons 1 (φ (Fin.insertNth i 1 z))) (i.succAbove j)) = z := by
  rw [← chartTransport_forward_normalization i e φ he, e.symm_apply_apply]
  funext j
  exact Fin.insertNth_apply_succAbove (α := fun _ => ℂ) i 1 z j
theorem chartInverse_forward {n : ℕ} (i : Fin (n+1))
    (e : Point (n+1) ≃ₗ[ℂ] Point (n+1)) (φ : LinearProjection (n+1) n)
    (he : ∀ x, e x = Fin.cons (x i) (φ x)) (f : Poly n) :
    chartInversePullback i e (chartForwardPullback i φ f) = f := by
  apply MvPolynomial.funext
  intro w
  rw [chartInversePullback_eval, chartForwardPullback_eval,
    chartTransport_forward_inverse i e φ he]
theorem chartForward_inverse {n : ℕ} (i : Fin (n+1))
    (e : Point (n+1) ≃ₗ[ℂ] Point (n+1)) (φ : LinearProjection (n+1) n)
    (he : ∀ x, e x = Fin.cons (x i) (φ x)) (f : Poly n) :
    chartForwardPullback i φ (chartInversePullback i e f) = f := by
  apply MvPolynomial.funext
  intro z
  rw [chartForwardPullback_eval, chartInversePullback_eval,
    chartTransport_inverse_forward i e φ he]
theorem chartForwardPullback_mem {n : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible) (i : Fin (n+1))
    (e : Point (n+1) ≃ₗ[ℂ] Point (n+1)) (φ : LinearProjection (n+1) n)
    (he : ∀ x, e x = Fin.cons (x i) (φ x)) (f : Poly n)
    (hf : f ∈ ((projectiveImage e.toLinearMap X).affineChart 0).ideal) :
    chartForwardPullback i φ f ∈ (X.affineChart i).ideal := by
  rw [← AffineVariety.vanishingIdeal_points]
  intro z hz
  change MvPolynomial.eval z (chartForwardPullback i φ f) = 0
  rw [chartForwardPullback_eval]
  have hx := (chartPoint_mem_iff X i z).mp hz
  have hy := (linearEquiv_cone_mem X hX e _).mpr hx
  rw [chartTransport_forward_normalization i e φ he] at hy
  have hw := (chartPoint_mem_iff (projectiveImage e.toLinearMap X) 0
    (φ (Fin.insertNth i 1 z))).mpr (by simpa only [Fin.insertNth_zero'] using hy)
  exact hw f hf
theorem chartInversePullback_mem {n : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible) (i : Fin (n+1))
    (e : Point (n+1) ≃ₗ[ℂ] Point (n+1)) (φ : LinearProjection (n+1) n)
    (he : ∀ x, e x = Fin.cons (x i) (φ x)) (f : Poly n)
    (hf : f ∈ (X.affineChart i).ideal) :
    chartInversePullback i e f ∈ ((projectiveImage e.toLinearMap X).affineChart 0).ideal := by
  rw [← AffineVariety.vanishingIdeal_points]
  intro w hw
  change MvPolynomial.eval w (chartInversePullback i e f) = 0
  rw [chartInversePullback_eval]
  have hy := (chartPoint_mem_iff (projectiveImage e.toLinearMap X) 0 w).mp hw
  rw [Fin.insertNth_zero'] at hy
  have hx := (linearEquiv_cone_mem X hX e (e.symm (Fin.cons 1 w))).mp
    (by simpa only [e.apply_symm_apply] using hy)
  have hz := (chartPoint_mem_iff X i
    (fun j => e.symm (Fin.cons 1 w) (i.succAbove j))).mpr
    (by rwa [chartTransport_inverse_normalization i e φ he])
  exact hz f hf
theorem chartTransport_multiplicity {n : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible) (i : Fin (n+1))
    (e : Point (n+1) ≃ₗ[ℂ] Point (n+1)) (φ : LinearProjection (n+1) n)
    (he : ∀ x, e x = Fin.cons (x i) (φ x)) (a : Point n)
    (ha : φ (Fin.insertNth i 1 a) = 0) :
    (X.affineChart i).multiplicity a =
      ((projectiveImage e.toLinearMap X).affineChart 0).multiplicity (0 : Point n) := by
  have hinv : (fun j => e.symm (Fin.cons 1 (0 : Point n)) (i.succAbove j)) = a := by
    simpa only [ha] using chartTransport_inverse_forward i e φ he a
  apply multiplicity_eq_of_localHilbert_eq
  intro t
  apply localHilbert_eq_of_retraction (X.affineChart i)
    ((projectiveImage e.toLinearMap X).affineChart 0)
    (chartInversePullback i e) (chartForwardPullback i φ)
    (chartInverse_forward i e φ he) a 0
  · intro f
    rw [chartInversePullback_eval, hinv]
  · intro f
    rw [chartForwardPullback_eval, ha]
  · exact chartInversePullback_mem X hX i e φ he
  · exact chartForwardPullback_mem X hX i e φ he
  · intro f
    rw [chartForward_inverse i e φ he, sub_self]
    exact Ideal.zero_mem _
theorem normalized_chartCoordinates {n : ℕ} (p : ProjectivePoint (n+1))
    (i : Fin (n+1)) (hi : p.rep i ≠ 0) :
    Fin.insertNth i 1 (chartCoordinates i p) = (p.rep i)⁻¹ • p.rep := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨a, rfl⟩
  · simp [hi]
  · simp [chartCoordinates, div_eq_mul_inv, mul_comm]
theorem arbitrary_projection_point {n : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible) (k : ℕ) (hk : 1 ≤ k) (hdim : X.dimension = k)
    (p : ProjectivePoint (n+1)) (φ : LinearProjection (n+1) n)
    (hkernel : LinearMap.ker φ = p.submodule)
    (himage : (projectiveImage φ X).dimension = k) (r : ℕ)
    (hr : GenericallyFiniteProjectiveDegree φ X r) :
    (r : ℚ) * (projectiveImage φ X).degree = X.degree - X.multiplicity p := by
  let i := chartIndex p
  have hi : p.rep i ≠ 0 := chartIndex_nonzero p
  let e := projectionCoordinateEquiv p i hi φ hkernel
  let Y := projectiveImage e.toLinearMap X
  have he (x : Point (n+1)) : e x = Fin.cons (x i) (φ x) := rfl
  have hcomp (x : Point (n+1)) : coordinateProjection n (e x) = φ x := by
    change Fin.tail (Fin.cons (α := fun _ => ℂ) (x i) (φ x)) = φ x
    exact Fin.tail_cons (α := fun _ => ℂ) (x i) (φ x)
  have hactual : ∃ x ∈ X.affineCone.points, φ x ≠ 0 := by
    obtain ⟨_, G, _, _, hG, _⟩ := hr
    exact projectiveImage_actual X φ G hG
  have hIm : projectiveImage (coordinateProjection n) Y = projectiveImage φ X :=
    linearEquiv_projectiveImage_comp X hX e (coordinateProjection n) φ hcomp hactual
  have hpker : φ p.rep = 0 := by
    apply LinearMap.mem_ker.mp
    rw [hkernel, Projectivization.submodule_eq]
    exact Submodule.mem_span_singleton_self p.rep
  have hcenter : φ (Fin.insertNth i 1 (chartCoordinates i p)) = 0 := by
    rw [normalized_chartCoordinates p i hi, map_smul, hpker, smul_zero]
  have hmult : X.multiplicity p = (Y.affineChart 0).multiplicity (0 : Point n) :=
    chartTransport_multiplicity X hX i e φ he (chartCoordinates i p) hcenter
  have hformula := coordinate_projection_point Y
    (linearEquiv_image_irreducible X hX e) k hk
    ((linearEquiv_image_dimension X hX e).trans hdim)
    (by rwa [hIm]) r (linearEquiv_genericDegree X hX e (coordinateProjection n) φ hcomp r hr)
  rw [hIm, linearEquiv_image_degree X hX e, ← hmult] at hformula
  exact hformula
end PointProjection
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.Projection
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
theorem poly_hypersurface_order {n : ℕ} (V : AffineVariety n) (f : Poly n)
    (hf : f ≠ 0) (hV : V.ideal = Ideal.span {f}) (p : Point n) (r : ℕ) :
    OrderAtLeast f p r ↔ (r : ℚ) ≤ V.multiplicity p := by
  exact hypersurface_order_core V f hf hV p r
theorem poly_projection_local_comparison {n m : ℕ} (X : AffineVariety n)
    (hX : X.IsIrreducible) (φ : AffineProjection n m) (hfinite : FiniteAffineProjection φ X)
    (hbirational : φ.GenericallyFiniteOfDegree X 1) (p : Point n) (hp : p ∈ X.points)
    (hfiber : φ.fiber X (φ.apply p) = {p}) :
    X.multiplicity p ≤ (φ.image X).multiplicity (φ.apply p) := by
  have hy : φ.apply p ∈ (φ.image X).points := by
    intro F hF
    rw [← φ.eval_pullback]
    exact hp (φ.pullback F) hF
  have hd : X.localDimension p = (φ.image X).localDimension (φ.apply p) := by
    rw [AffineVariety.localDimension_eq_dimension X p hX hp,
      AffineVariety.localDimension_eq_dimension (φ.image X) (φ.apply p)
        (φ.image_irreducible X hX) hy,
      hyp_finite_image_dimension X hX φ hfinite]
  obtain ⟨c, hc⟩ := hyp_projection_localHilbert_bound X hX φ hfinite hbirational p
  exact hyp_multiplicity_le_of_shift X p (φ.image X) (φ.apply p) hd c hc
theorem poly_projection_point_projective {n : ℕ} (X : ProjectiveVariety (n+1))
    (hX : X.IsIrreducible) (k : ℕ) (hk : 1 ≤ k) (hdim : X.dimension = k)
    (p : ProjectivePoint (n+1)) (φ : LinearProjection (n+1) n)
    (hsurjective : Function.Surjective φ) (hkernel : LinearMap.ker φ = p.submodule)
    (himage : (projectiveImage φ X).dimension = k) (r : ℕ)
    (hr : GenericallyFiniteProjectiveDegree φ X r) :
    (r : ℚ) * (projectiveImage φ X).degree = X.degree - X.multiplicity p := by
  exact PointProjection.arbitrary_projection_point X hX k hk hdim p φ hkernel himage r hr
theorem poly_projection_radial {n : ℕ} (X : AffineVariety n) (hX : X.IsIrreducible)
    (k : ℕ) (hk : 1 ≤ k) (hdim : X.dimension = k) (p : Point n)
    (himage : (radialImage p X).dimension = k) (r : ℕ)
    (hr : GenericallyFiniteRadialDegree p X r) :
    (r : ℚ) * (radialImage p X).degree = X.degree - X.multiplicity p := by
  have hactual := radial_actual_of_generic X p hr
  have hne := X.points_nonempty_of_isIrreducible hX
  have hIm := radial_projective_image X p hactual
  have hdegree := radial_generic_projective_degree X hX hdim p himage hr
  have hformula := poly_projection_point_projective (projectiveClosure X)
    (projectiveClosure_isIrreducible X hX) k hk
    ((projectiveClosure_dimension X hne).trans hdim) (affineEmbedding p)
    (radialLinearProjection p) (radialLinearProjection_surjective p)
    (radialLinearProjection_kernel p) (by rwa [hIm]) r hdegree
  rwa [hIm, projectiveClosure_degree, projectiveClosure_multiplicity] at hformula
theorem poly_projection_order_test {n : ℕ} (X : AffineVariety n) (hX : X.IsIrreducible)
    (hproper : X.ideal ≠ ⊥) (S : Finset (Point n)) (hS : ∀ p ∈ S, p ∈ X.points)
    (x : Point n) (hx : x ∉ X.points) :
    ∃ f : Poly n, (f.totalDegree : ℚ) ≤ X.degree ∧ MvPolynomial.eval x f ≠ 0 ∧
      ∀ p ∈ S, ∀ r : ℕ, (r : ℚ) ≤ X.multiplicity p → OrderAtLeast f p r := by
  obtain ⟨φ, hfinite, hgeneric, hxout, hfibers⟩ :=
    hyp_affine_birational_projection X hX rfl
      (Nat.le_of_lt (proper_affine_dimension_lt X hX hproper)) S hS x hx
  obtain ⟨F, hF, hYideal, hFdegree⟩ :=
    hyp_affine_projection_equation X hX rfl φ hfinite
  let f : Poly n := φ.pullback F
  have hfdegree : f.totalDegree ≤ F.totalDegree := hyp_affine_pullback_degree φ F
  refine ⟨f, ?_, ?_, ?_⟩
  · calc
      (f.totalDegree : ℚ) ≤ F.totalDegree := by exact_mod_cast hfdegree
      _ ≤ X.degree := hFdegree
  · change MvPolynomial.aeval x (φ.pullback F) ≠ 0
    rw [φ.eval_pullback]
    intro hzero
    apply hxout
    have hle : (φ.image X).ideal ≤ RingHom.ker (MvPolynomial.aeval (φ.apply x)).toRingHom := by
      rw [hYideal]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hzero)
    exact hle
  · intro p hp r hr
    have hcompare := poly_projection_local_comparison X hX φ hfinite hgeneric p
      (hS p hp) (hfibers p hp)
    have horder : OrderAtLeast F (φ.apply p) r :=
      (poly_hypersurface_order (φ.image X) F hF hYideal (φ.apply p) r).mpr
        (hr.trans hcompare)
    exact hyp_affine_pullback_order φ F p r horder
theorem poly_high_multiplicity {n : ℕ} (X : AffineVariety n) (hX : X.IsIrreducible)
    (hproper : X.ideal ≠ ⊥) (S : Finset (Point n))
    (hS : ∀ p ∈ S, p ∈ X.points ∧ X.degree / 2 < X.multiplicity p)
    (x : Point n) (hx : x ∉ X.points) :
    ∃ g : Poly n, g.totalDegree ≤ 2*(n+1) ∧
      (∀ p ∈ S, MvPolynomial.eval p g = 0) ∧ MvPolynomial.eval x g ≠ 0 := by
  by_cases hempty : S = ∅
  · subst S
    exact ⟨1, by simp, by simp, by simp⟩
  have hdegpos : 0 ≤ X.degree :=
    (by decide : (0 : ℚ) ≤ 1).trans (X.one_le_degree hX.ne_top)
  let r := Nat.floor (X.degree / 2) + 1
  have hr : 1 ≤ r := by dsimp [r]; omega
  have hrabove : X.degree / 2 < (r : ℚ) := by
    simpa only [r, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (X.degree / 2)
  have hrbelow (p : Point n) (hp : p ∈ S) : (r : ℚ) ≤ X.multiplicity p := by
    obtain ⟨a, ha⟩ := multiplicity_eq_nat X p (hS p hp).1
    have hlt : Nat.floor (X.degree / 2) < a :=
      (Nat.floor_lt (by linarith : 0 ≤ X.degree / 2)).mpr (by
        rw [← ha]
        exact (hS p hp).2)
    rw [ha]
    exact_mod_cast (show r ≤ a by dsimp [r]; omega)
  obtain ⟨f, hfdegree, hfx, hforder⟩ :=
    poly_projection_order_test X hX hproper S (fun p hp => (hS p hp).1) x hx
  obtain ⟨g, hgdegree, hgzero, hgx⟩ := poly_compression S x f f.totalDegree r hr le_rfl
    (fun p hp => hforder p hp r (hrbelow p hp)) hfx
  have hEr : f.totalDegree ≤ 2*r := by
    have hcast : (f.totalDegree : ℚ) ≤ 2*(r : ℚ) := by linarith
    exact_mod_cast hcast
  have hbound : r*g.totalDegree ≤ r*(2*(n+1)) := by
    calc
      r*g.totalDegree ≤ (n+1)*f.totalDegree := hgdegree
      _ ≤ (n+1)*(2*r) := Nat.mul_le_mul_left (n+1) hEr
      _ = r*(2*(n+1)) := by ring
  refine ⟨g, ?_, hgzero, hgx⟩
  nlinarith
theorem poly_tangent_hyperplane {n : ℕ} (C X : AffineVariety n)
    (hC : C.IsIrreducible) (hdim : C.dimension = 1) (hCX : C.Subvariety X)
    (p z : Point n) (hp : p ∈ C.points) (hsmooth : X.IsSmoothAt p)
    (hz : z ∈ C.points) (htransverse : z-p ∉ X.tangentSpace p) :
    ∃ f : Poly n, f.totalDegree ≤ 1 ∧ MvPolynomial.eval z f ≠ 0 ∧
      localClass C p f ∈ carrierMaximalIdeal C p ^ 2 := by
  exact tangent_hyperplane_core C X hCX p z hp htransverse
theorem poly_curve_double_order_length {n : ℕ} (C : AffineVariety n)
    (hC : C.IsIrreducible) (hdim : C.dimension = 1) (p : Point n) (hp : p ∈ C.points)
    (f : Poly n) (hf : f ∉ C.ideal)
    (horder : localClass C p f ∈ carrierMaximalIdeal C p ^ 2) :
    ∃ length : ℕ, localLengthAt (C.ideal ⊔ Ideal.span {f}) p = (length : ℕ∞) ∧
      2 * C.multiplicity p ≤ (length : ℚ) := by
  exact curve_double_order_length_core C hC hdim p hp f hf horder
theorem poly_tangent_projection {n : ℕ} (C X : AffineVariety n)
    (hC : C.IsIrreducible) (hdim : C.dimension = 1) (hCX : C.Subvariety X)
    (p : Point n) (hp : p ∈ C.points) (hsmooth : X.IsSmoothAt p)
    (hz : ∃ z ∈ C.points, z-p ∉ X.tangentSpace p) :
    C.multiplicity p ≤ C.degree / 2 ∧
      ∀ r : ℕ, GenericallyFiniteRadialDegree p C r → (radialImage p C).dimension = 1 →
        C.degree / 2 ≤ (r : ℚ) * (radialImage p C).degree := by
  obtain ⟨z, hzpts, hztan⟩ := hz
  obtain ⟨f, hfdeg, hzf, hforder⟩ :=
    poly_tangent_hyperplane C X hC hdim hCX p z hp hsmooth hzpts hztan
  have hfideal : f ∉ C.ideal := by
    intro hfC
    have hzzero : MvPolynomial.eval z f = 0 := by
      have hz_aeval : MvPolynomial.aeval z f = 0 := hzpts f hfC
      rwa [MvPolynomial.aeval_eq_eval] at hz_aeval
    exact hzf hzzero
  obtain ⟨len1, hlen1eq, hlen1le⟩ :=
    poly_curve_double_order_length C hC hdim p hp f hfideal hforder
  obtain ⟨len2, hlen2eq, hlen2le⟩ :=
    fa_bezout_curve_length C hC hdim f hfideal p hp
  have hlen_eq : len1 = len2 := by
    have hext : (len1 : ℕ∞) = (len2 : ℕ∞) := by rw [← hlen1eq, hlen2eq]
    exact WithTop.coe_inj.mp hext
  subst hlen_eq
  have hdeg1 : (f.totalDegree : ℚ) ≤ 1 := by exact_mod_cast hfdeg
  have hdeg_nonneg : 0 ≤ C.degree := by
    have hprime : C.ideal.IsPrime := hC
    exact le_trans (by decide : (0 : ℚ) ≤ 1) (AffineVariety.one_le_degree C hprime.ne_top)
  have hmult_le : C.multiplicity p ≤ C.degree / 2 := by
    have h1 : 2 * C.multiplicity p ≤ (len1 : ℚ) := hlen1le
    have h2 : (len1 : ℚ) ≤ C.degree := by
      calc
        (len1 : ℚ) ≤ (f.totalDegree : ℚ) * C.degree := hlen2le
        _ ≤ 1 * C.degree := by
          apply mul_le_mul_of_nonneg_right hdeg1 hdeg_nonneg
        _ = C.degree := one_mul C.degree
    linarith
  refine ⟨hmult_le, ?_⟩
  intro r hr himage
  have hrad := poly_projection_radial C hC 1 le_rfl hdim p himage r hr
  rw [hrad]
  linarith
theorem poly_polar_choice (C : ProjectiveVariety 3) (hC : C.IsPure 1)
    (hne : C.points.Nonempty) :
    ∃ (f g : Poly 3) (weights : Fin 3 → ℂ), f ≠ 0 ∧ 1 ≤ f.totalDegree ∧
      f.IsHomogeneous f.totalDegree ∧ C.ideal = Ideal.span {f} ∧
      (f.totalDegree : ℚ) = C.degree ∧
      g = ∑ i, MvPolynomial.C (weights i) * MvPolynomial.pderiv i f ∧
      g.totalDegree ≤ f.totalDegree - 1 ∧
      (∀ d : Poly 3, d ∣ f → d ∣ g → IsUnit d) ∧
      ∀ p ∈ C.points, ∀ (i : Fin 3) (hi : p.rep i ≠ 0) (r : ℕ),
        (r : ℚ) ≤ C.multiplicity p →
        OrderAtLeast (chartPullback i g) (chartCoordinates i p) (r-1) := by
  obtain ⟨f, hf, hhom, hideal⟩ := request_plane_curve_equation C hC hne
  obtain ⟨hdegree, hdeg, hsquare⟩ := projective_equation_invariants C hne f hf hideal
  obtain ⟨w, hw⟩ := exists_coprime_firstPolar f hf hsquare
  refine ⟨f, firstPolar f w, w, hf, hdegree, hhom, hideal, hdeg, ?_,
    firstPolar_degree f w, hw, ?_⟩
  · change (∑ i, w i • MvPolynomial.pderiv i f) = _
    simp only [MvPolynomial.smul_eq_C_mul]
  · intro p hp i hi r hr
    obtain ⟨hchart0, hchartideal⟩ := principal_chart_equation C f hf hhom hideal i
    have horder : OrderAtLeast (chartPullback i f) (chartCoordinates i p) r :=
      (poly_hypersurface_order (C.affineChart i) (chartPullback i f) hchart0 hchartideal
        (chartCoordinates i p) r).mpr (by rwa [← C.multiplicity_chart p i hi])
    exact firstPolar_chart_order f f.totalDegree hhom w i (chartCoordinates i p) r horder
theorem poly_polar (C : ProjectiveVariety 3) (hC : C.IsPure 1) :
    ∃ S : Finset (ProjectivePoint 3),
      (∀ p, p ∈ S ↔ 2 ≤ C.multiplicity p) ∧
      (∑ p ∈ S, C.multiplicity p * (C.multiplicity p - 1)) ≤ C.degree * (C.degree - 1) ∧
      (∑ p ∈ S, C.multiplicity p ^ 2) ≤ 2 * C.degree * (C.degree - 1) := by
  classical
  have hzero_off (p : ProjectivePoint 3) (hp : p ∉ C.points) : C.multiplicity p = 0 := by
    change (C.affineChart (chartIndex p)).multiplicity (chartCoordinates (chartIndex p) p) = 0
    apply AffineVariety.multiplicity_eq_zero_off
    intro h
    exact hp ((C.chart_mem_iff p (chartIndex p) (chartIndex_nonzero p)).mp h)
  by_cases hne : C.points.Nonempty
  swap
  · have hEmpty : C.points = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hI : C.ideal = ⊤ := by
      rw [← C.vanishingIdeal_points]
      simp [ProjectiveVariety.vanishingIdeal, ProjectiveVariety.nonzeroRepresentatives, hEmpty,
        MvPolynomial.vanishingIdeal_empty]
    have htopHom := C.isHomogeneous
    rw [hI] at htopHom
    have hdeg : C.degree = 0 := by
      change OAI.PiExponentJets.W22.actualMultiplicity C.ideal C.isHomogeneous C.dimension = 0
      rw [OAI.PiExponentJets.W22.actualMultiplicity_congr C.isHomogeneous htopHom hI,
        OAI.PiExponentJets.W22.actualMultiplicity_top htopHom]
    refine ⟨∅, ?_, ?_, ?_⟩
    · intro p
      have h0 := hzero_off p (by rw [hEmpty]; exact Set.notMem_empty p)
      simp [h0]
    · simp [hdeg]
    · simp [hdeg]
  obtain ⟨f, g, w, hf0, hfdeg1, hfhom, hideal, hdeg, hg, hgdeg, hcop, hgorder⟩ :=
    poly_polar_choice C hC hne
  set a := f.totalDegree with ha
  have hghom : g.IsHomogeneous (a - 1) := by
    rw [hg]
    apply MvPolynomial.IsHomogeneous.sum
    intro i _
    exact (hfhom.pderiv).C_mul _
  have hforder (p : ProjectivePoint 3) (hp : p ∈ C.points) (i : Fin 3) (hi : p.rep i ≠ 0)
      (r : ℕ) (hr : (r : ℚ) ≤ C.multiplicity p) :
      OrderAtLeast (chartPullback i f) (chartCoordinates i p) r := by
    obtain ⟨hchart0, hchartideal⟩ := principal_chart_equation C f hf0 hfhom hideal i
    exact (poly_hypersurface_order (C.affineChart i) (chartPullback i f) hchart0 hchartideal
      (chartCoordinates i p) r).mpr (by rwa [← C.multiplicity_chart p i hi])
  have hmem (p : ProjectivePoint 3) (h : 2 ≤ C.multiplicity p) : p ∈ C.points := by
    by_contra hp
    rw [hzero_off p hp] at h
    norm_num at h
  have hzeros (p : ProjectivePoint 3) (h : 2 ≤ C.multiplicity p) :
      p ∈ projectiveCommonZeros f g := by
    have hp := hmem p h
    refine ⟨?_, ?_⟩
    · have hrep := hp p.rep p.rep_nonzero (Projectivization.mk_rep p)
      have hfm : f ∈ C.ideal := by rw [hideal]; exact Ideal.subset_span rfl
      simpa only [MvPolynomial.aeval_eq_eval] using hrep f hfm
    · have hi : p.rep (chartIndex p) ≠ 0 := chartIndex_nonzero p
      have hord := hgorder p hp (chartIndex p) hi 2 (by exact_mod_cast h)
      have hpt : chartPullback (chartIndex p) g ∈ pointIdeal (chartCoordinates (chartIndex p) p) :=
        Ideal.pow_le_self (by norm_num) hord
      change chartPullback (chartIndex p) g ∈
        MvPolynomial.vanishingIdeal ℂ ({chartCoordinates (chartIndex p) p} : Set (Point 2)) at hpt
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff] at hpt
      change MvPolynomial.eval _ (chartPullback (chartIndex p) g) = 0 at hpt
      rw [chartPullback_eval] at hpt
      have hins : Fin.insertNth (chartIndex p) 1 (chartCoordinates (chartIndex p) p) =
          (p.rep (chartIndex p))⁻¹ • p.rep := by
        funext j
        rcases Fin.eq_self_or_eq_succAbove (chartIndex p) j with hj | ⟨k, hk⟩
        · subst hj
          simp [hi]
        · subst hk
          simp [chartCoordinates, div_eq_mul_inv, mul_comm]
      rw [hins, homogeneous_eval_smul g hghom] at hpt
      exact (mul_eq_zero.mp hpt).resolve_left (pow_ne_zero _ (inv_ne_zero hi))
  have hfinZ := projectiveCommonZeros_finite f g hf0 a (a-1) hfhom hghom hcop
  have hfinS : {p : ProjectivePoint 3 | 2 ≤ C.multiplicity p}.Finite :=
    hfinZ.subset (fun p hp => hzeros p hp)
  let S := hfinS.toFinset
  have hSmem (p : ProjectivePoint 3) : p ∈ S ↔ 2 ≤ C.multiplicity p := hfinS.mem_toFinset
  have hmain : ∑ p ∈ S, C.multiplicity p * (C.multiplicity p - 1) ≤
      (a : ℚ) * ((a : ℚ) - 1) := by
    apply polar_budget_core C.multiplicity f g a hf0 hfdeg1 rfl hfhom hghom hgdeg hcop S
    intro p hpS
    have h2 := (hSmem p).mp hpS
    have hp := hmem p h2
    obtain ⟨m, hm⟩ := multiplicity_eq_nat (C.affineChart (chartIndex p))
      (chartCoordinates (chartIndex p) p)
      ((C.chart_mem_iff p (chartIndex p) (chartIndex_nonzero p)).mpr hp)
    have hmC : C.multiplicity p = m := hm
    refine ⟨m, ?_, hmC, ?_, ?_⟩
    · have h2' : (2 : ℚ) ≤ m := hmC ▸ h2
      exact_mod_cast h2'
    · exact hforder p hp _ (chartIndex_nonzero p) m (by rw [hmC])
    · exact hgorder p hp _ (chartIndex_nonzero p) m (by rw [hmC])
  rw [← hdeg]
  refine ⟨S, hSmem, hmain, ?_⟩
  calc ∑ p ∈ S, C.multiplicity p ^ 2 ≤
        ∑ p ∈ S, 2 * (C.multiplicity p * (C.multiplicity p - 1)) := by
        apply Finset.sum_le_sum
        intro p hp
        have h2 := (hSmem p).mp hp
        nlinarith
    _ = 2 * ∑ p ∈ S, C.multiplicity p * (C.multiplicity p - 1) := by rw [Finset.mul_sum]
    _ ≤ 2 * ((a : ℚ) * ((a : ℚ) - 1)) := by linarith
    _ = 2 * (a : ℚ) * ((a : ℚ) - 1) := by ring
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.DepthDefinitions
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open Filter
open scoped BigOperators Classical Topology
def radialMapDegree {d : ℕ} (p : Point d) (Y : AffineVariety d) : ℕ :=
  if h : ∃ r, GenericallyFiniteRadialDegree p Y r then h.choose else 0
def groupDepth {d : ℕ} (p : Point d) (J : AffineFamily.Family d) (Y : AffineVariety d) : ℕ :=
  ∑ Z ∈ J.filter (fun Z => radialImage p Z = radialImage p Y), radialMapDegree p Z
def projectedFamily {d : ℕ} (p : Point d) (J : AffineFamily.Family d) :
    ProjectiveFamily.Family d := J.image (radialImage p)
def joiningLine {d : ℕ} (x y : Point d) : Set (Point d) :=
  {z | ∃ t : ℂ, z = x + t • (y-x)}
def movingRoots {d : ℕ} (x y : Point d) (J : AffineFamily.Family d) : Set (Point d) :=
  {z | z ∈ (AffineFamily.locus J).points ∧ z ∈ joiningLine x y ∧ z ≠ x ∧ z ≠ y}
def GenericMovingRootBound {d : ℕ} (X Y : AffineVariety d)
    (J : AffineFamily.Family d) (q : ℕ) : Prop :=
  ∃ H : Poly (d+d),
    (∃ x ∈ X.points, ∃ y ∈ Y.points, MvPolynomial.eval (Fin.append x y) H ≠ 0) ∧
    ∀ x ∈ X.points, ∀ y ∈ Y.points, MvPolynomial.eval (Fin.append x y) H ≠ 0 →
      x ≠ y ∧ (movingRoots x y J).Finite ∧ (movingRoots x y J).ncard ≤ q
abbrev BinaryForm (d : ℕ) := MvPolynomial (Fin 2) (Poly d)
def binaryCoeff {R : Type*} [CommSemiring R] (F : MvPolynomial (Fin 2) R) (a b : ℕ) : R :=
  F.coeff (Finsupp.single 0 a + Finsupp.single 1 b)
def binaryGcd {F : Type*} [Field F] (f g : MvPolynomial (Fin 2) F) :
    MvPolynomial (Fin 2) F := by
  letI : NormalizedGCDMonoid (MvPolynomial (Fin 2) F) := Classical.arbitrary _
  exact gcd f g
def sylvesterMatrix {R : Type*} [CommRing R] (L : ℕ)
    (F G : MvPolynomial (Fin 2) R) : Matrix (Fin (2*L)) (Fin (2*L)) R :=
  fun i j =>
    if j.val < L then
      if j.val ≤ i.val ∧ i.val-j.val ≤ L then binaryCoeff F (L-(i.val-j.val)) (i.val-j.val)
      else 0
    else
      let a := j.val-L
      if a ≤ i.val ∧ i.val-a ≤ L then binaryCoeff G (L-(i.val-a)) (i.val-a)
      else 0
def specializeBinary {d : ℕ} (F : BinaryForm d) (p : Point d) : Poly 2 :=
  MvPolynomial.map (MvPolynomial.eval p) F
def GenericMatrixRank {d a b : ℕ} (X : AffineVariety d)
    (A : Matrix (Fin a) (Fin b) (Poly d)) (r : ℕ) : Prop :=
  (∀ (rows : Fin (r+1) ↪ Fin a) (cols : Fin (r+1) ↪ Fin b),
    Matrix.det (A.submatrix rows cols) ∈ X.ideal) ∧
  ∃ (rows : Fin r ↪ Fin a) (cols : Fin r ↪ Fin b), Matrix.det (A.submatrix rows cols) ∉ X.ideal
def genericGcdDegree {d : ℕ} (X : AffineVariety d) (hX : X.IsIrreducible)
    (F G : BinaryForm d) : ℕ := by
  letI : X.ideal.IsPrime := hX
  let K := FractionRing (Poly d ⧸ X.ideal)
  let f : Poly d →+* K := (algebraMap (Poly d ⧸ X.ideal) K).comp (Ideal.Quotient.mk X.ideal)
  exact (binaryGcd (MvPolynomial.map f F) (MvPolynomial.map f G)).totalDegree
structure SeparatedDepthData {d : ℕ} (regime : Regime d) (j : ℕ) where
  j_pos : 1 ≤ j
  j_lt : j < d
  s : ℕ → ℝ
  v : ℕ → ℝ
  s_grows : Tendsto s (atTop : Filter ℕ) (atTop : Filter ℝ)
  v_grows : Tendsto v (atTop : Filter ℕ) (atTop : Filter ℝ)
  s_small : Framework.LittleO s (fun i => Real.log (regime.B i))
  v_small : Framework.LittleO v (fun i => Real.log (regime.B i))
  separated : Tendsto (fun i => v i / s i) atTop (𝓝 0) ∨
    Tendsto (fun i => s i / v i) atTop (𝓝 0)
  b : Fin d → ℝ
  b_sorted : Monotone b
  b_sum : ∑ t, b t = 0
  centers : ℕ → Finset (Point d)
  targets : ℕ → Finset (Point d)
  centers_subsample : ∀ i, centers i ⊆ (regime.P i).image OAI.ErdosDistinctDistances.complexPoint
  targets_subsample : ∀ i, targets i ⊆ (regime.P i).image OAI.ErdosDistinctDistances.complexPoint
  carriers : ℕ → AffineFamily.Family d
  carrier_pure : ∀ i, AffineFamily.IsPure (carriers i) (d-j)
  owner : ℕ → Point d → AffineVariety d
  owner_member : ∀ i q, q ∈ targets i → owner i q ∈ carriers i
  owner_contains : ∀ i q, q ∈ targets i → q ∈ (owner i q).points
  pathEquations : ℕ → Finset (Poly d)
  path_component : ∀ i Y, Y ∈ carriers i →
    Y.IsComponentOf (Ideal.span (pathEquations i : Set (Poly d)))
  path_degree : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
    ∀ f ∈ pathEquations i, (f.totalDegree : ℝ) ≤ regime.B i * Real.exp (C*s i)
  source_size : Framework.ExpEquivalent (fun _ => Unit)
    (fun i _ => (centers i).card) (fun i _ => regime.N i) v
  target_size : Framework.ExpEquivalent (fun _ => Unit)
    (fun i _ => (targets i).card) (fun i _ => regime.N i) s
namespace SeparatedDepthData
variable {d j : ℕ} {regime : Regime d} (D : SeparatedDepthData regime j)
def mass (i : ℕ) (Y : AffineVariety d) : ℕ :=
  ((D.targets i).filter (fun q => D.owner i q = Y)).card
def submass (i : ℕ) (J : AffineFamily.Family d) : ℝ := ∑ Y ∈ J, (D.mass i Y : ℝ)
def cutDegree (i : ℕ) (t : Fin d) : ℝ := regime.B i * Real.exp (D.b t * D.s i)
def degreeBudget (i : ℕ) : ℝ := ∏ t ∈ Finset.univ.filter (fun t : Fin d => t.val < j), D.cutDegree i t
def tailBudget (i : ℕ) : ℝ := ∏ t ∈ Finset.univ.filter (fun t : Fin d => j ≤ t.val), D.cutDegree i t
def firstRate (i : ℕ) : ℝ := D.cutDegree i ⟨0, by have := D.j_pos; have := D.j_lt; omega⟩
def narrowRate (i : ℕ) : ℝ := regime.B i * Real.exp (-D.s i * ∑ t ∈
  Finset.univ.filter (fun t : Fin d => j ≤ t.val), D.b t)
def wideRate (i : ℕ) : ℝ := regime.B i * Real.exp (-2*D.s i)
def incidenceMass (i : ℕ) (bad : Finset (Point d × AffineVariety d)) : ℝ :=
  (∑ a ∈ bad, (D.mass i a.2 : ℝ)) / ((D.centers i).card * (D.targets i).card : ℝ)
def retained (i : ℕ) (bad : Finset (Point d × AffineVariety d)) (p : Point d) :
    AffineFamily.Family d := (D.carriers i).filter (fun Y => (p,Y) ∉ bad)
def deletedRowMass (i : ℕ) (bad : Finset (Point d × AffineVariety d)) (p : Point d) : ℝ :=
  ∑ Y ∈ (D.carriers i).filter (fun Y => (p,Y) ∈ bad), (D.mass i Y : ℝ)
def DegreeBudgets : Prop :=
  Framework.ExpUpper (fun _ => Unit)
    (fun i _ => (AffineFamily.degree (D.carriers i) : ℝ)) (fun i _ => D.degreeBudget i) D.s ∧
  Framework.ExpUpper (fun i => {J : AffineFamily.Family d // J ⊆ D.carriers i})
    (fun i J => D.submass i J.val)
    (fun i J => (AffineFamily.degree J.val : ℝ) * D.tailBudget i) D.s
def ProjectedDegreeConclusion (R : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∃ (bad : ℕ → Finset (Point d × AffineVariety d)) (badCenters : ℕ → Finset (Point d)),
    (∀ i, bad i ⊆ (D.centers i).product (D.carriers i) ∧ badCenters i ⊆ D.centers i) ∧
    Framework.LittleO (fun i => D.incidenceMass i (bad i)) (fun _ => 1) ∧
    Framework.LittleO (fun i => ((badCenters i).card : ℝ)) (fun i => (D.centers i).card) ∧
    Framework.UniformLittleO
      (fun i => {p : Point d // p ∈ D.centers i ∧ p ∉ badCenters i})
      (fun i p => D.deletedRowMass i (bad i) p.val) (fun i _ => (D.targets i).card) ∧
    (∀ᶠ i in atTop, ∀ p ∈ D.centers i, p ∉ badCenters i →
      ∀ Y ∈ D.retained i (bad i) p, (radialImage p Y).dimension = d-j) ∧
    ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in atTop, ∀ p ∈ D.centers i, p ∉ badCenters i →
      ∀ J : AffineFamily.Family d, J ⊆ D.retained i (bad i) p →
        ρ * ((D.targets i).card : ℝ) ≤ D.submass i J →
        D.degreeBudget i / R i * Real.exp (-ε * D.s i) ≤
          (ProjectiveFamily.degree (projectedFamily p J) : ℝ)
def NegligibleSafeDepth (R : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
  ∃ bad : ℕ → Finset (Point d × AffineVariety d),
    (∀ i, bad i ⊆ (D.centers i).product (D.carriers i)) ∧
    Framework.LittleO (fun i => D.incidenceMass i (bad i)) (fun _ => 1) ∧
    ∀ᶠ i in atTop, ∀ p ∈ D.centers i, ∀ Y ∈ D.retained i (bad i) p,
      (radialImage p Y).dimension = d-j ∧ Y.multiplicity p ≤ Y.degree / 2 ∧
      (groupDepth p (D.retained i (bad i) p) Y : ℝ) ≤ R i * Real.exp (η * D.s i)
end SeparatedDepthData
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.SylvesterSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
open OAI.PermanentBorder.PlaneHilbert OAI.PermanentBorder.Multigraded
theorem sylvester_factors_relPrime {R : Type*} [CommMonoidWithZero R]
    [IsCancelMulZero R] [GCDMonoid R] {f g u v : R}
    (hH : gcd f g ≠ 0) (hf : f = gcd f g * u) (hg : g = gcd f g * v) :
    IsRelPrime u v := by
  intro a hau hav
  apply isUnit_iff_dvd_one.mpr
  have ha : gcd f g * a ∣ gcd f g := by
    apply dvd_gcd
    · exact (mul_dvd_mul_left (gcd f g) hau).trans (dvd_of_eq hf.symm)
    · exact (mul_dvd_mul_left (gcd f g) hav).trans (dvd_of_eq hg.symm)
  have ha' : gcd f g * a ∣ gcd f g * 1 := by simpa using ha
  exact (mul_dvd_mul_iff_left hH).mp ha'
section Binary
variable {K : Type*} [Field K]
theorem sylvester_range_congr {f g : Plane (K := K)} {e d : ℤ}
    (hf : f.IsWeightedHomogeneous weight e) (hg : g.IsWeightedHomogeneous weight d)
    (hfg : f = g) (hed : e = d) (t : ℤ) :
    multiplicationRange hf t = multiplicationRange hg t := by
  cases hfg
  cases hed
  rfl
theorem sylvester_range_zero {f : Plane (K := K)} {e : ℤ}
    (hf : f.IsWeightedHomogeneous weight e) (hf0 : f = 0) (t : ℤ) :
    multiplicationRange hf t = ⊥ := by
  have hz : mulPiece weight hf t = 0 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change f*x.val = 0
    simp [hf0]
  rw [multiplicationRange, hz, LinearMap.range_zero]
theorem sylvester_gcd_degree_zero_left (g : Plane (K := K)) (hg : g ≠ 0) :
    (binaryGcd 0 g).totalDegree = g.totalDegree := by
  letI : NormalizedGCDMonoid (Plane (K := K)) := Classical.arbitrary _
  change (gcd 0 g).totalDegree = g.totalDegree
  have hh : gcd 0 g ≠ 0 := by
    intro hz
    have h : (0 : Plane (K := K)) ∣ g := by
      simpa only [hz] using gcd_dvd_right 0 g
    exact hg (zero_dvd_iff.mp h)
  exact le_antisymm
    (MvPolynomial.totalDegree_le_of_dvd_of_isDomain (gcd_dvd_right 0 g) hg)
    (MvPolynomial.totalDegree_le_of_dvd_of_isDomain (dvd_gcd (dvd_zero g) (dvd_refl g)) hh)
theorem sylvester_gcd_degree_zero_right (f : Plane (K := K)) (hf : f ≠ 0) :
    (binaryGcd f 0).totalDegree = f.totalDegree := by
  letI : NormalizedGCDMonoid (Plane (K := K)) := Classical.arbitrary _
  change (gcd f 0).totalDegree = f.totalDegree
  have hh : gcd f 0 ≠ 0 := by
    intro hz
    have h : (0 : Plane (K := K)) ∣ f := by
      simpa only [hz] using gcd_dvd_left f 0
    exact hf (zero_dvd_iff.mp h)
  exact le_antisymm
    (MvPolynomial.totalDegree_le_of_dvd_of_isDomain (gcd_dvd_left f 0) hf)
    (MvPolynomial.totalDegree_le_of_dvd_of_isDomain (dvd_gcd (dvd_refl f) (dvd_zero f)) hh)
theorem sylvester_range_product {h u : Plane (K := K)} {d e : ℤ}
    (hh : h.IsWeightedHomogeneous weight d) (hu : u.IsWeightedHomogeneous weight e)
    (t : ℤ) :
    multiplicationRange (hh.mul hu) t =
      (multiplicationRange hu (t-d)).map (mulPiece weight hh t) := by
  ext p
  constructor
  · rintro ⟨a, ha⟩
    let a' : H (K := K) ((t-d)-e) := ⟨a.val, by
      convert a.property using 1 <;> ring⟩
    refine ⟨mulPiece weight hu (t-d) a', ⟨a', rfl⟩, ?_⟩
    apply Subtype.ext
    change h * (u * a.val) = p.val
    have hp : (h*u) * a.val = p.val := congrArg Subtype.val ha
    simpa only [mul_assoc] using hp
  · rintro ⟨x, ⟨a, ha⟩, hp⟩
    let a' : H (K := K) (t-(d+e)) := ⟨a.val, by
      convert a.property using 1 <;> ring⟩
    refine ⟨a', ?_⟩
    apply Subtype.ext
    change (h*u) * a.val = p.val
    have hx : u * a.val = x.val := congrArg Subtype.val ha
    have hpx : h * x.val = p.val := congrArg Subtype.val hp
    rw [mul_assoc, hx, hpx]
theorem sylvester_range_inf_common_factor {h u v : Plane (K := K)} {d e f : ℤ}
    (hh : h.IsWeightedHomogeneous weight d) (hu : u.IsWeightedHomogeneous weight e)
    (hv : v.IsWeightedHomogeneous weight f) (hh0 : h ≠ 0) (hv0 : v ≠ 0)
    (huv : IsRelPrime u v) (t : ℤ) :
    multiplicationRange (hh.mul hu) t ⊓ multiplicationRange (hh.mul hv) t =
      multiplicationRange (hh.mul (hu.mul hv)) t := by
  rw [sylvester_range_product hh hu, sylvester_range_product hh hv,
    sylvester_range_product hh (hu.mul hv)]
  rw [← Submodule.map_inf (mulPiece weight hh t) (mulPiece_injective hh hh0 t),
    multiplicationRange_inf hu hv hv0 huv]
theorem sylvester_range_rank {h u v : Plane (K := K)} (L d : ℕ) (hd : d ≤ L)
    (hh : h.IsWeightedHomogeneous weight (d : ℤ))
    (hu : u.IsWeightedHomogeneous weight ((L : ℤ)-d))
    (hv : v.IsWeightedHomogeneous weight ((L : ℤ)-d))
    (hh0 : h ≠ 0) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (huv : IsRelPrime u v) :
    Module.finrank K
      ↥(multiplicationRange (hh.mul hu) (2*(L : ℤ)-1) ⊔
        multiplicationRange (hh.mul hv) (2*(L : ℤ)-1)) = 2*L-d := by
  have hr := Submodule.finrank_sup_add_finrank_inf_eq
    (multiplicationRange (hh.mul hu) (2*(L : ℤ)-1))
    (multiplicationRange (hh.mul hv) (2*(L : ℤ)-1))
  rw [sylvester_range_inf_common_factor hh hu hv hh0 hv0 huv,
    finrank_multiplicationRange (hh.mul hu) (mul_ne_zero hh0 hu0),
    finrank_multiplicationRange (hh.mul hv) (mul_ne_zero hh0 hv0),
    finrank_multiplicationRange (hh.mul (hu.mul hv))
      (mul_ne_zero hh0 (mul_ne_zero hu0 hv0))] at hr
  have hL : (2*(L : ℤ)-1-((d : ℤ)+((L : ℤ)-d))+1).toNat = L := by omega
  have hd' : (2*(L : ℤ)-1-((d : ℤ)+(((L : ℤ)-d)+((L : ℤ)-d)))+1).toNat = d := by
    omega
  rw [hL, hd'] at hr
  omega
theorem sylvester_gcd_factors (f g : Plane (K := K)) (L : ℕ)
    (hf : f.IsHomogeneous L) (hg : g.IsHomogeneous L) (hf0 : f ≠ 0) (hg0 : g ≠ 0) :
    (binaryGcd f g).totalDegree ≤ L ∧
    (binaryGcd f g).IsWeightedHomogeneous weight ((binaryGcd f g).totalDegree : ℤ) ∧
    ∃ u v : Plane (K := K), f = binaryGcd f g * u ∧ g = binaryGcd f g * v ∧
      binaryGcd f g ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ IsRelPrime u v ∧
      u.IsWeightedHomogeneous weight ((L : ℤ)-(binaryGcd f g).totalDegree) ∧
      v.IsWeightedHomogeneous weight ((L : ℤ)-(binaryGcd f g).totalDegree) := by
  letI : NormalizedGCDMonoid (Plane (K := K)) := Classical.arbitrary _
  change (gcd f g).totalDegree ≤ L ∧
    (gcd f g).IsWeightedHomogeneous weight ((gcd f g).totalDegree : ℤ) ∧
    ∃ u v : Plane (K := K), f = gcd f g * u ∧ g = gcd f g * v ∧
      gcd f g ≠ 0 ∧ u ≠ 0 ∧ v ≠ 0 ∧ IsRelPrime u v ∧
      u.IsWeightedHomogeneous weight ((L : ℤ)-(gcd f g).totalDegree) ∧
      v.IsWeightedHomogeneous weight ((L : ℤ)-(gcd f g).totalDegree)
  obtain ⟨u, hu⟩ := gcd_dvd_left f g
  obtain ⟨v, hv⟩ := gcd_dvd_right f g
  have hh0 : gcd f g ≠ 0 := by
    intro hz
    exact hf0 (by simpa [hz] using hu)
  have hu0 : u ≠ 0 := by
    intro hz
    exact hf0 (by simpa [hz] using hu)
  have hv0 : v ≠ 0 := by
    intro hz
    exact hg0 (by simpa [hz] using hv)
  have hh : (gcd f g).IsHomogeneous (gcd f g).totalDegree :=
    OAI.Nagata.Workers.W30.homogeneous_of_dvd hf0 hf (gcd_dvd_left f g)
  have hd : (gcd f g).totalDegree ≤ L := by
    have h := MvPolynomial.totalDegree_mul_of_isDomain hh0 hu0
    rw [← hu, hf.totalDegree hf0] at h
    omega
  have hhw := OAI.PermanentBorder.SliceParameters.homogeneous_intWeight hh
  have huf := OAI.PermanentBorder.SliceParameters.homogeneous_intWeight hf
  have hvg := OAI.PermanentBorder.SliceParameters.homogeneous_intWeight hg
  refine ⟨hd, hhw, u, v, hu, hv, hh0, hu0, hv0,
    sylvester_factors_relPrime hh0 hu hv, ?_, ?_⟩
  · exact homogeneous_factor_right hhw hh0 (hu ▸ huf)
  · exact homogeneous_factor_right hhw hh0 (hv ▸ hvg)
end Binary
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.SylvesterMatrixSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open OAI.PermanentBorder.PlaneHilbert OAI.PermanentBorder.SliceParameters
open OAI.PermanentBorder.Multigraded
variable {K : Type*} [Field K]
def sylvesterExponent (d : ℕ) (i : Fin (d+1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (d-i.val) + Finsupp.single 1 i.val
theorem sylvesterExponent_degree (d : ℕ) (i : Fin (d+1)) :
    (sylvesterExponent d i).degree = d := by
  rw [degree_fin_two]
  simp only [sylvesterExponent, Finsupp.add_apply, Finsupp.single_apply,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
    ↓reduceIte, add_zero, zero_add]
  omega
def sylvesterCoordinates (d : ℕ) : H (K := K) (d : ℤ) ≃ₗ[K] (Fin (d+1) → K) :=
  (pieceCoordinates (d : ℤ)).trans
    (LinearEquiv.piCongrLeft' K (fun _ => K) ((degreeIndexEquiv d).trans Fin.revPerm))
theorem sylvesterCoordinates_apply (d : ℕ) (p : H (K := K) (d : ℤ)) (i : Fin (d+1)) :
    sylvesterCoordinates d p i = p.val.coeff (sylvesterExponent d i) := by
  change p.val.coeff (((degreeIndexEquiv d).symm (Fin.revPerm.symm i)).val) = _
  congr 1
  ext j
  fin_cases j <;> simp [degreeIndexEquiv, Fin.revPerm, Fin.rev, sylvesterExponent] <;> omega
def sylvesterBasis (d : ℕ) : Module.Basis (Fin (d+1)) K (H (K := K) (d : ℤ)) :=
  (Pi.basisFun K (Fin (d+1))).map (sylvesterCoordinates d).symm
theorem sylvesterBasis_val (d : ℕ) (j : Fin (d+1)) :
    (sylvesterBasis (K := K) d j).val = MvPolynomial.monomial (sylvesterExponent d j) 1 := by
  let m : H (K := K) (d : ℤ) :=
    ⟨MvPolynomial.monomial (sylvesterExponent d j) 1,
      MvPolynomial.isWeightedHomogeneous_monomial _ _ _
        ((intWeight_degree _).trans (by rw [sylvesterExponent_degree]))⟩
  have hm : sylvesterCoordinates d m = Pi.basisFun K (Fin (d+1)) j := by
    ext i
    rw [sylvesterCoordinates_apply]
    have he : sylvesterExponent d j = sylvesterExponent d i ↔ j = i := by
      constructor
      · intro h
        apply Fin.ext
        simpa [sylvesterExponent] using congrArg (fun s : Fin 2 →₀ ℕ => s 1) h
      · rintro rfl
        rfl
    simp [m, MvPolynomial.coeff_monomial, Pi.basisFun_apply, Pi.single_apply, he, eq_comm]
  have hb : sylvesterCoordinates d (sylvesterBasis d j) = Pi.basisFun K (Fin (d+1)) j := by
    simp [sylvesterBasis, Module.Basis.map_apply]
  exact congrArg Subtype.val ((sylvesterCoordinates d).injective (hb.trans hm.symm))
def sylvesterInputExponent (L : ℕ) (a : Fin L) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (L-1-a.val) + Finsupp.single 1 a.val
def sylvesterOutputExponent (L : ℕ) (i : Fin (2*L)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (2*L-1-i.val) + Finsupp.single 1 i.val
def sylvesterDegreeBasis (N : ℕ) (hN : 1 ≤ N) :
    Module.Basis (Fin N) K (H (K := K) ((N : ℤ)-1)) :=
  ((sylvesterBasis (K := K) (N-1)).reindex (finCongr (by omega))).map
    (LinearEquiv.ofEq (H (K := K) ((N-1 : ℕ) : ℤ)) (H (K := K) ((N : ℤ)-1))
      (by congr 1; omega))
theorem sylvesterDegreeBasis_val (N : ℕ) (hN : 1 ≤ N) (i : Fin N) :
    (sylvesterDegreeBasis (K := K) N hN i).val =
      MvPolynomial.monomial (sylvesterInputExponent N i) 1 := by
  simp only [sylvesterDegreeBasis, Module.Basis.map_apply, Module.Basis.reindex_apply]
  change (sylvesterBasis (N-1) _).val = _
  rw [sylvesterBasis_val]
  rfl
theorem sylvesterDegreeBasis_repr (N : ℕ) (hN : 1 ≤ N)
    (p : H (K := K) ((N : ℤ)-1)) (i : Fin N) :
    (sylvesterDegreeBasis N hN).repr p i = p.val.coeff (sylvesterInputExponent N i) := by
  simp only [sylvesterDegreeBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    Module.Basis.repr_reindex_apply]
  simp only [sylvesterBasis, Module.Basis.map_repr, LinearEquiv.trans_apply,
    Pi.basisFun_repr, LinearEquiv.symm_symm]
  rw [sylvesterCoordinates_apply]
  rfl
def sylvesterInputEquiv (L : ℕ) : Fin L ⊕ Fin L ≃ Fin (2*L) :=
  finSumFinEquiv.trans (finCongr (by omega))
def sylvesterProductBasis (L : ℕ) (hL : 1 ≤ L) :
    Module.Basis (Fin (2*L)) K (H (K := K) ((L : ℤ)-1) × H (K := K) ((L : ℤ)-1)) :=
  ((sylvesterDegreeBasis L hL).prod (sylvesterDegreeBasis L hL)).reindex
    (sylvesterInputEquiv L)
def sylvesterSectionMap (L : ℕ) (f g : Plane (K := K))
    (hf : f.IsHomogeneous L) (hg : g.IsHomogeneous L) :
    (H (K := K) ((L : ℤ)-1) × H (K := K) ((L : ℤ)-1)) →ₗ[K]
      H (K := K) (2*(L : ℤ)-1) :=
  let e := LinearEquiv.ofEq (H (K := K) ((L : ℤ)-1))
    (H (K := K) ((2*(L : ℤ)-1)-L)) (by congr 1; ring)
  ((mulPiece weight (homogeneous_intWeight hf) (2*(L : ℤ)-1)).comp e.toLinearMap).coprod
    ((mulPiece weight (homogeneous_intWeight hg) (2*(L : ℤ)-1)).comp e.toLinearMap)
theorem sylvesterSectionMap_val (L : ℕ) (f g : Plane (K := K))
    (hf : f.IsHomogeneous L) (hg : g.IsHomogeneous L)
    (a : H (K := K) ((L : ℤ)-1) × H (K := K) ((L : ℤ)-1)) :
    (sylvesterSectionMap L f g hf hg a).val = f*a.1.val + g*a.2.val := rfl
theorem sylvesterSectionMap_range (L : ℕ) (f g : Plane (K := K))
    (hf : f.IsHomogeneous L) (hg : g.IsHomogeneous L) :
    LinearMap.range (sylvesterSectionMap L f g hf hg) =
      multiplicationRange (homogeneous_intWeight hf) (2*(L : ℤ)-1) ⊔
        multiplicationRange (homogeneous_intWeight hg) (2*(L : ℤ)-1) := by
  unfold sylvesterSectionMap
  rw [LinearMap.range_coprod]
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.ofEq _ _ _).range,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.ofEq _ _ _).range]
theorem sylvester_coeff_column (L : ℕ) (hL : 1 ≤ L) (f : Plane (K := K))
    (i : Fin (2*L)) (a : Fin L) :
    (f * MvPolynomial.monomial (sylvesterInputExponent L a) 1).coeff
      (sylvesterOutputExponent L i) =
      if a.val ≤ i.val ∧ i.val-a.val ≤ L then
        binaryCoeff f (L-(i.val-a.val)) (i.val-a.val) else 0 := by
  have hle : sylvesterInputExponent L a ≤ sylvesterOutputExponent L i ↔
      a.val ≤ i.val ∧ i.val-a.val ≤ L := by
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      simp only [sylvesterInputExponent, sylvesterOutputExponent, Finsupp.add_apply,
        Finsupp.single_apply, show (0 : Fin 2) ≠ 1 by decide,
        show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, add_zero, zero_add] at h0 h1
      omega
    · intro h
      intro j
      fin_cases j <;> simp [sylvesterInputExponent, sylvesterOutputExponent,
        Finsupp.single_apply] <;> omega
  rw [MvPolynomial.coeff_mul_monomial']
  simp only [hle, mul_one]
  split_ifs with h
  · have he : sylvesterOutputExponent L i - sylvesterInputExponent L a =
        Finsupp.single 0 (L-(i.val-a.val)) + Finsupp.single 1 (i.val-a.val) := by
      ext j
      fin_cases j <;> simp [sylvesterInputExponent, sylvesterOutputExponent,
        Finsupp.single_apply] <;> omega
    rw [he]
    rfl
  · rfl
theorem sylvesterSectionMap_matrix (L : ℕ) (hL : 1 ≤ L) (f g : Plane (K := K))
    (hf : f.IsHomogeneous L) (hg : g.IsHomogeneous L) :
    (sylvesterSectionMap L f g hf hg).toMatrix
      (sylvesterProductBasis L hL) (sylvesterDegreeBasis (2*L) (by omega)) =
      sylvesterMatrix L f g := by
  ext i j
  rw [LinearMap.toMatrix_apply, sylvesterDegreeBasis_repr]
  obtain ⟨a, rfl⟩ := (sylvesterInputEquiv L).surjective j
  cases a with
  | inl a =>
    simp only [sylvesterProductBasis, Module.Basis.reindex_apply,
      Equiv.symm_apply_apply]
    rw [sylvesterSectionMap_val, Module.Basis.prod_apply_inl_fst,
      Module.Basis.prod_apply_inl_snd, sylvesterDegreeBasis_val]
    simp only [ZeroMemClass.coe_zero, mul_zero, add_zero]
    change (f * MvPolynomial.monomial (sylvesterInputExponent L a) 1).coeff
      (sylvesterOutputExponent L i) = _
    rw [sylvester_coeff_column L hL]
    have hj : (sylvesterInputEquiv L (Sum.inl a)).val = a.val := rfl
    simp only [sylvesterMatrix, hj, if_pos a.isLt]
  | inr a =>
    simp only [sylvesterProductBasis, Module.Basis.reindex_apply,
      Equiv.symm_apply_apply]
    rw [sylvesterSectionMap_val, Module.Basis.prod_apply_inr_fst,
      Module.Basis.prod_apply_inr_snd, sylvesterDegreeBasis_val]
    simp only [ZeroMemClass.coe_zero, mul_zero, zero_add]
    change (g * MvPolynomial.monomial (sylvesterInputExponent L a) 1).coeff
      (sylvesterOutputExponent L i) = _
    rw [sylvester_coeff_column L hL]
    have hj : (sylvesterInputEquiv L (Sum.inr a)).val = L+a.val := rfl
    have hnlt : ¬ L+a.val < L := by omega
    simp only [sylvesterMatrix, hj, if_neg hnlt, Nat.add_sub_cancel_left]
theorem sylvester_rank_eq_range (L : ℕ) (hL : 1 ≤ L) (f g : Plane (K := K))
    (hf : f.IsHomogeneous L) (hg : g.IsHomogeneous L) :
    Matrix.rank (sylvesterMatrix L f g) =
      Module.finrank K (LinearMap.range (sylvesterSectionMap L f g hf hg)) := by
  rw [← sylvesterSectionMap_matrix L hL f g hf hg]
  rw [Matrix.rank_eq_finrank_range_toLin _
    (sylvesterDegreeBasis (2*L) (by omega)) (sylvesterProductBasis L hL)]
  rw [Matrix.toLin_toMatrix]
  rfl
theorem sylvester_rank_core (L : ℕ) (hL : 1 ≤ L) (f g : Plane (K := K))
    (hf : f.IsHomogeneous L) (hg : g.IsHomogeneous L) (hnonzero : f ≠ 0 ∨ g ≠ 0) :
    Matrix.rank (sylvesterMatrix L f g) = 2*L-(binaryGcd f g).totalDegree := by
  rw [sylvester_rank_eq_range L hL f g hf hg, sylvesterSectionMap_range]
  have hdim : (2*(L : ℤ)-1-(L : ℤ)+1).toNat = L := by omega
  by_cases hf0 : f = 0
  · have hg0 : g ≠ 0 := by simpa only [hf0, ne_eq, not_true_eq_false, false_or] using hnonzero
    have hdeg : (binaryGcd f g).totalDegree = L := by
      rw [hf0, sylvester_gcd_degree_zero_left g hg0, hg.totalDegree hg0]
    rw [sylvester_range_zero (homogeneous_intWeight hf) hf0, bot_sup_eq,
      finrank_multiplicationRange (homogeneous_intWeight hg) hg0, hdim, hdeg]
    omega
  · by_cases hg0 : g = 0
    · have hdeg : (binaryGcd f g).totalDegree = L := by
        rw [hg0, sylvester_gcd_degree_zero_right f hf0, hf.totalDegree hf0]
      rw [sylvester_range_zero (homogeneous_intWeight hg) hg0, sup_bot_eq,
        finrank_multiplicationRange (homogeneous_intWeight hf) hf0, hdim, hdeg]
      omega
    · obtain ⟨hd, hh, u, v, hu, hv, hh0, hu0, hv0, huv, huw, hvw⟩ :=
        sylvester_gcd_factors f g L hf hg hf0 hg0
      have hrf := sylvester_range_congr (homogeneous_intWeight hf) (hh.mul huw)
        hu (by ring) (2*(L : ℤ)-1)
      have hrg := sylvester_range_congr (homogeneous_intWeight hg) (hh.mul hvw)
        hv (by ring) (2*(L : ℤ)-1)
      rw [hrf, hrg]
      exact sylvester_range_rank L (binaryGcd f g).totalDegree hd hh huw hvw
        hh0 hu0 hv0 huv
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.CommonRadialSourceOpenSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
def radialDirectionPullback {n : ℕ} (p : Point n) : Poly n →ₐ[ℂ] Poly n :=
  MvPolynomial.aeval (radialCoordinate p)
theorem radialDirectionPullback_eval {n : ℕ} (p x : Point n) (g : Poly n) :
    MvPolynomial.eval x (radialDirectionPullback p g) = MvPolynomial.eval (x-p) g := by
  change MvPolynomial.aeval x (MvPolynomial.aeval (radialCoordinate p) g) =
    MvPolynomial.aeval (x-p) g
  rw [MvPolynomial.comp_aeval_apply, radialCoordinate_eval]
theorem radialDirectionPullback_not_mem {n e : ℕ} (Y : AffineVariety n)
    (p : Point n) (g : Poly n) (hhom : g.IsHomogeneous e)
    (hnot : g ∉ (radialImage p Y).ideal) : radialDirectionPullback p g ∉ Y.ideal := by
  intro hmem
  apply hnot
  change g ∈ MvPolynomial.vanishingIdeal ℂ (ProjectiveVariety.nonzeroRepresentatives
    {z | ∃ x ∈ Y.points, ∃ hx : x ≠ p, radialProjection p x hx = z})
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  rintro v ⟨hv, x, hx, hxne, hproj⟩
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℂ v (x-p) hv
    (sub_ne_zero.mpr hxne)).mp hproj.symm
  have hz : MvPolynomial.eval (x-p) g = 0 := by
    rw [← radialDirectionPullback_eval]
    exact hx _ hmem
  simpa only [MvPolynomial.aeval_eq_eval, ← ht,
    Bridges.homogeneous_eval_smul g hhom, hz, mul_zero]
theorem radialDirectionPullback_nonzero {n e : ℕ} (p x : Point n) (hx : x ≠ p)
    (g : Poly n) (hhom : g.IsHomogeneous e)
    (hg : MvPolynomial.eval x (radialDirectionPullback p g) ≠ 0) :
    MvPolynomial.eval (radialProjection p x hx).rep g ≠ 0 := by
  intro h
  apply hg
  rw [radialDirectionPullback_eval]
  exact (Bridges.homogeneous_eval_zero_mk_iff g hhom (x-p) (sub_ne_zero.mpr hx)).mp h
theorem radial_center_coordinate_separator {n l : ℕ} (Y : AffineVariety n)
    (hY : Y.IsIrreducible) (hl : 1 ≤ l) (hd : Y.dimension = l) (p : Point n) :
    ∃ f : Poly n, f ∉ Y.ideal ∧ MvPolynomial.eval p f = 0 := by
  obtain ⟨x, hx, hxne⟩ := radial_actual_of_positive_dimension Y hY hl hd p
  obtain ⟨i, hi⟩ : ∃ i : Fin n, x i ≠ p i := by
    by_contra h
    push Not at h
    exact hxne (funext h)
  refine ⟨radialCoordinate p i, ?_, ?_⟩
  · intro hf
    have h := hx _ hf
    exact hi (sub_eq_zero.mp (by simpa [radialCoordinate] using h))
  · simp [radialCoordinate]
theorem radial_group_fiber_open {n l : ℕ} (J : AffineFamily.Family n)
    (hl : 1 ≤ l) (hJ : AffineFamily.IsPure J l) (Y : AffineVariety n) (hY : Y ∈ J)
    (p : Point n) (himage : (radialImage p Y).dimension = l)
    (r : AffineVariety n → ℕ)
    (hgen : ∀ V ∈ J, radialImage p V = radialImage p Y → GenericallyFiniteRadialDegree p V (r V)) :
    ∃ (Q : Poly n) (e : ℕ), Q.IsHomogeneous e ∧ Q ∉ (radialImage p Y).ideal ∧
      ∀ z : ProjectivePoint n, MvPolynomial.eval z.rep Q ≠ 0 →
        (∀ V ∈ J, radialImage p V = radialImage p Y → z ∈ (radialImage p Y).points →
          (radialFiber p V z).Finite ∧ (radialFiber p V z).ncard = r V) ∧
        ∀ V ∈ J, radialImage p V = radialImage p Y →
          ∀ W ∈ J, V ≠ W → Disjoint (radialFiber p V z) (radialFiber p W z) := by
  let Z := radialImage p Y
  let G := J.filter (fun V => radialImage p V = Z)
  have hG (V : G) : V.val ∈ J ∧ radialImage p V.val = Z := Finset.mem_filter.mp V.property
  have hZ : Z.IsIrreducible := radialImage_irreducible p Y (hJ Y hY).1
    (radial_actual_of_generic Y p (hgen Y hY rfl))
  letI : Z.ideal.IsPrime := hZ
  have hgw (V : G) : ∃ (g : Poly n) (d : ℕ), g.IsHomogeneous d ∧ g ∉ Z.ideal ∧
      ∀ z ∈ Z.points, MvPolynomial.aeval z.rep g ≠ 0 →
        (radialFiber p V.val z).Finite ∧ (radialFiber p V.val z).ncard = r V.val := by
    obtain ⟨_, g, d, hh, hn, hc⟩ := hgen V.val (hG V).1 (hG V).2
    rw [(hG V).2] at hn hc
    exact ⟨g, d, hh, hn, hc⟩
  choose g d hh hn hc using hgw
  let Pairs := {a : G × J // a.1.val ≠ a.2.val}
  have hpw (a : Pairs) : ∃ (H : Poly n) (e : ℕ), H.IsHomogeneous e ∧ H ∉ Z.ideal ∧
      ∀ z : ProjectivePoint n, MvPolynomial.eval z.rep H ≠ 0 →
        Disjoint (radialFiber p a.val.1.val z) (radialFiber p a.val.2.val z) := by
    let V := a.val.1.val
    let W := a.val.2.val
    have hd : (radialImage p V).dimension = l := by rw [(hG a.val.1).2]; exact himage
    obtain ⟨H, e, hh, hn, hc⟩ := radial_fibers_disjoint_open V W
      (hJ V (hG a.val.1).1).1 (hJ W a.val.2.property).1 hl
      (hJ V (hG a.val.1).1).2 (hJ W a.val.2.property).2 a.property p hd
      (radial_actual_of_generic V p (hgen V (hG a.val.1).1 (hG a.val.1).2))
    rw [(hG a.val.1).2] at hn
    exact ⟨H, e, hh, hn, hc⟩
  choose H e hHhom hHnot hdisj using hpw
  let Q := (∏ V : G, g V) * ∏ a : Pairs, H a
  have hgnot : (∏ V : G, g V) ∉ Z.ideal := by
    intro h
    obtain ⟨V, _, hV⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hn V hV
  have hHPnot : (∏ a : Pairs, H a) ∉ Z.ideal := by
    intro h
    obtain ⟨a, _, ha⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hHnot a ha
  refine ⟨Q, (∑ V : G, d V) + ∑ a : Pairs, e a,
    (MvPolynomial.IsHomogeneous.prod Finset.univ g d (fun V _ => hh V)).mul
      (MvPolynomial.IsHomogeneous.prod Finset.univ H e (fun a _ => hHhom a)),
    (fun h => (hZ.mem_or_mem h).elim hgnot hHPnot), ?_⟩
  intro z hz
  have hparts : (∏ V : G, MvPolynomial.eval z.rep (g V)) ≠ 0 ∧
      (∏ a : Pairs, MvPolynomial.eval z.rep (H a)) ≠ 0 := by
    simpa only [Q, map_mul, map_prod, mul_ne_zero_iff] using hz
  constructor
  · intro V hV hVz hzZ
    let v : G := ⟨V, Finset.mem_filter.mpr ⟨hV, hVz⟩⟩
    apply hc v z hzZ
    exact (Finset.prod_ne_zero_iff.mp hparts.1) v (Finset.mem_univ _)
  · intro V hV hVz W hW hne
    let a : Pairs := ⟨(⟨V, Finset.mem_filter.mpr ⟨hV, hVz⟩⟩, ⟨W, hW⟩), hne⟩
    exact hdisj a z ((Finset.prod_ne_zero_iff.mp hparts.2) a (Finset.mem_univ _))
theorem simultaneous_radial_source_point {n l : ℕ} (J : AffineFamily.Family n)
    (hl : 1 ≤ l) (hJ : AffineFamily.IsPure J l) (Y : AffineVariety n) (hY : Y ∈ J)
    (S : Finset (Point n)) (himage : ∀ p ∈ S, (radialImage p Y).dimension = l)
    (r : Point n → AffineVariety n → ℕ)
    (hgen : ∀ p ∈ S, ∀ V ∈ J, radialImage p V = radialImage p Y →
      GenericallyFiniteRadialDegree p V (r p V)) :
    ∃ y ∈ Y.points, ∀ p ∈ S, ∃ hpy : y ≠ p,
      (∀ V ∈ J, radialImage p V = radialImage p Y →
        (radialFiber p V (radialProjection p y hpy)).Finite ∧
        (radialFiber p V (radialProjection p y hpy)).ncard = r p V) ∧
      ∀ V ∈ J, radialImage p V = radialImage p Y →
        ∀ W ∈ J, V ≠ W →
          Disjoint (radialFiber p V (radialProjection p y hpy))
            (radialFiber p W (radialProjection p y hpy)) := by
  letI : Y.ideal.IsPrime := (hJ Y hY).1
  have hw (p : S) : ∃ f : Poly n, f ∉ Y.ideal ∧ ∀ y ∈ Y.points,
      MvPolynomial.eval y f ≠ 0 → ∃ hpy : y ≠ p.val,
        (∀ V ∈ J, radialImage p.val V = radialImage p.val Y →
          (radialFiber p.val V (radialProjection p.val y hpy)).Finite ∧
          (radialFiber p.val V (radialProjection p.val y hpy)).ncard = r p.val V) ∧
        ∀ V ∈ J, radialImage p.val V = radialImage p.val Y →
          ∀ W ∈ J, V ≠ W →
            Disjoint (radialFiber p.val V (radialProjection p.val y hpy))
              (radialFiber p.val W (radialProjection p.val y hpy)) := by
    obtain ⟨Q, e, hhom, hnot, hopen⟩ := radial_group_fiber_open J hl hJ Y hY p.val
      (himage p.val p.property) (r p.val) (hgen p.val p.property)
    obtain ⟨a, ha, hap⟩ := radial_center_coordinate_separator Y (hJ Y hY).1 hl (hJ Y hY).2 p.val
    refine ⟨a * radialDirectionPullback p.val Q,
      (fun h => (Ideal.IsPrime.mem_or_mem inferInstance h).elim ha
        (radialDirectionPullback_not_mem Y p.val Q hhom hnot)), ?_⟩
    intro y hy hval
    have hparts : MvPolynomial.eval y a ≠ 0 ∧
        MvPolynomial.eval y (radialDirectionPullback p.val Q) ≠ 0 := by
      simpa only [map_mul, mul_ne_zero_iff] using hval
    have hpy : y ≠ p.val := by intro he; exact hparts.1 (he ▸ hap)
    obtain ⟨hcount, hdisj⟩ := hopen (radialProjection p.val y hpy)
      (radialDirectionPullback_nonzero p.val y hpy Q hhom hparts.2)
    have hz : radialProjection p.val y hpy ∈ (radialImage p.val Y).points :=
      ProjectiveVariety.subset_closure _ ⟨y, hy, hpy, rfl⟩
    exact ⟨hpy, fun V hV hVz => hcount V hV hVz hz, hdisj⟩
  choose f hf hgood using hw
  have hprod : (∏ p : S, f p) ∉ Y.ideal := by
    intro h
    obtain ⟨p, _, hp⟩ := Ideal.IsPrime.prod_mem_iff.mp h
    exact hf p hp
  rw [← Y.vanishingIdeal_points, MvPolynomial.mem_vanishingIdeal_iff] at hprod
  push Not at hprod
  obtain ⟨y, hy, hval⟩ := hprod
  refine ⟨y, hy, ?_⟩
  intro p hp
  apply hgood ⟨p, hp⟩ y hy
  have hval' : (∏ p : S, MvPolynomial.eval y (f p)) ≠ 0 := by
    simpa only [map_prod, MvPolynomial.aeval_eq_eval] using hval
  exact (Finset.prod_ne_zero_iff.mp hval') ⟨p,hp⟩ (Finset.mem_univ _)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.NarrowRadialCountSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
def groupRadialFiber {n : ℕ} (J : AffineFamily.Family n) (p : Point n)
    (Y : AffineVariety n) (z : ProjectivePoint n) : Set (Point n) :=
  ⋃ V : J.filter (fun V => radialImage p V = radialImage p Y), radialFiber p V.val z
def groupMovingFiber {n : ℕ} (J : AffineFamily.Family n) (p : Point n)
    (Y : AffineVariety n) (z : ProjectivePoint n) (y : Point n) : Set (Point n) :=
  groupRadialFiber J p Y z \ {y}
theorem groupRadialFiber_count {n : ℕ} (J : AffineFamily.Family n) (p : Point n)
    (Y : AffineVariety n) (z : ProjectivePoint n) (r : AffineVariety n → ℕ)
    (hcount : ∀ V ∈ J, radialImage p V = radialImage p Y →
      (radialFiber p V z).Finite ∧ (radialFiber p V z).ncard = r V)
    (hdisj : ∀ V ∈ J, radialImage p V = radialImage p Y →
      ∀ W ∈ J, V ≠ W → Disjoint (radialFiber p V z) (radialFiber p W z)) :
    (groupRadialFiber J p Y z).Finite ∧ (groupRadialFiber J p Y z).ncard =
      ∑ V ∈ J.filter (fun V => radialImage p V = radialImage p Y), r V := by
  let G := J.filter (fun V => radialImage p V = radialImage p Y)
  have hg (V : G) : V.val ∈ J ∧ radialImage p V.val = radialImage p Y := Finset.mem_filter.mp V.property
  have hf (V : G) : (radialFiber p V.val z).Finite := (hcount V.val (hg V).1 (hg V).2).1
  have hd : Pairwise (fun V W : G => Disjoint (radialFiber p V.val z) (radialFiber p W.val z)) := by
    intro V W hne
    exact hdisj V.val (hg V).1 (hg V).2 W.val (hg W).1
      (fun he => hne (Subtype.ext he))
  refine ⟨Set.finite_iUnion hf, ?_⟩
  change (⋃ V : G, radialFiber p V.val z).ncard = _
  rw [Set.ncard_iUnion_of_finite hf hd, finsum_eq_sum_of_fintype]
  calc
    (∑ V : G, (radialFiber p V.val z).ncard) = ∑ V : G, r V.val :=
      Finset.sum_congr rfl (fun V _ => (hcount V.val (hg V).1 (hg V).2).2)
    _ = ∑ V ∈ G, r V := Finset.sum_coe_sort G r
theorem groupMovingFiber_count {n : ℕ} (J : AffineFamily.Family n) (p y : Point n)
    (Y : AffineVariety n) (hY : Y ∈ J) (hy : y ∈ Y.points) (hpy : y ≠ p)
    (r : AffineVariety n → ℕ)
    (hcount : ∀ V ∈ J, radialImage p V = radialImage p Y →
      (radialFiber p V (radialProjection p y hpy)).Finite ∧
      (radialFiber p V (radialProjection p y hpy)).ncard = r V)
    (hdisj : ∀ V ∈ J, radialImage p V = radialImage p Y →
      ∀ W ∈ J, V ≠ W → Disjoint (radialFiber p V (radialProjection p y hpy))
        (radialFiber p W (radialProjection p y hpy))) :
    (groupMovingFiber J p Y (radialProjection p y hpy) y).Finite ∧
      (groupMovingFiber J p Y (radialProjection p y hpy) y).ncard =
        (∑ V ∈ J.filter (fun V => radialImage p V = radialImage p Y), r V) - 1 := by
  obtain ⟨hf, hc⟩ := groupRadialFiber_count J p Y (radialProjection p y hpy) r hcount hdisj
  have hymem : y ∈ groupRadialFiber J p Y (radialProjection p y hpy) := by
    apply Set.mem_iUnion.mpr
    exact ⟨⟨Y, Finset.mem_filter.mpr ⟨hY, rfl⟩⟩, hy, hpy, rfl⟩
  exact ⟨hf.sdiff, (Set.ncard_sdiff_singleton_of_mem hymem).trans (congrArg (fun c => c-1) hc)⟩
theorem radial_fiber_unique_original_carrier {n : ℕ} (J : AffineFamily.Family n)
    (p : Point n) (V : AffineVariety n) (hV : V ∈ J) (z : ProjectivePoint n)
    (hdisj : ∀ W ∈ J, V ≠ W → Disjoint (radialFiber p V z) (radialFiber p W z))
    (x : Point n) (hx : x ∈ radialFiber p V z) :
    ∀ W ∈ J, x ∈ W.points → W = V := by
  intro W hW hxW
  by_contra hne
  have hw : x ∈ radialFiber p W z := ⟨hxW, hx.2⟩
  exact Set.disjoint_left.mp (hdisj W hW (fun he => hne he.symm)) hx hw
theorem radial_moving_root_parameter {n : ℕ} (p y x : Point n)
    (hpy : y ≠ p) (hxp : x ≠ p) (hxy : x ≠ y)
    (he : radialProjection p x hxp = radialProjection p y hpy) :
    ∃! t : ℂ, p = y + t • (x-y) := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ (x-p) (y-p)
    (sub_ne_zero.mpr hxp) (sub_ne_zero.mpr hpy)).mp he
  have ha1 : a-1 ≠ 0 := by
    intro h
    have heq : a = 1 := sub_eq_zero.mp h
    rw [heq, one_smul] at ha
    exact hxy (by simpa only [sub_left_inj] using ha.symm)
  have hline : x-y = (a-1) • (y-p) := by
    rw [sub_smul, one_smul, ha]
    abel
  refine ⟨-(a-1)⁻¹, ?_, ?_⟩
  · change p = y + (-(a-1)⁻¹) • (x-y)
    rw [hline, smul_smul, neg_mul, inv_mul_cancel₀ ha1, neg_one_smul]
    abel
  · intro t ht
    apply smul_left_injective ℂ (sub_ne_zero.mpr hxy)
    change t • (x-y) = -(a-1)⁻¹ • (x-y)
    apply add_left_cancel (a := y)
    rw [← ht, hline, smul_smul, neg_mul, inv_mul_cancel₀ ha1, neg_one_smul]
    abel
theorem radial_moving_parameter_endpoints {n : ℕ} (p y x : Point n)
    (hpy : y ≠ p) (hxp : x ≠ p) (t : ℂ) (ht : p = y + t • (x-y)) :
    t ≠ 0 ∧ t ≠ 1 := by
  constructor
  · intro he
    rw [he, zero_smul, add_zero] at ht
    exact hpy ht.symm
  · intro he
    rw [he, one_smul, add_sub_cancel] at ht
    exact hxp ht.symm
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackE.AssignedMass
noncomputable section
namespace DistinctDistances.SparseCones
open scoped BigOperators
noncomputable section
open Classical in
theorem submass_eq_assigned_card {d j : ℕ} {regime : Regime d}
    (D : TrackA.SeparatedDepthData regime j) (i : ℕ) (J : AffineFamily.Family d) :
    D.submass i J = (((D.targets i).filter (fun q => D.owner i q ∈ J)).card : ℝ) := by
  classical
  unfold TrackA.SeparatedDepthData.submass TrackA.SeparatedDepthData.mass
  calc
    _ = ∑ Y ∈ J, ∑ q ∈ (D.targets i).filter (fun q => D.owner i q = Y), (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro Y hY
      simp
    _ = ∑ q ∈ (D.targets i).filter (fun q => D.owner i q ∈ J), (1 : ℝ) :=
      Finset.sum_fiberwise_eq_sum_filter (D.targets i) J (D.owner i) (fun _ => (1 : ℝ))
    _ = _ := by simp
end
end DistinctDistances.SparseCones
end
