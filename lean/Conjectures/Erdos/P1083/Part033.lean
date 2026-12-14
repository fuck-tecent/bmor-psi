import Mathlib
import Conjectures.Erdos.P1083.Part031

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.Foundations.Projection
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
abbrev LinearProjection (n m : ℕ) := Point n →ₗ[ℂ] Point m
def linearCoordinate {n m : ℕ} (φ : LinearProjection n m) (j : Fin m) : Poly n :=
  ∑ i : Fin n, MvPolynomial.C (φ (Pi.single i 1) j) * MvPolynomial.X i
def linearPullback {n m : ℕ} (φ : LinearProjection n m) : Poly m →ₐ[ℂ] Poly n :=
  MvPolynomial.aeval (linearCoordinate φ)
structure AffineProjection (n m : ℕ) where
  linear : LinearProjection n m
  offset : Point m
namespace AffineProjection
variable {n m : ℕ}
private theorem linearCoordinate_eval (ψ : LinearProjection n m) (x : Point n) (j : Fin m) :
    MvPolynomial.aeval x (linearCoordinate ψ j) = ψ x j := by
  have hx : x = ∑ i : Fin n, x i • (Pi.single i (1 : ℂ) : Point n) := by
    simpa using ((Pi.basisFun ℂ (Fin n)).sum_repr x).symm
  have hlin : ψ x j = ∑ i : Fin n, x i * ψ (Pi.single i (1 : ℂ)) j := by
    have h := congrFun (congrArg ψ hx) j
    rw [map_sum] at h
    simpa [map_smul, Pi.smul_apply, smul_eq_mul] using h
  rw [linearCoordinate]
  calc
    MvPolynomial.aeval x
        (∑ i : Fin n, MvPolynomial.C (ψ (Pi.single i 1) j) * MvPolynomial.X i) =
      ∑ i : Fin n, ψ (Pi.single i 1) j * x i := by simp
    _ = ∑ i : Fin n, x i * ψ (Pi.single i 1) j := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = ψ x j := hlin.symm
def apply (φ : AffineProjection n m) (x : Point n) : Point m := φ.linear x + φ.offset
def pullback (φ : AffineProjection n m) : Poly m →ₐ[ℂ] Poly n :=
  MvPolynomial.aeval (fun j => linearCoordinate φ.linear j + MvPolynomial.C (φ.offset j))
def image (φ : AffineProjection n m) (V : AffineVariety n) : AffineVariety m :=
  ⟨V.ideal.comap φ.pullback.toRingHom,
    Ideal.IsRadical.comap φ.pullback.toRingHom V.isRadical⟩
def fiber (φ : AffineProjection n m) (V : AffineVariety n) (y : Point m) : Set (Point n) :=
  {x | x ∈ V ∧ φ.apply x = y}
def GenericallyFiniteOfDegree (φ : AffineProjection n m) (V : AffineVariety n) (r : ℕ) : Prop :=
  0 < r ∧ ∃ g : Poly m, g ∉ (φ.image V).ideal ∧
    ∀ y ∈ (φ.image V).points, MvPolynomial.aeval y g ≠ 0 →
      (φ.fiber V y).Finite ∧ (φ.fiber V y).ncard = r
theorem eval_pullback (φ : AffineProjection n m) (x : Point n) (f : Poly m) :
    MvPolynomial.aeval x (φ.pullback f) = MvPolynomial.aeval (φ.apply x) f := by
  change MvPolynomial.aeval x
    (MvPolynomial.aeval
      (fun j => linearCoordinate φ.linear j + MvPolynomial.C (φ.offset j)) f) = _
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun g : Fin m → ℂ => MvPolynomial.aeval g f)
  funext j
  change MvPolynomial.aeval x
    (linearCoordinate φ.linear j + MvPolynomial.C (φ.offset j)) =
      φ.linear x j + φ.offset j
  rw [map_add, linearCoordinate_eval, MvPolynomial.aeval_C]
  simp
theorem image_eq_closure (φ : AffineProjection n m) (V : AffineVariety n) :
    φ.image V = AffineVariety.closure (φ.apply '' V.points) := by
  apply AffineVariety.ext
  change V.ideal.comap φ.pullback.toRingHom =
    MvPolynomial.vanishingIdeal ℂ (φ.apply '' V.points)
  ext f
  rw [Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff]
  constructor
  · intro hf y hy
    have hvan : φ.pullback f ∈ MvPolynomial.vanishingIdeal ℂ V.points := by
      rw [AffineVariety.vanishingIdeal_points]
      exact hf
    obtain ⟨x, hx, rfl⟩ := hy
    rw [← eval_pullback]
    exact (MvPolynomial.mem_vanishingIdeal_iff.mp hvan) x hx
  · intro hf
    rw [← AffineVariety.vanishingIdeal_points]
    apply MvPolynomial.mem_vanishingIdeal_iff.mpr
    intro x hx
    change MvPolynomial.aeval x (φ.pullback f) = 0
    rw [eval_pullback]
    exact hf (φ.apply x) ⟨x, hx, rfl⟩
theorem image_irreducible (φ : AffineProjection n m) (V : AffineVariety n)
    (hV : V.IsIrreducible) : (φ.image V).IsIrreducible := by
  letI : V.ideal.IsPrime := hV
  exact Ideal.IsPrime.comap φ.pullback.toRingHom
end AffineProjection
def projectiveImage {n m : ℕ} (φ : LinearProjection n m) (V : ProjectiveVariety n) :
    ProjectiveVariety m :=
  ProjectiveVariety.closure {p | ∃ v : Point n, ∃ hv : v ≠ 0,
    Projectivization.mk ℂ v hv ∈ V ∧ ∃ hφ : φ v ≠ 0, Projectivization.mk ℂ (φ v) hφ = p}
def radialProjection {n : ℕ} (p x : Point n) (hx : x ≠ p) : ProjectivePoint n :=
  Projectivization.mk ℂ (x-p) (sub_ne_zero.mpr hx)
def radialImage {n : ℕ} (p : Point n) (V : AffineVariety n) : ProjectiveVariety n :=
  ProjectiveVariety.closure {z | ∃ x ∈ V.points, ∃ hx : x ≠ p, radialProjection p x hx = z}
def radialFiber {n : ℕ} (p : Point n) (V : AffineVariety n) (z : ProjectivePoint n) :
    Set (Point n) :=
  {x | x ∈ V.points ∧ ∃ hx : x ≠ p, radialProjection p x hx = z}
def GenericallyFiniteRadialDegree {n : ℕ} (p : Point n) (V : AffineVariety n) (r : ℕ) : Prop :=
  0 < r ∧ ∃ (g : Poly n) (D : ℕ), g.IsHomogeneous D ∧ g ∉ (radialImage p V).ideal ∧
    ∀ z ∈ (radialImage p V).points, MvPolynomial.aeval z.rep g ≠ 0 →
      (radialFiber p V z).Finite ∧ (radialFiber p V z).ncard = r
private def radialParameter {n : ℕ} (p : Point n) : Poly n →ₐ[ℂ] Polynomial (Poly n) :=
  MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C
    (MvPolynomial.X i - MvPolynomial.C (p i)))
private theorem radialParameter_eval {n : ℕ} (p x : Point n) (f : Poly n) (c : ℂ) :
    ((radialParameter p f).map (MvPolynomial.aeval x).toRingHom).eval c =
      MvPolynomial.aeval (fun i => c * (x i - p i)) f := by
  let e : Poly n →+* ℂ := (MvPolynomial.aeval x).toRingHom
  let ρ : Polynomial (Poly n) →+* ℂ :=
    (Polynomial.evalRingHom c).comp (Polynomial.mapRingHom e)
  have h : ρ.comp (radialParameter p).toRingHom =
      (MvPolynomial.aeval (fun i => c * (x i - p i))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ρ, e, radialParameter]
    · intro i
      simp [ρ, e, radialParameter]
  change ρ (radialParameter p f) = _
  exact congrArg (fun F : Poly n →+* ℂ => F f) h
private theorem radialParameter_coeff_eval {n : ℕ} (p x : Point n) (f : Poly n) (k : ℕ) :
    MvPolynomial.aeval x ((radialParameter p f).coeff k) =
      ((radialParameter p f).map (MvPolynomial.aeval x).toRingHom).coeff k := by
  simp [Polynomial.coeff_map]
private theorem radial_not_mem_witness {n : ℕ} (p : Point n) (V : AffineVariety n)
    (f : Poly n) (hf : f ∉ (radialImage p V).ideal) :
    ∃ x ∈ V.points, ∃ hx : x ≠ p, ∃ c : ℂ, c ≠ 0 ∧
      ((radialParameter p f).map (MvPolynomial.aeval x).toRingHom).eval c ≠ 0 := by
  change f ∉ ProjectiveVariety.vanishingIdeal
    {z | ∃ x ∈ V.points, ∃ hx : x ≠ p, radialProjection p x hx = z} at hf
  change f ∉ MvPolynomial.vanishingIdeal ℂ
    (ProjectiveVariety.nonzeroRepresentatives
      {z | ∃ x ∈ V.points, ∃ hx : x ≠ p, radialProjection p x hx = z}) at hf
  rw [MvPolynomial.mem_vanishingIdeal_iff] at hf
  push Not at hf
  obtain ⟨v, hv, hvf⟩ := hf
  obtain ⟨hv0, hpv⟩ := hv
  obtain ⟨x, hxV, hxne, hxz⟩ := hpv
  have hproj : Projectivization.mk ℂ v hv0 =
      Projectivization.mk ℂ (x-p) (sub_ne_zero.mpr hxne) := hxz.symm
  obtain ⟨c, hc⟩ :=
    (Projectivization.mk_eq_mk_iff' ℂ v (x-p) hv0 (sub_ne_zero.mpr hxne)).mp hproj
  have hc0 : c ≠ 0 := by
    intro hc'
    have hvz : v = 0 := by simpa [hc'] using hc.symm
    exact hv0 hvz
  have hvf' : MvPolynomial.aeval (c • (x-p)) f ≠ 0 := by
    rw [hc]
    exact hvf
  have hargs : c • (x-p) = fun i => c * (x i - p i) := by
    funext i
    simp [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
  refine ⟨x, hxV, hxne, c, hc0, ?_⟩
  rw [hargs] at hvf'
  rw [radialParameter_eval]
  exact hvf'
theorem radialImage_irreducible {n : ℕ} (p : Point n) (V : AffineVariety n)
    (hV : V.IsIrreducible) (hx : ∃ x ∈ V.points, x ≠ p) :
    (radialImage p V).IsIrreducible := by
  classical
  let T : Set (ProjectivePoint n) :=
    {z | ∃ x ∈ V.points, ∃ hx : x ≠ p, radialProjection p x hx = z}
  change (ProjectiveVariety.vanishingIdeal T).IsPrime
  rw [Ideal.isPrime_iff]
  constructor
  · intro htop
    obtain ⟨x, hxV, hxne⟩ := hx
    have hrep0 : x-p ≠ 0 := sub_ne_zero.mpr hxne
    have hrep : x-p ∈ ProjectiveVariety.nonzeroRepresentatives T := by
      refine ⟨hrep0, ?_⟩
      exact ⟨x, hxV, hxne, rfl⟩
    have hone : (1 : Poly n) ∈ ProjectiveVariety.vanishingIdeal T := by
      rw [htop]
      simp
    have hzero := (MvPolynomial.mem_vanishingIdeal_iff.mp hone) (x-p) hrep
    have hbad : (1 : ℂ) = 0 := by simpa using hzero
    exact one_ne_zero hbad
  · intro f g hfg
    by_contra h
    push Not at h
    obtain ⟨hfnot, hgnot⟩ := h
    have hfgvan : f * g ∈ MvPolynomial.vanishingIdeal ℂ
        (ProjectiveVariety.nonzeroRepresentatives T) := hfg
    obtain ⟨xf, hxfV, hxfne, cf, hcf, hfeval⟩ :=
      radial_not_mem_witness p V f hfnot
    obtain ⟨xg, hxgV, hxgne, cg, hcg, hgeval⟩ :=
      radial_not_mem_witness p V g hgnot
    let Qf := (radialParameter p f).map (MvPolynomial.aeval xf).toRingHom
    let Qg := (radialParameter p g).map (MvPolynomial.aeval xg).toRingHom
    have hQfne : Qf ≠ 0 := by
      intro hzero
      have heval : Qf.eval cf = 0 := by simp [hzero]
      exact hfeval heval
    have hQg_ne : Qg ≠ 0 := by
      intro hzero
      have heval : Qg.eval cg = 0 := by simp [hzero]
      exact hgeval heval
    obtain ⟨kf, hkf⟩ : ∃ k, Qf.coeff k ≠ 0 := by
      by_contra hno
      have hcoeff : ∀ k, Qf.coeff k = 0 := by
        intro k
        by_contra hne
        exact hno ⟨k, hne⟩
      have hzero : Qf = 0 := by
        ext k
        exact hcoeff k
      exact hQfne hzero
    obtain ⟨kg, hkg⟩ : ∃ k, Qg.coeff k ≠ 0 := by
      by_contra hno
      have hcoeff : ∀ k, Qg.coeff k = 0 := by
        intro k
        by_contra hne
        exact hno ⟨k, hne⟩
      have hzero : Qg = 0 := by
        ext k
        exact hcoeff k
      exact hQg_ne hzero
    let af := (radialParameter p f).coeff kf
    let ag := (radialParameter p g).coeff kg
    have hafV : af ∉ V.ideal := by
      intro hmem
      have hzero := MvPolynomial.mem_zeroLocus_iff.mp hxfV af hmem
      change MvPolynomial.aeval xf ((radialParameter p f).coeff kf) = 0 at hzero
      have hcoeff : Qf.coeff kf = 0 := by
        rw [← radialParameter_coeff_eval p xf f kf]
        exact hzero
      exact hkf hcoeff
    have hagV : ag ∉ V.ideal := by
      intro hmem
      have hzero := MvPolynomial.mem_zeroLocus_iff.mp hxgV ag hmem
      change MvPolynomial.aeval xg ((radialParameter p g).coeff kg) = 0 at hzero
      have hcoeff : Qg.coeff kg = 0 := by
        rw [← radialParameter_coeff_eval p xg g kg]
        exact hzero
      exact hkg hcoeff
    obtain ⟨w, hwV, hwne⟩ := hx
    obtain ⟨i, hi⟩ : ∃ i : Fin n, w i ≠ p i := by
      by_contra hno
      apply hwne
      funext i
      by_contra hne
      exact hno ⟨i, hne⟩
    let ℓ : Poly n := MvPolynomial.X i - MvPolynomial.C (p i)
    have hℓw : MvPolynomial.aeval w ℓ ≠ 0 := by
      simpa [ℓ] using (sub_ne_zero.mpr hi)
    have hℓV : ℓ ∉ V.ideal := by
      intro hmem
      exact hℓw (MvPolynomial.mem_zeroLocus_iff.mp hwV ℓ hmem)
    have hprodV : af * ag * ℓ ∉ V.ideal := by
      intro hmem
      rcases hV.mem_or_mem hmem with hpair | hℓ
      · rcases hV.mem_or_mem hpair with haf | hag
        · exact hafV haf
        · exact hagV hag
      · exact hℓV hℓ
    have hprodNotVan : af * ag * ℓ ∉ MvPolynomial.vanishingIdeal ℂ V.points := by
      simpa [AffineVariety.vanishingIdeal_points] using hprodV
    rw [MvPolynomial.mem_vanishingIdeal_iff] at hprodNotVan
    push Not at hprodNotVan
    obtain ⟨y, hyV, hyprod⟩ := hprodNotVan
    have hEvalProd : MvPolynomial.aeval y af * MvPolynomial.aeval y ag *
        MvPolynomial.aeval y ℓ ≠ 0 := by
      simpa only [map_mul] using hyprod
    have hafY : MvPolynomial.aeval y af ≠ 0 := by
      intro hy
      apply hEvalProd
      simp [hy]
    have hagY : MvPolynomial.aeval y ag ≠ 0 := by
      intro hy
      apply hEvalProd
      simp [hy]
    have hℓY : MvPolynomial.aeval y ℓ ≠ 0 := by
      intro hy
      apply hEvalProd
      simp [hy]
    have hyne : y ≠ p := by
      intro hEq
      subst y
      exact hℓY (by simp [ℓ])
    let QfY := (radialParameter p f).map (MvPolynomial.aeval y).toRingHom
    let QgY := (radialParameter p g).map (MvPolynomial.aeval y).toRingHom
    have hQfYcoeff : QfY.coeff kf ≠ 0 := by
      have heval := radialParameter_coeff_eval p y f kf
      change MvPolynomial.aeval y af = QfY.coeff kf at heval
      rw [← heval]
      exact hafY
    have hQgYcoeff : QgY.coeff kg ≠ 0 := by
      have heval := radialParameter_coeff_eval p y g kg
      change MvPolynomial.aeval y ag = QgY.coeff kg at heval
      rw [← heval]
      exact hagY
    have hQfY : QfY ≠ 0 := by
      intro hzero
      exact hQfYcoeff (by simp [hzero])
    have hQgY : QgY ≠ 0 := by
      intro hzero
      exact hQgYcoeff (by simp [hzero])
    let Q := (radialParameter p (f*g)).map (MvPolynomial.aeval y).toRingHom
    have hQ : Q = QfY * QgY := by
      simp [Q, QfY, QgY, radialParameter]
    have hroot : ∀ c : ℂ, c ≠ 0 → Q.eval c = 0 := by
      intro c hc
      have hcy0 : c • (y-p) ≠ 0 := smul_ne_zero hc (sub_ne_zero.mpr hyne)
      have hcy : c • (y-p) ∈ ProjectiveVariety.nonzeroRepresentatives T := by
        refine ⟨hcy0, ?_⟩
        refine ⟨y, hyV, hyne, ?_⟩
        exact ((Projectivization.mk_eq_mk_iff' ℂ (c • (y-p)) (y-p) hcy0
          (sub_ne_zero.mpr hyne)).2 ⟨c, rfl⟩).symm
      have hz := (MvPolynomial.mem_vanishingIdeal_iff.mp hfgvan) (c • (y-p)) hcy
      have hparam := radialParameter_eval p y (f*g) c
      change Q.eval c = _ at hparam
      have hargs : c • (y-p) = fun i => c * (y i - p i) := by
        funext i
        simp [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      rw [hargs] at hz
      rw [hparam]
      exact hz
    have hroots : Set.Infinite {c : ℂ | Q.eval c = 0} := by
      have hcompl : ({(0 : ℂ)} : Set ℂ)ᶜ ⊆ {c : ℂ | Q.eval c = 0} := by
        intro c hc
        have hc0 : c ≠ 0 := by simpa using hc
        exact hroot c hc0
      exact Set.Infinite.mono hcompl (Set.finite_singleton (0 : ℂ)).infinite_compl
    have hQzero : Q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      simpa only [Polynomial.IsRoot, Set.mem_setOf_eq] using hroots
    rw [hQ] at hQzero
    exact (mul_eq_zero.mp hQzero).elim hQfY hQgY
end
end DistinctDistances
end

-- DistinctDistances.TrackA.Definitions
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical Topology
def OrderAtLeast {n : ℕ} {F : Type*} [Field F]
    (f : FieldPoly n F) (x : FieldPoint n F) (r : ℕ) : Prop :=
  f ∈ pointIdealOver x ^ r
def IsolatedPoints {n : ℕ} {F : Type*} [Field F]
    (E : Set (FieldPoly n F)) (S : Finset (FieldPoint n F)) : Prop :=
  ∀ x ∈ S, pointIdealOver x ∈ (Ideal.span E).minimalPrimes
abbrev OriginLocalRing (n : ℕ) (F : Type*) [Field F] :=
  Localization.AtPrime (pointIdealOver (0 : FieldPoint n F))
def FromAffineLists {n : ℕ} (F : AffineFamily.Family n) (L : ℕ) : Prop :=
  ∃ (r : ℕ) (lists : Fin r → AffineFamily.Family n) (bounds : Fin r → ℕ),
    (∀ i, 1 ≤ bounds i ∧ AffineFamily.ComponentsDefinedInDegree (lists i) (bounds i)) ∧
    (∀ V, V ∈ F ↔ ∃ i, V ∈ lists i) ∧ L = ∑ i, bounds i
def FromProjectiveLists {n : ℕ} (F : ProjectiveFamily.Family n) (L : ℕ) : Prop :=
  ∃ (r : ℕ) (lists : Fin r → ProjectiveFamily.Family n) (bounds : Fin r → ℕ),
    (∀ i, 1 ≤ bounds i ∧ ProjectiveFamily.ComponentsDefinedInDegree (lists i) (bounds i)) ∧
    (∀ V, V ∈ F ↔ ∃ i, V ∈ lists i) ∧ L = ∑ i, bounds i
def affineWeightedDegree {n : ℕ} (F : AffineFamily.Family n) (L : ℕ) : ℚ :=
  ∑ V ∈ F, V.degree * (L : ℚ) ^ V.dimension
def projectiveWeightedDegree {n : ℕ} (F : ProjectiveFamily.Family n) (L : ℕ) : ℚ :=
  ∑ V ∈ F, V.degree * (L : ℚ) ^ V.dimension
def boundedJacobianKernel {n : ℕ} (F : AffineFamily.Family n) (D : ℕ) (x : Point n) :
    Submodule ℂ (Point n) :=
  ⨅ f : {f : Poly n // f ∈ (AffineFamily.locus F).ideal ∧ f.totalDegree ≤ D},
    LinearMap.ker (differential f.val x)
def GenericJacobianRank {n : ℕ} (F : AffineFamily.Family n) (V : AffineVariety n)
    (D k : ℕ) : Prop :=
  ∃ g : Poly n, g ∉ V.ideal ∧ ∀ x ∈ V.points, MvPolynomial.eval x g ≠ 0 →
    Module.finrank ℂ (boundedJacobianKernel F D x) = k
def equationLocus {n : ℕ} (E : List (Poly n)) : AffineVariety n :=
  AffineVariety.ofIdeal (Ideal.span {f | f ∈ E})
def SameGermAt {n : ℕ} (V W : AffineVariety n) (x : Point n) : Prop :=
  ∀ᶠ y : Point n in nhds x, (y ∈ V ↔ y ∈ W)
def jacobian {n : ℕ} (E : List (Poly n)) : Matrix (Fin E.length) (Fin n) (Poly n) :=
  fun i j => MvPolynomial.pderiv j (E.get i)
def jacobianMinors {n : ℕ} (E : List (Poly n)) (q : ℕ) : Set (Poly n) :=
  {f | ∃ (rows : Fin q ↪ Fin E.length) (cols : Fin q ↪ Fin n),
    f = Matrix.det ((jacobian E).submatrix rows cols)}
def componentLength {n : ℕ} (I : Ideal (Poly n)) (V : AffineVariety n)
    (hV : V.IsIrreducible) : ℕ∞ := by
  letI : V.ideal.IsPrime := hV
  exact Module.length (Localization.AtPrime V.ideal)
    (Localization.AtPrime V.ideal ⧸ I.map
      (algebraMap (Poly n) (Localization.AtPrime V.ideal)))
def FiniteAffineProjection {n m : ℕ} (φ : AffineProjection n m) (V : AffineVariety n) : Prop :=
  let f : Poly m →+* (Poly n ⧸ V.ideal) :=
    (Ideal.Quotient.mk V.ideal).comp φ.pullback.toRingHom
  letI : Algebra (Poly m) (Poly n ⧸ V.ideal) := f.toAlgebra
  letI : Module (Poly m) (Poly n ⧸ V.ideal) := Algebra.toModule
  Module.Finite (Poly m) (Poly n ⧸ V.ideal)
def projectiveMap {n m : ℕ} (φ : LinearProjection n m) (p : ProjectivePoint n)
    (hp : φ p.rep ≠ 0) : ProjectivePoint m := Projectivization.mk ℂ (φ p.rep) hp
def projectiveFiber {n m : ℕ} (φ : LinearProjection n m) (V : ProjectiveVariety n)
    (z : ProjectivePoint m) : Set (ProjectivePoint n) :=
  {p | p ∈ V.points ∧ ∃ hp : φ p.rep ≠ 0, projectiveMap φ p hp = z}
def GenericallyFiniteProjectiveDegree {n m : ℕ} (φ : LinearProjection n m)
    (V : ProjectiveVariety n) (r : ℕ) : Prop :=
  0 < r ∧ ∃ (g : Poly m) (D : ℕ), g.IsHomogeneous D ∧ g ∉ (projectiveImage φ V).ideal ∧
    ∀ z ∈ (projectiveImage φ V).points, MvPolynomial.eval z.rep g ≠ 0 →
      (projectiveFiber φ V z).Finite ∧ (projectiveFiber φ V z).ncard = r
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.SeparatorParametersSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open MvPolynomial OAI.PiExponentJets.W22
theorem origin_bounded_parameters {F : Type*} [Field F] [IsAlgClosed F]
    (c L : ℕ) (E : Set (FieldPoly c F)) (hE : ∀ f ∈ E, f.totalDegree ≤ L)
    (hmin : pointIdealOver (0 : FieldPoint c F) ∈ (Ideal.span E).minimalPrimes) :
    ∃ f : Fin c → FieldPoly c F,
      (∀ i, (f i).totalDegree ≤ L ∧ f i ∈ Ideal.span E) ∧
      Module.length (OriginLocalRing c F)
        (OriginLocalRing c F ⧸ Ideal.span (Set.range
          (fun i => algebraMap (FieldPoly c F) (OriginLocalRing c F) (f i)))) < ⊤ := by
  let P := pointIdealOver (0 : FieldPoint c F)
  let original : E → FieldPoly c F := Subtype.val
  have hrange : Set.range original = E := by ext p; simp [original]
  have hheight : P.height = (c : ℕ∞) := OAI.QuarticPowerFree.mvPolynomial_maximal_height c P
  have hminimal : P ∈ (Ideal.span (Set.range original)).minimalPrimes := by
    rwa [hrange]
  have hrad := localized_radical_eq_maximal_of_mem_minimalPrimes
    (Ideal.span (Set.range original)) P hminimal
  obtain ⟨cs, _, hlen, hdeg, hcontain, _, hgsrad⟩ :=
    OAI.PiExponentSiegel.W58.polynomialLocal_exists_degree_bounded_regular_parameters
      F c P original L c (fun i => hE i.val i.property) hheight hrad
  let gs := cs.map (Finsupp.linearCombination F original)
  change gs.length = c at hlen
  let f : Fin c → FieldPoly c F := fun i => gs.get ⟨i.val, by omega⟩
  have hlist : Set.range f = {p | p ∈ gs} := by
    ext p
    constructor
    · rintro ⟨i, rfl⟩
      exact List.get_mem gs _
    · intro hp
      obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
      exact ⟨⟨i.val, by omega⟩, hi⟩
  have hideal : Ideal.span (Set.range f) = Ideal.ofList gs := by
    rw [hlist]
  have hgsmin := mem_minimalPrimes_of_localized_radical (Ideal.ofList gs) P hgsrad
  have hfdeg (i : Fin c) : (f i).totalDegree ≤ L := hdeg _ (List.get_mem gs _)
  have hfin := finiteLength_localized_minimal_quotient
    (Ideal.span (Set.range f)) P (hideal ▸ hgsmin)
  have hmap : (Ideal.span (Set.range f)).map
      (algebraMap (FieldPoly c F) (OriginLocalRing c F)) =
      Ideal.span (Set.range (fun i => algebraMap (FieldPoly c F) (OriginLocalRing c F) (f i))) := by
    rw [Ideal.map_span, ← Set.range_comp]
    rfl
  rw [hmap] at hfin
  refine ⟨f, ?_, Module.length_ne_top_iff.mpr hfin |>.lt_top⟩
  intro i
  refine ⟨hfdeg i, ?_⟩
  rw [← hrange]
  apply hcontain
  change f i ∈ Ideal.span {p | p ∈ gs}
  exact Ideal.subset_span (List.get_mem gs _)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.AffineCutHilbertSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
open Filter MvPolynomial OAI.QuarticPowerFree
abbrev affineFilteredSpace {n : ℕ} (I : Ideal (Poly n)) (D : ℕ) :=
  (totalSpace D).map (Ideal.Quotient.mkₐ ℂ I).toLinearMap
instance affineFilteredSpace_finite {n : ℕ} (I : Ideal (Poly n)) (D : ℕ) :
    Module.Finite ℂ (affineFilteredSpace I D) := by
  letI := totalSpace_finite (n := n) (K := ℂ) D
  infer_instance
set_option maxHeartbeats 800000 in
theorem affine_colon_step_rank {n : ℕ} (I : Ideal (Poly n)) (a : Poly n) (T : ℕ) :
    Module.finrank ℂ (affineFilteredSpace (I.colon {a}) T) +
      Module.finrank ℂ (affineFilteredSpace (I ⊔ Ideal.span {a}) (T+a.totalDegree)) ≤
    Module.finrank ℂ (affineFilteredSpace I (T+a.totalDegree)) := by
  let P := I.colon {a}
  let J := I ⊔ Ideal.span {a}
  let G := affineFilteredSpace P T
  let F := affineFilteredSpace I (T+a.totalDegree)
  let μ : (Poly n ⧸ P) →ₗ[ℂ] (Poly n ⧸ I) :=
    (P.liftQ (I.mkQ.comp (LinearMap.mulLeft (Poly n) a)) (by
      intro q hq
      change Ideal.Quotient.mk I (a*q) = 0
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      simpa only [smul_eq_mul, mul_comm] using (Submodule.mem_colon_singleton.mp hq))).restrictScalars ℂ
  have hμ (q : Poly n) : μ (Ideal.Quotient.mk P q) = Ideal.Quotient.mk I (a*q) := rfl
  have hμinj : Function.Injective μ := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearMap.mem_ker, hμ] at hx
    have hq : q ∈ P := by
      apply Submodule.mem_colon_singleton.mpr
      simpa only [smul_eq_mul, mul_comm] using Ideal.Quotient.eq_zero_iff_mem.mp hx
    simpa only [Submodule.mem_bot] using Ideal.Quotient.eq_zero_iff_mem.mpr hq
  let g : G →ₗ[ℂ] F :=
    { toFun := fun x => ⟨μ x.val, by
        obtain ⟨q, hq, hqx⟩ := x.property
        change Ideal.Quotient.mk P q = x.val at hqx
        refine ⟨a*q, ?_, ?_⟩
        · apply mem_totalSpace.mpr
          exact (totalDegree_mul a q).trans
            ((Nat.add_le_add_left (mem_totalSpace.mp hq) _).trans_eq (Nat.add_comm _ _))
        · change Ideal.Quotient.mk I (a*q) = μ x.val
          rw [← hμ, hqx]⟩
      map_add' := by intro x y; apply Subtype.ext; exact μ.map_add _ _
      map_smul' := by intro c x; apply Subtype.ext; exact μ.map_smul c x.val }
  let π := (Ideal.Quotient.factorₐ ℂ (show I ≤ J from le_sup_left)).toLinearMap.domRestrict F
  have hg : Function.Injective g := fun x y h => Subtype.ext (hμinj (congrArg Subtype.val h))
  have hgle : LinearMap.range g ≤ LinearMap.ker π := by
    rintro x ⟨y, rfl⟩
    obtain ⟨q, hq, hqy⟩ := y.property
    change Ideal.Quotient.mk P q = y.val at hqy
    change (Ideal.Quotient.factorₐ ℂ (show I ≤ J from le_sup_left)) (μ y.val) = 0
    rw [← hqy, hμ]
    change Ideal.Quotient.mk J (a*q) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.mul_mem_right q _
      ((show Ideal.span {a} ≤ J from le_sup_right) (Ideal.subset_span rfl))
  have hk : Module.finrank ℂ G ≤ Module.finrank ℂ (LinearMap.ker π) := by
    rw [← LinearMap.finrank_range_of_inj hg]
    exact Submodule.finrank_mono hgle
  have hdim := π.finrank_range_add_finrank_ker
  have hr : LinearMap.range π = affineFilteredSpace J (T+a.totalDegree) := by
    ext z
    constructor
    · rintro ⟨⟨y, q, hq, rfl⟩, rfl⟩
      exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨Ideal.Quotient.mk I q, ⟨q, hq, rfl⟩⟩, rfl⟩
  rw [hr] at hdim
  exact (Nat.add_le_add_right hk _).trans_eq (by
    rw [Nat.add_comm]
    exact hdim)
theorem affine_hilbert_degree_mono {n : ℕ} (I J : Ideal (Poly n)) (hIJ : I ≤ J) :
    (coordinateHilbert J).natDegree ≤ (coordinateHilbert I).natDegree := by
  apply natDegree_le_of_eventually_nat_eval_bounds
  · filter_upwards [coordinateHilbert_eventually J] with T hT
    rw [← hT]
    positivity
  · filter_upwards [coordinateHilbert_eventually I, coordinateHilbert_eventually J] with T hI hJ
    rw [← hI, ← hJ]
    exact_mod_cast quotient_hilbert_le I J hIJ T
theorem affine_hilbert_coefficient_nonneg {n : ℕ} (I : Ideal (Poly n)) (k : ℕ)
    (hdeg : (coordinateHilbert I).natDegree ≤ k) :
    0 ≤ (coordinateHilbert I).coeff k := by
  have h0 : (0 : Polynomial ℚ).natDegree ≤ k := by simp
  have hval : ∀ᶠ T : ℕ in atTop,
      (0 : Polynomial ℚ).eval (T : ℚ) ≤ (coordinateHilbert I).eval (T : ℚ) := by
    filter_upwards [coordinateHilbert_eventually I] with T hT
    rw [← hT]
    simp only [Polynomial.eval_zero]
    positivity
  simpa using coeff_le_of_eventually_nat_eval_le 0 (coordinateHilbert I) k h0 hdeg hval
theorem affine_colon_step_coefficient {n : ℕ} (I : Ideal (Poly n)) (a : Poly n) (k : ℕ)
    (hI : (coordinateHilbert I).natDegree ≤ k)
    (hP : (coordinateHilbert (I.colon {a})).natDegree ≤ k) :
    (coordinateHilbert (I.colon {a})).coeff k +
      (coordinateHilbert (I ⊔ Ideal.span {a})).coeff k ≤ (coordinateHilbert I).coeff k := by
  let P := coordinateHilbert (I.colon {a})
  let Q := coordinateHilbert (I ⊔ Ideal.span {a})
  let U := coordinateHilbert I
  let d := a.totalDegree
  have hQ : Q.natDegree ≤ k := (affine_hilbert_degree_mono I _ le_sup_left).trans hI
  have hleft : (P + Polynomial.taylor (d : ℚ) Q).natDegree ≤ k :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hP (by simpa using hQ))
  have hright : (Polynomial.taylor (d : ℚ) U).natDegree ≤ k := by simpa using hI
  have hval : ∀ᶠ T : ℕ in atTop,
      (P + Polynomial.taylor (d : ℚ) Q).eval (T : ℚ) ≤
        (Polynomial.taylor (d : ℚ) U).eval (T : ℚ) := by
    have hQev := (tendsto_add_atTop_nat d).eventually (coordinateHilbert_eventually (I ⊔ Ideal.span {a}))
    have hUev := (tendsto_add_atTop_nat d).eventually (coordinateHilbert_eventually I)
    filter_upwards [coordinateHilbert_eventually (I.colon {a}), hQev, hUev] with T hPev hQev hUev
    have hbound := affine_colon_step_rank I a T
    simp only [Polynomial.eval_add, Polynomial.taylor_eval]
    change P.eval (T : ℚ) + Q.eval ((T : ℚ)+(d : ℚ)) ≤ U.eval ((T : ℚ)+(d : ℚ))
    rw [← Nat.cast_add, ← hPev, ← hQev, ← hUev]
    exact_mod_cast hbound
  have hc := coeff_le_of_eventually_nat_eval_le _ _ k hleft hright hval
  rw [Polynomial.coeff_add, coeff_taylor_high Q (d : ℚ) k hQ,
    coeff_taylor_high U (d : ℚ) k hI] at hc
  exact hc
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.AffineMultiplicityBudgetSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
open Filter OAI.QuarticPowerFree
theorem affine_hilbert_top {n : ℕ} :
    coordinateHilbert (⊤ : Ideal (Poly n)) = 0 := by
  apply polynomial_eq_of_eventually_nat_eval_eq
  filter_upwards [coordinateHilbert_eventually (⊤ : Ideal (Poly n))] with T hT
  rw [← hT]
  have hz : Module.finrank ℂ (affineFilteredSpace (⊤ : Ideal (Poly n)) T) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [hz]
  simp
theorem coefficient_filtration_telescope (U V : ℕ → ℚ) (N : ℕ)
    (hstep : ∀ i < N, U (i+1) + V i ≤ U i) :
    (∑ i ∈ Finset.range N, V i) + U N ≤ U 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hprev := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    rw [Finset.sum_range_succ]
    have hlast := hstep N (Nat.lt_succ_self _)
    linarith
theorem affine_component_multiplicity_sum {n : ℕ} {τ : Type*} [Fintype τ]
    (I : Ideal (Poly n)) (k : ℕ) (hdeg : (coordinateHilbert I).natDegree ≤ k)
    (Q : τ → Ideal (Poly n)) (hQ : ∀ a, Q a ∈ I.minimalPrimes)
    (hQinj : Function.Injective Q) (hdim : ∀ a, affineDimension (Q a) = k) :
    ∃ m : τ → ℕ,
      (∀ a, ∀ hprime : (Q a).IsPrime,
        (letI := hprime; Module.length (Localization.AtPrime (Q a))
          (Localization.AtPrime (Q a) ⧸ I.map
            (algebraMap (Poly n) (Localization.AtPrime (Q a))))) = (m a : ℕ∞)) ∧
      (∑ a, (m a : ℚ) * affineDegree (Q a)) ≤
        (k.factorial : ℚ) * (coordinateHilbert I).coeff k := by
  obtain ⟨N, J, f, hmono, hstart, hend, hstep⟩ := affine_cyclic_prime_filtration (Poly n) I
  have hIle : ∀ i, I ≤ J i := fun i => hstart.symm.le.trans
    ((monotone_nat_of_le_succ hmono) (Nat.zero_le i))
  let P : ℕ → Ideal (Poly n) := fun i => (J i).colon {f i}
  have hIP : ∀ i, I ≤ P i := by
    intro i x hx
    apply Submodule.mem_colon_singleton.mpr
    exact (J i).mul_mem_right (f i) (hIle i hx)
  have hJdeg : ∀ i, (coordinateHilbert (J i)).natDegree ≤ k := fun i =>
    (affine_hilbert_degree_mono I (J i) (hIle i)).trans hdeg
  have hPdeg : ∀ i, (coordinateHilbert (P i)).natDegree ≤ k := fun i =>
    (affine_hilbert_degree_mono I (P i) (hIP i)).trans hdeg
  let U : ℕ → ℚ := fun i => (coordinateHilbert (J i)).coeff k
  let W : ℕ → ℚ := fun i => (coordinateHilbert (P i)).coeff k
  have hcoef : ∀ i < N, U (i+1) + W i ≤ U i := by
    intro i hi
    have h := affine_colon_step_coefficient (J i) (f i) k (hJdeg i) (hPdeg i)
    rw [← (hstep i hi).2] at h
    simpa only [U, W, P, add_comm] using h
  have ht := coefficient_filtration_telescope U W N hcoef
  have hUend : U N = 0 := by simp [U, hend, affine_hilbert_top]
  have hUzero : U 0 = (coordinateHilbert I).coeff k := by
    dsimp [U]
    rw [hstart]
  rw [hUend, add_zero, hUzero] at ht
  let m : τ → ℕ := fun a => ∑ i ∈ Finset.range N, if P i = Q a then 1 else 0
  have hm : ∀ a, ∀ hprime : (Q a).IsPrime,
      (letI := hprime; Module.length (Localization.AtPrime (Q a))
        (Localization.AtPrime (Q a) ⧸ I.map
          (algebraMap (Poly n) (Localization.AtPrime (Q a))))) = (m a : ℕ∞) := by
    intro a hprime
    letI := hprime
    have h := OAI.PiExponentJets.W22.localized_cyclic_filtration_length I (Q a) (hQ a)
      J hmono hstart N hend f (fun i hi => (hstep i hi).2) (fun i hi => (hstep i hi).1)
    simpa only [m, P, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] using h
  refine ⟨m, hm, ?_⟩
  have hg := OAI.PiExponentJets.W22.grouped_count_weighted_sum_eq N P Q
    (fun a => (k.factorial : ℚ) * (coordinateHilbert (Q a)).coeff k)
  have hsum : (∑ a, (m a : ℚ) * affineDegree (Q a)) =
      ∑ i ∈ Finset.range N, ∑ a,
        if P i = Q a then (k.factorial : ℚ) * (coordinateHilbert (Q a)).coeff k else 0 := by
    calc
      _ = ∑ a, (m a : ℚ) * ((k.factorial : ℚ) * (coordinateHilbert (Q a)).coeff k) := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [affineDegree, hdim a]
      _ = _ := hg
  rw [hsum]
  have hgroup : (∑ i ∈ Finset.range N, ∑ a,
      if P i = Q a then (k.factorial : ℚ) * (coordinateHilbert (Q a)).coeff k else 0) ≤
      (k.factorial : ℚ) * ∑ i ∈ Finset.range N, W i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    apply OAI.PiExponentJets.W22.distinct_selected_factor_weight_le Q hQinj (P i)
      (fun a => (k.factorial : ℚ) * (coordinateHilbert (Q a)).coeff k)
      ((k.factorial : ℚ) * W i)
    · exact mul_nonneg (Nat.cast_nonneg _) (affine_hilbert_coefficient_nonneg (P i) k (hPdeg i))
    · intro a heq
      dsimp [W]
      rw [heq]
  exact hgroup.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.WeightedCutSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
open OAI.QuarticPowerFree
theorem weighted_cut_core {n : ℕ} (V : AffineVariety n) (hV : V.IsIrreducible)
    (k : ℕ) (hdim : V.dimension = k+1) (f : Poly n) (hf : f ∉ V.ideal)
    (F : AffineFamily.Family n)
    (hF : ∀ W ∈ F, W.IsComponentOf (V.ideal ⊔ Ideal.span {f})) :
    ∃ m : AffineVariety n → ℕ,
      (∀ W ∈ F, ∀ hW : W.IsIrreducible,
        componentLength (V.ideal ⊔ Ideal.span {f}) W hW = (m W : ℕ∞)) ∧
      (∑ W ∈ F, (m W : ℚ) * W.degree) ≤ (f.totalDegree : ℚ) * V.degree := by
  letI : V.ideal.IsPrime := hV
  let I := V.ideal ⊔ Ideal.span {f}
  let Q : F → Ideal (Poly n) := fun W => W.val.ideal
  have hQ : ∀ W : F, Q W ∈ I.minimalPrimes := fun W => hF W.val W.property
  have hQinj : Function.Injective Q := by
    intro W Z h
    exact Subtype.ext (AffineVariety.ext h)
  have hchild : ∀ W : F, affineDimension (Q W) = k := by
    intro W
    letI : (Q W).IsPrime := (hQ W).isPrime
    exact proper_cut_component_dimension V.ideal (Q W) f hf (hQ W) hdim
  have hcut := proper_cut_hilbert_polynomial V.ideal f hf
    (coordinateHilbert V.ideal) (coordinateHilbert I)
    ((coordinateHilbert_eventually V.ideal).mono (fun _ h => h.symm))
    ((coordinateHilbert_eventually I).mono (fun _ h => h.symm)) k hdim.le
  obtain ⟨m₀, hm₀, hbudget⟩ := affine_component_multiplicity_sum I k hcut.1 Q hQ hQinj hchild
  let m : AffineVariety n → ℕ := fun W => if hW : W ∈ F then m₀ ⟨W,hW⟩ else 0
  refine ⟨m, ?_, ?_⟩
  · intro W hWF hW
    have hlen := hm₀ ⟨W,hWF⟩ hW
    simpa only [m, dite_eq_left hWF, componentLength, Q, I] using hlen
  · have hsum : (∑ W ∈ F, (m W : ℚ) * W.degree) =
        ∑ W : F, (m₀ W : ℚ) * affineDegree (Q W) := by
      rw [← Finset.sum_coe_sort F]
      apply Finset.sum_congr rfl
      intro W hW
      simp only [m, dite_eq_left W.property, Q]
    rw [hsum]
    calc
      _ ≤ (k.factorial : ℚ) * (coordinateHilbert I).coeff k := hbudget
      _ ≤ (k.factorial : ℚ) *
          ((f.totalDegree : ℚ) * (k+1) * (coordinateHilbert V.ideal).coeff (k+1)) :=
        mul_le_mul_of_nonneg_left hcut.2 (Nat.cast_nonneg _)
      _ = (f.totalDegree : ℚ) * V.degree := by
        change _ = (f.totalDegree : ℚ) * affineDegree V.ideal
        rw [affineDegree, show affineDimension V.ideal = k+1 from hdim, Nat.factorial_succ]
        push_cast
        ring
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.HomogeneousNormalizationSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
local instance ddLocal403x5z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
open OAI.PiExponentJets.W64
def homogeneousQuotientGrading {n : ℕ} (I : Ideal (Poly n))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ)) :
    GradedAlgebra (quotientSection I) where
  toDecomposition :=
    (OAI.PiExponentJets.W25.quotientSection_isInternal I hI).chooseDecomposition
  one_mem := by
    refine ⟨1, MvPolynomial.isHomogeneous_one _ _, ?_⟩
    exact map_one (Ideal.Quotient.mk I)
  mul_mem := by
    intro a b p q hp hq
    obtain ⟨f, hf, rfl⟩ := hp
    obtain ⟨g, hg, rfl⟩ := hq
    exact ⟨f * g, hf.mul hg, map_mul (Ideal.Quotient.mk I) f g⟩
theorem quotient_coordinate_adjoin {n : ℕ} (I : Ideal (Poly n)) :
    Algebra.adjoin ℂ (Set.range (fun i : Fin n => Ideal.Quotient.mk I (MvPolynomial.X i))) = ⊤ := by
  let q := Ideal.Quotient.mkₐ ℂ I
  have h := congrArg (Subalgebra.map q) (MvPolynomial.adjoin_range_X (R := ℂ) (σ := Fin n))
  simpa only [q, Ideal.Quotient.mkₐ_eq_mk, AlgHom.map_adjoin, ← Set.range_comp, Function.comp_def, Algebra.map_top,
    (AlgHom.range_eq_top q).mpr Ideal.Quotient.mk_surjective] using h
theorem normalization_finite_of_integral_coordinates {n s : ℕ}
    (I : Ideal (Poly n)) (z : Fin s → Poly n ⧸ I)
    (hi : ∀ i : Fin n, IsIntegral (Algebra.adjoin ℂ (Set.range z))
      (Ideal.Quotient.mk I (MvPolynomial.X i))) :
    (MvPolynomial.aeval (R := ℂ) z).Finite := by
  let Q := Poly n ⧸ I
  let x : Fin n → Q := fun i => Ideal.Quotient.mk I (MvPolynomial.X i)
  let g : Poly s →ₐ[ℂ] Q := MvPolynomial.aeval (R := ℂ) z
  let B := g.range
  have hx : Algebra.adjoin ℂ (Set.range x) = ⊤ := quotient_coordinate_adjoin I
  have hxi (i : Fin n) : IsIntegral B (x i) := by
    change IsIntegral (MvPolynomial.aeval (R := ℂ) z).range (x i)
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact hi i
  have hXB : Algebra.adjoin B (Set.range x) = ⊤ := by
    have hle : Algebra.adjoin ℂ (Set.range x) ≤
        (Algebra.adjoin B (Set.range x)).restrictScalars ℂ :=
      Algebra.adjoin_le_iff.mpr Algebra.subset_adjoin
    apply eq_top_iff.mpr
    intro a _
    exact hle (by rw [hx]; trivial)
  let : Module.Finite B (Algebra.adjoin B (Set.range x)) :=
    Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range x)
      (by rintro a ⟨i, rfl⟩; exact hxi i)
  let : Module.Finite B Q := Module.Finite.of_surjective
    (Algebra.adjoin B (Set.range x)).val.toLinearMap
    (fun a => ⟨⟨a, by rw [hXB]; trivial⟩, rfl⟩)
  have hv : B.val.Finite := by
    change (algebraMap B Q).Finite
    exact RingHom.finite_algebraMap.mpr inferInstance
  have hr : g.rangeRestrict.Finite :=
    AlgHom.Finite.of_surjective _ g.rangeRestrict_surjective
  exact hv.comp hr
theorem homogeneous_quotient_linear_normalization {n : ℕ} (I : Ideal (Poly n))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ)) (hne : I ≠ ⊤) :
    ∃ s : ℕ, s ≤ n ∧ ∃ z : Fin s → Poly n ⧸ I,
      (∀ j, z j ∈ quotientSection I 1) ∧
      (∀ j, z j ∈ Submodule.span ℂ
        (Set.range (fun i : Fin n => Ideal.Quotient.mk I (MvPolynomial.X i)))) ∧
      Function.Injective (MvPolynomial.aeval (R := ℂ) z) ∧ (MvPolynomial.aeval (R := ℂ) z).Finite := by
  let Q := Poly n ⧸ I
  let : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hne
  let : GradedAlgebra (quotientSection I) := homogeneousQuotientGrading I hI
  let x : Fin n → Q := fun i => Ideal.Quotient.mk I (MvPolynomial.X i)
  have hx (i : Fin n) : x i ∈ quotientSection I 1 :=
    ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X _ _, rfl⟩
  obtain ⟨s, hs, z, hz, hzi, hxi⟩ :=
    OAI.Lech.LinearNormalization.exists_linear_normalization (quotientSection I) x hx
  have hspan : Submodule.span ℂ (Set.range x) ≤ quotientSection I 1 :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hx i)
  exact ⟨s, hs, z, (fun j => hspan (hz j)), hz, hzi,
    normalization_finite_of_integral_coordinates I z hxi⟩
theorem homogeneous_normalization_dimension {n s : ℕ} (I : Ideal (Poly n))
    (z : Fin s → Poly n ⧸ I) (hi : Function.Injective (MvPolynomial.aeval (R := ℂ) z))
    (hf : (MvPolynomial.aeval (R := ℂ) z).Finite) :
    ringKrullDim (Poly n ⧸ I) = (s : WithBot ℕ∞) := by
  have h := OAI.PiExponentJets.W24.ringKrullDim_eq_of_integral_injective
    (MvPolynomial.aeval (R := ℂ) z).toRingHom hi hf.to_isIntegral
  simpa only [MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, ENat.card_eq_coe_natCard, Nat.card_fin, zero_add,
    WithBot.coe_natCast] using h
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.FixedCoordinateNormalizationSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open DirectSum
local instance ddLocal407x6z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
universe u v
theorem graded_linear_parameters_span_low_degrees
    {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (G : ℕ → Submodule K A) [GradedAlgebra G]
    {s : ℕ} (z : Fin s → A) (hz : ∀ i, z i ∈ G 1) (c : ℕ)
    (hc : ∀ n, c ≤ n → ∀ a ∈ G n, a ∈ Ideal.span (Set.range z)) :
    Submodule.span (Algebra.adjoin K (Set.range z))
      (((Finset.range (c+1)).sup G : Submodule K A) : Set A) = ⊤ := by
  let B := Algebra.adjoin K (Set.range z)
  let U := (Finset.range (c+1)).sup G
  let M := Submodule.span B (U : Set A)
  have hgrades : ∀ n, ∀ a ∈ G n, a ∈ M := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a ha
      by_cases hn : n ≤ c
      · apply Submodule.subset_span
        exact (Finset.le_sup (f := G) (Finset.mem_range.mpr (by omega))) ha
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
        obtain ⟨b, hb, hsum⟩ := OAI.Lech.LinearNormalization.homogeneous_span_coefficients
          G z hz ha (hc (m+1) (by omega) a ha)
        rw [← hsum]
        apply Submodule.sum_mem
        intro i _
        have hzB : z i ∈ B := Algebra.subset_adjoin (Set.mem_range_self i)
        have ht := M.smul_mem (⟨z i, hzB⟩ : B) (ih m (by omega) (b i) (hb i))
        change z i * b i ∈ M at ht
        simpa only [mul_comm] using ht
  apply eq_top_iff.mpr
  intro a _
  rw [← sum_support_decompose G a]
  exact M.sum_mem fun n _ => hgrades n _ (decompose G a n).property
theorem graded_finite_of_high_degrees_in_parameter_ideal
    {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (G : ℕ → Submodule K A) [GradedAlgebra G]
    [∀ n, Module.Finite K (G n)]
    {s : ℕ} (z : Fin s → A) (hz : ∀ i, z i ∈ G 1) (c : ℕ)
    (hc : ∀ n, c ≤ n → ∀ a ∈ G n, a ∈ Ideal.span (Set.range z)) :
    (MvPolynomial.aeval (R := K) z).Finite := by
  let B := Algebra.adjoin K (Set.range z)
  let U := (Finset.range (c+1)).sup G
  have hU : U.FG := Submodule.fg_finset_sup _ _
    (fun n _ => Module.Finite.iff_fg.mp inferInstance)
  have hM : (Submodule.span B (U : Set A)).FG := hU.span
  have htop : Submodule.span B (U : Set A) = ⊤ :=
    graded_linear_parameters_span_low_degrees G z hz c hc
  let : Module.Finite B A := ⟨by rwa [htop] at hM⟩
  let g := MvPolynomial.aeval (R := K) z
  have hgB : g.range = B := (Algebra.adjoin_range_eq_range_aeval K z).symm
  have hv : g.range.val.Finite := by
    rw [hgB]
    exact RingHom.finite_algebraMap.mpr inferInstance
  exact hv.comp (AlgHom.Finite.of_surjective _ g.rangeRestrict_surjective)
theorem graded_finite_of_parameter_quotient_finite
    {K : Type u} [Field K] {A : Type v} [CommRing A] [Algebra K A]
    (G : ℕ → Submodule K A) [GradedAlgebra G]
    [∀ n, Module.Finite K (G n)]
    {s : ℕ} (z : Fin s → A) (hz : ∀ i, z i ∈ G 1)
    [Module.Finite K (A ⧸ Ideal.span (Set.range z))] :
    (MvPolynomial.aeval (R := K) z).Finite := by
  let J := Ideal.span (Set.range z)
  let q : A →ₗ[K] A ⧸ J := J.mkQ.restrictScalars K
  have hJ : J.IsHomogeneous G := Ideal.homogeneous_span G _
    (by rintro _ ⟨i, rfl⟩; exact ⟨1, hz i⟩)
  have hker : q.ker.IsHomogeneous G := by
    rw [LinearMap.ker_restrictScalars, Submodule.ker_mkQ]
    exact hJ
  let H := OAI.Lech.Grading.imagePiece G q
  let : Decomposition H := OAI.Lech.Grading.imageDecomposition G q J.mkQ_surjective hker
  obtain ⟨c, hc⟩ := OAI.Lech.LinearNormalization.finite_grading_bounded H
  apply graded_finite_of_high_degrees_in_parameter_ideal G z hz c
  intro n hn a ha
  have hqa : q a ∈ H n := ⟨a, ha, rfl⟩
  rw [hc n hn] at hqa
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q a = 0
  simpa using hqa
theorem finite_ground_of_killed_finite_parameters
    {K : Type u} [Field K] {A Q : Type v} [CommRing A] [CommRing Q]
    [Algebra K A] [Algebra K Q] {s : ℕ} (z : Fin s → A)
    (hf : (MvPolynomial.aeval (R := K) z).Finite)
    (q : A →ₐ[K] Q) (hq : Function.Surjective q) (hz : ∀ i, q (z i) = 0) :
    Module.Finite K Q := by
  let ε : MvPolynomial (Fin s) K →ₐ[K] K := MvPolynomial.aeval (fun _ => (0 : K))
  let ι : K →ₐ[K] Q := Algebra.ofId K Q
  have he : q.comp (MvPolynomial.aeval (R := K) z) = ι.comp ε := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, hz, ε, ι, map_zero]
  have hh := (AlgHom.Finite.of_surjective q hq).comp hf
  rw [he] at hh
  have hι : (algebraMap K Q).Finite := AlgHom.Finite.of_comp_finite hh
  exact RingHom.finite_algebraMap.mp hι
theorem finite_parameters_specialize_fixed_coordinate_one
    {K : Type u} [Field K] {A Q : Type v} [CommRing A] [CommRing Q]
    [Algebra K A] [Algebra K Q] (t : A) {s : ℕ} (z : Fin s → A)
    (hf : (MvPolynomial.aeval (R := K) (Fin.cons t z)).Finite)
    (q : A →ₐ[K] Q) (hq : Function.Surjective q) (ht : q t = 1) :
    (MvPolynomial.aeval (R := K) (fun i => q (z i))).Finite := by
  let ε : MvPolynomial (Fin (s+1)) K →ₐ[K] MvPolynomial (Fin s) K :=
    MvPolynomial.aeval (Fin.cons 1 MvPolynomial.X)
  let f := MvPolynomial.aeval (R := K) (fun i => q (z i))
  have he : q.comp (MvPolynomial.aeval (R := K) (Fin.cons t z)) = f.comp ε := by
    apply MvPolynomial.algHom_ext
    intro i
    cases i using Fin.cases with
    | zero => simp [ε, f, ht]
    | succ i => simp [ε, f]
  have hh := (AlgHom.Finite.of_surjective q hq).comp hf
  rw [he] at hh
  exact AlgHom.Finite.of_comp_finite hh
theorem graded_finite_parameters_lift_through_coordinate_cut
    {K : Type u} [Field K] {A Q : Type v} [CommRing A] [CommRing Q]
    [Algebra K A] [Algebra K Q]
    (G : ℕ → Submodule K A) [GradedAlgebra G]
    [∀ n, Module.Finite K (G n)]
    (t : A) (ht : t ∈ G 1) {s : ℕ} (z : Fin s → A) (hz : ∀ i, z i ∈ G 1)
    (q : A →ₐ[K] Q) (hq : Function.Surjective q)
    (hker : RingHom.ker q.toRingHom ≤ Ideal.span {t})
    (hf : (MvPolynomial.aeval (R := K) (fun i => q (z i))).Finite) :
    (MvPolynomial.aeval (R := K) (Fin.cons t z)).Finite := by
  let w : Fin (s+1) → A := Fin.cons t z
  let J := Ideal.span (Set.range w)
  let p := Ideal.Quotient.mkₐ K J
  have hle : Ideal.span ({t} : Set A) ≤ J := Ideal.span_le.mpr (by
    intro a ha
    have hat : a = t := Set.mem_singleton_iff.mp ha
    subst a
    exact Ideal.subset_span ⟨0, rfl⟩)
  have hqp : RingHom.ker q.toRingHom ≤ RingHom.ker p.toRingHom := by
    change RingHom.ker q.toRingHom ≤ RingHom.ker (Ideal.Quotient.mk J)
    rw [Ideal.mk_ker]
    exact hker.trans hle
  let qbar := AlgHom.liftOfSurjective q hq p hqp
  have hqbar : Function.Surjective qbar :=
    AlgHom.liftOfSurjective_surjective q hq p hqp (Ideal.Quotient.mkₐ_surjective K J)
  have hkill (i : Fin s) : qbar (q (z i)) = 0 := by
    rw [AlgHom.liftOfSurjective_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i.succ, rfl⟩)
  let : Module.Finite K (A ⧸ J) := finite_ground_of_killed_finite_parameters
    (fun i => q (z i)) hf qbar hqbar hkill
  apply graded_finite_of_parameter_quotient_finite G w
  intro i
  cases i using Fin.cases with
  | zero => exact ht
  | succ i => exact hz i
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.NormalizationProjectionSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
local instance ddLocal408x5z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem quotient_linearCoordinate_eq_sum {n s : ℕ} (I : Ideal (Poly n))
    (ψ : LinearProjection n s) (j : Fin s) :
    Ideal.Quotient.mk I (linearCoordinate ψ j) =
      ∑ i, ψ (Pi.single i 1) j • Ideal.Quotient.mk I (MvPolynomial.X i) := by
  rw [linearCoordinate, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← MvPolynomial.smul_eq_C_mul]
  exact (Ideal.Quotient.mkₐ ℂ I).toLinearMap.map_smul _ _
theorem quotient_parameters_projection_surjective {n s : ℕ}
    (I : Ideal (Poly n)) (z : Fin s → Poly n ⧸ I) (ψ : LinearProjection n s)
    (hz : ∀ j, Ideal.Quotient.mk I (linearCoordinate ψ j) = z j)
    (hi : Function.Injective (MvPolynomial.aeval (R := ℂ) z)) :
    Function.Surjective ψ := by
  let c : Matrix (Fin s) (Fin n) ℂ := fun j i => ψ (Pi.single i 1) j
  let T : Point n →ₗ[ℂ] (Poly n ⧸ I) :=
    ∑ i : Fin n, (LinearMap.proj i).smulRight (Ideal.Quotient.mk I (MvPolynomial.X i))
  have hT (j : Fin s) : T (c j) = z j := by
    have he := hz j
    rw [quotient_linearCoordinate_eq_sum] at he
    simpa only [T, LinearMap.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply, c] using he
  have hLI : LinearIndependent ℂ (fun j => c j) := by
    apply LinearIndependent.of_comp T
    have hzLI := (algebraicIndependent_iff_injective_aeval.mpr hi).linearIndependent
    simpa only [Function.comp_def, hT] using hzLI
  have hψ : c.mulVecLin = ψ := by
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro i
    ext j
    rw [Pi.basisFun_apply]
    exact congrFun (Matrix.mulVec_single_one c i) j
  have hrank : c.rank = s := by
    simpa only [Fintype.card_fin] using hLI.rank_matrix
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  rw [← hψ]
  change c.rank = Module.finrank ℂ (Point s)
  simpa only [Module.finrank_pi, Module.finrank_self, Fintype.card_fin, mul_one] using hrank
theorem finite_affine_projection_of_quotient_parameters {n s : ℕ}
    (V : AffineVariety n) (z : Fin s → Poly n ⧸ V.ideal) (ψ : LinearProjection n s)
    (hz : ∀ j, Ideal.Quotient.mk V.ideal (linearCoordinate ψ j) = z j)
    (hf : (MvPolynomial.aeval (R := ℂ) z).Finite) :
    FiniteAffineProjection (⟨ψ, 0⟩ : AffineProjection n s) V := by
  let q := Ideal.Quotient.mkₐ ℂ V.ideal
  have he : q.comp (AffineProjection.pullback (⟨ψ, 0⟩ : AffineProjection n s)) =
      MvPolynomial.aeval (R := ℂ) z := by
    apply MvPolynomial.algHom_ext
    intro j
    simpa only [q, AlgHom.comp_apply, AffineProjection.pullback, MvPolynomial.aeval_X,
      Pi.zero_apply, MvPolynomial.C_0, add_zero, Ideal.Quotient.mkₐ_eq_mk] using hz j
  change ((q.comp (AffineProjection.pullback (⟨ψ, 0⟩ : AffineProjection n s))).toRingHom).Finite
  rw [he]
  exact hf
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.ProjectionOrderSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
theorem homogeneous_aeval_scale {m D : ℕ} {R : Type*} [CommRing R] [Algebra ℂ R]
    (F : Poly m) (hF : F.IsHomogeneous D) (c : R) (v : Fin m → R) :
    MvPolynomial.aeval (fun j => c * v j) F = c^D * MvPolynomial.aeval v F := by
  classical
  simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [← hF.degree_eq_sum_deg_support hs]
  ring
theorem homogeneous_pullback_order {n m D : ℕ} (a : Fin (m+1) → Poly n)
    (F : Poly (m+1)) (hF : F.IsHomogeneous D) (p : Point n) (i : Fin (m+1))
    (hi : MvPolynomial.eval p (a i) ≠ 0) (r : ℕ)
    (horder : OrderAtLeast (chartPullback i F)
      (fun j => MvPolynomial.eval p (a (i.succAbove j)) / MvPolynomial.eval p (a i)) r) :
    OrderAtLeast (MvPolynomial.aeval a F) p r := by
  by_cases hr : r = 0
  · subst r
    simp [OrderAtLeast]
  let K := pointIdealOver p
  let R := Poly n ⧸ K^r
  let q : Poly n →ₐ[ℂ] R := Ideal.Quotient.mkₐ ℂ (K^r)
  have hK : K = RingHom.ker (MvPolynomial.aeval p).toRingHom := by
    ext f
    change f ∈ MvPolynomial.vanishingIdeal ℂ {p} ↔ _
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, RingHom.mem_ker]
    rfl
  have hle : K^r ≤ RingHom.ker (MvPolynomial.aeval p).toRingHom := by
    rw [← hK]
    exact Ideal.pow_le_self hr
  let ρ : R →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ (K^r) (MvPolynomial.aeval p) hle
  have hρ (f : Poly n) : ρ (q f) = MvPolynomial.eval p f := by
    change MvPolynomial.aeval p f = MvPolynomial.eval p f
    simp only [MvPolynomial.aeval_eq_eval]
  have hker : RingHom.ker ρ.toRingHom = K.map q.toRingHom := by
    change RingHom.ker (Ideal.Quotient.lift (K^r) (MvPolynomial.aeval p).toRingHom hle) = _
    rw [Ideal.ker_quotient_lift, ← hK]
    rfl
  have hnil : (RingHom.ker ρ.toRingHom)^r = ⊥ := by
    rw [hker, ← Ideal.map_pow q.toRingHom K r]
    exact Ideal.map_quotient_self (K^r)
  have hnot : a i ∉ K := by
    rw [hK, RingHom.mem_ker]
    change MvPolynomial.aeval p (a i) ≠ 0
    simpa only [MvPolynomial.aeval_eq_eval] using hi
  obtain ⟨u, hu⟩ := Ideal.Quotient.isUnit_mk_pow_of_notMem K (n := r) hnot
  change (u : R) = q (a i) at hu
  let b : Fin m → R := fun j => ↑(u⁻¹) * q (a (i.succAbove j))
  have huρ : ρ (↑(u⁻¹) : R) = (MvPolynomial.eval p (a i))⁻¹ := by
    have hh : ρ (↑(u⁻¹) : R) * MvPolynomial.eval p (a i) = 1 := by
      rw [← hρ, ← hu, ← map_mul]
      simp
    have hh' := congrArg (fun z : ℂ => z * (MvPolynomial.eval p (a i))⁻¹) hh
    simpa [mul_assoc, hi] using hh'
  let B : Poly m →ₐ[ℂ] R := MvPolynomial.aeval b
  have hcomp : ρ.comp B = MvPolynomial.aeval
      (fun j => MvPolynomial.eval p (a (i.succAbove j)) / MvPolynomial.eval p (a i)) := by
    ext j
    simp [B, b, huρ, hρ, div_eq_mul_inv, mul_comm]
  have hmap : (pointIdealOver
      (fun j => MvPolynomial.eval p (a (i.succAbove j)) / MvPolynomial.eval p (a i))).map
      B.toRingHom ≤ RingHom.ker ρ.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change (ρ.comp B) f = 0
    rw [hcomp]
    exact (MvPolynomial.mem_vanishingIdeal_singleton_iff _ f).mp hf
  have hBzero : B (chartPullback i F) = 0 := by
    have hh := Ideal.mem_map_of_mem B.toRingHom horder
    rw [Ideal.map_pow] at hh
    have hh' := (pow_le_pow_left' hmap r) hh
    rw [hnil] at hh'
    exact hh'
  have hcoords : Fin.insertNth i (1 : R) b =
      fun j => ↑(u⁻¹) * q (a j) := by
    funext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩
    · simp [hu.symm]
    · simp [b]
  have hchart : B (chartPullback i F) =
      MvPolynomial.aeval (fun j => ↑(u⁻¹) * q (a j)) F := by
    change MvPolynomial.aeval b (MvPolynomial.aeval
      (Fin.insertNth i (MvPolynomial.C 1) MvPolynomial.X) F) = _
    rw [MvPolynomial.comp_aeval_apply]
    have harg : (fun j => MvPolynomial.aeval b
        (Fin.insertNth (α := fun _ => Poly m) i (MvPolynomial.C 1) MvPolynomial.X j)) =
        Fin.insertNth i (1 : R) b := by
      funext j
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨j, rfl⟩ <;> simp
    rw [harg, hcoords]
  have hscale : (↑(u⁻¹) : R)^D * q (MvPolynomial.aeval a F) = 0 := by
    rw [MvPolynomial.comp_aeval_apply]
    rw [← homogeneous_aeval_scale F hF]
    exact hchart.symm.trans hBzero
  have hqzero : q (MvPolynomial.aeval a F) = 0 := by
    exact (IsUnit.pow D (Units.isUnit u⁻¹)).mul_right_eq_zero.mp hscale
  exact Ideal.Quotient.eq_zero_iff_mem.mp hqzero
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.ProjectionSourceSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
theorem projectiveClosure_chart_zero {n : ℕ} (V : AffineVariety n) :
    (projectiveClosure V).affineChart 0 = V := by
  apply AffineVariety.ext
  rw [affineChart_ideal_exact]
  have hchart : chartPullback (0 : Fin (n+1)) =
      MvPolynomial.aeval (Fin.cons (1 : Poly n) MvPolynomial.X) := by
    apply MvPolynomial.algHom_ext
    intro j
    cases j using Fin.cases <;> simp [chartPullback]
  rw [hchart]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    exact fun F hF => projectiveClosure_aeval_mem V F hF
  · intro g hg
    have hmem := Ideal.mem_map_of_mem
      (MvPolynomial.aeval (Fin.cons (1 : Poly n) MvPolynomial.X)).toRingHom
      (projectiveClosure_homogenize_mem V g hg)
    change MvPolynomial.aeval (Fin.cons (1 : Poly n) MvPolynomial.X)
      (projectiveHomogenize g.totalDegree g) ∈ _ at hmem
    rwa [projectiveHomogenize_aeval] at hmem
theorem chartCoordinates_affineEmbedding {n : ℕ} (p : Point n) :
    chartCoordinates 0 (affineEmbedding p) = p ∧ (affineEmbedding p).rep 0 ≠ 0 := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
    (Fin.cons (α := fun _ => ℂ) (1 : ℂ) p) (by
      intro hz
      have h0 := congrFun hz (0 : Fin (n+1))
      exact one_ne_zero (by simpa only [Fin.cons_zero, Pi.zero_apply] using h0))
  change (u : ℂ) • Fin.cons (1 : ℂ) p = (affineEmbedding p).rep at hu
  constructor
  · funext j
    simp [chartCoordinates, ← hu, Pi.smul_apply, smul_eq_mul, Units.ne_zero u]
  · simp [← hu, Pi.smul_apply, smul_eq_mul, Units.ne_zero u]
theorem projectiveClosure_multiplicity {n : ℕ} (V : AffineVariety n) (p : Point n) :
    (projectiveClosure V).multiplicity (affineEmbedding p) = V.multiplicity p := by
  rw [(projectiveClosure V).multiplicity_chart _ 0
    (chartCoordinates_affineEmbedding p).2, projectiveClosure_chart_zero,
    (chartCoordinates_affineEmbedding p).1]
theorem proper_affine_dimension_lt {n : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hproper : V.ideal ≠ ⊥) : V.dimension < n := by
  obtain ⟨j, hj, ha⟩ := OAI.QuarticPowerFree.affineDimension_independent_coordinates
    V.ideal hV.ne_top
  have hcard := Fintype.card_le_of_injective j hj
  have hle : V.dimension ≤ n := by simpa [AffineVariety.dimension] using hcard
  by_contra hlt
  have heq : V.dimension = n := by omega
  have hcards : Fintype.card (Fin (OAI.QuarticPowerFree.affineDimension V.ideal)) =
      Fintype.card (Fin n) := by simpa [AffineVariety.dimension] using heq
  have hbij : Function.Bijective j :=
    (Fintype.bijective_iff_injective_and_card j).mpr ⟨hj, hcards⟩
  let e := Equiv.ofBijective j hbij
  have hall : AlgebraicIndependent ℂ (fun i : Fin n => Ideal.Quotient.mk V.ideal (MvPolynomial.X i)) := by
    have hh := ha.comp e.symm e.symm.injective
    change AlgebraicIndependent ℂ (fun x =>
      Ideal.Quotient.mk V.ideal (MvPolynomial.X (e (e.symm x)))) at hh
    simpa only [Equiv.apply_symm_apply] using hh
  have hhom : MvPolynomial.aeval (fun i : Fin n => Ideal.Quotient.mk V.ideal (MvPolynomial.X i)) =
      Ideal.Quotient.mkₐ ℂ V.ideal := by ext i; simp
  have hker := algebraicIndependent_iff_ker_eq_bot.mp hall
  rw [hhom] at hker
  exact hproper (by simpa using hker)
theorem linearCoordinate_homogeneous {n m : ℕ} (φ : LinearProjection n m) (j : Fin m) :
    (linearCoordinate φ j).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro i hi
  exact MvPolynomial.isHomogeneous_C_mul_X _ _
theorem linearCoordinate_eval {n m : ℕ} (φ : LinearProjection n m) (p : Point n) (j : Fin m) :
    MvPolynomial.eval p (linearCoordinate φ j) = φ p j := by
  have h := (AffineProjection.eval_pullback (⟨φ, 0⟩ : AffineProjection n m) p
    (MvPolynomial.X j))
  simpa [AffineProjection.pullback, AffineProjection.apply, MvPolynomial.aeval_eq_eval] using h
theorem chartPullback_degree {n : ℕ} (i : Fin (n+1)) (F : Poly (n+1)) :
    (chartPullback i F).totalDegree ≤ F.totalDegree := by
  exact OAI.QuarticPowerFree.totalDegree_linear_substitute_le
    (Fin.insertNth i (MvPolynomial.C 1) MvPolynomial.X) (by
      intro j
      rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨a, rfl⟩ <;> simp) F
theorem projectiveMap_embedding_data {n m : ℕ} (φ : LinearProjection (n+1) m)
    (p : Point n) (hp : φ (affineEmbedding p).rep ≠ 0) :
    ∃ hv : φ (Fin.cons 1 p) ≠ 0,
      projectiveMap φ (affineEmbedding p) hp = Projectivization.mk ℂ (φ (Fin.cons 1 p)) hv := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep ℂ
    (Fin.cons (α := fun _ => ℂ) (1 : ℂ) p) (by
      intro hz
      have h0 := congrFun hz (0 : Fin (n+1))
      exact one_ne_zero (by simpa only [Fin.cons_zero, Pi.zero_apply] using h0))
  change (u : ℂ) • Fin.cons (1 : ℂ) p = (affineEmbedding p).rep at hu
  have heq : φ (affineEmbedding p).rep = (u : ℂ) • φ (Fin.cons 1 p) := by
    rw [← hu, map_smul]
  have hv : φ (Fin.cons 1 p) ≠ 0 := by
    intro hz
    apply hp
    rw [heq, hz, smul_zero]
  refine ⟨hv, ?_⟩
  exact (Projectivization.mk_eq_mk_iff ℂ _ _ hp hv).mpr ⟨u, heq.symm⟩
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.InfinityNormalizationSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
local instance ddLocal411x5z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem homogeneous_finite_parameters_from_coordinate_cut {n s : ℕ}
    (I : Ideal (Poly n))
    (hI : I.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin n) ℂ))
    (t : Poly n) (ht : t.IsHomogeneous 1)
    (f : Fin s → Poly n) (hf : ∀ i, (f i).IsHomogeneous 1)
    (hfinite : (MvPolynomial.aeval (R := ℂ)
      (fun i => Ideal.Quotient.mk (I ⊔ Ideal.span {t}) (f i))).Finite) :
    (MvPolynomial.aeval (R := ℂ)
      (Fin.cons (Ideal.Quotient.mk I t) (fun i => Ideal.Quotient.mk I (f i)))).Finite := by
  let z : Fin s → Poly n ⧸ I := fun i => Ideal.Quotient.mk I (f i)
  let q := DoubleQuot.quotLeftToQuotSupₐ ℂ I (Ideal.span {t})
  have hq : Function.Surjective q := Ideal.Quotient.factor_surjective le_sup_left
  have hker : RingHom.ker q.toRingHom ≤ Ideal.span {Ideal.Quotient.mk I t} := by
    change RingHom.ker (DoubleQuot.quotLeftToQuotSup I (Ideal.span {t})) ≤ _
    rw [DoubleQuot.ker_quotLeftToQuotSup,
      Ideal.map_span, Set.image_singleton]
  let : GradedAlgebra (OAI.PiExponentJets.W64.quotientSection I) := homogeneousQuotientGrading I hI
  exact graded_finite_parameters_lift_through_coordinate_cut
    (OAI.PiExponentJets.W64.quotientSection I) (Ideal.Quotient.mk I t) ⟨t, ht, rfl⟩
    z (fun i => ⟨f i, hf i, rfl⟩) q hq hker hfinite
def projectiveClosureDehomogenization {n : ℕ} (V : AffineVariety n) :
    (Poly (n+1) ⧸ (projectiveClosure V).ideal) →ₐ[ℂ] (Poly n ⧸ V.ideal) :=
  Ideal.Quotient.liftₐ (projectiveClosure V).ideal
    ((Ideal.Quotient.mkₐ ℂ V.ideal).comp
      (MvPolynomial.aeval (Fin.cons (1 : Poly n) MvPolynomial.X)))
    (fun f hf => Ideal.Quotient.eq_zero_iff_mem.mpr (projectiveClosure_aeval_mem V f hf))
theorem projectiveClosureDehomogenization_mk {n : ℕ} (V : AffineVariety n)
    (f : Poly (n+1)) :
    projectiveClosureDehomogenization V (Ideal.Quotient.mk (projectiveClosure V).ideal f) =
      Ideal.Quotient.mk V.ideal (MvPolynomial.aeval (Fin.cons (1 : Poly n) MvPolynomial.X) f) := rfl
theorem projectiveClosureDehomogenization_surjective {n : ℕ} (V : AffineVariety n) :
    Function.Surjective (projectiveClosureDehomogenization V) := by
  intro a
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine ⟨Ideal.Quotient.mk (projectiveClosure V).ideal (MvPolynomial.rename Fin.succ f), ?_⟩
  rw [projectiveClosureDehomogenization_mk, MvPolynomial.aeval_rename]
  simp only [Function.comp_def, Fin.cons_succ, MvPolynomial.aeval_X_left_apply]
theorem affine_finite_parameters_from_projective_cone {n s : ℕ}
    (V : AffineVariety n) (f : Fin s → Poly (n+1))
    (hfinite : (MvPolynomial.aeval (R := ℂ)
      (Fin.cons (Ideal.Quotient.mk (projectiveClosure V).ideal (MvPolynomial.X 0))
        (fun i => Ideal.Quotient.mk (projectiveClosure V).ideal (f i)))).Finite) :
    (MvPolynomial.aeval (R := ℂ) (fun i => Ideal.Quotient.mk V.ideal
      (MvPolynomial.aeval (Fin.cons (1 : Poly n) MvPolynomial.X) (f i)))).Finite := by
  have ht : projectiveClosureDehomogenization V
      (Ideal.Quotient.mk (projectiveClosure V).ideal (MvPolynomial.X 0)) = 1 := by
    rw [projectiveClosureDehomogenization_mk, MvPolynomial.aeval_X, Fin.cons_zero, map_one]
  have h := finite_parameters_specialize_fixed_coordinate_one
    (Ideal.Quotient.mk (projectiveClosure V).ideal (MvPolynomial.X 0))
    (fun i => Ideal.Quotient.mk (projectiveClosure V).ideal (f i)) hfinite
    (projectiveClosureDehomogenization V) (projectiveClosureDehomogenization_surjective V) ht
  simpa only [projectiveClosureDehomogenization_mk] using h
theorem finite_affine_projection_of_infinity_parameters {n s : ℕ}
    (V : AffineVariety n) (ψ : LinearProjection n s)
    (hfinite : (MvPolynomial.aeval (R := ℂ) (fun i =>
      Ideal.Quotient.mk ((projectiveClosure V).ideal ⊔ Ideal.span {MvPolynomial.X 0})
        (MvPolynomial.rename Fin.succ (linearCoordinate ψ i)))).Finite) :
    FiniteAffineProjection (⟨ψ, 0⟩ : AffineProjection n s) V := by
  let f : Fin s → Poly (n+1) := fun i =>
    MvPolynomial.rename Fin.succ (linearCoordinate ψ i)
  have hf (i : Fin s) : (f i).IsHomogeneous 1 :=
    (linearCoordinate_homogeneous ψ i).rename_isHomogeneous
  have hcone := homogeneous_finite_parameters_from_coordinate_cut
    (projectiveClosure V).ideal (projectiveClosure V).isHomogeneous
    (MvPolynomial.X 0) (MvPolynomial.isHomogeneous_X ℂ 0) f hf hfinite
  have haffine := affine_finite_parameters_from_projective_cone V f hcone
  have he (i : Fin s) :
      MvPolynomial.aeval (Fin.cons (1 : Poly n) MvPolynomial.X) (f i) =
        linearCoordinate ψ i := by
    rw [MvPolynomial.aeval_rename]
    simp only [Function.comp_def, Fin.cons_succ, MvPolynomial.aeval_X_left_apply]
  apply finite_affine_projection_of_quotient_parameters V
    (fun i => Ideal.Quotient.mk V.ideal (linearCoordinate ψ i)) ψ (fun _ => rfl)
  simpa only [he] using haffine
end
end DistinctDistances.TrackA
end

-- DistinctDistances.Foundations.GenericFiber
noncomputable section
namespace DistinctDistances
open scoped BigOperators
noncomputable section
namespace GenericFiber
theorem affineDimension_eq_trdeg {n : ℕ} (I : Ideal (Poly n)) [I.IsPrime] :
    (OAI.QuarticPowerFree.affineDimension I : Cardinal) = Algebra.trdeg ℂ (Poly n ⧸ I) :=
  OAI.QuarticPowerFree.hilbert_natDegree_eq_trdeg I _
    (OAI.QuarticPowerFree.coordinateHilbert_eventually I)
theorem affineDimension_of_quotient_equiv {n d : ℕ} (I : Ideal (Poly n)) [I.IsPrime]
    (e : (Poly n ⧸ I) ≃ₐ[ℂ] Poly d) : OAI.QuarticPowerFree.affineDimension I = d := by
  have h := affineDimension_eq_trdeg I
  rw [e.trdeg_eq, MvPolynomial.trdeg_of_isDomain] at h
  simpa using h
def affineSubst {n d : ℕ} (b : Point n) (φ : Point d →ₗ[ℂ] Point n) : Poly n →ₐ[ℂ] Poly d :=
  MvPolynomial.aeval (fun i => MvPolynomial.C (b i) +
    ∑ k : Fin d, MvPolynomial.C (φ (Pi.single k 1) i) * MvPolynomial.X k)
theorem eval_affineSubst {n d : ℕ} (b : Point n) (φ : Point d →ₗ[ℂ] Point n)
    (t : Point d) (f : Poly n) :
    MvPolynomial.eval t (affineSubst b φ f) = MvPolynomial.aeval (b + φ t) f := by
  have hcomp := MvPolynomial.comp_aeval (R := ℂ) (S₁ := Poly d)
    (fun i => MvPolynomial.C (b i) +
      ∑ k : Fin d, MvPolynomial.C (φ (Pi.single k 1) i) * MvPolynomial.X k)
    (MvPolynomial.aeval t : Poly d →ₐ[ℂ] ℂ)
  have h := congrArg (fun F : Poly n →ₐ[ℂ] ℂ => F f) hcomp
  simp only [AlgHom.comp_apply] at h
  rw [← MvPolynomial.coe_aeval_eq_eval]
  change (MvPolynomial.aeval t) (affineSubst b φ f) = _
  rw [affineSubst, h]
  refine congrArg (fun x : Point n => MvPolynomial.aeval x f) ?_
  funext i
  have ht : φ t = ∑ k : Fin d, t k • φ (Pi.single k 1) := by
    conv_lhs => rw [show t = ∑ k : Fin d, t k • (Pi.single k (1 : ℂ) : Point d) by
      simpa using ((Pi.basisFun ℂ (Fin d)).sum_repr t).symm]
    simp [map_sum, map_smul]
  simp only [map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    Algebra.algebraMap_self, RingHom.id_apply, Pi.add_apply, ht, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring
theorem affineSubst_surjective {n d : ℕ} (b : Point n) (φ : Point d →ₗ[ℂ] Point n)
    (hφ : Function.Injective φ) : Function.Surjective (affineSubst b φ) := by
  classical
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective φ (LinearMap.ker_eq_bot.mpr hφ)
  have hX : ∀ k : Fin d, MvPolynomial.X k ∈ (affineSubst b φ).range := by
    intro k
    refine ⟨∑ i : Fin n, MvPolynomial.C (L (Pi.single i 1) k) *
      (MvPolynomial.X i - MvPolynomial.C (b i)), ?_⟩
    change affineSubst b φ _ = MvPolynomial.X k
    apply MvPolynomial.funext
    intro t
    rw [eval_affineSubst]
    simp only [map_sum, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply, Pi.add_apply, MvPolynomial.eval_X,
      (add_sub_cancel_left)]
    have hLt : L (φ t) = t := by
      simpa using congrArg (fun F : Point d →ₗ[ℂ] Point d => F t) hL
    have hsum : L (φ t) = ∑ i : Fin n, (φ t) i • L (Pi.single i 1) := by
      conv_lhs => rw [show φ t = ∑ i : Fin n, (φ t) i • (Pi.single i (1 : ℂ) : Point n) by
        simpa using ((Pi.basisFun ℂ (Fin n)).sum_repr (φ t)).symm]
      simp [map_sum, map_smul]
    have hk := congrArg (fun v : Point d => v k) (hsum.symm.trans hLt)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
    rw [← hk]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hrange : (affineSubst b φ).range = ⊤ := by
    rw [eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
    rintro _ ⟨k, rfl⟩
    exact hX k
  intro y
  have hy : y ∈ (affineSubst b φ).range := hrange ▸ Algebra.mem_top
  exact hy
theorem affine_linear_principal_open_dimension {n d : ℕ}
    (b : Point n) (φ : Point d →ₗ[ℂ] Point n) (hφ : Function.Injective φ)
    (g : Poly n) (t0 : Point d) (ht0 : MvPolynomial.aeval (b + φ t0) g ≠ 0) :
    (AffineVariety.closure
      {x | ∃ t : Point d, x = b + φ t ∧ MvPolynomial.aeval x g ≠ 0}).dimension = d := by
  classical
  set S : Set (Point n) := {x | ∃ t : Point d, x = b + φ t ∧ MvPolynomial.aeval x g ≠ 0}
  have hker : MvPolynomial.vanishingIdeal ℂ S = RingHom.ker (affineSubst b φ) := by
    ext f
    rw [RingHom.mem_ker, MvPolynomial.mem_vanishingIdeal_iff]
    constructor
    · intro hf
      have hgf : affineSubst b φ g * affineSubst b φ f = 0 := by
        apply MvPolynomial.funext
        intro t
        rw [map_mul, eval_affineSubst, eval_affineSubst, map_zero]
        by_cases hgt : MvPolynomial.aeval (b + φ t) g = 0
        · rw [hgt, zero_mul]
        · rw [hf _ ⟨t, rfl, hgt⟩, mul_zero]
      have hg : affineSubst b φ g ≠ 0 := by
        intro hz
        apply ht0
        rw [← eval_affineSubst, hz, map_zero]
      exact (mul_eq_zero.mp hgf).resolve_left hg
    · rintro hf x ⟨t, rfl, _⟩
      rw [← eval_affineSubst, hf, map_zero]
  change OAI.QuarticPowerFree.affineDimension (MvPolynomial.vanishingIdeal ℂ S) = d
  rw [hker]
  have : (RingHom.ker (affineSubst b φ)).IsPrime := RingHom.ker_isPrime _
  exact affineDimension_of_quotient_equiv _
    (Ideal.quotientKerAlgEquivOfSurjective (affineSubst_surjective b φ hφ))
section Split
variable {ι κ : Type*}
theorem aeval_sumElim_X_C (z : κ → ℂ) (Φ : MvPolynomial (ι ⊕ κ) ℂ) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun b => MvPolynomial.C (z b))) Φ =
      MvPolynomial.map (MvPolynomial.aeval (R := ℂ) z).toRingHom
        (MvPolynomial.sumAlgEquiv ℂ ι κ Φ) := by
  have hhom : (MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun b => MvPolynomial.C (z b))) :
      MvPolynomial (ι ⊕ κ) ℂ →ₐ[ℂ] MvPolynomial ι ℂ) =
      (MvPolynomial.mapAlgHom (MvPolynomial.aeval z)).comp
        (MvPolynomial.sumAlgEquiv ℂ ι κ).toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro s
    cases s with
    | inl i => simp
    | inr b => simp
  exact congrArg (fun F : MvPolynomial (ι ⊕ κ) ℂ →ₐ[ℂ] MvPolynomial ι ℂ => F Φ) hhom
theorem sumAlgEquiv_monomial [Fintype ι] [Fintype κ] (s : ι ⊕ κ →₀ ℕ) (c : ℂ) :
    MvPolynomial.sumAlgEquiv ℂ ι κ (MvPolynomial.monomial s c) =
      MvPolynomial.monomial (Finsupp.sumFinsuppAddEquivProdFinsupp s).1
        (MvPolynomial.monomial (Finsupp.sumFinsuppAddEquivProdFinsupp s).2 c) := by
  classical
  rw [MvPolynomial.monomial_eq, MvPolynomial.monomial_eq, MvPolynomial.monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [map_mul, map_prod, map_pow, Fintype.prod_sum_type,
    MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.sumAlgEquiv_X_inr,
    MvPolynomial.sumAlgEquiv_C_inl,
    Finsupp.fst_sumFinsuppAddEquivProdFinsupp, Finsupp.snd_sumFinsuppAddEquivProdFinsupp]
  ring
theorem coeff_coeff_sumAlgEquiv [Fintype ι] [Fintype κ] (Φ : MvPolynomial (ι ⊕ κ) ℂ)
    (β : ι →₀ ℕ) (γ : κ →₀ ℕ) :
    ((MvPolynomial.sumAlgEquiv ℂ ι κ Φ).coeff β).coeff γ =
      Φ.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (β, γ)) := by
  classical
  induction Φ using MvPolynomial.induction_on' with
  | monomial s c =>
      rw [sumAlgEquiv_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases hs : s = Finsupp.sumFinsuppAddEquivProdFinsupp.symm (β, γ)
      · subst hs
        simp
      · rw [if_neg (fun h => hs h)]
        have hne : Finsupp.sumFinsuppAddEquivProdFinsupp s ≠ (β, γ) := by
          intro h
          apply hs
          rw [← h, AddEquiv.symm_apply_apply]
        by_cases h1 : (Finsupp.sumFinsuppAddEquivProdFinsupp s).1 = β
        · rw [if_pos h1, MvPolynomial.coeff_monomial, if_neg]
          intro h2
          exact hne (Prod.ext h1 h2)
        · rw [if_neg h1]
          simp
  | add p q hp hq =>
      rw [map_add, MvPolynomial.coeff_add, MvPolynomial.coeff_add, hp, hq,
        MvPolynomial.coeff_add]
theorem weight_sumFinsupp_symm [Fintype ι] [Fintype κ] (w₁ : ι → ℕ) (w₂ : κ → ℕ)
    (β : ι →₀ ℕ) (γ : κ →₀ ℕ) :
    Finsupp.weight (Sum.elim w₁ w₂) (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (β, γ)) =
      Finsupp.weight w₁ β + Finsupp.weight w₂ γ := by
  classical
  simp only [Finsupp.weight_apply, smul_eq_mul]
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _), Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
    Finsupp.sum_fintype _ _ (fun _ => zero_mul _), Fintype.sum_sum_type]
  simp [Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl,
    Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr]
end Split
theorem exists_generic_coefficient {A : Type*} [CommRing A] [IsDomain A] [Algebra ℂ A]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (wι : ι → ℕ) (a : ι → A) (f : κ → A)
    (hf : AlgebraicIndependent ℂ
      (fun b => (Polynomial.X * Polynomial.C (f b) : Polynomial A)))
    (hdep : ¬ AlgebraicIndependent ℂ (Sum.elim
      (fun i => (Polynomial.X ^ wι i * Polynomial.C (a i) : Polynomial A))
      (fun b => (Polynomial.X * Polynomial.C (f b) : Polynomial A)))) :
    ∃ (Φ : MvPolynomial (ι ⊕ κ) ℂ) (D : ℕ),
      Φ.IsWeightedHomogeneous (Sum.elim wι (fun _ => 1)) D ∧
      MvPolynomial.aeval (Sum.elim a f) Φ = 0 ∧
      ∃ (β : ι →₀ ℕ) (D' : ℕ),
        ((MvPolynomial.sumAlgEquiv ℂ ι κ Φ).coeff β).IsHomogeneous D' ∧
        MvPolynomial.aeval f ((MvPolynomial.sumAlgEquiv ℂ ι κ Φ).coeff β) ≠ 0 := by
  classical
  let w : ι ⊕ κ → ℕ := Sum.elim wι (fun _ => 1)
  have hv : (Sum.elim
      (fun i => (Polynomial.X ^ wι i * Polynomial.C (a i) : Polynomial A))
      (fun b => (Polynomial.X * Polynomial.C (f b) : Polynomial A))) =
      fun s => (Polynomial.X ^ w s * Polynomial.C (Sum.elim a f s) : Polynomial A) := by
    funext s
    cases s with
    | inl i => rfl
    | inr b => simp [w]
  rw [hv, algebraicIndependent_iff] at hdep
  push_neg at hdep
  obtain ⟨Φ0, hΦ0, hne0⟩ := hdep
  have hcomp : ∀ D, MvPolynomial.aeval (Sum.elim a f)
      (MvPolynomial.weightedHomogeneousComponent w D Φ0) = 0 := by
    intro D
    rw [← coeff_aeval_graded, hΦ0, Polynomial.coeff_zero]
  obtain ⟨d, hd⟩ : ∃ d, Φ0.coeff d ≠ 0 := by
    by_contra h
    push_neg at h
    exact hne0 (MvPolynomial.ext _ _ (fun d => by simp [h d]))
  let D := Finsupp.weight w d
  let Φ := MvPolynomial.weightedHomogeneousComponent w D Φ0
  have hΦne : Φ ≠ 0 := by
    intro h
    apply hd
    have := congrArg (fun q : MvPolynomial (ι ⊕ κ) ℂ => q.coeff d) h
    simp only [Φ, MvPolynomial.coeff_weightedHomogeneousComponent] at this
    simpa [D] using this
  have hΦhom : Φ.IsWeightedHomogeneous w D :=
    MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous D Φ0
  let Ψ := MvPolynomial.sumAlgEquiv ℂ ι κ Φ
  have hΨ : Ψ ≠ 0 := by
    intro h
    apply hΦne
    have := congrArg (MvPolynomial.sumAlgEquiv ℂ ι κ).symm h
    simpa [Ψ] using this
  obtain ⟨β, hβ⟩ : ∃ β, Ψ.coeff β ≠ 0 := by
    by_contra h
    push_neg at h
    exact hΨ (MvPolynomial.ext _ _ (fun β => by simp [h β]))
  have hhom : (Ψ.coeff β).IsHomogeneous (D - Finsupp.weight wι β) := by
    intro γ hγ
    rw [coeff_coeff_sumAlgEquiv] at hγ
    have h : Finsupp.weight (Sum.elim wι (fun _ : κ => (1 : ℕ)))
        (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (β, γ)) = D := hΦhom hγ
    rw [weight_sumFinsupp_symm] at h
    have h2 : Finsupp.weight (1 : κ → ℕ) γ = Finsupp.weight (fun _ : κ => (1 : ℕ)) γ := rfl
    change Finsupp.weight 1 γ = D - Finsupp.weight wι β
    omega
  refine ⟨Φ, D, hΦhom, hcomp D, β, D - Finsupp.weight wι β, hhom, ?_⟩
  intro hzero
  have hgraded := aeval_graded_of_isWeightedHomogeneous (R := A) hhom f
  have hone : (fun b : κ => (Polynomial.X ^ (1 : κ → ℕ) b * Polynomial.C (f b) : Polynomial A)) =
      fun b => Polynomial.X * Polynomial.C (f b) := by
    funext b
    simp
  rw [hone, hzero, map_zero, zero_mul] at hgraded
  exact hβ ((algebraicIndependent_iff.mp hf) _ hgraded)
theorem affineDimension_mono {n : ℕ} {I J : Ideal (Poly n)} (h : I ≤ J) :
    OAI.QuarticPowerFree.affineDimension J ≤ OAI.QuarticPowerFree.affineDimension I := by
  apply OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds
  · filter_upwards [OAI.QuarticPowerFree.coordinateHilbert_eventually J] with T hT
    rw [← hT]
    positivity
  · filter_upwards [OAI.QuarticPowerFree.coordinateHilbert_eventually J,
      OAI.QuarticPowerFree.coordinateHilbert_eventually I] with T hJ hI
    rw [← hJ, ← hI]
    exact_mod_cast OAI.QuarticPowerFree.quotient_hilbert_le I J h T
theorem dimension_le_of_components {n : ℕ} (V : AffineVariety n) (k : ℕ)
    (h : ∀ W : V.Component, W.variety.dimension ≤ k) : V.dimension ≤ k := by
  classical
  let F : AffineFamily.Family n := Finset.univ.image (fun W : V.Component => W.variety)
  have hinf : (⨅ W ∈ F, W.ideal) = V.ideal := by
    apply le_antisymm
    · intro f hf
      rw [← V.isRadical.radical, ← Ideal.sInf_minimalPrimes]
      rw [Ideal.mem_sInf]
      intro Q hQ
      have hmem : AffineVariety.Component.variety (⟨Q, hQ⟩ : V.Component) ∈ F :=
        Finset.mem_image.mpr ⟨⟨Q, hQ⟩, Finset.mem_univ _, rfl⟩
      simp only [Submodule.mem_iInf] at hf
      exact hf _ hmem
    · apply le_iInf₂
      intro W hW
      obtain ⟨W', _, rfl⟩ := Finset.mem_image.mp hW
      exact W'.property.1.2
  have hlocus : AffineFamily.locus F = V := by
    apply AffineVariety.ext
    change (⨅ W ∈ F, W.ideal).radical = V.ideal
    rw [hinf, V.isRadical.radical]
  have hle : ∀ D, V.hilbert D ≤ ∑ W ∈ F, W.hilbert D := by
    intro D
    have := AffineFamily.hilbert_le_sum F D
    rwa [AffineFamily.hilbert, hlocus] at this
  have hsum : (∑ W ∈ F, W.hilbertPolynomial).natDegree ≤ k := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro W hW
    obtain ⟨W', _, rfl⟩ := Finset.mem_image.mp hW
    exact h W'
  refine le_trans ?_ hsum
  apply OAI.QuarticPowerFree.natDegree_le_of_eventually_nat_eval_bounds
  · filter_upwards [V.hilbert_eventually] with T hT
    rw [← hT]
    positivity
  · have hall : ∀ᶠ T : ℕ in Filter.atTop, ∀ W ∈ F,
        (W.hilbert T : ℚ) = W.hilbertPolynomial.eval (T : ℚ) :=
      (Filter.eventually_all_finset F).mpr (fun W _ => W.hilbert_eventually)
    filter_upwards [V.hilbert_eventually, hall] with T hT hW
    rw [← hT, Polynomial.eval_finsetSum]
    rw [← Finset.sum_congr rfl hW]
    exact_mod_cast hle T
theorem not_mem_minimalPrimes_of_ne_zero {n : ℕ} (T : Set (Point n)) (h : Poly n)
    (hT : ∀ y ∈ T, MvPolynomial.aeval y h ≠ 0) (Q : Ideal (Poly n))
    (hQ : Q ∈ (MvPolynomial.vanishingIdeal ℂ T).minimalPrimes) : h ∉ Q := by
  classical
  intro hhQ
  let I := MvPolynomial.vanishingIdeal ℂ T
  let M := (Ideal.finite_minimalPrimes_of_isNoetherianRing (Poly n) I).toFinset
  let P : M → Ideal (Poly n) := fun q => q.val
  have hP : ∀ q, P q ∈ I.minimalPrimes := fun q => (Set.Finite.mem_toFinset _).mp q.property
  obtain ⟨b, hb, hsep⟩ := OAI.QuarticPowerFree.minimal_prime_separators I P hP
    Subtype.val_injective
  let q0 : M := ⟨Q, (Set.Finite.mem_toFinset _).mpr hQ⟩
  have hbh : b q0 * h ∈ I := by
    have hrad : I.radical = I := (AffineVariety.vanishingIdeal_isRadical T).radical
    rw [← hrad, ← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro R hR
    let qR : M := ⟨R, (Set.Finite.mem_toFinset _).mpr hR⟩
    by_cases hq : qR = q0
    · have hRQ : R = Q := congrArg Subtype.val hq
      rw [hRQ]
      exact Ideal.mul_mem_left _ _ hhQ
    · exact Ideal.mul_mem_right _ _ (hsep q0 qR (fun h => hq h.symm))
  have hbI : b q0 ∈ I := by
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    have := (MvPolynomial.mem_vanishingIdeal_iff.mp hbh) y hy
    rw [map_mul] at this
    exact (mul_eq_zero.mp this).resolve_right (hT y hy)
  exact hb q0 (hQ.1.2 hbI)
theorem exists_prime_cut {n : ℕ} (x : Point n) :
    ∀ (r : ℕ) (f : Fin r → Poly n) (P0 : Ideal (Poly n)), P0.IsPrime →
      x ∈ MvPolynomial.zeroLocus ℂ P0 → (∀ a, MvPolynomial.aeval x (f a) = 0) →
      ∃ Z : Ideal (Poly n), Z.IsPrime ∧ P0 ≤ Z ∧ (∀ a, f a ∈ Z) ∧
        x ∈ MvPolynomial.zeroLocus ℂ Z ∧
        OAI.QuarticPowerFree.affineDimension P0 ≤ OAI.QuarticPowerFree.affineDimension Z + r := by
  intro r
  induction r with
  | zero =>
      intro f P0 hP0 hx _
      exact ⟨P0, hP0, le_rfl, fun a => a.elim0, hx, by omega⟩
  | succ r ih =>
      intro f P0 hP0 hx hf
      have hstep : ∃ Z1 : Ideal (Poly n), Z1.IsPrime ∧ P0 ≤ Z1 ∧ f 0 ∈ Z1 ∧
          x ∈ MvPolynomial.zeroLocus ℂ Z1 ∧
          OAI.QuarticPowerFree.affineDimension P0 ≤
            OAI.QuarticPowerFree.affineDimension Z1 + 1 := by
        by_cases hmem : f 0 ∈ P0
        · exact ⟨P0, hP0, le_rfl, hmem, hx, by omega⟩
        · let mx : Ideal (Poly n) := RingHom.ker (MvPolynomial.aeval x : Poly n →ₐ[ℂ] ℂ)
          have hmx : mx.IsPrime := RingHom.ker_isPrime _
          have hle : P0 ⊔ Ideal.span {f 0} ≤ mx := by
            apply sup_le
            · intro q hq
              exact (MvPolynomial.mem_zeroLocus_iff.mp hx) q hq
            · rw [Ideal.span_le, Set.singleton_subset_iff]
              exact hf 0
          obtain ⟨Z1, hZ1, hZ1mx⟩ := Ideal.exists_minimalPrimes_le hle
          have hZ1p : Z1.IsPrime := hZ1.isPrime
          refine ⟨Z1, hZ1p, le_trans le_sup_left hZ1.1.2,
            hZ1.1.2 (le_sup_right (a := P0) (Ideal.mem_span_singleton_self _)), ?_, ?_⟩
          · rw [MvPolynomial.mem_zeroLocus_iff]
            intro q hq
            exact hZ1mx hq
          · rcases Nat.eq_zero_or_eq_succ_pred (OAI.QuarticPowerFree.affineDimension P0)
              with h0 | hs
            · omega
            · have := OAI.QuarticPowerFree.proper_cut_component_dimension P0 Z1 (f 0) hmem hZ1 hs
              omega
      obtain ⟨Z1, hZ1p, hPZ1, hf0, hxZ1, hdim1⟩ := hstep
      obtain ⟨Z, hZp, hZ1Z, hfZ, hxZ, hdim⟩ :=
        ih (fun a => f a.succ) Z1 hZ1p hxZ1 (fun a => hf a.succ)
      refine ⟨Z, hZp, le_trans hPZ1 hZ1Z, ?_, hxZ, by omega⟩
      intro a
      refine Fin.cases ?_ (fun b => ?_) a
      · exact hZ1Z hf0
      · exact hfZ b
theorem trdeg_polynomial_quotient {n : ℕ} (P : Ideal (Poly n)) [P.IsPrime] :
    Algebra.trdeg ℂ (Polynomial (Poly n ⧸ P)) =
      (OAI.QuarticPowerFree.affineDimension P : Cardinal) + 1 := by
  have h1 : FaithfulSMul ℂ (Poly n ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective ℂ (Poly n ⧸ P)).mpr (algebraMap ℂ _).injective
  have h2 : FaithfulSMul (Poly n ⧸ P) (Polynomial (Poly n ⧸ P)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr Polynomial.C_injective
  have h := trdeg_add_eq ℂ (Poly n ⧸ P) (A := Polynomial (Poly n ⧸ P))
  rw [Polynomial.trdeg_of_isDomain] at h
  rw [← h, ← OAI.QuarticPowerFree.hilbert_natDegree_eq_trdeg P _
    (OAI.QuarticPowerFree.coordinateHilbert_eventually P)]
  rfl
theorem finite_roots_of_ne_zero (Θ : MvPolynomial Unit ℂ) (hΘ : Θ ≠ 0) :
    {τ : ℂ | MvPolynomial.aeval (fun _ : Unit => τ) Θ = 0}.Finite := by
  let P : Polynomial ℂ := MvPolynomial.aeval (fun _ : Unit => (Polynomial.X : Polynomial ℂ)) Θ
  have hP : ∀ τ, P.eval τ = MvPolynomial.aeval (fun _ : Unit => τ) Θ := by
    intro τ
    rw [eval_aeval_polynomial]
    simp
  have hPne : P ≠ 0 := by
    intro h0
    apply hΘ
    apply MvPolynomial.funext
    intro y
    have hy : y = fun _ : Unit => y () := by
      funext u
      rfl
    have := hP (y ())
    rw [h0, Polynomial.eval_zero] at this
    rw [map_zero, ← MvPolynomial.coe_aeval_eq_eval, hy]
    exact this.symm
  apply (Polynomial.finite_setOf_isRoot hPne).subset
  intro τ hτ
  change P.IsRoot τ
  rw [Polynomial.IsRoot, hP]
  exact hτ
theorem alg_aeval {σ B C : Type*} [CommRing B] [Algebra ℂ B] [CommRing C] [Algebra ℂ C]
    (φ : B →ₐ[ℂ] C) (v : σ → B) (q : MvPolynomial σ ℂ) :
    φ (MvPolynomial.aeval v q) = MvPolynomial.aeval (fun s => φ (v s)) q := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
theorem mk_aeval {k : ℕ} {σ : Type*} (I : Ideal (Poly k)) (v : σ → Poly k)
    (q : MvPolynomial σ ℂ) :
    Ideal.Quotient.mk I (MvPolynomial.aeval v q) =
      MvPolynomial.aeval (fun s => Ideal.Quotient.mk I (v s)) q := by
  have := alg_aeval (Ideal.Quotient.mkₐ ℂ I) v q
  simpa only [Ideal.Quotient.mkₐ_eq_mk] using this
theorem eval_aeval {k : ℕ} {σ : Type*} (y : Point k) (v : σ → Poly k) (q : MvPolynomial σ ℂ) :
    MvPolynomial.aeval y (MvPolynomial.aeval v q) =
      MvPolynomial.aeval (fun s => MvPolynomial.aeval y (v s)) q :=
  alg_aeval (MvPolynomial.aeval y) v q
theorem mem_of_vanishes_on_zeroLocus {k : ℕ} (Z : Ideal (Poly k)) [Z.IsPrime] (q : Poly k)
    (hq : ∀ y ∈ MvPolynomial.zeroLocus ℂ Z, MvPolynomial.aeval y q = 0) : q ∈ Z := by
  have hrad : Z.radical = Z := (Ideal.IsPrime.isRadical inferInstance).radical
  rw [← hrad, ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  exact MvPolynomial.mem_vanishingIdeal_iff.mpr hq
section Image
variable {n m : ℕ}
def image (X : AffineVariety n) (g : Poly n) (F : Fin m → Poly n) : Set (ProjectivePoint m) :=
  {p | ∃ x ∈ X.points, MvPolynomial.aeval x g ≠ 0 ∧
    ∃ hF : (fun i => MvPolynomial.aeval x (F i)) ≠ 0,
      Projectivization.mk ℂ (fun i => MvPolynomial.aeval x (F i)) hF = p}
def fiber (X : AffineVariety n) (g : Poly n) (F : Fin m → Poly n) (p : ProjectivePoint m) :
    Set (Point n) :=
  {x | x ∈ X.points ∧ MvPolynomial.aeval x g ≠ 0 ∧
    ∃ hF : (fun i => MvPolynomial.aeval x (F i)) ≠ 0,
      Projectivization.mk ℂ (fun i => MvPolynomial.aeval x (F i)) hF = p}
def scalarPullback (F : Fin m → Poly n) : Poly m →ₐ[ℂ] Polynomial (Poly n) :=
  MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (F i))
theorem eval_scalarPullback (F : Fin m → Poly n) (x : Point n) (t : ℂ) (f : Poly m) :
    ((scalarPullback F f).map (MvPolynomial.aeval x).toRingHom).eval t =
      MvPolynomial.aeval (t • (fun i => MvPolynomial.aeval x (F i))) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [scalarPullback]
  | add f h hf hh => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hf, hh]
  | mul_X f i hf =>
      rw [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hf]
      simp only [scalarPullback, MvPolynomial.aeval_X, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, map_mul, MvPolynomial.aeval_X, Pi.smul_apply, smul_eq_mul,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] <;> ring
def conePullback (P : Ideal (Poly n)) (F : Fin m → Poly n) :
    Poly m →ₐ[ℂ] Polynomial (Poly n ⧸ P) :=
  MvPolynomial.aeval (fun i => Polynomial.X * Polynomial.C (Ideal.Quotient.mk P (F i)))
theorem conePullback_eq_map (P : Ideal (Poly n)) (F : Fin m → Poly n) (f : Poly m) :
    conePullback P F f = (scalarPullback F f).map (Ideal.Quotient.mk P) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
      simp only [conePullback, scalarPullback, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
        Polynomial.map_C]
      rfl
  | add f h hf hh => simp only [map_add, Polynomial.map_add, hf, hh]
  | mul_X f i hf =>
      rw [map_mul, map_mul, Polynomial.map_mul, hf]
      simp [conePullback, scalarPullback]
theorem conePullback_X (P : Ideal (Poly n)) (F : Fin m → Poly n) (i : Fin m) :
    conePullback P F (MvPolynomial.X i) =
      Polynomial.X * Polynomial.C (Ideal.Quotient.mk P (F i)) := by
  simp [conePullback]
theorem image_vanishingIdeal_eq_ker (X : AffineVariety n) (hX : X.IsIrreducible)
    (g : Poly n) (hg : g ∉ X.ideal) (F : Fin m → Poly n)
    (hF : ∀ x ∈ X.points, MvPolynomial.aeval x g ≠ 0 →
      (fun i => MvPolynomial.aeval x (F i)) ≠ 0) :
    ProjectiveVariety.vanishingIdeal (image X g F) = RingHom.ker (conePullback X.ideal F) := by
  ext f
  rw [RingHom.mem_ker, conePullback_eq_map]
  constructor
  · intro hf
    have hcoeff (k : ℕ) : (scalarPullback F f).coeff k ∈ X.ideal := by
      have hgc : g * (scalarPullback F f).coeff k ∈ X.ideal := by
        rw [← X.vanishingIdeal_points]
        rw [MvPolynomial.mem_vanishingIdeal_iff]
        intro x hx
        rw [map_mul]
        by_cases hxg : MvPolynomial.aeval x g = 0
        · rw [hxg, zero_mul]
        · let Pc : Polynomial ℂ :=
            (scalarPullback F f).map (MvPolynomial.aeval x).toRingHom
          have hP : Pc = 0 := by
            apply Polynomial.eq_zero_of_infinite_isRoot
            apply Set.Infinite.mono (s := ({(0 : ℂ)} : Set ℂ)ᶜ)
              ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl
            intro t ht
            have ht0 : t ≠ 0 := by simpa using ht
            let w : Point m := fun i => MvPolynomial.aeval x (F i)
            have hw : w ≠ 0 := hF x hx hxg
            have htw : t • w ≠ 0 := smul_ne_zero ht0 hw
            have heq : Projectivization.mk ℂ (t • w) htw = Projectivization.mk ℂ w hw :=
              (Projectivization.mk_eq_mk_iff' ℂ (t • w) w htw hw).2 ⟨t, rfl⟩
            have hp : Projectivization.mk ℂ w hw ∈ image X g F :=
              ⟨x, hx, hxg, hw, rfl⟩
            change Pc.eval t = 0
            rw [eval_scalarPullback]
            exact hf (t • w) ⟨htw, heq.symm ▸ hp⟩
          have hz := congrArg (fun Q : Polynomial ℂ => Q.coeff k) hP
          simp only [Pc, Polynomial.coeff_map, Polynomial.coeff_zero] at hz
          rw [show MvPolynomial.aeval x ((scalarPullback F f).coeff k) = 0 from hz, mul_zero]
      exact (hX.mem_or_mem hgc).resolve_left hg
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hcoeff k)
  · intro hf
    rintro w ⟨hw, hp⟩
    obtain ⟨x, hx, hxg, hv, he⟩ := hp
    let v : Point m := fun i => MvPolynomial.aeval x (F i)
    have hcoeff (k : ℕ) : (scalarPullback F f).coeff k ∈ X.ideal := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      have hz := congrArg (fun Q : Polynomial (Poly n ⧸ X.ideal) => Q.coeff k) hf
      simpa using hz
    have hP : (scalarPullback F f).map (MvPolynomial.aeval x).toRingHom = 0 := by
      apply Polynomial.ext
      intro k
      rw [Polynomial.coeff_map, Polynomial.coeff_zero]
      exact hx _ (hcoeff k)
    have he' : Projectivization.mk ℂ w hw = Projectivization.mk ℂ v hv := he.symm
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℂ w v hw hv).mp he'
    have hz := congrArg (Polynomial.eval t) hP
    simpa only [eval_scalarPullback, Polynomial.eval_zero, ← ht] using hz
theorem exists_point_of_not_mem (X : AffineVariety n) (q : Poly n) (hq : q ∉ X.ideal) :
    ∃ x ∈ X.points, MvPolynomial.aeval x q ≠ 0 := by
  by_contra h
  push_neg at h
  apply hq
  rw [← X.vanishingIdeal_points]
  exact MvPolynomial.mem_vanishingIdeal_iff.mpr h
theorem fiber_proportional (X : AffineVariety n) (g : Poly n) (F : Fin m → Poly n)
    (v : Point m) (hv : v ≠ 0) (y : Point n) (hy : y ∈ fiber X g F (Projectivization.mk ℂ v hv)) :
    ∃ c : ℂ, c ≠ 0 ∧ (fun i => MvPolynomial.aeval y (F i)) = c • v := by
  obtain ⟨_, _, hyF, hmk⟩ := hy
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ hyF hv).mp hmk
  refine ⟨c, ?_, hc.symm⟩
  rintro rfl
  apply hyF
  rw [← hc, zero_smul]
theorem fiber_upper_bound (X : AffineVariety n) (hX : X.IsIrreducible) (g : Poly n)
    (hg : g ∉ X.ideal) (F : Fin m → Poly n) (r : ℕ) (j : Fin (r + 1) → Fin m)
    (hj : AlgebraicIndependent ℂ (fun a => (Polynomial.X *
      Polynomial.C (Ideal.Quotient.mk X.ideal (F (j a))) : Polynomial (Poly n ⧸ X.ideal)))) :
    ∃ x ∈ X.points, MvPolynomial.aeval x g ≠ 0 ∧
      ∃ hx : (fun i => MvPolynomial.aeval x (F i)) ≠ 0,
        (AffineVariety.closure (fiber X g F (Projectivization.mk ℂ _ hx))).dimension + r ≤
          X.dimension := by
  classical
  haveI : X.ideal.IsPrime := hX
  set P := X.ideal with hPdef
  set N := X.dimension with hNdef
  have hT : Algebra.trdeg ℂ (Polynomial (Poly n ⧸ P)) = (N : Cardinal) + 1 :=
    trdeg_polynomial_quotient P
  have hrN : r ≤ N := by
    have h := hj.cardinalMk_le_trdeg
    rw [hT, Cardinal.mk_fintype, Fintype.card_fin] at h
    have h' : ((r + 1 : ℕ) : Cardinal) ≤ ((N + 1 : ℕ) : Cardinal) := by
      rw [Nat.cast_add N 1, Nat.cast_one]
      exact h
    have := Nat.cast_le.mp h'
    omega
  set k := N - r with hk
  have hdep : ∀ E : Fin (k + 1) ↪ Fin n, ¬ AlgebraicIndependent ℂ (Sum.elim
      (fun b => (Polynomial.X ^ (fun _ : Fin (k + 1) => (0 : ℕ)) b *
        Polynomial.C (Ideal.Quotient.mk P (MvPolynomial.X (E b))) : Polynomial (Poly n ⧸ P)))
      (fun a => (Polynomial.X * Polynomial.C (Ideal.Quotient.mk P (F (j a))) :
        Polynomial (Poly n ⧸ P)))) := by
    intro E hind
    have h := hind.cardinalMk_le_trdeg
    rw [hT, Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
    have h' : ((k + 1 + (r + 1) : ℕ) : Cardinal) ≤ ((N + 1 : ℕ) : Cardinal) := by
      rw [Nat.cast_add N 1, Nat.cast_one]
      exact h
    have := Nat.cast_le.mp h'
    omega
  choose Φ D hΦhom hΦrel β D' he hene using fun E : Fin (k + 1) ↪ Fin n =>
    exists_generic_coefficient (fun _ : Fin (k + 1) => (0 : ℕ))
      (fun b => Ideal.Quotient.mk P (MvPolynomial.X (E b)))
      (fun a => Ideal.Quotient.mk P (F (j a))) hj (hdep E)
  let e : (Fin (k + 1) ↪ Fin n) → MvPolynomial (Fin (r + 1)) ℂ := fun E =>
    (MvPolynomial.sumAlgEquiv ℂ (Fin (k + 1)) (Fin (r + 1)) (Φ E)).coeff (β E)
  let eP : (Fin (k + 1) ↪ Fin n) → Poly n := fun E =>
    MvPolynomial.aeval (fun a => F (j a)) (e E)
  have heP : ∀ E, eP E ∉ P := by
    intro E hmem
    apply hene E
    have h0 : Ideal.Quotient.mk P (eP E) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [mk_aeval] at h0
    exact h0
  have hj0 : F (j 0) ∉ P := by
    intro hmem
    have h0 := hj.ne_zero 0
    apply h0
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
  let G : Poly n := g * F (j 0) * ∏ E, eP E
  have hG : G ∉ P := by
    intro hmem
    rcases Ideal.IsPrime.mem_or_mem inferInstance hmem with h1 | h1
    · rcases Ideal.IsPrime.mem_or_mem inferInstance h1 with h2 | h2
      · exact hg h2
      · exact hj0 h2
    · obtain ⟨E, _, hE⟩ := Ideal.IsPrime.prod_mem_iff.mp h1
      exact heP E hE
  obtain ⟨x, hxX, hxG⟩ := exists_point_of_not_mem X G hG
  simp only [G, map_mul, map_prod] at hxG
  have hxg : MvPolynomial.aeval x g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxG)
  have hxj0 : MvPolynomial.aeval x (F (j 0)) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hxG)
  have hxE : ∀ E, MvPolynomial.aeval x (eP E) ≠ 0 := by
    intro E
    exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hxG)) E (Finset.mem_univ _)
  set v : Point m := fun i => MvPolynomial.aeval x (F i) with hvdef
  have hv : v ≠ 0 := fun h => hxj0 (congrFun h (j 0))
  refine ⟨x, hxX, hxg, hv, ?_⟩
  change (AffineVariety.closure (fiber X g F (Projectivization.mk ℂ v hv))).dimension + r ≤ N
  suffices hdimk : (AffineVariety.closure (fiber X g F (Projectivization.mk ℂ v hv))).dimension ≤ k by
    omega
  apply dimension_le_of_components
  intro W
  by_contra hW
  push_neg at hW
  set Q := W.val with hQdef
  have hQmin : Q ∈ (MvPolynomial.vanishingIdeal ℂ
      (fiber X g F (Projectivization.mk ℂ v hv))).minimalPrimes := W.property
  haveI hQp : Q.IsPrime := hQmin.isPrime
  have hPQ : P ≤ Q := by
    calc P = MvPolynomial.vanishingIdeal ℂ X.points := X.vanishingIdeal_points.symm
      _ ≤ MvPolynomial.vanishingIdeal ℂ (fiber X g F (Projectivization.mk ℂ v hv)) :=
          MvPolynomial.vanishingIdeal_anti_mono (fun y hy => hy.1)
      _ ≤ Q := hQmin.1.2
  have hj0Q : F (j 0) ∉ Q := by
    apply not_mem_minimalPrimes_of_ne_zero _ _ _ Q hQmin
    intro y hy
    obtain ⟨c, hc, hcv⟩ := fiber_proportional X g F v hv y hy
    have h1 := congrFun hcv (j 0)
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    rw [h1]
    exact mul_ne_zero hc hxj0
  have hlin : ∀ l, MvPolynomial.C (v (j 0)) * F l - MvPolynomial.C (v l) * F (j 0) ∈ Q := by
    intro l
    apply hQmin.1.2
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    intro y hy
    obtain ⟨c, _, hcv⟩ := fiber_proportional X g F v hv y hy
    have h1 := congrFun hcv l
    have h2 := congrFun hcv (j 0)
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    simp only [map_sub, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply, h1, h2]
    ring
  obtain ⟨J, hJinj, hJind⟩ :=
    OAI.QuarticPowerFree.affineDimension_independent_coordinates Q hQp.ne_top
  have hk1 : k + 1 ≤ OAI.QuarticPowerFree.affineDimension Q := hW
  let E : Fin (k + 1) ↪ Fin n :=
    ⟨fun b => J (Fin.castLE hk1 b), hJinj.comp (Fin.castLE_injective hk1)⟩
  have hEind : AlgebraicIndependent ℂ
      (fun b => Ideal.Quotient.mk Q (MvPolynomial.X (E b))) :=
    hJind.comp _ (Fin.castLE_injective hk1)
  let π : (Poly n ⧸ P) →ₐ[ℂ] Poly n ⧸ Q := Ideal.Quotient.factorₐ ℂ hPQ
  have hrelQ := congrArg π (hΦrel E)
  rw [map_zero, alg_aeval] at hrelQ
  set c : Poly n ⧸ Q := Ideal.Quotient.mk Q (F (j 0)) with hcdef
  have hc : c ≠ 0 := fun h => hj0Q (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hv0 : v (j 0) ≠ 0 := hxj0
  let z : Fin (r + 1) → ℂ := fun a => v (j a) / v (j 0)
  have hFja : ∀ a, Ideal.Quotient.mk Q (F (j a)) = c * algebraMap ℂ (Poly n ⧸ Q) (z a) := by
    intro a
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (hlin (j a))
    simp only [map_sub, map_mul, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      at h
    calc Ideal.Quotient.mk Q (F (j a))
        = algebraMap ℂ (Poly n ⧸ Q) ((v (j 0))⁻¹ * v (j 0)) * Ideal.Quotient.mk Q (F (j a)) := by
          rw [inv_mul_cancel₀ hv0, map_one, one_mul]
      _ = algebraMap ℂ (Poly n ⧸ Q) (v (j 0))⁻¹ *
          (algebraMap ℂ (Poly n ⧸ Q) (v (j 0)) * Ideal.Quotient.mk Q (F (j a))) := by
          rw [map_mul, mul_assoc]
      _ = algebraMap ℂ (Poly n ⧸ Q) (v (j 0))⁻¹ *
          (algebraMap ℂ (Poly n ⧸ Q) (v (j a)) * c) := by
          rw [sub_eq_zero.mp h]
      _ = c * algebraMap ℂ (Poly n ⧸ Q) (z a) := by
          simp only [z, div_eq_mul_inv, map_mul]
          ring
  have hfam : (fun s => π (Sum.elim (fun b => Ideal.Quotient.mk P (MvPolynomial.X (E b)))
      (fun a => Ideal.Quotient.mk P (F (j a))) s)) =
      fun s => c ^ (Sum.elim (fun _ : Fin (k + 1) => (0 : ℕ)) (fun _ : Fin (r + 1) => (1 : ℕ)) s) *
        Sum.elim (fun b => Ideal.Quotient.mk Q (MvPolynomial.X (E b)))
          (fun a => algebraMap ℂ (Poly n ⧸ Q) (z a)) s := by
    funext s
    cases s with
    | inl b => simp [π]
    | inr a =>
        simp only [Sum.elim_inr, pow_one]
        rw [← hFja a]
        rfl
  rw [hfam, aeval_scale_of_isWeightedHomogeneous (hΦhom E)] at hrelQ
  have hrel2 := (mul_eq_zero.mp hrelQ).resolve_left (pow_ne_zero _ hc)
  have hfactor : MvPolynomial.aeval (Sum.elim (fun b => Ideal.Quotient.mk Q (MvPolynomial.X (E b)))
      (fun a => algebraMap ℂ (Poly n ⧸ Q) (z a))) (Φ E) =
      MvPolynomial.aeval (fun b => Ideal.Quotient.mk Q (MvPolynomial.X (E b)))
        (MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun a => MvPolynomial.C (z a))) (Φ E)) := by
    rw [alg_aeval]
    refine congrArg (fun φ => MvPolynomial.aeval φ (Φ E)) ?_
    funext s
    cases s with
    | inl b => simp
    | inr a => simp
  rw [hfactor] at hrel2
  have hT0 := (algebraicIndependent_iff.mp hEind) _ hrel2
  rw [aeval_sumElim_X_C] at hT0
  have hcoef := congrArg (fun q : MvPolynomial (Fin (k + 1)) ℂ => q.coeff (β E)) hT0
  simp only [MvPolynomial.coeff_map] at hcoef
  apply hxE E
  have hvj : (fun a => MvPolynomial.aeval x (F (j a))) =
      fun a => (v (j 0)) ^ ((1 : Fin (r + 1) → ℕ) a) * z a := by
    funext a
    simp only [Pi.one_apply, pow_one, z]
    show v (j a) = v (j 0) * (v (j a) / v (j 0))
    field_simp
  change MvPolynomial.aeval x (MvPolynomial.aeval (fun a => F (j a)) (e E)) = 0
  rw [eval_aeval, hvj, aeval_scale_of_isWeightedHomogeneous (he E)]
  have hz0 : MvPolynomial.aeval z (e E) = 0 := by
    simpa [e] using hcoef
  rw [hz0, mul_zero]
theorem fiber_lower_bound (X : AffineVariety n) (hX : X.IsIrreducible) (g : Poly n)
    (hg : g ∉ X.ideal) (F : Fin m → Poly n) (r : ℕ) (j : Fin (r + 1) → Fin m)
    (hj : AlgebraicIndependent ℂ (fun a => (Polynomial.X *
      Polynomial.C (Ideal.Quotient.mk X.ideal (F (j a))) : Polynomial (Poly n ⧸ X.ideal))))
    (hdep : ∀ i : Fin m, ¬ AlgebraicIndependent ℂ (Sum.elim
      (fun u : Unit => (Polynomial.X ^ (fun _ : Unit => (1 : ℕ)) u *
        Polynomial.C (Ideal.Quotient.mk X.ideal (F i)) : Polynomial (Poly n ⧸ X.ideal)))
      (fun a => (Polynomial.X * Polynomial.C (Ideal.Quotient.mk X.ideal (F (j a))) :
        Polynomial (Poly n ⧸ X.ideal))))) :
    ∃ p ∈ image X g F,
      X.dimension ≤ (AffineVariety.closure (fiber X g F p)).dimension + r := by
  classical
  haveI : X.ideal.IsPrime := hX
  set P := X.ideal with hPdef
  choose Φ D hΦhom hΦrel β D' he hene using fun i : Fin m =>
    exists_generic_coefficient (fun _ : Unit => (1 : ℕ))
      (fun _ => Ideal.Quotient.mk P (F i))
      (fun a => Ideal.Quotient.mk P (F (j a))) hj (hdep i)
  let e : Fin m → MvPolynomial (Fin (r + 1)) ℂ := fun i =>
    (MvPolynomial.sumAlgEquiv ℂ Unit (Fin (r + 1)) (Φ i)).coeff (β i)
  let eP : Fin m → Poly n := fun i => MvPolynomial.aeval (fun a => F (j a)) (e i)
  have heP : ∀ i, eP i ∉ P := by
    intro i hmem
    apply hene i
    have h0 : Ideal.Quotient.mk P (eP i) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [mk_aeval] at h0
    exact h0
  have hj0 : F (j 0) ∉ P := by
    intro hmem
    have h0 := hj.ne_zero 0
    apply h0
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
  let G : Poly n := g * F (j 0) * ∏ i, eP i
  have hG : G ∉ P := by
    intro hmem
    rcases Ideal.IsPrime.mem_or_mem inferInstance hmem with h1 | h1
    · rcases Ideal.IsPrime.mem_or_mem inferInstance h1 with h2 | h2
      · exact hg h2
      · exact hj0 h2
    · obtain ⟨i, _, hi⟩ := Ideal.IsPrime.prod_mem_iff.mp h1
      exact heP i hi
  obtain ⟨x, hxX, hxG⟩ := exists_point_of_not_mem X G hG
  simp only [G, map_mul, map_prod] at hxG
  have hxg : MvPolynomial.aeval x g ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxG)
  have hxj0 : MvPolynomial.aeval x (F (j 0)) ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hxG)
  have hxE : ∀ i, MvPolynomial.aeval x (eP i) ≠ 0 := by
    intro i
    exact (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hxG)) i (Finset.mem_univ _)
  set v : Point m := fun i => MvPolynomial.aeval x (F i) with hvdef
  have hv : v ≠ 0 := fun h => hxj0 (congrFun h (j 0))
  have hv0 : v (j 0) ≠ 0 := hxj0
  let z : Fin (r + 1) → ℂ := fun a => v (j a) / v (j 0)
  have hz0 : z 0 = 1 := div_self hv0
  let f : Fin r → Poly n := fun b =>
    MvPolynomial.C (v (j 0)) * F (j b.succ) - MvPolynomial.C (v (j b.succ)) * F (j 0)
  have hfx : ∀ b, MvPolynomial.aeval x (f b) = 0 := by
    intro b
    simp only [f, map_sub, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply, v]
    ring
  obtain ⟨Z, hZp, hPZ, hfZ, hxZ, hdimZ⟩ :=
    exists_prime_cut x r f P inferInstance hxX hfx
  haveI : Z.IsPrime := hZp
  have hez : ∀ i, MvPolynomial.aeval z (e i) ≠ 0 := by
    intro i hzero
    apply hxE i
    have hvj : (fun a => MvPolynomial.aeval x (F (j a))) =
        fun a => (v (j 0)) ^ ((1 : Fin (r + 1) → ℕ) a) * z a := by
      funext a
      simp only [Pi.one_apply, pow_one, z]
      show v (j a) = v (j 0) * (v (j a) / v (j 0))
      field_simp
    change MvPolynomial.aeval x (MvPolynomial.aeval (fun a => F (j a)) (e i)) = 0
    rw [eval_aeval, hvj, aeval_scale_of_isWeightedHomogeneous (he i), hzero, mul_zero]
  let Θ : Fin m → MvPolynomial Unit ℂ := fun i =>
    MvPolynomial.aeval (Sum.elim MvPolynomial.X (fun a => MvPolynomial.C (z a))) (Φ i)
  have hΘ : ∀ i, Θ i ≠ 0 := by
    intro i h0
    apply hez i
    have hc := congrArg (fun q : MvPolynomial Unit ℂ => q.coeff (β i)) h0
    simp only [Θ, aeval_sumElim_X_C, MvPolynomial.coeff_map] at hc
    simpa [e] using hc
  let Rt : Fin m → Set ℂ := fun i => {τ | MvPolynomial.aeval (fun _ : Unit => τ) (Θ i) = 0}
  have hRt : ∀ i, (Rt i).Finite := fun i => finite_roots_of_ne_zero (Θ i) (hΘ i)
  have hΘeval : ∀ i τ, MvPolynomial.aeval (fun _ : Unit => τ) (Θ i) =
      MvPolynomial.aeval (Sum.elim (fun _ : Unit => τ) z) (Φ i) := by
    intro i τ
    simp only [Θ]
    rw [alg_aeval]
    refine congrArg (fun φ => MvPolynomial.aeval φ (Φ i)) ?_
    funext s
    cases s with
    | inl u => simp
    | inr a => simp
  let pick : Point m → ProjectivePoint m := fun ζ =>
    if h : ζ = 0 then Projectivization.mk ℂ v hv else Projectivization.mk ℂ ζ h
  let Pset : Set (ProjectivePoint m) := pick '' (Set.univ.pi Rt)
  have hPsetfin : Pset.Finite := (Set.Finite.pi (fun i => hRt i)).image pick
  have hyX : ∀ y ∈ MvPolynomial.zeroLocus ℂ Z, y ∈ X.points := by
    intro y hy
    exact MvPolynomial.zeroLocus_anti_mono hPZ hy
  have hPset : ∀ y ∈ MvPolynomial.zeroLocus ℂ Z, MvPolynomial.aeval y (F (j 0)) ≠ 0 →
      ∀ hw : (fun i => MvPolynomial.aeval y (F i)) ≠ 0,
        Projectivization.mk ℂ (fun i => MvPolynomial.aeval y (F i)) hw ∈ Pset := by
    intro y hy hyj hw
    set w : Point m := fun i => MvPolynomial.aeval y (F i) with hwdef
    have hw0 : w (j 0) ≠ 0 := hyj
    let ζ : Point m := (w (j 0))⁻¹ • w
    have hζ0 : ζ (j 0) = 1 := by
      simp only [ζ, Pi.smul_apply, smul_eq_mul]
      exact inv_mul_cancel₀ hw0
    have hζne : ζ ≠ 0 := fun h => by
      have := congrFun h (j 0)
      rw [hζ0] at this
      exact one_ne_zero this
    have hwj : ∀ a, w (j a) = w (j 0) * z a := by
      intro a
      refine Fin.cases ?_ (fun b => ?_) a
      · rw [hz0, mul_one]
      · have hb := (MvPolynomial.mem_zeroLocus_iff.mp hy) _ (hfZ b)
        simp only [f, map_sub, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
          RingHom.id_apply] at hb
        simp only [z]
        field_simp
        linear_combination hb
    have hwi : ∀ i, w i = w (j 0) * ζ i := by
      intro i
      simp only [ζ, Pi.smul_apply, smul_eq_mul]
      field_simp
    have hroot : ∀ i, ζ i ∈ Rt i := by
      intro i
      change MvPolynomial.aeval (fun _ : Unit => ζ i) (Θ i) = 0
      rw [hΘeval]
      have hrel : MvPolynomial.aeval y
          (MvPolynomial.aeval (Sum.elim (fun _ : Unit => F i) (fun a => F (j a))) (Φ i)) = 0 := by
        apply hyX y hy
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        rw [mk_aeval]
        have hfun : (fun s => Ideal.Quotient.mk X.ideal
            (Sum.elim (fun _ : Unit => F i) (fun a => F (j a)) s)) =
            Sum.elim (fun _ : Unit => Ideal.Quotient.mk P (F i))
              (fun a => Ideal.Quotient.mk P (F (j a))) := by
          funext s
          cases s with
          | inl u => rfl
          | inr a => rfl
        rw [hfun]
        exact hΦrel i
      rw [eval_aeval] at hrel
      have hfam : (fun s => MvPolynomial.aeval y
          (Sum.elim (fun _ : Unit => F i) (fun a => F (j a)) s)) =
          fun s => (w (j 0)) ^ (Sum.elim (fun _ : Unit => (1 : ℕ)) (fun _ : Fin (r + 1) => (1 : ℕ)) s) *
            Sum.elim (fun _ : Unit => ζ i) z s := by
        funext s
        cases s with
        | inl u =>
            simp only [Sum.elim_inl, pow_one]
            exact hwi i
        | inr a =>
            simp only [Sum.elim_inr, pow_one]
            exact hwj a
      rw [hfam, aeval_scale_of_isWeightedHomogeneous (hΦhom i)] at hrel
      exact (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero _ hw0)
    refine ⟨ζ, fun i _ => hroot i, ?_⟩
    simp only [pick, dif_neg hζne]
    apply (Projectivization.mk_eq_mk_iff' ℂ ζ w hζne hw).mpr
    exact ⟨(w (j 0))⁻¹, rfl⟩
  have hgZ : g ∉ Z := fun h => hxg ((MvPolynomial.mem_zeroLocus_iff.mp hxZ) g h)
  have hj0Z : F (j 0) ∉ Z := fun h => hxj0 ((MvPolynomial.mem_zeroLocus_iff.mp hxZ) _ h)
  obtain ⟨p', hp'⟩ : ∃ p' : ProjectivePoint m, ∀ y ∈ MvPolynomial.zeroLocus ℂ Z,
      MvPolynomial.aeval y g ≠ 0 → MvPolynomial.aeval y (F (j 0)) ≠ 0 →
      ∀ hw : (fun i => MvPolynomial.aeval y (F i)) ≠ 0,
        Projectivization.mk ℂ (fun i => MvPolynomial.aeval y (F i)) hw = p' := by
    by_contra hcon
    push_neg at hcon
    let hp : ProjectivePoint m → Fin m → Poly n := fun p' l =>
      MvPolynomial.C (p'.rep (j 0)) * F l - MvPolynomial.C (p'.rep l) * F (j 0)
    have hl : ∀ p' : ProjectivePoint m, ∃ l, hp p' l ∉ Z := by
      intro p'
      obtain ⟨y, hyZ, hyg, hyj, hw, hne⟩ := hcon p'
      by_contra hall
      push_neg at hall
      apply hne
      have hyl : ∀ l, p'.rep (j 0) * MvPolynomial.aeval y (F l) =
          p'.rep l * MvPolynomial.aeval y (F (j 0)) := by
        intro l
        have := (MvPolynomial.mem_zeroLocus_iff.mp hyZ) _ (hall l)
        simp only [hp, map_sub, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
          RingHom.id_apply] at this
        exact sub_eq_zero.mp this
      have hr0 : p'.rep (j 0) ≠ 0 := by
        intro h0
        apply p'.rep_nonzero
        funext l
        have := hyl l
        rw [h0, zero_mul] at this
        exact (mul_eq_zero.mp this.symm).resolve_right hyj
      conv_rhs => rw [← Projectivization.mk_rep p']
      apply (Projectivization.mk_eq_mk_iff' ℂ _ _ hw p'.rep_nonzero).mpr
      refine ⟨MvPolynomial.aeval y (F (j 0)) / p'.rep (j 0), ?_⟩
      funext l
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_eq_iff hr0]
      linear_combination (hyl l).symm
    choose l hl using hl
    let H : Poly n := g * F (j 0) * ∏ p' ∈ hPsetfin.toFinset, hp p' (l p')
    have hHZ : H ∉ Z := by
      intro hmem
      rcases Ideal.IsPrime.mem_or_mem inferInstance hmem with h1 | h1
      · rcases Ideal.IsPrime.mem_or_mem inferInstance h1 with h2 | h2
        · exact hgZ h2
        · exact hj0Z h2
      · obtain ⟨p', _, hp'⟩ := Ideal.IsPrime.prod_mem_iff.mp h1
        exact hl p' hp'
    apply hHZ
    apply mem_of_vanishes_on_zeroLocus
    intro y hy
    simp only [H, map_mul, map_prod]
    by_cases hyg : MvPolynomial.aeval y g = 0
    · rw [hyg, zero_mul, zero_mul]
    by_cases hyj : MvPolynomial.aeval y (F (j 0)) = 0
    · rw [hyj, mul_zero, zero_mul]
    have hw : (fun i => MvPolynomial.aeval y (F i)) ≠ 0 := fun h => hyj (congrFun h (j 0))
    have hmemPset := hPset y hy hyj hw
    set q := Projectivization.mk ℂ (fun i => MvPolynomial.aeval y (F i)) hw with hqdef
    have hfac : MvPolynomial.aeval y (hp q (l q)) = 0 := by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ q.rep
        (fun i => MvPolynomial.aeval y (F i)) q.rep_nonzero hw).mp (by
          rw [Projectivization.mk_rep])
      simp only [hp, map_sub, map_mul, MvPolynomial.aeval_C, Algebra.algebraMap_self,
        RingHom.id_apply]
      rw [← hc]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [Finset.prod_eq_zero (hPsetfin.mem_toFinset.mpr hmemPset) hfac, mul_zero]
  have hxp' : Projectivization.mk ℂ v hv = p' := hp' x hxZ hxg hxj0 hv
  refine ⟨p', ⟨x, hxX, hxg, hv, hxp'⟩, ?_⟩
  have hIZ : MvPolynomial.vanishingIdeal ℂ (fiber X g F p') ≤ Z := by
    intro q hq
    have hprod : q * (g * F (j 0)) ∈ Z := by
      apply mem_of_vanishes_on_zeroLocus
      intro y hy
      rw [map_mul, map_mul]
      by_cases hyg : MvPolynomial.aeval y g = 0
      · rw [hyg, zero_mul, mul_zero]
      by_cases hyj : MvPolynomial.aeval y (F (j 0)) = 0
      · rw [hyj, mul_zero, mul_zero]
      have hw : (fun i => MvPolynomial.aeval y (F i)) ≠ 0 := fun h => hyj (congrFun h (j 0))
      have hyfib : y ∈ fiber X g F p' := ⟨hyX y hy, hyg, hw, hp' y hy hyg hyj hw⟩
      rw [(MvPolynomial.mem_vanishingIdeal_iff.mp hq) y hyfib, zero_mul]
    rcases Ideal.IsPrime.mem_or_mem inferInstance hprod with h1 | h1
    · exact h1
    · rcases Ideal.IsPrime.mem_or_mem inferInstance h1 with h2 | h2
      · exact absurd h2 hgZ
      · exact absurd h2 hj0Z
  have hmono := affineDimension_mono hIZ
  have hXP : X.dimension = OAI.QuarticPowerFree.affineDimension P := rfl
  change X.dimension ≤ OAI.QuarticPowerFree.affineDimension
    (MvPolynomial.vanishingIdeal ℂ (fiber X g F p')) + r
  omega
theorem polynomial_projective_image_dimension {d : ℕ}
    (X : AffineVariety n) (hX : X.IsIrreducible) (g : Poly n) (hg : g ∉ X.ideal)
    (F : Fin m → Poly n)
    (hF : ∀ x ∈ X.points, MvPolynomial.aeval x g ≠ 0 →
      (fun i => MvPolynomial.aeval x (F i)) ≠ 0)
    (hfib : ∀ p ∈ image X g F, (AffineVariety.closure (fiber X g F p)).dimension = d) :
    X.dimension = (ProjectiveVariety.closure (image X g F)).dimension + d := by
  classical
  haveI : X.ideal.IsPrime := hX
  set P := X.ideal with hPdef
  set ψ := conePullback P F with hψdef
  have hker := image_vanishingIdeal_eq_ker X hX g hg F hF
  obtain ⟨x0, hx0X, hx0g⟩ := exists_point_of_not_mem X g hg
  have hS : (image X g F).Nonempty := ⟨_, x0, hx0X, hx0g, hF x0 hx0X hx0g, rfl⟩
  set Y := ProjectiveVariety.closure (image X g F) with hYdef
  have hYne : Y.points.Nonempty := hS.mono (ProjectiveVariety.subset_closure _)
  have hcone := ProjectiveVariety.dimension_cone Y hYne
  have hdimQ : OAI.QuarticPowerFree.affineDimension (RingHom.ker ψ) = Y.dimension + 1 := by
    rw [← hker]
    exact hcone
  set r := Y.dimension with hrdef
  haveI hQp : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  obtain ⟨j1, _, hj1ind⟩ :=
    OAI.QuarticPowerFree.affineDimension_independent_coordinates (RingHom.ker ψ) hQp.ne_top
  let j : Fin (r + 1) → Fin m := fun a => j1 (Fin.cast hdimQ.symm a)
  have hjind0 : AlgebraicIndependent ℂ
      (fun a => Ideal.Quotient.mk (RingHom.ker ψ) (MvPolynomial.X (j a))) :=
    hj1ind.comp _ (Fin.cast_injective _)
  have hψX : ∀ i, ψ (MvPolynomial.X i) =
      Polynomial.X * Polynomial.C (Ideal.Quotient.mk P (F i)) := fun i => conePullback_X P F i
  have hj : AlgebraicIndependent ℂ (fun a => (Polynomial.X *
      Polynomial.C (Ideal.Quotient.mk P (F (j a))) : Polynomial (Poly n ⧸ P))) := by
    rw [algebraicIndependent_iff]
    intro q hq
    apply (algebraicIndependent_iff.mp hjind0) q
    rw [← mk_aeval]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [RingHom.mem_ker]
    change ψ (MvPolynomial.aeval (fun a => MvPolynomial.X (j a)) q) = 0
    rw [alg_aeval (B := Poly m) (C := Polynomial (Poly n ⧸ P)) ψ]
    simpa only [hψX] using hq
  have hdep : ∀ i : Fin m, ¬ AlgebraicIndependent ℂ (Sum.elim
      (fun u : Unit => (Polynomial.X ^ (fun _ : Unit => (1 : ℕ)) u *
        Polynomial.C (Ideal.Quotient.mk P (F i)) : Polynomial (Poly n ⧸ P)))
      (fun a => (Polynomial.X * Polynomial.C (Ideal.Quotient.mk P (F (j a))) :
        Polynomial (Poly n ⧸ P)))) := by
    intro i hind
    have hpre : AlgebraicIndependent ℂ (Sum.elim
        (fun _ : Unit => Ideal.Quotient.mk (RingHom.ker ψ) (MvPolynomial.X i))
        (fun a => Ideal.Quotient.mk (RingHom.ker ψ) (MvPolynomial.X (j a)))) := by
      rw [algebraicIndependent_iff]
      intro q hq
      apply (algebraicIndependent_iff.mp hind) q
      have hfam : (Sum.elim
          (fun _ : Unit => Ideal.Quotient.mk (RingHom.ker ψ) (MvPolynomial.X i))
          (fun a => Ideal.Quotient.mk (RingHom.ker ψ) (MvPolynomial.X (j a)))) =
          fun s => Ideal.Quotient.mk (RingHom.ker ψ)
            (Sum.elim (fun _ : Unit => (MvPolynomial.X i : Poly m))
              (fun a => MvPolynomial.X (j a)) s) := by
        funext s
        cases s with
        | inl u => rfl
        | inr a => rfl
      rw [hfam, ← mk_aeval, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker,
        alg_aeval (B := Poly m) (C := Polynomial (Poly n ⧸ P)) ψ] at hq
      have hfun2 : (fun s => ψ (Sum.elim (fun _ : Unit => (MvPolynomial.X i : Poly m))
          (fun a => MvPolynomial.X (j a)) s)) =
          Sum.elim (fun u : Unit => (Polynomial.X ^ (fun _ : Unit => (1 : ℕ)) u *
            Polynomial.C (Ideal.Quotient.mk P (F i)) : Polynomial (Poly n ⧸ P)))
            (fun a => Polynomial.X * Polynomial.C (Ideal.Quotient.mk P (F (j a)))) := by
        funext s
        cases s with
        | inl u => simp [hψX]
        | inr a => simp [hψX]
      rw [hfun2] at hq
      exact hq
    have h := hpre.cardinalMk_le_trdeg
    rw [← affineDimension_eq_trdeg, hdimQ, Cardinal.mk_fintype, Fintype.card_sum,
      Fintype.card_unit, Fintype.card_fin, Nat.cast_le] at h
    omega
  obtain ⟨x, hxX, hxg, hx, hup⟩ := fiber_upper_bound X hX g hg F r j hj
  obtain ⟨p, hp, hlow⟩ := fiber_lower_bound X hX g hg F r j hj hdep
  have hd1 := hfib _ ⟨x, hxX, hxg, hx, rfl⟩
  have hd2 := hfib p hp
  rw [hd1] at hup
  rw [hd2] at hlow
  omega
end Image
end GenericFiber
end
end DistinctDistances
end

-- DistinctDistances.TrackB.GeometryModel
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open scoped BigOperators
open LinearMap (BilinForm)
def skewDim (e : ℕ) : ℕ := e.choose 2
def flatDim (e : ℕ) : ℕ := (e - 1).choose 2
structure SkewCoordinates (e : ℕ) where
  decode : Point (skewDim e) ≃ₗ[ℂ] alternatingForms (U := Point e)
def joinPoints {n m : ℕ} (x : Point n) (y : Point m) : Point (n + m) := Fin.addCases x y
def firstPoint {n m : ℕ} (x : Point (n + m)) : Point n := fun i => x (Fin.castAdd m i)
def secondPoint {n m : ℕ} (x : Point (n + m)) : Point m := fun i => x (Fin.natAdd n i)
def covectorOfPoint {e : ℕ} (y : Point e) : Module.Dual ℂ (Point e) :=
  ∑ i : Fin e, y i • LinearMap.proj i
def pointOfCovector {e : ℕ} (y : Module.Dual ℂ (Point e)) : Point e :=
  fun i => y (Pi.single i 1)
def parameterValue {e : ℕ} (w : Point (e + e)) : ℂ :=
  covectorOfPoint (secondPoint w) (firstPoint w)
def parameterQuadric (e : ℕ) : Set (ProjectivePoint (e + e)) :=
  {p | parameterValue p.rep = 0}
def affineParameters (e : ℕ) : Set (ProjectivePoint (e + e)) :=
  {p | p ∈ parameterQuadric e ∧ firstPoint p.rep ≠ 0}
def evaluationFlat {e : ℕ} (C : SkewCoordinates e) (p : ProjectivePoint (e + e)) :
    Set (Point (skewDim e)) :=
  {z | (C.decode z).val (firstPoint p.rep) = covectorOfPoint (secondPoint p.rep)}
def graphVector {e : ℕ} (C : SkewCoordinates e) (z : Point (skewDim e))
    (v : Point e) : Point (e + e) :=
  joinPoints v (pointOfCovector ((C.decode z).val v))
theorem graphVector_ne_zero {e : ℕ} (C : SkewCoordinates e) (z : Point (skewDim e))
    (v : Point e) (hv : v ≠ 0) : graphVector C z v ≠ 0 := by
  intro h
  apply hv
  have hfirst : firstPoint (graphVector C z v) = v := by
    ext i
    simp [firstPoint, graphVector, joinPoints]
  calc
    v = firstPoint (graphVector C z v) := hfirst.symm
    _ = firstPoint 0 := congrArg firstPoint h
    _ = 0 := rfl
def graphParameter {e : ℕ} (C : SkewCoordinates e) (z : Point (skewDim e))
    (v : Point e) (hv : v ≠ 0) : ProjectivePoint (e + e) :=
  Projectivization.mk ℂ (graphVector C z v) (graphVector_ne_zero C z v hv)
def workingPoints {e : ℕ} (V : AffineVariety (skewDim e)) (H : Poly (skewDim e)) :
    Set (Point (skewDim e)) := {z | z ∈ V ∧ MvPolynomial.aeval z H ≠ 0}
def rulingPoints {e : ℕ} (Γ : AffineVariety (skewDim e + e)) (H : Poly (skewDim e)) :
    Set (Point (skewDim e + e)) :=
  {w | w ∈ Γ ∧ MvPolynomial.aeval (firstPoint w) H ≠ 0}
def directionFiber {e : ℕ} (Γ : AffineVariety (skewDim e + e)) (z : Point (skewDim e)) :
    Set (Point e) := {v | joinPoints z v ∈ Γ}
def IsAffineLine {e : ℕ} (T : Set (Point e)) : Prop :=
  ∃ b a : Point e, a ≠ 0 ∧ T = {v | ∃ t : ℂ, v = b + t • a}
def parameterImage {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (H : Poly (skewDim e)) :
    Set (ProjectivePoint (e + e)) :=
  {p | ∃ z v, joinPoints z v ∈ rulingPoints Γ H ∧
    ∃ hv : v ≠ 0, graphParameter C z v hv = p}
def parameterClosure {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (H : Poly (skewDim e)) :
    ProjectiveVariety (e + e) := ProjectiveVariety.closure (parameterImage C Γ H)
def pointProjection (e : ℕ) : Point (skewDim e + e) →ₗ[ℂ] Point (skewDim e) where
  toFun := firstPoint
  map_add' := by intros; rfl
  map_smul' := by intros; rfl
structure IsRulingIncidence {e : ℕ} (C : SkewCoordinates e)
    (V : AffineVariety (skewDim e)) (Γ : AffineVariety (skewDim e + e))
    (H : Poly (skewDim e)) (a : Fin e) (j N : ℕ) : Prop where
  variety_irreducible : V.IsIrreducible
  incidence_irreducible : Γ.IsIrreducible
  nonzero_section : H ∉ V.ideal
  fiber_cases : j ≤ 1
  bound_positive : 1 ≤ N
  incidence_dimension : Γ.dimension = V.dimension + j
  normalized : ∀ w ∈ Γ.points, secondPoint w a = 1
  point_containment : ∀ w ∈ Γ.points, firstPoint w ∈ V
  dominant : ∀ z ∈ workingPoints V H, (directionFiber Γ z).Nonempty
  smooth : ∀ w ∈ rulingPoints Γ H,
    Γ.IsSmoothAt w ∧ V.IsSmoothAt (firstPoint w) ∧
      (Γ.tangentSpace w).map (pointProjection e) = V.tangentSpace (firstPoint w)
  finite_fiber : j = 0 → ∀ z ∈ workingPoints V H,
    (directionFiber Γ z).Finite ∧ (directionFiber Γ z).ncard ≤ N
  line_fiber : j = 1 → ∀ z ∈ workingPoints V H, IsAffineLine (directionFiber Γ z)
  codimension_one : j = 1 → V.dimension + 1 = skewDim e
  actual_flats : ∀ z v, joinPoints z v ∈ rulingPoints Γ H →
    ∀ hv : v ≠ 0, evaluationFlat C (graphParameter C z v hv) ⊆ V.points
  full_parameter_fibers : ∀ p ∈ parameterImage C Γ H, ∀ z ∈ workingPoints V H,
    z ∈ evaluationFlat C p ↔ ∃ v, joinPoints z v ∈ rulingPoints Γ H ∧
      ∃ hv : v ≠ 0, graphParameter C z v hv = p
def linearProjectivePlane {n : ℕ} (L : Submodule ℂ (Point n)) : ProjectiveVariety n :=
  ProjectiveVariety.closure {p | ∃ x ∈ L, ∃ hx : x ≠ 0, Projectivization.mk ℂ x hx = p}
def IsMaximalIsotropic {e : ℕ} (L : Submodule ℂ (Point (e + e))) : Prop :=
  Module.finrank ℂ L = e ∧ ∀ x ∈ L, parameterValue x = 0
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackE.SkewPoint
noncomputable section
namespace DistinctDistances
noncomputable section
def skewToPoint {e : ℕ} (z : SkewIdx e → ℂ) : Point (Fintype.card (SkewIdx e)) :=
  fun i => z ((Fintype.equivFin (SkewIdx e)).symm i)
end
end DistinctDistances
end
