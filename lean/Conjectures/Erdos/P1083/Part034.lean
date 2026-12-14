import Mathlib
import Conjectures.Erdos.P1083.Part031

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackA.ProjectiveChartRankSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
local instance ddLocal308x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem linearChart_hilbert {n : ℕ} (V : ProjectiveVariety n) (A : AffineVariety n)
    (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1) (hIA : V.ideal ≤ A.ideal)
    (hℓA : ℓ - 1 ∈ A.ideal)
    (hmem : ∀ (d : ℕ) (f : Poly n), f.IsHomogeneous d →
      (f ∈ A.ideal ↔ f ∈ V.ideal)) (D : ℕ) : A.hilbert D = V.hilbert D := by
  classical
  let Q := Ideal.Quotient.factorₐ ℂ hIA
  let S := V.restrictionSpace D
  let T := A.restrictionSpace D
  let e : S →ₗ[ℂ] T :=
    { toFun := fun x => ⟨Q x.val, by
        obtain ⟨f, hf, hfx⟩ := Submodule.mem_map.mp x.property
        apply Submodule.mem_map.mpr
        refine ⟨f, OAI.QuarticPowerFree.mem_totalSpace.mpr hf.totalDegree_le, ?_⟩
        change Ideal.Quotient.mk A.ideal f = Q x.val
        change Ideal.Quotient.mk V.ideal f = x.val at hfx
        rw [← hfx]
        simp [Q]⟩
      map_add' x y := by
        apply Subtype.ext
        exact Q.map_add _ _
      map_smul' c x := by
        apply Subtype.ext
        exact Q.toLinearMap.map_smul c _ }
  have hzero (x : S) (hx : e x = 0) : x = 0 := by
    obtain ⟨f, hf, hfx⟩ := Submodule.mem_map.mp x.property
    change Ideal.Quotient.mk V.ideal f = x.val at hfx
    have hq : Q x.val = 0 := congrArg Subtype.val hx
    rw [← hfx] at hq
    have hfA : f ∈ A.ideal := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      simpa [Q] using hq
    have hfV := (hmem D f hf).1 hfA
    apply Subtype.ext
    rw [← hfx]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hfV
  have hinj : Function.Injective e := by
    intro x y hxy
    have hz : e (x-y) = 0 := by rw [map_sub, hxy, sub_self]
    exact sub_eq_zero.mp (hzero (x-y) hz)
  have hsurj : Function.Surjective e := by
    intro y
    obtain ⟨f, hf, hfy⟩ := Submodule.mem_map.mp y.property
    let g := chartHomogenize ℓ D f
    have hg : g.IsHomogeneous D := chartHomogenize_homogeneous ℓ f hℓ
    let x : S := ⟨Ideal.Quotient.mk V.ideal g, Submodule.mem_map.mpr ⟨g, hg, rfl⟩⟩
    refine ⟨x, ?_⟩
    apply Subtype.ext
    change Q (Ideal.Quotient.mk V.ideal g) = y.val
    calc
      _ = Ideal.Quotient.mk A.ideal g := by simp [Q]
      _ = Ideal.Quotient.mk A.ideal f := chartHomogenize_mod ℓ f
        (OAI.QuarticPowerFree.mem_totalSpace.mp hf) A.ideal hℓA
      _ = y.val := hfy
  exact (LinearEquiv.ofBijective e ⟨hinj, hsurj⟩).finrank_eq.symm
theorem linearSlice_hilbert {n : ℕ} (V : ProjectiveVariety n)
    (hV : V.IsIrreducible) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    (hℓV : ℓ ∉ V.ideal) (D : ℕ) :
    (projectiveLinearSlice V ℓ).hilbert D = V.hilbert D := by
  apply linearChart_hilbert V (projectiveLinearSlice V ℓ) ℓ hℓ
  · exact le_sup_left.trans Ideal.le_radical
  · exact Ideal.le_radical (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))
  · intro d f hf
    exact homogeneous_mem_linearSlice_iff V hV ℓ f hℓ hℓV hf
theorem linearChart_polynomial {n : ℕ} (V : ProjectiveVariety n) (A : AffineVariety n)
    (hH : ∀ D, A.hilbert D = V.hilbert D) : A.hilbertPolynomial = V.hilbertPolynomial := by
  apply OAI.QuarticPowerFree.polynomial_eq_of_eventually_nat_eval_eq
  obtain ⟨NP, hP⟩ := V.hilbert_eventually
  obtain ⟨NA, hA⟩ := Filter.eventually_atTop.mp A.hilbert_eventually
  filter_upwards [Filter.eventually_atTop.mpr ⟨max (NP+1) NA, by
    intro D hD
    have hDP : NP < D := Nat.lt_of_succ_le ((le_max_left _ _).trans hD)
    have hDA : NA ≤ D := (le_max_right _ _).trans hD
    calc
      A.hilbertPolynomial.eval (D : ℚ) = (A.hilbert D : ℚ) := (hA D hDA).symm
      _ = (V.hilbert D : ℚ) := by rw [hH D]
      _ = V.hilbertPolynomial.eval (D : ℚ) := hP D hDP⟩] with D hD
  exact hD
theorem linearSlice_dimension {n : ℕ} (V : ProjectiveVariety n)
    (hV : V.IsIrreducible) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    (hℓV : ℓ ∉ V.ideal) : (projectiveLinearSlice V ℓ).dimension = V.dimension := by
  have hP := linearChart_polynomial V (projectiveLinearSlice V ℓ)
    (linearSlice_hilbert V hV ℓ hℓ hℓV)
  change (projectiveLinearSlice V ℓ).hilbertPolynomial.natDegree = V.hilbertPolynomial.natDegree
  rw [hP]
theorem linearSlice_degree {n : ℕ} (V : ProjectiveVariety n)
    (hV : V.IsIrreducible) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    (hℓV : ℓ ∉ V.ideal) : (projectiveLinearSlice V ℓ).degree = V.degree := by
  have hP := linearChart_polynomial V (projectiveLinearSlice V ℓ)
    (linearSlice_hilbert V hV ℓ hℓ hℓV)
  have hdim := linearSlice_dimension V hV ℓ hℓ hℓV
  change ((projectiveLinearSlice V ℓ).dimension.factorial : ℚ) *
      (projectiveLinearSlice V ℓ).hilbertPolynomial.coeff (projectiveLinearSlice V ℓ).dimension =
    V.hilbertPolynomial.coeff V.dimension * (V.dimension.factorial : ℚ)
  rw [hdim, hP]
  ring
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.ProjectiveChartComponents
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
local instance ddLocal309x4z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem exists_common_linear_chart {n : ℕ} (F : ProjectiveFamily.Family n)
    (hF : ∀ V ∈ F, V.IsIrreducible) :
    ∃ ℓ : Poly n, ℓ.IsHomogeneous 1 ∧ ∀ V ∈ F, ℓ ∉ V.ideal := by
  let H := MvPolynomial.homogeneousSubmodule (Fin n) ℂ 1
  let bad (V : F) : Submodule ℂ H :=
    (V.val.ideal.restrictScalars ℂ).comap H.subtype
  have hbad (V : F) : bad V ≠ ⊤ := by
    intro ht
    have hx (i : Fin n) : (MvPolynomial.X i : Poly n) ∈ V.val.ideal := by
      let x : H := ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i⟩
      have hxb : x ∈ bad V := by rw [ht]; trivial
      exact hxb
    have hone : (1 : Poly n) ∈ V.val.ideal :=
      V.val.isSaturated 1 (fun i => ⟨1, by simpa only [pow_one, mul_one] using hx i⟩)
    exact (hF V.val V.property).one_notMem hone
  obtain ⟨ℓ, hℓ⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hbad
  refine ⟨ℓ.val, ℓ.property, ?_⟩
  intro V hV hmem
  exact hℓ ⟨V, hV⟩ hmem
def sliceProjectivization {n : ℕ} (A : AffineVariety n) : ProjectiveVariety n :=
  ProjectiveVariety.closure {p | ∃ x ∈ A.points, ∃ hx : x ≠ 0,
    Projectivization.mk ℂ x hx = p}
theorem slice_point_ne_zero {n : ℕ} (A : AffineVariety n) (ℓ : Poly n)
    (hℓ : ℓ.IsHomogeneous 1) (hℓA : ℓ - 1 ∈ A.ideal)
    (x : Point n) (hx : x ∈ A.points) : x ≠ 0 := by
  have hxℓ : MvPolynomial.eval x ℓ = 1 := by
    have hz := hx (ℓ-1) hℓA
    simpa only [MvPolynomial.aeval_eq_eval, map_sub, map_one, sub_eq_zero] using hz
  intro hx0
  have hzero : MvPolynomial.eval x ℓ = 0 := by
    rw [hx0]
    have h := Bridges.homogeneous_eval_smul ℓ hℓ (0 : ℂ) x
    simpa only [zero_smul, pow_one, zero_mul] using h
  exact zero_ne_one (hzero.symm.trans hxℓ)
theorem sliceProjectivization_mem_iff {n d : ℕ} (A : AffineVariety n) (ℓ f : Poly n)
    (hℓ : ℓ.IsHomogeneous 1) (hℓA : ℓ - 1 ∈ A.ideal) (hf : f.IsHomogeneous d) :
    f ∈ (sliceProjectivization A).ideal ↔ f ∈ A.ideal := by
  constructor
  · intro h
    rw [← A.vanishingIdeal_points]
    intro x hx
    have hx0 := slice_point_ne_zero A ℓ hℓ hℓA x hx
    exact h x ⟨hx0, ⟨x, hx, hx0, rfl⟩⟩
  · intro h
    intro v hv
    obtain ⟨hv0, x, hx, hx0, hpx⟩ := hv
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ v x hv0 hx0).1 hpx.symm
    have hxz : MvPolynomial.eval x f = 0 := by
      simpa only [MvPolynomial.aeval_eq_eval] using hx f h
    change MvPolynomial.eval v f = 0
    rw [← hc, Bridges.homogeneous_eval_smul f hf, hxz, mul_zero]
theorem sliceProjectivization_irreducible {n : ℕ} (A : AffineVariety n)
    (hA : A.IsIrreducible) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    (hℓA : ℓ - 1 ∈ A.ideal) : (sliceProjectivization A).IsIrreducible := by
  apply (sliceProjectivization A).isHomogeneous.isPrime_of_homogeneous_mem_or_mem
  · intro ht
    have hone : (1 : Poly n) ∈ (sliceProjectivization A).ideal := by rw [ht]; trivial
    exact hA.one_notMem ((sliceProjectivization_mem_iff A ℓ 1 hℓ hℓA
      (MvPolynomial.isHomogeneous_one _ _)).1 hone)
  · intro f g hf hg hfg
    obtain ⟨a, ha⟩ := hf
    obtain ⟨b, hb⟩ := hg
    have hfgA := (sliceProjectivization_mem_iff A ℓ _ hℓ hℓA (ha.mul hb)).1 hfg
    rcases hA.mem_or_mem hfgA with h | h
    · exact Or.inl ((sliceProjectivization_mem_iff A ℓ f hℓ hℓA ha).2 h)
    · exact Or.inr ((sliceProjectivization_mem_iff A ℓ g hℓ hℓA hb).2 h)
theorem linearSlice_component {n : ℕ} (V : ProjectiveVariety n) (E : Set (Poly n))
    (hE : ∀ f ∈ E, ∃ d, f.IsHomogeneous d)
    (hV : V.ideal ∈ (Ideal.span E).minimalPrimes)
    (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1) (hℓV : ℓ ∉ V.ideal) :
    (projectiveLinearSlice V ℓ).IsComponentOf (Ideal.span (E ∪ {ℓ-1})) := by
  let A := projectiveLinearSlice V ℓ
  have hprime := linearSlice_irreducible V hV.isPrime ℓ hℓ hℓV
  have hEℓ : Ideal.span (E ∪ {ℓ-1}) ≤ A.ideal := by
    apply Ideal.span_le.mpr
    intro f hf
    rcases hf with hf | hf
    · exact Ideal.le_radical (Ideal.mem_sup_left (hV.le (Ideal.subset_span hf)))
    · exact Ideal.le_radical (Ideal.mem_sup_right (Ideal.subset_span hf))
  refine ⟨⟨hprime, hEℓ⟩, ?_⟩
  intro Q hQ hQA
  let B : AffineVariety n := ⟨Q, hQ.1.isRadical⟩
  have hℓQ : ℓ - 1 ∈ B.ideal := hQ.2 (Ideal.subset_span (Or.inr rfl))
  let W := sliceProjectivization B
  have hWP : W.IsIrreducible := sliceProjectivization_irreducible B hQ.1 ℓ hℓ hℓQ
  have hEW : Ideal.span E ≤ W.ideal := by
    apply Ideal.span_le.mpr
    intro f hf
    obtain ⟨d, hd⟩ := hE f hf
    apply (sliceProjectivization_mem_iff B ℓ f hℓ hℓQ hd).2
    exact hQ.2 (Ideal.subset_span (Or.inl hf))
  have hWV : W.ideal ≤ V.ideal := by
    intro f hf
    rw [MvPolynomial.mem_iff_homogeneousComponent_mem V.isHomogeneous]
    intro d
    have hdfW := MvPolynomial.homogeneousComponent_mem_of_mem W.isHomogeneous hf d
    have hdfQ := (sliceProjectivization_mem_iff B ℓ _ hℓ hℓQ
      (MvPolynomial.homogeneousComponent_isHomogeneous d f)).1 hdfW
    exact (homogeneous_mem_linearSlice_iff V hV.isPrime ℓ _ hℓ hℓV
      (MvPolynomial.homogeneousComponent_isHomogeneous d f)).1 (hQA hdfQ)
  have hVW : V.ideal ≤ W.ideal := hV.2 ⟨hWP, hEW⟩ hWV
  intro f hf
  have hpadV := (chartHomogenize_mem_iff V hV.isPrime ℓ f hℓ hℓV le_rfl).1 hf
  have hpadQ := (sliceProjectivization_mem_iff B ℓ _ hℓ hℓQ
    (chartHomogenize_homogeneous ℓ f hℓ)).1 (hVW hpadV)
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  rw [← chartHomogenize_mod ℓ f le_rfl Q hℓQ]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hpadQ
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.JacobianCenterSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open OAI.BoundaryOnly.FormalObstruction.FormalCorrection
instance jacobianOriginScalarAlgebra (β : Type) :
    Algebra ℂ (AffineEtaleChart.base (K := ℂ) (α := β)).S :=
  inferInstanceAs (Algebra ℂ (MvPolynomial β ℂ))
def jacobianCenteredEquiv {n : ℕ} {α ι : Type} (x : Point n)
    (e : α ⊕ ι ≃ Fin n) : Poly n ≃ₐ[ℂ] MvPolynomial (α ⊕ ι) ℂ :=
  (OAI.PiExponent.WeightedBezout.translationEquiv x).trans
    (MvPolynomial.renameEquiv ℂ e.symm)
theorem jacobianCenteredEquiv_constant {n : ℕ} {α ι : Type} (x : Point n)
    (e : α ⊕ ι ≃ Fin n) (p : Poly n) :
    (jacobianCenteredEquiv x e p).coeff 0 = MvPolynomial.eval x p := by
  change MvPolynomial.constantCoeff
    (MvPolynomial.rename e.symm (OAI.PiExponent.WeightedBezout.translationEquiv x p)) = _
  rw [MvPolynomial.constantCoeff_rename, ← MvPolynomial.eval_zero,
    separator_translation_eval, add_zero]
theorem jacobian_translation_pderiv {n : ℕ} (x : Point n) (p : Poly n) (j : Fin n) :
    MvPolynomial.pderiv j (OAI.PiExponent.WeightedBezout.translationEquiv x p) =
      OAI.PiExponent.WeightedBezout.translationEquiv x (MvPolynomial.pderiv j p) := by
  have hX (a : Fin n) : OAI.PiExponent.WeightedBezout.translationEquiv x
      (MvPolynomial.X a) = MvPolynomial.C (x a) + MvPolynomial.X a := by
    simp only [OAI.PiExponent.WeightedBezout.translationEquiv,
      AlgEquiv.ofAlgHom_apply, OAI.PiExponent.WeightedBezout.translation,
      MvPolynomial.aeval_X]
  have hC (a : ℂ) : OAI.PiExponent.WeightedBezout.translationEquiv x
      (MvPolynomial.C a) = MvPolynomial.C a :=
    (OAI.PiExponent.WeightedBezout.translationEquiv x).commutes a
  induction p using MvPolynomial.induction_on with
  | C a => simp only [hC, MvPolynomial.pderiv_C, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p a hp =>
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, hX,
        MvPolynomial.pderiv_C, MvPolynomial.pderiv_X, zero_add,
        Pi.single_apply, apply_ite, map_one, map_zero]
theorem jacobianCenteredEquiv_linear {n : ℕ} {α ι : Type} (x : Point n)
    (e : α ⊕ ι ≃ Fin n) (p : Poly n) (j : α ⊕ ι) :
    (jacobianCenteredEquiv x e p).coeff (Finsupp.single j 1) =
      MvPolynomial.eval x (MvPolynomial.pderiv (e j) p) := by
  have hcoeff : (MvPolynomial.pderiv j (jacobianCenteredEquiv x e p)).coeff 0 =
      (jacobianCenteredEquiv x e p).coeff (Finsupp.single j 1) := by
    simp only [MvPolynomial.coeff_pderiv, zero_add, Finsupp.zero_apply,
      Nat.cast_zero, mul_one]
  rw [← hcoeff]
  have hder : MvPolynomial.pderiv j (jacobianCenteredEquiv x e p) =
      jacobianCenteredEquiv x e (MvPolynomial.pderiv (e j) p) := by
    have hr := MvPolynomial.pderiv_rename e.symm.injective (e j)
      (OAI.PiExponent.WeightedBezout.translationEquiv x p)
    have hr' : MvPolynomial.pderiv j (MvPolynomial.rename e.symm
        (OAI.PiExponent.WeightedBezout.translationEquiv x p)) =
        MvPolynomial.rename e.symm (MvPolynomial.pderiv (e j)
          (OAI.PiExponent.WeightedBezout.translationEquiv x p)) := by
      simpa only [e.symm_apply_apply] using hr
    exact hr'.trans (congrArg (MvPolynomial.rename e.symm)
      (jacobian_translation_pderiv x p (e j)))
  rw [hder, jacobianCenteredEquiv_constant]
theorem jacobianCenteredEquiv_point {n : ℕ} {α ι : Type}
    (x : Point n) (e : α ⊕ ι ≃ Fin n) :
    pointIdeal x = ((AffineEtaleChart.base (K := ℂ) (α := α ⊕ ι)).point).comap
      (jacobianCenteredEquiv x e).toRingHom := by
  ext p
  change p ∈ pointIdeal x ↔ (jacobianCenteredEquiv x e p).coeff 0 = 0
  rw [jacobianCenteredEquiv_constant]
  simp only [pointIdeal, MvPolynomial.mem_vanishingIdeal_singleton_iff,
    MvPolynomial.aeval_eq_eval]
def jacobianCenteredLocalEquiv {n : ℕ} {α ι : Type} [Fintype α] [Fintype ι]
    (x : Point n) (e : α ⊕ ι ≃ Fin n) :
    PointLocalRing x ≃ₐ[ℂ] (AffineEtaleChart.base (K := ℂ) (α := α ⊕ ι)).LocalRing :=
  Localization.localAlgEquiv (pointIdeal x)
    (AffineEtaleChart.base (K := ℂ) (α := α ⊕ ι)).point
    (jacobianCenteredEquiv x e) (jacobianCenteredEquiv_point x e)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.JacobianLocalizedSpanSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open OAI.BoundaryOnly.FormalObstruction.FormalCorrection
theorem jacobianCenteredLocalEquiv_span {n q : ℕ} {α ι : Type}
    [Fintype α] [Fintype ι] (x : Point n) (e : α ⊕ ι ≃ Fin n)
    (f : Fin q → Poly n) :
    (localizedIdeal (Ideal.span (Set.range f)) x).map
      (jacobianCenteredLocalEquiv x e).toRingHom =
      (Ideal.span (Set.range (fun i => jacobianCenteredEquiv x e (f i)))).map
        (algebraMap (MvPolynomial (α ⊕ ι) ℂ)
          (AffineEtaleChart.base (K := ℂ) (α := α ⊕ ι)).LocalRing) := by
  rw [localizedIdeal, Ideal.map_map, Ideal.map_span, ← Set.range_comp,
    Ideal.map_span, ← Set.range_comp]
  apply congrArg (fun g : Fin q → (AffineEtaleChart.base (K := ℂ) (α := α ⊕ ι)).LocalRing =>
    Ideal.span (Set.range g))
  funext i
  exact Localization.localRingHom_to_map (pointIdeal x)
    (AffineEtaleChart.base (K := ℂ) (α := α ⊕ ι)).point
    (jacobianCenteredEquiv x e).toRingHom (jacobianCenteredEquiv_point x e) (f i)
def jacobianCoordinateEquiv {n q : ℕ} (cols : Fin q ↪ Fin n) :
    (↥((Set.range cols)ᶜ : Set (Fin n)) ⊕ Fin q) ≃ Fin n :=
  ((Equiv.sumComm _ _).trans
    (Equiv.sumCongr (Equiv.ofInjective cols cols.injective) (Equiv.refl _))).trans
      (Equiv.Set.sumCompl (Set.range cols))
@[simp] theorem jacobianCoordinateEquiv_inr {n q : ℕ} (cols : Fin q ↪ Fin n) (i : Fin q) :
    jacobianCoordinateEquiv cols (Sum.inr i) = cols i := rfl
theorem localizedJacobianSpan_isPrime {n q : ℕ} (x : Point n)
    (f : Fin q → Poly n) (cols : Fin q ↪ Fin n)
    (hzero : ∀ i, MvPolynomial.eval x (f i) = 0)
    (hdet : Matrix.det (fun i j => MvPolynomial.eval x
      (MvPolynomial.pderiv (cols j) (f i))) ≠ 0) :
    (localizedIdeal (Ideal.span (Set.range f)) x).IsPrime := by
  let α := ↥((Set.range cols)ᶜ : Set (Fin n))
  let e : α ⊕ Fin q ≃ Fin n := jacobianCoordinateEquiv cols
  let F : Fin q → MvPolynomial (α ⊕ Fin q) ℂ :=
    fun i => jacobianCenteredEquiv x e (f i)
  have hF : ∀ i, (F i).coeff 0 = 0 := by
    intro i
    exact (jacobianCenteredEquiv_constant x e (f i)).trans (hzero i)
  have hJ : internalJacobian F = fun i j => MvPolynomial.eval x
      (MvPolynomial.pderiv (cols j) (f i)) := by
    ext i j
    exact jacobianCenteredEquiv_linear x e (f i) (Sum.inr j)
  have hunit : IsUnit (internalJacobian F).det := by
    rw [hJ]
    exact isUnit_iff_ne_zero.mpr hdet
  let I := localizedIdeal (Ideal.span (Set.range f)) x
  let φ := (jacobianCenteredLocalEquiv x e).toRingHom
  have : (I.map φ).IsPrime := by
    rw [jacobianCenteredLocalEquiv_span x e f]
    apply localCenteredPolynomial_ideal_isPrime F hF
    convert hunit using 1
    congr 1
  have hprime := Ideal.comap_isPrime φ (I.map φ)
  rw [Ideal.comap_map_of_bijective φ (jacobianCenteredLocalEquiv x e).bijective] at hprime
  exact hprime
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.FormalOriginLengthSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical TensorProduct
open IsLocalRing
open OAI.BoundaryOnly.FormalObstruction.FormalCorrection
variable {K β : Type} [Field K] [Fintype β]
theorem length_eq_field_of_residue_equiv (R : Type*) [CommRing R]
    [IsLocalRing R] [Algebra K R] (e : ResidueField R ≃ₐ[K] K)
    (M : Type*) [AddCommGroup M] [Module K M] [Module R M]
    [IsScalarTower K R M] : Module.length R M = Module.length K M := by
  have hres : Function.Surjective (algebraMap K (ResidueField R)) := by
    intro a
    refine ⟨e a, e.injective ?_⟩
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using e.commutes (e a)
  have hres' : Function.Surjective (algebraMap (ResidueField K) (ResidueField R)) := by
    intro a
    obtain ⟨c, hc⟩ := hres a
    refine ⟨residue K c, ?_⟩
    change algebraMap (ResidueField K) (ResidueField R)
      (algebraMap K (ResidueField K) c) = a
    rw [← IsScalarTower.algebraMap_apply, hc]
  have hfactor : Module.length (ResidueField K) (ResidueField R) = 1 := by
    rw [Module.length_eq_of_surjective hres', Module.length_eq_one]
  have hh := IsLocalRing.length_restrictScalars K R M
  rw [hfactor, mul_one] at hh
  exact hh.symm
def formalSeriesResidueEquiv : ResidueField (MvPowerSeries β K) ≃ₐ[K] K := by
  let f : MvPowerSeries β K →ₐ[K] K :=
    ⟨MvPowerSeries.constantCoeff, fun c => MvPowerSeries.constantCoeff_C c⟩
  have hker : maximalIdeal (MvPowerSeries β K) = RingHom.ker f.toRingHom := by
    rw [OAI.Lech.PowerSeries.maximalIdeal_eq_variables,
      OAI.Lech.PowerSeries.variables_eq_ker_constantCoeff]
  exact (Ideal.quotientEquivAlgOfEq K hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := f)
      (fun c => ⟨MvPowerSeries.C c, MvPowerSeries.constantCoeff_C c⟩))
theorem formalSeries_length_eq_field_length
    (M : Type*) [AddCommGroup M] [Module K M] [Module (MvPowerSeries β K) M]
    [IsScalarTower K (MvPowerSeries β K) M] :
    Module.length (MvPowerSeries β K) M = Module.length K M :=
  length_eq_field_of_residue_equiv _ formalSeriesResidueEquiv M
theorem formalOrigin_point_eq_vars :
    (AffineEtaleChart.base (K := K) (α := β)).point = MvPolynomial.idealOfVars β K := by
  change RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial β K →+* K) = _
  ext p
  change p.coeff 0 = 0 ↔ p ∈ MvPolynomial.idealOfVars β K
  rw [← pow_one (MvPolynomial.idealOfVars β K), MvPolynomial.mem_pow_idealOfVars_iff']
  constructor
  · intro hp d hd
    have he : d = 0 := (Finsupp.degree_eq_zero_iff d).mp (by omega)
    subst d
    exact hp
  · intro hp
    exact hp 0 (by simp)
theorem formalOrigin_localExpansion_maximalIdeal :
    (maximalIdeal (AffineEtaleChart.base (K := K) (α := β)).LocalRing).map
      (AffineEtaleChart.base (K := K) (α := β)).localExpansion.toRingHom =
      maximalIdeal (MvPowerSeries β K) := by
  let E : AffineEtaleChart K β := .base
  have hc : E.localExpansion.toRingHom.comp (algebraMap E.S E.LocalRing) =
      (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial β K →+* MvPowerSeries β K) := by
    apply RingHom.ext
    intro p
    exact E.localExpansion_map p
  calc
    _ = (E.point.map (algebraMap E.S E.LocalRing)).map E.localExpansion.toRingHom := by
      rw [IsLocalization.AtPrime.map_eq_maximalIdeal E.point E.LocalRing]
    _ = E.point.map MvPolynomial.coeToMvPowerSeries.ringHom := by
      rw [Ideal.map_map, hc]
      rfl
    _ = (MvPolynomial.idealOfVars β K).map MvPolynomial.coeToMvPowerSeries.ringHom :=
      congrArg (Ideal.map MvPolynomial.coeToMvPowerSeries.ringHom) formalOrigin_point_eq_vars
    _ = maximalIdeal (MvPowerSeries β K) := by
      rw [MvPolynomial.idealOfVars, Ideal.map_span, ← Set.range_comp,
        OAI.Lech.PowerSeries.maximalIdeal_eq_variables]
      simp only [Function.comp_def, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
        MvPolynomial.coe_X]
theorem formalOrigin_quotient_length
    (I : Ideal (AffineEtaleChart.base (K := K) (α := β)).LocalRing) :
    Module.length (AffineEtaleChart.base (K := K) (α := β)).LocalRing
      ((AffineEtaleChart.base (K := K) (α := β)).LocalRing ⧸ I) =
    Module.length K (MvPowerSeries β K ⧸ I.map
      (AffineEtaleChart.base (K := K) (α := β)).localExpansion.toRingHom) := by
  let E : AffineEtaleChart K β := .base
  let S := MvPowerSeries β K
  letI : Module.FaithfullyFlat E.LocalRing S := E.localFaithfullyFlat
  have hm : (maximalIdeal E.LocalRing).map (algebraMap E.LocalRing S) =
      maximalIdeal S := formalOrigin_localExpansion_maximalIdeal
  have hsimple : IsSimpleModule S (S ⧸ maximalIdeal S) :=
    isSimpleModule_iff_quot_maximal.mpr
      ⟨maximalIdeal S, inferInstance, ⟨LinearEquiv.refl S _⟩⟩
  have he := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I).toLinearEquiv.length_eq
  rw [IsLocalRing.length_baseChange E.LocalRing S (E.LocalRing ⧸ I), hm,
    Module.length_eq_one (R := S) (M := S ⧸ maximalIdeal S), mul_one] at he
  exact he.symm.trans (formalSeries_length_eq_field_length _)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.FormalJacobianLengthSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
open IsLocalRing
open OAI.BoundaryOnly.FormalObstruction.FormalCorrection
theorem algEquiv_quotient_field_length {K R S : Type*} [Field K]
    [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (e : R ≃ₐ[K] S) (I : Ideal R) (J : Ideal S) (h : I.map e.toRingHom = J) :
    Module.length K (R ⧸ I) = Module.length K (S ⧸ J) :=
  (Ideal.quotientEquivAlg I J e h.symm).toLinearEquiv.length_eq
theorem formalQuotient_power_field_length {K β α : Type}
    [Field K] [Fintype β] [Fintype α]
    (I : Ideal (MvPowerSeries β K)) [I.IsPrime]
    (e : (MvPowerSeries β K ⧸ I) ≃ₐ[K] MvPowerSeries α K) (r : ℕ) :
    Module.length K (MvPowerSeries β K ⧸ I ⊔ maximalIdeal (MvPowerSeries β K)^r) =
      Module.length K (MvPowerSeries α K ⧸ maximalIdeal (MvPowerSeries α K)^r) := by
  let S := MvPowerSeries β K
  let Q := S ⧸ I
  letI : IsLocalRing Q := IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  have hm : (maximalIdeal S ^ r).map (Ideal.Quotient.mk I) = maximalIdeal Q ^ r := by
    rw [Ideal.map_pow, map_maximalIdeal_of_surjective (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective]
  have he : (maximalIdeal Q ^ r).map e.toRingHom =
      maximalIdeal (MvPowerSeries α K)^r := by
    rw [Ideal.map_pow]
    exact congrArg (fun J => J^r)
      (map_maximalIdeal_of_surjective (R := Q) e.toRingHom e.surjective)
  let e₀ := DoubleQuot.quotQuotEquivQuotSupₐ K I (maximalIdeal S^r)
  have h₀ := e₀.toLinearEquiv.length_eq
  change Module.length K (Q ⧸ (maximalIdeal S^r).map (Ideal.Quotient.mk I)) = _ at h₀
  rw [hm] at h₀
  let e₁ := Ideal.quotientEquivAlg (maximalIdeal Q^r)
    (maximalIdeal (MvPowerSeries α K)^r) e he.symm
  exact h₀.symm.trans e₁.toLinearEquiv.length_eq
def formalOriginResidueEquiv (β : Type) [Fintype β] :
    ResidueField (AffineEtaleChart.base (K := ℂ) (α := β)).LocalRing ≃ₐ[ℂ] ℂ := by
  let E : AffineEtaleChart ℂ β := .base
  let f : MvPolynomial β ℂ →ₐ[ℂ] ℂ :=
    ⟨MvPolynomial.constantCoeff, fun c => MvPolynomial.constantCoeff_C β c⟩
  have hp : E.point = RingHom.ker f.toRingHom := rfl
  have hsurj : Function.Surjective f :=
    fun c => ⟨MvPolynomial.C c, MvPolynomial.constantCoeff_C β c⟩
  letI : E.point.IsMaximal := by
    rw [hp]
    exact RingHom.ker_isMaximal_of_surjective f.toRingHom hsurj
  let e₀ : (E.S ⧸ E.point) ≃ₐ[ℂ] ℂ :=
    Ideal.quotientKerAlgEquivOfSurjective (f := f) hsurj
  let e := (IsLocalization.AtPrime.equivQuotMaximalIdealPow E.point E.LocalRing 1).restrictScalars ℂ
  let e₁ : (E.S ⧸ E.point) ≃ₐ[ℂ] ResidueField E.LocalRing :=
    ((Ideal.quotientEquivAlgOfEq ℂ (pow_one E.point).symm).trans e).trans
      (Ideal.quotientEquivAlgOfEq ℂ (pow_one (maximalIdeal E.LocalRing)))
  exact e₁.symm.trans e₀
theorem formalOrigin_length_eq_complex_length (β : Type) [Fintype β]
    (M : Type*) [AddCommGroup M] [Module ℂ M]
    [Module (AffineEtaleChart.base (K := ℂ) (α := β)).LocalRing M]
    [IsScalarTower ℂ (AffineEtaleChart.base (K := ℂ) (α := β)).LocalRing M] :
    Module.length (AffineEtaleChart.base (K := ℂ) (α := β)).LocalRing M =
      Module.length ℂ M :=
  length_eq_field_of_residue_equiv _ (formalOriginResidueEquiv β) M
theorem formalOrigin_system_power_length {α ι : Type} [Fintype α] [Fintype ι]
    (F : ι → MvPolynomial (α ⊕ ι) ℂ) (hF : ∀ i, (F i).coeff 0 = 0)
    (hdet : IsUnit (internalJacobian F).det) (r : ℕ) :
    Module.length ℂ ((AffineEtaleChart.base (K := ℂ) (α := α ⊕ ι)).LocalRing ⧸
      (Ideal.span (Set.range F)).map (algebraMap (MvPolynomial (α ⊕ ι) ℂ)
        (AffineEtaleChart.base (K := ℂ) (α := α ⊕ ι)).LocalRing) ⊔
      maximalIdeal (AffineEtaleChart.base (K := ℂ) (α := α ⊕ ι)).LocalRing^r) =
    Module.length ℂ (MvPowerSeries α ℂ ⧸ maximalIdeal (MvPowerSeries α ℂ)^r) := by
  let E : AffineEtaleChart ℂ (α ⊕ ι) := .base
  let I := (Ideal.span (Set.range F)).map (algebraMap (MvPolynomial (α ⊕ ι) ℂ) E.LocalRing)
  let J : Ideal (MvPowerSeries (α ⊕ ι) ℂ) :=
    Ideal.span (Set.range (fun i => (F i).toMvPowerSeries))
  letI : J.IsPrime := formalPolynomial_ideal_isPrime F hF hdet
  obtain ⟨e⟩ := formalPolynomial_quotient_exists F hF hdet
  rw [← formalOrigin_length_eq_complex_length (α ⊕ ι), formalOrigin_quotient_length,
    Ideal.map_sup, Ideal.map_pow, formalOrigin_localExpansion_maximalIdeal,
    formalOrigin_localized_span_map F]
  exact formalQuotient_power_field_length J e r
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.PlaneLengthSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
theorem length_cut_domain_bound (R : Type*) [CommRing R] (I J : Ideal R) (f : R)
    (hkill : ∀ a ∈ J, f*a ∈ I) :
    Module.length R (R ⧸ I) ≤
      Module.length R (R ⧸ J) + Module.length R (R ⧸ I ⊔ Ideal.span {f}) := by
  let mulf : R →ₗ[R] R ⧸ I := I.mkQ.comp (LinearMap.mulLeft R f)
  let L : (R ⧸ J) →ₗ[R] R ⧸ I := J.liftQ mulf (by
    intro a ha
    change I.mkQ (f*a) = 0
    change Ideal.Quotient.mk I (f*a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hkill a ha))
  let hI : I ≤ I ⊔ Ideal.span {f} := le_sup_left
  let π : (R ⧸ I) →ₗ[R] (R ⧸ I ⊔ Ideal.span {f}) := Submodule.factor hI
  have hL (a : R) : L (J.mkQ a) = I.mkQ (f*a) := rfl
  have hπ (a : R) : π (I.mkQ a) = (I ⊔ Ideal.span {f}).mkQ a := rfl
  have hex : Function.Exact L π := by
    intro x
    obtain ⟨a, rfl⟩ := I.mkQ_surjective x
    rw [hπ]
    change Ideal.Quotient.mk (I ⊔ Ideal.span {f}) a = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro ha
      obtain ⟨b, hb, v, hv, heq⟩ := Submodule.mem_sup.mp ha
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hv
      refine ⟨J.mkQ c, ?_⟩
      rw [hL]
      apply (Submodule.Quotient.eq _).mpr
      rw [← heq, hc]
      convert I.neg_mem hb using 1 <;> ring
    · rintro ⟨y, hy⟩
      obtain ⟨b, rfl⟩ := J.mkQ_surjective y
      rw [hL] at hy
      have hmem : f*b-a ∈ I := (Submodule.Quotient.eq _).mp hy
      have hfb : f*b ∈ I ⊔ Ideal.span {f} :=
        (show Ideal.span {f} ≤ I ⊔ Ideal.span {f} from le_sup_right)
          (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
      have hdiff : f*b-a ∈ I ⊔ Ideal.span {f} :=
        (show I ≤ I ⊔ Ideal.span {f} from le_sup_left) hmem
      simpa only [sub_sub_cancel] using (I ⊔ Ideal.span {f}).sub_mem hfb hdiff
  exact curve_length_le_add_of_exact L π (Submodule.factor_surjective hI) hex
theorem length_two_order_cut_bound (R : Type*) [CommRing R] (m : Ideal R)
    (f g : R) (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hf : f ∈ m^r) (hg : g ∈ m^s) :
    Module.length R (R ⧸ m^(r+s-1)) ≤
      Module.length R (R ⧸ m^(s-1)) + Module.length R (R ⧸ m^(r-1)) +
        Module.length R (R ⧸ Ideal.span {f,g}) := by
  let t := r+s-1
  have hfkill : ∀ a ∈ m^(s-1), f*a ∈ m^t := by
    intro a ha
    have hh := Ideal.mul_mem_mul hf ha
    rwa [← pow_add, show r+(s-1) = t by dsimp [t]; omega] at hh
  have hgkill : ∀ a ∈ m^(r-1), g*a ∈ m^t ⊔ Ideal.span {f} := by
    intro a ha
    apply (show m^t ≤ m^t ⊔ Ideal.span {f} from le_sup_left)
    have hh := Ideal.mul_mem_mul hg ha
    rwa [← pow_add, show s+(r-1) = t by dsimp [t]; omega] at hh
  have h₁ := length_cut_domain_bound R (m^t) (m^(s-1)) f hfkill
  have h₂ := length_cut_domain_bound R (m^t ⊔ Ideal.span {f}) (m^(r-1)) g hgkill
  have hlast : Module.length R (R ⧸ (m^t ⊔ Ideal.span {f}) ⊔ Ideal.span {g}) ≤
      Module.length R (R ⧸ Ideal.span {f,g}) := by
    apply Module.length_le_of_surjective
      (Submodule.factor (show Ideal.span {f,g} ≤ (m^t ⊔ Ideal.span {f}) ⊔ Ideal.span {g} from
        Ideal.span_le.mpr (by
          intro a ha
          rcases Set.mem_insert_iff.mp ha with h | h
          · subst a
            apply (show m^t ⊔ Ideal.span {f} ≤ (m^t ⊔ Ideal.span {f}) ⊔ Ideal.span {g} from le_sup_left)
            exact (show Ideal.span {f} ≤ m^t ⊔ Ideal.span {f} from le_sup_right) (Ideal.subset_span rfl)
          · rw [Set.mem_singleton_iff] at h
            subst a
            exact (show Ideal.span {g} ≤ (m^t ⊔ Ideal.span {f}) ⊔ Ideal.span {g} from le_sup_right)
              (Ideal.subset_span rfl))))
    exact Submodule.factor_surjective _
  calc
    _ ≤ Module.length R (R ⧸ m^(s-1)) +
        (Module.length R (R ⧸ m^(r-1)) +
          Module.length R (R ⧸ (m^t ⊔ Ideal.span {f}) ⊔ Ideal.span {g})) :=
      h₁.trans (add_le_add le_rfl h₂)
    _ ≤ _ := by simpa only [add_assoc] using add_le_add le_rfl (add_le_add le_rfl hlast)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.HypersurfaceLengthSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
theorem length_cut_domain_exact (K R : Type*) [Field K] [CommRing R] [Algebra K R]
    (I J : Ideal R) (f : R) (hdetect : ∀ a, f*a ∈ I ↔ a ∈ J) :
    Module.length K (R ⧸ I) =
      Module.length K (R ⧸ J) + Module.length K (R ⧸ I ⊔ Ideal.span {f}) := by
  let mulf : R →ₗ[R] R ⧸ I := I.mkQ.comp (LinearMap.mulLeft R f)
  let L : (R ⧸ J) →ₗ[R] R ⧸ I := J.liftQ mulf (by
    intro a ha
    change Ideal.Quotient.mk I (f*a) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((hdetect a).mpr ha))
  let hI : I ≤ I ⊔ Ideal.span {f} := le_sup_left
  let π : (R ⧸ I) →ₗ[R] (R ⧸ I ⊔ Ideal.span {f}) := Submodule.factor hI
  have hL (a : R) : L (J.mkQ a) = I.mkQ (f*a) := rfl
  have hπ (a : R) : π (I.mkQ a) = (I ⊔ Ideal.span {f}).mkQ a := rfl
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm _ bot_le
    intro x hx
    obtain ⟨a, rfl⟩ := J.mkQ_surjective x
    rw [LinearMap.mem_ker, hL] at hx
    change Ideal.Quotient.mk I (f*a) = 0 at hx
    have ha := (hdetect a).mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)
    change J.mkQ a ∈ (⊥ : Submodule R (R ⧸ J))
    simpa only [Submodule.mem_bot, Submodule.mkQ_apply, Ideal.Quotient.mk_eq_mk] using
      (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
  have hex : Function.Exact L π := by
    intro x
    obtain ⟨a, rfl⟩ := I.mkQ_surjective x
    rw [hπ]
    change Ideal.Quotient.mk (I ⊔ Ideal.span {f}) a = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    constructor
    · intro ha
      obtain ⟨b, hb, v, hv, heq⟩ := Submodule.mem_sup.mp ha
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hv
      refine ⟨J.mkQ c, ?_⟩
      rw [hL]
      apply (Submodule.Quotient.eq _).mpr
      rw [← heq, hc]
      convert I.neg_mem hb using 1 <;> ring
    · rintro ⟨y, hy⟩
      obtain ⟨b, rfl⟩ := J.mkQ_surjective y
      rw [hL] at hy
      have hmem : f*b-a ∈ I := (Submodule.Quotient.eq _).mp hy
      have hfb : f*b ∈ I ⊔ Ideal.span {f} :=
        (show Ideal.span {f} ≤ I ⊔ Ideal.span {f} from le_sup_right)
          (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
      have hdiff : f*b-a ∈ I ⊔ Ideal.span {f} :=
        (show I ≤ I ⊔ Ideal.span {f} from le_sup_left) hmem
      simpa only [sub_sub_cancel] using (I ⊔ Ideal.span {f}).sub_mem hfb hdiff
  exact Module.length_eq_add_of_exact (L.restrictScalars K) (π.restrictScalars K)
    hinj (Submodule.factor_surjective hI) hex
theorem hypersurface_origin_jet_length {n : ℕ} (f : Poly n) (s : ℕ)
    (hs : (f : MvPowerSeries (Fin n) ℂ).order = (s : ℕ∞)) (t : ℕ) (hst : s ≤ t) :
    Module.finrank ℂ
      (Poly n ⧸ MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1) ⊔ Ideal.span {f}) =
      (t+n).choose n - (t-s+n).choose n := by
  let I := MvPolynomial.idealOfVars (Fin n) ℂ ^ (t+1)
  let J := MvPolynomial.idealOfVars (Fin n) ℂ ^ (t-s+1)
  have hsub : I ≤ I ⊔ Ideal.span {f} := le_sup_left
  letI : Module.Finite ℂ (Poly n ⧸ I ⊔ Ideal.span {f}) :=
    Module.Finite.of_surjective ((Submodule.factor hsub).restrictScalars ℂ)
      (Submodule.factor_surjective hsub)
  have he := length_cut_domain_exact ℂ (Poly n) I J f (by
    intro a
    have h := vars_power_mul_detect f s hs (t+1) (by omega) a
    simpa only [show t+1-s = t-s+1 by omega] using h)
  rw [Module.length_eq_finrank, Module.length_eq_finrank, Module.length_eq_finrank] at he
  have hn : Module.finrank ℂ (Poly n ⧸ I) = Module.finrank ℂ (Poly n ⧸ J) +
      Module.finrank ℂ (Poly n ⧸ I ⊔ Ideal.span {f}) := by exact_mod_cast he
  dsimp [I, J] at hn
  rw [point_jet_quotient_finrank, point_jet_quotient_finrank] at hn
  omega
set_option maxHeartbeats 800000 in
instance point_jet_cut_quotient_finite {n : ℕ} (t : ℕ) (f : Poly n) :
    Module.Finite ℂ (Poly n ⧸ MvPolynomial.idealOfVars (Fin n) ℂ ^ t ⊔ Ideal.span {f}) := by
  let h : MvPolynomial.idealOfVars (Fin n) ℂ ^ t ≤
      MvPolynomial.idealOfVars (Fin n) ℂ ^ t ⊔ Ideal.span {f} := le_sup_left
  exact Module.Finite.of_surjective ((Submodule.factor h).restrictScalars ℂ)
    (Submodule.factor_surjective h)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.HypersurfaceLocalizationSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
open IsLocalRing
set_option maxHeartbeats 800000 in
def pointTruncationCutEquiv {n : ℕ} (p : Point n) (t : ℕ) (f : Poly n) :
    (Poly n ⧸ pointIdeal p^t ⊔ Ideal.span {f}) ≃ₐ[ℂ]
      (PointLocalRing p ⧸ maximalIdeal (PointLocalRing p)^t ⊔
        Ideal.span {algebraMap (Poly n) (PointLocalRing p) f}) := by
  let I := pointIdeal p^t
  let J := maximalIdeal (PointLocalRing p)^t
  let e : (Poly n ⧸ I) ≃ₐ[ℂ] (PointLocalRing p ⧸ J) :=
    (IsLocalization.AtPrime.equivQuotMaximalIdealPow (pointIdeal p) (PointLocalRing p) t).restrictScalars ℂ
  letI : CommRing (PointLocalRing p ⧸ J) :=
    { __ := (inferInstance : Ring (PointLocalRing p ⧸ J))
      mul_comm := fun a b => mul_comm a b }
  let a := Ideal.Quotient.mk I f
  let b := Ideal.Quotient.mk J (algebraMap (Poly n) (PointLocalRing p) f)
  have hab : e a = b := rfl
  let e₁ : ((Poly n ⧸ I) ⧸ Ideal.span {a}) ≃ₐ[ℂ]
      (Poly n ⧸ I ⊔ Ideal.span {f}) := by
    have hm : (Ideal.span {f}).map (Ideal.Quotient.mkₐ ℂ I) = Ideal.span {a} := by
      change (Ideal.span {f}).map (Ideal.Quotient.mk I) = _
      rw [Ideal.map_span, Set.image_singleton]
    exact (Ideal.quotientEquivAlgOfEq ℂ hm.symm).trans
      (DoubleQuot.quotQuotEquivQuotSupₐ ℂ I (Ideal.span {f}))
  let e₂ : ((PointLocalRing p ⧸ J) ⧸ Ideal.span {b}) ≃ₐ[ℂ]
      (PointLocalRing p ⧸ J ⊔ Ideal.span {algebraMap (Poly n) (PointLocalRing p) f}) := by
    have hm : (Ideal.span {algebraMap (Poly n) (PointLocalRing p) f}).map
        (Ideal.Quotient.mkₐ ℂ J) = Ideal.span {b} := by
      change (Ideal.span {algebraMap (Poly n) (PointLocalRing p) f}).map
        (Ideal.Quotient.mk J) = _
      rw [Ideal.map_span, Set.image_singleton]
    exact (Ideal.quotientEquivAlgOfEq ℂ hm.symm).trans
      (DoubleQuot.quotQuotEquivQuotSupₐ ℂ J
        (Ideal.span {algebraMap (Poly n) (PointLocalRing p) f}))
  let e₃ : ((Poly n ⧸ I) ⧸ Ideal.span {a}) ≃ₐ[ℂ]
      ((PointLocalRing p ⧸ J) ⧸ Ideal.span {b}) :=
    Ideal.quotientEquivAlg (Ideal.span {a}) (Ideal.span {b}) e (by
      change Ideal.span {b} = (Ideal.span {a}).map e.toRingHom
      rw [Ideal.map_span, Set.image_singleton]
      change Ideal.span {b} = Ideal.span {e a}
      rw [hab])
  exact e₁.symm.trans (e₃.trans e₂)
set_option maxHeartbeats 800000 in
def pointTranslatedCutEquiv {n : ℕ} (p : Point n) (t : ℕ) (f : Poly n) :
    (Poly n ⧸ pointIdeal p^t ⊔ Ideal.span {f}) ≃ₐ[ℂ]
      (Poly n ⧸ MvPolynomial.idealOfVars (Fin n) ℂ ^ t ⊔
        Ideal.span {OAI.PiExponent.WeightedBezout.translationEquiv p f}) := by
  let e := OAI.PiExponent.WeightedBezout.translationEquiv p
  have hp : (pointIdeal p).map e.toRingHom = MvPolynomial.idealOfVars (Fin n) ℂ := by
    have hh := separator_translation_pointIdeal p
    change (pointIdeal p).map e.toRingHom = pointIdeal (0 : Point n) at hh
    exact hh.trans (pointIdeal_origin_eq_vars n)
  exact Ideal.quotientEquivAlg _ _ e (by
    change MvPolynomial.idealOfVars (Fin n) ℂ ^ t ⊔ Ideal.span {e f} =
      (pointIdeal p^t ⊔ Ideal.span {f}).map e.toRingHom
    rw [Ideal.map_sup, Ideal.map_pow e.toRingHom (pointIdeal p) t, hp,
      Ideal.map_span, Set.image_singleton]
    rfl)
set_option maxHeartbeats 800000 in
theorem hypersurface_local_jet_length {n : ℕ} (V : AffineVariety n) (f : Poly n)
    (hV : V.ideal = Ideal.span {f}) (p : Point n) (s : ℕ)
    (hs : ((OAI.PiExponent.WeightedBezout.translationEquiv p f : Poly n) :
      MvPowerSeries (Fin n) ℂ).order = (s : ℕ∞)) (t : ℕ) (hst : s ≤ t) :
    V.localHilbert p t = ((t+n).choose n - (t-s+n).choose n : ℕ) := by
  let e := pointTruncationCutEquiv p (t+1) f
  let e₀ := pointTranslatedCutEquiv p (t+1) f
  letI : Module.Finite ℂ (Poly n ⧸ pointIdeal p^(t+1) ⊔ Ideal.span {f}) :=
    e₀.toLinearEquiv.symm.finiteDimensional
  letI : Module.Finite ℂ
      (PointLocalRing p ⧸ maximalIdeal (PointLocalRing p)^(t+1) ⊔
        Ideal.span {algebraMap (Poly n) (PointLocalRing p) f}) :=
    e.toLinearEquiv.finiteDimensional
  unfold AffineVariety.localHilbert localLengthAt localizedIdeal
  rw [hV, Ideal.map_sup, Ideal.map_span, Set.image_singleton,
    Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal, sup_comm,
    point_local_length_eq_complex_length p, Module.length_eq_finrank,
    ← e.toLinearEquiv.finrank_eq, e₀.toLinearEquiv.finrank_eq,
    hypersurface_origin_jet_length _ s hs t hst]
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.HypersurfacePolynomialSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical BigOperators
open OAI.PiExponentJets.W32
theorem choose_difference_sum (n s t : ℕ) (hn : 0 < n) (hst : s ≤ t) :
    (t+n).choose n - (t-s+n).choose n =
      ∑ j ∈ Finset.range s, (t-j+(n-1)).choose (n-1) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have ih' := ih (by omega)
    rw [Finset.sum_range_succ, ← ih']
    have hstep := Nat.choose_succ_left (t-(s+1)+n) n hn
    have harg : t-(s+1)+n+1 = t-s+n := by omega
    have harg' : t-(s+1)+n = t-s+(n-1) := by omega
    rw [harg] at hstep
    rw [harg'] at hstep
    have hle : (t-s+n).choose n ≤ (t+n).choose n := Nat.choose_le_choose n (by omega)
    rw [harg']
    omega
def hypersurfaceJetPolynomial (n s : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range s, Polynomial.taylor (-(j : ℚ)) (polynomialGrowth (n-1))
theorem hypersurfaceJetPolynomial_degree_le (n s : ℕ) :
    (hypersurfaceJetPolynomial n s).natDegree ≤ n-1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  simpa using (polynomialGrowth_natDegree (n-1)).le
theorem hypersurfaceJetPolynomial_coeff (n s : ℕ) :
    (hypersurfaceJetPolynomial n s).coeff (n-1) = (s : ℚ) * ((n-1).factorial : ℚ)⁻¹ := by
  unfold hypersurfaceJetPolynomial
  rw [Polynomial.finsetSum_coeff]
  have hc (j : ℕ) :
      (Polynomial.taylor (-(j : ℚ)) (polynomialGrowth (n-1))).coeff (n-1) =
        ((n-1).factorial : ℚ)⁻¹ := by
    rw [OAI.QuarticPowerFree.coeff_taylor_high _ _ _ (polynomialGrowth_natDegree (n-1)).le]
    simpa only [Polynomial.leadingCoeff, polynomialGrowth_natDegree] using
      polynomialGrowth_leadingCoeff (n-1)
  simp_rw [hc]
  simp
theorem hypersurfaceJetPolynomial_eval (n s t : ℕ) (hn : 0 < n) (hst : s ≤ t) :
    (hypersurfaceJetPolynomial n s).eval (t : ℚ) =
      (((t+n).choose n - (t-s+n).choose n : ℕ) : ℚ) := by
  rw [choose_difference_sum n s t hn hst, Nat.cast_sum]
  unfold hypersurfaceJetPolynomial
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjt : j ≤ t := by have := Finset.mem_range.mp hj; omega
  rw [Polynomial.taylor_eval]
  have hcast : (t : ℚ) + -(j : ℚ) = ((t-j : ℕ) : ℚ) := by
    rw [Nat.cast_sub hjt]
    ring
  rw [hcast, polynomialGrowth_eval]
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.MultiplicityIntegralitySupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
theorem factorial_leadingCoeff_integral (P : Polynomial ℚ) (N : ℕ)
    (hP : ∀ t ≥ N, ∃ a : ℤ, P.eval (t : ℚ) = (a : ℚ)) :
    ∃ a : ℤ, P.leadingCoeff * (P.natDegree.factorial : ℚ) = (a : ℚ) := by
  suffices hall : ∀ d : ℕ, ∀ (Q : Polynomial ℚ) (M : ℕ), Q.natDegree = d →
      (∀ t ≥ M, ∃ a : ℤ, Q.eval (t : ℚ) = (a : ℚ)) →
      ∃ a : ℤ, Q.leadingCoeff * (Q.natDegree.factorial : ℚ) = (a : ℚ) by
    exact hall P.natDegree P N rfl hP
  intro d
  induction d with
  | zero =>
    intro Q M hdegree hvalues
    obtain ⟨a, ha⟩ := hvalues M le_rfl
    refine ⟨a, ?_⟩
    have hconstant := Polynomial.eq_C_of_natDegree_eq_zero hdegree
    rw [hconstant, Polynomial.eval_C] at ha
    simpa only [Polynomial.leadingCoeff, hdegree, Nat.factorial_zero,
      Nat.cast_one, mul_one] using ha
  | succ d ih =>
    intro Q M hdegree hvalues
    let D := Q - Polynomial.taylor (-1) Q
    have hDdegree : D.natDegree = d :=
      (OAI.PiExponentJets.W27.backward_difference_degree_and_leading
        Q d hdegree 1 one_ne_zero).1
    have hDvalues : ∀ t ≥ M+1, ∃ a : ℤ, D.eval (t : ℚ) = (a : ℚ) := by
      intro t ht
      obtain ⟨a, ha⟩ := hvalues t (by omega)
      obtain ⟨b, hb⟩ := hvalues (t-1) (by omega)
      refine ⟨a-b, ?_⟩
      have hcast : ((t-1 : ℕ) : ℚ) = (t : ℚ)-1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ t)]
        simp
      simp only [D, Polynomial.eval_sub, Polynomial.taylor_eval]
      rw [show (t : ℚ) + (-1) = ((t-1 : ℕ) : ℚ) by rw [hcast]; ring, ha, hb]
      simp
    obtain ⟨a, ha⟩ := ih D (M+1) hDdegree hDvalues
    refine ⟨a, ?_⟩
    have hmult := OAI.PiExponentJets.W27.backward_difference_multiplicity
      Q d hdegree 1 one_ne_zero
    have hmult' : D.leadingCoeff * (D.natDegree.factorial : ℚ) =
        Q.leadingCoeff * (Q.natDegree.factorial : ℚ) := by
      simpa only [D, one_mul] using hmult
    exact hmult'.symm.trans ha
theorem multiplicity_eq_nat {n : ℕ} (V : AffineVariety n) (p : Point n)
    (hp : p ∈ V.points) : ∃ a : ℕ, V.multiplicity p = (a : ℚ) := by
  obtain ⟨N, hN⟩ := (V.localHilbert_eventually_polynomial p).choose_spec.2
  have hvalues : ∀ t ≥ N, ∃ a : ℤ,
      (V.localHilbertPolynomial p).eval (t : ℚ) = (a : ℚ) := by
    intro t ht
    obtain ⟨a, _, ha⟩ := hN t ht
    refine ⟨(a : ℤ), ?_⟩
    simpa only [AffineVariety.localHilbertPolynomial, Int.cast_natCast] using ha
  obtain ⟨a, ha⟩ := factorial_leadingCoeff_integral (V.localHilbertPolynomial p) N hvalues
  have hmult : V.multiplicity p = (a : ℚ) := by
    simpa only [AffineVariety.multiplicity, AffineVariety.localDimension,
      Polynomial.leadingCoeff, mul_comm] using ha
  have ha_nonneg : 0 ≤ a := by
    have hpos := (V.multiplicity_pos p hp).le
    rw [hmult] at hpos
    exact_mod_cast hpos
  refine ⟨a.toNat, ?_⟩
  rw [hmult, ← Int.cast_natCast, Int.toNat_of_nonneg ha_nonneg]
end
end DistinctDistances.TrackA
end

-- DistinctDistances.Bridges.Homogenization
noncomputable section
namespace DistinctDistances.Bridges
open scoped BigOperators Classical
noncomputable section
 def homogenizedExponent {n : ℕ} (D : ℕ) (s : Fin n →₀ ℕ) : Fin (n+1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Fin.cons (D-s.degree) s)
 theorem homogenizedExponent_degree {n : ℕ} (D : ℕ) (s : Fin n →₀ ℕ)
    (hD : s.degree ≤ D) : (homogenizedExponent D s).degree = D := by
  have he : (homogenizedExponent D s).degree = D-s.degree+s.degree := by
    simp [Finsupp.degree_eq_sum, homogenizedExponent, Fin.sum_univ_succ]
  exact he.trans (Nat.sub_add_cancel hD)
 def homogenize {n : ℕ} (f : Poly n) : Poly (n+1) :=
  ∑ s ∈ f.support, MvPolynomial.monomial (homogenizedExponent f.totalDegree s) (f.coeff s)
 theorem homogenize_homogeneous {n : ℕ} (f : Poly n) :
    (homogenize f).IsHomogeneous f.totalDegree := by
  apply MvPolynomial.IsHomogeneous.sum
  intro s hs
  apply MvPolynomial.isHomogeneous_monomial
  exact homogenizedExponent_degree f.totalDegree s (MvPolynomial.le_totalDegree hs)
 theorem eval_homogenize_cons {n : ℕ} (f : Poly n) (x : Point n) :
    MvPolynomial.eval (Fin.cons 1 x) (homogenize f) = MvPolynomial.eval x f := by
  rw [MvPolynomial.eval_eq' _ f]
  simp only [homogenize, map_sum, MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro s hs
  congr 1
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_succ]
  simp [homogenizedExponent]
 theorem eval_chartPullback_zero {n : ℕ} (f : Poly (n+1)) (x : Point n) :
    MvPolynomial.eval x (chartPullback 0 f) = MvPolynomial.eval (Fin.cons 1 x) f := by
  change MvPolynomial.aeval x (chartPullback 0 f) = MvPolynomial.aeval (Fin.cons 1 x) f
  rw [chartPullback, MvPolynomial.comp_aeval_apply]
  apply congrArg (fun g : Point (n+1) => MvPolynomial.aeval g f)
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp
 theorem chartPullback_homogenize {n : ℕ} (f : Poly n) :
    chartPullback 0 (homogenize f) = f := by
  apply MvPolynomial.funext
  intro x
  rw [eval_chartPullback_zero, eval_homogenize_cons]
end
end DistinctDistances.Bridges
end
