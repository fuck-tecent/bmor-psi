import Mathlib
import Conjectures.Erdos.P1083.Part039
import Conjectures.Erdos.P1083.Part040
import Conjectures.Erdos.P1083.Part043
import Conjectures.Erdos.P1083.Part045

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackA.LocalJacobianAssemblySupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical Topology
def directionalJetIdeal {n : ℕ} (x v : Point n) : Ideal (Poly n) :=
  { add_mem' hf hg := by
      constructor
      · rw [map_add, hf.1, hg.1, add_zero]
      · rw [map_add, hf.2, hg.2, add_zero]
    carrier := {f | MvPolynomial.eval x f = 0 ∧ derivativeEvaluation x v f = 0}
    zero_mem' := by constructor <;> exact map_zero _
    smul_mem' a f hf := by
      constructor
      · simpa only [smul_eq_mul, map_mul, hf.1, mul_zero]
      · rw [smul_eq_mul, derivativeEvaluation_apply, differential_mul_apply,
          hf.1, ← derivativeEvaluation_apply, hf.2, mul_zero, zero_mul, add_zero] }
theorem tangentSpace_eq_kernel_of_localized_span {n q : ℕ} (V : AffineVariety n)
    (x : Point n) (hx : x ∈ V.points) (f : Fin q → Poly n)
    (hf : ∀ i, f i ∈ V.ideal)
    (hlocal : localizedIdeal V.ideal x = localizedIdeal (Ideal.span (Set.range f)) x) :
    V.tangentSpace x = LinearMap.ker
      (Matrix.mulVecLin (fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (f i)))) := by
  ext v
  have hmatrix : v ∈ LinearMap.ker
      (Matrix.mulVecLin (fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (f i)))) ↔
      ∀ i, derivativeEvaluation x v (f i) = 0 := by
    rw [LinearMap.mem_ker]
    change (fun i => ∑ j, MvPolynomial.eval x (MvPolynomial.pderiv j (f i)) * v j) = 0 ↔ _
    simp only [funext_iff, Pi.zero_apply, derivativeEvaluation_apply, differential,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      MvPolynomial.aeval_eq_eval, smul_eq_mul]
  rw [hmatrix]
  constructor
  · intro hv i
    change v ∈ ⨅ f : V.ideal, LinearMap.ker (differential f.val x) at hv
    rw [Submodule.mem_iInf] at hv
    exact derivativeEvaluation_apply x v (f i) |>.trans (LinearMap.mem_ker.mp (hv ⟨f i, hf i⟩))
  · intro hv
    have hspan : Ideal.span (Set.range f) ≤ directionalJetIdeal x v := by
      apply Ideal.span_le.mpr
      rintro p ⟨i, rfl⟩
      exact ⟨by simpa only [MvPolynomial.aeval_eq_eval] using hx (f i) (hf i), hv i⟩
    change v ∈ ⨅ p : V.ideal, LinearMap.ker (differential p.val x)
    rw [Submodule.mem_iInf]
    intro p
    rw [LinearMap.mem_ker, ← derivativeEvaluation_apply]
    obtain ⟨g, hg, hgp⟩ := localizedIdeal_membership_denominator
      (Ideal.span (Set.range f)) x p.val (by
        rw [← hlocal]
        exact Ideal.mem_map_of_mem _ p.property)
    have hjet := hspan hgp
    have hpzero : MvPolynomial.eval x p.val = 0 := by
      simpa only [MvPolynomial.aeval_eq_eval] using hx p.val p.property
    have hd : derivativeEvaluation x v (g*p.val) = 0 := hjet.2
    rw [derivativeEvaluation_apply, differential_mul_apply, hpzero, zero_mul, add_zero,
      ← derivativeEvaluation_apply] at hd
    exact (mul_eq_zero.mp hd).resolve_left hg
theorem tangentSpace_finrank_of_localized_span {n k : ℕ} (hk : k ≤ n)
    (V : AffineVariety n) (x : Point n) (hx : x ∈ V.points)
    (f : Fin (n-k) → Poly n) (cols : Fin (n-k) ↪ Fin n)
    (hf : ∀ i, f i ∈ V.ideal)
    (hdet : Matrix.det (fun i j => MvPolynomial.eval x (MvPolynomial.pderiv (cols j) (f i))) ≠ 0)
    (hlocal : localizedIdeal V.ideal x = localizedIdeal (Ideal.span (Set.range f)) x) :
    Module.finrank ℂ (V.tangentSpace x) = k := by
  let A : Matrix (Fin (n-k)) (Fin n) ℂ :=
    fun i j => MvPolynomial.eval x (MvPolynomial.pderiv j (f i))
  have hlower : n-k ≤ A.rank := by
    have h := Matrix.rank_submatrix_le A id cols
    have hminor : (A.submatrix id cols).rank = n-k := by
      simpa only [Fintype.card_fin] using
        (Matrix.rank_of_det_ne_zero (A := A.submatrix id cols) hdet)
    omega
  have hupper : A.rank ≤ n-k := by simpa using Matrix.rank_le_card_height A
  have hnullity := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  change A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) =
    Module.finrank ℂ (Point n) at hnullity
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hnullity
  have hkern : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = k := by omega
  rwa [← tangentSpace_eq_kernel_of_localized_span V x hx f hf hlocal] at hkern
theorem affineVariety_eventually_not_mem {n : ℕ} (V : AffineVariety n)
    (x : Point n) (hx : x ∉ V.points) : ∀ᶠ y : Point n in nhds x, y ∉ V.points := by
  have hnot : ¬ ∀ f ∈ V.ideal, MvPolynomial.eval x f = 0 := by
    simpa only [AffineVariety.points, MvPolynomial.mem_zeroLocus_iff,
      MvPolynomial.aeval_eq_eval] using hx
  push Not at hnot
  obtain ⟨f, hf, hfx⟩ := hnot
  have hnear : ∀ᶠ y : Point n in nhds x, MvPolynomial.eval y f ≠ 0 :=
    (isOpen_ne.preimage (MvPolynomial.continuous_eval f)).mem_nhds hfx
  filter_upwards [hnear] with y hy
  intro hyV
  exact hy (by simpa only [MvPolynomial.aeval_eq_eval] using hyV f hf)
theorem pure_family_jacobian_germ_of_local_criterion {n : ℕ}
    (hcriterion : ∀ (k : ℕ), k ≤ n → ∀ (V : AffineVariety n), V.IsIrreducible →
      V.dimension = k → ∀ (x : Point n), x ∈ V.points →
      ∀ (f : Fin (n-k) → Poly n) (cols : Fin (n-k) ↪ Fin n),
        (∀ i, f i ∈ V.ideal) →
        Matrix.det (fun i j => MvPolynomial.eval x (MvPolynomial.pderiv (cols j) (f i))) ≠ 0 →
        localizedIdeal V.ideal x = localizedIdeal (Ideal.span (Set.range f)) x)
    (F : AffineFamily.Family n) (k : ℕ) (hk : k ≤ n)
    (hF : AffineFamily.IsPure F k) (E : List (Poly n))
    (hE : ∀ f ∈ E, f ∈ (AffineFamily.locus F).ideal)
    (x : Point n) (hx : x ∈ (AffineFamily.locus F).points)
    (hm : ∃ m ∈ jacobianMinors E (n-k), MvPolynomial.eval x m ≠ 0) :
    SameGermAt (equationLocus E) (AffineFamily.locus F) x ∧
      (equationLocus E).IsSmoothAt x ∧ (equationLocus E).localDimension x = k ∧
      ∀ V ∈ F, ∀ W ∈ F, x ∈ V → x ∈ W → V = W := by
  obtain ⟨m, ⟨rows, cols, rfl⟩, hdet⟩ := hm
  let f : Fin (n-k) → Poly n := fun i => E.get (rows i)
  have hdet' : Matrix.det (fun i j => MvPolynomial.eval x (MvPolynomial.pderiv (cols j) (f i))) ≠ 0 := by
    exact ((MvPolynomial.eval x).map_det ((jacobian E).submatrix rows cols)).symm ▸ hdet
  have hf (V : AffineVariety n) (hV : V ∈ F) (i : Fin (n-k)) : f i ∈ V.ideal :=
    affineFamily_locus_ideal_le F V hV (hE _ (List.get_mem E (rows i)))
  have hlocal (V : AffineVariety n) (hV : V ∈ F) (hxV : x ∈ V.points) :
      localizedIdeal V.ideal x = localizedIdeal (Ideal.span (Set.range f)) x :=
    hcriterion k hk V (hF V hV).1 (hF V hV).2 x hxV f cols (hf V hV) hdet'
  have hxF : ∃ V ∈ F, x ∈ V.points := by
    rw [AffineFamily.points_locus] at hx
    obtain ⟨V, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hV, hxV⟩ := Set.mem_iUnion.mp hx
    exact ⟨V, hV, hxV⟩
  obtain ⟨V, hV, hxV⟩ := hxF
  have hJE : Ideal.span (Set.range f) ≤ (equationLocus E).ideal := by
    apply Ideal.span_le.mpr
    rintro p ⟨i, rfl⟩
    exact Ideal.le_radical (Ideal.subset_span (List.get_mem E (rows i)))
  have hEV : (equationLocus E).ideal ≤ V.ideal := by
    calc
      _ ≤ V.ideal.radical := Ideal.radical_mono (Ideal.span_le.mpr
        (fun p hp => affineFamily_locus_ideal_le F V hV (hE p hp)))
      _ = V.ideal := V.isRadical.radical
  have hlocEV : localizedIdeal (equationLocus E).ideal x = localizedIdeal V.ideal x := by
    apply le_antisymm (Ideal.map_mono hEV)
    change localizedIdeal V.ideal x ≤ localizedIdeal (equationLocus E).ideal x
    rw [hlocal V hV hxV]
    exact Ideal.map_mono hJE
  have hxE : x ∈ (equationLocus E).points := by
    change x ∈ (AffineVariety.ofIdeal (Ideal.span {f | f ∈ E})).points
    rw [AffineVariety.points_ofIdeal, MvPolynomial.zeroLocus_span]
    intro p hp
    exact hx p (hE p hp)
  have hdimV : V.localDimension x = k :=
    (AffineVariety.localDimension_eq_dimension V x (hF V hV).1 hxV).trans (hF V hV).2
  have hdimE : (equationLocus E).localDimension x = k :=
    (localDimension_eq_of_localizedIdeal_eq (equationLocus E) V x hlocEV).trans hdimV
  have htangent : Module.finrank ℂ ((equationLocus E).tangentSpace x) = k := by
    rw [tangentSpace_eq_of_localizedIdeal_eq (equationLocus E) V x hxE hxV hlocEV]
    exact tangentSpace_finrank_of_localized_span hk V x hxV f cols (hf V hV) hdet'
      (hlocal V hV hxV)
  have hfamily : SameGermAt V (AffineFamily.locus F) x := by
    have hmem : ∀ W : F, ∀ᶠ y : Point n in nhds x, y ∈ W.val.points → y ∈ V.points := by
      intro W
      by_cases hxW : x ∈ W.val.points
      · have hlocWV : localizedIdeal W.val.ideal x = localizedIdeal V.ideal x :=
          (hlocal W.val W.property hxW).trans (hlocal V hV hxV).symm
        exact (sameGermAt_of_localizedIdeal_eq W.val V x hlocWV).mono (fun y h => h.mp)
      · exact (affineVariety_eventually_not_mem W.val x hxW).mono (fun y h hy => (h hy).elim)
    filter_upwards [Filter.eventually_all.mpr hmem] with y hy
    constructor
    · intro hyV
      change y ∈ (AffineFamily.locus F).points
      rw [AffineFamily.points_locus]
      exact Set.mem_iUnion.mpr ⟨V, Set.mem_iUnion.mpr ⟨hV, hyV⟩⟩
    · intro hyF
      change y ∈ (AffineFamily.locus F).points at hyF
      rw [AffineFamily.points_locus] at hyF
      obtain ⟨W, hyF⟩ := Set.mem_iUnion.mp hyF
      obtain ⟨hW, hyW⟩ := Set.mem_iUnion.mp hyF
      exact hy ⟨W, hW⟩ hyW
  refine ⟨?_, ⟨hxE, htangent.trans hdimE.symm⟩, hdimE, ?_⟩
  · filter_upwards [sameGermAt_of_localizedIdeal_eq (equationLocus E) V x hlocEV, hfamily]
      with y hEV hVF
    exact hEV.trans hVF
  · intro W hW U hU hxW hxU
    exact affineVariety_eq_of_localizedIdeal_eq W U (hF W hW).1 (hF U hU).1 x hxW hxU
      ((hlocal W hW hxW).trans (hlocal U hU hxU).symm)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.Requests
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical TensorProduct
theorem request_finite_affine_normalization_etale_rank_fibers {n k : ℕ}
    (V : AffineVariety n) (hV : V.IsIrreducible) (hd : V.dimension = k)
    (ψ : LinearProjection n k) (hf : (affineNormalizationMap V ψ).Finite) :
    ∃ g : Poly k, g ≠ 0 ∧ ∀ y : Point k, MvPolynomial.aeval y g ≠ 0 →
      Algebra.Etale ℂ (Poly n ⧸ affineFiberIdeal V (⟨ψ, 0⟩ : AffineProjection n k) y) ∧
      Module.finrank ℂ (Poly n ⧸ affineFiberIdeal V (⟨ψ, 0⟩ : AffineProjection n k) y) =
        affineNormalizationRank V ψ := by
  obtain ⟨g, hg, he⟩ := affineNormalization_etale_base_open V hV hd ψ hf
  refine ⟨g, hg, ?_⟩
  intro y hgy
  letI := (affineNormalizationMap V ψ).toRingHom.toAlgebra
  letI : Module (Poly k) (Poly n ⧸ V.ideal) :=
    (affineNormalizationMap V ψ).toRingHom.toAlgebra.toModule
  letI : SMul (Poly k) (Poly n ⧸ V.ideal) :=
    (affineNormalizationMap V ψ).toRingHom.toAlgebra.toSMul
  letI := (MvPolynomial.aeval (R := ℂ) y).toRingHom.toAlgebra
  letI : Module (Poly k) ℂ := (MvPolynomial.aeval (R := ℂ) y).toRingHom.toAlgebra.toModule
  letI : SMul (Poly k) ℂ := (MvPolynomial.aeval (R := ℂ) y).toRingHom.toAlgebra.toSMul
  haveI : Module.Finite (Poly k) (Poly n ⧸ V.ideal) := hf
  obtain ⟨hetale, hrank⟩ := etale_base_open_field_fiber (Poly k)
    (Poly n ⧸ V.ideal) ℂ g hg he hgy
  letI := hetale
  let e : (ℂ ⊗[Poly k] (Poly n ⧸ V.ideal)) ≃ₐ[ℂ]
      (Poly n ⧸ affineFiberIdeal V (⟨ψ, 0⟩ : AffineProjection n k) y) :=
    affineFiberTensorEquiv V ψ y
  refine ⟨Algebra.Etale.of_equiv (R := ℂ)
    (A := ℂ ⊗[Poly k] (Poly n ⧸ V.ideal)) e, ?_⟩
  change Module.finrank ℂ _ = Module.finrank (Poly k) (Poly n ⧸ V.ideal)
  exact e.toLinearEquiv.finrank_eq.symm.trans hrank
theorem request_finite_affine_normalization_rank_fibers {n k : ℕ}
    (V : AffineVariety n) (hV : V.IsIrreducible) (hd : V.dimension = k)
    (ψ : LinearProjection n k) (hf : (affineNormalizationMap V ψ).Finite) :
    (⟨ψ, 0⟩ : AffineProjection n k).GenericallyFiniteOfDegree V
      (affineNormalizationRank V ψ) := by
  obtain ⟨g, hg, hfiber⟩ := request_finite_affine_normalization_etale_rank_fibers V hV hd ψ hf
  have hfinite := (affineNormalizationMap_finite_iff V ψ).mp hf
  refine ⟨affineNormalizationRank_pos_of_finite V hV hd ψ hf, g, ?_, ?_⟩
  · rw [finite_affine_projection_image_ideal_bot V hV hd _ hfinite]
    exact hg
  · intro y hy hgy
    obtain ⟨hetale, hrank⟩ := hfiber y hgy
    letI := hetale
    obtain ⟨hpoints, hcard⟩ := affineFiber_count_of_etale V
      (⟨ψ, 0⟩ : AffineProjection n k) y
    exact ⟨hpoints, hcard.trans hrank⟩
theorem request_positive_infinity_normalization_rank_fibers {n k : ℕ}
    (V : AffineVariety n) (hV : V.IsIrreducible) (hd : V.dimension = k) (hk : 0 < k)
    (ψ : LinearProjection n k)
    (hfinite : (MvPolynomial.aeval (R := ℂ) (fun i =>
      Ideal.Quotient.mk ((projectiveClosure V).ideal ⊔ Ideal.span {MvPolynomial.X 0})
        (MvPolynomial.rename Fin.succ (linearCoordinate ψ i)))).Finite) :
    (⟨ψ, 0⟩ : AffineProjection n k).GenericallyFiniteOfDegree V
      (coneNormalizationRank V ψ) := by
  have hcone := coneNormalizationMap_finite V ψ hfinite
  rw [normalization_cone_rank_eq_affine_rank V ψ hcone]
  exact request_finite_affine_normalization_rank_fibers V hV hd ψ
    (affineNormalizationMap_finite_of_cone V ψ hcone)
theorem request_infinity_projection_generic_degree {n k : ℕ}
    (V : AffineVariety n) (hV : V.IsIrreducible) (hd : V.dimension = k)
    (ψ : LinearProjection n k) (hψ : Function.Surjective ψ)
    (hfinite : (MvPolynomial.aeval (R := ℂ) (fun i =>
      Ideal.Quotient.mk ((projectiveClosure V).ideal ⊔ Ideal.span {MvPolynomial.X 0})
        (MvPolynomial.rename Fin.succ (linearCoordinate ψ i)))).Finite) :
    ∃ r : ℕ, (r : ℚ) = V.degree ∧
      (⟨ψ, 0⟩ : AffineProjection n k).GenericallyFiniteOfDegree V r := by
  cases k with
  | zero => exact zeroDim_linear_projection_generic_degree V hV hd ψ
  | succ k =>
    exact ⟨coneNormalizationRank V ψ, infinity_normalization_rank_eq_degree V hV hd ψ hfinite,
      request_positive_infinity_normalization_rank_fibers V hV hd (Nat.succ_pos k) ψ hfinite⟩
structure ComponentGenericFiber {n k : ℕ} (F : AffineFamily.Family n)
    (φ : AffineProjection n k) where
  Ω : Type
  [fieldInst : Field Ω]
  [algebraInst : Algebra ℂ Ω]
  [closedInst : IsAlgClosed Ω]
  t : Fin k → Ω
  independent : AlgebraicIndependent ℂ t
  r : ℕ
  points : Fin r → FieldPoint n Ω
  points_injective : Function.Injective points
  ev : (Poly n ⧸ (AffineFamily.locus F).ideal) →ₐ[ℂ] (Fin r → Ω)
  ev_coordinates : ∀ (f : Poly n) (i : Fin r),
    ev (Ideal.Quotient.mk (AffineFamily.locus F).ideal f) i =
      MvPolynomial.eval₂ (algebraMap ℂ Ω) (points i) f
  ev_base : ∀ j : Fin k,
    ev (Ideal.Quotient.mk (AffineFamily.locus F).ideal
      (φ.pullback (MvPolynomial.X j))) = fun _ => t j
  count_degree : (r : ℚ) = AffineFamily.degree F
section
variable {n k : ℕ} {F : AffineFamily.Family n} {φ : AffineProjection n k} (G : ComponentGenericFiber F φ)
instance fiberField : Field G.Ω := G.fieldInst
instance fiberAlgebra : Algebra ℂ G.Ω := G.algebraInst
instance fiberClosed : IsAlgClosed G.Ω := G.closedInst
end
def ComponentGenericFiber.equations {n k : ℕ} {F : AffineFamily.Family n}
    {φ : AffineProjection n k} (G : ComponentGenericFiber F φ) (E : Set (Poly n)) :
    Set (FieldPoly n G.Ω) :=
  (MvPolynomial.map (algebraMap ℂ G.Ω) '' E) ∪
    Set.range (fun j : Fin k =>
      MvPolynomial.map (algebraMap ℂ G.Ω) (φ.pullback (MvPolynomial.X j)) -
        MvPolynomial.C (G.t j))
theorem componentGenericFiber_with_components {n k : ℕ} (F : AffineFamily.Family n)
    (hF : AffineFamily.IsPure F k) (φ : AffineProjection n k)
    (hnorm : ∀ V ∈ F, FiniteAffineProjection φ V ∧ ∃ r : ℕ,
      (r : ℚ) = V.degree ∧ φ.GenericallyFiniteOfDegree V r) :
    ∃ G : ComponentGenericFiber F φ, ∀ j : Fin G.r,
      ∃ V ∈ F, G.points j ∈ affineFiberOver V φ G.t := by
  obtain ⟨S, hS, hcard⟩ := affineFamily_genericFiber_finset F hF φ hnorm
    (GenericBaseField k) (genericBasePoint k) (genericBasePoint_independent k)
  let e : Fin S.card ≃ S := (Finset.equivFinOfCardEq rfl).symm
  let points : Fin S.card → FieldPoint n (GenericBaseField k) := fun j => (e j).val
  have hp (j : Fin S.card) : ∃ V ∈ F, points j ∈ affineFiberOver V φ (genericBasePoint k) :=
    (hS _).mp (e j).property
  let G : ComponentGenericFiber F φ :=
    { Ω := GenericBaseField k
      fieldInst := inferInstance
      algebraInst := inferInstance
      closedInst := inferInstance
      t := genericBasePoint k
      independent := genericBasePoint_independent k
      r := S.card
      points := points
      points_injective := Subtype.val_injective.comp e.injective
      ev := affineFamilyFiberEvaluation F φ _ (genericBasePoint k) points hp
      ev_coordinates := affineFamilyFiberEvaluation_coordinates F φ _ (genericBasePoint k) points hp
      ev_base := affineFamilyFiberEvaluation_base F φ _ (genericBasePoint k) points hp
      count_degree := hcard }
  exact ⟨G, hp⟩
theorem request_component_generic_fiber {n k : ℕ} (F : AffineFamily.Family n)
    (hF : AffineFamily.IsPure F k) (φ : AffineProjection n k)
    (hnorm : Function.Surjective φ.linear ∧
      ∀ V ∈ F, FiniteAffineProjection φ V ∧ ∃ r : ℕ,
        (r : ℚ) = V.degree ∧ φ.GenericallyFiniteOfDegree V r)
    (E : Set (Poly n))
    (hcomponents : ∀ V ∈ F, V.IsComponentOf (Ideal.span E)) :
    ∃ G : ComponentGenericFiber F φ, ∀ i : Fin G.r,
      pointIdealOver (G.points i) ∈ (Ideal.span (G.equations E)).minimalPrimes := by
  obtain ⟨G, hG⟩ := componentGenericFiber_with_components F hF φ hnorm.2
  refine ⟨G, ?_⟩
  intro j
  obtain ⟨V, hV, hx⟩ := hG j
  exact affineFiberOver_minimalPrime V φ (hnorm.2 V hV).1 E
    (hcomponents V hV) G.Ω G.t G.independent ⟨G.points j, hx⟩
theorem request_plane_curve_equation (C : ProjectiveVariety 3)
    (hC : C.IsPure 1) (hne : C.points.Nonempty) :
    ∃ f : Poly 3, f ≠ 0 ∧ f.IsHomogeneous f.totalDegree ∧ C.ideal = Ideal.span {f} :=
  mACone_plane_curve_equation C hC hne
theorem request_irreducible_local_jacobian_ideal {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (V : AffineVariety n) (hV : V.IsIrreducible) (hdim : V.dimension = k)
    (x : Point n) (hx : x ∈ V.points)
    (f : Fin (n-k) → Poly n) (cols : Fin (n-k) ↪ Fin n)
    (hf : ∀ i, f i ∈ V.ideal)
    (hdet : Matrix.det (fun i j => MvPolynomial.eval x
      (MvPolynomial.pderiv (cols j) (f i))) ≠ 0) :
    localizedIdeal V.ideal x = localizedIdeal (Ideal.span (Set.range f)) x := by
  classical
  have hzero : ∀ i, MvPolynomial.eval x (f i) = 0 := by
    intro i
    simpa only [MvPolynomial.aeval_eq_eval] using hx (f i) (hf i)
  let Q := jacobianContractedIdeal x f
  letI : Q.IsPrime := jacobianContractedIdeal_isPrime x f cols hzero hdet
  letI : V.ideal.IsPrime := hV
  have hspan : Ideal.span (Set.range f) ≤ V.ideal := Ideal.span_le.mpr (by
    rintro _ ⟨i, rfl⟩
    exact hf i)
  have hle : Q ≤ V.ideal := by
    have h := Ideal.comap_mono (f := algebraMap (Poly n) (PointLocalRing x))
      (Ideal.map_mono (f := algebraMap (Poly n) (PointLocalRing x)) hspan)
    change Q ≤ (localizedIdeal V.ideal x).comap (algebraMap (Poly n) (PointLocalRing x)) at h
    rwa [localizedPrime_contraction V.ideal hV x hx] at h
  have hQdim : OAI.QuarticPowerFree.affineDimension Q = k :=
    jacobianContractedVariety_dimension hk x f cols hzero hdet
  have hQV : Q = V.ideal :=
    AffineFamily.prime_same_dimension_eq_of_le Q V.ideal hle hQdim hdim
  rw [← hQV]
  exact jacobianContractedIdeal_localized x f
theorem request_pure_family_jacobian_germ {n : ℕ} (F : AffineFamily.Family n)
    (k : ℕ) (hk : k ≤ n) (hF : AffineFamily.IsPure F k) (E : List (Poly n))
    (hE : ∀ f ∈ E, f ∈ (AffineFamily.locus F).ideal)
    (x : Point n) (hx : x ∈ (AffineFamily.locus F).points)
    (hm : ∃ m ∈ jacobianMinors E (n-k), MvPolynomial.eval x m ≠ 0) :
    SameGermAt (equationLocus E) (AffineFamily.locus F) x ∧
      (equationLocus E).IsSmoothAt x ∧ (equationLocus E).localDimension x = k ∧
      ∀ V ∈ F, ∀ W ∈ F, x ∈ V → x ∈ W → V = W := by
  exact pure_family_jacobian_germ_of_local_criterion
    request_irreducible_local_jacobian_ideal F k hk hF E hE x hx hm
theorem request_component_generic_fiber_lists {n k : ℕ}
    (F : AffineFamily.Family n) (hF : AffineFamily.IsPure F k)
    (φ : AffineProjection n k)
    (hnorm : Function.Surjective φ.linear ∧
      ∀ V ∈ F, FiniteAffineProjection φ V ∧ ∃ r : ℕ,
        (r : ℚ) = V.degree ∧ φ.GenericallyFiniteOfDegree V r)
    (s : ℕ) (lists : Fin s → AffineFamily.Family n)
    (hunion : ∀ V, V ∈ F ↔ ∃ i, V ∈ lists i)
    (E : Fin s → Set (Poly n))
    (hcomponents : ∀ i, ∀ V ∈ lists i, V.IsComponentOf (Ideal.span (E i))) :
    ∃ (G : ComponentGenericFiber F φ) (indices : Fin s → Finset (Fin G.r)),
      (∀ j : Fin G.r, ∃ i, j ∈ indices i) ∧
      ∀ i, ∀ j ∈ indices i,
        pointIdealOver (G.points j) ∈ (Ideal.span (G.equations (E i))).minimalPrimes := by
  obtain ⟨G, hG⟩ := componentGenericFiber_with_components F hF φ hnorm.2
  let indices (i : Fin s) : Finset (Fin G.r) := Finset.univ.filter
    (fun j => ∃ V ∈ lists i, G.points j ∈ affineFiberOver V φ G.t)
  refine ⟨G, indices, ?_, ?_⟩
  · intro j
    obtain ⟨V, hV, hx⟩ := hG j
    obtain ⟨i, hi⟩ := (hunion V).mp hV
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ j, V, hi, hx⟩⟩
  · intro i j hj
    obtain ⟨V, hV, hx⟩ := (Finset.mem_filter.mp hj).2
    have hVF : V ∈ F := (hunion V).mpr ⟨i, hV⟩
    exact affineFiberOver_minimalPrime V φ (hnorm.2 V hVF).1 (E i)
      (hcomponents i V hV) G.Ω G.t G.independent ⟨G.points j, hx⟩
theorem request_regularSection_zero_bound {n : ℕ} (F : ProjectiveFamily.Family n)
    (k : ℕ) (hF : ProjectiveFamily.IsPure F k) :
    (Module.finrank ℂ (regularSectionSpace (ProjectiveFamily.locus F) 0) : ℚ) ≤
      ProjectiveFamily.degree F := by
  exact regularSection_family_zero_bound F (fun V hV => (hF V hV).1)
theorem request_regularSection_zeroDim_bound {n : ℕ} (F : ProjectiveFamily.Family n)
    (hF : ProjectiveFamily.IsPure F 0) (D : ℕ) :
    (Module.finrank ℂ (regularSectionSpace (ProjectiveFamily.locus F) D) : ℚ) ≤
      ProjectiveFamily.degree F := by
  exact regularSection_zeroDim_bound F hF D
theorem request_regularSection_zeroDim_finite {n : ℕ} (F : ProjectiveFamily.Family n)
    (hF : ProjectiveFamily.IsPure F 0) (D : ℕ) :
    Module.Finite ℂ (regularSectionSpace (ProjectiveFamily.locus F) D) := by
  exact regularSection_zeroDim_finite F hF D
theorem request_regularSection_reduced_linear_form {n : ℕ} (F : ProjectiveFamily.Family n)
    (k : ℕ) (hF : ProjectiveFamily.IsPure F (k+1)) :
    ∃ ℓ : Poly n, ℓ.IsHomogeneous 1 ∧
      (∀ V ∈ F, ℓ ∉ V.ideal) ∧ ReducedLinearCutCharts (ProjectiveFamily.locus F) ℓ := by
  exact projective_family_reduced_linear_form F (fun V hV => (hF V hV).1)
theorem request_regularSection_reduced_charts {n : ℕ} (F : ProjectiveFamily.Family n)
    (k : ℕ) (hF : ProjectiveFamily.IsPure F (k+1)) :
    ∃ (W : ProjectiveFamily.Family n) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
      (hWV : (ProjectiveFamily.locus W).Subvariety (ProjectiveFamily.locus F)),
      ProjectiveFamily.IsPure W k ∧
      (∀ V ∈ F, ℓ ∉ V.ideal) ∧
      (∀ p, p ∈ (ProjectiveFamily.locus W).points ↔
        p ∈ (ProjectiveFamily.locus F).points ∧ MvPolynomial.eval p.rep ℓ = 0) ∧
      ℓ ∈ (ProjectiveFamily.locus W).ideal ∧
      ReducedLinearCutCharts (ProjectiveFamily.locus F) ℓ := by
  obtain ⟨ℓ, hℓ, havoid, hred⟩ := request_regularSection_reduced_linear_form F k hF
  obtain ⟨W, hW, hWV, hpoints, hℓW⟩ := projective_linear_cut_family F k hF ℓ hℓ havoid
  exact ⟨W, ℓ, hℓ, hWV, hW, havoid, hpoints, hℓW, hred⟩
theorem request_regularSection_reduced_hyperplane {n : ℕ} (F : ProjectiveFamily.Family n)
    (k : ℕ) (hF : ProjectiveFamily.IsPure F (k+1)) :
    ∃ (W : ProjectiveFamily.Family n) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
      (hWV : (ProjectiveFamily.locus W).Subvariety (ProjectiveFamily.locus F)),
      ProjectiveFamily.IsPure W k ∧ ProjectiveFamily.degree W = ProjectiveFamily.degree F ∧
      (∀ V ∈ F, ℓ ∉ V.ideal) ∧
      (∀ p, p ∈ (ProjectiveFamily.locus W).points ↔
        p ∈ (ProjectiveFamily.locus F).points ∧ MvPolynomial.eval p.rep ℓ = 0) ∧
      ℓ ∈ (ProjectiveFamily.locus W).ideal ∧
      ∀ f ∈ (ProjectiveFamily.locus W).ideal, ∀ i : Fin n, ∃ r : ℕ,
        MvPolynomial.X i ^ r * f ∈ (ProjectiveFamily.locus F).ideal ⊔ Ideal.span {ℓ} := by
  obtain ⟨W, ℓ, hℓ, hWV, hW, havoid, hpoints, hℓW, hred⟩ :=
    request_regularSection_reduced_charts F k hF
  refine ⟨W, ℓ, hℓ, hWV, hW, ?_, havoid, hpoints, hℓW, ?_⟩
  · exact projective_family_cut_degree_of_reduced_charts F W k hF hW hWV ℓ hℓ havoid hpoints hℓW hred
  · exact projective_cut_power_clear_of_reduced_charts
      (ProjectiveFamily.locus F) (ProjectiveFamily.locus W) ℓ hℓ hpoints hred
theorem request_regularSection_hyperplane {n : ℕ} (F : ProjectiveFamily.Family n)
    (k : ℕ) (hF : ProjectiveFamily.IsPure F (k+1)) :
    ∃ (W : ProjectiveFamily.Family n) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
      (hWV : (ProjectiveFamily.locus W).Subvariety (ProjectiveFamily.locus F)),
      ProjectiveFamily.IsPure W k ∧ ProjectiveFamily.degree W = ProjectiveFamily.degree F ∧
      (∀ V ∈ F, ℓ ∉ V.ideal) ∧
      (∀ p, p ∈ (ProjectiveFamily.locus W).points ↔
        p ∈ (ProjectiveFamily.locus F).points ∧ MvPolynomial.eval p.rep ℓ = 0) ∧
      ∀ D, LinearMap.ker (sectionRestriction (ProjectiveFamily.locus F)
          (ProjectiveFamily.locus W) hWV (D+1)) =
        LinearMap.range (sectionMultiplyLinear (ProjectiveFamily.locus F) D ℓ hℓ) := by
  obtain ⟨W, ℓ, hℓ, hWV, hW, hdeg, havoid, hpoints, hℓW, hclear⟩ :=
    request_regularSection_reduced_hyperplane F k hF
  refine ⟨W, ℓ, hℓ, hWV, hW, hdeg, havoid, hpoints, ?_⟩
  intro D
  exact sectionRestriction_ker_eq_range_of_power_clear (ProjectiveFamily.locus F)
    (ProjectiveFamily.locus W) hWV D ℓ hℓ
    (projective_family_cancel_polynomial F (fun V hV => (hF V hV).1) ℓ havoid)
    hclear hℓW
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.GenericFiberSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
open OAI.QuarticPowerFree
theorem projection_base_degree {n k : ℕ} (φ : AffineProjection n k) (j : Fin k) :
    (φ.pullback (MvPolynomial.X j)).totalDegree ≤ 1 := by
  rw [AffineProjection.pullback, MvPolynomial.aeval_X]
  change (linearCoordinate φ.linear j + MvPolynomial.C (φ.offset j)).totalDegree ≤ 1
  apply (MvPolynomial.totalDegree_add _ _).trans
  apply max_le
  · apply MvPolynomial.totalDegree_finsetSum_le
    intro i hi
    exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  · simp
theorem generic_fiber_equations_degree {n k : ℕ} {F : AffineFamily.Family n}
    {φ : AffineProjection n k} (G : ComponentGenericFiber F φ) (E : Set (Poly n))
    (L : ℕ) (hL : 1 ≤ L) (hE : ∀ f ∈ E, f.totalDegree ≤ L) :
    ∀ f ∈ G.equations E, f.totalDegree ≤ L := by
  intro f hf
  rcases hf with ⟨p, hp, rfl⟩ | ⟨j, rfl⟩
  · exact (compression_map_degree_le _ _).trans (hE p hp)
  · apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · exact ((compression_map_degree_le _ _).trans (projection_base_degree φ j)).trans hL
    · simp
theorem generic_fiber_isolated_list {n k : ℕ} {F : AffineFamily.Family n}
    {φ : AffineProjection n k} (G : ComponentGenericFiber F φ) (E : Set (Poly n))
    (hiso : ∀ i : Fin G.r,
      pointIdealOver (G.points i) ∈ (Ideal.span (G.equations E)).minimalPrimes) :
    IsolatedPoints (G.equations E) (Finset.univ.image G.points) := by
  intro z hz
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
  exact hiso i
theorem generic_fiber_isolated_sublist {n k : ℕ} {F : AffineFamily.Family n}
    {φ : AffineProjection n k} (G : ComponentGenericFiber F φ)
    (E : Set (Poly n)) (indices : Finset (Fin G.r))
    (hiso : ∀ j ∈ indices,
      pointIdealOver (G.points j) ∈ (Ideal.span (G.equations E)).minimalPrimes) :
    IsolatedPoints (G.equations E) (indices.image G.points) := by
  intro z hz
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
  exact hiso j hj
theorem generic_fiber_lists_cover {n k s : ℕ} {F : AffineFamily.Family n}
    {φ : AffineProjection n k} (G : ComponentGenericFiber F φ)
    (indices : Fin s → Finset (Fin G.r))
    (hcover : ∀ j : Fin G.r, ∃ i, j ∈ indices i) (z : FieldPoint n G.Ω) :
    z ∈ Finset.univ.image G.points ↔ ∃ i, z ∈ (indices i).image G.points := by
  constructor
  · intro hz
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i, hi⟩ := hcover j
    exact ⟨i, Finset.mem_image.mpr ⟨j, hi, rfl⟩⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
theorem field_eval_in_monomial_span {n r : ℕ} {Ω : Type*} [Field Ω]
    (points : Fin r → FieldPoint n Ω) (q : ℕ) (p : FieldPoly n Ω)
    (hp : p.totalDegree ≤ q) :
    (fun i => MvPolynomial.eval (points i) p) ∈
      Submodule.span Ω ((fun a : Fin n →₀ ℕ =>
        fun i => MvPolynomial.eval (points i) (MvPolynomial.monomial a (1 : Ω))) ''
          (simplexExponents n q : Set (Fin n →₀ ℕ))) := by
  let U := Submodule.span Ω ((fun a : Fin n →₀ ℕ =>
    fun i => MvPolynomial.eval (points i) (MvPolynomial.monomial a (1 : Ω))) ''
      (simplexExponents n q : Set (Fin n →₀ ℕ)))
  have he : (fun i => MvPolynomial.eval (points i) p) =
      ∑ a ∈ p.support, p.coeff a •
        (fun i => MvPolynomial.eval (points i) (MvPolynomial.monomial a (1 : Ω))) := by
    ext i
    conv_lhs => rw [p.as_sum, map_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, MvPolynomial.eval_monomial, one_mul]
  rw [he]
  apply Submodule.sum_mem
  intro a ha
  apply U.smul_mem
  apply Submodule.subset_span
  refine ⟨a, ?_, rfl⟩
  exact (mem_simplexExponents a).mpr ((MvPolynomial.le_totalDegree ha).trans hp)
theorem field_monomial_columns {n r : ℕ} {Ω : Type*} [Field Ω]
    (points : Fin r → FieldPoint n Ω) (q : ℕ)
    (hsurj : ∀ w : Fin r → Ω, ∃ p : FieldPoly n Ω, p.totalDegree ≤ q ∧
      (fun i => MvPolynomial.eval (points i) p) = w) :
    ∃ a : Fin r → (Fin n →₀ ℕ), (∀ i, (a i).degree ≤ q) ∧
      LinearIndependent Ω (fun j => fun i =>
        MvPolynomial.eval (points i) (MvPolynomial.monomial (a j) (1 : Ω))) := by
  let v := fun a : Fin n →₀ ℕ =>
    fun i => MvPolynomial.eval (points i) (MvPolynomial.monomial a (1 : Ω))
  let S := simplexExponents n q
  have hspan : Submodule.span Ω (v '' (S : Set (Fin n →₀ ℕ))) = ⊤ := by
    apply top_unique
    intro w hw
    obtain ⟨p, hp, rfl⟩ := hsurj w
    exact field_eval_in_monomial_span points q p hp
  have hrank : r ≤ Module.finrank Ω (Submodule.span Ω (v '' (S : Set (Fin n →₀ ℕ)))) := by
    rw [hspan]
    simp
  obtain ⟨B, _, hBS, hBcard, hBLI⟩ := extend_independent_finset v S ∅
    (Finset.empty_subset _) (by simp) r (by simp) hrank
  let e := (Finset.equivFinOfCardEq hBcard).symm
  refine ⟨fun i => (e i).val, ?_, ?_⟩
  · intro i
    exact (mem_simplexExponents (e i).val).mp (hBS (e i).property)
  · exact hBLI.linearIndependent_restrict.comp e e.injective
theorem generic_fiber_source_columns {n k : ℕ} {F : AffineFamily.Family n}
    {φ : AffineProjection n k} (G : ComponentGenericFiber F φ) (q : ℕ)
    (hsurj : ∀ w : Fin G.r → G.Ω, ∃ p : FieldPoly n G.Ω, p.totalDegree ≤ q ∧
      (fun i => MvPolynomial.eval (G.points i) p) = w) :
    ∃ transverse : Fin G.r → Poly n,
      (∀ i, (transverse i).totalDegree ≤ q) ∧
      LinearIndependent G.Ω (fun i =>
        G.ev (Ideal.Quotient.mk (AffineFamily.locus F).ideal (transverse i))) := by
  obtain ⟨a, hdeg, hLI⟩ := field_monomial_columns G.points q hsurj
  refine ⟨fun i => MvPolynomial.monomial (a i) 1, ?_, ?_⟩
  · intro i
    simpa only [MvPolynomial.totalDegree_monomial (a i) one_ne_zero,
      Finsupp.degree_apply, Finsupp.sum] using hdeg i
  · have he : (fun j => G.ev (Ideal.Quotient.mk (AffineFamily.locus F).ideal
        (MvPolynomial.monomial (a j) (1 : ℂ)))) =
        (fun j => fun i => MvPolynomial.eval (G.points i)
          (MvPolynomial.monomial (a j) (1 : G.Ω))) := by
      funext j i
      rw [G.ev_coordinates]
      simp only [MvPolynomial.eval₂_monomial, map_one, MvPolynomial.eval_monomial, one_mul]
    rw [he]
    exact hLI
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.HilbertSectionRecursionSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
theorem regularSection_finite_of_exact {n : ℕ} (V W : ProjectiveVariety n)
    (hWV : W.Subvariety V) (D : ℕ) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    [Module.Finite ℂ (regularSectionSpace V D)]
    [Module.Finite ℂ (regularSectionSpace W (D+1))]
    (hexact : LinearMap.ker (sectionRestriction V W hWV (D+1)) =
      LinearMap.range (sectionMultiplyLinear V D ℓ hℓ)) :
    Module.Finite ℂ (regularSectionSpace V (D+1)) := by
  let r := sectionRestriction V W hWV (D+1)
  haveI : Module.Finite ℂ (LinearMap.ker r) := by
    rw [show LinearMap.ker r = LinearMap.range (sectionMultiplyLinear V D ℓ hℓ) from hexact]
    infer_instance
  have hfin : Module.Finite ℂ (Submodule.comap r (⊤ : Submodule ℂ (regularSectionSpace W (D+1)))) :=
    inferInstance
  haveI : Module.Finite ℂ (⊤ : Submodule ℂ (regularSectionSpace V (D+1))) := by
    rw [← Submodule.comap_top r]
    exact hfin
  exact Module.Finite.of_surjective (⊤ : Submodule ℂ (regularSectionSpace V (D+1))).subtype
    (fun s => ⟨⟨s, Submodule.mem_top⟩, rfl⟩)
theorem regularSection_finrank_recurrence {n : ℕ} (V W : ProjectiveVariety n)
    (hWV : W.Subvariety V) (D : ℕ) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
    [Module.Finite ℂ (regularSectionSpace V D)]
    [Module.Finite ℂ (regularSectionSpace W (D+1))]
    (hexact : LinearMap.ker (sectionRestriction V W hWV (D+1)) =
      LinearMap.range (sectionMultiplyLinear V D ℓ hℓ)) :
    Module.finrank ℂ (regularSectionSpace V (D+1)) ≤
      Module.finrank ℂ (regularSectionSpace V D) +
      Module.finrank ℂ (regularSectionSpace W (D+1)) := by
  haveI := regularSection_finite_of_exact V W hWV D ℓ hℓ hexact
  let r := sectionRestriction V W hWV (D+1)
  let m := sectionMultiplyLinear V D ℓ hℓ
  have hker : Module.finrank ℂ (LinearMap.ker r) ≤
      Module.finrank ℂ (regularSectionSpace V D) := by
    rw [show LinearMap.ker r = LinearMap.range m from hexact]
    exact LinearMap.finrank_range_le m
  have hrange : Module.finrank ℂ (LinearMap.range r) ≤
      Module.finrank ℂ (regularSectionSpace W (D+1)) := Submodule.finrank_le _
  have hdim := LinearMap.finrank_range_add_finrank_ker r
  omega
theorem regularSection_pure_family_finite_of_hyperplane {n : ℕ}
    (hpoints : ∀ (F : ProjectiveFamily.Family n), ProjectiveFamily.IsPure F 0 → ∀ D,
      Module.Finite ℂ (regularSectionSpace (ProjectiveFamily.locus F) D))
    (hcut : ∀ (F : ProjectiveFamily.Family n) k, ProjectiveFamily.IsPure F (k+1) →
      ∃ (W : ProjectiveFamily.Family n) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
        (hWV : (ProjectiveFamily.locus W).Subvariety (ProjectiveFamily.locus F)),
        ProjectiveFamily.IsPure W k ∧
        ∀ D, LinearMap.ker (sectionRestriction (ProjectiveFamily.locus F)
            (ProjectiveFamily.locus W) hWV (D+1)) =
          LinearMap.range (sectionMultiplyLinear (ProjectiveFamily.locus F) D ℓ hℓ))
    (F : ProjectiveFamily.Family n) (k : ℕ) (hF : ProjectiveFamily.IsPure F k) (D : ℕ) :
    Module.Finite ℂ (regularSectionSpace (ProjectiveFamily.locus F) D) := by
  induction k generalizing F D with
  | zero => exact hpoints F hF D
  | succ k ih =>
    obtain ⟨W, ℓ, hℓ, hWV, hW, hexact⟩ := hcut F k hF
    induction D with
    | zero => exact regularSection_family_zero_finite F (fun V hV => (hF V hV).1)
    | succ d ihD =>
      haveI := ihD
      haveI := ih W hW (d+1)
      exact regularSection_finite_of_exact (ProjectiveFamily.locus F)
        (ProjectiveFamily.locus W) hWV d ℓ hℓ (hexact d)
set_option maxHeartbeats 800000 in
theorem regularSection_pure_family_upper_of_hyperplane {n : ℕ}
    (hfinite : ∀ (F : ProjectiveFamily.Family n) k, ProjectiveFamily.IsPure F k → ∀ D,
      Module.Finite ℂ (regularSectionSpace (ProjectiveFamily.locus F) D))
    (hzero : ∀ (F : ProjectiveFamily.Family n) k, ProjectiveFamily.IsPure F k →
      (Module.finrank ℂ (regularSectionSpace (ProjectiveFamily.locus F) 0) : ℚ) ≤
        ProjectiveFamily.degree F)
    (hpoints : ∀ (F : ProjectiveFamily.Family n), ProjectiveFamily.IsPure F 0 → ∀ D,
      (Module.finrank ℂ (regularSectionSpace (ProjectiveFamily.locus F) D) : ℚ) ≤
        ProjectiveFamily.degree F)
    (hcut : ∀ (F : ProjectiveFamily.Family n) k, ProjectiveFamily.IsPure F (k+1) →
      ∃ (W : ProjectiveFamily.Family n) (ℓ : Poly n) (hℓ : ℓ.IsHomogeneous 1)
        (hWV : (ProjectiveFamily.locus W).Subvariety (ProjectiveFamily.locus F)),
        ProjectiveFamily.IsPure W k ∧ ProjectiveFamily.degree W = ProjectiveFamily.degree F ∧
        ∀ D, LinearMap.ker (sectionRestriction (ProjectiveFamily.locus F)
            (ProjectiveFamily.locus W) hWV (D+1)) =
          LinearMap.range (sectionMultiplyLinear (ProjectiveFamily.locus F) D ℓ hℓ))
    (F : ProjectiveFamily.Family n) (k : ℕ) (hF : ProjectiveFamily.IsPure F k) (D : ℕ) :
    (Module.finrank ℂ (regularSectionSpace (ProjectiveFamily.locus F) D) : ℚ) ≤
      ProjectiveFamily.degree F * ((D+k).choose k : ℚ) := by
  induction k generalizing F D with
  | zero =>
    simpa only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] using
      hpoints F hF D
  | succ k ih =>
    obtain ⟨W, ℓ, hℓ, hWV, hW, hdeg, hexact⟩ := hcut F k hF
    apply hilbert_binomial_upper_of_recursion
      (fun d => (Module.finrank ℂ (regularSectionSpace (ProjectiveFamily.locus F) d) : ℚ))
      (ProjectiveFamily.degree F) k (hzero F (k+1) hF)
    intro d
    haveI := hfinite F (k+1) hF d
    haveI := hfinite W k hW (d+1)
    have hrec := regularSection_finrank_recurrence (ProjectiveFamily.locus F)
      (ProjectiveFamily.locus W) hWV d ℓ hℓ (hexact d)
    have hrecQ :
        (Module.finrank ℂ (regularSectionSpace (ProjectiveFamily.locus F) (d+1)) : ℚ) ≤
          (Module.finrank ℂ (regularSectionSpace (ProjectiveFamily.locus F) d) : ℚ) +
          (Module.finrank ℂ (regularSectionSpace (ProjectiveFamily.locus W) (d+1)) : ℚ) := by
      exact_mod_cast hrec
    have hWbound := ih W hW (d+1)
    rw [hdeg, show d+1+k = d+k+1 by omega] at hWbound
    exact hrecQ.trans (add_le_add le_rfl hWbound)
theorem regularSection_pure_family_finite {n : ℕ} (F : ProjectiveFamily.Family n)
    (k : ℕ) (hF : ProjectiveFamily.IsPure F k) (D : ℕ) :
    Module.Finite ℂ (regularSectionSpace (ProjectiveFamily.locus F) D) := by
  apply regularSection_pure_family_finite_of_hyperplane
    (fun G hG d => request_regularSection_zeroDim_finite G hG d) _ F k hF D
  intro G j hG
  obtain ⟨W, ℓ, hℓ, hWV, hW, _, _, _, hexact⟩ := request_regularSection_hyperplane G j hG
  exact ⟨W, ℓ, hℓ, hWV, hW, hexact⟩
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.Hilbert
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
theorem poly_hilbert_projective_upper {n : ℕ} (F : ProjectiveFamily.Family n) (k : ℕ)
    (hF : ProjectiveFamily.IsPure F k) (D : ℕ) :
    (ProjectiveFamily.hilbert F D : ℚ) ≤ ProjectiveFamily.degree F * ((D+k).choose k : ℚ) := by
  haveI := regularSection_pure_family_finite F k hF D
  have hsections := regularSection_pure_family_upper_of_hyperplane
    (fun G j hG d => regularSection_pure_family_finite G j hG d)
    (fun G j hG => request_regularSection_zero_bound G j hG)
    (fun G hG d => request_regularSection_zeroDim_bound G hG d)
    (fun G j hG => by
      obtain ⟨W, ℓ, hℓ, hWV, hW, hdeg, _, _, hexact⟩ :=
        request_regularSection_hyperplane G j hG
      exact ⟨W, ℓ, hℓ, hWV, hW, hdeg, hexact⟩) F k hF D
  have hinject : (ProjectiveFamily.hilbert F D : ℚ) ≤
      (Module.finrank ℂ (regularSectionSpace (ProjectiveFamily.locus F) D) : ℚ) := by
    exact_mod_cast hilbert_le_regularSection_finrank (ProjectiveFamily.locus F) D
  exact hinject.trans hsections
theorem poly_hilbert_upper {n : ℕ} (F : AffineFamily.Family n) (k : ℕ)
    (hF : AffineFamily.IsPure F k) (D : ℕ) :
    (AffineFamily.hilbert F D : ℚ) ≤ AffineFamily.degree F * ((D+k).choose k : ℚ) := by
  classical
  have hbound (V : AffineVariety n) (hV : V ∈ F) :
      (V.hilbert D : ℚ) ≤ V.degree * ((D+k).choose k : ℚ) := by
    have hdim : (projectiveClosure V).dimension = k :=
      (projectiveClosure_dimension V
        (V.points_nonempty_of_isIrreducible (hF V hV).1)).trans (hF V hV).2
    have hpure : ProjectiveFamily.IsPure {projectiveClosure V} k := by
      intro W hW
      have hWV : W = projectiveClosure V := Finset.mem_singleton.mp hW
      subst W
      exact ⟨projectiveClosure_isIrreducible V (hF V hV).1, hdim⟩
    have hb := poly_hilbert_projective_upper {projectiveClosure V} k hpure D
    simpa only [ProjectiveFamily.hilbert, ProjectiveFamily.locus_singleton,
      ProjectiveFamily.degree, Finset.sum_singleton, projectiveClosure_hilbert,
      projectiveClosure_degree] using hb
  calc
    (AffineFamily.hilbert F D : ℚ) ≤ ((∑ V ∈ F, V.hilbert D : ℕ) : ℚ) := by
      exact_mod_cast AffineFamily.hilbert_le_sum F D
    _ = ∑ V ∈ F, (V.hilbert D : ℚ) := by simp
    _ ≤ ∑ V ∈ F, V.degree * ((D+k).choose k : ℚ) :=
      Finset.sum_le_sum hbound
    _ = AffineFamily.degree F * ((D+k).choose k : ℚ) := by
      simp only [AffineFamily.degree, Finset.sum_mul]
theorem poly_hilbert_normalization {n : ℕ} (F : AffineFamily.Family n) (k : ℕ)
    (hk : k ≤ n) (hF : AffineFamily.IsPure F k) :
    ∃ φ : AffineProjection n k, Function.Surjective φ.linear ∧
      ∀ V ∈ F, FiniteAffineProjection φ V ∧ ∃ r : ℕ,
        (r : ℚ) = V.degree ∧ φ.GenericallyFiniteOfDegree V r := by
  obtain ⟨ψ, hψ, hfinite⟩ := family_infinity_normalized_linear_projection F hk hF
  refine ⟨⟨ψ, 0⟩, hψ, ?_⟩
  intro V hV
  exact ⟨finite_affine_projection_of_infinity_parameters V ψ (hfinite V hV),
    request_infinity_projection_generic_degree V (hF V hV).1 (hF V hV).2 ψ hψ (hfinite V hV)⟩
theorem poly_hilbert_monomial_lifting {n : ℕ} {Ω : Type*} [Field Ω] [Algebra ℂ Ω]
    (V : AffineVariety n) (k r q D : ℕ) (hqD : q ≤ D)
    (t : Fin k → Ω) (ht : AlgebraicIndependent ℂ t)
    (base : Fin k → Poly n) (hbase : ∀ j, (base j).totalDegree ≤ 1)
    (transverse : Fin r → Poly n) (htransverse : ∀ i, (transverse i).totalDegree ≤ q)
    (ev : (Poly n ⧸ V.ideal) →ₐ[ℂ] (Fin r → Ω))
    (hbase_eval : ∀ j, ev (Ideal.Quotient.mk V.ideal (base j)) = fun _ => t j)
    (hindependent : LinearIndependent Ω
      (fun i => ev (Ideal.Quotient.mk V.ideal (transverse i)))) :
    (r : ℚ) * ((D-q+k).choose k : ℚ) ≤ (V.hilbert D : ℚ) := by
  classical
  let A := OAI.QuarticPowerFree.simplexExponents k (D-q)
  let Alpha := {a : Fin k →₀ ℕ // a ∈ A}
  let Idx := Fin r × Alpha
  let baseEval : MvPolynomial (Fin k) ℂ →ₐ[ℂ] Poly n := MvPolynomial.aeval base
  let psi : Poly n →ₐ[ℂ] (Fin r → Ω) :=
    ev.comp (Ideal.Quotient.mkₐ ℂ V.ideal)
  let baseMono (a : Alpha) : Poly n :=
    baseEval (MvPolynomial.monomial a.val 1)
  let p (z : Idx) : Poly n := transverse z.1 * baseMono z.2
  have hbaseDegree (a : Alpha) : (baseMono a).totalDegree ≤ a.val.degree := by
    change (MvPolynomial.aeval base (MvPolynomial.monomial a.val 1)).totalDegree ≤ _
    rw [MvPolynomial.aeval_monomial]
    simp only [map_one, one_mul]
    calc
      (a.val.prod fun j e => base j ^ e).totalDegree ≤
          ∑ j : Fin k, (base j ^ a.val j).totalDegree := by
        rw [Finsupp.prod_fintype _ _ (by intro j; simp)]
        simpa using
          (MvPolynomial.totalDegree_finsetProd Finset.univ fun j => base j ^ a.val j)
      _ ≤ ∑ j : Fin k, a.val j := by
        apply Finset.sum_le_sum
        intro j hj
        calc
          (base j ^ a.val j).totalDegree ≤ a.val j * (base j).totalDegree :=
            MvPolynomial.totalDegree_pow _ _
          _ ≤ a.val j := by
            simpa using Nat.mul_le_mul_left (a.val j) (hbase j)
      _ = a.val.degree := (Finsupp.degree_eq_sum _).symm
  have hpDegree (z : Idx) : (p z).totalDegree ≤ D := by
    have ha := (OAI.QuarticPowerFree.mem_simplexExponents z.2.val).mp z.2.property
    calc
      (p z).totalDegree ≤ (transverse z.1).totalDegree + (baseMono z.2).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
      _ ≤ q + (D-q) := Nat.add_le_add (htransverse z.1) (hbaseDegree z.2 |>.trans ha)
      _ ≤ D := by omega
  have hbaseComp : psi.comp (MvPolynomial.aeval base) =
      MvPolynomial.aeval (fun j : Fin k => fun _ : Fin r => t j) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [psi, hbase_eval]
  let monEval (a : Alpha) : Ω :=
    MvPolynomial.aeval t (MvPolynomial.monomial a.val (1 : ℂ))
  have hbaseMonoEval (a : Alpha) : psi (baseMono a) = fun _ => monEval a := by
    ext j
    have h := congrArg
      (fun f : MvPolynomial (Fin k) ℂ →ₐ[ℂ] (Fin r → Ω) =>
        f (MvPolynomial.monomial a.val 1)) hbaseComp
    simpa [baseMono, baseEval, monEval, AlgHom.comp_apply,
      MvPolynomial.aeval_monomial] using congrFun h j
  let w (i : Fin r) : Fin r → Ω := ev (Ideal.Quotient.mk V.ideal (transverse i))
  have hfacet (z : Idx) :
      ev (Ideal.Quotient.mk V.ideal (p z)) = monEval z.2 • w z.1 := by
    change psi (p z) = _
    change psi (transverse z.1 * baseMono z.2) = _
    rw [map_mul, hbaseMonoEval]
    ext j
    change ev (Ideal.Quotient.mk V.ideal (transverse z.1)) j * monEval z.2 =
      monEval z.2 * ev (Ideal.Quotient.mk V.ideal (transverse z.1)) j
    exact mul_comm _ _
  let v (z : Idx) : V.restrictionSpace D :=
    ⟨Ideal.Quotient.mk V.ideal (p z), by
      change Ideal.Quotient.mk V.ideal (p z) ∈
        (OAI.QuarticPowerFree.totalSpace D).map
          (Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap
      apply Submodule.mem_map.mpr
      exact ⟨p z, OAI.QuarticPowerFree.mem_totalSpace.mpr (hpDegree z), rfl⟩⟩
  have hquotientLI : LinearIndependent ℂ
      (fun z : Idx => Ideal.Quotient.mk V.ideal (p z)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let P (i : Fin r) : MvPolynomial (Fin k) ℂ :=
      ∑ a : Alpha, MvPolynomial.C (c (i, a)) * MvPolynomial.monomial a.val 1
    have hPEval (i : Fin r) :
        MvPolynomial.aeval t (P i) =
          ∑ a : Alpha, algebraMap ℂ Ω (c (i, a)) * monEval a := by
      simp [P, monEval]
    have hsumEval : ∑ z : Idx, c z • ev (Ideal.Quotient.mk V.ideal (p z)) = 0 := by
      have h := congrArg ev.toLinearMap hc
      rw [map_sum] at h
      have hmap (z : Idx) : ev.toLinearMap (c z • Ideal.Quotient.mk V.ideal (p z)) =
          c z • ev.toLinearMap (Ideal.Quotient.mk V.ideal (p z)) :=
        ev.toLinearMap.map_smul (c z) _
      simp_rw [hmap, map_zero, AlgHom.toLinearMap_apply] at h
      exact h
    rw [Fintype.sum_prod_type] at hsumEval
    simp_rw [hfacet] at hsumEval
    simp_rw [Algebra.smul_def] at hsumEval
    have hvector : ∑ i : Fin r, (MvPolynomial.aeval t (P i)) • w i = 0 := by
      ext j
      have hj := congrArg (fun f : Fin r → Ω => f j) hsumEval
      have hcoord :
          ∑ i : Fin r, ∑ a : Alpha,
            algebraMap ℂ Ω (c (i, a)) * (monEval a * w i j) = 0 := by
        simpa using hj
      have hcoord' :
          ∑ i : Fin r, MvPolynomial.aeval t (P i) * w i j = 0 := by
        calc
          _ = ∑ i : Fin r, (∑ a : Alpha,
              algebraMap ℂ Ω (c (i, a)) * monEval a) * w i j := by
            simp_rw [hPEval]
          _ = ∑ i : Fin r, ∑ a : Alpha,
              (algebraMap ℂ Ω (c (i, a)) * monEval a) * w i j := by
            simp_rw [Finset.sum_mul]
          _ = ∑ i : Fin r, ∑ a : Alpha,
              algebraMap ℂ Ω (c (i, a)) * (monEval a * w i j) := by
            simp_rw [mul_assoc]
          _ = 0 := hcoord
      simpa [Pi.smul_apply] using hcoord'
    have hcoeff : ∀ i : Fin r, MvPolynomial.aeval t (P i) = 0 :=
      (Fintype.linearIndependent_iff.mp hindependent) _ hvector
    have htinj : Function.Injective (MvPolynomial.aeval t) :=
      (algebraicIndependent_iff_injective_aeval.mp ht)
    have hPzero (i : Fin r) : P i = 0 := by
      apply htinj
      simpa using hcoeff i
    intro z
    have hc0 := congrArg (fun f : MvPolynomial (Fin k) ℂ => f.coeff z.2.val)
      (hPzero z.1)
    have hc0sum :
        (∑ a : Alpha, c (z.1, a) * if a.val = z.2.val then (1 : ℂ) else 0) = 0 := by
      simpa only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply] using hc0
    have hsumid :
        (∑ a : Alpha, c (z.1, a) * if a.val = z.2.val then (1 : ℂ) else 0) =
          c (z.1, z.2) := by
      rw [Finset.sum_eq_single z.2]
      · simp
      · intro a ha hne
        have hval : a.val ≠ z.2.val := by
          intro he
          exact hne (Subtype.ext he)
        simp [hval]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    exact hsumid.symm.trans hc0sum
  have hli : LinearIndependent ℂ v := by
    apply LinearIndependent.of_comp (V.restrictionSpace D).subtype
    change LinearIndependent ℂ (fun z : Idx => (v z : Poly n ⧸ V.ideal))
    exact hquotientLI
  have hcard : Fintype.card Idx = r * (D-q+k).choose k := by
    simp [Idx, Alpha, A, OAI.QuarticPowerFree.card_simplexExponents]
  have hdim := hli.fintype_card_le_finrank
  rw [hcard] at hdim
  exact_mod_cast hdim
theorem poly_hilbert_lower (n : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (F : AffineFamily.Family n) (k L : ℕ),
      AffineFamily.IsPure F k → 1 ≤ L → AffineFamily.ComponentsDefinedInDegree F L →
      ∃ q : ℕ, q ≤ C * L ∧ ∀ D : ℕ, q ≤ D →
        AffineFamily.degree F * ((D-q+k).choose k : ℚ) ≤ (AffineFamily.hilbert F D : ℚ) := by
  obtain ⟨C, hC, hjets⟩ := poly_interpolation_jets n
  refine ⟨C, hC, ?_⟩
  intro F k L hF hL hdefined
  by_cases hne : F.Nonempty
  · obtain ⟨V, hV⟩ := hne
    have hk : k ≤ n := by
      rw [← (hF V hV).2]
      exact (OAI.QuarticPowerFree.coordinate_hilbert_eventually_polynomial V.ideal).choose_spec.1
    obtain ⟨φ, hsurj, hfinite⟩ := poly_hilbert_normalization F k hk hF
    obtain ⟨E, hE, hcomponents⟩ := hdefined
    obtain ⟨G, hiso⟩ := request_component_generic_fiber F hF φ ⟨hsurj, hfinite⟩ E hcomponents
    let S := Finset.univ.image G.points
    have hS : IsolatedPoints (G.equations E) S := generic_fiber_isolated_list G E hiso
    have hfiberDegree : ∀ f ∈ G.equations E, f.totalDegree ≤ L :=
      generic_fiber_equations_degree G E L hL hE
    have hbounded : ∀ w : Fin G.r → G.Ω,
        ∃ p : FieldPoly n G.Ω, p.totalDegree ≤ C*L ∧
          (fun i => MvPolynomial.eval (G.points i) p) = w := by
      intro w
      let values := Function.extend G.points w (fun _ => 0)
      obtain ⟨p, hp, heval⟩ := hjets G.Ω L hL (G.equations E) hfiberDegree S hS
        values (fun _ _ => 0)
      refine ⟨p, hp, ?_⟩
      funext i
      exact (heval (G.points i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).1.trans
        (G.points_injective.extend_apply w (fun _ => 0) i)
    obtain ⟨transverse, hdegree, hindependent⟩ := generic_fiber_source_columns G (C*L) hbounded
    refine ⟨C*L, le_rfl, ?_⟩
    intro D hD
    have hlift := poly_hilbert_monomial_lifting (AffineFamily.locus F) k G.r (C*L) D hD
      G.t G.independent (fun j => φ.pullback (MvPolynomial.X j))
      (projection_base_degree φ) transverse hdegree G.ev G.ev_base hindependent
    rw [G.count_degree] at hlift
    exact hlift
  · have hFempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hdeg : AffineFamily.degree F = 0 := by simp [AffineFamily.degree, hFempty]
    refine ⟨0, Nat.zero_le _, ?_⟩
    intro D hD
    simp [hdeg]
theorem poly_rank_rescaling {n : ℕ} (V : AffineVariety n) (b L : ℕ) (hb : 1 ≤ b) :
    V.hilbert (b*L) ≤ b^n * V.hilbert L := by
  classical
  obtain ⟨s, _, hs⟩ := OAI.QuarticPowerFree.ideal_normal_finite_obstructions
    MonomialOrder.degLex V.ideal
  let q (d : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (fun i => d i / b)
  let rem (d : Fin n →₀ ℕ) : Fin n → Fin b :=
    fun i => ⟨d i % b, Nat.mod_lt _ (by omega)⟩
  let src := OAI.QuarticPowerFree.normalExponents s (b*L)
  let dst := OAI.QuarticPowerFree.normalExponents s L
  have hq_le (d : Fin n →₀ ℕ) : q d ≤ d := by
    intro i
    change d i / b ≤ d i
    exact Nat.div_le_self _ _
  have hq_degree {d : Fin n →₀ ℕ} (hd : d ∈ src) : (q d).degree ≤ L := by
    have hsrc := ((OAI.QuarticPowerFree.mem_normalExponents s (b*L) d).mp hd).1
    have hsum : ∑ i : Fin n, d i ≤ b*L := by
      simpa only [Finsupp.degree_eq_sum] using hsrc
    have hdiv : b * (∑ i : Fin n, d i / b) ≤ ∑ i : Fin n, d i := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i hi
      calc
        b * (d i / b) = (d i / b) * b := Nat.mul_comm _ _
        _ ≤ d i := Nat.div_mul_le_self _ _
    have hquot : (∑ i : Fin n, d i / b) ≤ L :=
      Nat.le_of_mul_le_mul_left (hdiv.trans hsum) (by omega)
    simpa [q, Finsupp.degree_eq_sum] using hquot
  let split (d : {e : Fin n →₀ ℕ // e ∈ src}) :
      {e : Fin n →₀ ℕ // e ∈ dst} × (Fin n → Fin b) :=
    (⟨q d.val, by
      rw [OAI.QuarticPowerFree.mem_normalExponents]
      refine ⟨hq_degree d.property, ?_⟩
      intro a ha had
      have hnormal :=
        ((OAI.QuarticPowerFree.mem_normalExponents s (b*L) d.val).mp d.property).2
      exact hnormal a ha (had.trans (hq_le d.val))⟩, rem d.val)
  have hinj : Function.Injective split := by
    intro d e h
    apply Subtype.ext
    have hq : q d.val = q e.val := congrArg Subtype.val (congrArg Prod.fst h)
    have hr : rem d.val = rem e.val := congrArg Prod.snd h
    apply Finsupp.ext
    intro i
    have hquot : d.val i / b = e.val i / b := by
      exact congrArg (fun x : Fin n →₀ ℕ => x i) hq
    have hrem : d.val i % b = e.val i % b := by
      exact congrArg Fin.val (congrFun hr i)
    have hmul : b * (d.val i / b) = b * (e.val i / b) :=
      congrArg (Nat.mul b) hquot
    have hd := Nat.mod_add_div (d.val i) b
    have he := Nat.mod_add_div (e.val i) b
    omega
  have hcard := Fintype.card_le_of_injective split hinj
  have hcard' : src.card ≤ Fintype.card
      ({e : Fin n →₀ ℕ // e ∈ dst} × (Fin n → Fin b)) := by
    simpa only [Fintype.card_coe] using hcard
  have hnormalCount (T : ℕ) : V.hilbert T =
      (OAI.QuarticPowerFree.normalExponents s T).card := by
    change Module.finrank ℂ ((OAI.QuarticPowerFree.totalSpace T).map
      (Ideal.Quotient.mkₐ ℂ V.ideal).toLinearMap) = _
    rw [OAI.QuarticPowerFree.coordinate_hilbert_count]
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    apply Nat.card_congr
    apply Equiv.subtypeEquivRight
    intro d
    simp only [OAI.QuarticPowerFree.mem_normalExponents, hs, and_comm]
  rw [hnormalCount (b*L), hnormalCount L]
  calc
    src.card ≤ Fintype.card
        ({e : Fin n →₀ ℕ // e ∈ dst} × (Fin n → Fin b)) := hcard'
    _ = dst.card * b^n := by simp
    _ = b^n * dst.card := Nat.mul_comm _ _
private lemma affine_hilbert_at_L_of_shifted
    {n : ℕ} (C : ℕ) (hC : 0 < C) (H : AffineFamily.Family n → ℕ → Prop)
    (hlower : ∀ (F : AffineFamily.Family n) (k L : ℕ),
      AffineFamily.IsPure F k → 1 ≤ L → H F L →
      ∃ q : ℕ, q ≤ C * L ∧ ∀ D : ℕ, q ≤ D →
        AffineFamily.degree F * ((D-q+k).choose k : ℚ) ≤
          (AffineFamily.hilbert F D : ℚ)) :
    ∃ c : ℚ, 0 < c ∧ ∀ (F : AffineFamily.Family n) (k L : ℕ),
      AffineFamily.IsPure F k → 1 ≤ L → H F L →
      c * AffineFamily.degree F * (L : ℚ)^k ≤ (AffineFamily.hilbert F L : ℚ) := by
  let b := C + 1
  let c : ℚ := 1 / ((b : ℚ)^n * ((Nat.factorial n : ℕ) : ℚ))
  have hb : 1 ≤ b := by dsimp [b]; omega
  have hc : 0 < c := by
    dsimp [c]
    positivity
  refine ⟨c, hc, ?_⟩
  intro F k L hF hL hsys
  by_cases hne : F.Nonempty
  · obtain ⟨V, hV⟩ := hne
    have hk : k ≤ n := by
      letI : V.ideal.IsPrime := (hF V hV).1
      have htrdeg : Algebra.trdeg ℂ (Poly n ⧸ V.ideal) ≤ (n : Cardinal) := by
        have hsurj := Ideal.Quotient.mk_surjective (I := V.ideal)
        have h := trdeg_le_of_surjective
          (Ideal.Quotient.mkₐ ℂ V.ideal) hsurj
        simpa only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin,
          Cardinal.lift_natCast] using h
      have hdim := OAI.QuarticPowerFree.hilbert_natDegree_eq_trdeg V.ideal
        (OAI.QuarticPowerFree.coordinateHilbert V.ideal)
        (OAI.QuarticPowerFree.coordinateHilbert_eventually V.ideal)
      have hle : (V.dimension : Cardinal) ≤ (n : Cardinal) := by
        change ((OAI.QuarticPowerFree.coordinateHilbert V.ideal).natDegree : Cardinal) ≤ _
        rw [hdim]
        exact htrdeg
      have hdimNat : V.dimension ≤ n := by exact_mod_cast hle
      exact (hF V hV).2 ▸ hdimNat
    obtain ⟨q, hq, hshifted⟩ := hlower F k L hF hL hsys
    have hCL : C * L ≤ b * L := Nat.mul_le_mul_right L (by dsimp [b]; omega)
    have hqL : q ≤ b * L := hq.trans hCL
    have hbL : b * L = C * L + L := by
      dsimp [b]
      simp [Nat.succ_mul]
    have harg : L ≤ b * L - q + 1 := by omega
    have hchoose :
        (L : ℚ)^k ≤ ((Nat.factorial k : ℕ) : ℚ) *
          ((b * L - q + k).choose k : ℚ) := by
      have hbin := Nat.pow_le_choose (α := ℚ) k (b * L - q + k)
      have hbin' :
          ((b * L - q + 1 : ℕ) : ℚ)^k / ((Nat.factorial k : ℕ) : ℚ) ≤
            ((b * L - q + k).choose k : ℚ) := by
        simpa only [show b * L - q + k + 1 - k = b * L - q + 1 by omega] using hbin
      have hpow : (L : ℚ)^k ≤ ((b * L - q + 1 : ℕ) : ℚ)^k := by
        exact_mod_cast Nat.pow_le_pow_left harg k
      have hfact : (0 : ℚ) < ((Nat.factorial k : ℕ) : ℚ) := by positivity
      calc
        (L : ℚ)^k ≤ ((b * L - q + 1 : ℕ) : ℚ)^k := hpow
        _ ≤ ((b * L - q + k).choose k : ℚ) * ((Nat.factorial k : ℕ) : ℚ) :=
          (div_le_iff₀ hfact).mp hbin'
        _ = ((Nat.factorial k : ℕ) : ℚ) * ((b * L - q + k).choose k : ℚ) := by ring
    have hfact : ((Nat.factorial k : ℕ) : ℚ) ≤ ((Nat.factorial n : ℕ) : ℚ) := by
      exact_mod_cast Nat.factorial_le hk
    have hchoose' :
        (L : ℚ)^k ≤ ((Nat.factorial n : ℕ) : ℚ) *
          ((b * L - q + k).choose k : ℚ) := by
      calc
        (L : ℚ)^k ≤ ((Nat.factorial k : ℕ) : ℚ) *
          ((b * L - q + k).choose k : ℚ) := hchoose
        _ ≤ ((Nat.factorial n : ℕ) : ℚ) * ((b * L - q + k).choose k : ℚ) :=
          mul_le_mul_of_nonneg_right hfact (by positivity)
    have hdegree_nonneg : 0 ≤ AffineFamily.degree F := by
      unfold AffineFamily.degree
      apply Finset.sum_nonneg
      intro W hW
      exact le_trans (by norm_num : (0 : ℚ) ≤ 1)
        (AffineVariety.one_le_degree W (hF W hW).1.ne_top)
    have hlowerAtB :
        AffineFamily.degree F * ((b * L - q + k).choose k : ℚ) ≤
          (AffineFamily.hilbert F (b * L) : ℚ) := hshifted (b * L) hqL
    have hrescaleNat := poly_rank_rescaling (AffineFamily.locus F) b L hb
    have hrescale :
        (AffineFamily.hilbert F (b * L) : ℚ) ≤
          (b : ℚ)^n * (AffineFamily.hilbert F L : ℚ) := by
      change ((AffineFamily.locus F).hilbert (b * L) : ℚ) ≤
        (b : ℚ)^n * ((AffineFamily.locus F).hilbert L : ℚ)
      exact_mod_cast hrescaleNat
    have hscaled := hlowerAtB.trans hrescale
    have hnum :
        AffineFamily.degree F * (L : ℚ)^k ≤
          ((b : ℚ)^n * ((Nat.factorial n : ℕ) : ℚ)) *
            (AffineFamily.hilbert F L : ℚ) := by
      calc
        AffineFamily.degree F * (L : ℚ)^k ≤
            AffineFamily.degree F *
              (((Nat.factorial n : ℕ) : ℚ) *
                ((b * L - q + k).choose k : ℚ)) :=
          mul_le_mul_of_nonneg_left hchoose' hdegree_nonneg
        _ = ((Nat.factorial n : ℕ) : ℚ) * (AffineFamily.degree F *
              ((b * L - q + k).choose k : ℚ)) := by ring
        _ ≤ ((Nat.factorial n : ℕ) : ℚ) *
          ((b : ℚ)^n * (AffineFamily.hilbert F L : ℚ)) :=
          mul_le_mul_of_nonneg_left hscaled (by positivity)
        _ = ((b : ℚ)^n * ((Nat.factorial n : ℕ) : ℚ)) *
            (AffineFamily.hilbert F L : ℚ) := by ring
    calc
      c * AffineFamily.degree F * (L : ℚ)^k =
          c * (AffineFamily.degree F * (L : ℚ)^k) := by ring
      _ ≤ c * (((b : ℚ)^n * ((Nat.factorial n : ℕ) : ℚ)) *
            (AffineFamily.hilbert F L : ℚ)) :=
        mul_le_mul_of_nonneg_left hnum (le_of_lt hc)
      _ = (AffineFamily.hilbert F L : ℚ) := by
        dsimp [c]
        have hden : (b : ℚ)^n * ((Nat.factorial n : ℕ) : ℚ) ≠ 0 := by positivity
        calc
          (1 / ((b : ℚ)^n * ((Nat.factorial n : ℕ) : ℚ))) *
              (((b : ℚ)^n * ((Nat.factorial n : ℕ) : ℚ)) *
                (AffineFamily.hilbert F L : ℚ)) =
              ((1 / ((b : ℚ)^n * ((Nat.factorial n : ℕ) : ℚ))) *
                ((b : ℚ)^n * ((Nat.factorial n : ℕ) : ℚ))) *
                (AffineFamily.hilbert F L : ℚ) := by ring
          _ = 1 * (AffineFamily.hilbert F L : ℚ) := by
            rw [one_div, inv_mul_cancel₀ hden]
          _ = _ := by ring
  · have hFempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hdeg : AffineFamily.degree F = 0 := by simp [AffineFamily.degree, hFempty]
    simp [hdeg]
theorem poly_hilbert_at_L (n : ℕ) :
    ∃ c : ℚ, 0 < c ∧ ∀ (F : AffineFamily.Family n) (k L : ℕ),
      AffineFamily.IsPure F k → 1 ≤ L → AffineFamily.ComponentsDefinedInDegree F L →
      c * AffineFamily.degree F * (L : ℚ)^k ≤ (AffineFamily.hilbert F L : ℚ) := by
  obtain ⟨C, hC, hlower⟩ := poly_hilbert_lower n
  exact affine_hilbert_at_L_of_shifted (n := n) C hC
    (fun F L => AffineFamily.ComponentsDefinedInDegree F L)
    (by
      intro F k L hF hL hdefined
      exact hlower F k L hF hL hdefined)
theorem poly_hilbert_union_lower (n : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (F : AffineFamily.Family n) (k L : ℕ),
      AffineFamily.IsPure F k → 1 ≤ L → FromAffineLists F L →
      ∃ q : ℕ, q ≤ C * L ∧ ∀ D : ℕ, q ≤ D →
        AffineFamily.degree F * ((D-q+k).choose k : ℚ) ≤ (AffineFamily.hilbert F D : ℚ) := by
  obtain ⟨C, hC, hinterpolate⟩ := poly_union_interpolation n
  refine ⟨C, hC, ?_⟩
  intro F k L hF hL hlists
  by_cases hne : F.Nonempty
  · obtain ⟨V, hV⟩ := hne
    have hk : k ≤ n := by
      rw [← (hF V hV).2]
      exact (OAI.QuarticPowerFree.coordinate_hilbert_eventually_polynomial V.ideal).choose_spec.1
    obtain ⟨φ, hsurj, hfinite⟩ := poly_hilbert_normalization F k hk hF
    obtain ⟨s, lists, bounds, hdefined, hunion, hsum⟩ := hlists
    choose E hdegree hcomponents using fun i => (hdefined i).2
    obtain ⟨G, indices, hcover, hiso⟩ := request_component_generic_fiber_lists
      F hF φ ⟨hsurj, hfinite⟩ s lists hunion E hcomponents
    let S := Finset.univ.image G.points
    have hfiberHyp (i : Fin s) : 1 ≤ bounds i ∧
        (∀ f ∈ G.equations (E i), f.totalDegree ≤ bounds i) ∧
        IsolatedPoints (G.equations (E i)) ((indices i).image G.points) :=
      ⟨(hdefined i).1,
        generic_fiber_equations_degree G (E i) (bounds i) (hdefined i).1 (hdegree i),
        generic_fiber_isolated_sublist G (E i) (indices i) (hiso i)⟩
    have hbounded : ∀ w : Fin G.r → G.Ω,
        ∃ p : FieldPoly n G.Ω, p.totalDegree ≤ C*L ∧
          (fun i => MvPolynomial.eval (G.points i) p) = w := by
      intro w
      let values := Function.extend G.points w (fun _ => 0)
      obtain ⟨p, hp, heval⟩ := hinterpolate G.Ω s
        (fun i => (indices i).image G.points) (fun i => G.equations (E i))
        bounds hfiberHyp S (generic_fiber_lists_cover G indices hcover)
        values (fun _ _ => 0)
      refine ⟨p, by rwa [← hsum] at hp, ?_⟩
      funext i
      exact (heval (G.points i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))).1.trans
        (G.points_injective.extend_apply w (fun _ => 0) i)
    obtain ⟨transverse, hdegree, hindependent⟩ := generic_fiber_source_columns G (C*L) hbounded
    refine ⟨C*L, le_rfl, ?_⟩
    intro D hD
    have hlift := poly_hilbert_monomial_lifting (AffineFamily.locus F) k G.r (C*L) D hD
      G.t G.independent (fun j => φ.pullback (MvPolynomial.X j))
      (projection_base_degree φ) transverse hdegree G.ev G.ev_base hindependent
    rw [G.count_degree] at hlift
    exact hlift
  · have hFempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hdeg : AffineFamily.degree F = 0 := by simp [AffineFamily.degree, hFempty]
    refine ⟨0, Nat.zero_le _, ?_⟩
    intro D hD
    simp [hdeg]
theorem poly_hilbert_union_at_L (n : ℕ) :
    ∃ c : ℚ, 0 < c ∧ ∀ (F : AffineFamily.Family n) (k L : ℕ),
      AffineFamily.IsPure F k → 1 ≤ L → FromAffineLists F L →
      c * AffineFamily.degree F * (L : ℚ)^k ≤ (AffineFamily.hilbert F L : ℚ) := by
  obtain ⟨C, hC, hlower⟩ := poly_hilbert_union_lower n
  exact affine_hilbert_at_L_of_shifted (n := n) C hC
    (fun F L => FromAffineLists F L)
    (by
      intro F k L hF hL hlists
      exact hlower F k L hF hL hlists)
theorem poly_hilbert_projective_at_L (n : ℕ) :
    ∃ c : ℚ, 0 < c ∧ ∀ (F : ProjectiveFamily.Family n) (k L : ℕ),
      ProjectiveFamily.IsPure F k → 1 ≤ L → FromProjectiveLists F L →
      c * ProjectiveFamily.degree F * (L : ℚ)^k ≤ (ProjectiveFamily.hilbert F L : ℚ) := by
  obtain ⟨c, hc, hat⟩ := poly_hilbert_union_at_L n
  refine ⟨c, hc, ?_⟩
  intro F k L hF hL hlists
  have hirr : ∀ V ∈ F, V.IsIrreducible := fun V hV => (hF V hV).1
  obtain ⟨ℓ, hℓ, hℓF⟩ := exists_common_linear_chart F hirr
  have hpure := linearSliceFamily_pure F k hF ℓ hℓ hℓF
  have hdefined := linearSliceFamily_lists F L hlists ℓ hℓ hℓF
  have hb := hat (linearSliceFamily F ℓ) k L hpure hL hdefined
  rw [linearSliceFamily_degree F hirr ℓ hℓ hℓF,
    linearSliceFamily_hilbert F hirr ℓ hℓ hℓF L] at hb
  exact hb
private lemma affine_dimension_le_ambient {n : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) : V.dimension ≤ n := by
  letI : V.ideal.IsPrime := hV
  have htrdeg : Algebra.trdeg ℂ (Poly n ⧸ V.ideal) ≤ (n : Cardinal) := by
    have hsurj := Ideal.Quotient.mk_surjective (I := V.ideal)
    have h := trdeg_le_of_surjective (Ideal.Quotient.mkₐ ℂ V.ideal) hsurj
    simpa only [MvPolynomial.trdeg_of_isDomain, Cardinal.mk_fin,
      Cardinal.lift_natCast] using h
  have hdim := OAI.QuarticPowerFree.hilbert_natDegree_eq_trdeg V.ideal
    (OAI.QuarticPowerFree.coordinateHilbert V.ideal)
    (OAI.QuarticPowerFree.coordinateHilbert_eventually V.ideal)
  have hle : (V.dimension : Cardinal) ≤ (n : Cardinal) := by
    change ((OAI.QuarticPowerFree.coordinateHilbert V.ideal).natDegree : Cardinal) ≤ _
    rw [hdim]
    exact htrdeg
  exact_mod_cast hle
theorem poly_envelope_lower (n : ℕ) :
    ∃ c : ℚ, 0 < c ∧ ∀ (F : AffineFamily.Family n) (L : ℕ),
      1 ≤ L → AffineFamily.ComponentsDefinedInDegree F L →
      c * affineWeightedDegree F L ≤ (AffineFamily.hilbert F L : ℚ) := by
  obtain ⟨c₀, hc₀, hatL⟩ := poly_hilbert_at_L n
  let c : ℚ := c₀ / (n + 1 : ℚ)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  refine ⟨c, hc, ?_⟩
  intro F L hL hdefined
  obtain ⟨E, hE, hcomponents⟩ := hdefined
  let part (k : ℕ) : AffineFamily.Family n := F.filter fun V => V.dimension = k
  have hdim_le (V : AffineVariety n) (hV : V ∈ F) : V.dimension ≤ n := by
    exact affine_dimension_le_ambient V (hcomponents V hV).isPrime
  have hmaps (V : AffineVariety n) (hV : V ∈ F) :
      V.dimension ∈ Finset.range (n + 1) := by
    simp only [Finset.mem_range]
    have hdim := hdim_le V hV
    omega
  have hweight : affineWeightedDegree F L =
      ∑ k ∈ Finset.range (n + 1), AffineFamily.degree (part k) * (L : ℚ)^k := by
    unfold affineWeightedDegree
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [part, AffineFamily.degree]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro V hV'
    have hdim : V.dimension = k := (Finset.mem_filter.mp hV').2
    rw [hdim]
  have hbound (k : ℕ) :
      c₀ * (AffineFamily.degree (part k) * (L : ℚ)^k) ≤
        (AffineFamily.hilbert F L : ℚ) := by
    have hpure : AffineFamily.IsPure (part k) k := by
      intro V hV
      obtain ⟨hVF, hdim⟩ := Finset.mem_filter.mp hV
      exact ⟨(hcomponents V hVF).isPrime, hdim⟩
    have hdefinedPart : AffineFamily.ComponentsDefinedInDegree (part k) L := by
      refine ⟨E, hE, ?_⟩
      intro V hV
      exact hcomponents V (Finset.mem_filter.mp hV).1
    have hat := hatL (part k) k L hpure hL hdefinedPart
    have hsub : (AffineFamily.locus (part k)).Subvariety (AffineFamily.locus F) := by
      change (⨅ V ∈ F, V.ideal).radical ≤ (⨅ V ∈ part k, V.ideal).radical
      apply Ideal.radical_mono
      intro f hf
      simp only [Ideal.mem_iInf] at hf ⊢
      intro V hV
      exact hf V (Finset.mem_filter.mp hV).1
    have hmono := AffineVariety.hilbert_mono (AffineFamily.locus (part k))
      (AffineFamily.locus F) hsub L
    calc
      c₀ * (AffineFamily.degree (part k) * (L : ℚ)^k) =
          c₀ * AffineFamily.degree (part k) * (L : ℚ)^k := by ring
      _ ≤ (AffineFamily.hilbert (part k) L : ℚ) := hat
      _ ≤ (AffineFamily.hilbert F L : ℚ) := by exact_mod_cast hmono
  have hsum :
      ∑ k ∈ Finset.range (n + 1),
          c₀ * (AffineFamily.degree (part k) * (L : ℚ)^k) ≤
        ∑ _k ∈ Finset.range (n + 1), (AffineFamily.hilbert F L : ℚ) := by
    apply Finset.sum_le_sum
    intro k hk
    exact hbound k
  have htotal : c₀ * affineWeightedDegree F L ≤
      (n + 1 : ℚ) * (AffineFamily.hilbert F L : ℚ) := by
    calc
      c₀ * affineWeightedDegree F L =
          ∑ k ∈ Finset.range (n + 1),
            c₀ * (AffineFamily.degree (part k) * (L : ℚ)^k) := by
              rw [hweight, Finset.mul_sum]
      _ ≤ ∑ _k ∈ Finset.range (n + 1), (AffineFamily.hilbert F L : ℚ) := hsum
      _ = (n + 1 : ℚ) * (AffineFamily.hilbert F L : ℚ) := by simp
  calc
    c * affineWeightedDegree F L =
        (c₀ * affineWeightedDegree F L) / (n + 1 : ℚ) := by
          dsimp [c]
          ring
    _ ≤ (AffineFamily.hilbert F L : ℚ) :=
      (div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using htotal)
private lemma projective_dimension_le_ambient {n : ℕ} (hn : 0 < n)
    (V : ProjectiveVariety n) : V.dimension ≤ n := by
  have hσ : 0 < Fintype.card (Fin n) := by simpa using hn
  obtain ⟨p, htail, hdeg⟩ :=
    OAI.PiExponentJets.W64.exists_homogeneous_hilbert_polynomial_degree_le
      (Fin n) hσ V.ideal V.isHomogeneous
  obtain ⟨N, hN⟩ := htail
  obtain ⟨NV, hNV⟩ := V.hilbert_eventually
  have heq : p = V.hilbertPolynomial := by
    apply OAI.PiExponentJets.W22.polynomial_eq_of_nat_tail p V.hilbertPolynomial
      (max N NV)
    intro D hD
    calc
      p.eval (D : ℚ) = (V.hilbert D : ℚ) := by
        exact (hN D (by omega)).symm
      _ = V.hilbertPolynomial.eval (D : ℚ) := hNV D (by omega)
  have hdim : V.dimension ≤ Fintype.card (Fin n) - 1 := by
    change V.hilbertPolynomial.natDegree ≤ _
    rw [← heq]
    exact hdeg
  have hn' : Fintype.card (Fin n) - 1 ≤ n := by simp
  exact hdim.trans hn'
theorem poly_envelope_projective_lower (n : ℕ) :
    ∃ c : ℚ, 0 < c ∧ ∀ (F : ProjectiveFamily.Family n) (L : ℕ),
      1 ≤ L → ProjectiveFamily.ComponentsDefinedInDegree F L →
      c * projectiveWeightedDegree F L ≤ (ProjectiveFamily.hilbert F L : ℚ) := by
  obtain ⟨c₀, hc₀, hatL⟩ := poly_hilbert_projective_at_L n
  let c : ℚ := c₀ / (n + 1 : ℚ)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  refine ⟨c, hc, ?_⟩
  intro F L hL hdefined
  obtain ⟨E, hE, hcomponents⟩ := hdefined
  by_cases hn : 0 < n
  · let part (k : ℕ) : ProjectiveFamily.Family n := F.filter fun V => V.dimension = k
    have hdim_le (V : ProjectiveVariety n) (hV : V ∈ F) : V.dimension ≤ n :=
      projective_dimension_le_ambient hn V
    have hmaps (V : ProjectiveVariety n) (hV : V ∈ F) :
        V.dimension ∈ Finset.range (n + 1) := by
      simp only [Finset.mem_range]
      have hdim := hdim_le V hV
      omega
    have hweight : projectiveWeightedDegree F L =
        ∑ k ∈ Finset.range (n + 1),
          ProjectiveFamily.degree (part k) * (L : ℚ)^k := by
      unfold projectiveWeightedDegree
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [part, ProjectiveFamily.degree]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro V hV'
      have hdim : V.dimension = k := (Finset.mem_filter.mp hV').2
      rw [hdim]
    have hbound (k : ℕ) :
        c₀ * (ProjectiveFamily.degree (part k) * (L : ℚ)^k) ≤
          (ProjectiveFamily.hilbert F L : ℚ) := by
      have hpure : ProjectiveFamily.IsPure (part k) k := by
        intro V hV
        obtain ⟨hVF, hdim⟩ := Finset.mem_filter.mp hV
        exact ⟨(hcomponents V hVF).isPrime, hdim⟩
      have hdefinedPart : ProjectiveFamily.ComponentsDefinedInDegree (part k) L := by
        refine ⟨E, hE, ?_⟩
        intro V hV
        exact hcomponents V (Finset.mem_filter.mp hV).1
      have hlists : FromProjectiveLists (part k) L := by
        refine ⟨1, fun _ => part k, fun _ => L, ?_⟩
        constructor
        · intro i
          exact ⟨hL, hdefinedPart⟩
        constructor
        · intro V
          simp
        · simp
      have hat := hatL (part k) k L hpure hL hlists
      let H := ProjectiveFamily.locus F
      let Hk := ProjectiveFamily.locus (part k)
      have hpointsSubset : Hk.points ⊆ H.points := by
        intro p hp
        rw [ProjectiveFamily.points_locus] at hp
        rcases Set.mem_iUnion.mp hp with ⟨V, hVk⟩
        rcases Set.mem_iUnion.mp hVk with ⟨hVk, hpV⟩
        rw [ProjectiveFamily.points_locus]
        exact Set.mem_iUnion.mpr ⟨V, Set.mem_iUnion.mpr
          ⟨(Finset.mem_filter.mp hVk).1, hpV⟩⟩
      have hI : H.ideal ≤ Hk.ideal := by
        rw [← ProjectiveVariety.vanishingIdeal_points H,
          ← ProjectiveVariety.vanishingIdeal_points Hk]
        have hrep : ProjectiveVariety.nonzeroRepresentatives Hk.points ⊆
            ProjectiveVariety.nonzeroRepresentatives H.points := by
          rintro v ⟨hv, hp⟩
          exact ⟨hv, hpointsSubset hp⟩
        exact MvPolynomial.vanishingIdeal_anti_mono (k := ℂ) hrep
      let hfactor := OAI.PiExponentJets.W64.quotientSectionFactor
        H.ideal Hk.ideal hI L
      have hsurj := OAI.PiExponentJets.W64.quotientSectionFactor_surjective
        H.ideal Hk.ideal hI L
      have hmonoNat :
          Module.finrank ℂ (Hk.restrictionSpace L) ≤
            Module.finrank ℂ (H.restrictionSpace L) := by
        have h := hfactor.finrank_range_le
        have hsurj' : Function.Surjective hfactor := by simpa [hfactor] using hsurj
        have hrange : LinearMap.range hfactor = ⊤ := LinearMap.range_eq_top.mpr hsurj'
        rw [hrange, finrank_top] at h
        exact h
      have hmono :
          (ProjectiveFamily.hilbert (part k) L : ℚ) ≤
            (ProjectiveFamily.hilbert F L : ℚ) := by
        exact_mod_cast hmonoNat
      calc
        c₀ * (ProjectiveFamily.degree (part k) * (L : ℚ)^k) =
            c₀ * ProjectiveFamily.degree (part k) * (L : ℚ)^k := by ring
        _ ≤ (ProjectiveFamily.hilbert (part k) L : ℚ) := hat
        _ ≤ (ProjectiveFamily.hilbert F L : ℚ) := hmono
    have hsum :
        ∑ k ∈ Finset.range (n + 1),
            c₀ * (ProjectiveFamily.degree (part k) * (L : ℚ)^k) ≤
          ∑ _k ∈ Finset.range (n + 1),
            (ProjectiveFamily.hilbert F L : ℚ) := by
      apply Finset.sum_le_sum
      intro k hk
      exact hbound k
    have htotal : c₀ * projectiveWeightedDegree F L ≤
        (n + 1 : ℚ) * (ProjectiveFamily.hilbert F L : ℚ) := by
      calc
        c₀ * projectiveWeightedDegree F L =
            ∑ k ∈ Finset.range (n + 1),
              c₀ * (ProjectiveFamily.degree (part k) * (L : ℚ)^k) := by
                rw [hweight, Finset.mul_sum]
        _ ≤ ∑ _k ∈ Finset.range (n + 1),
              (ProjectiveFamily.hilbert F L : ℚ) := hsum
        _ = (n + 1 : ℚ) * (ProjectiveFamily.hilbert F L : ℚ) := by simp
    calc
      c * projectiveWeightedDegree F L =
          (c₀ * projectiveWeightedDegree F L) / (n + 1 : ℚ) := by
            dsimp [c]
            ring
      _ ≤ (ProjectiveFamily.hilbert F L : ℚ) :=
        (div_le_iff₀ (by positivity)).2 (by simpa [mul_comm] using htotal)
  · have hn0 : n = 0 := by omega
    subst n
    have hEmpty : F = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro V hV
      have hprime : V.ideal.IsPrime := (hcomponents V hV).isPrime
      have hsat : (1 : Poly 0) ∈ V.ideal := by
        apply V.isSaturated
        intro i
        exact Fin.elim0 i
      exact hprime.ne_top ((Ideal.eq_top_iff_one V.ideal).mpr hsat)
    simp [projectiveWeightedDegree, hEmpty]
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.RegularityGenericVectorSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
theorem regularity_matrix_le_rank_minor {a n q : ℕ} {Ω : Type*} [Field Ω]
    (A : Matrix (Fin a) (Fin n) Ω) (hrank : q ≤ A.rank) :
    ∃ (rows : Fin q ↪ Fin a) (cols : Fin q ↪ Fin n),
      Matrix.det (A.submatrix rows cols) ≠ 0 := by
  obtain ⟨κ, r, hr, hspan, hli⟩ := exists_linearIndependent' Ω A.row
  letI := Fintype.ofInjective r hr
  have hcard : Fintype.card κ = A.rank := by
    rw [Matrix.rank_eq_finrank_span_row, ← hspan, finrank_span_eq_card hli]
  let e : Fin A.rank ≃ κ := Fintype.equivOfCardEq (by simpa using hcard.symm)
  let rows : Fin q ↪ Fin a :=
    ⟨fun i => r (e (Fin.castLE hrank i)), hr.comp (e.injective.comp (Fin.castLE_injective _))⟩
  let B : Matrix (Fin q) (Fin n) Ω := A.submatrix rows id
  have hBli : LinearIndependent Ω B.row :=
    (hli.comp e e.injective).comp (Fin.castLE hrank) (Fin.castLE_injective _)
  have hB : B.rank = q := by
    rw [Matrix.rank_eq_finrank_span_row, finrank_span_eq_card hBli]
    simp
  have htop : Submodule.span Ω (Set.range B.transpose.row) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank_eq_finrank_span_row, Matrix.rank_transpose, hB]
    simp
  obtain ⟨c, hc, hdet⟩ := OAI.QuarticPowerFree.exists_nonsingular_rows_of_span_eq_top
    B.transpose htop
  refine ⟨rows, ⟨c, hc⟩, ?_⟩
  have heq : (fun i j => B.transpose (c i) j) = (A.submatrix rows c).transpose := rfl
  rw [heq, Matrix.det_transpose] at hdet
  exact hdet
theorem regularity_generic_rank_of_minor {n : ℕ} (F : AffineFamily.Family n)
    (V : AffineVariety n) (hV : V ∈ F) (k D : ℕ) (hk : k ≤ n)
    (hF : AffineFamily.IsPure F k) (E : List (Poly n))
    (hE : ∀ f ∈ E, f ∈ (AffineFamily.locus F).ideal ∧ f.totalDegree ≤ D)
    (hspan : ∀ f : Poly n, f ∈ (AffineFamily.locus F).ideal → f.totalDegree ≤ D →
      f ∈ Submodule.span ℂ {f | f ∈ E})
    (m : Poly n) (hm : m ∈ jacobianMinors E (n-k)) (hnot : m ∉ V.ideal) :
    GenericJacobianRank F V D k := by
  refine ⟨m, hnot, ?_⟩
  intro x hx hxg
  have hxf : x ∈ (AffineFamily.locus F).points :=
    fun f hf => hx f (affineFamily_locus_ideal_le F V hV hf)
  obtain ⟨_, hsmooth, hlocal, _⟩ := request_pure_family_jacobian_germ F k hk hF E
    (fun f hf => (hE f hf).1) x hxf ⟨m, hm, hxg⟩
  have htangent : (equationLocus E).tangentSpace x ≤ boundedJacobianKernel F D x := by
    intro v hv
    rw [boundedJacobianKernel, Submodule.mem_iInf]
    intro f
    have hspanle : Submodule.span ℂ {f : Poly n | f ∈ E} ≤
        (equationLocus E).ideal.restrictScalars ℂ := by
      apply Submodule.span_le.mpr
      intro p hp
      exact Ideal.le_radical (Ideal.subset_span hp)
    have hf : f.val ∈ (equationLocus E).ideal := hspanle (hspan _ f.property.1 f.property.2)
    change v ∈ ⨅ f : (equationLocus E).ideal, LinearMap.ker (differential f.val x) at hv
    rw [Submodule.mem_iInf] at hv
    exact hv ⟨f.val, hf⟩
  have hlow : k ≤ Module.finrank ℂ (boundedJacobianKernel F D x) := by
    have hdim : Module.finrank ℂ ((equationLocus E).tangentSpace x) = k :=
      hsmooth.2.trans hlocal
    rw [← hdim]
    exact Submodule.finrank_mono htangent
  obtain ⟨rows, cols, rfl⟩ := hm
  let A := evaluatedJacobian E x
  have hdet : (A.submatrix rows cols).det ≠ 0 := by
    have he : (MvPolynomial.eval x).mapMatrix ((jacobian E).submatrix rows cols) =
        A.submatrix rows cols := by ext i j; rfl
    rwa [(MvPolynomial.eval x).map_det, he] at hxg
  have hrank : n-k ≤ A.rank := by
    have h := Matrix.rank_submatrix_le A rows cols
    rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at h
    exact h
  have hdim := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  change A.rank + Module.finrank ℂ (LinearMap.ker A.mulVecLin) =
    Module.finrank ℂ (Point n) at hdim
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  have hlowker : k ≤ Module.finrank ℂ (LinearMap.ker A.mulVecLin) := by
    rw [evaluatedJacobian_kernel F D E hE hspan x]
    exact hlow
  have heq : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = k := by omega
  rwa [evaluatedJacobian_kernel F D E hE hspan x] at heq
theorem regularity_bad_generic_sheet_vector {n k : ℕ} (F : AffineFamily.Family n)
    (hF : AffineFamily.IsPure F k) (hk : k ≤ n) (D : ℕ)
    (V : AffineVariety n) (hV : V ∈ F) (hbad : ¬ GenericJacobianRank F V D k)
    (φ : AffineProjection n k)
    (Ω : Type*) [Field Ω] [Algebra ℂ Ω] (t : Fin k → Ω)
    (x : affineFiberOver V φ t) :
    ∃ v : FieldPoint n Ω, v ≠ 0 ∧
      (∀ j, fieldDirectionalDerivative x.val v
        (MvPolynomial.map (algebraMap ℂ Ω) (φ.pullback (MvPolynomial.X j))) = 0) ∧
      ∀ f : Poly n, f ∈ (AffineFamily.locus F).ideal → f.totalDegree ≤ D →
        fieldDirectionalDerivative x.val v (MvPolynomial.map (algebraMap ℂ Ω) f) = 0 := by
  obtain ⟨E, hE, hspan⟩ := bounded_equation_list F D
  let A : Matrix (Fin E.length) (Fin n) Ω :=
    fun i j => MvPolynomial.aeval x.val (MvPolynomial.pderiv j (E.get i))
  have hrank : A.rank < n-k := by
    by_contra h
    have hge : n-k ≤ A.rank := Nat.le_of_not_gt h
    obtain ⟨rows, cols, hdet⟩ := regularity_matrix_le_rank_minor A hge
    let m := ((jacobian E).submatrix rows cols).det
    have hm : m ∈ jacobianMinors E (n-k) := ⟨rows, cols, rfl⟩
    have hmeval : MvPolynomial.aeval x.val m ≠ 0 := by
      have he : MvPolynomial.aeval x.val m = (A.submatrix rows cols).det :=
        OAI.QuarticPowerFree.aeval_jacobian_det x.val cols (fun i => E.get (rows i))
      rw [he]
      exact hdet
    have hnot : m ∉ V.ideal := by
      intro hmV
      exact hmeval (x.property.1 m hmV)
    exact hbad (regularity_generic_rank_of_minor F V hV k D hk hF E hE hspan m hm hnot)
  let B : (Fin n → Ω) →ₗ[Ω] (Fin k → Ω) := LinearMap.pi
    (fun j => ∑ i : Fin n,
      MvPolynomial.aeval x.val (MvPolynomial.pderiv i (φ.pullback (MvPolynomial.X j))) •
        LinearMap.proj i)
  have hA := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  have hB := LinearMap.finrank_range_add_finrank_ker B
  have hBrange : Module.finrank Ω (LinearMap.range B) ≤ k := by
    simpa using Submodule.finrank_le (LinearMap.range B)
  have hinf : LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B ≠ ⊥ := by
    intro hzero
    have hdis : Disjoint (LinearMap.ker A.mulVecLin) (LinearMap.ker B) :=
      disjoint_iff.mpr hzero
    have hdim := Submodule.finrank_add_finrank_le_of_disjoint hdis
    change A.rank + _ = _ at hA
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hA hB hdim
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  refine ⟨v, hv0, ?_, ?_⟩
  · intro j
    have hvB := congrFun (LinearMap.mem_ker.mp hv.2) j
    rw [fieldDirectionalDerivative_map]
    simpa only [B, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.proj_apply, smul_eq_mul, mul_comm, Pi.zero_apply] using hvB
  · intro f hf hd
    let T : Poly n →ₗ[ℂ] Ω :=
      ((fieldDirectionalDerivative x.val v).restrictScalars ℂ).comp
        (MvPolynomial.mapAlgHom (Algebra.ofId ℂ Ω)).toLinearMap
    have hzero : ∀ i : Fin E.length, T (E.get i) = 0 := by
      intro i
      have hi := congrFun (LinearMap.mem_ker.mp hv.1) i
      change fieldDirectionalDerivative x.val v (MvPolynomial.map (algebraMap ℂ Ω) (E.get i)) = 0
      rw [fieldDirectionalDerivative_map]
      change (∑ j, A i j * v j) = 0 at hi
      simpa only [A, mul_comm] using hi
    have hle : Submodule.span ℂ {f : Poly n | f ∈ E} ≤ LinearMap.ker T := by
      apply Submodule.span_le.mpr
      intro f hf
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hf
      exact hzero i
    exact hle (hspan f hf hd)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.RegularitySheetSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
theorem regularity_component_generic_fiber_lists {n k s : ℕ}
    (F : AffineFamily.Family n) (hF : AffineFamily.IsPure F k)
    (φ : AffineProjection n k)
    (hnorm : ∀ V ∈ F, FiniteAffineProjection φ V ∧ ∃ r : ℕ,
      (r : ℚ) = V.degree ∧ φ.GenericallyFiniteOfDegree V r)
    (lists : Fin s → AffineFamily.Family n)
    (hunion : ∀ V, V ∈ F ↔ ∃ i, V ∈ lists i)
    (E : Fin s → Set (Poly n))
    (hcomponents : ∀ i, ∀ V ∈ lists i, V.IsComponentOf (Ideal.span (E i))) :
    ∃ (G : ComponentGenericFiber F φ) (indices : Fin s → Finset (Fin G.r)),
      (∀ j : Fin G.r, ∃ V ∈ F, G.points j ∈ affineFiberOver V φ G.t) ∧
      (∀ j : Fin G.r, ∃ i, j ∈ indices i) ∧
      ∀ i, ∀ j ∈ indices i,
        pointIdealOver (G.points j) ∈ (Ideal.span (G.equations (E i))).minimalPrimes := by
  obtain ⟨G, hG⟩ := componentGenericFiber_with_components F hF φ hnorm
  let indices (i : Fin s) : Finset (Fin G.r) := Finset.univ.filter
    (fun j => ∃ V ∈ lists i, G.points j ∈ affineFiberOver V φ G.t)
  refine ⟨G, indices, hG, ?_, ?_⟩
  · intro j
    obtain ⟨V, hV, hx⟩ := hG j
    obtain ⟨i, hi⟩ := (hunion V).mp hV
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ j, V, hi, hx⟩⟩
  · intro i j hj
    obtain ⟨V, hV, hx⟩ := (Finset.mem_filter.mp hj).2
    have hVF : V ∈ F := (hunion V).mpr ⟨i, hV⟩
    exact affineFiberOver_minimalPrime V φ (hnorm V hVF).1 (E i)
      (hcomponents i V hV) G.Ω G.t G.independent ⟨G.points j, hx⟩
theorem regularity_subfamily_sheet_indices {n k : ℕ} (F bad : AffineFamily.Family n)
    (hF : AffineFamily.IsPure F k) (hbad : bad ⊆ F) (φ : AffineProjection n k)
    (hnorm : ∀ V ∈ F, FiniteAffineProjection φ V ∧ ∃ r : ℕ,
      (r : ℚ) = V.degree ∧ φ.GenericallyFiniteOfDegree V r)
    (G : ComponentGenericFiber F φ)
    (hG : ∀ j : Fin G.r, ∃ V ∈ F, G.points j ∈ affineFiberOver V φ G.t) :
    ∃ (b : ℕ) (selected : Fin b ↪ Fin G.r), (b : ℚ) = AffineFamily.degree bad ∧
      ∀ j : Fin b, ∃ V ∈ bad, G.points (selected j) ∈ affineFiberOver V φ G.t := by
  obtain ⟨S, hS, hScard⟩ := affineFamily_genericFiber_finset F hF φ hnorm
    G.Ω G.t G.independent
  obtain ⟨B, hB, hBcard⟩ := affineFamily_genericFiber_finset bad
    (fun V hV => hF V (hbad hV)) φ (fun V hV => hnorm V (hbad hV))
    G.Ω G.t G.independent
  let U : Finset (FieldPoint n G.Ω) := Finset.univ.image G.points
  have hUS : U ⊆ S := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hS _).mpr (hG j)
  have hUcard : U.card = G.r := by
    simp only [U, Finset.card_image_of_injective _ G.points_injective, Finset.card_univ,
      Fintype.card_fin]
  have hSnum : S.card = G.r := by
    exact_mod_cast hScard.trans G.count_degree.symm
  have hUS_eq : U = S := Finset.eq_of_subset_of_card_le hUS (by omega)
  have hBU : B ⊆ U := by
    intro x hx
    obtain ⟨V, hV, hxV⟩ := (hB x).mp hx
    rw [hUS_eq]
    exact (hS x).mpr ⟨V, hbad hV, hxV⟩
  let indices : Finset (Fin G.r) := Finset.univ.filter (fun j => G.points j ∈ B)
  have himage : indices.image G.points = B := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hj).2
    · intro hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (hBU hx)
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hx⟩, rfl⟩
  have hindicescard : indices.card = B.card := by
    rw [← himage, Finset.card_image_of_injective _ G.points_injective]
  let e : Fin indices.card ≃ indices := indices.equivFin.symm
  let selected : Fin indices.card ↪ Fin G.r :=
    ⟨fun j => (e j).val, Subtype.val_injective.comp e.injective⟩
  refine ⟨indices.card, selected, ?_, ?_⟩
  · rw [hindicescard]
    exact hBcard
  · intro j
    exact (hB _).mp ((Finset.mem_filter.mp (e j).property).2)
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.RegularityBoundSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped BigOperators Classical
theorem regularity_augmented_lower (n : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (F : AffineFamily.Family n) (k L D : ℕ),
      k ≤ n → AffineFamily.IsPure F k → 1 ≤ L → FromAffineLists F L → C*L ≤ D →
      ∃ bad : AffineFamily.Family n, bad ⊆ F ∧
        (∀ V ∈ F, V ∉ bad → GenericJacobianRank F V D k) ∧
        (AffineFamily.degree F + AffineFamily.degree bad) *
          ((D-C*L+k).choose k : ℚ) ≤ (AffineFamily.hilbert F D : ℚ) := by
  obtain ⟨C, hC, hinterpolate⟩ := poly_union_interpolation n
  refine ⟨C, hC, ?_⟩
  intro F k L D hk hF hL hlists hD
  let bad : AffineFamily.Family n := F.filter (fun V => ¬ GenericJacobianRank F V D k)
  have hbadsub : bad ⊆ F := Finset.filter_subset _ _
  obtain ⟨φ, _, hnorm⟩ := poly_hilbert_normalization F k hk hF
  obtain ⟨s, lists, bounds, hdefined, hunion, hsum⟩ := hlists
  choose E hdegree hcomponents using fun i => (hdefined i).2
  obtain ⟨G, indices, hG, hcover, hiso⟩ := regularity_component_generic_fiber_lists
    F hF φ hnorm lists hunion E hcomponents
  obtain ⟨b, selected, hb, hselected⟩ := regularity_subfamily_sheet_indices
    F bad hF hbadsub φ hnorm G hG
  have hdirections : ∀ i : Fin b, ∃ v : FieldPoint n G.Ω, v ≠ 0 ∧
      (∀ j, fieldDirectionalDerivative (G.points (selected i)) v
        (MvPolynomial.map (algebraMap ℂ G.Ω) (φ.pullback (MvPolynomial.X j))) = 0) ∧
      ∀ f : Poly n, f ∈ (AffineFamily.locus F).ideal → f.totalDegree ≤ D →
        fieldDirectionalDerivative (G.points (selected i)) v
          (MvPolynomial.map (algebraMap ℂ G.Ω) f) = 0 := by
    intro i
    obtain ⟨V, hV, hx⟩ := hselected i
    have hVF := (Finset.mem_filter.mp hV).1
    have hVbad := (Finset.mem_filter.mp hV).2
    exact regularity_bad_generic_sheet_vector F hF hk D V hVF hVbad φ G.Ω G.t
      ⟨G.points (selected i), hx⟩
  choose directions hdir using hdirections
  let S := Finset.univ.image G.points
  have hfiberHyp (i : Fin s) : 1 ≤ bounds i ∧
      (∀ f ∈ G.equations (E i), f.totalDegree ≤ bounds i) ∧
      IsolatedPoints (G.equations (E i)) ((indices i).image G.points) :=
    ⟨(hdefined i).1,
      generic_fiber_equations_degree G (E i) (bounds i) (hdefined i).1 (hdegree i),
      generic_fiber_isolated_sublist G (E i) (indices i) (hiso i)⟩
  have hjets : ∀ (values : FieldPoint n G.Ω → G.Ω)
      (derivatives : FieldPoint n G.Ω → Fin n → G.Ω),
      ∃ p : FieldPoly n G.Ω, p.totalDegree ≤ C*L ∧
        ∀ z ∈ S, MvPolynomial.eval z p = values z ∧
          ∀ j, MvPolynomial.eval z (MvPolynomial.pderiv j p) = derivatives z j := by
    intro values derivatives
    obtain ⟨p, hp, hjet⟩ := hinterpolate G.Ω s
      (fun i => (indices i).image G.points) (fun i => G.equations (E i))
      bounds hfiberHyp S (generic_fiber_lists_cover G indices hcover) values derivatives
    exact ⟨p, by rwa [← hsum] at hp, hjet⟩
  have hsurj := augmentedFieldEvaluation_surjective G.points G.points_injective selected
    selected.injective directions (fun i => (hdir i).1) (C*L) hjets
  obtain ⟨transverse, htransverse, hLI⟩ := augmentedComplexEvaluation_monomial_columns
    G.points selected directions (C*L) hsurj
  let psi := augmentedComplexEvaluation G.points selected directions
  have hkernel : ∀ f : Poly n, f ∈ (AffineFamily.locus F).ideal →
      f.totalDegree ≤ D → psi f = 0 := by
    intro f hf hd
    have heval : G.ev (Ideal.Quotient.mk (AffineFamily.locus F).ideal f) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [psi, augmentedComplexEvaluation_apply, augmentedFieldEvaluation,
        LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left, Pi.zero_apply]
      rw [← MvPolynomial.eval₂_eq_eval_map, ← G.ev_coordinates]
      exact congrFun heval i
    · simp only [psi, augmentedComplexEvaluation_apply, augmentedFieldEvaluation,
        LinearMap.coe_mk, AddHom.coe_mk, Fin.append_right, Pi.zero_apply]
      exact (hdir i).2.2 f hf hd
  have hbase : ∀ i j, MvPolynomial.aeval (G.points i)
      (φ.pullback (MvPolynomial.X j)) = G.t j := by
    intro i j
    exact (G.ev_coordinates (φ.pullback (MvPolynomial.X j)) i).symm.trans
      (congrFun (G.ev_base j) i)
  have hlift := regularity_linear_monomial_lifting (AffineFamily.locus F) k (G.r+b)
    (C*L) D hD G.t G.independent (fun j => φ.pullback (MvPolynomial.X j))
    (projection_base_degree φ) transverse htransverse psi hkernel
    (augmentedComplexEvaluation_base_mul G.points selected directions
      (fun j => φ.pullback (MvPolynomial.X j)) G.t hbase (fun i => (hdir i).2.1)) hLI
  rw [Nat.cast_add, G.count_degree, hb] at hlift
  refine ⟨bad, hbadsub, ?_, hlift⟩
  intro V hV hnot
  by_contra h
  exact hnot (Finset.mem_filter.mpr ⟨hV, h⟩)
theorem regularity_exceptional_degree_proof (n : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (F : AffineFamily.Family n) (k L D : ℕ),
      k ≤ n → AffineFamily.IsPure F k → 1 ≤ L → FromAffineLists F L → C*L ≤ D →
      ∃ bad : AffineFamily.Family n, bad ⊆ F ∧
        AffineFamily.degree bad ≤ (C : ℚ) * AffineFamily.degree F * (L : ℚ) / (D : ℚ) ∧
        ∀ V ∈ F, V ∉ bad → GenericJacobianRank F V D k := by
  obtain ⟨J, hJ, hjets⟩ := regularity_augmented_lower n
  obtain ⟨B, hB, hbinomial⟩ := poly_regularity_binomial_loss_proof n
  let C := (B+2)*J
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro F k L D hk hF hL hlists hD
  have h2JL : 2*(J*L) ≤ D := by
    have hC2 : 2*J ≤ C := Nat.mul_le_mul_right J (by omega)
    have h := (Nat.mul_le_mul_right L hC2).trans hD
    simpa only [Nat.mul_assoc] using h
  have hJL : J*L ≤ D := by omega
  have hDpos : 1 ≤ D := by nlinarith
  obtain ⟨bad, hbad, hgood, hlower⟩ := hjets F k L D hk hF hL hlists hJL
  have hnonneg (G : AffineFamily.Family n) (hG : G ⊆ F) : 0 ≤ AffineFamily.degree G := by
    dsimp only [AffineFamily.degree]
    apply Finset.sum_nonneg
    intro V hV
    have hp := (hF V (hG hV)).1
    exact le_trans (by decide : (0 : ℚ) ≤ 1) (AffineVariety.one_le_degree V hp.ne_top)
  have hloss := hbinomial k (J*L) D (AffineFamily.degree F) (AffineFamily.degree bad)
    hk hDpos h2JL (hnonneg F (by rfl)) (hnonneg bad hbad)
    (hlower.trans (poly_hilbert_upper F k hF D))
  refine ⟨bad, hbad, hloss.trans ?_, hgood⟩
  have hBC : (B : ℚ)*(J : ℚ) ≤ (C : ℚ) := by
    exact_mod_cast (Nat.mul_le_mul_right J (show B ≤ B+2 by omega))
  calc
    (B : ℚ) * AffineFamily.degree F * ((J*L : ℕ) : ℚ) / (D : ℚ) =
        ((B : ℚ)*(J : ℚ)) * AffineFamily.degree F * (L : ℚ) / (D : ℚ) := by
      rw [Nat.cast_mul]
      ring
    _ ≤ (C : ℚ) * AffineFamily.degree F * (L : ℚ) / (D : ℚ) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right hBC (hnonneg F (by rfl))
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.AlgebraicFieldFiberSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical TensorProduct
theorem finite_etale_domain_field_hom_count (R B K : Type*)
    [CommRing R] [IsDomain R] [CommRing B] [IsDomain B] [Algebra R B]
    [Module.Finite R B] [Module.IsTorsionFree R B] [Algebra.Etale R B]
    [Field K] [Algebra R K] [IsAlgClosed K] :
    0 < Module.finrank R B ∧ Finite (B →ₐ[R] K) ∧
      Nat.card (B →ₐ[R] K) = Module.finrank R B := by
  obtain ⟨hf, hc⟩ := finite_etale_closed_algHom_count K (K ⊗[R] B)
  let e := (AlgHom.liftEquiv R K B K).symm
  letI := hf
  haveI : Finite (B →ₐ[R] K) := Finite.of_equiv _ e
  exact ⟨Module.finrank_pos, inferInstance,
    (Nat.card_congr e.symm).trans (hc.trans (finite_flat_domain_field_finrank R B K))⟩
def localized_base_field_hom_equiv (R B Rg Bg K : Type*)
    [CommRing R] [CommRing B] [CommRing Rg] [CommRing Bg] [Field K]
    [Algebra R B] [Algebra R Rg] [Algebra R Bg] [Algebra B Bg] [Algebra Rg Bg]
    [Algebra R K] [Algebra Rg K]
    [IsScalarTower R B Bg] [IsScalarTower R Rg Bg] [IsScalarTower R Rg K]
    (g : R) [IsLocalization.Away g Rg] [IsLocalization.Away (algebraMap R B g) Bg]
    (hgK : algebraMap R K g ≠ 0) :
    (Bg →ₐ[Rg] K) ≃ (B →ₐ[R] K) := by
  let embed : B →ₐ[R] Bg := IsScalarTower.toAlgHom R B Bg
  let lift (f : B →ₐ[R] K) : Bg →ₐ[R] K := by
    letI := f.toRingHom.toAlgebra
    haveI : IsScalarTower R B K := IsScalarTower.of_algHom f
    exact IsLocalization.Away.liftAlgHom (A := R) (algebraMap R B g)
      (by change IsUnit (f (algebraMap R B g)); rw [f.commutes]; exact isUnit_iff_ne_zero.mpr hgK)
  have hlift (f : B →ₐ[R] K) (b : B) : lift f (algebraMap B Bg b) = f b := by
    dsimp only [lift]
    exact IsLocalization.Away.lift_eq (g := f.toRingHom) (algebraMap R B g)
      (by change IsUnit (f (algebraMap R B g)); rw [f.commutes]; exact isUnit_iff_ne_zero.mpr hgK) b
  let fromPoint (f : B →ₐ[R] K) : Bg →ₐ[Rg] K :=
    { __ := (lift f).toRingHom
      commutes' r := by
        have heq : (lift f).toRingHom.comp (algebraMap Rg Bg) = algebraMap Rg K := by
          apply IsLocalization.ringHom_ext (Submonoid.powers g)
          ext a
          simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply R Rg Bg,
            ← IsScalarTower.algebraMap_apply R Rg K]
          exact (lift f).commutes a
        exact RingHom.congr_fun heq r }
  refine
    { toFun := fun h => (h.restrictScalars R).comp embed
      invFun := fromPoint
      left_inv := ?_
      right_inv := ?_ }
  · intro h
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R B g))
    ext b
    exact hlift _ b
  · intro f
    apply AlgHom.ext
    intro b
    exact hlift f b
theorem algebraic_finiteType_field_hom_fibers (R B : Type*)
    [CommRing R] [IsDomain R] [CharZero R] [IsNoetherianRing R]
    [CommRing B] [IsDomain B] [Algebra R B] [Algebra.FiniteType R B]
    [Algebra.IsAlgebraic R B] [Module.IsTorsionFree R B] :
    ∃ g : R, g ≠ 0 ∧ ∃ r : ℕ, 0 < r ∧
      ∀ (K : Type*) [Field K] [Algebra R K] [IsAlgClosed K],
        algebraMap R K g ≠ 0 → Finite (B →ₐ[R] K) ∧ Nat.card (B →ₐ[R] K) = r := by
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
  refine ⟨g, hg, Module.finrank Rg Bg, Module.finrank_pos, ?_⟩
  intro K _ _ _ hgK
  let hunit : IsUnit (algebraMap R K g) := isUnit_iff_ne_zero.mpr hgK
  letI : Algebra Rg K := (IsLocalization.Away.lift (S := Rg) g hunit).toAlgebra
  haveI : IsScalarTower R Rg K := IsScalarTower.of_algebraMap_eq fun a =>
    (IsLocalization.Away.lift_eq g hunit a).symm
  obtain ⟨_, hfinite, hcard⟩ := finite_etale_domain_field_hom_count Rg Bg K
  let e := localized_base_field_hom_equiv R B Rg Bg K g hgK
  letI := hfinite
  exact ⟨Finite.of_equiv _ e, (Nat.card_congr e.symm).trans hcard⟩
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.RadialConeAlgebraSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
def radialCoordinate {n : ℕ} (p : Point n) (i : Fin n) : Poly n :=
  MvPolynomial.X i - MvPolynomial.C (p i)
theorem radialCoordinate_eval {n : ℕ} (p x : Point n) :
    (fun i => MvPolynomial.aeval x (radialCoordinate p i)) = x - p := by
  funext i
  simp [radialCoordinate]
def radialConePullback {n : ℕ} (V : AffineVariety n) (p : Point n) :
    Poly n →ₐ[ℂ] Polynomial (Poly n ⧸ V.ideal) :=
  GenericFiber.conePullback V.ideal (radialCoordinate p)
theorem radialConePullback_X {n : ℕ} (V : AffineVariety n) (p : Point n) (i : Fin n) :
    radialConePullback V p (MvPolynomial.X i) =
      Polynomial.X * Polynomial.C (Ideal.Quotient.mk V.ideal (radialCoordinate p i)) :=
  GenericFiber.conePullback_X V.ideal (radialCoordinate p) i
theorem radialCone_ker_le_image_ideal {n : ℕ} (V : AffineVariety n) (p : Point n) :
    RingHom.ker (radialConePullback V p) ≤ (radialImage p V).ideal := by
  intro f hf
  rw [RingHom.mem_ker] at hf
  change GenericFiber.conePullback V.ideal (radialCoordinate p) f = 0 at hf
  rw [GenericFiber.conePullback_eq_map] at hf
  change f ∈ MvPolynomial.vanishingIdeal ℂ (ProjectiveVariety.nonzeroRepresentatives
    {z | ∃ x ∈ V.points, ∃ hx : x ≠ p, radialProjection p x hx = z})
  rw [MvPolynomial.mem_vanishingIdeal_iff]
  rintro w ⟨hw, x, hx, hxne, he⟩
  have hcoeff (k : ℕ) : (GenericFiber.scalarPullback (radialCoordinate p) f).coeff k ∈ V.ideal := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have h := congrArg (fun Q : Polynomial (Poly n ⧸ V.ideal) => Q.coeff k) hf
    simpa only [Polynomial.coeff_map, Polynomial.coeff_zero] using h
  have hQ : (GenericFiber.scalarPullback (radialCoordinate p) f).map
      (MvPolynomial.aeval x).toRingHom = 0 := by
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    exact hx _ (hcoeff k)
  have he' : Projectivization.mk ℂ w hw =
      Projectivization.mk ℂ (x-p) (sub_ne_zero.mpr hxne) := he.symm
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp he'
  have h := congrArg (Polynomial.eval t) hQ
  rw [GenericFiber.eval_scalarPullback, radialCoordinate_eval] at h
  simpa only [Polynomial.eval_zero, ← ht] using h
theorem radialImage_ideal_eq_cone_ker {n : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (p : Point n) (hactual : ∃ x ∈ V.points, x ≠ p) :
    (radialImage p V).ideal = RingHom.ker (radialConePullback V p) := by
  obtain ⟨x0, hx0, hx0ne⟩ := hactual
  obtain ⟨i, hi⟩ : ∃ i : Fin n, x0 i ≠ p i := by
    by_contra h
    push_neg at h
    exact hx0ne (funext h)
  let g := radialCoordinate p i
  have hg : g ∉ V.ideal := by
    intro h
    have hz := hx0 g h
    simp only [g, radialCoordinate, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply] at hz
    exact hi (sub_eq_zero.mp hz)
  have hF (x : Point n) (hx : x ∈ V.points) (hxg : MvPolynomial.aeval x g ≠ 0) :
      (fun j => MvPolynomial.aeval x (radialCoordinate p j)) ≠ 0 := by
    intro hz
    exact hxg (congrFun hz i)
  have hker := GenericFiber.image_vanishingIdeal_eq_ker V hV g hg (radialCoordinate p) hF
  apply le_antisymm
  · intro f hf
    change f ∈ RingHom.ker (GenericFiber.conePullback V.ideal (radialCoordinate p))
    rw [← hker]
    change f ∈ MvPolynomial.vanishingIdeal ℂ
      (ProjectiveVariety.nonzeroRepresentatives (GenericFiber.image V g (radialCoordinate p)))
    rw [MvPolynomial.mem_vanishingIdeal_iff]
    rintro w ⟨hw, x, hx, hxg, hcoords, he⟩
    have hxne : x ≠ p := by
      intro heq
      have hz : (fun j => MvPolynomial.aeval x (radialCoordinate p j)) = 0 := by
        rw [radialCoordinate_eval, heq, sub_self]
      exact hcoords hz
    change f ∈ MvPolynomial.vanishingIdeal ℂ (ProjectiveVariety.nonzeroRepresentatives
      {z | ∃ x ∈ V.points, ∃ hx : x ≠ p, radialProjection p x hx = z}) at hf
    apply hf w
    refine ⟨hw, x, hx, hxne, ?_⟩
    simpa only [radialProjection, radialCoordinate_eval] using he
  · exact radialCone_ker_le_image_ideal V p
abbrev RadialConeBase {n : ℕ} (V : AffineVariety n) (p : Point n) :=
  Poly n ⧸ RingHom.ker (radialConePullback V p)
def radialConeInclusion {n : ℕ} (V : AffineVariety n) (p : Point n) :
    RadialConeBase V p →ₐ[ℂ] Polynomial (Poly n ⧸ V.ideal) :=
  Ideal.kerLiftAlg (radialConePullback V p)
theorem radialConeInclusion_injective {n : ℕ} (V : AffineVariety n) (p : Point n) :
    Function.Injective (radialConeInclusion V p) :=
  Ideal.kerLiftAlg_injective (radialConePullback V p)
def radialConeAlgebra {n : ℕ} (V : AffineVariety n) (p : Point n) :
    Algebra (RadialConeBase V p) (Polynomial (Poly n ⧸ V.ideal)) := by
  with_unfolding_all
    exact RingHom.toAlgebra (R := RadialConeBase V p)
      (S := Polynomial (Poly n ⧸ V.ideal)) (radialConeInclusion V p).toRingHom
theorem radialConeInclusion_algebraic {n l : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hd : V.dimension = l) (p : Point n)
    (hactual : ∃ x ∈ V.points, x ≠ p) (himage : (radialImage p V).dimension = l) :
    letI := radialConeAlgebra V p
    Algebra.IsAlgebraic (RadialConeBase V p) (Polynomial (Poly n ⧸ V.ideal)) := by
  letI : V.ideal.IsPrime := hV
  let R := RadialConeBase V p
  let B := Polynomial (Poly n ⧸ V.ideal)
  letI : (RingHom.ker (radialConePullback V p)).IsPrime := RingHom.ker_isPrime _
  letI := radialConeAlgebra V p
  letI : SMul ℂ R := (inferInstance : Algebra ℂ R).toSMul
  haveI : IsScalarTower ℂ R B := by
    refine IsScalarTower.of_algebraMap_eq (R := ℂ) (S := R) (A := B) ?_
    intro c
    change algebraMap ℂ B c = radialConeInclusion V p (algebraMap ℂ R c)
    exact (radialConeInclusion V p).commutes c |>.symm
  haveI : FaithfulSMul R B := (faithfulSMul_iff_algebraMap_injective R B).mpr
    (radialConeInclusion_injective V p)
  obtain ⟨x0, hx0, hx0ne⟩ := hactual
  have hpoints : (radialImage p V).points.Nonempty :=
    ⟨radialProjection p x0 hx0ne, ProjectiveVariety.subset_closure _ ⟨x0, hx0, hx0ne, rfl⟩⟩
  have hR : Algebra.trdeg ℂ R = ((l+1 : ℕ) : Cardinal) := by
    rw [← GenericFiber.affineDimension_eq_trdeg, ← radialImage_ideal_eq_cone_ker V hV p
      ⟨x0, hx0, hx0ne⟩]
    change ((radialImage p V).affineCone.dimension : Cardinal) = _
    rw [ProjectiveVariety.dimension_cone _ hpoints, himage]
  have hB : Algebra.trdeg ℂ B = ((l+1 : ℕ) : Cardinal) := by
    rw [GenericFiber.trdeg_polynomial_quotient]
    change (V.dimension : Cardinal) + 1 = _
    rw [hd, Nat.cast_add, Nat.cast_one]
  exact algebraic_of_equal_finite_trdeg ℂ R B (l+1) hR hB
theorem radialCone_generic_field_hom_count {n l : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hd : V.dimension = l) (p : Point n)
    (hactual : ∃ x ∈ V.points, x ≠ p) (himage : (radialImage p V).dimension = l) :
    letI := radialConeAlgebra V p
    ∃ g : RadialConeBase V p, g ≠ 0 ∧ ∃ r : ℕ, 0 < r ∧
      ∀ (K : Type*) [Field K] [Algebra (RadialConeBase V p) K] [IsAlgClosed K],
        algebraMap (RadialConeBase V p) K g ≠ 0 →
          Finite (Polynomial (Poly n ⧸ V.ideal) →ₐ[RadialConeBase V p] K) ∧
          Nat.card (Polynomial (Poly n ⧸ V.ideal) →ₐ[RadialConeBase V p] K) = r := by
  letI : V.ideal.IsPrime := hV
  let R := RadialConeBase V p
  let B := Polynomial (Poly n ⧸ V.ideal)
  letI : (RingHom.ker (radialConePullback V p)).IsPrime := RingHom.ker_isPrime _
  letI := radialConeAlgebra V p
  letI : SMul ℂ R := (inferInstance : Algebra ℂ R).toSMul
  haveI : IsScalarTower ℂ R B := by
    refine IsScalarTower.of_algebraMap_eq (R := ℂ) (S := R) (A := B) ?_
    intro c
    change algebraMap ℂ B c = radialConeInclusion V p (algebraMap ℂ R c)
    exact (radialConeInclusion V p).commutes c |>.symm
  haveI : Module.IsTorsionFree R B := by
    apply Module.isTorsionFree_iff_algebraMap_injective.mpr
    change Function.Injective (radialConeInclusion V p)
    exact radialConeInclusion_injective V p
  haveI : Algebra.FiniteType R B := Algebra.FiniteType.of_restrictScalars_finiteType ℂ R B
  haveI : Algebra.IsAlgebraic R B := radialConeInclusion_algebraic V hV hd p hactual himage
  haveI : CharZero R := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  exact algebraic_finiteType_field_hom_fibers R B
theorem radial_actual_of_positive_dimension {n l : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hl : 1 ≤ l) (hd : V.dimension = l) (p : Point n) :
    ∃ x ∈ V.points, x ≠ p := by
  letI : V.ideal.IsPrime := hV
  by_contra h
  push Not at h
  obtain ⟨x0, hx0⟩ := V.points_nonempty_of_isIrreducible hV
  have hp : p ∈ V.points := (h x0 hx0) ▸ hx0
  have hpts : V.points = {p} := by
    ext x
    exact ⟨fun hx => Set.mem_singleton_iff.mpr (h x hx), fun hx =>
      (Set.mem_singleton_iff.mp hx) ▸ hp⟩
  let ev : Poly n →ₐ[ℂ] ℂ := MvPolynomial.aeval p
  have hI : V.ideal = RingHom.ker ev := by
    rw [← V.vanishingIdeal_points, hpts]
    ext f
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff, RingHom.mem_ker]
  have hev : Function.Surjective ev := fun c => ⟨MvPolynomial.C c, by simp [ev]⟩
  let e : (Poly n ⧸ RingHom.ker ev) ≃ₐ[ℂ] ℂ := Ideal.quotientKerAlgEquivOfSurjective hev
  have hQ : Algebra.trdeg ℂ (Poly n ⧸ V.ideal) = 0 := by
    rw [hI, e.trdeg_eq, trdeg_eq_zero]
  have hdim : (V.dimension : Cardinal) = 0 := (GenericFiber.affineDimension_eq_trdeg V.ideal).trans hQ
  have hzero : V.dimension = 0 := by exact_mod_cast hdim
  omega
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.RadialConePointSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
def radialConePoint {n : ℕ} (V : AffineVariety n) (p v : Point n)
    (hv : v ∈ (radialImage p V).affineCone.points) : RadialConeBase V p →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v) (by
    intro f hf
    exact hv f (radialCone_ker_le_image_ideal V p hf))
theorem radialConePoint_mk {n : ℕ} (V : AffineVariety n) (p v : Point n)
    (hv : v ∈ (radialImage p V).affineCone.points) (f : Poly n) :
    radialConePoint V p v hv (Ideal.Quotient.mk _ f) = MvPolynomial.aeval v f := by
  erw [radialConePoint, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
def radialConePointAlgebra {n : ℕ} (V : AffineVariety n) (p v : Point n)
    (hv : v ∈ (radialImage p V).affineCone.points) : Algebra (RadialConeBase V p) ℂ := by
  with_unfolding_all
    exact RingHom.toAlgebra (R := RadialConeBase V p) (S := ℂ)
      (radialConePoint V p v hv).toRingHom
def radialConePairs {n : ℕ} (V : AffineVariety n) (p v : Point n) :
    Set (Point n × ℂ) := {q | q.1 ∈ V.points ∧ q.2 • (q.1-p) = v}
def radialConeHomEquivPairs {n : ℕ} (V : AffineVariety n) (p v : Point n)
    (hv : v ∈ (radialImage p V).affineCone.points) :
    letI := radialConeAlgebra V p
    letI := radialConePointAlgebra V p v hv
    (Polynomial (Poly n ⧸ V.ideal) →ₐ[RadialConeBase V p] ℂ) ≃ radialConePairs V p v := by
  let R := RadialConeBase V p
  let A := Poly n ⧸ V.ideal
  let B := Polynomial A
  letI := radialConeAlgebra V p
  letI := radialConePointAlgebra V p v hv
  letI : SMul ℂ R := (inferInstance : Algebra ℂ R).toSMul
  haveI : IsScalarTower ℂ R B := by
    refine IsScalarTower.of_algebraMap_eq (R := ℂ) (S := R) (A := B) ?_
    intro c
    change algebraMap ℂ B c = radialConeInclusion V p (algebraMap ℂ R c)
    exact (radialConeInclusion V p).commutes c |>.symm
  haveI : IsScalarTower ℂ R ℂ := by
    refine IsScalarTower.of_algebraMap_eq (R := ℂ) (S := R) (A := ℂ) ?_
    intro c
    change c = radialConePoint V p v hv (algebraMap ℂ R c)
    exact (radialConePoint V p v hv).commutes c |>.symm
  let point (h : B →ₐ[R] ℂ) : Point n :=
    fun i => h (Polynomial.C (Ideal.Quotient.mk V.ideal (MvPolynomial.X i)))
  have hpoint (h : B →ₐ[R] ℂ) : MvPolynomial.aeval (point h) =
      ((h.restrictScalars ℂ).comp Polynomial.CAlgHom).comp (Ideal.Quotient.mkₐ ℂ V.ideal) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [MvPolynomial.aeval_X, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rfl
  let evaluation (q : radialConePairs V p v) : B →ₐ[ℂ] ℂ :=
    Polynomial.aevalTower (Ideal.Quotient.liftₐ V.ideal (MvPolynomial.aeval q.1.1) q.2.1) q.1.2
  have heval (q : radialConePairs V p v) :
      (evaluation q).comp (radialConePullback V p) = MvPolynomial.aeval v := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, radialConePullback_X, MvPolynomial.aeval_X]
    change evaluation q (Polynomial.X * Polynomial.C (Ideal.Quotient.mk V.ideal
      (radialCoordinate p i))) = v i
    erw [map_mul, Polynomial.aevalTower_X, Polynomial.aevalTower_C,
      Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
    change q.1.2 * MvPolynomial.aeval q.1.1 (radialCoordinate p i) = v i
    have h := congrFun q.2.2 i
    simpa only [radialCoordinate, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
      Algebra.algebraMap_self_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] using h
  let fromPair (q : radialConePairs V p v) : B →ₐ[R] ℂ :=
    { __ := (evaluation q).toRingHom
      commutes' a := by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
        change evaluation q (radialConeInclusion V p (Ideal.Quotient.mk _ f)) =
          radialConePoint V p v hv (Ideal.Quotient.mk _ f)
        rw [radialConePoint_mk]
        change evaluation q (radialConePullback V p f) = _
        exact AlgHom.congr_fun (heval q) f }
  refine
    { toFun := fun h => ⟨(point h, h Polynomial.X), ?_⟩
      invFun := fromPair
      left_inv := ?_
      right_inv := ?_ }
  · constructor
    · intro f hf
      rw [hpoint, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
        Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]
    · funext i
      have hc := h.commutes (Ideal.Quotient.mk (RingHom.ker (radialConePullback V p))
        (MvPolynomial.X i))
      change h (radialConePullback V p (MvPolynomial.X i)) =
        radialConePoint V p v hv (Ideal.Quotient.mk _ (MvPolynomial.X i)) at hc
      rw [radialConePullback_X, map_mul, radialConePoint_mk, MvPolynomial.aeval_X] at hc
      have hp := AlgHom.congr_fun (hpoint h) (radialCoordinate p i)
      change MvPolynomial.aeval (point h) (radialCoordinate p i) =
        h (Polynomial.C (Ideal.Quotient.mk V.ideal (radialCoordinate p i))) at hp
      rw [← hp] at hc
      simpa only [radialCoordinate, map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C,
        Algebra.algebraMap_self_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] using hc
  · intro h
    apply AlgHom.coe_ringHom_injective
    apply Polynomial.ringHom_ext
    · intro a
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective a
      change evaluation _ (Polynomial.C (Ideal.Quotient.mk V.ideal f)) = _
      erw [Polynomial.aevalTower_C, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk,
        hpoint]
      rfl
    · change evaluation _ Polynomial.X = h Polynomial.X
      exact Polynomial.aevalTower_X _ _
  · intro q
    apply Subtype.ext
    apply Prod.ext
    · funext i
      change evaluation q (Polynomial.C (Ideal.Quotient.mk V.ideal (MvPolynomial.X i))) = q.1.1 i
      erw [Polynomial.aevalTower_C, Ideal.Quotient.liftₐ_apply, Ideal.Quotient.lift_mk]
      exact MvPolynomial.aeval_X q.1.1 i
    · change evaluation q Polynomial.X = q.1.2
      exact Polynomial.aevalTower_X _ _
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackA.RadialLiteralFiberSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
open scoped Classical
theorem radialConePair_source_ne {n : ℕ} (V : AffineVariety n) (p v : Point n)
    (hv : v ≠ 0) (q : radialConePairs V p v) : q.1.1 ≠ p := by
  intro he
  have h := q.2.2
  rw [he, sub_self, smul_zero] at h
  exact hv h.symm
def radialConePairsEquivFiber {n : ℕ} (V : AffineVariety n) (p v : Point n)
    (hv : v ≠ 0) : radialConePairs V p v ≃
      radialFiber p V (Projectivization.mk ℂ v hv) := by
  let forget (q : radialConePairs V p v) : radialFiber p V (Projectivization.mk ℂ v hv) :=
    ⟨q.1.1, q.2.1, radialConePair_source_ne V p v hv q, by
      change Projectivization.mk ℂ (q.1.1-p) _ = Projectivization.mk ℂ v hv
      exact ((Projectivization.mk_eq_mk_iff' ℂ v (q.1.1-p) hv _).mpr ⟨q.1.2, q.2.2⟩).symm⟩
  apply Equiv.ofBijective forget
  constructor
  · intro q w he
    have hx : q.1.1 = w.1.1 := congrArg Subtype.val he
    apply Subtype.ext
    apply Prod.ext hx
    apply smul_left_injective ℂ (sub_ne_zero.mpr (radialConePair_source_ne V p v hv q))
    change q.1.2 • (q.1.1-p) = w.1.2 • (q.1.1-p)
    rw [q.2.2, hx, w.2.2]
  · intro x
    obtain ⟨hx, hxne, hproj⟩ := x.2
    change Projectivization.mk ℂ (x.1-p) _ = Projectivization.mk ℂ v hv at hproj
    obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' ℂ v (x.1-p) hv _).mp hproj.symm
    exact ⟨⟨(x.1,t), hx, ht⟩, Subtype.ext rfl⟩
theorem radialCone_hom_count_transfer {n : ℕ} (V : AffineVariety n) (p v : Point n)
    (hv : v ∈ (radialImage p V).affineCone.points) (hv0 : v ≠ 0) (r : ℕ) :
    letI := radialConeAlgebra V p
    letI := radialConePointAlgebra V p v hv
    Finite (Polynomial (Poly n ⧸ V.ideal) →ₐ[RadialConeBase V p] ℂ) →
    Nat.card (Polynomial (Poly n ⧸ V.ideal) →ₐ[RadialConeBase V p] ℂ) = r →
      (radialFiber p V (Projectivization.mk ℂ v hv0)).Finite ∧
      (radialFiber p V (Projectivization.mk ℂ v hv0)).ncard = r := by
  letI := radialConeAlgebra V p
  letI := radialConePointAlgebra V p v hv
  intro hfinite hcard
  letI := hfinite
  let e := (radialConeHomEquivPairs V p v hv).trans (radialConePairsEquivFiber V p v hv0)
  haveI : Finite (radialFiber p V (Projectivization.mk ℂ v hv0)) := Finite.of_equiv _ e
  exact ⟨Set.toFinite _, (Nat.card_congr e.symm).trans hcard⟩
theorem radial_generic_cone_fiber_count {n l : ℕ} (V : AffineVariety n)
    (hV : V.IsIrreducible) (hd : V.dimension = l) (p : Point n)
    (hactual : ∃ x ∈ V.points, x ≠ p) (himage : (radialImage p V).dimension = l) :
    ∃ H : Poly n, H ∉ (radialImage p V).ideal ∧ ∃ r : ℕ, 0 < r ∧
      ∀ (v : Point n) (hv0 : v ≠ 0), v ∈ (radialImage p V).affineCone.points →
        MvPolynomial.aeval v H ≠ 0 →
          (radialFiber p V (Projectivization.mk ℂ v hv0)).Finite ∧
          (radialFiber p V (Projectivization.mk ℂ v hv0)).ncard = r := by
  letI := radialConeAlgebra V p
  obtain ⟨g, hg, r, hr, hcount⟩ := radialCone_generic_field_hom_count V hV hd p hactual himage
  obtain ⟨H, hH⟩ := Ideal.Quotient.mk_surjective g
  have hHnot : H ∉ (radialImage p V).ideal := by
    rw [radialImage_ideal_eq_cone_ker V hV p hactual]
    intro hmem
    exact hg (hH.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hmem))
  refine ⟨H, hHnot, r, hr, ?_⟩
  intro v hv0 hv heval
  letI := radialConePointAlgebra V p v hv
  have hgval : algebraMap (RadialConeBase V p) ℂ g ≠ 0 := by
    change radialConePoint V p v hv g ≠ 0
    rw [← hH, radialConePoint_mk]
    exact heval
  obtain ⟨hfin, hcard⟩ := hcount ℂ hgval
  exact radialCone_hom_count_transfer V p v hv hv0 r hfin hcard
end
end DistinctDistances.TrackA
end
