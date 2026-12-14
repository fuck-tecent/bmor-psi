import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Conjectures.Erdos.MerelFrobeniusDegree.S02
import Conjectures.Erdos.MerelFrobeniusDegree.R01
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

-- Seesaw.ChartTensor
section

/-!
# Sections on affine charts after a change of base

Identify sections on the inverse image of an affine open with a tensor
product over the original ring, using the canonical identifications of
global sections of affine spectra with their coordinate rings.
-/

namespace MerelFD.Seesaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

noncomputable section

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

/-- Scalars on any open via the structure morphism and restriction. -/
def chartScalar (p : X ⟶ Spec (.of R)) (U : X.Opens) : CommRingCat.of R ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso (.of R)).inv ≫ p.appLE ⊤ U (by simp)

abbrev chartAlgebra (p : X ⟶ Spec (.of R)) (U : X.Opens) : Algebra R Γ(X, U) :=
  (chartScalar p U).hom.toAlgebra

theorem chartScalar_restrict (p : X ⟶ Spec (.of R)) {U V : X.Opens} (h : V ≤ U) :
    chartScalar p U ≫ X.presheaf.map (homOfLE h).op = chartScalar p V := by
  rw [chartScalar, chartScalar, Category.assoc]
  erw [Scheme.Hom.appLE_map]

def chartRestriction (p : X ⟶ Spec (.of R)) {U V : X.Opens} (h : V ≤ U) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra p V
    Γ(X, U) →ₐ[R] Γ(X, V) :=
  let _ := chartAlgebra p U
  let _ := chartAlgebra p V
  { (X.presheaf.map (homOfLE h).op).hom with
    commutes' := fun r => congrArg (fun φ : CommRingCat.of R ⟶ Γ(X, V) => φ r)
      (chartScalar_restrict p h) }

variable (K : Type u) [CommRing K] [Algebra R K] (p : X ⟶ Spec (.of R)) {U V : X.Opens}


theorem chartPushout (hU : IsAffineOpen U) :
    IsPushout (CommRingCat.ofHom (algebraMap R K)) (chartScalar p U)
      (chartScalar (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U)) (((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K))))).app U) := by
  have hT : (⊤ : (Spec (.of K)).Opens) ≤ (Spec.map (CommRingCat.ofHom (algebraMap R K))) ⁻¹ᵁ ⊤ := by simp
  have hX : U ≤ p ⁻¹ᵁ ⊤ := by simp
  have hY : (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U = (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U ⊓ (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ ⊤ := by simp
  let H := IsPullback.of_hasPullback p (Spec.map (CommRingCat.ofHom (algebraMap R K)))
  have h := (isIso_pushoutSection_iff H hT hX hY).mp
    (isIso_pushoutSection_of_isAffineOpen H hT hX hY (isAffineOpen_top _)
      (isAffineOpen_top _) hU)
  refine h.flip.of_iso (Scheme.ΓSpecIso (.of R)) (Scheme.ΓSpecIso (.of K))
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · erw [Scheme.Hom.appLE_eq_app]
    exact Scheme.ΓSpecIso_naturality _
  · simp [chartScalar]
  · simp [chartScalar]
  · simp [Scheme.Hom.appLE_eq_app]

section Tensor

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra K B]
    {i : CommRingCat.of A ⟶ CommRingCat.of B}
    (h : IsPushout (CommRingCat.ofHom (algebraMap R K)) (CommRingCat.ofHom (algebraMap R A))
      (CommRingCat.ofHom (algebraMap K B)) i)

private def equivOfChartPushout : K ⊗[R] A ≃ₐ[K] B :=
  let d := CommRingCat.isPushout_tensorProduct R K A
  let e := (d.isoIsPushout _ _ h).commRingCatIsoToRingEquiv
  AlgEquiv.ofRingEquiv (f := e) fun k =>
    congrArg (fun φ : CommRingCat.of K ⟶ CommRingCat.of B => φ k)
      (d.inl_isoIsPushout_hom _ _ h)

private theorem equivOfChartPushout_tmul (k : K) (x : A) :
    equivOfChartPushout K h (k ⊗ₜ[R] x) = algebraMap K B k * i x := by
  have hi : equivOfChartPushout K h ((1 : K) ⊗ₜ[R] x) = i x :=
    congrArg (fun φ : CommRingCat.of A ⟶ CommRingCat.of B => φ x)
      ((CommRingCat.isPushout_tensorProduct R K A).inr_isoIsPushout_hom _ _ h)
  have hk : equivOfChartPushout K h (k ⊗ₜ[R] (1 : A)) = algebraMap K B k :=
    (equivOfChartPushout K h).commutes k
  rw [show k ⊗ₜ[R] x = (k ⊗ₜ[R] (1 : A)) * ((1 : K) ⊗ₜ[R] x) from
    by rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul], map_mul, hk, hi]

end Tensor

/-- On an affine chart, extending the base is tensoring its section ring. -/
def chartTensor (hU : IsAffineOpen U) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U)
    K ⊗[R] Γ(X, U) ≃ₐ[K] Γ(pullback p (Spec.map (CommRingCat.ofHom (algebraMap R K))), (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U) :=
  let _ := chartAlgebra p U
  let _ := chartAlgebra (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U)
  equivOfChartPushout (R := R) (A := Γ(X, U)) (B := Γ(pullback p (Spec.map (CommRingCat.ofHom (algebraMap R K))), (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U))
    K (i := ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K))))).app U) (chartPushout K p hU)

theorem chartTensor_tmul (hU : IsAffineOpen U) (k : K) (x : Γ(X, U)) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U)
    chartTensor K p hU (k ⊗ₜ[R] x) =
      algebraMap K Γ(pullback p (Spec.map (CommRingCat.ofHom (algebraMap R K))), (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U) k * ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K))))).app U x := by
  let _ := chartAlgebra p U
  let _ := chartAlgebra (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U)
  exact equivOfChartPushout_tmul (R := R) (A := Γ(X, U)) (B := Γ(pullback p (Spec.map (CommRingCat.ofHom (algebraMap R K))), (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U))
    K (i := ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K))))).app U) (chartPushout K p hU) k x

theorem chartTensor_one_tmul (hU : IsAffineOpen U) (x : Γ(X, U)) :
    let _ := chartAlgebra p U
    chartTensor K p hU ((1 : K) ⊗ₜ[R] x) = ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K))))).app U x := by
  let _ := chartAlgebra p U
  let _ := chartAlgebra (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U)
  simpa only [map_one, one_mul] using chartTensor_tmul K p hU 1 x

/-- Restricting sections after base change agrees with tensoring the
restriction map on the original scheme. -/
theorem chartTensor_restrict (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra p V
    let _ := chartAlgebra (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U)
    let _ := chartAlgebra (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ V)
    ∀ z : K ⊗[R] Γ(X, U),
      chartRestriction (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) (show (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ V ≤ (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U from fun _ hx => h hx) (chartTensor K p hU z) =
        chartTensor K p hV ((chartRestriction p h).toLinearMap.lTensor K z) := by
  intro _ _ _ _ z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul k x =>
    rw [LinearMap.lTensor_tmul, chartTensor_tmul, chartTensor_tmul, map_mul, AlgHom.commutes]
    apply congrArg (_ * ·)
    exact congrArg (fun φ : Γ(X, U) ⟶ Γ(pullback p (Spec.map (CommRingCat.ofHom (algebraMap R K))), (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ V) => φ x)
      (((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K))))).naturality (homOfLE h).op).symm

end

end MerelFD.Seesaw

end

-- Seesaw.ChartFlat
section

/-!
# Flat coordinate rings of affine charts

Use the structure morphism on affine opens with the same scalar map as
in the base change of sections. For a separated morphism over an affine
base this applies to pairwise overlaps as well.
-/

namespace MerelFD.Seesaw

open CategoryTheory AlgebraicGeometry

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (p : X ⟶ Spec (.of R))

/-- Flatness over the coordinate ring of the base on one affine chart. -/
theorem chart_flat [Flat p] (U : X.Opens) (hU : IsAffineOpen U) :
    let _ := chartAlgebra p U
    Module.Flat R Γ(X, U) := by
  change (chartScalar p U).hom.Flat
  rw [chartScalar, CommRingCat.hom_comp]
  exact RingHom.Flat.comp
    (.of_bijective (Scheme.ΓSpecIso (.of R)).symm.commRingCatIsoToRingEquiv.bijective)
    (p.flat_appLE (isAffineOpen_top _) hU _)

/-- The relative diagonal gives affineness of a pairwise overlap. -/
theorem affine_overlap [IsSeparated p] (U V : X.Opens) (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) : IsAffineOpen (U ⊓ V) :=
  (isAffineHom_diagonal_iff (f := p)).mp inferInstance ⊤ (isAffineOpen_top _)
    U (by simp) V (by simp) hU hV

/-- Sections on an overlap are flat over the base. -/
theorem flat_overlaps [Flat p] [IsSeparated p] (U V : X.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    let _ := chartAlgebra p (U ⊓ V)
    Module.Flat R Γ(X, U ⊓ V) :=
  chart_flat p _ (affine_overlap p U V hU hV)

end MerelFD.Seesaw

end

-- Seesaw.ChartEvaluation
section

/-!
# Evaluation along a section in a chart

A section of the structure morphism landing inside a chart gives an
algebra homomorphism back to the base ring. After changing base its action
on a chart is the scalar extension of the original evaluation.
-/

namespace MerelFD.Seesaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

noncomputable section

variable {R : Type u} [CommRing R] {X : Scheme.{u}}

private def evalMap (s : Spec (.of R) ⟶ X) (U : X.Opens) (hu : ∀ x, s x ∈ U) :
    Γ(X, U) ⟶ CommRingCat.of R :=
  s.appLE U ⊤ (fun x _ => hu x) ≫ (Scheme.ΓSpecIso (.of R)).hom

private theorem chartScalar_evalMap (p : X ⟶ Spec (.of R)) (s : Spec (.of R) ⟶ X)
    (hs : s ≫ p = 𝟙 _) (U : X.Opens) (hu : ∀ x, s x ∈ U) :
    chartScalar p U ≫ evalMap s U hu = 𝟙 _ := by
  have he : p.appLE ⊤ U (by simp) ≫ s.appLE U ⊤ (fun x _ => hu x) = (s ≫ p).appTop :=
    Scheme.Hom.appLE_comp_appLE s p ⊤ U ⊤ _ _ |>.trans (s ≫ p).appLE_eq_app
  rw [chartScalar, evalMap, Category.assoc, ← Category.assoc _ _ (Scheme.ΓSpecIso _).hom,
    he, hs, Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]

/-- Evaluation at a section landing in the given open set. -/
def chartEval (p : X ⟶ Spec (.of R)) (s : Spec (.of R) ⟶ X)
    (hs : s ≫ p = 𝟙 _) (U : X.Opens) (hu : ∀ x, s x ∈ U) :
    let _ := chartAlgebra p U
    Γ(X, U) →ₐ[R] R :=
  let _ := chartAlgebra p U
  { (evalMap s U hu).hom with
    commutes' := fun r => congrArg (fun φ : CommRingCat.of R ⟶ CommRingCat.of R => φ r)
      (chartScalar_evalMap p s hs U hu) }

theorem chartEval_eq_zero_iff (p : X ⟶ Spec (.of R)) (s : Spec (.of R) ⟶ X)
    (hs : s ≫ p = 𝟙 _) (U : X.Opens) (hu : ∀ x, s x ∈ U) (a : Γ(X, U)) :
    chartEval p s hs U hu a = 0 ↔ s.app U a = 0 := by
  have e : ⊤ ≤ s ⁻¹ᵁ U := fun x _ => hu x
  have : IsIso (homOfLE e) := homOfLE_isIso_of_eq e (le_antisymm e le_top)
  let j := (Spec (.of R)).presheaf.map (homOfLE e).op ≫ (Scheme.ΓSpecIso (.of R)).hom
  change j (s.app U a) = 0 ↔ _
  exact map_eq_zero_iff j.hom (ConcreteCategory.bijective_of_isIso j).injective

variable (K : Type u) [CommRing K] [Algebra R K]
  (p : X ⟶ Spec (.of R)) (s : Spec (.of R) ⟶ X) (hs : s ≫ p = 𝟙 _) {U : X.Opens}


/-- The canonical lift of the section after a change of base. -/
def chartBaseSection : Spec (.of K) ⟶ pullback p (Spec.map (CommRingCat.ofHom (algebraMap R K))) :=
  pullback.lift ((Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ s) (𝟙 _) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])

theorem chartBaseSection_fst : chartBaseSection K p s hs ≫ (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) = (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ s :=
  pullback.lift_fst _ _ _

theorem chartBaseSection_snd : chartBaseSection K p s hs ≫ (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) = 𝟙 _ :=
  pullback.lift_snd _ _ _

theorem chartBaseSection_mem (hu : ∀ x, s x ∈ U) (x : Spec (.of K)) :
    chartBaseSection K p s hs x ∈ (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U := by
  change (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) (chartBaseSection K p s hs x) ∈ U
  rw [← Scheme.Hom.comp_apply, chartBaseSection_fst]
  exact hu ((Spec.map (CommRingCat.ofHom (algebraMap R K))) x)

private theorem appLE_eq_of_eq {Y : Scheme.{u}} {f g : Y ⟶ X} (he : f = g) (U : X.Opens)
    (h : ⊤ ≤ f ⁻¹ᵁ U) (h' : ⊤ ≤ g ⁻¹ᵁ U) :
    f.appLE U ⊤ h = g.appLE U ⊤ h' := by
  subst g
  rfl

private theorem evalMap_naturality {Y : Scheme.{u}} (j : Y ⟶ X) (t : Spec (.of K) ⟶ Y)
    (he : t ≫ j = (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ s) (hu : ∀ x, s x ∈ U) (hu' : ∀ x, t x ∈ j ⁻¹ᵁ U) :
    j.app U ≫ evalMap t (j ⁻¹ᵁ U) hu' = evalMap s U hu ≫ CommRingCat.ofHom (algebraMap R K) := by
  have hl : j.app U ≫ t.appLE (j ⁻¹ᵁ U) ⊤ (fun x _ => hu' x) =
      s.appLE U ⊤ (fun x _ => hu x) ≫ ((Spec.map (CommRingCat.ofHom (algebraMap R K)))).appTop := by
    refine (Scheme.Hom.comp_appLE t j U ⊤ (fun x _ => hu' x)).symm.trans ?_
    exact (appLE_eq_of_eq he U _ (fun x _ => hu ((Spec.map (CommRingCat.ofHom (algebraMap R K))) x))).trans
      (Scheme.Hom.appLE_comp_appLE (Spec.map (CommRingCat.ofHom (algebraMap R K))) s U ⊤ ⊤ (fun x _ => hu x) le_rfl).symm
  rw [evalMap, evalMap, ← Category.assoc, hl, Category.assoc, Category.assoc,
    Scheme.ΓSpecIso_naturality]

/-- Evaluation commutes with scalar extension along any compatible lifted section. -/
theorem chartEval_chartTensor_of_comp (hU : IsAffineOpen U) (hu : ∀ x, s x ∈ U)
    (t : Spec (.of K) ⟶ pullback p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) (ht : t ≫ (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) = 𝟙 _) (he : t ≫ (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) = (Spec.map (CommRingCat.ofHom (algebraMap R K))) ≫ s)
    (hu' : ∀ x, t x ∈ (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U)
    ∀ z : K ⊗[R] Γ(X, U), chartEval (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) t ht ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U) hu' (chartTensor K p hU z) =
      extendEval (chartEval p s hs U hu) K z := by
  intro hR hK z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | tmul k a =>
    have hn : chartEval (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) t ht ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U) hu' (((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K))))).app U a) =
        algebraMap R K (chartEval p s hs U hu a) :=
      congrArg (fun φ : Γ(X, U) ⟶ CommRingCat.of K => φ a)
        (evalMap_naturality K s (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) t he hu hu')
    have hm := chartTensor_tmul K p hU k a
    dsimp only at hm
    rw [hm, map_mul, AlgHom.commutes, hn, extendEval_tmul, Algebra.smul_def, mul_comm]
    rfl

/-- Compatibility for the canonical section of the base change. -/
theorem chartEval_chartTensor (hU : IsAffineOpen U) (hu : ∀ x, s x ∈ U) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U)
    ∀ z : K ⊗[R] Γ(X, U),
      chartEval (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) (chartBaseSection K p s hs) (chartBaseSection_snd K p s hs)
        ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U) (chartBaseSection_mem K p s hs hu) (chartTensor K p hU z) =
      extendEval (chartEval p s hs U hu) K z :=
  chartEval_chartTensor_of_comp K p s hs hU hu (chartBaseSection K p s hs)
    (chartBaseSection_snd K p s hs) (chartBaseSection_fst K p s hs)
    (chartBaseSection_mem K p s hs hu)

end

end MerelFD.Seesaw

end

-- Seesaw.ProperConstants
section

/-!
# Global functions on a proper reduced scheme with a rational point

The map to the spectrum of global functions is constant on points.
Consequently the invertibility locus of a function vanishing at a rational
point is empty. Reducedness then gives vanishing as a section.
-/

namespace MerelFD.Seesaw

open CategoryTheory AlgebraicGeometry

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}} [PreconnectedSpace X] [IsReduced X]

/-- Evaluation at a single point detects equality of global sections. -/
theorem proper_appTop_injective (p : X ⟶ Spec (.of K)) [IsProper p]
    (s : Spec (.of K) ⟶ X) : Function.Injective s.appTop := by
  let q := Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop)
  have hq : X.toSpecΓ ≫ q = p := by
    unfold q
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
      Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  let o : Spec (.of K) := IsLocalRing.closedPoint K
  intro a b hab
  apply sub_eq_zero.mp
  apply eq_zero_of_basicOpen_eq_bot
  apply bot_unique
  intro x hx
  have ho : o ∈ s ⁻¹ᵁ X.basicOpen (a - b) := by
    change s o ∈ X.basicOpen (a - b)
    rw [← X.toSpecΓ_preimage_basicOpen] at hx ⊢
    change X.toSpecΓ (s o) ∈ PrimeSpectrum.basicOpen (a - b)
    rw [MerelFD.Rigidity.affine_constant p q X.toSpecΓ hq (s o) x]
    exact hx
  rw [s.preimage_basicOpen_top, map_sub, hab, sub_self, Scheme.basicOpen_zero] at ho
  exact False.elim ho

/-- A section of the structure morphism recovers every global function by
evaluation and pullback, over an arbitrary field. -/
theorem proper_appTop_constant (p : X ⟶ Spec (.of K)) [IsProper p]
    (s : Spec (.of K) ⟶ X) (hs : s ≫ p = 𝟙 _) (a : Γ(X, ⊤)) :
    p.appTop (s.appTop a) = a := by
  apply proper_appTop_injective p s
  change (s ≫ p).appTop (s.appTop a) = s.appTop a
  rw [hs, Scheme.Hom.id_appTop]
  rfl

end MerelFD.Seesaw

end

-- Seesaw.ChartConstants
section

/-!
# Gluing and testing compatible chart sections at a rational point

The covering family is arbitrary. Only a single member needs to contain
the point, and evaluation in that member suffices to test vanishing of
the whole family.
-/

namespace MerelFD.Seesaw

open CategoryTheory AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {ι : Type*}

/-- Agreement on the pairwise intersections of the given open sets. -/
def ChartCompatible (U : ι → X.Opens) (a : ∀ i, Γ(X, U i)) : Prop :=
  ∀ i j, X.presheaf.map (homOfLE (show U i ⊓ U j ≤ U i from inf_le_left)).op (a i) =
    X.presheaf.map (homOfLE (show U i ⊓ U j ≤ U j from inf_le_right)).op (a j)

/-- Unique gluing in the section rings, with no choice of an affine cover. -/
theorem existsUnique_chart_gluing (U : ι → X.Opens) (hU : iSup U = ⊤)
    (a : ∀ i, Γ(X, U i)) (ha : ChartCompatible U a) :
    ∃! b : Γ(X, ⊤), ∀ i, X.presheaf.map (homOfLE (show U i ≤ ⊤ from le_top)).op b = a i :=
  X.sheaf.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hU.ge a ha

/-- If a morphism lands in a chart, vanishing of the pullback there implies
vanishing of the global pullback. -/
theorem appTop_eq_zero_of_app_restriction_eq_zero (s : Y ⟶ X) (U : X.Opens)
    (h : ∀ y, s y ∈ U) (b : Γ(X, ⊤))
    (hb : s.app U (X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op b) = 0) :
    s.appTop b = 0 := by
  have e : ⊤ ≤ s ⁻¹ᵁ U := fun y _ => h y
  have he : X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫ s.appLE U ⊤ e = s.appTop :=
    (s.map_appLE e _).trans s.appLE_eq_app
  rw [← he, Scheme.Hom.appLE, CommRingCat.comp_apply, CommRingCat.comp_apply, hb, map_zero]

variable {K : Type u} [Field K] [PreconnectedSpace X] [IsReduced X]

/-- For a proper preconnected reduced scheme it suffices to test compatible
sections at a point in a single chart. -/
theorem chart_eq_zero_of_app_eq_zero (p : X ⟶ Spec (.of K)) [IsProper p]
    (s : Spec (.of K) ⟶ X) (U : ι → X.Opens) (hU : iSup U = ⊤)
    (i₀ : ι) (h₀ : ∀ x, s x ∈ U i₀) (a : ∀ i, Γ(X, U i)) (ha : ChartCompatible U a)
    (hz : s.app (U i₀) (a i₀) = 0) : a = 0 := by
  obtain ⟨b, hb, _⟩ := existsUnique_chart_gluing U hU a ha
  have hsb := appTop_eq_zero_of_app_restriction_eq_zero s (U i₀) h₀ b (by rw [hb]; exact hz)
  have hzero : b = 0 := proper_appTop_injective p s (hsb.trans (map_zero _).symm)
  funext i
  rw [← hb i, hzero, map_zero]
  rfl

theorem chart_apply_eq_zero_of_app_eq_zero (p : X ⟶ Spec (.of K)) [IsProper p]
    (s : Spec (.of K) ⟶ X) (U : ι → X.Opens) (hU : iSup U = ⊤)
    (i₀ : ι) (h₀ : ∀ x, s x ∈ U i₀) (a : ∀ i, Γ(X, U i)) (ha : ChartCompatible U a)
    (hz : s.app (U i₀) (a i₀) = 0) (i : ι) : a i = 0 :=
  congrFun (chart_eq_zero_of_app_eq_zero p s U hU i₀ h₀ a ha hz) i

end MerelFD.Seesaw

end
