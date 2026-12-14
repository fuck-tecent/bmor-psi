import Conjectures.Erdos.MerelFrobeniusDegree.D09
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.AlgebraicGeometry.FunctionField
import Conjectures.Erdos.MerelFrobeniusDegree.B05
import Conjectures.Erdos.MerelFrobeniusDegree.B03
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.LocalRing.Quotient
import Mathlib.RingTheory.Finiteness.NilpotentKer
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

-- Polarization.GenericTranslateMap
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MerelFD.Intersection

universe u

/-- Subtracting the parameter in the first coordinate recovers the projection. -/
theorem translateMap_surjective {S : Scheme.{u}} {A B : Over S} (G : PointLaw A)
    (z : B ⟶ A) [Surjective B.hom] :
    Function.Surjective (translateMap G z) := by
  let W := parameterProduct A B
  let _ := G.group W
  let p : W ⟶ A := Over.homMk (pullback.fst A.hom B.hom) rfl
  let q : W ⟶ B := Over.homMk (pullback.snd A.hom B.hom) pullback.condition.symm
  let r := p - (q ≫ z)
  let v : W ⟶ W := Over.homMk
    (pullback.lift r.left q.left ((Over.w r).trans (Over.w q).symm))
    (by
      change _ ≫ pullback.fst A.hom B.hom ≫ A.hom = _
      rw [← Category.assoc, pullback.lift_fst, Over.w])
  have hp : v ≫ p = r := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hq : v ≫ q = q := Over.OverMorphism.ext (pullback.lift_snd _ _ _)
  have he : v ≫ (p + (q ≫ z)) = p := by
    refine (G.natural W W v p (q ≫ z)).trans ?_
    rw [hp, ← Category.assoc, hq]
    exact sub_add_cancel p (q ≫ z)
  intro x
  obtain ⟨w, hw⟩ := (pullback.fst A.hom B.hom).surjective x
  exact ⟨v.left w, (congrArg (fun a : W ⟶ A => a.left w) he).trans hw⟩

/-- The image of the generic point of an integral source specializes to
any point of the target of a surjection. This gives a factorization on spectra. -/
theorem generic_factor_of_surjective {X Y : Scheme.{u}} [IsIntegral X]
    (f : X ⟶ Y) (hf : Function.Surjective f) (x : Y) :
    ∃ u : Spec (X.presheaf.stalk (genericPoint X)) ⟶ Spec (Y.presheaf.stalk x),
      u ≫ Y.fromSpecStalk x = X.fromSpecStalk (genericPoint X) ≫ f := by
  obtain ⟨y, rfl⟩ := hf x
  have h : f (genericPoint X) ⤳ f y := (genericPoint_specializes y).map f.continuous
  refine ⟨Spec.map (f.stalkMap (genericPoint X)) ≫ Spec.map (Y.presheaf.stalkSpecializes h), ?_⟩
  rw [Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]

end MerelFD.Polarization

end

-- Polarization.GenericTranslate
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace MerelFD.Intersection

universe u

variable {K F : Type u} [Field K] [Field F] {A : Over (Spec (.of K))}

private theorem generic_structure (B : Over (Spec (.of F))) [IsIntegral B.left] :
    let _ := sectionAlgebra B
    B.left.fromSpecStalk (genericPoint B.left) ≫ B.hom =
      Spec.map (CommRingCat.ofHom (algebraMap F B.left.functionField)) := by
  let _ := sectionAlgebra B
  let q := (Scheme.ΓSpecIso (.of F)).inv ≫ B.hom.appTop
  have hq : B.left.toSpecΓ ≫ Spec.map q = B.hom := by
    unfold q
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
      Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  rw [← hq, ← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp]
  rfl

/-- A point over the function field of the base change whose translate by
the given field-valued point also factors through the prescribed local scheme. -/
theorem exists_generic_translate (G : PointLaw A) (x : A.left)
    (k : Spec (.of F) ⟶ Spec (.of K)) (z : Over.mk k ⟶ A)
    [IsIntegral ((Over.pullback k).obj A).left] :
    let B := (Over.pullback k).obj A
    let _ := sectionAlgebra B
    let j := Spec.map (CommRingCat.ofHom (algebraMap F B.left.functionField))
    let D := Over.mk (j ≫ k)
    let i : D ⟶ Over.mk k := Over.homMk j rfl
    let _ := G.group D
    ∃ t : D ⟶ A,
      (∃ u : D.left ⟶ Spec (A.left.presheaf.stalk x), u ≫ A.left.fromSpecStalk x = t.left) ∧
      (∃ v : D.left ⟶ Spec (A.left.presheaf.stalk x),
        v ≫ A.left.fromSpecStalk x = (t + (i ≫ z)).left) := by
  let B := (Over.pullback k).obj A
  let _ := sectionAlgebra B
  let j := Spec.map (CommRingCat.ofHom (algebraMap F B.left.functionField))
  let D := Over.mk (j ≫ k)
  let i : D ⟶ Over.mk k := Over.homMk j rfl
  let _ := G.group D
  let W := parameterProduct A (Over.mk k)
  let _ := G.group W
  let p : W ⟶ A := Over.homMk (pullback.fst A.hom k) rfl
  let q : W ⟶ Over.mk k := Over.homMk (pullback.snd A.hom k) pullback.condition.symm
  let g := B.left.fromSpecStalk (genericPoint B.left)
  have hj : g ≫ pullback.snd A.hom k = j := generic_structure B
  let w : D ⟶ W := Over.homMk g (by
    change g ≫ pullback.fst A.hom k ≫ A.hom = j ≫ k
    rw [pullback.condition, ← Category.assoc, hj])
  have hq : w ≫ q = i := Over.OverMorphism.ext hj
  have he : w ≫ (p + (q ≫ z)) = (w ≫ p) + (i ≫ z) := by
    refine (G.natural D W w p (q ≫ z)).trans ?_
    rw [← Category.assoc w q z, hq]
    rfl
  have hk : Surjective k := ⟨Function.surjective_to_subsingleton (α := Spec (.of F)) k⟩
  have hk' : Surjective (Over.mk k).hom := hk
  refine ⟨w ≫ p, ?_, ?_⟩
  · exact generic_factor_of_surjective (X := B.left) (pullback.fst A.hom k)
      (pullback.fst A.hom k).surjective x
  · change ∃ v : D.left ⟶ Spec (A.left.presheaf.stalk x),
      v ≫ A.left.fromSpecStalk x = ((w ≫ p) + (i ≫ z)).left
    rw [← he]
    exact generic_factor_of_surjective (X := B.left) (translateMap G z)
      (translateMap_surjective G z) x

end MerelFD.Polarization

end

-- Polarization.IntegralFamily
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Intersection

universe u

variable {X Y Z S T : Scheme.{u}}

/-- For an integral base the set of irreducible components is a singleton. -/
theorem integral_of_geometrically_integral (f : X ⟶ Y)
    [GeometricallyIntegral f] [Flat f] [UniversallyOpen f] [IsIntegral Y] :
    IsIntegral X := by
  have : Finite (irreducibleComponents Y) := by
    rw [irreducibleComponents_eq_singleton]
    infer_instance
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  exact ⟨GeometricallyIrreducible.irreducibleSpace f f.isOpenMap,
    GeometricallyReduced.isReduced_of_flat_of_finite_irreducibleComponents f⟩

theorem geometrically_integral_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [GeometricallyIntegral f] [Flat f] [UniversallyOpen f] [GeometricallyIntegral g] :
    GeometricallyIntegral (f ≫ g) := by
  constructor
  intro F _ k W i j h
  let t : W ⟶ pullback g k := pullback.lift (i ≫ f) j (by rw [Category.assoc, h.w])
  have ht : IsPullback i t f (pullback.fst g k) := by
    apply IsPullback.of_bot _ (show i ≫ f = t ≫ pullback.fst g k by simp [t])
      (IsPullback.of_hasPullback g k)
    simpa only [t, pullback.lift_snd] using h
  have : GeometricallyIntegral t := MorphismProperty.of_isPullback ht inferInstance
  have : Flat t := MorphismProperty.of_isPullback ht inferInstance
  have : UniversallyOpen t := MorphismProperty.of_isPullback ht inferInstance
  have : IsIntegral (pullback g k) :=
    GeometricallyIntegral.geometrically_isIntegral k _ _ (IsPullback.of_hasPullback g k)
  exact integral_of_geometrically_integral t

theorem geometrically_connected_of_irreducible (f : X ⟶ Y) [GeometricallyIrreducible f] :
    GeometricallyConnected f := by
  constructor
  intro F _ k W i j h
  have : IrreducibleSpace W := GeometricallyIrreducible.geometrically_irreducibleSpace k i j h
  exact inferInstanceAs (ConnectedSpace W)

section Relative

variable {A : Over S} [IsProper A.hom] [GeometricallyConnected A.hom] (G : PointLaw A)

include G

theorem group_geometrically_irreducible : GeometricallyIrreducible A.hom := by
  constructor
  intro F _ k W i j h
  let V := (Over.pullback k).obj A
  have : IsProper V.hom := baseChange_proper k A
  have : GeometricallyConnected V.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.snd A.hom k))
  have : IrreducibleSpace (pullback A.hom k : Scheme.{u}) :=
    group_irreducible (baseChangeLaw G k)
  exact Function.Surjective.irreducibleSpace h.isoPullback.inv.continuous
    h.isoPullback.inv.surjective

theorem group_geometrically_integral [GeometricallyReduced A.hom] :
    GeometricallyIntegral A.hom := by
  have := group_geometrically_irreducible G
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible A.hom

end Relative

variable {K : Type u} [Field K] {A : Over (Spec (.of K))}
    [IsProper A.hom] [GeometricallyConnected A.hom] [GeometricallyReduced A.hom] (G : PointLaw A)

include G

theorem group_family_integral [IsIntegral T] (k : T ⟶ Spec (.of K)) :
    IsIntegral (pullback A.hom k) := by
  have := group_geometrically_integral G
  exact integral_of_geometrically_integral (pullback.snd A.hom k)

theorem group_square_integral : IsIntegral (pullback A.hom A.hom) := by
  have := group_geometrically_integral G
  have := GeometricallyIntegral.isIntegral_of_subsingleton A.hom
  exact group_family_integral G A.hom

theorem group_square_geometrically_integral :
    GeometricallyIntegral (pullback.fst A.hom A.hom ≫ A.hom) := by
  have := group_geometrically_integral G
  exact geometrically_integral_comp (pullback.fst A.hom A.hom) A.hom

theorem group_square_geometrically_connected :
    GeometricallyConnected (pullback.fst A.hom A.hom ≫ A.hom) := by
  have := group_square_geometrically_integral G
  exact geometrically_connected_of_irreducible _

theorem group_square_geometrically_reduced :
    GeometricallyReduced (pullback.fst A.hom A.hom ≫ A.hom) := by
  have := group_square_geometrically_integral G
  infer_instance

theorem group_square_family_integral [IsIntegral T] (k : T ⟶ Spec (.of K)) :
    IsIntegral (pullback (pullback.fst A.hom A.hom ≫ A.hom) k) := by
  have := group_square_geometrically_integral G
  exact integral_of_geometrically_integral (pullback.snd (pullback.fst A.hom A.hom ≫ A.hom) k)

end MerelFD.Polarization

end

-- Polarization.LocalThickening
section

namespace MerelFD.Polarization

open IsLocalRing

noncomputable section

abbrev infinitesimalRing (R : Type*) [CommRing R] [IsLocalRing R] (n : ℕ) :=
  R ⧸ (maximalIdeal R) ^ (n + 1)

instance infinitesimal_local (R : Type*) [CommRing R] [IsLocalRing R] (n : ℕ) :
    IsLocalRing (infinitesimalRing R n) := by
  have h : (maximalIdeal R) ^ (n + 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (Ideal.IsMaximal.ne_top inferInstance)
      (Ideal.pow_le_self (Nat.succ_ne_zero n))
  have : Nontrivial (infinitesimalRing R n) := Ideal.Quotient.nontrivial_iff.mpr h
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

variable {K R : Type*} [Field K] [CommRing R] [IsLocalRing R] [Algebra K R]

theorem augmentation_ker (π : R →ₐ[K] K) :
    RingHom.ker π = maximalIdeal R :=
  IsLocalRing.ker_eq_maximalIdeal π.toRingHom (fun k ↦ ⟨algebraMap K R k, by simp⟩)

def infinitesimalAug (π : R →ₐ[K] K) (n : ℕ) : infinitesimalRing R n →ₐ[K] K :=
  Ideal.Quotient.liftₐ _ π fun a ha ↦ by
    change a ∈ RingHom.ker π
    rw [augmentation_ker]
    exact Ideal.pow_le_self (Nat.succ_ne_zero n) ha

theorem infinitesimalAug_mk (π : R →ₐ[K] K) (n : ℕ) (x : R) :
    infinitesimalAug π n (Ideal.Quotient.mk _ x) = π x :=
  rfl

theorem infinitesimalAug_surjective (π : R →ₐ[K] K) (n : ℕ) :
    Function.Surjective (infinitesimalAug π n) :=
  fun k ↦ ⟨algebraMap K _ k, by simp⟩

theorem infinitesimalAug_zero_injective (π : R →ₐ[K] K) :
    Function.Injective (infinitesimalAug π 0) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.eq_zero_iff_mem, pow_one, ← augmentation_ker π]
  exact hx

variable (K R) in
def infinitesimalStep (n : ℕ) : infinitesimalRing R (n + 1) →ₐ[K] infinitesimalRing R n :=
  Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))

variable (K R) in
theorem infinitesimalStep_mk (n : ℕ) (x : R) :
    infinitesimalStep K R n (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ x :=
  rfl

variable (K R) in
theorem infinitesimalStep_surjective (n : ℕ) :
    Function.Surjective (infinitesimalStep K R n) :=
  Ideal.Quotient.factor_surjective (Ideal.pow_le_pow_right (Nat.le_succ (n + 1)))

theorem infinitesimalAug_step (π : R →ₐ[K] K) (n : ℕ) (x : infinitesimalRing R (n + 1)) :
    infinitesimalAug π n (infinitesimalStep K R n x) = infinitesimalAug π (n + 1) x := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

theorem infinitesimal_finite [IsNoetherianRing R] (π : R →ₐ[K] K) (n : ℕ) :
    FiniteDimensional K (infinitesimalRing R n) := by
  apply Module.finite_of_surjective_of_ker_le_nilradical (infinitesimalAug π n)
    (infinitesimalAug_surjective π n) _ (IsNoetherian.noetherian _)
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha : a ∈ maximalIdeal R := by
    rw [← augmentation_ker π]
    exact hx
  rw [mem_nilradical]
  refine ⟨n + 1, ?_⟩
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.pow_mem_pow ha _

end

end MerelFD.Polarization

end

-- Polarization.LocalThickeningCompletion
section

namespace MerelFD.Polarization

open IsLocalRing AdicCompletion

noncomputable section

variable {K R : Type*} [CommRing R]

theorem completion_factor_eval (I : Ideal R) {m n : ℕ} (h : m ≤ n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (evalₐ I n x) = evalₐ I m x := by
  rw [← factor_eval_eq_evalₐ I x (le_of_eq (Ideal.mul_top (I ^ m))),
    ← factor_eval_eq_evalₐ I x (le_of_eq (Ideal.mul_top (I ^ n))),
    eval_apply, eval_apply, ← x.property h]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val n)
  rw [← ha]
  rfl

private theorem completion_lift_sequence (I : Ideal R) (c : ∀ n, R ⧸ I ^ n)
    (h : ∀ n : ℕ, c n = Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ) (c (n + 1))) :
    ∃ x : AdicCompletion I R, ∀ n, evalₐ I n x = c n := by
  have hc {m n : ℕ} (hmn : m ≤ n) : c m = Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) (c n) :=
    Ideal.Quotient.eq_factor_of_eq_factor_succ (I := fun n ↦ I ^ n)
      (fun _ _ hmn ↦ Ideal.pow_le_pow_right hmn) c h hmn
  let x : AdicCompletion I R := ⟨fun n ↦
      Ideal.Quotient.factor (le_of_eq (Ideal.mul_top _).symm) (c n), by
    intro m n hmn
    dsimp only
    rw [hc hmn]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (c n)
    rw [← ha]
    rfl⟩
  refine ⟨x, fun n ↦ ?_⟩
  rw [← factor_eval_eq_evalₐ I x (le_of_eq (Ideal.mul_top (I ^ n))), eval_apply]
  change Ideal.Quotient.factor (le_of_eq (Ideal.mul_top (I ^ n)))
    (Ideal.Quotient.factor (le_of_eq (Ideal.mul_top (I ^ n)).symm) (c n)) = c n
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (c n)
  rw [← ha]
  rfl

variable (K R) [Field K] [IsLocalRing R] [Algebra K R]

def infinitesimalEval (n : ℕ) :
    AdicCompletion (maximalIdeal R) R →ₐ[K] infinitesimalRing R n where
  __ := (evalₐ (maximalIdeal R) (n + 1)).toRingHom
  commutes' _ := rfl

theorem infinitesimalEval_algebraMap (n : ℕ) (a : R) :
    infinitesimalEval K R n (algebraMap R _ a) = Ideal.Quotient.mk _ a :=
  rfl

theorem infinitesimalEval_surjective (n : ℕ) :
    Function.Surjective (infinitesimalEval K R n) :=
  surjective_evalₐ _ _

theorem infinitesimalStep_eval (n : ℕ) (x : AdicCompletion (maximalIdeal R) R) :
    infinitesimalStep K R n (infinitesimalEval K R (n + 1) x) =
      infinitesimalEval K R n x :=
  completion_factor_eval _ (Nat.le_succ (n + 1)) x

theorem infinitesimalEval_ker [IsNoetherianRing R] (n : ℕ) :
    RingHom.ker (infinitesimalEval K R n) =
      (maximalIdeal (AdicCompletion (maximalIdeal R) R)) ^ (n + 1) := by
  let I := maximalIdeal R
  ext x
  trans x ∈ (eval I R (n + 1)).ker
  · change evalₐ I (n + 1) x = 0 ↔ eval I R (n + 1) x = 0
    constructor
    · intro h
      rw [← factor_evalₐ_eq_eval I x (le_of_eq (Ideal.mul_top _).symm), h]
      exact (Ideal.Quotient.factor (le_of_eq (Ideal.mul_top (I ^ (n + 1))).symm)).map_zero
    · intro h
      rw [← factor_eval_eq_evalₐ I x (le_of_eq (Ideal.mul_top _)), h]
      exact (Ideal.Quotient.factor (le_of_eq (Ideal.mul_top (I ^ (n + 1))))).map_zero
  · symm
    rw [maximalIdeal_eq_map, ← Ideal.map_pow, ← Submodule.restrictScalars_mem R,
      ← Ideal.smul_top_eq_map, pow_smul_top_eq_ker_eval I.fg_of_isNoetherianRing]

theorem exists_completion_coefficients {ι : Type*} (c : ∀ n, ι → infinitesimalRing R n)
    (h : ∀ n i, infinitesimalStep K R n (c (n + 1) i) = c n i) :
    ∃ b : ι → AdicCompletion (maximalIdeal R) R, ∀ n i, infinitesimalEval K R n (b i) = c n i := by
  let I := maximalIdeal R
  have aux (i : ι) : ∃ x : AdicCompletion I R, ∀ n, infinitesimalEval K R n x = c n i := by
    let d : ∀ n : ℕ, R ⧸ I ^ n
      | 0 => 0
      | n + 1 => c n i
    have hd : ∀ n : ℕ,
        d n = Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ) (d (n + 1)) := by
      intro n
      cases n with
      | zero =>
        have : Subsingleton (R ⧸ I ^ 0) := by rw [pow_zero, Ideal.one_eq_top]; infer_instance
        exact Subsingleton.elim _ _
      | succ n => exact (h n i).symm
    obtain ⟨x, hx⟩ := completion_lift_sequence I d hd
    exact ⟨x, fun n ↦ hx (n + 1)⟩
  choose b hb using aux
  exact ⟨b, fun n i ↦ hb i n⟩

end

end MerelFD.Polarization

end
