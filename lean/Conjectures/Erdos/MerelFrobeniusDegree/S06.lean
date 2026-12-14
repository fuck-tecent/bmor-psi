import Conjectures.Erdos.MerelFrobeniusDegree.R01
import Mathlib.AlgebraicGeometry.Fiber
import Conjectures.Erdos.MerelFrobeniusDegree.S03
import Conjectures.Erdos.MerelFrobeniusDegree.R02
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Conjectures.Erdos.MerelFrobeniusDegree.S05

-- Seesaw.RelativeConstants
section

/-!
# Global functions on a proper family with a section

Proper preconnected fibres force the map to the spectrum of global
functions to be constant on each underlying fibre. Reducedness is used
only on the total space, after computing the invertibility locus.
-/

namespace MerelFD.Seesaw

open CategoryTheory AlgebraicGeometry

universe u

private theorem toSpecΓ_constant {K : Type u} [Field K] {X : Scheme.{u}}
    [PreconnectedSpace X] (p : X ⟶ Spec (.of K)) [IsProper p] (x y : X) :
    X.toSpecΓ x = X.toSpecΓ y := by
  let q := Spec.map ((Scheme.ΓSpecIso (.of K)).inv ≫ p.appTop)
  have hq : X.toSpecΓ ≫ q = p := by
    unfold q
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
      Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  exact MerelFD.Rigidity.affine_constant p q X.toSpecΓ hq x y

variable {X Y : Scheme.{u}} (p : X ⟶ Y) [IsProper p] [∀ y : Y, PreconnectedSpace (p.fiber y)]

/-- The image in the spectrum of global functions is constant on fibres. -/
theorem relative_toSpecΓ_eq {x x' : X} (h : p x = p x') :
    X.toSpecΓ x = X.toSpecΓ x' := by
  let y := p x
  have hm : x' ∈ Set.range (p.fiberι y) := by
    rw [p.range_fiberι]
    exact h.symm
  obtain ⟨v, hv⟩ := hm
  have : IsProper (p.fiberToSpecResidueField y) :=
    inferInstanceAs (IsProper (Limits.pullback.snd p (Y.fromSpecResidueField y)))
  have e := toSpecΓ_constant (K := Y.residueField y) (p.fiberToSpecResidueField y)
    (p.asFiber x) v
  have hc : X.toSpecΓ (p.fiberι y (p.asFiber x)) = X.toSpecΓ (p.fiberι y v) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Scheme.toSpecΓ_naturality,
      Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, e]
  rw [hv, p.fiberι_asFiber] at hc
  exact hc

variable [AlgebraicGeometry.IsReduced X] (s : Y ⟶ X) (hs : s ≫ p = 𝟙 Y)

include hs

/-- Restricting along the section detects equality of global functions. -/
theorem relative_appTop_injective : Function.Injective s.appTop := by
  intro a b hab
  apply sub_eq_zero.mp
  apply eq_zero_of_basicOpen_eq_bot
  apply bot_unique
  intro x hx
  have he : p (s (p x)) = p x := by
    rw [← Scheme.Hom.comp_apply, hs]
    rfl
  have ho : p x ∈ s ⁻¹ᵁ X.basicOpen (a - b) := by
    change s (p x) ∈ X.basicOpen (a - b)
    rw [← X.toSpecΓ_preimage_basicOpen] at hx ⊢
    change X.toSpecΓ (s (p x)) ∈ PrimeSpectrum.basicOpen (a - b)
    rw [relative_toSpecΓ_eq p he]
    exact hx
  rw [s.preimage_basicOpen_top, map_sub, hab, sub_self, Scheme.basicOpen_zero] at ho
  exact False.elim ho

/-- Every global function is pulled back from its restriction to the section. -/
theorem relative_appTop_constant (a : Γ(X, ⊤)) : p.appTop (s.appTop a) = a := by
  apply relative_appTop_injective p s hs
  change (s ≫ p).appTop (s.appTop a) = s.appTop a
  rw [hs, Scheme.Hom.id_appTop]
  rfl

end MerelFD.Seesaw

end

-- Seesaw.RelativeUnits
section

/-!
# Regular units on a proper family with a section

Gluing the units gives a global function. Its restriction to the section
determines every germ, so a unit normalized along the section is trivial.
-/

namespace MerelFD.Seesaw

open CategoryTheory AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- A reduced scheme over a finite field is geometrically reduced. -/
theorem geometricallyReduced_finiteField {K : Type u} [Field K] [Fintype K]
    [AlgebraicGeometry.IsReduced X] (p : X ⟶ Spec (.of K)) : GeometricallyReduced p := by
  constructor
  rw [geometrically_iff_of_isClosedUnderIsomorphisms]
  intro L _ q
  have : AlgebraicGeometry.IsReduced (Spec (.of L)) := (affine_isReduced_iff _).mpr inferInstance
  exact MerelFD.Rigidity.isReduced_pullback_finiteField p q

variable (p : X ⟶ Y) [IsProper p] [∀ y : Y, PreconnectedSpace (p.fiber y)]
    [AlgebraicGeometry.IsReduced X] (s : Y ⟶ X) (hs : s ≫ p = 𝟙 Y)
    (a : UnitField X) (ha : ∀ x, UnitRegularAt a x)

include hs ha

/-- Regular units are pulled back from their restriction to the section. -/
theorem relative_unit_pull : unitPull p (unitPull s a) = a := by
  obtain ⟨z, hz, _⟩ := unit_gluing ⊤ a (fun x _ => ha x)
  rw [← unitPull_comp]
  let f := p ≫ s
  have hc : f.appTop (z : Γ(X, ⊤)) = (z : Γ(X, ⊤)) := relative_appTop_constant p s hs _
  funext x
  apply Units.ext
  change f.stalkMap x (a (f x) : X.presheaf.stalk (f x)) = (a x : X.presheaf.stalk x)
  exact (congrArg (f.stalkMap x).hom (hz (f x) trivial).symm).trans
    ((f.germ_stalkMap_apply ⊤ x trivial (z : Γ(X, ⊤))).trans
      ((congrArg (X.presheaf.germ ⊤ x trivial) hc).trans (hz x trivial)))

/-- A regular unit restricting to one along the section equals one. -/
theorem relative_unit_eq_one (h : unitPull s a = 1) : a = 1 :=
  (relative_unit_pull p s hs a ha).symm.trans ((congrArg (unitPull p) h).trans (map_one _))

end MerelFD.Seesaw

end

-- Seesaw.NormalizedFrame
section

/-!
# Normalizing a frame along a section

The quotient of two frames is regular. Pulling such a quotient back
from the section corrects a chosen frame to have the prescribed restriction.
-/

namespace MerelFD.Seesaw

open CategoryTheory AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

private theorem regular_quotient_of_frames {L : GermLine X} {a a' : UnitField X}
    (ha : IsFrame L a) (ha' : IsFrame L a') (x : X) : UnitRegularAt (a / a') x := by
  have h := unit_regular_div (ha x) (ha' x)
  rw [div_div_div_cancel_right] at h
  exact h

variable (p : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ p = 𝟙 Y) (L : GermLine X)

include hs

/-- Any prescribed frame along a section extends to a frame of a trivial line. -/
theorem normalize_along (h : Trivial L) (b : UnitField Y) (hb : IsFrame (linePull s L) b) :
    ∃ a : UnitField X, IsFrame L a ∧ unitPull s a = b := by
  obtain ⟨a, ha⟩ := h
  have hr := regular_quotient_of_frames hb (isFrame_pull s ha)
  refine ⟨unitPull p (b / unitPull s a) * a, fun x => ?_, ?_⟩
  · rw [FrameAt, mul_div_assoc]
    exact unit_regular_mul (unit_regular_pull p (hr (p x))) (ha x)
  · rw [map_mul, ← unitPull_comp, hs, unitPull_id, div_mul_cancel]

variable [IsProper p] [GeometricallyConnected p] [AlgebraicGeometry.IsReduced X]

/-- Two frames that agree along the section coincide on the total space. -/
theorem normalized_frame_unique (a a' : UnitField X) (ha : IsFrame L a) (ha' : IsFrame L a')
    (he : unitPull s a = unitPull s a') : a = a' := by
  apply div_eq_one.mp
  apply relative_unit_eq_one p s hs _ (regular_quotient_of_frames ha ha')
  rw [map_div, he, div_self']

/-- A trivial line admits a unique frame with prescribed restriction to the section. -/
theorem normalized_frame_existsUnique (h : Trivial L) (b : UnitField Y)
    (hb : IsFrame (linePull s L) b) :
    ∃! a : UnitField X, IsFrame L a ∧ unitPull s a = b := by
  obtain ⟨a, ha, he⟩ := normalize_along p s hs L h b hb
  exact ⟨a, ⟨ha, he⟩, fun a' h' => normalized_frame_unique p s hs L a' a h'.1 ha
    (h'.2.trans he.symm)⟩

end MerelFD.Seesaw

end

-- Seesaw.OverlapMap
section

/-!
# Comparing overlaps before and after pullback

Two charts over the base give two pullbacks over X. Their overlap maps to
the pullback of the original overlap, compatibly with both projections.
-/

namespace MerelFD.Seesaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {X Y U V : Scheme.{u}} (p : X ⟶ Y) (j : U ⟶ Y) (k : V ⟶ Y)

/-- A jointly surjective family remains jointly surjective after base change. -/
theorem pullback_open_cover {ι : Type*} {Z : ι → Scheme.{u}} (j : ∀ i, Z i ⟶ Y)
    (hc : ∀ y : Y, ∃ i, y ∈ Set.range (j i)) (x : X) :
    ∃ i, x ∈ Set.range (pullback.fst p (j i)) := by
  obtain ⟨i, hi⟩ := hc (p x)
  refine ⟨i, ?_⟩
  rw [Scheme.Pullback.range_fst]
  exact hi


private noncomputable def overlapToBase :
    pullback (pullback.fst p j) (pullback.fst p k) ⟶ pullback j k :=
  pullback.lift ((pullback.fst (pullback.fst p j) (pullback.fst p k)) ≫ pullback.snd p j) ((pullback.snd (pullback.fst p j) (pullback.fst p k)) ≫ pullback.snd p k) (by
    rw [Category.assoc, Category.assoc, ← pullback.condition, ← pullback.condition,
      ← Category.assoc, pullback.condition, Category.assoc])

/-- The comparison from the overlap over X to the pullback of the base overlap. -/
noncomputable def toBaseOverlap :
    pullback (pullback.fst p j) (pullback.fst p k) ⟶ pullback p ((pullback.fst j k ≫ j)) :=
  pullback.lift ((pullback.fst (pullback.fst p j) (pullback.fst p k)) ≫ pullback.fst p j) (overlapToBase p j k) (by
    unfold overlapToBase
    rw [← Category.assoc _ (pullback.fst j k), pullback.lift_fst, Category.assoc,
      Category.assoc, pullback.condition])

theorem toBaseOverlap_X :
    toBaseOverlap p j k ≫ pullback.fst p ((pullback.fst j k ≫ j)) = (pullback.fst (pullback.fst p j) (pullback.fst p k)) ≫ pullback.fst p j :=
  pullback.lift_fst _ _ _

theorem toBaseOverlap_U :
    toBaseOverlap p j k ≫ pullback.snd p ((pullback.fst j k ≫ j)) ≫ pullback.fst j k = (pullback.fst (pullback.fst p j) (pullback.fst p k)) ≫ pullback.snd p j := by
  rw [toBaseOverlap, ← Category.assoc, pullback.lift_snd, overlapToBase, pullback.lift_fst]

theorem toBaseOverlap_V :
    toBaseOverlap p j k ≫ pullback.snd p ((pullback.fst j k ≫ j)) ≫ pullback.snd j k = (pullback.snd (pullback.fst p j) (pullback.fst p k)) ≫ pullback.snd p k := by
  rw [toBaseOverlap, ← Category.assoc, pullback.lift_snd, overlapToBase, pullback.lift_snd]

theorem toBaseOverlap_left :
    toBaseOverlap p j k ≫ pullback.map p ((pullback.fst j k ≫ j)) p j (𝟙 _) (pullback.fst j k) (𝟙 _)
      (by simp) (by simp) = (pullback.fst (pullback.fst p j) (pullback.fst p k)) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.comp_id, toBaseOverlap_X]
  · rw [Category.assoc, pullback.lift_snd, toBaseOverlap_U]

theorem toBaseOverlap_right :
    toBaseOverlap p j k ≫ pullback.map p ((pullback.fst j k ≫ j)) p k (𝟙 _) (pullback.snd j k) (𝟙 _)
      (by simp) (by rw [Category.comp_id, pullback.condition]) = (pullback.snd (pullback.fst p j) (pullback.fst p k)) := by
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.comp_id, toBaseOverlap_X, pullback.condition]
  · rw [Category.assoc, pullback.lift_snd, toBaseOverlap_V]

end MerelFD.Seesaw

end

-- Seesaw.NormalizedOverlap
section

/-! Agreement of normalized local frames on overlapping base charts. -/

namespace MerelFD.Seesaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u

variable {X Y U V W : Scheme.{u}} (p : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ p = 𝟙 _)
    (L : GermLine X) (b : UnitField Y)

/-- Normalize each chart using the same frame on the given section. -/
theorem frame_over_chart (hb : IsFrame (linePull s L) b) (j : U ⟶ Y)
    (h : Trivial (linePull (pullback.fst p j) L)) :
    ∃ a, IsFrame (linePull (pullback.fst p j) L) a ∧
      unitPull (sectionLift p s hs j) a = unitPull j b := by
  refine normalize_along (pullback.snd p j) _ (sectionLift_snd p s hs j) _ h _ ?_
  rw [← linePull_comp, sectionLift_fst, linePull_comp]
  exact isFrame_pull j hb

private theorem restrict_frame (j : U ⟶ Y) [IsOpenImmersion j] (w : W ⟶ Y)
    (h : W ⟶ U) (hw : h ≫ j = w)
    (m : pullback p w ⟶ pullback p j) (hm : m ≫ pullback.fst p j = pullback.fst p w)
    (a : UnitField (pullback p j))
    (ha : IsFrame (linePull (pullback.fst p j) L) a)
    (he : unitPull (sectionLift p s hs j) a = unitPull j b) :
    IsFrame (linePull (pullback.fst p w) L) (unitPull m a) ∧
      unitPull (sectionLift p s hs w) (unitPull m a) = unitPull w b := by
  have hc : sectionLift p s hs w ≫ m = h ≫ sectionLift p s hs j := by
    apply (cancel_mono (pullback.fst p j)).mp
    rw [Category.assoc, hm, sectionLift_fst, Category.assoc, sectionLift_fst,
      ← Category.assoc, hw]
  constructor
  · rw [← hm, linePull_comp]
    exact isFrame_pull m ha
  · rw [← unitPull_comp, hc, unitPull_comp, he, ← unitPull_comp, hw]

variable [IsProper p] [GeometricallyConnected p] [IsReduced X]

theorem normalized_agree (j : U ⟶ Y) (k : V ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion k]
    (a : UnitField (pullback p j)) (a' : UnitField (pullback p k))
    (ha : IsFrame (linePull (pullback.fst p j) L) a)
    (ha' : IsFrame (linePull (pullback.fst p k) L) a')
    (he : unitPull (sectionLift p s hs j) a = unitPull j b)
    (he' : unitPull (sectionLift p s hs k) a' = unitPull k b) :
    unitPull (pullback.fst (pullback.fst p j) (pullback.fst p k)) a =
      unitPull (pullback.snd (pullback.fst p j) (pullback.fst p k)) a' := by
  let w := pullback.fst j k ≫ j
  let u := pullback.map p w p j (𝟙 _) (pullback.fst j k) (𝟙 _) (by simp) (by simp [w])
  let v := pullback.map p w p k (𝟙 _) (pullback.snd j k) (𝟙 _) (by simp)
    (by rw [Category.comp_id]; exact pullback.condition (f := j) (g := k))
  have h₁ := restrict_frame p s hs L b j w (pullback.fst j k) rfl u
    (by simp [u]) a ha he
  have h₂ := restrict_frame p s hs L b k w (pullback.snd j k) pullback.condition.symm v
    (by simp [v]) a' ha' he'
  have : IsReduced (pullback p w) := isReduced_of_isOpenImmersion (pullback.fst p w)
  have h := normalized_frame_unique (pullback.snd p w) _ (sectionLift_snd p s hs w) _
    _ _ h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)
  have e := congrArg (unitPull (toBaseOverlap p j k)) h
  rw [← unitPull_comp, ← unitPull_comp, toBaseOverlap_left, toBaseOverlap_right] at e
  exact e

end MerelFD.Seesaw

end

-- Seesaw.Seesaw
section

/-! # See-saw over an integral locally Noetherian base

The hypotheses on restrictions concern all field-valued points of the
base. In particular they apply at generic points. The normalized result
expresses uniqueness relative to a prescribed trivialization on a section.
-/

namespace MerelFD.Seesaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

theorem trivial_div {L M : GermLine X} (h : Trivial L) (h' : Trivial M) :
    Trivial (L / M) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  refine ⟨a / b, fun x => ?_⟩
  change UnitRegularAt (a / b / (L.val x / M.val x)) x
  rw [div_div_div_comm]
  exact unit_regular_div (ha x) (hb x)

theorem trivial_one (X : Scheme.{u}) : Trivial (1 : GermLine X) :=
  ⟨1, fun x => by
    change UnitRegularAt (1 / 1) x
    rw [div_one]
    exact unit_regular_one x⟩

theorem trivial_field {K : Type u} [Field K] (L : GermLine (Spec (.of K))) : Trivial L := by
  let x : Spec (.of K) := Classical.arbitrary _
  refine ⟨L.val x, fun y => ?_⟩
  rw [FrameAt, Subsingleton.elim x y, div_self']
  exact unit_regular_one y

theorem fibre_trivial_base (p : X ⟶ Y) (M : GermLine Y) :
    FibreTrivial p (linePull p M) := by
  intro K _ q
  rw [← linePull_comp, pullback.condition, linePull_comp]
  exact trivial_pull _ (trivial_field _)

variable [Y.IsSeparated] [IsIntegral Y] [IsLocallyNoetherian Y]
    (p : X ⟶ Y) [IsProper p] [Flat p] [GeometricallyConnected p] [GeometricallyReduced p]
    (s : Y ⟶ X) (hs : s ≫ p = 𝟙 _) (L : GermLine X) (hf : FibreTrivial p L)

include hs hf

/-- Triviality on the section suffices in addition to fibrewise triviality. -/
theorem seesaw (h : Trivial (linePull s L)) : Trivial L := by
  obtain ⟨b, hb⟩ := h
  have : IsReduced X := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian p
  choose V hV hy hv using local_seesaw p s hs L hf
  let j := fun y => (hV y).fromSpec
  have hc : ∀ y : Y, ∃ i, y ∈ Set.range (j i) := by
    intro y
    refine ⟨y, ?_⟩
    rw [show Set.range (j y) = _ from (hV y).range_fromSpec]
    exact hy y
  choose a ha he using fun y => frame_over_chart p s hs L b hb (j y) (hv y)
  exact frame_descent (fun y => pullback.fst p (j y)) (pullback_open_cover p j hc)
    L a ha (fun y z => normalized_agree p s hs L b (j y) (j z)
      (a y) (a z) (ha y) (ha z) (he y) (he z))

theorem seesaw_unique (b : UnitField Y) (hb : IsFrame (linePull s L) b) :
    ∃! a : UnitField X, IsFrame L a ∧ unitPull s a = b := by
  have : IsReduced X := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian p
  exact normalized_frame_existsUnique p s hs L (seesaw p s hs L hf ⟨b, hb⟩) b hb

/-- Without a normalization, the line is isomorphic to the pullback of its
restriction to the section. -/
theorem seesaw_pullback : Trivial (L / linePull p (linePull s L)) := by
  apply seesaw p s hs
  · intro K _ q
    rw [map_div]
    exact trivial_div (hf K q) (fibre_trivial_base p (linePull s L) K q)
  · rw [map_div, ← linePull_comp, hs, linePull_id, div_self']
    exact trivial_one _

end MerelFD.Seesaw

end
