import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.Separated

-- Seesaw.GermUnits
section

/-!
# Families of units in the stalks

A unit field is an arbitrary family of units. Regularity at a point asks
for a single unit section representing the family on a neighbourhood.
-/

namespace MerelFD.Seesaw

open CategoryTheory AlgebraicGeometry

universe u

abbrev UnitField (X : Scheme.{u}) := ∀ x : X, (X.presheaf.stalk x)ˣ

variable {X Y Z : Scheme.{u}}

/-- Pull back an arbitrary family of units along the stalk maps. -/
noncomputable def unitPull (f : Y ⟶ X) : UnitField X →* UnitField Y where
  toFun a y := Units.map (f.stalkMap y).hom.toMonoidHom (a (f y))
  map_one' := funext fun y => map_one (Units.map (f.stalkMap y).hom.toMonoidHom)
  map_mul' a b := funext fun y => map_mul (Units.map (f.stalkMap y).hom.toMonoidHom)
    (a (f y)) (b (f y))

theorem unitPull_apply (f : Y ⟶ X) (a : UnitField X) (y : Y) :
    unitPull f a y = Units.map (f.stalkMap y).hom.toMonoidHom (a (f y)) := rfl

@[simp]
theorem unitPull_id (a : UnitField X) : unitPull (𝟙 X) a = a := by
  funext x
  change Units.map ((𝟙 X : X ⟶ X).stalkMap x).hom.toMonoidHom (a x) = a x
  rw [Scheme.Hom.stalkMap_id]
  rfl

theorem unitPull_comp (f : Y ⟶ X) (g : X ⟶ Z) (a : UnitField Z) :
    unitPull (f ≫ g) a = unitPull f (unitPull g a) := by
  funext y
  change Units.map ((f ≫ g).stalkMap y).hom.toMonoidHom (a (g (f y))) = _
  rw [Scheme.Hom.stalkMap_comp]
  rfl

/-- Regularity of the family on some neighbourhood of the given point. -/
def UnitRegularAt (a : UnitField X) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ ∃ z : Γ(X, U)ˣ,
    ∀ y : X, ∀ hy : y ∈ U, X.presheaf.germ U y hy (z : Γ(X, U)) = (a y : X.presheaf.stalk y)

theorem unit_regular_open (a : UnitField X) : IsOpen {x | UnitRegularAt a x} := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨U, hx, z, hz⟩
  exact ⟨U, fun y hy => ⟨U, hy, z, hz⟩, U.isOpen, hx⟩

theorem unit_regular_one (x : X) : UnitRegularAt 1 x := by
  refine ⟨⊤, trivial, 1, fun y hy => ?_⟩
  exact map_one (X.presheaf.germ ⊤ y hy).hom

variable {a b : UnitField X} {x : X}

theorem unit_regular_inv (ha : UnitRegularAt a x) : UnitRegularAt a⁻¹ x := by
  obtain ⟨U, hx, z, hz⟩ := ha
  refine ⟨U, hx, z⁻¹, fun y hy => ?_⟩
  let F := Units.map (X.presheaf.germ U y hy).hom.toMonoidHom
  have h : F z = a y := Units.ext (hz y hy)
  exact congrArg Units.val ((map_inv F z).trans (congrArg Inv.inv h))

theorem unit_regular_mul (ha : UnitRegularAt a x) (hb : UnitRegularAt b x) :
    UnitRegularAt (a * b) x := by
  obtain ⟨U, hx, z, hz⟩ := ha
  obtain ⟨V, hx', w, hw⟩ := hb
  let i : U ⊓ V ⟶ U := homOfLE inf_le_left
  let j : U ⊓ V ⟶ V := homOfLE inf_le_right
  let r := Units.map (X.presheaf.map i.op).hom.toMonoidHom z
  let s := Units.map (X.presheaf.map j.op).hom.toMonoidHom w
  refine ⟨U ⊓ V, ⟨hx, hx'⟩, r * s, fun y hy => ?_⟩
  let F := (X.presheaf.germ (U ⊓ V) y hy).hom
  have h₁ : F r = (a y : X.presheaf.stalk y) :=
    (X.presheaf.germ_res_apply i y hy (z : Γ(X, U))).trans (hz y hy.1)
  have h₂ : F s = (b y : X.presheaf.stalk y) :=
    (X.presheaf.germ_res_apply j y hy (w : Γ(X, V))).trans (hw y hy.2)
  exact (map_mul F (r : Γ(X, U ⊓ V)) (s : Γ(X, U ⊓ V))).trans (congrArg₂ (· * ·) h₁ h₂)

theorem unit_regular_div (ha : UnitRegularAt a x) (hb : UnitRegularAt b x) :
    UnitRegularAt (a / b) x := by
  rw [div_eq_mul_inv]
  exact unit_regular_mul ha (unit_regular_inv hb)

theorem unit_regular_pull (f : Y ⟶ X) {y : Y} (ha : UnitRegularAt a (f y)) :
    UnitRegularAt (unitPull f a) y := by
  obtain ⟨U, hy, z, hz⟩ := ha
  refine ⟨f ⁻¹ᵁ U, hy, Units.map (f.app U).hom.toMonoidHom z, fun w hw => ?_⟩
  exact (f.germ_stalkMap_apply U w hw (z : Γ(X, U))).symm.trans
    (congrArg (f.stalkMap w).hom (hz (f w) hw))

end MerelFD.Seesaw

end

-- Seesaw.GermGluing
section

/-!
# Gluing regular families of units

Representatives on small neighbourhoods agree as sections on each overlap
because all their germs agree. The glued section is a unit by the stalk
criterion for invertibility.
-/

namespace MerelFD.Seesaw

open CategoryTheory AlgebraicGeometry

universe u

variable {X : Scheme.{u}} {a b : UnitField X} {x : X}

private theorem exists_unit_on_subset (ha : UnitRegularAt a x) {U : X.Opens} (hx : x ∈ U) :
    ∃ (V : X.Opens) (_ : x ∈ V) (_ : V ≤ U) (z : Γ(X, V)ˣ),
      ∀ y : X, ∀ hy : y ∈ V, X.presheaf.germ V y hy (z : Γ(X, V)) = (a y : X.presheaf.stalk y) := by
  obtain ⟨W, hxW, z, hz⟩ := ha
  let i : W ⊓ U ⟶ W := homOfLE inf_le_left
  refine ⟨W ⊓ U, ⟨hxW, hx⟩, inf_le_right,
    Units.map (X.presheaf.map i.op).hom.toMonoidHom z, fun y hy => ?_⟩
  exact (X.presheaf.germ_res_apply i y hy (z : Γ(X, W))).trans (hz y hy.1)

/-- Regularity depends only on the values in a neighbourhood of the point. -/
theorem unit_regular_congr (ha : UnitRegularAt a x) {U : X.Opens} (hx : x ∈ U)
    (h : ∀ y ∈ U, a y = b y) : UnitRegularAt b x := by
  obtain ⟨V, hxV, hVU, z, hz⟩ := exists_unit_on_subset ha hx
  refine ⟨V, hxV, z, fun y hy => ?_⟩
  exact (hz y hy).trans (congrArg Units.val (h y (hVU hy)))

/-- A unit field that is locally regular throughout U is represented there
by exactly one invertible section. -/
theorem unit_gluing (U : X.Opens) (a : UnitField X) (h : ∀ x ∈ U, UnitRegularAt a x) :
    ∃! z : Γ(X, U)ˣ, ∀ x : X, ∀ hx : x ∈ U,
      X.presheaf.germ U x hx (z : Γ(X, U)) = (a x : X.presheaf.stalk x) := by
  choose V m hv z hz using fun x : U => exists_unit_on_subset (h x x.2) x.2
  let r (i : U) : Γ(X, V i) := z i
  have hc : U ≤ iSup V := by
    intro y hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hy⟩, m ⟨y, hy⟩⟩
  have hr : TopCat.Presheaf.IsCompatible X.presheaf V r := by
    intro i j
    apply TopCat.Presheaf.section_ext X.sheaf (V i ⊓ V j)
    intro y hy
    have hi := X.presheaf.germ_res_apply (TopologicalSpace.Opens.infLELeft (V i) (V j)) y hy (r i)
    have hj := X.presheaf.germ_res_apply (TopologicalSpace.Opens.infLERight (V i) (V j)) y hy (r j)
    exact (hi.trans (hz i y hy.1)).trans (hj.trans (hz j y hy.2)).symm
  obtain ⟨w, hw, _⟩ := X.sheaf.existsUnique_gluing' V U (fun i => homOfLE (hv i)) hc r hr
  have hwg (y : X) (hy : y ∈ U) : X.presheaf.germ U y hy w = (a y : X.presheaf.stalk y) := by
    let i : U := ⟨y, hy⟩
    exact (X.presheaf.germ_res_apply (homOfLE (hv i)) y (m i) w).symm.trans
      ((congrArg (X.presheaf.germ (V i) y (m i)) (hw i)).trans (hz i y (m i)))
  have hu : IsUnit w := X.toRingedSpace.isUnit_of_isUnit_germ U w fun y hy =>
    (hwg y hy).symm ▸ (a y).isUnit
  refine ⟨hu.unit, hwg, fun t ht => Units.ext ?_⟩
  exact TopCat.Presheaf.section_ext X.sheaf U _ _ fun y hy => (ht y hy).trans (hwg y hy).symm

end MerelFD.Seesaw

end

-- Seesaw.Lines
section

/-!
# Lines from local frames in the stalks

A frame at each point is represented by a family of units. Around each
point its chosen frame agrees with the frames of nearby points up to a
regular unit. Multiplication acts on all the representatives at once.
-/

namespace MerelFD.Seesaw

open CategoryTheory AlgebraicGeometry

universe u

/-- The local compatibility condition is stable under products and inverses. -/
def lineGroup (X : Scheme.{u}) : Subgroup (X → UnitField X) where
  carrier := {F | ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    ∀ y : X, y ∈ U → UnitRegularAt (F x / F y) y}
  one_mem' := by
    intro x
    refine ⟨⊤, trivial, fun y _ => ?_⟩
    change UnitRegularAt (1 / 1) y
    rw [div_one]
    exact unit_regular_one y
  mul_mem' {F G} hF hG := by
    intro x
    obtain ⟨U, hx, hu⟩ := hF x
    obtain ⟨V, hx', hv⟩ := hG x
    refine ⟨U ⊓ V, ⟨hx, hx'⟩, fun y hy => ?_⟩
    change UnitRegularAt (F x * G x / (F y * G y)) y
    rw [mul_div_mul_comm]
    exact unit_regular_mul (hu y hy.1) (hv y hy.2)
  inv_mem' {F} hF := by
    intro x
    obtain ⟨U, hx, hu⟩ := hF x
    refine ⟨U, hx, fun y hy => ?_⟩
    change UnitRegularAt ((F x)⁻¹ / (F y)⁻¹) y
    rw [← inv_div']
    exact unit_regular_inv (hu y hy)

abbrev GermLine (X : Scheme.{u}) := ↥(lineGroup X)

variable {X Y Z : Scheme.{u}}

/-- The candidate differs from the frame at the point by a regular unit. -/
def FrameAt (L : GermLine X) (a : UnitField X) (x : X) : Prop :=
  UnitRegularAt (a / L.val x) x

def IsFrame (L : GermLine X) (a : UnitField X) : Prop := ∀ x, FrameAt L a x

def Trivial (L : GermLine X) : Prop := ∃ a, IsFrame L a

/-- Pull the representatives and their transition units back together. -/
noncomputable def linePull (f : Y ⟶ X) : GermLine X →* GermLine Y where
  toFun L := ⟨fun y => unitPull f (L.val (f y)), by
    intro y
    obtain ⟨U, hy, hu⟩ := L.property (f y)
    refine ⟨f ⁻¹ᵁ U, hy, fun z hz => ?_⟩
    change UnitRegularAt (unitPull f (L.val (f y)) / unitPull f (L.val (f z))) z
    rw [← map_div]
    exact unit_regular_pull f (hu (f z) hz)⟩
  map_one' := Subtype.ext (funext fun _ => map_one (unitPull f))
  map_mul' L M := Subtype.ext (funext fun y => map_mul (unitPull f) (L.val (f y)) (M.val (f y)))

theorem linePull_apply (f : Y ⟶ X) (L : GermLine X) (y : Y) :
    (linePull f L).val y = unitPull f (L.val (f y)) := rfl

@[simp]
theorem linePull_id (L : GermLine X) : linePull (𝟙 X) L = L :=
  Subtype.ext (funext fun x => unitPull_id (L.val x))

theorem linePull_comp (f : Y ⟶ X) (g : X ⟶ Z) (L : GermLine Z) :
    linePull (f ≫ g) L = linePull f (linePull g L) :=
  Subtype.ext (funext fun y => unitPull_comp f g (L.val (g (f y))))

variable {L : GermLine X} {a : UnitField X}

theorem frameAt_pull (f : Y ⟶ X) {y : Y} (ha : FrameAt L a (f y)) :
    FrameAt (linePull f L) (unitPull f a) y := by
  rw [FrameAt, linePull_apply, ← map_div]
  exact unit_regular_pull f ha

theorem isFrame_pull (f : Y ⟶ X) (ha : IsFrame L a) :
    IsFrame (linePull f L) (unitPull f a) :=
  fun y => frameAt_pull f (ha (f y))

theorem trivial_pull (f : Y ⟶ X) (hL : Trivial L) : Trivial (linePull f L) := by
  obtain ⟨a, ha⟩ := hL
  exact ⟨unitPull f a, isFrame_pull f ha⟩

end MerelFD.Seesaw

end

-- Seesaw.UnitOpen
section

/-!
# Unit fields on open subschemes

Along an open immersion, the stalk maps are isomorphisms and every open
subset of the source identifies with its image. Hence arbitrary unit fields
extend as families, and regularity can be checked after restriction.
-/

namespace MerelFD.Seesaw

open CategoryTheory AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]

private theorem stalkUnits_bijective (y : Y) :
    Function.Bijective (Units.map (f.stalkMap y).hom.toMonoidHom) :=
  Units.map_bijective (ConcreteCategory.bijective_of_isIso (f.stalkMap y))

theorem unitPull_eq_at (a b : UnitField X) (y : Y) :
    unitPull f a y = unitPull f b y ↔ a (f y) = b (f y) :=
  (stalkUnits_bijective f y).injective.eq_iff

/-- An arbitrary unit field on an open subscheme extends by one outside the
image. No regularity along the boundary is asserted. -/
theorem unitPull_surjective : Function.Surjective (unitPull f) := by
  intro b
  choose u hu using fun y => (stalkUnits_bijective f y).surjective (b y)
  have ht (x : X) : ∃ v : (X.presheaf.stalk x)ˣ, ∀ y (e : f y = x), (e ▸ u y) = v := by
    by_cases hx : x ∈ Set.range f
    · obtain ⟨y, rfl⟩ := hx
      refine ⟨u y, fun z hz => ?_⟩
      obtain rfl := f.isOpenEmbedding.injective hz
      rfl
    · exact ⟨1, fun y e => False.elim (hx ⟨y, e⟩)⟩
  choose a ha using ht
  refine ⟨a, funext fun y => ?_⟩
  rw [unitPull_apply, ← ha (f y) y rfl]
  exact hu y

/-- A regular representative on an open subscheme gives a representative
on its open image. -/
theorem unit_regular_of_open {a : UnitField X} {y : Y}
    (h : UnitRegularAt (unitPull f a) y) : UnitRegularAt a (f y) := by
  obtain ⟨U, hy, z, hz⟩ := h
  let t := Units.map (f.appIso U).inv.hom.toMonoidHom z
  refine ⟨f ''ᵁ U, (f.apply_mem_image_iff).mpr hy, t, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  let i : f ⁻¹ᵁ f ''ᵁ U ⟶ U := eqToHom (f.preimage_image_eq U)
  have e : f.app (f ''ᵁ U) (t : Γ(X, f ''ᵁ U)) = Y.presheaf.map i.op (z : Γ(Y, U)) :=
    congrArg (fun g : Γ(Y, U) ⟶ Γ(Y, f ⁻¹ᵁ f ''ᵁ U) => g z) (f.appIso_inv_app U)
  have h' : f w ∈ f ''ᵁ U := (f.apply_mem_image_iff).mpr hw
  apply (ConcreteCategory.bijective_of_isIso (f.stalkMap w)).injective
  exact (f.germ_stalkMap_apply _ w h' (t : Γ(X, f ''ᵁ U))).trans
    ((congrArg (Y.presheaf.germ _ w h') e).trans
      ((Y.presheaf.germ_res_apply i w h' (z : Γ(Y, U))).trans (hz w hw)))

theorem unit_regular_of_cover {ι : Type*} {V : ι → Scheme.{u}}
    (j : ∀ i, V i ⟶ X) [∀ i, IsOpenImmersion (j i)]
    (hc : ∀ x : X, ∃ i, x ∈ Set.range (j i)) (a : UnitField X)
    (ha : ∀ i y, UnitRegularAt (unitPull (j i) a) y) (x : X) : UnitRegularAt a x := by
  obtain ⟨i, y, rfl⟩ := hc x
  exact unit_regular_of_open (j i) (ha i y)

theorem unit_regular_of_openCover (U : X.OpenCover) (a : UnitField X)
    (ha : ∀ i y, UnitRegularAt (unitPull (U.f i) a) y) (x : X) : UnitRegularAt a x :=
  unit_regular_of_cover U.f U.exists_eq a ha x

end MerelFD.Seesaw

end

-- Seesaw.FrameDescent
section

/-!
# Descent of compatible frames on open covers

First glue the underlying unit fields pointwise. Compatibility on the
fibre products makes the values independent of the chart. The frame
condition then follows by checking regularity on each open subscheme.
-/

namespace MerelFD.Seesaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {ι : Type*} {X : Scheme.{u}} {Y : ι → Scheme.{u}}
  (f : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (f i)]
  (hc : ∀ x : X, ∃ i, x ∈ Set.range (f i))

include hc

/-- Compatible unit fields on an open cover descend uniquely, without any
regularity hypothesis. -/
theorem unitField_descent (a : ∀ i, UnitField (Y i))
    (hag : ∀ i j, unitPull (pullback.fst (f i) (f j)) (a i) =
      unitPull (pullback.snd (f i) (f j)) (a j)) :
    ∃! b : UnitField X, ∀ i, unitPull (f i) b = a i := by
  choose u hu using fun i => unitPull_surjective (f i) (a i)
  have h (i j : ι) (x : X) (hi : x ∈ Set.range (f i)) (hj : x ∈ Set.range (f j)) :
      u i x = u j x := by
    obtain ⟨y, rfl⟩ := hi
    have hy : y ∈ Set.range (pullback.fst (f i) (f j)) := by
      rw [Scheme.Pullback.range_fst]
      exact hj
    obtain ⟨z, rfl⟩ := hy
    let v := pullback.fst (f i) (f j) ≫ f i
    have he : unitPull v (u i) = unitPull v (u j) := by
      unfold v
      rw [unitPull_comp, hu, hag, ← hu j, ← unitPull_comp, pullback.condition]
    exact (unitPull_eq_at v (u i) (u j) z).mp (congrFun he z)
  obtain ⟨c, hc'⟩ := Classical.axiomOfChoice hc
  let b : UnitField X := fun x => u (c x) x
  have hb (i : ι) : unitPull (f i) b = a i := by
    rw [← hu i]
    funext y
    exact (unitPull_eq_at (f i) b (u i) y).mpr (h _ _ _ (hc' _) ⟨y, rfl⟩)
  refine ⟨b, hb, fun d hd => ?_⟩
  funext x
  obtain ⟨i, y, rfl⟩ := hc x
  exact (unitPull_eq_at (f i) d b y).mp (congrFun ((hd i).trans (hb i).symm) y)

/-- The descended frame agrees with all the chosen local frames. -/
theorem frame_descent_unique (L : GermLine X) (a : ∀ i, UnitField (Y i))
    (ha : ∀ i, IsFrame (linePull (f i) L) (a i))
    (hag : ∀ i j, unitPull (pullback.fst (f i) (f j)) (a i) =
      unitPull (pullback.snd (f i) (f j)) (a j)) :
    ∃! b : UnitField X, IsFrame L b ∧ ∀ i, unitPull (f i) b = a i := by
  obtain ⟨b, hb, hu⟩ := unitField_descent f hc a hag
  refine ⟨b, ⟨?_, hb⟩, fun d hd => hu d hd.2⟩
  intro x
  obtain ⟨i, y, rfl⟩ := hc x
  apply unit_regular_of_open (f i)
  rw [map_div, hb, ← linePull_apply]
  exact ha i y

theorem frame_descent (L : GermLine X) (a : ∀ i, UnitField (Y i))
    (ha : ∀ i, IsFrame (linePull (f i) L) (a i))
    (hag : ∀ i j, unitPull (pullback.fst (f i) (f j)) (a i) =
      unitPull (pullback.snd (f i) (f j)) (a j)) : Trivial L := by
  obtain ⟨b, ⟨hb, _⟩, _⟩ := frame_descent_unique f hc L a ha hag
  exact ⟨b, hb⟩

end MerelFD.Seesaw

end

-- Seesaw.LineCover
section

/-!
# Finite affine covers with chosen frames

Keep one distinguished chart when passing to a finite affine cover.
Around a point of the base choose that chart to contain the local image
of the section, so evaluation can use a single component of the cover.
-/

namespace MerelFD.Seesaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- Shrink a neighbourhood with a frame to an affine open. -/
theorem exists_affine_frame (L : GermLine X) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧ ∃ e : UnitField X,
      ∀ y ∈ U, FrameAt L e y := by
  obtain ⟨W, hx, hw⟩ := L.property x
  obtain ⟨U, hU, hxU, hu⟩ := exists_isAffineOpen_mem_and_subset hx
  exact ⟨U, hxU, hU, L.val x, fun y hy => hw y (hu hy)⟩

/-- A finite affine cover with frames containing the prescribed chart. -/
theorem finite_frame_cover [CompactSpace X] (L : GermLine X) (U₀ : X.Opens)
    (hU₀ : IsAffineOpen U₀) (e₀ : UnitField X) (he₀ : ∀ x ∈ U₀, FrameAt L e₀ x) :
    ∃ (ι : Type u) (_ : Finite ι) (U : ι → X.Opens) (e : ι → UnitField X),
      (∀ i, IsAffineOpen (U i)) ∧ iSup U = ⊤ ∧ (∀ i x, x ∈ U i → FrameAt L (e i) x) ∧
      ∃ i₀, U i₀ = U₀ := by
  choose V hv hV b hb using exists_affine_frame L
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x => (V x : Set X))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hv x⟩)
  let U : Option F → X.Opens := fun i => Option.elim i U₀ (fun j => V j.val)
  let e : Option F → UnitField X := fun i => Option.elim i e₀ (fun j => b j.val)
  refine ⟨Option F, inferInstance, U, e, ?_, ?_, ?_, none, rfl⟩
  · rintro (_ | j)
    · exact hU₀
    · exact hV j.val
  · apply top_unique
    intro x _
    obtain ⟨j, hj, hx⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ x))
    exact (le_iSup U (some ⟨j, hj⟩)) hx
  · rintro (_ | j)
    · exact he₀
    · exact hb j.val

/-- Choose a base chart so that the image of the section lies in a single
framed affine open and its inverse image on the product is affine. -/
theorem exists_adapted_base [Y.IsSeparated] (p : X ⟶ Y) (s : Y ⟶ X)
    (L : GermLine X) (y : Y) :
    ∃ (V : Y.Opens) (hV : IsAffineOpen V), y ∈ V ∧ IsAffineHom hV.fromSpec ∧
      ∃ U₀ : X.Opens, IsAffineOpen U₀ ∧ V ≤ s ⁻¹ᵁ U₀ ∧
        IsAffineOpen (pullback.fst p hV.fromSpec ⁻¹ᵁ U₀) ∧
        ∃ e₀ : UnitField X, ∀ x ∈ U₀, FrameAt L e₀ x := by
  obtain ⟨U₀, hy, hU₀, e₀, he₀⟩ := exists_affine_frame L (s y)
  obtain ⟨V, hV, hyv, hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ s ⁻¹ᵁ U₀ from hy)
  have hj : IsAffineHom hV.fromSpec := .of_comp hV.fromSpec (terminal.from Y)
  have : IsAffineHom (pullback.fst p hV.fromSpec) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback p hV.fromSpec).flip hj
  exact ⟨V, hV, hyv, hj, U₀, hU₀, hsub, hU₀.preimage _, e₀, he₀⟩

end MerelFD.Seesaw

end
