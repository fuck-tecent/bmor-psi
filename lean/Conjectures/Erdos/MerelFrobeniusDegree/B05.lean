import Conjectures.Erdos.MerelFrobeniusDegree.B04
import Conjectures.Erdos.MerelFrobeniusDegree.D15
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.Stalk

-- Polarization.SectionSpace
section

/-!
# The vector space of sections of a line

The structure map sends a field element to a global function and then to
its germs. The resulting action preserves local representability in each
frame.
-/

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw

universe u

namespace MerelFD.Polarization

variable {K : Type u} [Field K] (A : Over (Spec (.of K))) (L : GermLine A.left)

/-- Scalars regarded as families of germs of their pullbacks. -/
noncomputable def sectionScalar : K →+* Coeff A.left :=
  RingHom.pi fun x =>
    (A.left.presheaf.germ ⊤ x trivial).hom.comp
      (A.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)

/-- All sections, with the scalar action induced by the structure morphism. -/
noncomputable def sectionSubmodule :
    let _ := Module.compHom (Coeff A.left) (sectionScalar A)
    Submodule K (Coeff A.left) := by
  let := Module.compHom (Coeff A.left) (sectionScalar A)
  refine { carrier := {a | IsSection L a}, zero_mem' := ?_, add_mem' := ?_, smul_mem' := ?_ }
  · intro a b ha hb x
    obtain ⟨U, hx, z, hz⟩ := ha x
    obtain ⟨V, hx', w, hw⟩ := hb x
    let i : U ⊓ V ⟶ U := homOfLE inf_le_left
    let j : U ⊓ V ⟶ V := homOfLE inf_le_right
    refine ⟨U ⊓ V, ⟨hx, hx'⟩, A.left.presheaf.map i.op z + A.left.presheaf.map j.op w,
      fun y hy => ?_⟩
    exact (map_add (A.left.presheaf.germ (U ⊓ V) y hy).hom _ _).trans
      ((congrArg₂ (· + ·)
        ((A.left.presheaf.germ_res_apply i y hy z).trans (hz y hy.1))
        ((A.left.presheaf.germ_res_apply j y hy w).trans (hw y hy.2))).trans (mul_add _ _ _).symm)
  · intro x
    refine ⟨⊤, trivial, 0, fun y hy => ?_⟩
    exact (map_zero (A.left.presheaf.germ ⊤ y hy).hom).trans (mul_zero _).symm
  · intro c a ha x
    obtain ⟨U, hx, z, hz⟩ := ha x
    let i : U ⟶ ⊤ := homOfLE le_top
    let t := A.hom.appTop ((Scheme.ΓSpecIso (.of K)).inv c)
    refine ⟨U, hx, A.left.presheaf.map i.op t * z, fun y hy => ?_⟩
    exact (map_mul (A.left.presheaf.germ U y hy).hom _ _).trans
      ((congrArg₂ (· * ·) (A.left.presheaf.germ_res_apply i y hy t) (hz y hy)).trans
        (mul_left_comm _ _ _))

/-- The vector space of all sections of the given line. -/
abbrev SectionSpace :=
  let _ := Module.compHom (Coeff A.left) (sectionScalar A)
  ↥(sectionSubmodule A L)

theorem sectionSpace_smul (c : K) (a : SectionSpace A L) (x : A.left) :
    (c • a).val x = sectionScalar A c x * a.val x := rfl

end MerelFD.Polarization

end

-- Polarization.SectionFrame
section

/-!
# A framed system from all sections of a line

On an open with a fixed frame, multiplying the local equations by the
inverse transition units gives compatible regular functions. They glue
on the whole open, so this open works for the entire space of sections.
-/

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw MerelFD.Intersection

universe u

namespace MerelFD.Polarization

variable {X : Scheme.{u}} {L : GermLine X} {a : Coeff X} {u : UnitField X}

private theorem local_equation {x : X} {U : X.Opens} (hx : x ∈ U) (hu : FrameAt L u x)
    (ha : IsSection L a) :
    ∃ (V : X.Opens) (_ : x ∈ V) (_ : V ≤ U) (r : Γ(X, V)),
      ∀ y : X, ∀ hy : y ∈ V, X.presheaf.germ V y hy r = ↑((u y)⁻¹) * a y := by
  obtain ⟨W, hxW, z, hz⟩ := unit_regular_inv hu
  obtain ⟨T, hxT, w, hw⟩ := ha x
  let V := W ⊓ T ⊓ U
  let i : V ⟶ W := homOfLE (inf_le_left.trans inf_le_left)
  let j : V ⟶ T := homOfLE (inf_le_left.trans inf_le_right)
  let r := X.presheaf.map i.op (z : Γ(X, W))
  let s := X.presheaf.map j.op w
  refine ⟨V, ⟨⟨hxW, hxT⟩, hx⟩, inf_le_right, r * s, fun y hy => ?_⟩
  let F := (X.presheaf.germ V y hy).hom
  have hr : F r = ↑((u y / L.val x y)⁻¹) :=
    (X.presheaf.germ_res_apply i y hy (z : Γ(X, W))).trans (hz y hy.1.1)
  have hs : F s = ↑((L.val x y)⁻¹) * a y :=
    (X.presheaf.germ_res_apply j y hy w).trans (hw y hy.1.2)
  change F (r * s) = _
  rw [map_mul, hr, hs, ← mul_assoc, ← Units.val_mul, div_eq_mul_inv, mul_inv, inv_inv,
    mul_inv_cancel_right]

/-- A section has a regular expression on every open carrying a chosen frame. -/
theorem section_on_frame (U : X.Opens) (hu : ∀ x ∈ U, FrameAt L u x) (ha : IsSection L a) :
    ∃ w : Γ(X, U), ∀ x : X, ∀ hx : x ∈ U, X.presheaf.germ U x hx w = ↑((u x)⁻¹) * a x := by
  choose V m hv r hr using fun x : U => local_equation x.2 (hu x x.2) ha
  have hc : U ≤ iSup V := fun y hy =>
    TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y, hy⟩, m ⟨y, hy⟩⟩
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf V r := by
    intro i j
    apply TopCat.Presheaf.section_ext X.sheaf (V i ⊓ V j)
    intro y hy
    have hi := X.presheaf.germ_res_apply (TopologicalSpace.Opens.infLELeft (V i) (V j)) y hy (r i)
    have hj := X.presheaf.germ_res_apply (TopologicalSpace.Opens.infLERight (V i) (V j)) y hy (r j)
    exact (hi.trans (hr i y hy.1)).trans (hj.trans (hr j y hy.2)).symm
  obtain ⟨w, hw, _⟩ := X.sheaf.existsUnique_gluing' V U (fun i => homOfLE (hv i)) hc r hcompat
  refine ⟨w, fun y hy => ?_⟩
  let i : U := ⟨y, hy⟩
  exact (X.presheaf.germ_res_apply (homOfLE (hv i)) y (m i) w).symm.trans
    ((congrArg (X.presheaf.germ (V i) y (m i)) (hw i)).trans (hr i y (m i)))

variable {K : Type u} [Field K] (A : Over (Spec (.of K))) (L : GermLine A.left)
  (h : ∀ x : A.left, ∃ a : Coeff A.left, IsSection L a ∧ IsUnit (a x))

/-- A line without base points gives a framed system on its full space of sections. -/
noncomputable def sectionSystem : FramedSystem A (SectionSpace A L) where
  eval x :=
    { toFun := fun a => a.val x
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  smul x c a := by
    change a.val x ∣ (c • a).val x
    rw [sectionSpace_smul]
    exact dvd_mul_left _ _
  basepoint_free x := by
    obtain ⟨a, ha, hx⟩ := h x
    exact ⟨⟨a, ha⟩, hx⟩
  frame x := by
    obtain ⟨U, hx, hu⟩ := L.property x
    choose f hf using fun a : SectionSpace A L =>
      section_on_frame (u := L.val x) (L := L) (a := a.val) U hu a.property
    refine ⟨U, hx, f, fun y hy => ?_⟩
    exact ⟨_, ((L.val x y)⁻¹).isUnit, fun a => hf a y hy⟩

theorem sectionSystem_eval (x : A.left) (a : SectionSpace A L) :
    (sectionSystem A L h).eval x a = a.val x := rfl

end MerelFD.Polarization

end

-- Polarization.SectionGeneric
section

/-!
# Evaluating a section at the generic point

Scalars act through the germ of their global pullback. On any open frame
the value at the generic point determines the representing function.
-/

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory MerelFD.Seesaw TopologicalSpace

universe u

variable {K : Type u} [Field K] (A : Over (Spec (.of K))) [IsIntegral A.left]

/-- The scalar algebra on the function field obtained from the structure morphism. -/
noncomputable abbrev sectionAlgebra : Algebra K A.left.functionField :=
  ((A.left.presheaf.germ ⊤ (genericPoint A.left) trivial).hom.comp
    (A.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)).toAlgebra

theorem sectionAlgebra_apply (k : K) :
    let _ := sectionAlgebra A
    algebraMap K A.left.functionField k = sectionScalar A k (genericPoint A.left) := rfl

variable (L : GermLine A.left)

/-- Evaluation at the generic point is linear over the base field. -/
noncomputable def sectionGeneric :
    let _ := sectionAlgebra A
    SectionSpace A L →ₗ[K] A.left.functionField := by
  let _ := sectionAlgebra A
  exact
    { toFun := fun a => a.val (genericPoint A.left)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem sectionGeneric_apply (a : SectionSpace A L) :
    sectionGeneric A L a = a.val (genericPoint A.left) := rfl

/-- A section of a line on an integral scheme is determined by its generic value. -/
theorem generic_section_injective : Function.Injective (sectionGeneric A L) := by
  intro a b hab
  rw [sectionGeneric_apply, sectionGeneric_apply] at hab
  apply Subtype.ext
  funext x
  obtain ⟨U, hx, hu⟩ := L.property x
  obtain ⟨r, hr⟩ := section_on_frame (u := L.val x) (L := L) (a := a.val) U hu a.property
  obtain ⟨s, hs⟩ := section_on_frame (u := L.val x) (L := L) (a := b.val) U hu b.property
  have hη : genericPoint A.left ∈ U :=
    ((genericPoint_spec A.left).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩
  have hrs : r = s := by
    apply germ_injective_of_isIntegral A.left (genericPoint A.left) hη
    rw [hr _ hη, hs _ hη, hab]
  apply ((L.val x x)⁻¹).mul_right_inj.mp
  rw [← hr x hx, ← hs x hx, hrs]

end MerelFD.Polarization

end

-- Polarization.SectionSelection
section

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw MerelFD.Intersection

universe u

namespace MerelFD.Polarization

/-- Choose a movable representative of each pulled back line, keeping the
specified divisor at the identity. Each representative comes from an actual
section of the original line pulled back along its map. -/
theorem choose_represented_sections {K : Type u} [Field K]
    {A : Over (Spec (.of K))} [IsProper A.hom] [IrreducibleSpace A.left]
    (L : GermLine A.left) (D : Movable A.left) (hD : Represents L D.val)
    (h : ∀ x : A.left, ∃ a : Coeff A.left, IsSection L a ∧ IsUnit (a x))
    {S : Type*} (e : S) (f : S → (A ⟶ A)) (he : f e = 𝟙 A) :
    ∃ m : S → Movable A.left, m e = D ∧
      Nonempty (GeneratedSystem (A := A) (m e) (SectionSpace A L)) ∧
      (∀ s, Represents (linePull (f s).left L) (m s).val) ∧
      (∀ s, Nonempty (Pencil (m s).val ((m e).val.comap (f s).left))) := by
  obtain ⟨a, ha, hstalk⟩ := hD
  let F := sectionSystem A L h
  let z : SectionSpace A L := ⟨a, ha⟩
  have hid : F.ideal z = D.val := stalkIdeal_ext fun x =>
    (F.stalkIdeal_ideal z x).trans (hstalk x).symm
  have hz : ((F.ideal z).support : Set A.left) ≠ Set.univ := by
    rw [hid]
    exact movable_support D
  obtain ⟨m, b, _, hme, hm, hp⟩ := choose_pullback_sections F e f he z hz
  refine ⟨m, hme.trans (Subtype.ext hid), ?_, ?_, ?_⟩
  · rw [hme]
    exact ⟨F.generated z hz⟩
  · intro s
    rw [hm s]
    exact represents_comap _ ⟨(b s).val, (b s).property, F.stalkIdeal_ideal (b s)⟩
  · intro s
    rw [hme]
    exact hp s

end MerelFD.Polarization

end

-- Polarization.SectionCenter
section

/-!
# Centers of valuations of the function field

The valuative criterion extends the generic point across a valuation ring.
The image of its closed point supplies a local ring contained in the
valuation ring under the canonical map to the function field.
-/

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

variable {K : Type u} [Field K] (A : Over (Spec (.of K))) [IsIntegral A.left]

private theorem structure_at_generic :
    let _ := sectionAlgebra A
    A.left.fromSpecStalk (genericPoint A.left) ≫ A.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K A.left.functionField)) := by
  let _ := sectionAlgebra A
  let q := (Scheme.ΓSpecIso (.of K)).inv ≫ A.hom.appTop
  have hq : A.left.toSpecΓ ≫ Spec.map q = A.hom := by
    unfold q
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality,
      Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
  rw [← hq, ← Category.assoc, Scheme.fromSpecStalk_toSpecΓ, ← Spec.map_comp]
  rfl

/-- Each valuation ring containing the base field contains the local ring at some point. -/
theorem valuation_center [UniversallyClosed A.hom] (V : ValuationSubring A.left.functionField)
    (hV : let _ := sectionAlgebra A
          ∀ k : K, algebraMap K A.left.functionField k ∈ V) :
    ∃ x : A.left, ∀ a : A.left.presheaf.stalk x,
      algebraMap (A.left.presheaf.stalk x) A.left.functionField a ∈ V := by
  let _ := sectionAlgebra A
  let f : CommRingCat.of K ⟶ CommRingCat.of V :=
    CommRingCat.ofHom ((algebraMap K A.left.functionField).codRestrict V.toSubring hV)
  let i : CommRingCat.of V ⟶ A.left.functionField :=
    CommRingCat.ofHom (algebraMap V A.left.functionField)
  have w : A.left.fromSpecStalk (genericPoint A.left) ≫ A.hom = Spec.map i ≫ Spec.map f := by
    rw [← Spec.map_comp]
    exact structure_at_generic A
  have hv : ValuativeCriterion.Existence A.hom := by
    have h : UniversallyClosed A.hom := inferInstance
    rw [UniversallyClosed.eq_valuativeCriterion] at h
    exact h.1
  let sq : ValuativeCommSq A.hom :=
    { R := V
      K := A.left.functionField
      i₁ := A.left.fromSpecStalk (genericPoint A.left)
      i₂ := Spec.map f
      commSq := ⟨w⟩ }
  obtain ⟨g, hg, _⟩ := (hv sq).exists_lift
  change Spec.map i ≫ g = A.left.fromSpecStalk (genericPoint A.left) at hg
  let x := g (closedPoint V)
  have hs : genericPoint A.left ⤳ x := (genericPoint_spec A.left).specializes trivial
  have he : Scheme.stalkClosedPointTo g ≫ i = A.left.presheaf.stalkSpecializes hs := by
    apply Spec.map_injective
    apply (cancel_mono (A.left.fromSpecStalk x)).mp
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]
    exact (congrArg (fun t => Spec.map i ≫ t)
      (Scheme.Spec_stalkClosedPointTo_fromSpecStalk g)).trans hg
  refine ⟨x, fun a => ?_⟩
  have e : ((Scheme.stalkClosedPointTo g a : V) : A.left.functionField) =
      algebraMap (A.left.presheaf.stalk x) A.left.functionField a :=
    congrArg (fun t : A.left.presheaf.stalk x ⟶ A.left.functionField => t a) he
  exact e ▸ (Scheme.stalkClosedPointTo g a : V).property

end MerelFD.Polarization

end
