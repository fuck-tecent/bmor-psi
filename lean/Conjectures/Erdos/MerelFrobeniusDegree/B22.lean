import Conjectures.Erdos.MerelFrobeniusDegree.B21
import Conjectures.Erdos.MerelFrobeniusDegree.B10

-- Polarization.LocalFrameLift
section

/-!
# Local lifts of a prescribed frame

The ratio with a frame on the larger scheme is a regular family of units on
an affine chart. Lift the ratio there, then fill in values outside the chart
using the local lifts around the remaining points.
-/

namespace MerelFD.Polarization

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw

universe u

variable {K R S : Type u} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    (A : Over (Spec (.of K))) [FiniteDimensional K R] [IsLocalRing R]
    [FiniteDimensional K S] [IsLocalRing S] (s : SmallStep K R S)
    (L : GermLine (sectionBaseScheme A R)) (b : UnitField (sectionBaseScheme A S))
    (hb : IsFrame (linePull (sectionBaseMap A s.φ) L) b)

include hb

private theorem lift_on_open (x : A.left) :
    ∃ U : A.left.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∃ a : UnitField (sectionBaseScheme A R),
      (∀ y, sectionBaseFst A S y ∈ U → unitPull (sectionBaseMap A s.φ) a y = b y) ∧
      ∀ w, sectionBaseFst A R w ∈ U → FrameAt L a w := by
  let w := closedSlice A s.π x
  let e := L.val w
  let f := sectionBaseMap A s.φ
  obtain ⟨V, hw, he⟩ := L.property w
  obtain ⟨U, hU, hx, hsub⟩ := closedSlice_neighbourhood A s.π w hw
  have he' (z : sectionBaseScheme A R) (hz : sectionBaseFst A R z ∈ U) : FrameAt L e z :=
    he z (hsub hz)
  have hreg (y : sectionBaseScheme A S) (hy : sectionBaseFst A S y ∈ U) :
      UnitRegularAt (b / unitPull f e) y := by
    have h := unit_regular_div (hb y) (frameAt_pull f (he' (f y) (sectionBasePreimage A s.φ U hy)))
    rw [div_div_div_cancel_right] at h
    exact h
  obtain ⟨u, hu, hl⟩ := small_chart_regular_lift A s hU _ hreg
  refine ⟨U, hU, (closedSlice_apply A s.π x) ▸ hx, u * e, fun y hy => ?_, fun z hz => ?_⟩
  · rw [map_mul, Pi.mul_apply, hl y hy, Pi.div_apply, div_mul_cancel]
  · rw [FrameAt, mul_div_assoc]
    exact unit_regular_mul (hu z hz) (he' z hz)

/-- The frame is regular on the inverse image of the chosen affine open.
Its pullback agrees with the prescribed frame everywhere. -/
theorem local_frame_lift_affine (x : A.left) :
    ∃ U : A.left.Opens, IsAffineOpen U ∧ x ∈ U ∧ ∃ a : UnitField (sectionBaseScheme A R),
      unitPull (sectionBaseMap A s.φ) a = b ∧
      ∀ w, sectionBaseFst A R w ∈ U → FrameAt L a w := by
  classical
  choose U hU hx a hl ha using lift_on_open A s L b hb
  let i : A.left → A.left := fun z => if z ∈ U x then x else z
  have hi (z : A.left) : z ∈ U (i z) := by
    dsimp only [i]
    split
    · assumption
    · exact hx z
  let u : UnitField (sectionBaseScheme A R) := fun w => a (i (sectionBaseFst A R w)) w
  refine ⟨U x, hU x, hx x, u, funext fun y => ?_, fun w hw => ?_⟩
  · refine Eq.trans ?_ (hl _ y (hi (sectionBaseFst A S y)))
    rw [unitPull_apply, unitPull_apply]
    dsimp only [u]
    rw [sectionBaseMap_point]
  · apply unit_regular_congr (ha x w hw) (U := sectionBaseFst A R ⁻¹ᵁ U x) hw
    intro z hz
    change sectionBaseFst A R z ∈ U x at hz
    change a x z / L.val w z = a (i (sectionBaseFst A R z)) z / L.val w z
    simp only [i, hz, ite_true]

theorem local_frame_lift (x : A.left) :
    ∃ U : A.left.Opens, x ∈ U ∧ ∃ a : UnitField (sectionBaseScheme A R),
      unitPull (sectionBaseMap A s.φ) a = b ∧
      ∀ w, sectionBaseFst A R w ∈ U → FrameAt L a w := by
  obtain ⟨U, _, hx, h⟩ := local_frame_lift_affine A s L b hb x
  exact ⟨U, hx, h⟩

end MerelFD.Polarization

end

-- Polarization.NilCorrection
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

private theorem one_add_sqzero {T : Type u} [CommRing T] {e : T} (h : e * e = 0)
    (x y : T) : (1 + e * x) * (1 + e * y) = 1 + e * (x + y) := by
  rw [add_mul, one_mul, mul_add, mul_one, mul_mul_mul_comm e x e y,
    h, zero_mul, add_zero, add_assoc, add_comm (e * y), ← mul_add]

private def unitShift {T : Type u} [CommRing T] {e : T} (h : e * e = 0) (x : T) : Tˣ :=
  ⟨1 + e * x, 1 + e * (-x), by rw [one_add_sqzero h, add_neg_cancel, mul_zero, add_zero],
    by rw [one_add_sqzero h, neg_add_cancel, mul_zero, add_zero]⟩

variable (s : SmallStep K R S)

theorem scalar_square_zero (w : sectionBaseScheme A R) :
    ringScalar (sectionBaseSnd A R) s.ε w * ringScalar (sectionBaseSnd A R) s.ε w = 0 := by
  have h := congrFun ((map_mul (ringScalar (sectionBaseSnd A R)) s.ε s.ε).symm.trans
    ((congrArg (ringScalar (sectionBaseSnd A R)) (step_square_zero s)).trans (map_zero _))) w
  exact h

/-- Multiplicative corrections over a small extension are additive on the closed fibre. -/
def correction (a : Coeff A.left) : UnitField (sectionBaseScheme A R) :=
  fun w => unitShift (scalar_square_zero A s w) (coeffPull (sectionBaseFst A R) a w)

theorem correction_val (a : Coeff A.left) (w : sectionBaseScheme A R) :
    (correction A s a w : (sectionBaseScheme A R).presheaf.stalk w) =
      1 + ringScalar (sectionBaseSnd A R) s.ε w * coeffPull (sectionBaseFst A R) a w := rfl

theorem correction_add (a b : Coeff A.left) :
    correction A s (a + b) = correction A s a * correction A s b := by
  funext w
  apply Units.ext
  rw [Pi.mul_apply, Units.val_mul, correction_val, correction_val, correction_val,
    one_add_sqzero (scalar_square_zero A s w), coeffPull_apply, Pi.add_apply, map_add]
  rfl

theorem correction_sub (a b : Coeff A.left) :
    correction A s (a - b) = correction A s a / correction A s b := by
  rw [eq_div_iff_mul_eq', ← correction_add, sub_add_cancel]

theorem correction_reduces (a : Coeff A.left) :
    unitPull (sectionBaseMap A s.φ) (correction A s a) = 1 := by
  funext w
  apply Units.ext
  let f := sectionBaseMap A s.φ
  change f.stalkMap w (correction A s a (f w)) = 1
  have he : f.stalkMap w (ringScalar (sectionBaseSnd A R) s.ε (f w)) = 0 := by
    have h := coeffPull_ringScalar A s.φ s.ε
    rw [step_image_zero, map_zero] at h
    exact congrFun h w
  rw [correction_val, map_add, map_one, map_mul, he, zero_mul, add_zero]

theorem correction_pull (B : Over (Spec (.of K))) (j : B.left ⟶ A.left)
    (g : sectionBaseScheme B R ⟶ sectionBaseScheme A R)
    (h : g ≫ sectionBaseFst A R = sectionBaseFst B R ≫ j)
    (h' : g ≫ sectionBaseSnd A R = sectionBaseSnd B R) (a : Coeff A.left) :
    unitPull g (correction A s a) = correction B s (coeffPull j a) := by
  have hu := coeffPull_ringScalar_comp g (sectionBaseSnd A R) s.ε
  rw [h'] at hu
  have hv := (coeffPull_comp g (sectionBaseFst A R) a).symm
  rw [h, coeffPull_comp] at hv
  funext w
  apply Units.ext
  change g.stalkMap w (correction A s a (g w)) = _
  rw [correction_val, correction_val, map_add, map_one, map_mul]
  exact congrArg (1 + ·) (congrArg₂ (· * ·) (congrFun hu w) (congrFun hv w))

end

end MerelFD.Polarization

end

-- Polarization.NilRegular
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

theorem unit_regular_iff_sectionAt {X : Scheme.{u}} (a : UnitField X) (x : X) :
    UnitRegularAt a x ↔ SectionAt 1 (fun y => (a y : X.presheaf.stalk y)) x := by
  constructor
  · rintro ⟨U,hx,z,hz⟩
    refine ⟨U,hx,z,fun y hy => ?_⟩
    change _ = 1 * (a y : X.presheaf.stalk y)
    exact (hz y hy).trans (one_mul _).symm
  · rintro ⟨U,hx,z,hz⟩
    have he (y : X) (hy : y ∈ U) :
        X.presheaf.germ U y hy z = (a y : X.presheaf.stalk y) :=
      (hz y hy).trans (one_mul _)
    have hu : IsUnit z := X.toRingedSpace.isUnit_of_isUnit_germ U z fun y hy =>
      (he y hy).symm ▸ (a y).isUnit
    exact ⟨U,hx,hu.unit,he⟩

variable (s : SmallStep K R S) (a : Coeff A.left)

theorem correction_regular_iff (w : sectionBaseScheme A R) :
    UnitRegularAt (correction A s a) w ↔
      SectionAt 1 (ringScalar (sectionBaseSnd A R) s.ε * coeffPull (sectionBaseFst A R) a) w := by
  rw [unit_regular_iff_sectionAt]
  change SectionAt 1 (1 + ringScalar (sectionBaseSnd A R) s.ε * coeffPull (sectionBaseFst A R) a) w ↔ _
  constructor
  · intro h
    simpa only [add_sub_cancel_left] using sectionAt_one_sub h
      (isSection_one (sectionBaseScheme A R) w)
  · exact sectionAt_one_add (isSection_one (sectionBaseScheme A R) w)

theorem correction_regular {w : sectionBaseScheme A R}
    (h : SectionAt 1 a (sectionBaseFst A R w)) : UnitRegularAt (correction A s a) w := by
  apply (correction_regular_iff A s a w).mpr
  apply sectionAt_one_mul
  · refine ⟨⊤,trivial,chartScalar (sectionBaseSnd A R) ⊤ s.ε,fun y hy => ?_⟩
    exact (germ_chartScalar (sectionBaseSnd A R) ⊤ y hy s.ε).trans (one_mul _).symm
  · simpa only [map_one] using sectionAt_pull (sectionBaseFst A R) h

end

end MerelFD.Polarization

end

-- Polarization.SmallExtensionStalk
section

/-!
# Small extensions on stalks

A germ that vanishes at a point vanishes throughout a smaller neighbourhood.
The closed slice allows that neighbourhood to be chosen over an affine open
of the original scheme, where the coefficient is already known to be unique.
-/

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw

universe u

namespace MerelFD.Polarization

private theorem vanish_near {X : Scheme.{u}} {U : X.Opens} (t : Γ(X, U))
    (x : X) (hx : x ∈ U) (h : X.presheaf.germ U x hx t = 0) :
    ∃ V : X.Opens, x ∈ V ∧ V ≤ U ∧
      ∀ y ∈ V, ∀ hy : y ∈ U, X.presheaf.germ U y hy t = 0 := by
  obtain ⟨V, hxV, i, j, he⟩ := X.presheaf.germ_eq x hx hx t 0
    (h.trans (map_zero (X.presheaf.germ U x hx).hom).symm)
  refine ⟨V, hxV, i.le, fun y hy _ => ?_⟩
  exact (X.presheaf.germ_res_apply i y hy t).symm.trans
    ((congrArg (X.presheaf.germ V y hy) he).trans
      ((X.presheaf.germ_res_apply j y hy 0).trans (map_zero (X.presheaf.germ U y _).hom)))

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
  [FiniteDimensional K R] [IsLocalRing R] (s : SmallStep K R S)

private theorem stalk_coeff_zero (w : sectionBaseScheme A R)
    (z : A.left.presheaf.stalk (sectionBaseFst A R w))
    (h : ringScalar (sectionBaseSnd A R) s.ε w * (sectionBaseFst A R).stalkMap w z = 0) :
    z = 0 := by
  let p := sectionBaseFst A R
  let q := sectionBaseSnd A R
  let Y := sectionBaseScheme A R
  obtain ⟨U, hw, t, ht⟩ := A.left.presheaf.exists_germ_eq z
  let r : Γ(Y, p ⁻¹ᵁ U) := chartScalar q (p ⁻¹ᵁ U) s.ε * p.app U t
  have hr (y : Y) (hy : p y ∈ U) :
      Y.presheaf.germ (p ⁻¹ᵁ U) y hy r =
        ringScalar q s.ε y * p.stalkMap y (A.left.presheaf.germ U (p y) hy t) :=
    (map_mul (Y.presheaf.germ (p ⁻¹ᵁ U) y hy).hom _ _).trans
      (congrArg₂ (· * ·) (germ_chartScalar q (p ⁻¹ᵁ U) y hy s.ε)
        (p.germ_stalkMap_apply U y hy t).symm)
  have hz : Y.presheaf.germ (p ⁻¹ᵁ U) w hw r = 0 :=
    (hr w hw).trans ((congrArg (fun b => ringScalar q s.ε w * p.stalkMap w b) ht).trans h)
  obtain ⟨V, hwV, hV, hv⟩ := vanish_near r w hw hz
  obtain ⟨W, hW, hwW, hsub⟩ := closedSlice_neighbourhood A s.π w hwV
  have hWU : W ≤ U := by
    intro x hx
    have hx' : p (closedSlice A s.π x) ∈ W := (closedSlice_apply A s.π x).symm ▸ hx
    have hx'' : p (closedSlice A s.π x) ∈ U := hV (hsub hx')
    exact (closedSlice_apply A s.π x) ▸ hx''
  let i : W ⟶ U := homOfLE hWU
  have he : A.left.presheaf.map i.op t = 0 := by
    apply small_chart_coeff_zero A hW s.ne
    intro y hy
    rw [A.left.presheaf.germ_res_apply i]
    exact (hr y (hWU hy)).symm.trans (hv y (hsub hy) (hWU hy))
  exact ht.symm.trans ((A.left.presheaf.germ_res_apply i (p w) hwW t).symm.trans
    ((congrArg (A.left.presheaf.germ W (p w) hwW) he).trans
      (map_zero (A.left.presheaf.germ W (p w) hwW).hom)))

/-- At each stalk the kernel coefficient is determined by its product with ε. -/
theorem small_stalk_injective (w : sectionBaseScheme A R) :
    Function.Injective (fun z : A.left.presheaf.stalk (sectionBaseFst A R w) =>
      ringScalar (sectionBaseSnd A R) s.ε w * (sectionBaseFst A R).stalkMap w z) := by
  intro z z' h
  apply sub_eq_zero.mp
  apply stalk_coeff_zero A s w
  erw [map_sub ((sectionBaseFst A R).stalkMap w).hom, mul_sub]
  exact sub_eq_zero.mpr h

variable [FiniteDimensional K S] [IsLocalRing S]

/-- Every germ killed by the small extension has a coefficient in the
original stalk. -/
theorem small_stalk_kernel (w : sectionBaseScheme A S)
    (z : (sectionBaseScheme A R).presheaf.stalk (sectionBaseMap A s.φ w))
    (h : (sectionBaseMap A s.φ).stalkMap w z = 0) :
    ∃ b : A.left.presheaf.stalk (sectionBaseFst A R (sectionBaseMap A s.φ w)),
      z = ringScalar (sectionBaseSnd A R) s.ε (sectionBaseMap A s.φ w) *
        (sectionBaseFst A R).stalkMap (sectionBaseMap A s.φ w) b := by
  let f := sectionBaseMap A s.φ
  let p := sectionBaseFst A R
  let q := sectionBaseFst A S
  let Y := sectionBaseScheme A R
  let Z := sectionBaseScheme A S
  obtain ⟨V, hw, t, ht⟩ := Y.presheaf.exists_germ_eq z
  have hz : Z.presheaf.germ (f ⁻¹ᵁ V) w hw (f.app V t) = 0 :=
    (f.germ_stalkMap_apply V w hw t).symm.trans ((congrArg (f.stalkMap w) ht).trans h)
  obtain ⟨T, hwT, hT, hv⟩ := vanish_near (f.app V t) w hw hz
  obtain ⟨U, hU, hwU, hsub⟩ := closedSlice_neighbourhood A s.τ w hwT
  have hUV : p ⁻¹ᵁ U ≤ V := by
    intro y hy
    obtain ⟨y', rfl⟩ := (sectionBaseMap_bijective A s).surjective y
    have hy' : q y' ∈ U := (sectionBaseMap_point A s.φ y') ▸
      (show sectionBaseFst A R (sectionBaseMap A s.φ y') ∈ U from hy)
    exact hT (hsub hy')
  let i : p ⁻¹ᵁ U ⟶ V := homOfLE hUV
  let r : Γ(Y, p ⁻¹ᵁ U) := Y.presheaf.map i.op t
  have hr : sectionBaseApp A s.φ U r = 0 := by
    apply TopCat.Presheaf.section_ext Z.sheaf (q ⁻¹ᵁ U)
    intro y hy
    have hy' : p (f y) ∈ U := sectionBasePreimage A s.φ U hy
    have he : Z.presheaf.germ (q ⁻¹ᵁ U) y hy (sectionBaseApp A s.φ U r) =
        f.stalkMap y (Y.presheaf.germ (p ⁻¹ᵁ U) (f y) hy' r) :=
      (Z.presheaf.germ_res_apply (homOfLE (sectionBasePreimage A s.φ U))
        y hy (f.app (p ⁻¹ᵁ U) r)).trans (f.germ_stalkMap_apply _ y hy' r).symm
    exact he.trans ((congrArg (f.stalkMap y) (Y.presheaf.germ_res_apply i (f y) hy' t)).trans
      ((f.germ_stalkMap_apply V y (hUV hy') t).trans
        ((hv y (hsub hy) (hUV hy')).trans (map_zero (Z.presheaf.germ _ y hy).hom).symm)))
  obtain ⟨b, hb, _⟩ := (small_chart_kernel A s.φ hU s.π s.ne s.soc s.ker s.surj r).mp hr
  have hw' : p (f w) ∈ U := sectionBasePreimage A s.φ U hwU
  exact ⟨A.left.presheaf.germ U (p (f w)) hw' b, ht.symm.trans
    ((Y.presheaf.germ_res_apply i (f w) hw' t).symm.trans (hb (f w) hw'))⟩

end MerelFD.Polarization

end

-- Polarization.NilSurjection
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

theorem fst_bijective [FiniteDimensional K R] [IsLocalRing R] (π : R →ₐ[K] K) :
    Function.Bijective (sectionBaseFst A R) :=
  ⟨(show Function.LeftInverse (closedSlice A π) (sectionBaseFst A R) from
    closedSlice_inverse A π).injective,
    fun x => ⟨closedSlice A π x, closedSlice_apply A π x⟩⟩

variable [FiniteDimensional K R] [IsLocalRing R] [FiniteDimensional K S] [IsLocalRing S]
    (s : SmallStep K R S)

/-- A ratio reducing to one is a correction, even for arbitrary families
of germs without any regularity hypothesis. -/
theorem exists_correction (u : UnitField (sectionBaseScheme A R))
    (hu : unitPull (sectionBaseMap A s.φ) u = 1) :
    ∃ a, correction A s a = u := by
  let p := sectionBaseFst A R
  let f := sectionBaseMap A s.φ
  have h (w : sectionBaseScheme A S) :
      f.stalkMap w ((u (f w) : (sectionBaseScheme A R).presheaf.stalk (f w)) - 1) = 0 := by
    have he : f.stalkMap w (u (f w)) = 1 := congrArg Units.val (congrFun hu w)
    rw [map_sub, he, map_one, sub_self]
  choose b hb using fun w => small_stalk_kernel A s w _ (h w)
  let e := Equiv.ofBijective (fun w => p (f w)) ((fst_bijective A s.π).comp
    (sectionBaseMap_bijective A s))
  let a := Equiv.piCongrLeft (fun x => ↥(A.left.presheaf.stalk x)) e b
  refine ⟨a, funext fun y => ?_⟩
  obtain ⟨w, rfl⟩ := (sectionBaseMap_bijective A s).surjective y
  have ha : a (p (f w)) = b w := Equiv.piCongrLeft_apply_apply
    (fun x => ↥(A.left.presheaf.stalk x)) e b w
  apply Units.ext
  rw [correction_val, coeffPull_apply]
  change 1 + ringScalar (sectionBaseSnd A R) s.ε (f w) * p.stalkMap (f w) (a (p (f w))) = _
  rw [ha]
  exact (congrArg (1 + ·) (hb w).symm).trans ((add_comm _ _).trans (sub_add_cancel _ _))

end

end MerelFD.Polarization

end

-- Polarization.NilReflection
section

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] (A : Over (Spec (.of K)))
  {R S : Type u} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

variable [FiniteDimensional K R] [IsLocalRing R] (s : SmallStep K R S)

/-- Regularity of an infinitesimal unit detects regularity of its coefficient. -/
theorem correction_reflect (a : Coeff A.left) (w : sectionBaseScheme A R)
    (h : UnitRegularAt (correction A s a) w) :
    SectionAt 1 a (sectionBaseFst A R w) := by
  let p := sectionBaseFst A R
  let q := sectionBaseSnd A R
  let f := sectionBaseMap A s.φ
  let Z := sectionBaseScheme A S
  let W := sectionBaseScheme A R
  obtain ⟨V,hw,r,hr⟩ := (correction_regular_iff A s a w).mp h
  obtain ⟨U,hU,hu,hsub⟩ := closedSlice_neighbourhood A s.π w hw
  let j := homOfLE hsub
  let t := W.presheaf.map j.op r
  have he (v : W) (hv : p v ∈ U) :
      W.presheaf.germ (p ⁻¹ᵁ U) v hv t =
        ringScalar q s.ε v * p.stalkMap v (a (p v)) := by
    exact (W.presheaf.germ_res_apply j v hv r).trans ((hr v (hsub hv)).trans (one_mul _))
  have hz : sectionBaseApp A s.φ U t = 0 := by
    apply TopCat.Presheaf.section_ext Z.sheaf
    intro y hy
    have hy' : p (f y) ∈ U := sectionBasePreimage A s.φ U hy
    have ht : Z.presheaf.germ (sectionBaseFst A S ⁻¹ᵁ U) y hy (sectionBaseApp A s.φ U t) =
        f.stalkMap y (W.presheaf.germ (p ⁻¹ᵁ U) (f y) hy' t) :=
      (Z.presheaf.germ_res_apply (homOfLE (sectionBasePreimage A s.φ U))
        y hy (f.app (p ⁻¹ᵁ U) t)).trans (f.germ_stalkMap_apply _ y hy' t).symm
    have hk : f.stalkMap y (ringScalar q s.ε (f y)) = 0 := by
      have h0 := coeffPull_ringScalar A s.φ s.ε
      rw [step_image_zero, map_zero] at h0
      exact congrFun h0 y
    refine ht.trans ?_
    rw [he, map_mul, hk, zero_mul, map_zero]
  obtain ⟨b,hb,_⟩ := (small_chart_kernel A s.φ hU s.π s.ne s.soc s.ker s.surj t).mp hz
  refine ⟨U,hu,b,fun x hx => ?_⟩
  obtain ⟨z,rfl⟩ := (fst_bijective A s.π).surjective x
  refine Eq.trans ?_ (one_mul (a (sectionBaseFst A R z))).symm
  exact small_stalk_injective A s z ((hb z hx).symm.trans (he z hx))

end

end MerelFD.Polarization

end
