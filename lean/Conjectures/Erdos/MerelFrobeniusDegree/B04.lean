import Conjectures.Erdos.MerelFrobeniusDegree.S03
import Mathlib.RingTheory.Ideal.Span
import Conjectures.Erdos.MerelFrobeniusDegree.D09
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Ideal.Colon
import Conjectures.Erdos.MerelFrobeniusDegree.D10
import Mathlib.AlgebraicGeometry.FunctionField
import Conjectures.Erdos.MerelFrobeniusDegree.D05
import Conjectures.Erdos.MerelFrobeniusDegree.D12
import Conjectures.Erdos.MerelFrobeniusDegree.B03
import Conjectures.Erdos.MerelFrobeniusDegree.D11
import Conjectures.Erdos.MerelFrobeniusDegree.S04

-- Polarization.LineSections
section

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw

universe u

namespace MerelFD.Polarization

abbrev Coeff (X : Scheme.{u}) := ∀ x : X, X.presheaf.stalk x

variable {X Y Z : Scheme.{u}}

def SectionAt (L : GermLine X) (a : Coeff X) (x : X) : Prop :=
  ∃ U : X.Opens, x ∈ U ∧ ∃ z : Γ(X, U), ∀ y : X, ∀ hy : y ∈ U,
    X.presheaf.germ U y hy z = (↑((L.val x y)⁻¹) : X.presheaf.stalk y) * a y

def IsSection (L : GermLine X) (a : Coeff X) : Prop := ∀ x, SectionAt L a x

noncomputable def coeffPull (f : Y ⟶ X) (a : Coeff X) : Coeff Y :=
  fun y => f.stalkMap y (a (f y))

theorem coeffPull_apply (f : Y ⟶ X) (a : Coeff X) (y : Y) :
    coeffPull f a y = f.stalkMap y (a (f y)) := rfl

theorem coeffPull_id (a : Coeff X) : coeffPull (𝟙 X) a = a := by
  funext x
  change (𝟙 X : X ⟶ X).stalkMap x (a x) = a x
  rw [Scheme.Hom.stalkMap_id]
  rfl

theorem coeffPull_comp (f : Y ⟶ X) (g : X ⟶ Z) (a : Coeff Z) :
    coeffPull (f ≫ g) a = coeffPull f (coeffPull g a) := by
  funext y
  change (f ≫ g).stalkMap y (a (g (f y))) = _
  rw [Scheme.Hom.stalkMap_comp]
  rfl

variable {L M : GermLine X} {a b : Coeff X}

theorem sectionAt_pull (f : Y ⟶ X) {y : Y} (ha : SectionAt L a (f y)) :
    SectionAt (linePull f L) (coeffPull f a) y := by
  obtain ⟨U, hy, z, hz⟩ := ha
  refine ⟨f ⁻¹ᵁ U, hy, f.app U z, fun w hw => ?_⟩
  refine (f.germ_stalkMap_apply U w hw z).symm.trans ?_
  rw [hz (f w) hw, linePull_apply, unitPull_apply, ← map_inv]
  exact map_mul (f.stalkMap w).hom _ _

theorem isSection_pull (f : Y ⟶ X) (ha : IsSection L a) :
    IsSection (linePull f L) (coeffPull f a) :=
  fun y => sectionAt_pull f (ha (f y))

theorem sectionAt_mul {x : X} (ha : SectionAt L a x) (hb : SectionAt M b x) :
    SectionAt (L * M) (a * b) x := by
  obtain ⟨U, hx, z, hz⟩ := ha
  obtain ⟨V, hx', w, hw⟩ := hb
  let i : U ⊓ V ⟶ U := homOfLE inf_le_left
  let j : U ⊓ V ⟶ V := homOfLE inf_le_right
  let r := X.presheaf.map i.op z
  let s := X.presheaf.map j.op w
  refine ⟨U ⊓ V, ⟨hx, hx'⟩, r * s, fun y hy => ?_⟩
  let F := (X.presheaf.germ (U ⊓ V) y hy).hom
  have hr : F r = ↑((L.val x y)⁻¹) * a y :=
    (X.presheaf.germ_res_apply i y hy z).trans (hz y hy.1)
  have hs : F s = ↑((M.val x y)⁻¹) * b y :=
    (X.presheaf.germ_res_apply j y hy w).trans (hw y hy.2)
  change F (r * s) = ↑((L.val x y * M.val x y)⁻¹) * (a y * b y)
  rw [map_mul, hr, hs, mul_inv, Units.val_mul, mul_mul_mul_comm]

theorem isSection_mul (ha : IsSection L a) (hb : IsSection M b) :
    IsSection (L * M) (a * b) :=
  fun x => sectionAt_mul (ha x) (hb x)

theorem isSection_one (X : Scheme.{u}) : IsSection (1 : GermLine X) 1 := by
  intro x
  refine ⟨⊤, trivial, 1, fun y hy => ?_⟩
  change (X.presheaf.germ ⊤ y hy).hom 1 = 1 * 1
  rw [map_one, one_mul]

theorem isSection_of_frame {u : UnitField X} (h : IsFrame L u) :
    IsSection L (fun x => (u x : X.presheaf.stalk x)) := by
  intro x
  obtain ⟨U, hx, z, hz⟩ := h x
  refine ⟨U, hx, z, fun y hy => (hz y hy).trans ?_⟩
  change ↑(u y / L.val x y) = ↑((L.val x y)⁻¹) * (u y : X.presheaf.stalk y)
  rw [div_eq_mul_inv, Units.val_mul, mul_comm]

theorem isSection_change (h : Trivial (L / M)) (ha : IsSection L a) :
    ∃ b, IsSection M b ∧ ∀ x, Ideal.span {a x} = Ideal.span {b x} := by
  obtain ⟨u, hu⟩ := h
  have hi : IsFrame ((L / M)⁻¹) u⁻¹ := by
    intro x
    change UnitRegularAt (u⁻¹ / ((L / M).val x)⁻¹) x
    rw [← inv_div']
    exact unit_regular_inv (hu x)
  have hs := isSection_mul ha (isSection_of_frame hi)
  rw [← div_eq_mul_inv, div_div_cancel] at hs
  exact ⟨_, hs, fun x => (Ideal.span_singleton_mul_right_unit ((u⁻¹) x).isUnit (a x)).symm⟩

end MerelFD.Polarization

end

-- Polarization.CartierEquation
section

/-!
# Extending a principal stalk to a local equation

Choose a numerator for the local generator. Clearing the denominators for
the finitely many generators of the ideal produces a basic open on which
this numerator generates every stalk.
-/

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory MerelFD.Intersection

universe u

private theorem clear_equation {R S : Type*} [CommRing R] [CommRing S] (M : Submonoid R)
    [Algebra R S] [IsLocalization M S] (I : Ideal R) (hI : I.FG) (a : S)
    (ha : I.map (algebraMap R S) = Ideal.span {a}) :
    ∃ s ∈ I, ∃ t : M, ∀ b ∈ I, t.val * b ∈ Ideal.span {s} := by
  have hm : a ∈ I.map (algebraMap R S) := ha.symm ▸ Ideal.mem_span_singleton_self a
  obtain ⟨⟨s, m⟩, he⟩ := (IsLocalization.mem_map_algebraMap_iff M S).mp hm
  have hs : I.map (algebraMap R S) = (Ideal.span {s.val}).map (algebraMap R S) := by
    rw [Ideal.map_span, Set.image_singleton, ← he, Ideal.span_singleton_mul_right_unit
      (IsLocalization.map_units S m), ha]
  obtain ⟨n, b, hb⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  have hc (i : Fin n) : ∃ t : M, t.val * b i ∈ Ideal.span {s.val} := by
    have hi : b i ∈ I := hb ▸ Submodule.subset_span (Set.mem_range_self i)
    have h := Ideal.mem_map_of_mem (algebraMap R S) hi
    rw [hs, IsLocalization.algebraMap_mem_map_algebraMap_iff M] at h
    obtain ⟨t, ht, h⟩ := h
    exact ⟨⟨t, ht⟩, h⟩
  choose t ht using hc
  let d := ∏ i, t i
  have hd : I ≤ (Ideal.span {s.val}).colon {d.val} := by
    refine hb.ge.trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨i, rfl⟩
    change b i ∈ (Ideal.span {s.val}).colon {d.val}
    rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]
    obtain ⟨w, hw⟩ : t i ∣ d := Finset.dvd_prod_of_mem t (Finset.mem_univ i)
    rw [hw, Submonoid.coe_mul, mul_comm (t i).val, mul_assoc]
    exact Ideal.mul_mem_left _ _ (ht i)
  refine ⟨s, s.property, d, fun r hr => ?_⟩
  rw [mul_comm]
  exact Submodule.mem_colon_singleton.mp (hd hr)

private theorem map_of_equation {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (I : Ideal R) (s t : R) (hs : s ∈ I) (ht : IsUnit (f t))
    (h : ∀ b ∈ I, t * b ∈ Ideal.span {s}) :
    I.map f = Ideal.span {f s} := by
  rw [← Set.image_singleton, ← Ideal.map_span]
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun r hr => ?_)
    (Ideal.map_mono ((Ideal.span_singleton_le_iff_mem I).mpr hs))
  rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ ht, ← map_mul]
  exact Ideal.mem_map_of_mem f (h r hr)

/-- A locally principal stalk ideal is generated by a single equation on a neighbourhood. -/
theorem exists_cartier_equation {X : Scheme.{u}} [IsLocallyNoetherian X]
    {D : X.IdealSheafData} (hD : PrincipalStalks D) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧ ∃ s : Γ(X, U), ∀ y : X, ∀ hy : y ∈ U,
      stalkIdeal D y = Ideal.span {X.presheaf.germ U y hy s} := by
  obtain ⟨U, hU, hx, _⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  let V : X.affineOpens := ⟨U, hU⟩
  let z : U := ⟨x, hx⟩
  let _ := X.presheaf.algebra_section_stalk z
  have := hU.isLocalization_stalk z
  have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian V
  obtain ⟨a, ha⟩ := hD x
  rw [stalkIdeal_eq_map D V x hx] at ha
  obtain ⟨s, hs, t, ht⟩ := clear_equation (hU.primeIdealOf z).asIdeal.primeCompl
    (D.ideal V) (IsNoetherian.noetherian _) a ha
  let i : X.basicOpen t.val ⟶ U := homOfLE (X.basicOpen_le _)
  refine ⟨_, (hU.mem_basicOpen_iff_notMem_primeIdealOf z t.val).mpr t.property,
    X.presheaf.map i.op s, fun y hy => ?_⟩
  have hyU : y ∈ U := X.basicOpen_le t.val hy
  rw [X.presheaf.germ_res_apply i y hy, stalkIdeal_eq_map D V y hyU]
  exact map_of_equation (X.presheaf.germ U y hyU).hom _ s t.val hs
    ((X.mem_basicOpen t.val y hyU).mp hy) ht

end MerelFD.Polarization

end

-- Polarization.CartierLine
section

/-!
# The line and canonical section of an effective Cartier divisor

Choose a generator at every stalk. Local equations differ from those
generators by units. Their ratios are regular on overlaps, since an
equality of germs of sections on an integral scheme holds on the whole
common open where the sections are defined.
-/

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory MerelFD.Intersection MerelFD.Seesaw

universe u

variable {X : Scheme.{u}} [IsIntegral X]

/-- Proper support prevents a movable ideal from vanishing at any stalk. -/
theorem movable_stalk_ne_bot (D : Movable X) (x : X) : stalkIdeal D.val x ≠ ⊥ := by
  obtain ⟨U, hU, hx, _⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  let V : X.affineOpens := ⟨U, hU⟩
  obtain ⟨y, hy, hn⟩ := nonempty_preirreducible_inter U.isOpen
    D.val.support.isClosed.isOpen_compl ⟨x, hx⟩ (Set.nonempty_compl.mpr (movable_support D))
  intro h
  rw [stalkIdeal_eq_map D.val V x hx] at h
  have hz : D.val.ideal V = ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (f := (X.presheaf.germ U x hx).hom)
      (germ_injective_of_isIntegral X x hx)).mp h
  have he := stalkIdeal_eq_top_of_notMem_support D.val y hn
  rw [stalkIdeal_eq_map D.val V y hy, hz, Ideal.map_bot] at he
  exact bot_ne_top he

private theorem regular_transition {U V : X.Opens} {x : X} (hx : x ∈ U) (hx' : x ∈ V)
    (s : Γ(X, U)) (t : Γ(X, V)) (u : UnitField X)
    (hs : ∀ y : X, ∀ hy : y ∈ U, X.presheaf.germ U y hy s ≠ 0)
    (he : ∀ y : X, ∀ hy : y ∈ U, ∀ hy' : y ∈ V,
      X.presheaf.germ U y hy s * (u y : X.presheaf.stalk y) = X.presheaf.germ V y hy' t) :
    UnitRegularAt u x := by
  obtain ⟨W, hl, hw, w, hew⟩ := X.presheaf.exists_le_germ_eq (u x : X.presheaf.stalk x)
    (show x ∈ U ⊓ V from ⟨hx, hx'⟩)
  have hU : W ≤ U := hl.trans inf_le_left
  have hV : W ≤ V := hl.trans inf_le_right
  let i : W ⟶ U := homOfLE hU
  let j : W ⟶ V := homOfLE hV
  have hh : X.presheaf.map i.op s * w = X.presheaf.map j.op t := by
    apply germ_injective_of_isIntegral X x hw
    rw [map_mul, X.presheaf.germ_res_apply i, X.presheaf.germ_res_apply j, hew]
    exact he x hx hx'
  have hxw : x ∈ X.basicOpen w := (X.mem_basicOpen w x hw).mpr (hew.symm ▸ (u x).isUnit)
  refine ⟨X.basicOpen w, hxw, (X.toRingedSpace.isUnit_res_basicOpen w).unit, fun y hy => ?_⟩
  have hyW : y ∈ W := X.basicOpen_le w hy
  let k : X.basicOpen w ⟶ W := homOfLE (X.basicOpen_le w)
  change X.presheaf.germ (X.basicOpen w) y hy (X.presheaf.map k.op w) = _
  rw [X.presheaf.germ_res_apply k]
  apply mul_left_cancel₀ (hs y (hU hyW))
  rw [he y (hU hyW) (hV hyW)]
  have h := congrArg (X.presheaf.germ W y hyW) hh
  rw [map_mul, X.presheaf.germ_res_apply i, X.presheaf.germ_res_apply j] at h
  exact h

/-- A movable ideal is cut out by a section of a line on the integral scheme. -/
theorem exists_cartier_line [IsLocallyNoetherian X] (D : Movable X) :
    ∃ L : GermLine X, ∃ a : Coeff X, IsSection L a ∧
      ∀ x, stalkIdeal D.val x = Ideal.span {a x} := by
  classical
  choose a ha using movable_principal D
  choose U hx s hs using exists_cartier_equation (movable_principal D)
  have hu (x y : X) : ∃ u : (X.presheaf.stalk y)ˣ, ∀ hy : y ∈ U x,
      X.presheaf.germ (U x) y hy (s x) * ↑u = a y := by
    by_cases hy : y ∈ U x
    · obtain ⟨u, he⟩ := Ideal.span_singleton_eq_span_singleton.mp ((hs x y hy).symm.trans (ha y))
      exact ⟨u, fun _ => he⟩
    · exact ⟨1, fun h => False.elim (hy h)⟩
  choose F hF using hu
  have hr : F ∈ lineGroup X := by
    intro x
    refine ⟨U x, hx x, fun z hz => regular_transition hz (hx z) (s x) (s z) (F x / F z) ?_ ?_⟩
    · intro y hy h
      exact movable_stalk_ne_bot D y ((hs x y hy).trans (Ideal.span_singleton_eq_bot.mpr h))
    · intro y hy hy'
      change X.presheaf.germ (U x) y hy (s x) * ↑(F x y / F z y) = _
      rw [div_eq_mul_inv, Units.val_mul, ← mul_assoc, Units.mul_inv_eq_iff_eq_mul,
        hF x y hy, hF z y hy']
  refine ⟨⟨F, hr⟩, a, fun x => ⟨U x, hx x, s x, fun y hy => ?_⟩, ha⟩
  change X.presheaf.germ (U x) y hy (s x) = ↑((F x y)⁻¹) * a y
  rw [Units.eq_inv_mul_iff_mul_eq, mul_comm, hF x y hy]

end MerelFD.Polarization

end

-- Polarization.Inversion
section

/-! Inversion and translation for the functorial group law. -/

namespace MerelFD.Polarization

open CategoryTheory AlgebraicGeometry MerelFD.Intersection

universe u
variable {S T : Scheme.{u}} {A Y Z : Over S} (G : PointLaw A)

theorem precomp_neg (u : Y ⟶ Z) (v : Z ⟶ A) :
    let _ := G.group Z
    let _ := G.group Y
    u ≫ (-v) = -(u ≫ v) := by
  let _ := G.group Z
  let _ := G.group Y
  let h : (Z ⟶ A) →+ (Y ⟶ A) := AddMonoidHom.mk' (fun w => u ≫ w) (G.natural Y Z u)
  exact map_neg h v

/-- Inverse in the represented group, viewed as a scheme automorphism. -/
noncomputable def inversion : A.left ≅ A.left := by
  let _ := G.group A
  let i := -(𝟙 A)
  have he : i ≫ i = 𝟙 A := by
    change i ≫ (-(𝟙 A)) = _
    rw [precomp_neg G, Category.comp_id]
    exact neg_neg _
  exact (Over.forget S).mapIso (show A ≅ A from ⟨i, i, he, he⟩)

theorem inversion_hom :
    let _ := G.group A
    (inversion G).hom = (-(𝟙 A)).left := rfl

theorem inversion_sq : (inversion G).hom ≫ (inversion G).hom = 𝟙 _ :=
  (inversion G).hom_inv_id

theorem inversion_apply (v : Y ⟶ A) :
    let _ := G.group Y
    v.left ≫ (inversion G).hom = (-v).left := by
  let _ := G.group Y
  let _ := G.group A
  have h := precomp_neg G v (𝟙 A)
  rw [Category.comp_id] at h
  exact congrArg (fun w : Y ⟶ A => w.left) h

theorem inversion_translation (a : SectionPoint A) :
    let _ := G.group (Over.mk (𝟙 S))
    (inversion G).hom ≫ (translation G a).hom =
      (translation G (-a)).hom ≫ (inversion G).hom := by
  let _ := G.group A
  let _ := G.group (Over.mk (𝟙 S))
  have h : (-(𝟙 A)) ≫ addSection G a = -(addSection G (-a)) := by
    rw [comp_addSection]
    change -(𝟙 A) + (toBase A ≫ a) = -(𝟙 A + (toBase A ≫ (-a)))
    rw [precomp_neg G, neg_add, neg_neg]
  exact (congrArg (fun w : A ⟶ A => w.left) h).trans (inversion_apply G _).symm

theorem inversion_over (k : T ⟶ S) :
    (inversion (baseChangeLaw G k)).hom ≫ CategoryTheory.Limits.pullback.fst A.hom k =
      CategoryTheory.Limits.pullback.fst A.hom k ≫ (inversion G).hom := by
  let _ := G.group A
  let _ := (baseChangeLaw G k).group ((Over.pullback k).obj A)
  have h := baseChange_map_neg G k (𝟙 A)
  rw [(Over.pullback k).map_id] at h
  rw [inversion_hom, ← h, inversion_hom]
  exact (baseChange_map_square k (-(𝟙 A))).w.symm

end MerelFD.Polarization

end

-- Polarization.Represented
section

open CategoryTheory AlgebraicGeometry MerelFD.Intersection MerelFD.Seesaw

universe u

namespace MerelFD.Polarization

def Represents {X : Scheme.{u}} (L : GermLine X) (D : X.IdealSheafData) : Prop :=
  ∃ a : Coeff X, IsSection L a ∧ ∀ x, stalkIdeal D x = Ideal.span {a x}

variable {X Y : Scheme.{u}} {L M : GermLine X} {D E : X.IdealSheafData}

theorem represents_comap (f : Y ⟶ X) (h : Represents L D) :
    Represents (linePull f L) (D.comap f) := by
  obtain ⟨a, ha, he⟩ := h
  refine ⟨coeffPull f a, isSection_pull f ha, fun y => ?_⟩
  rw [stalkIdeal_comap, he, Ideal.map_span, Set.image_singleton]
  rfl

theorem represents_mul (h : Represents L D) (k : Represents M E) :
    Represents (L * M) (D * E) := by
  obtain ⟨a, ha, hd⟩ := h
  obtain ⟨b, hb, he⟩ := k
  refine ⟨a * b, isSection_mul ha hb, fun x => ?_⟩
  rw [stalkIdeal_mul, hd, he, Ideal.span_singleton_mul_span_singleton]
  rfl

theorem represents_one (X : Scheme.{u}) : Represents 1 (⊤ : X.IdealSheafData) := by
  refine ⟨1, isSection_one X, fun x => ?_⟩
  change stalkIdeal (⊤ : X.IdealSheafData) x = Ideal.span {(1 : X.presheaf.stalk x)}
  rw [stalkIdeal_eq_top_of_notMem_support _ x (by simp; exact fun h => h),
    Ideal.span_singleton_one]

theorem represents_pow (h : Represents L D) (n : ℕ) : Represents (L ^ n) (D ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact represents_one X
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact represents_mul ih h

theorem represents_principal (h : Represents L D) : PrincipalStalks D := by
  obtain ⟨a, _, he⟩ := h
  exact fun x => ⟨a x, he x⟩

theorem isUnit_of_notMem_support {x : X} {a : X.presheaf.stalk x}
    (ha : stalkIdeal D x = Ideal.span {a}) (hx : x ∉ D.support) : IsUnit a := by
  rw [← Ideal.span_singleton_eq_top, ← ha]
  exact stalkIdeal_eq_top_of_notMem_support D x hx

theorem represents_change (ht : Trivial (L / M)) (h : Represents L D) : Represents M D := by
  obtain ⟨a, ha, he⟩ := h
  obtain ⟨b, hb, hab⟩ := isSection_change ht ha
  exact ⟨b, hb, fun x => (he x).trans (hab x)⟩

theorem pencil_of_represents (h : Represents L D) (k : Represents L E) :
    Nonempty (Pencil D E) := by
  obtain ⟨a, ha, hd⟩ := h
  obtain ⟨b, hb, he⟩ := k
  refine ⟨⟨a, b, hd, he, fun x => ?_⟩⟩
  obtain ⟨U, hx, z, hz⟩ := ha x
  obtain ⟨V, hx', w, hw⟩ := hb x
  let i : U ⊓ V ⟶ U := homOfLE inf_le_left
  let j : U ⊓ V ⟶ V := homOfLE inf_le_right
  refine ⟨U ⊓ V, ⟨hx, hx'⟩, X.presheaf.map i.op z, X.presheaf.map j.op w, fun y hy => ?_⟩
  exact ⟨↑((L.val x y)⁻¹), ((L.val x y)⁻¹).isUnit,
    (X.presheaf.germ_res_apply i y hy z).trans (hz y hy.1),
    (X.presheaf.germ_res_apply j y hy w).trans (hw y hy.2)⟩

theorem pencil_of_trivial (ht : Trivial (L / M)) (h : Represents L D) (k : Represents M E) :
    Nonempty (Pencil D E) :=
  pencil_of_represents (represents_change ht h) k

end MerelFD.Polarization

end

-- Polarization.SymmetricPair
section

/-! # Symmetric effective representatives over the original finite field -/

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory MerelFD.Intersection MerelFD.Seesaw

universe u

variable {K : Type u} [Field K] {A : Over (Spec (.of K))} (G : PointLaw A)

/-- The chosen representatives, not just the line classes, are invariant
under inversion. -/
def SymmetricPair (L : GermLine A.left) (D : A.left.IdealSheafData) : Prop :=
  Represents L D ∧ IsAffineOpen D.support.compl ∧
  linePull (inversion G).hom L = L ∧ D.comap (inversion G).hom = D

variable [IsProper A.hom] [IsIntegral A.left]

theorem symmetrize (D : Movable A.left) (hd : IsAffineOpen D.val.support.compl)
    (L : GermLine A.left) (hL : Represents L D.val) :
    ∃ E : Movable A.left, ∃ M, SymmetricPair G M E.val := by
  let i := (inversion G).hom
  let E : Movable A.left := ⟨D.val.comap i, (movable_principal D).comap i,
    support_comap_ne_univ i (movable_support D)⟩
  refine ⟨D * E, L * linePull i L, represents_mul hL (represents_comap i hL), ?_, ?_, ?_⟩
  · have he : (D * E).val.support.compl = D.val.support.compl ⊓ E.val.support.compl := by
      apply TopologicalSpace.Opens.ext
      ext x
      exact not_or
    rw [he]
    exact affine_overlap A.hom _ _ hd (affine_compl_comap hd i)
  · change linePull i (L * linePull i L) = _
    rw [map_mul, ← linePull_comp, show i ≫ i = 𝟙 _ from inversion_sq G, linePull_id, mul_comm]
  · change (D.val * D.val.comap i).comap i = D.val * D.val.comap i
    apply stalkIdeal_ext
    intro x
    rw [stalkIdeal_comap_mul, stalkIdeal_mul, ← Scheme.IdealSheafData.comap_comp, show i ≫ i = 𝟙 _ from inversion_sq G,
      Scheme.IdealSheafData.comap_id, mul_comm]

theorem symmetric_pair [Fintype K] [GeometricallyConnected A.hom] :
    ∃ D : Movable A.left, ∃ L, SymmetricPair G L D.val := by
  have := LocallyOfFiniteType.isLocallyNoetherian A.hom
  obtain ⟨D, hd⟩ := group_divisor G
  obtain ⟨L, a, ha, he⟩ := exists_cartier_line D
  exact symmetrize G D hd L ⟨a, ha, he⟩

end MerelFD.Polarization

end
