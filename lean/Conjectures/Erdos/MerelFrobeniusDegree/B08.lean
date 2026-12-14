import Conjectures.Erdos.MerelFrobeniusDegree.B04
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.FunctionField
import Conjectures.Erdos.MerelFrobeniusDegree.S04
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.LinearAlgebra.Prod

-- Polarization.ExtendLocal
section

/-!
# Equations for sections on an open set

Work with families of germs on the ambient scheme. Values outside the open
are immaterial. A section on an open with a frame has one regular equation
on the entire open.
-/

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw

universe u

namespace MerelFD.Polarization

variable {X : Scheme.{u}} {L M : GermLine X} {a b : Coeff X}
  {U : X.Opens} {x : X}

/-- The germs of a regular function, with value zero off its domain. -/
noncomputable def openCoeff (f : Γ(X, U)) : Coeff X := by
  classical
  exact fun y => if hy : y ∈ U then X.presheaf.germ U y hy f else 0

theorem openCoeff_apply (f : Γ(X, U)) (hx : x ∈ U) :
    openCoeff f x = X.presheaf.germ U x hx f := by
  classical
  exact dite_eq_left hx

theorem openCoeff_sectionAt (f : Γ(X, U)) (hx : x ∈ U) :
    SectionAt 1 (openCoeff f) x := by
  refine ⟨U, hx, f, fun y hy => ?_⟩
  change _ = 1 * openCoeff f y
  rw [one_mul, openCoeff_apply f hy]

theorem sectionAt_frame {u : UnitField X} (hu : FrameAt L u x) :
    SectionAt L (fun y => (u y : X.presheaf.stalk y)) x := by
  obtain ⟨V, hx, z, hz⟩ := hu
  refine ⟨V, hx, z, fun y hy => (hz y hy).trans ?_⟩
  change ↑(u y / L.val x y) = ↑((L.val x y)⁻¹) * (u y : X.presheaf.stalk y)
  rw [div_eq_mul_inv, Units.val_mul, mul_comm]

theorem sectionAt_pow (ha : SectionAt L a x) (n : ℕ) : SectionAt (L ^ n) (a ^ n) x := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact isSection_one X x
  | succ n ih => rw [pow_succ, pow_succ]; exact sectionAt_mul ih ha

theorem sectionAt_congr (ha : SectionAt L a x) (hx : x ∈ U) (he : ∀ y ∈ U, a y = b y) :
    SectionAt L b x := by
  obtain ⟨V, hxV, z, hz⟩ := ha
  let i : V ⊓ U ⟶ V := homOfLE inf_le_left
  refine ⟨V ⊓ U, ⟨hxV, hx⟩, X.presheaf.map i.op z, fun y hy => ?_⟩
  rw [← he y hy.2]
  exact (X.presheaf.germ_res_apply i y hy z).trans (hz y hy.1)

private theorem reframe_local {u : UnitField X} (hx : x ∈ U)
    (hu : FrameAt L u x) (ha : SectionAt L a x) :
    ∃ (V : X.Opens) (_ : x ∈ V) (_ : V ≤ U) (r : Γ(X, V)),
      ∀ y : X, ∀ hy : y ∈ V, X.presheaf.germ V y hy r = ↑((u y)⁻¹) * a y := by
  obtain ⟨W, hxW, z, hz⟩ := unit_regular_inv hu
  obtain ⟨T, hxT, w, hw⟩ := ha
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

/-- Local sections on a framed open can be written using one regular function. -/
theorem section_equation_on_open {u : UnitField X} (hu : ∀ y ∈ U, FrameAt L u y)
    (ha : ∀ y ∈ U, SectionAt L a y) :
    ∃ w : Γ(X, U), ∀ y : X, ∀ hy : y ∈ U,
      a y = (u y : X.presheaf.stalk y) * X.presheaf.germ U y hy w := by
  choose V m hv r hr using fun y : U => reframe_local y.2 (hu y y.2) (ha y y.2)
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
  have he := (X.presheaf.germ_res_apply (homOfLE (hv i)) y (m i) w).symm.trans
    ((congrArg (X.presheaf.germ (V i) y (m i)) (hw i)).trans (hr i y (m i)))
  rw [he, ← mul_assoc, Units.mul_inv, one_mul]

end MerelFD.Polarization

end

-- Polarization.ExtendChart
section

/-!
# Extending sections on an affine chart

On a chart carrying frames for both lines, the unit locus of a section
is a basic open. Localization clears a power of its equation.
-/

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw

universe u

namespace MerelFD.Polarization

variable {X : Scheme.{u}} {L M : GermLine X} {a b : Coeff X}
  {U : X.Opens} {x : X}

private theorem clear_basic_open (hU : IsAffineOpen U) (f : Γ(X, U))
    (g : Γ(X, X.basicOpen f)) :
    ∃ (n : ℕ) (r : Γ(X, U)), ∀ (y : X) (hy : y ∈ U) (hy' : y ∈ X.basicOpen f),
      X.presheaf.germ U y hy r =
        X.presheaf.germ (X.basicOpen f) y hy' g * X.presheaf.germ U y hy f ^ n := by
  have := hU.isLocalization_basicOpen f
  obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj f g
  refine ⟨n, r, fun y hy hy' => ?_⟩
  let φ := (X.presheaf.germ (X.basicOpen f) y hy').hom
  have he (t : Γ(X, U)) : φ (algebraMap Γ(X, U) Γ(X, X.basicOpen f) t) =
      X.presheaf.germ U y hy t :=
    X.presheaf.germ_res_apply (homOfLE (X.basicOpen_le f)) y hy' t
  rw [← he r, ← hr, map_mul, map_pow, he f]

/-- Clearing the equation of the nonvanishing open on one affine chart. -/
theorem extend_on_chart (hU : IsAffineOpen U) {u v : UnitField X}
    (hu : ∀ y ∈ U, FrameAt L u y) (hv : ∀ y ∈ U, FrameAt M v y)
    (ha : ∀ y ∈ U, SectionAt M a y)
    (hb : ∀ y ∈ U, IsUnit (a y) → SectionAt L b y) :
    ∃ (n : ℕ) (c : Coeff X), (∀ y ∈ U, SectionAt (L * M ^ n) c y) ∧
      ∀ y ∈ U, IsUnit (a y) → c y = b y * a y ^ n := by
  obtain ⟨f, hf⟩ := section_equation_on_open hv ha
  have hunit (y : X) (hy : y ∈ U) : y ∈ X.basicOpen f ↔ IsUnit (a y) := by
    rw [hf y hy, Units.isUnit_units_mul, X.mem_basicOpen f y hy]
  obtain ⟨g, hg⟩ := section_equation_on_open
    (U := X.basicOpen f) (fun y hy => hu y (X.basicOpen_le f hy))
    (fun y hy => hb y (X.basicOpen_le f hy) ((hunit y (X.basicOpen_le f hy)).mp hy))
  obtain ⟨n, r, hr⟩ := clear_basic_open hU f g
  let u' : Coeff X := fun y => u y
  let v' : Coeff X := fun y => v y
  refine ⟨n, u' * v' ^ n * openCoeff r, ?_, ?_⟩
  · intro y hy
    have hs : SectionAt ((L * M ^ n) * 1) (u' * v' ^ n * openCoeff r) y :=
      sectionAt_mul (sectionAt_mul (sectionAt_frame (hu y hy))
        (sectionAt_pow (sectionAt_frame (hv y hy)) n)) (openCoeff_sectionAt r hy)
    rwa [mul_one] at hs
  · intro y hy h
    have hy' := (hunit y hy).mpr h
    rw [Pi.mul_apply, Pi.mul_apply, Pi.pow_apply, openCoeff_apply r hy, hr y hy hy',
      hg y hy', hf y hy, mul_pow, mul_mul_mul_comm]

end MerelFD.Polarization

end

-- Polarization.ExtendGlue
section

/-!
# Gluing by the generic value

At a fixed point use the same reference frame to compare two equations
on their common domain. The germ at the generic point detects equality
of regular functions since the scheme is integral.
-/

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw

universe u

namespace MerelFD.Polarization

variable {X : Scheme.{u}} {L M : GermLine X} {a b : Coeff X}
  {U : X.Opens} {x : X}

open TopologicalSpace

variable [IsIntegral X]

theorem sectionAt_eq_of_generic (ha : SectionAt L a x) (hb : SectionAt L b x)
    (h : a (genericPoint X) = b (genericPoint X)) : a x = b x := by
  obtain ⟨V, hxV, r, hr⟩ := ha
  obtain ⟨W, hxW, s, hs⟩ := hb
  let i : V ⊓ W ⟶ V := homOfLE inf_le_left
  let j : V ⊓ W ⟶ W := homOfLE inf_le_right
  have hx : x ∈ V ⊓ W := ⟨hxV, hxW⟩
  have hη : genericPoint X ∈ V ⊓ W :=
    ((genericPoint_spec X).mem_open_set_iff (V ⊓ W).isOpen).mpr ⟨x, trivial, hx⟩
  have he : X.presheaf.map i.op r = X.presheaf.map j.op s := by
    apply germ_injective_of_isIntegral X (genericPoint X) hη
    rw [X.presheaf.germ_res_apply i, X.presheaf.germ_res_apply j, hr, hs, h]
  apply ((L.val x x)⁻¹).mul_right_inj.mp
  exact ((X.presheaf.germ_res_apply i x hx r).trans (hr x hxV)).symm.trans
    ((congrArg (X.presheaf.germ (V ⊓ W) x hx) he).trans
      ((X.presheaf.germ_res_apply j x hx s).trans (hs x hxW)))

/-- A family locally representable with a prescribed generic value admits
a section agreeing with the family at each of its regular points. -/
theorem glue_generic_section (L : GermLine X) (U : X.Opens) (b : Coeff X)
    (h : ∀ x : U, ∃ W : X.Opens, (x : X) ∈ W ∧ ∃ d : Coeff X,
      (∀ y ∈ W, SectionAt L d y) ∧ d (genericPoint X) = b (genericPoint X)) :
    ∃ c : Coeff X, (∀ y ∈ U, SectionAt L c y) ∧ ∀ y ∈ U, SectionAt L b y → c y = b y := by
  classical
  choose W hx d hd hη using h
  let c : Coeff X := fun y => if hy : y ∈ U then d ⟨y, hy⟩ y else 0
  have he (y : X) (hy : y ∈ U) (v : Coeff X) (hv : SectionAt L v y)
      (heq : v (genericPoint X) = b (genericPoint X)) : c y = v y := by
    change (if h' : y ∈ U then d ⟨y, h'⟩ y else 0) = _
    rw [dite_eq_left hy]
    exact sectionAt_eq_of_generic (hd ⟨y, hy⟩ y (hx ⟨y, hy⟩)) hv
      ((hη ⟨y, hy⟩).trans heq.symm)
  refine ⟨c, ?_, fun y hy hb => he y hy b hb rfl⟩
  intro y hy
  let i : U := ⟨y, hy⟩
  have hmem : y ∈ W i ⊓ U := ⟨hx i, hy⟩
  exact sectionAt_congr (hd i y (hx i)) hmem fun z hz =>
    (he z hz.2 (d i) (hd i z hz.1) (hη i)).symm

end MerelFD.Polarization

end

-- Polarization.SectionBaseChart
section

/-!
# Coordinates on an affine chart after scalar extension

A basis of the base algebra over the field gives finitely supported
coordinates on each chart. Multiplication by a function on the original
scheme and restriction to a smaller chart act on each coordinate.
-/

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw TensorProduct

universe u v

noncomputable section

variable {X : Scheme.{u}} {R : Type u} [CommRing R]

/-- The germs of the global function induced by a base scalar. -/
def ringScalar (p : X ⟶ Spec (.of R)) : R →+* Coeff X :=
  RingHom.pi fun x => (X.presheaf.germ ⊤ x trivial).hom.comp
    (p.appTop.hom.comp (Scheme.ΓSpecIso (.of R)).inv.hom)

theorem germ_chartScalar (p : X ⟶ Spec (.of R)) (U : X.Opens) (x : X) (hx : x ∈ U) (r : R) :
    X.presheaf.germ U x hx (chartScalar p U r) = ringScalar p r x :=
  X.presheaf.germ_res_apply (homOfLE (show U ≤ ⊤ from le_top)) x hx
    (p.appTop ((Scheme.ΓSpecIso (.of R)).inv r))

variable {K : Type u} [Field K] (A : Over (Spec (.of K))) (R : Type u) [CommRing R] [Algebra K R]

abbrev sectionBaseScheme := pullback A.hom (Spec.map (CommRingCat.ofHom (algebraMap K R)))

abbrev sectionBaseFst : sectionBaseScheme A R ⟶ A.left :=
  pullback.fst A.hom (Spec.map (CommRingCat.ofHom (algebraMap K R)))

abbrev sectionBaseSnd : sectionBaseScheme A R ⟶ Spec (.of R) :=
  pullback.snd A.hom (Spec.map (CommRingCat.ofHom (algebraMap K R)))

variable {R} {ι : Type v} [DecidableEq ι] (B : Module.Basis ι K R)
    {U V : A.left.Opens}

/-- Expand a function on the inverse image of a chart in the chosen basis. -/
def baseChartCoeff (hU : IsAffineOpen U) :
    Γ(sectionBaseScheme A R, sectionBaseFst A R ⁻¹ᵁ U) ≃+ (ι →₀ Γ(A.left, U)) :=
  let _ := chartAlgebra A.hom U
  let _ := chartAlgebra (sectionBaseSnd A R) (sectionBaseFst A R ⁻¹ᵁ U)
  (chartTensor R A.hom hU).symm.toRingEquiv.toAddEquiv.trans
    (TensorProduct.equivFinsuppOfBasisLeft B).toAddEquiv

theorem baseChartCoeff_tmul (hU : IsAffineOpen U) (r : R) (a : Γ(A.left, U)) (i : ι) :
    baseChartCoeff A B hU (chartScalar (sectionBaseSnd A R) (sectionBaseFst A R ⁻¹ᵁ U) r *
      (sectionBaseFst A R).app U a) i = chartScalar A.hom U (B.repr r i) * a := by
  let _ := chartAlgebra A.hom U
  let _ := chartAlgebra (sectionBaseSnd A R) (sectionBaseFst A R ⁻¹ᵁ U)
  have h : chartTensor R A.hom hU (r ⊗ₜ[K] a) =
      chartScalar (sectionBaseSnd A R) (sectionBaseFst A R ⁻¹ᵁ U) r * (sectionBaseFst A R).app U a :=
    chartTensor_tmul R A.hom hU r a
  rw [← h]
  change TensorProduct.equivFinsuppOfBasisLeft B
    ((chartTensor R A.hom hU).symm (chartTensor R A.hom hU (r ⊗ₜ[K] a))) i = _
  rw [AlgEquiv.symm_apply_apply, TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply]
  rfl

theorem baseChartCoeff_sum (hU : IsAffineOpen U)
    (w : Γ(sectionBaseScheme A R, sectionBaseFst A R ⁻¹ᵁ U))
    (s : Finset ι) (hs : (baseChartCoeff A B hU w).support ⊆ s) :
    w = ∑ i ∈ s, chartScalar (sectionBaseSnd A R) (sectionBaseFst A R ⁻¹ᵁ U) (B i) *
      (sectionBaseFst A R).app U (baseChartCoeff A B hU w i) := by
  apply (baseChartCoeff A B hU).injective
  ext i
  rw [map_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single i]
  · rw [baseChartCoeff_tmul A B hU, Module.Basis.repr_self, Finsupp.single_eq_same, map_one,
      one_mul]
  · intro j _ hj
    rw [baseChartCoeff_tmul A B hU, Module.Basis.repr_self, Finsupp.single_eq_of_ne hj.symm,
      map_zero, zero_mul]
  · intro hi
    rw [baseChartCoeff_tmul A B hU, Module.Basis.repr_self, Finsupp.single_eq_same, map_one,
      one_mul]
    exact Finsupp.notMem_support_iff.mp fun h => hi (hs h)

/-- The coordinates transform by the very same transition functions as the sections. -/
theorem baseChartCoeff_res_mul (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U)
    (z : Γ(A.left, V)) (w : Γ(sectionBaseScheme A R, sectionBaseFst A R ⁻¹ᵁ U)) (i : ι) :
    baseChartCoeff A B hV ((sectionBaseFst A R).app V z *
      (sectionBaseScheme A R).presheaf.map (homOfLE (show sectionBaseFst A R ⁻¹ᵁ V ≤
        sectionBaseFst A R ⁻¹ᵁ U from fun _ hx => h hx)).op w) i =
      z * A.left.presheaf.map (homOfLE h).op (baseChartCoeff A B hU w i) := by
  let _ := chartAlgebra A.hom U
  let _ := chartAlgebra (sectionBaseSnd A R) (sectionBaseFst A R ⁻¹ᵁ U)
  obtain ⟨t, rfl⟩ := (chartTensor R A.hom hU).surjective w
  let j := homOfLE (show sectionBaseFst A R ⁻¹ᵁ V ≤ sectionBaseFst A R ⁻¹ᵁ U from fun _ hx => h hx)
  let Y := sectionBaseScheme A R
  let f := sectionBaseFst A R
  let p := sectionBaseSnd A R
  induction t using TensorProduct.inductionOn with
  | add a b ha hb =>
    simp only [map_add, mul_add, Finsupp.add_apply]
    exact congrArg₂ (· + ·) ha hb
  | tmul r a =>
    have ht : chartTensor R A.hom hU (r ⊗ₜ[K] a) = chartScalar p (f ⁻¹ᵁ U) r * f.app U a :=
      chartTensor_tmul R A.hom hU r a
    have hc : Y.presheaf.map j.op (chartScalar p (f ⁻¹ᵁ U) r) = chartScalar p (f ⁻¹ᵁ V) r :=
      congrArg (fun m : CommRingCat.of R ⟶ Γ(Y, f ⁻¹ᵁ V) => m r) (chartScalar_restrict p j.le)
    have hn : Y.presheaf.map j.op (f.app U a) =
        f.app V (A.left.presheaf.map (homOfLE h).op a) :=
      congrArg (fun m : Γ(A.left, U) ⟶ Γ(Y, f ⁻¹ᵁ V) => m a) (f.naturality (homOfLE h).op).symm
    have hk : A.left.presheaf.map (homOfLE h).op (chartScalar A.hom U (B.repr r i)) =
        chartScalar A.hom V (B.repr r i) :=
      congrArg (fun m : CommRingCat.of K ⟶ Γ(A.left, V) => m (B.repr r i))
        (chartScalar_restrict A.hom h)
    rw [ht]
    erw [map_mul (Y.presheaf.map j.op).hom, hc, hn, mul_left_comm, ← map_mul (f.app V).hom,
      baseChartCoeff_tmul A B hV, baseChartCoeff_tmul A B hU,
      map_mul (A.left.presheaf.map (homOfLE h).op).hom, hk, mul_left_comm]

end

end MerelFD.Polarization

end

-- Polarization.SplitPoint
section

/-!
# Splitting the first two terms of a normalized complex

Restriction to a base point detects constants. Choosing a linear left
inverse of the augmented differential gives a contraction on its image.
-/

namespace MerelFD.Polarization

open TensorProduct LinearMap

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N]

theorem split_at_point (d : M →ₗ[K] N) (a : M →ₗ[K] K)
    (hd : ∀ m, d m = 0 → a m = 0 → m = 0)
    (ha : ∀ t : K, ∃ m, d m = 0 ∧ a m = t) :
    ∃ (p : N →ₗ[K] M) (c : K →ₗ[K] M),
      p.comp d + c.comp a = LinearMap.id ∧ d.comp c = 0 := by
  have h : ker (d.prod a) = ⊥ := by
    rw [ker_eq_bot']
    intro m hm
    exact hd m (congrArg Prod.fst hm) (congrArg Prod.snd hm)
  obtain ⟨r, hr⟩ := (d.prod a).exists_leftInverse_of_injective h
  refine ⟨r.comp (inl K N K), r.comp (inr K N K), ?_, ?_⟩
  · ext m
    change r (d m, 0) + r (0, a m) = m
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
    exact DFunLike.congr_fun hr m
  · apply LinearMap.ext
    intro t
    obtain ⟨m, hm, hmt⟩ := ha t
    have hrm : r (d m, a m) = m := DFunLike.congr_fun hr m
    rw [hm, hmt] at hrm
    change d (r (0, t)) = 0
    rw [hrm, hm]

variable {P Q : Type*} [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]

theorem tensor_right_detects (e : P →ₗ[K] Q) (b : P →ₗ[K] K)
    (he : ∀ m, e m = 0 → b m = 0 → m = 0)
    (hb : ∀ t : K, ∃ m, e m = 0 ∧ b m = t) {x y : N ⊗[K] P}
    (h : e.lTensor N x = e.lTensor N y) (h' : b.lTensor N x = b.lTensor N y) :
    x = y := by
  obtain ⟨p, c, s, _⟩ := split_at_point e b he hb
  have aux (z : N ⊗[K] P) : p.lTensor N (e.lTensor N z) + c.lTensor N (b.lTensor N z) = z := by
    rw [← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply,
      ← LinearMap.add_apply, ← LinearMap.lTensor_add, s, LinearMap.lTensor_id, LinearMap.id_apply]
  exact (aux x).symm.trans (by rw [h, h', aux])

end MerelFD.Polarization

end

-- Polarization.SplitGrid
section

/-!
# A two-direction additive gluing criterion

One cochain records changes of the first chart, the other changes of the
second. Commuting these two changes and testing both axes suffices.
-/

namespace MerelFD.Polarization

open TensorProduct LinearMap

universe u
variable {K M N P Q : Type u} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] [AddCommGroup P] [Module K P]
    [AddCommGroup Q] [Module K Q]

private theorem commute_sides (d : M →ₗ[K] N) (e : P →ₗ[K] Q) (t : M ⊗[K] P) :
    e.lTensor N (d.rTensor P t) = d.rTensor Q (e.lTensor M t) := by
  rw [← comp_apply, ← comp_apply, lTensor_comp_rTensor, rTensor_comp_lTensor]

theorem split_grid (d : M →ₗ[K] N) (e : P →ₗ[K] Q) (a : M →ₗ[K] K) (b : P →ₗ[K] K)
    (hd : ∀ m, d m = 0 → a m = 0 → m = 0)
    (ha : ∀ t : K, ∃ m, d m = 0 ∧ a m = t)
    (he : ∀ m, e m = 0 → b m = 0 → m = 0)
    (hb : ∀ t : K, ∃ m, e m = 0 ∧ b m = t)
    (H : N ⊗[K] P) (V : M ⊗[K] Q) (hm : e.lTensor N H = d.rTensor Q V)
    (hh : ∃ u : M ⊗[K] K, b.lTensor N H = d.rTensor K u)
    (hv : ∃ v : K ⊗[K] P, a.rTensor Q V = e.lTensor K v) :
    ∃ S : M ⊗[K] P, d.rTensor P S = H ∧ e.lTensor M S = V := by
  obtain ⟨p, c, s, hc⟩ := split_at_point d a hd ha
  obtain ⟨u, hu⟩ := hh
  obtain ⟨v, hv'⟩ := hv
  have hs {T : Type u} [AddCommGroup T] [Module K T] (t : M ⊗[K] T) :
      p.rTensor T (d.rTensor T t) + c.rTensor T (a.rTensor T t) = t := by
    rw [← rTensor_comp_apply, ← rTensor_comp_apply, ← LinearMap.add_apply,
      ← rTensor_add, s, rTensor_id, id_apply]
  let S := p.rTensor P H + c.rTensor P v
  have hS : e.lTensor M S = V := by
    dsimp only [S]
    rw [map_add, commute_sides, commute_sides, hm, ← hv', hs]
  refine ⟨S, tensor_right_detects e b he hb ?_ ?_, hS⟩
  · rw [commute_sides, hS, hm]
  · dsimp only [S]
    rw [commute_sides, map_add, commute_sides, commute_sides, hu,
      map_add, ← rTensor_comp_apply K d c, hc, rTensor_zero, LinearMap.zero_apply, add_zero]
    have h := congrArg (d.rTensor K) (hs u)
    rw [map_add, ← rTensor_comp_apply K d c, hc, rTensor_zero, LinearMap.zero_apply, add_zero] at h
    exact h

end MerelFD.Polarization

end
