import Conjectures.Erdos.MerelFrobeniusDegree.B08
import Conjectures.Erdos.MerelFrobeniusDegree.B05
import Mathlib.LinearAlgebra.Basis.VectorSpace

-- Polarization.SectionBaseLocal
section

/-!
# Descent of coordinates of a section

An expression in a local frame gives a family of coefficients on the
original scheme. On overlaps the change of frame acts on each coefficient
by the same unit, so their values as sections agree.
-/

namespace MerelFD.Polarization

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw

universe u v

variable {K : Type u} [Field K] (A : Over (Spec (.of K))) (L : GermLine A.left)
  (R : Type u) [CommRing R] [Algebra K R] (b : Coeff (sectionBaseScheme A R))

/-- A regular expression for the given section in a frame pulled back from an affine open. -/
structure BaseExpression where
  U : A.left.Opens
  aff : IsAffineOpen U
  u : UnitField A.left
  frame : ∀ x ∈ U, FrameAt L u x
  w : Γ(sectionBaseScheme A R, sectionBaseFst A R ⁻¹ᵁ U)
  eqn : ∀ y : sectionBaseScheme A R, ∀ hy : sectionBaseFst A R y ∈ U,
    (sectionBaseScheme A R).presheaf.germ _ y hy w =
      (sectionBaseFst A R).stalkMap y (↑((u (sectionBaseFst A R y))⁻¹)) * b y

variable {A L R b}

theorem exists_base_expression (hb : IsSection (linePull (sectionBaseFst A R) L) b) (x : A.left) :
    ∃ D : BaseExpression A L R b, x ∈ D.U ∧ D.u = L.val x := by
  obtain ⟨W, hx, hw⟩ := L.property x
  obtain ⟨U, hU, hu, h⟩ := exists_isAffineOpen_mem_and_subset hx
  let f := sectionBaseFst A R
  have hf (y : sectionBaseScheme A R) (hy : y ∈ f ⁻¹ᵁ U) :
      FrameAt (linePull f L) (unitPull f (L.val x)) y :=
    frameAt_pull f (hw (f y) (h hy))
  obtain ⟨w, he⟩ := section_on_frame _ hf hb
  refine ⟨⟨U, hU, L.val x, fun z hz => hw z (h hz), w, fun y hy => ?_⟩, hu, rfl⟩
  rw [he y hy, unitPull_apply, ← map_inv]
  rfl

namespace BaseExpression

variable (D E : BaseExpression A L R b)

private theorem transition {x : A.left} (hx : x ∈ D.U) (hx' : x ∈ E.U) :
    ∃ (W : A.left.Opens) (_ : IsAffineOpen W) (_ : W ≤ D.U) (_ : W ≤ E.U) (_ : x ∈ W)
      (z : Γ(A.left, W)), ∀ y : A.left, ∀ hy : y ∈ W,
        A.left.presheaf.germ W y hy z = ↑(D.u y / E.u y) := by
  have hu := unit_regular_div (D.frame x hx) (E.frame x hx')
  rw [div_div_div_cancel_right] at hu
  obtain ⟨V, hv, z, hz⟩ := hu
  obtain ⟨W, hW, hw, h⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ D.U ⊓ E.U ⊓ V from ⟨⟨hx, hx'⟩, hv⟩)
  let i : W ⟶ V := homOfLE (h.trans inf_le_right)
  refine ⟨W, hW, h.trans (inf_le_left.trans inf_le_left),
    h.trans (inf_le_left.trans inf_le_right), hw, A.left.presheaf.map i.op (z : Γ(A.left, V)),
    fun y hy => ?_⟩
  exact (A.left.presheaf.germ_res_apply i y hy _).trans (hz y (h hy).2)

private theorem overlap {W : A.left.Opens} (hd : W ≤ D.U) (he : W ≤ E.U)
    (z : Γ(A.left, W)) (hz : ∀ x : A.left, ∀ hx : x ∈ W,
      A.left.presheaf.germ W x hx z = ↑(D.u x / E.u x)) :
    (sectionBaseFst A R).app W z *
      (sectionBaseScheme A R).presheaf.map (homOfLE (show sectionBaseFst A R ⁻¹ᵁ W ≤
        sectionBaseFst A R ⁻¹ᵁ D.U from fun _ hx => hd hx)).op D.w =
    (sectionBaseFst A R).app W 1 *
      (sectionBaseScheme A R).presheaf.map (homOfLE (show sectionBaseFst A R ⁻¹ᵁ W ≤
        sectionBaseFst A R ⁻¹ᵁ E.U from fun _ hx => he hx)).op E.w := by
  let f := sectionBaseFst A R
  let Y := sectionBaseScheme A R
  let i : f ⁻¹ᵁ W ⟶ f ⁻¹ᵁ D.U := homOfLE (fun _ hx => hd hx)
  let j : f ⁻¹ᵁ W ⟶ f ⁻¹ᵁ E.U := homOfLE (fun _ hx => he hx)
  apply TopCat.Presheaf.section_ext Y.sheaf
  intro y hy
  change Y.presheaf.germ (f ⁻¹ᵁ W) y hy (f.app W z * Y.presheaf.map i.op D.w) =
    Y.presheaf.germ (f ⁻¹ᵁ W) y hy (f.app W 1 * Y.presheaf.map j.op E.w)
  erw [map_one, one_mul, map_mul, Y.presheaf.germ_res_apply i, Y.presheaf.germ_res_apply j,
    D.eqn y (hd hy), E.eqn y (he hy), ← f.germ_stalkMap_apply W y hy, hz (f y) hy,
    ← mul_assoc, ← map_mul (f.stalkMap y).hom, ← Units.val_mul, div_eq_mul_inv,
    mul_comm (D.u (f y)), mul_inv_cancel_right]

variable {ι : Type v} [DecidableEq ι] (B : Module.Basis ι K R)

noncomputable def coord (i : ι) (x : A.left) (hx : x ∈ D.U) : A.left.presheaf.stalk x :=
  (D.u x : A.left.presheaf.stalk x) *
    A.left.presheaf.germ D.U x hx (baseChartCoeff A B D.aff D.w i)

/-- Each coordinate has the same value in any local expression at the point. -/
theorem coord_eq (i : ι) (x : A.left) (hx : x ∈ D.U) (hx' : x ∈ E.U) :
    D.coord B i x hx = E.coord B i x hx' := by
  obtain ⟨W, hW, hd, he, hw, z, hz⟩ := D.transition E hx hx'
  have e := congrArg (fun w => baseChartCoeff A B hW w i) (D.overlap E hd he z hz)
  dsimp only at e
  rw [baseChartCoeff_res_mul A B D.aff hW hd, baseChartCoeff_res_mul A B E.aff hW he,
    one_mul] at e
  have h := congrArg (A.left.presheaf.germ W x hw) e
  rw [map_mul, hz x hw, A.left.presheaf.germ_res_apply (homOfLE hd),
    A.left.presheaf.germ_res_apply (homOfLE he)] at h
  unfold coord
  rw [← h, div_eq_mul_inv, Units.val_mul, mul_assoc, mul_left_comm, Units.mul_inv_cancel_left]

end BaseExpression

/-- Taking the coefficient of each basis vector gives a section on the original scheme. -/
theorem base_coordinates {ι : Type v} [DecidableEq ι] (B : Module.Basis ι K R)
    (hb : IsSection (linePull (sectionBaseFst A R) L) b) :
    ∃ a : ι → SectionSpace A L, ∀ (D : BaseExpression A L R b) (i : ι) (x : A.left),
      ∀ hx : x ∈ D.U, (a i).val x = D.coord B i x hx := by
  choose D hx hu using exists_base_expression hb
  let c : ι → Coeff A.left := fun i x => (D x).coord B i x (hx x)
  have he (E : BaseExpression A L R b) (i : ι) (x : A.left) (h : x ∈ E.U) :
      c i x = E.coord B i x h := (D x).coord_eq E B i x (hx x) h
  have hs (i : ι) : IsSection L (c i) := by
    intro x
    refine ⟨(D x).U, hx x, baseChartCoeff A B (D x).aff (D x).w i, fun y hy => ?_⟩
    rw [he (D x) i y hy, BaseExpression.coord, hu x, Units.inv_mul_cancel_left]
  exact ⟨fun i => ⟨c i, hs i⟩, he⟩

end MerelFD.Polarization

end

-- Polarization.SectionBaseExpansion
section

/-!
# Finite expansion of a section after changing base

On each affine chart the expression in the chosen basis has finite
support. Taking the union of these supports over a finite cover gives
a single sum valid on the whole scheme.
-/

namespace MerelFD.Polarization

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw

universe u v

variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]
    {A : Over (Spec (.of K))} {L : GermLine A.left} {b : Coeff (sectionBaseScheme A R)}
    {ι : Type v} [DecidableEq ι] (B : Module.Basis ι K R)

private theorem expand_at (D : BaseExpression A L R b) (y : sectionBaseScheme A R)
    (hy : sectionBaseFst A R y ∈ D.U) (s : Finset ι)
    (hs : (baseChartCoeff A B D.aff D.w).support ⊆ s) :
    b y = ∑ i ∈ s, ringScalar (sectionBaseSnd A R) (B i) y *
      (sectionBaseFst A R).stalkMap y (D.coord B i (sectionBaseFst A R y) hy) := by
  let f := sectionBaseFst A R
  let Y := sectionBaseScheme A R
  let u := D.u (f y)
  have h : b y = f.stalkMap y (u : A.left.presheaf.stalk (f y)) *
      Y.presheaf.germ (f ⁻¹ᵁ D.U) y hy D.w := by
    erw [D.eqn y hy, ← mul_assoc, ← map_mul (f.stalkMap y).hom, Units.mul_inv, map_one, one_mul]
  rw [h, baseChartCoeff_sum A B D.aff D.w s hs, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  erw [map_mul, germ_chartScalar (sectionBaseSnd A R) (f ⁻¹ᵁ D.U) y hy (B i),
    ← f.germ_stalkMap_apply D.U y hy, BaseExpression.coord, map_mul (f.stalkMap y).hom,
    mul_left_comm]

/-- Relative to any basis of the base algebra, the section is a finite sum of pullbacks. -/
theorem section_base_expand [CompactSpace A.left]
    (hb : IsSection (linePull (sectionBaseFst A R) L) b) :
    ∃ (s : Finset ι) (a : ι → SectionSpace A L),
      b = ∑ i ∈ s, ringScalar (sectionBaseSnd A R) (B i) *
        coeffPull (sectionBaseFst A R) (a i).val := by
  obtain ⟨a, ha⟩ := base_coordinates B hb
  choose D hx _ using exists_base_expression hb
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x => ((D x).U : Set A.left))
    (fun x => (D x).U.isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let S := fun x => (baseChartCoeff A B (D x).aff (D x).w).support
  refine ⟨F.biUnion S, a, ?_⟩
  funext y
  obtain ⟨x, hxF, hy⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ (sectionBaseFst A R y)))
  have hS : S x ⊆ F.biUnion S := fun i hi => Finset.mem_biUnion.mpr ⟨x, hxF, hi⟩
  rw [Finset.sum_apply, expand_at B (D x) y hy _ hS]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, coeffPull_apply, ha (D x) i _ hy]

end MerelFD.Polarization

end

-- Polarization.SectionBase
section

/-!
# A basis of sections spans after extension to an arbitrary algebra

First expand in a basis of the algebra over the field. Then expand each
of the finitely many resulting sections in the given basis of sections.
-/

namespace MerelFD.Polarization

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MerelFD.Seesaw

universe u v

variable {K : Type u} [Field K] (A : Over (Spec (.of K))) (L : GermLine A.left)
    (R : Type u) [CommRing R] [Algebra K R]

/-- Pulling scalars back along the two sides of the square gives the same germs. -/
theorem sectionScalar_base (c : K) (y : sectionBaseScheme A R) :
    (sectionBaseFst A R).stalkMap y (sectionScalar A c (sectionBaseFst A R y)) =
      ringScalar (sectionBaseSnd A R) (algebraMap K R c) y := by
  let f := sectionBaseFst A R
  let p := sectionBaseSnd A R
  let Y := sectionBaseScheme A R
  obtain ⟨U, hU, hx, _⟩ :=
    exists_isAffineOpen_mem_and_subset (show f y ∈ (⊤ : A.left.Opens) from trivial)
  have he : f.app U (chartScalar A.hom U c) = chartScalar p (f ⁻¹ᵁ U) (algebraMap K R c) :=
    congrArg (fun g : CommRingCat.of K ⟶ Γ(Y, f ⁻¹ᵁ U) => g c) (chartPushout R A.hom hU).w.symm
  exact (congrArg (f.stalkMap y) (germ_chartScalar A.hom U (f y) hx c).symm).trans
    ((f.germ_stalkMap_apply U y hx _).trans
      ((congrArg (Y.presheaf.germ (f ⁻¹ᵁ U) y hx) he).trans (germ_chartScalar p _ y hx _)))

private noncomputable def sectionPullAdd :
    SectionSpace A L →+ Coeff (sectionBaseScheme A R) where
  toFun a := coeffPull (sectionBaseFst A R) a.val
  map_zero' := funext fun y => map_zero ((sectionBaseFst A R).stalkMap y).hom
  map_add' a b := funext fun y => map_add ((sectionBaseFst A R).stalkMap y).hom
    (a.val (sectionBaseFst A R y)) (b.val (sectionBaseFst A R y))

private theorem sectionPullAdd_smul (c : K) (a : SectionSpace A L) :
    sectionPullAdd A L R (c • a) = ringScalar (sectionBaseSnd A R) (algebraMap K R c) *
      coeffPull (sectionBaseFst A R) a.val := by
  funext y
  change (sectionBaseFst A R).stalkMap y ((c • a).val (sectionBaseFst A R y)) = _
  rw [sectionSpace_smul, map_mul, sectionScalar_base A R]
  rfl

variable {ι : Type v} [Fintype ι] (e : Module.Basis ι K (SectionSpace A L))

private theorem expand_basis (a : SectionSpace A L) :
    coeffPull (sectionBaseFst A R) a.val =
      ∑ i, ringScalar (sectionBaseSnd A R) (algebraMap K R (e.repr a i)) *
        coeffPull (sectionBaseFst A R) (e i).val := by
  have h := congrArg (sectionPullAdd A L R) (e.sum_repr a).symm
  rw [map_sum] at h
  exact h.trans (Finset.sum_congr rfl fun i _ => sectionPullAdd_smul A L R (e.repr a i) (e i))

/-- A finite basis over the field spans all sections after any affine extension of scalars. -/
theorem section_base_span [IsProper A.hom] (b : Coeff (sectionBaseScheme A R))
    (hb : IsSection (linePull (sectionBaseFst A R) L) b) :
    ∃ c : ι → R, b = ∑ i, ringScalar (sectionBaseSnd A R) (c i) *
      coeffPull (sectionBaseFst A R) (e i).val := by
  classical
  have : CompactSpace A.left := QuasiCompact.compactSpace_of_compactSpace A.hom
  let B := Module.Free.chooseBasis K R
  obtain ⟨s, a, ha⟩ := section_base_expand B hb
  refine ⟨fun i => ∑ j ∈ s, B j * algebraMap K R (e.repr (a j) i), ?_⟩
  have h (j : Module.Free.ChooseBasisIndex K R) :
      ringScalar (sectionBaseSnd A R) (B j) * coeffPull (sectionBaseFst A R) (a j).val =
        ∑ i, ringScalar (sectionBaseSnd A R) (B j) *
          (ringScalar (sectionBaseSnd A R) (algebraMap K R (e.repr (a j) i)) *
            coeffPull (sectionBaseFst A R) (e i).val) := by
    rw [expand_basis A L R e (a j), Finset.mul_sum]
  rw [ha, Finset.sum_congr rfl (fun j _ => h j), Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, mul_assoc]

end MerelFD.Polarization

end

-- Polarization.SectionBaseUnique
section

/-!
# Independence after changing base

A relation over the algebra gives a relation on every affine frame.
Taking coordinates in a vector space basis of the algebra then gives
relations over the field, which vanish by the original independence.
-/

namespace MerelFD.Polarization

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw

universe u v w

variable {K : Type u} [Field K] (A : Over (Spec (.of K))) (L : GermLine A.left)
    (R : Type u) [CommRing R] [Algebra K R] {ι : Type v} [Fintype ι]
    (e : Module.Basis ι K (SectionSpace A L)) (c : ι → R)
    (hc : ∑ i, ringScalar (sectionBaseSnd A R) (c i) *
      coeffPull (sectionBaseFst A R) (e i).val = 0)

include hc in
private theorem chart_relation (U : A.left.Opens) (t : ι → Γ(A.left, U)) (u : UnitField A.left)
    (ht : ∀ i, ∀ x : A.left, ∀ hx : x ∈ U, A.left.presheaf.germ U x hx (t i) =
      ↑((u x)⁻¹) * (e i).val x) :
    ∑ i, chartScalar (sectionBaseSnd A R) (sectionBaseFst A R ⁻¹ᵁ U) (c i) *
      (sectionBaseFst A R).app U (t i) = 0 := by
  let Y := sectionBaseScheme A R
  let f := sectionBaseFst A R
  apply TopCat.Presheaf.section_ext Y.sheaf
  intro y hy
  have h := congrArg (fun a : Coeff Y => a y) hc
  dsimp only at h
  rw [Finset.sum_apply, Pi.zero_apply] at h
  rw [map_sum, map_zero]
  let k := f.stalkMap y (↑((u (f y))⁻¹))
  refine Eq.trans ?_ ((congrArg (k * ·) h).trans (mul_zero _))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [map_mul, germ_chartScalar (sectionBaseSnd A R) (f ⁻¹ᵁ U) y hy (c i),
    ← f.germ_stalkMap_apply U y hy, ht i (f y) hy, map_mul (f.stalkMap y).hom,
    Pi.mul_apply, coeffPull_apply, mul_left_comm]

private noncomputable def sectionValue (x : A.left) :
    SectionSpace A L →+ A.left.presheaf.stalk x where
  toFun a := a.val x
  map_zero' := rfl
  map_add' _ _ := rfl

include hc in
private theorem coordinate_relation {κ : Type w} [DecidableEq κ] (B : Module.Basis κ K R) (j : κ) :
    ∑ i, B.repr (c i) j • e i = 0 := by
  apply Subtype.ext
  funext x
  obtain ⟨W, hx, hw⟩ := L.property x
  obtain ⟨U, hU, hu, h⟩ := exists_isAffineOpen_mem_and_subset hx
  choose t ht using fun i => section_on_frame (u := L.val x) (L := L) (a := (e i).val) U
    (fun z hz => hw z (h hz)) (e i).property
  have hh := congrArg (fun w => baseChartCoeff A B hU w j)
    (chart_relation A L R e c hc U t (L.val x) ht)
  dsimp only at hh
  rw [map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.zero_apply] at hh
  have h0 : (∑ i, chartScalar A.hom U (B.repr (c i) j) * t i) = 0 :=
    (Finset.sum_congr rfl (fun i _ => (baseChartCoeff_tmul A B hU (c i) (t i) j).symm)).trans hh
  have h1 := congrArg (A.left.presheaf.germ U x hu) h0
  rw [map_sum, map_zero] at h1
  change sectionValue A L x (∑ i, B.repr (c i) j • e i) = 0
  apply ((L.val x x)⁻¹).mul_right_inj.mp
  rw [mul_zero, map_sum, Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
  change ↑((L.val x x)⁻¹) * (B.repr (c i) j • e i).val x = _
  rw [sectionSpace_smul, map_mul, germ_chartScalar A.hom U x hu, ht i x hu, mul_left_comm]
  rfl

include hc in
theorem section_base_relation : ∀ i, c i = 0 := by
  classical
  let B := Module.Free.chooseBasis K R
  intro i
  apply B.repr.injective
  rw [map_zero]
  ext j
  exact Fintype.linearIndependent_iff.mp e.linearIndependent (fun k => B.repr (c k) j)
    (coordinate_relation A L R e c hc B j) i

/-- Equality of expansions detects every coefficient, even over a ring with zero divisors. -/
theorem section_base_unique (d : ι → R)
    (h : ∑ i, ringScalar (sectionBaseSnd A R) (c i) * coeffPull (sectionBaseFst A R) (e i).val =
      ∑ i, ringScalar (sectionBaseSnd A R) (d i) * coeffPull (sectionBaseFst A R) (e i).val) :
    c = d := by
  have h0 : ∑ i, ringScalar (sectionBaseSnd A R) ((c - d) i) *
      coeffPull (sectionBaseFst A R) (e i).val = 0 := by
    simp only [Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self]
  exact sub_eq_zero.mp (funext (section_base_relation A L R e (c - d) h0))

theorem section_base_existsUnique [IsProper A.hom] (b : Coeff (sectionBaseScheme A R))
    (hb : IsSection (linePull (sectionBaseFst A R) L) b) :
    ∃! d : ι → R, b = ∑ i, ringScalar (sectionBaseSnd A R) (d i) *
      coeffPull (sectionBaseFst A R) (e i).val := by
  obtain ⟨d, hd⟩ := section_base_span A L R e b hb
  exact ⟨d, hd, fun c hc => section_base_unique A L R e c d (hc.symm.trans hd)⟩

end MerelFD.Polarization

end
