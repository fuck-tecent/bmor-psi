import Conjectures.Erdos.MerelFrobeniusDegree.B08
import Conjectures.Erdos.MerelFrobeniusDegree.S04

-- Polarization.ExtendGlobal
section

/-!
# Extending a section after twisting

A finite subcover bounds all local denominator exponents. Taking one more
power makes the local extensions agree at the generic point even if the
original section vanishes identically.
-/

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw

universe u

namespace MerelFD.Polarization

variable {X : Scheme.{u}} {L M : GermLine X} {a b : Coeff X}
  {U : X.Opens} {x : X}

open TopologicalSpace

private theorem extend_near (ha : ∀ y ∈ U, SectionAt M a y)
    (hb : ∀ y ∈ U, IsUnit (a y) → SectionAt L b y) (x : U) :
    ∃ W : X.Opens, (x : X) ∈ W ∧ W ≤ U ∧ ∃ (n : ℕ) (c : Coeff X),
      (∀ y ∈ W, SectionAt (L * M ^ n) c y) ∧
      ∀ y ∈ W, IsUnit (a y) → c y = b y * a y ^ n := by
  obtain ⟨V, hxV, hu⟩ := L.property x
  obtain ⟨T, hxT, hv⟩ := M.property x
  have hx : (x : X) ∈ U ⊓ V ⊓ T := ⟨⟨x.2, hxV⟩, hxT⟩
  obtain ⟨W, hW, hxW, hw⟩ := exists_isAffineOpen_mem_and_subset hx
  refine ⟨W, hxW, fun _ hy => (hw hy).1.1, ?_⟩
  exact extend_on_chart (u := L.val x) (v := M.val x) hW
    (fun y hy => hu y (hw hy).1.2) (fun y hy => hv y (hw hy).2)
    (fun y hy => ha y (hw hy).1.1) (fun y hy => hb y (hw hy).1.1)

variable [IsIntegral X]

/-- Extend a section from the nonvanishing locus to a quasi-compact open,
after multiplying by a sufficiently high power of the defining section. -/
theorem extend_section_on_compact (hU : IsCompact (U : Set X))
    (ha : ∀ x ∈ U, SectionAt M a x)
    (hb : ∀ x ∈ U, IsUnit (a x) → SectionAt L b x) :
    ∃ (n : ℕ) (c : Coeff X), (∀ x ∈ U, SectionAt (L * M ^ n) c x) ∧
      ∀ x ∈ U, IsUnit (a x) → c x = b x * a x ^ n := by
  classical
  choose W hx hw n c hc he using extend_near ha hb
  obtain ⟨F, hF⟩ := hU.elim_finite_subcover (fun i => (W i : Set X)) (fun i => (W i).isOpen)
    (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hx ⟨y, hy⟩⟩)
  let N := F.sup n + 1
  have hlocal (x : U) : ∃ V : X.Opens, (x : X) ∈ V ∧ ∃ d : Coeff X,
      (∀ y ∈ V, SectionAt (L * M ^ N) d y) ∧
      d (genericPoint X) = (b * a ^ N) (genericPoint X) := by
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.mp (hF x.2)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (show n i ≤ F.sup n from Finset.le_sup hi)
    have hn : N = n i + (r + 1) := by rw [show N = F.sup n + 1 from rfl, hr, Nat.add_assoc]
    refine ⟨W i, hxi, c i * a ^ (r + 1), ?_, ?_⟩
    · intro y hy
      rw [hn, pow_add, ← mul_assoc]
      exact sectionAt_mul (hc i y hy) (sectionAt_pow (ha y (hw i hy)) _)
    · have hη : genericPoint X ∈ W i :=
        ((genericPoint_spec X).mem_open_set_iff (W i).isOpen).mpr ⟨x, trivial, hxi⟩
      rw [Pi.mul_apply, Pi.pow_apply, Pi.mul_apply, Pi.pow_apply, hn,
        pow_add _ (n i) (r + 1), ← mul_assoc]
      by_cases h : IsUnit (a (genericPoint X))
      · rw [he i _ hη h]
      · have hz : (a (genericPoint X) : X.functionField) = 0 :=
          Classical.byContradiction fun hne => h (isUnit_iff_ne_zero.mpr hne)
        rw [pow_succ (a (genericPoint X)) r, hz, mul_zero, mul_zero, mul_zero]
  obtain ⟨d, hd, hd'⟩ := glue_generic_section (L * M ^ N) U (b * a ^ N) hlocal
  refine ⟨N, d, hd, fun y hy h => ?_⟩
  exact hd' y hy (sectionAt_mul (hb y hy h) (sectionAt_pow (ha y hy) N))

/-- Global extension on a quasi-compact integral scheme. -/
theorem extend_section [CompactSpace X]
    (ha : IsSection M a) (hb : ∀ y : X, IsUnit (a y) → SectionAt L b y) :
    ∃ (n : ℕ) (c : Coeff X), IsSection (L * M ^ n) c ∧
      ∀ y : X, IsUnit (a y) → c y = b y * a y ^ n := by
  obtain ⟨n, c, hc, he⟩ := extend_section_on_compact
    (U := ⊤) isCompact_univ (fun y _ => ha y) (fun y _ => hb y)
  exact ⟨n, c, fun y => hc y trivial, fun y => he y trivial⟩

end MerelFD.Polarization

end

-- Polarization.ExtendAffine
section

/-!
# Sections nonvanishing at a prescribed point

On an affine open, shrink a frame neighbourhood to a basic open and
clear the denominator of that frame. Then extend once more from the
affine nonvanishing locus to the ambient scheme.
-/

open CategoryTheory AlgebraicGeometry MerelFD.Seesaw

universe u

namespace MerelFD.Polarization

variable {X : Scheme.{u}} {L M : GermLine X} {a b : Coeff X}
  {U : X.Opens} {x : X}

variable [IsIntegral X]

/-- A section on an affine open that generates the line at a given point. -/
theorem exists_section_on_affine (L : GermLine X) (hU : IsAffineOpen U) (hx : x ∈ U) :
    ∃ b : Coeff X, (∀ y ∈ U, SectionAt L b y) ∧ IsUnit (b x) := by
  obtain ⟨V, hxV, hv⟩ := L.property x
  obtain ⟨s, hsub, hxs⟩ := hU.exists_basicOpen_le (V := V) ⟨x, hxV⟩ hx
  let v : Coeff X := fun y => L.val x y
  have hs (y : X) (hy : y ∈ U) : y ∈ X.basicOpen s ↔ IsUnit (openCoeff s y) := by
    rw [openCoeff_apply s hy, X.mem_basicOpen s y hy]
  have h (y : X) (hy : y ∈ U) (hsy : IsUnit (openCoeff s y)) : SectionAt L v y :=
    sectionAt_frame (hv y (hsub ((hs y hy).mpr hsy)))
  obtain ⟨n, b, hb, he⟩ := extend_section_on_compact hU.isCompact
    (fun y hy => openCoeff_sectionAt s hy) h
  rw [one_pow, mul_one] at hb
  refine ⟨b, hb, ?_⟩
  have hx' := (hs x hx).mp hxs
  rw [he x hx hx']
  exact (L.val x x).isUnit.mul (hx'.pow n)

/-- If the unit locus of a section is affine, then any line twisted by
a suitable power of its line has a section nonvanishing at a given point
of that locus. -/
theorem exists_unit_twist [CompactSpace X] (L : GermLine X) (ha : IsSection M a)
    (hU : IsAffineOpen U) (hu : ∀ y : X, y ∈ U ↔ IsUnit (a y)) (hx : x ∈ U) :
    ∃ (n : ℕ) (c : Coeff X), IsSection (L * M ^ n) c ∧ IsUnit (c x) := by
  obtain ⟨b, hb, hbx⟩ := exists_section_on_affine L hU hx
  obtain ⟨n, c, hc, he⟩ := extend_section ha (fun y hy => hb y ((hu y).mpr hy))
  refine ⟨n, c, hc, ?_⟩
  have hx' := (hu x).mp hx
  rw [he x hx']
  exact hbx.mul (hx'.pow n)

end MerelFD.Polarization

end

-- Polarization.RectangleTensor
section

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))

abbrev rectangle (U : X.Opens) (V : Y.Opens) : (pullback p q : Scheme.{u}).Opens :=
  (pullback.fst p q) ⁻¹ᵁ U ⊓ (pullback.snd p q) ⁻¹ᵁ V

abbrev rectLeft (U : X.Opens) (V : Y.Opens) : Γ(X, U) ⟶ Γ(pullback p q, rectangle p q U V) :=
  (pullback.fst p q).appLE U _ inf_le_left

abbrev rectRight (U : X.Opens) (V : Y.Opens) : Γ(Y, V) ⟶ Γ(pullback p q, rectangle p q U V) :=
  (pullback.snd p q).appLE V _ inf_le_right

variable {U : X.Opens} {V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)

include hU hV in
theorem rectangle_affine : IsAffineOpen (rectangle p q U V) := by
  have : IsAffine (⊤ : (Spec (.of K)).Opens) := isAffineOpen_top _
  have : IsAffine U := hU
  have : IsAffine V := hV
  exact .of_isIso (Scheme.Hom.isPullback_resLE (IsPullback.of_hasPullback p q)
    (show V ≤ q ⁻¹ᵁ ⊤ by simp) (show U ≤ p ⁻¹ᵁ ⊤ by simp) rfl).isoPullback.hom

include hU hV in
theorem rect_pushout : IsPushout (chartScalar p U) (chartScalar q V)
    (rectLeft p q U V) (rectRight p q U V) := by
  have hT : V ≤ q ⁻¹ᵁ ⊤ := by simp
  have hX : U ≤ p ⁻¹ᵁ ⊤ := by simp
  let H := IsPullback.of_hasPullback p q
  have h := (isIso_pushoutSection_iff H hT hX rfl).mp
    (isIso_pushoutSection_of_isAffineOpen H hT hX rfl (isAffineOpen_top _) hV hU)
  exact h.of_iso (Scheme.ΓSpecIso (.of K)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [chartScalar]) (by simp [chartScalar]) (by simp) (by simp)

def rectTensor (hu : IsAffineOpen U) (hv : IsAffineOpen V) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra q V
    Γ(X, U) ⊗[K] Γ(Y, V) ≃+* Γ(pullback p q, rectangle p q U V) := by
  let _ := chartAlgebra p U
  let _ := chartAlgebra q V
  let d := CommRingCat.isPushout_tensorProduct K Γ(X, U) Γ(Y, V)
  exact (d.isoIsPushout _ _ (rect_pushout p q hu hv)).commRingCatIsoToRingEquiv

theorem rectTensor_tmul (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (a : Γ(X, U)) (b : Γ(Y, V)) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra q V
    rectTensor p q hu hv (a ⊗ₜ[K] b) = rectLeft p q U V a * rectRight p q U V b := by
  let _ := chartAlgebra p U
  let _ := chartAlgebra q V
  let d := CommRingCat.isPushout_tensorProduct K Γ(X, U) Γ(Y, V)
  have h₁ : rectTensor p q hu hv (a ⊗ₜ[K] 1) = rectLeft p q U V a :=
    congrArg (fun φ : Γ(X, U) ⟶ Γ(pullback p q, rectangle p q U V) => φ a)
      (d.inl_isoIsPushout_hom _ _ (rect_pushout p q hu hv))
  have h₂ : rectTensor p q hu hv ((1 : Γ(X,U)) ⊗ₜ[K] b) = rectRight p q U V b :=
    congrArg (fun φ : Γ(Y, V) ⟶ Γ(pullback p q, rectangle p q U V) => φ b)
      (d.inr_isoIsPushout_hom _ _ (rect_pushout p q hu hv))
  rw [show a ⊗ₜ[K] b = (a ⊗ₜ[K] (1 : Γ(Y,V))) * ((1 : Γ(X,U)) ⊗ₜ[K] b) by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one], map_mul, h₁, h₂]

end

end MerelFD.Polarization

end

-- Polarization.RectangleAxes
section

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))

private theorem appLE_same {S T : Scheme.{u}} {f g : S ⟶ T} (e : f = g)
    {V : T.Opens} {U : S.Opens} (a : U ≤ f ⁻¹ᵁ V) (b : U ≤ g ⁻¹ᵁ V) :
    f.appLE V U a = g.appLE V U b := by
  subst e
  rfl

theorem axis_identity {S T : Scheme.{u}} (s : S ⟶ T) (f : T ⟶ S) (h : s ≫ f = 𝟙 S)
    {U : S.Opens} {V : T.Opens} (hf : V ≤ f ⁻¹ᵁ U) (hs : U ≤ s ⁻¹ᵁ V) (a : Γ(S,U)) :
    s.appLE V U hs (f.appLE U V hf a) = a := by
  have he : f.appLE U V hf ≫ s.appLE V U hs = 𝟙 _ := by
    refine (Scheme.Hom.appLE_comp_appLE s f U V U hf hs).trans
      ((appLE_same h _ le_rfl).trans ?_)
    exact (𝟙 S : S ⟶ S).appLE_eq_app.trans (Scheme.Hom.id_app U)
  exact congrArg (fun φ : Γ(S,U) ⟶ Γ(S,U) => φ a) he

theorem axis_constant {T : Scheme.{u}} (s : X ⟶ T) (f : T ⟶ Y)
    (y : Spec (.of K) ⟶ Y) (hy : y ≫ q = 𝟙 _) (h : s ≫ f = p ≫ y)
    {U : X.Opens} {V : T.Opens} {W : Y.Opens} (hf : V ≤ f ⁻¹ᵁ W) (hs : U ≤ s ⁻¹ᵁ V)
    (hw : ∀ z, y z ∈ W) (a : Γ(Y,W)) :
    s.appLE V U hs (f.appLE W V hf a) = chartScalar p U (chartEval q y hy W hw a) := by
  have he : f.appLE W V hf ≫ s.appLE V U hs =
      (y.appLE W ⊤ (fun z _ => hw z) ≫ (Scheme.ΓSpecIso (.of K)).hom) ≫ chartScalar p U := by
    rw [chartScalar, Category.assoc, Iso.hom_inv_id_assoc]
    exact (Scheme.Hom.appLE_comp_appLE s f W V U hf hs).trans
      ((appLE_same h _ _).trans (Scheme.Hom.appLE_comp_appLE p y W ⊤ U
        (fun z _ => hw z) (by simp)).symm)
  exact congrArg (fun φ : Γ(Y,W) ⟶ Γ(X,U) => φ a) he

variable {U : X.Opens} {V : Y.Opens}

theorem rectTensor_row_axis (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (y : Spec (.of K) ⟶ Y) (hy : y ≫ q = 𝟙 _) (hy' : ∀ z, y z ∈ V)
    (i : X ⟶ pullback p q) (h₁ : i ≫ pullback.fst p q = 𝟙 X)
    (h₂ : i ≫ pullback.snd p q = p ≫ y) (hi : U ≤ i ⁻¹ᵁ rectangle p q U V) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra q V
    ∀ x : Γ(X,U) ⊗[K] Γ(Y,V), i.appLE _ U hi (rectTensor p q hU hV x) =
      TensorProduct.rid K _ ((chartEval q y hy V hy').toLinearMap.lTensor _ x) := by
  intro _ _ x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a b =>
    rw [rectTensor_tmul, map_mul, LinearMap.lTensor_tmul, rid_tmul, Algebra.smul_def,
      mul_comm]
    exact congrArg₂ (· * ·) (axis_constant p q i _ y hy h₂ _ hi hy' b)
      (axis_identity i _ h₁ _ hi a)

theorem rectTensor_col_axis (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (x : Spec (.of K) ⟶ X) (hx : x ≫ p = 𝟙 _) (hx' : ∀ z, x z ∈ U)
    (j : Y ⟶ pullback p q) (h₁ : j ≫ pullback.fst p q = q ≫ x)
    (h₂ : j ≫ pullback.snd p q = 𝟙 Y) (hj : V ≤ j ⁻¹ᵁ rectangle p q U V) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra q V
    ∀ z : Γ(X,U) ⊗[K] Γ(Y,V), j.appLE _ V hj (rectTensor p q hU hV z) =
      TensorProduct.lid K _ ((chartEval p x hx U hx').toLinearMap.rTensor _ z) := by
  intro _ _ z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a b =>
    rw [rectTensor_tmul, map_mul, LinearMap.rTensor_tmul, lid_tmul, Algebra.smul_def]
    exact congrArg₂ (· * ·) (axis_constant q p j _ x hx h₁ _ hj hx' a)
      (axis_identity j _ h₂ _ hj b)

end

end MerelFD.Polarization

end

-- Polarization.RectangleRestriction
section

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))

abbrev chartRes {T : Scheme.{u}} {U W : T.Opens} (h : W ≤ U) : Γ(T, U) ⟶ Γ(T, W) :=
  T.presheaf.map (homOfLE h).op

theorem chartRes_appLE {S T : Scheme.{u}} (f : S ⟶ T) {U W : T.Opens} {V D : S.Opens}
    (h : V ≤ f ⁻¹ᵁ U) (k : D ≤ f ⁻¹ᵁ W) (h₁ : W ≤ U) (h₂ : D ≤ V) (a : Γ(T,U)) :
    chartRes h₂ (f.appLE U V h a) = f.appLE W D k (chartRes h₁ a) := by
  have he : f.appLE U V h ≫ chartRes h₂ = chartRes h₁ ≫ f.appLE W D k := by
    rw [chartRes, chartRes, Scheme.Hom.appLE_map, Scheme.Hom.map_appLE]
  exact congrArg (fun φ : Γ(T,U) ⟶ Γ(S,D) => φ a) he

theorem chartRes_appLE_same {S T : Scheme.{u}} (f : S ⟶ T) {U : T.Opens} {V D : S.Opens}
    (h : V ≤ f ⁻¹ᵁ U) (k : D ≤ f ⁻¹ᵁ U) (h₂ : D ≤ V) (a : Γ(T,U)) :
    chartRes h₂ (f.appLE U V h a) = f.appLE U D k a :=
  congrArg (fun φ : Γ(T,U) ⟶ Γ(S,D) => φ a) (f.appLE_map h (homOfLE h₂).op)

variable {U U' : X.Opens} {V V' : Y.Opens}

theorem rectangle_mono (hu : U' ≤ U) (hv : V' ≤ V) :
    rectangle p q U' V' ≤ rectangle p q U V :=
  fun _ h => ⟨hu h.1, hv h.2⟩

theorem rectTensor_left (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hU' : IsAffineOpen U') (h : U' ≤ U) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra p U'
    let _ := chartAlgebra q V
    ∀ x : Γ(X,U) ⊗[K] Γ(Y,V),
      chartRes (rectangle_mono p q h le_rfl) (rectTensor p q hU hV x) =
        rectTensor p q hU' hV ((chartRestriction p h).toLinearMap.rTensor _ x) := by
  intro _ _ _ x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a b =>
    rw [LinearMap.rTensor_tmul, rectTensor_tmul, rectTensor_tmul, map_mul]
    exact congrArg₂ (· * ·) (chartRes_appLE _ _ _ h _ a) (chartRes_appLE_same _ _ _ _ b)

theorem rectTensor_right (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hV' : IsAffineOpen V') (h : V' ≤ V) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra q V
    let _ := chartAlgebra q V'
    ∀ x : Γ(X,U) ⊗[K] Γ(Y,V),
      chartRes (rectangle_mono p q le_rfl h) (rectTensor p q hU hV x) =
        rectTensor p q hU hV' ((chartRestriction q h).toLinearMap.lTensor _ x) := by
  intro _ _ _ x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul a b =>
    rw [LinearMap.lTensor_tmul, rectTensor_tmul, rectTensor_tmul, map_mul]
    exact congrArg₂ (· * ·) (chartRes_appLE_same _ _ _ _ a) (chartRes_appLE _ _ _ h _ b)

end

end MerelFD.Polarization

end

-- Polarization.RectangleValue
section

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))

variable {U U' : X.Opens} {V V' : Y.Opens}

def rectValue (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra q V
    (Γ(X,U) ⊗[K] Γ(Y,V)) → Coeff (pullback p q) := by
  intro _ _ z
  exact openCoeff (rectTensor p q hU hV z)

theorem rectValue_germ (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra q V
    ∀ z : Γ(X,U) ⊗[K] Γ(Y,V), ∀ w : (pullback p q : Scheme.{u}),
    ∀ hw : w ∈ rectangle p q U V, rectValue p q hU hV z w =
      (pullback p q : Scheme.{u}).presheaf.germ _ w hw (rectTensor p q hU hV z) :=
  fun _ _ hw => openCoeff_apply _ hw

theorem rectValue_ext (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra q V
    ∀ x y : Γ(X,U) ⊗[K] Γ(Y,V),
      (∀ w ∈ rectangle p q U V, rectValue p q hU hV x w = rectValue p q hU hV y w) → x = y := by
  intro _ _ x y he
  apply (rectTensor p q hU hV).injective
  apply TopCat.Presheaf.section_ext (pullback p q : Scheme.{u}).sheaf
  intro w hw
  exact (rectValue_germ p q hU hV x w hw).symm.trans ((he w hw).trans
    (rectValue_germ p q hU hV y w hw))

theorem rectValue_sub (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra q V
    ∀ x y : Γ(X,U) ⊗[K] Γ(Y,V), ∀ w ∈ rectangle p q U V,
      rectValue p q hU hV (x - y) w = rectValue p q hU hV x w - rectValue p q hU hV y w := by
  intro _ _ x y w hw
  rw [rectValue_germ _ _ _ _ _ _ hw, rectValue_germ _ _ _ _ x _ hw,
    rectValue_germ _ _ _ _ y _ hw, map_sub, map_sub]

theorem rectValue_left (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hU' : IsAffineOpen U') (h : U' ≤ U) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra p U'
    let _ := chartAlgebra q V
    ∀ x : Γ(X,U) ⊗[K] Γ(Y,V), ∀ w ∈ rectangle p q U' V,
      rectValue p q hU' hV ((chartRestriction p h).toLinearMap.rTensor _ x) w =
        rectValue p q hU hV x w := by
  intro _ _ _ x w hw
  let i := homOfLE (rectangle_mono p q h (le_refl V))
  rw [rectValue_germ _ _ _ _ _ _ hw, ← rectTensor_left,
    rectValue_germ _ _ _ _ _ _ (i.le hw)]
  exact (pullback p q : Scheme.{u}).presheaf.germ_res_apply i w hw _

theorem rectValue_right (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hV' : IsAffineOpen V') (h : V' ≤ V) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra q V
    let _ := chartAlgebra q V'
    ∀ x : Γ(X,U) ⊗[K] Γ(Y,V), ∀ w ∈ rectangle p q U V',
      rectValue p q hU hV' ((chartRestriction q h).toLinearMap.lTensor _ x) w =
        rectValue p q hU hV x w := by
  intro _ _ _ x w hw
  let i := homOfLE (rectangle_mono p q (le_refl U) h)
  rw [rectValue_germ _ _ _ _ _ _ hw, ← rectTensor_right,
    rectValue_germ _ _ _ _ _ _ (i.le hw)]
  exact (pullback p q : Scheme.{u}).presheaf.germ_res_apply i w hw _

end

end MerelFD.Polarization

end
