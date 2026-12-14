import Conjectures.Erdos.MerelFrobeniusDegree.B11
import Conjectures.Erdos.MerelFrobeniusDegree.B10
import Conjectures.Erdos.MerelFrobeniusDegree.B09
import Conjectures.Erdos.MerelFrobeniusDegree.S04
import Conjectures.Erdos.MerelFrobeniusDegree.B08

-- Polarization.RectangleGerm
section

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))

variable {U : X.Opens} {V : Y.Opens}

theorem exists_rectValue (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (a : Coeff (pullback p q)) (ha : ∀ w ∈ rectangle p q U V, SectionAt 1 a w) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra q V
    ∃ z : Γ(X,U) ⊗[K] Γ(Y,V), ∀ w ∈ rectangle p q U V, rectValue p q hU hV z w = a w := by
  intro _ _
  obtain ⟨f, hf⟩ := regular_equation ha
  obtain ⟨z, rfl⟩ := (rectTensor p q hU hV).surjective f
  exact ⟨z, fun w hw => (rectValue_germ p q hU hV z w hw).trans (hf w hw)⟩

theorem rectValue_regular (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra q V
    ∀ z : Γ(X,U) ⊗[K] Γ(Y,V), ∀ w ∈ rectangle p q U V, SectionAt 1 (rectValue p q hU hV z) w :=
  fun _ _ h => openCoeff_sectionAt _ h

private theorem germ_appLE' {T S : Scheme.{u}} (f : T ⟶ S) {W : S.Opens} {Z : T.Opens}
    (h : Z ≤ f ⁻¹ᵁ W) (r : Γ(S,W)) (w : T) (hw : w ∈ Z) :
    T.presheaf.germ Z w hw (f.appLE W Z h r) =
      f.stalkMap w (S.presheaf.germ W (f w) (h hw) r) :=
  (T.presheaf.germ_res_apply (homOfLE h) w hw (f.app W r)).trans
    (f.germ_stalkMap_apply W w (h hw) r).symm

theorem rectValue_row_axis (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (y : Spec (.of K) ⟶ Y) (hy : y ≫ q = 𝟙 _) (hy' : ∀ z, y z ∈ V)
    (i : X ⟶ pullback p q) (h₁ : i ≫ pullback.fst p q = 𝟙 X)
    (h₂ : i ≫ pullback.snd p q = p ≫ y) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra q V
    ∀ r : Γ(X,U) ⊗[K] Γ(Y,V), ∀ x : X, ∀ hx : x ∈ U,
      X.presheaf.germ U x hx
        (TensorProduct.rid K _ ((chartEval q y hy V hy').toLinearMap.lTensor _ r)) =
          coeffPull i (rectValue p q hU hV r) x := by
  intro _ _ r x hx
  have hi : U ≤ i ⁻¹ᵁ rectangle p q U V := by
    intro w hw
    change (i ≫ pullback.fst p q) w ∈ U ∧ (i ≫ pullback.snd p q) w ∈ V
    rw [h₁, h₂]
    exact ⟨hw, hy' (p w)⟩
  rw [← rectTensor_row_axis p q hU hV y hy hy' i h₁ h₂ hi, germ_appLE',
    coeffPull_apply, rectValue_germ _ _ _ _ _ _ (hi hx)]

theorem rectValue_col_axis (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (x : Spec (.of K) ⟶ X) (hx : x ≫ p = 𝟙 _) (hx' : ∀ z, x z ∈ U)
    (j : Y ⟶ pullback p q) (h₁ : j ≫ pullback.fst p q = q ≫ x)
    (h₂ : j ≫ pullback.snd p q = 𝟙 Y) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra q V
    ∀ r : Γ(X,U) ⊗[K] Γ(Y,V), ∀ y : Y, ∀ hy : y ∈ V,
      Y.presheaf.germ V y hy
        (TensorProduct.lid K _ ((chartEval p x hx U hx').toLinearMap.rTensor _ r)) =
          coeffPull j (rectValue p q hU hV r) y := by
  intro _ _ r y hy
  have hj : V ≤ j ⁻¹ᵁ rectangle p q U V := by
    intro w hw
    change (j ≫ pullback.fst p q) w ∈ U ∧ (j ≫ pullback.snd p q) w ∈ V
    rw [h₁, h₂]
    exact ⟨hx' (q w), hw⟩
  rw [← rectTensor_col_axis p q hU hV x hx hx' j h₁ h₂ hj, germ_appLE',
    coeffPull_apply, rectValue_germ _ _ _ _ _ _ (hj hy)]

end

end MerelFD.Polarization

end

-- Polarization.RowDiff
section

namespace MerelFD.Polarization

open TensorProduct LinearMap

universe u
variable {K : Type u} [Field K] {ι κ : Type u}
    {A : ι → Type u} {E : ι × ι → Type u} {B : κ → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    [∀ p, AddCommGroup (E p)] [∀ p, Module K (E p)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module K (B j)]

variable (l : ∀ p : ι × ι, A p.1 →ₗ[K] E p) (r : ∀ p : ι × ι, A p.2 →ₗ[K] E p)

/-- Difference of the restrictions of two chart functions. -/
noncomputable def rowDiff : (∀ i, A i) →ₗ[K] (∀ p, E p) :=
  LinearMap.pi fun p => (l p).comp (proj p.1) - (r p).comp (proj p.2)

theorem rowDiff_apply (v : ∀ i, A i) (p : ι × ι) :
    rowDiff l r v p = l p (v p.1) - r p (v p.2) := rfl

theorem cell_rowDiff (x : (∀ i, A i) ⊗[K] (∀ j, B j)) (p : ι × ι) (j : κ) :
    cell ((rowDiff l r).rTensor _ x) p j =
      (l p).rTensor _ (cell x p.1 j) - (r p).rTensor _ (cell x p.2 j) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y => rw [rTensor_tmul, cell_tmul, rowDiff_apply, sub_tmul, cell_tmul, cell_tmul,
      rTensor_tmul, rTensor_tmul]
  | add x y hx hy =>
    unfold cell at *
    simp only [map_add, hx, hy]
    exact (add_sub_add_comm ..).symm

theorem cell_colDiff (x : (∀ j, B j) ⊗[K] (∀ i, A i)) (j : κ) (p : ι × ι) :
    cell ((rowDiff l r).lTensor _ x) j p =
      (l p).lTensor _ (cell x j p.1) - (r p).lTensor _ (cell x j p.2) := by
  induction x using TensorProduct.inductionOn with
  | tmul x y => rw [lTensor_tmul, cell_tmul, rowDiff_apply, tmul_sub, cell_tmul, cell_tmul,
      lTensor_tmul, lTensor_tmul]
  | add x y hx hy =>
    unfold cell at *
    simp only [map_add, hx, hy]
    exact (add_sub_add_comm ..).symm

end MerelFD.Polarization

end

-- Polarization.ChartDifference
section

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] {X : Scheme.{u}}
  (p : X ⟶ Spec (.of K))

variable {ι : Type u} (U : ι → X.Opens)

abbrev pairedOpen (z : ι × ι) : X.Opens := U z.1 ⊓ U z.2

abbrev changeLeft :
    let _ (i : ι) := chartAlgebra p (U i)
    let _ (z : ι × ι) := chartAlgebra p (pairedOpen U z)
    ∀ z : ι × ι, Γ(X,U z.1) →ₗ[K] Γ(X,pairedOpen U z) := by
  intro _ _ z
  exact (chartRestriction p (show pairedOpen U z ≤ U z.1 from inf_le_left)).toLinearMap

abbrev changeRight :
    let _ (i : ι) := chartAlgebra p (U i)
    let _ (z : ι × ι) := chartAlgebra p (pairedOpen U z)
    ∀ z : ι × ι, Γ(X,U z.2) →ₗ[K] Γ(X,pairedOpen U z) := by
  intro _ _ z
  exact (chartRestriction p (show pairedOpen U z ≤ U z.2 from inf_le_right)).toLinearMap

abbrev chartDiff :
    let _ (i : ι) := chartAlgebra p (U i)
    let _ (z : ι × ι) := chartAlgebra p (pairedOpen U z)
    (∀ i, Γ(X,U i)) →ₗ[K] (∀ z, Γ(X,pairedOpen U z)) := by
  intro _ _
  exact rowDiff (A := fun i => Γ(X,U i)) (E := fun z => Γ(X,pairedOpen U z))
    (changeLeft p U) (changeRight p U)

theorem chartDiff_germ (m : ∀ j, Γ(X,U j)) (z : ι × ι) (w : X) (hw : w ∈ pairedOpen U z) :
    X.presheaf.germ (pairedOpen U z) w hw (chartDiff p U m z) =
      X.presheaf.germ (U z.1) w hw.1 (m z.1) - X.presheaf.germ (U z.2) w hw.2 (m z.2) := by
  let i := homOfLE (show pairedOpen U z ≤ U z.1 from inf_le_left)
  let j := homOfLE (show pairedOpen U z ≤ U z.2 from inf_le_right)
  exact (map_sub (X.presheaf.germ (pairedOpen U z) w hw).hom
    (X.presheaf.map i.op (m z.1)) (X.presheaf.map j.op (m z.2))).trans
    (congrArg₂ (· - ·) (X.presheaf.germ_res_apply i w hw _) (X.presheaf.germ_res_apply j w hw _))

variable (x : Spec (.of K) ⟶ X) (hx : x ≫ p = 𝟙 _) (i : ι) (hi : ∀ z, x z ∈ U i)

theorem chartDiff_point [PreconnectedSpace X] [IsReduced X] [IsProper p] (hU : iSup U = ⊤)
    (m : ∀ j, Γ(X,U j)) (hm : chartDiff p U m = 0) (hs : chartEval p x hx (U i) hi (m i) = 0) :
    m = 0 := by
  apply chart_eq_zero_of_app_eq_zero p x U hU i hi m _
    ((chartEval_eq_zero_iff p x hx (U i) hi _).mp hs)
  exact fun j k => sub_eq_zero.mp (congrFun hm (j,k))

theorem chartDiff_constant (c : K) :
    ∃ m, chartDiff p U m = 0 ∧ chartEval p x hx (U i) hi (m i) = c := by
  let _ (j : ι) := chartAlgebra p (U j)
  let _ (z : ι × ι) := chartAlgebra p (pairedOpen U z)
  refine ⟨fun j => algebraMap K Γ(X,U j) c, ?_, (chartEval p x hx (U i) hi).commutes c⟩
  funext z
  exact sub_eq_zero.mpr (((chartRestriction p
    (show pairedOpen U z ≤ U z.1 from inf_le_left)).commutes c).trans
      ((chartRestriction p (show pairedOpen U z ≤ U z.2 from inf_le_right)).commutes c).symm)

end

end MerelFD.Polarization

end

-- Polarization.GridCriterion
section

/-!
# Solving the two addition equations on a finite cover by rectangles

Only the ordinary equalizer and the two evaluations need to be supplied
by the geometry. The mixed equation comes from commuting two transitions.
-/

namespace MerelFD.Polarization

open TensorProduct LinearMap

universe u
variable {K : Type u} [Field K] {ι κ : Type u} [Finite ι] [Finite κ]
    {A : ι → Type u} {E : ι × ι → Type u} {B : κ → Type u} {F : κ × κ → Type u}
    [∀ i, AddCommGroup (A i)] [∀ i, Module K (A i)]
    [∀ p, AddCommGroup (E p)] [∀ p, Module K (E p)]
    [∀ j, AddCommGroup (B j)] [∀ j, Module K (B j)]
    [∀ q, AddCommGroup (F q)] [∀ q, Module K (F q)]

theorem grid_criterion
    (l : ∀ p : ι × ι, A p.1 →ₗ[K] E p) (r : ∀ p : ι × ι, A p.2 →ₗ[K] E p)
    (s : ∀ q : κ × κ, B q.1 →ₗ[K] F q) (t : ∀ q : κ × κ, B q.2 →ₗ[K] F q)
    (i₀ : ι) (j₀ : κ) (a : A i₀ →ₗ[K] K) (b : B j₀ →ₗ[K] K)
    (hd : ∀ m, rowDiff l r m = 0 → a (m i₀) = 0 → m = 0)
    (ha : ∀ x : K, ∃ m, rowDiff l r m = 0 ∧ a (m i₀) = x)
    (he : ∀ m, rowDiff s t m = 0 → b (m j₀) = 0 → m = 0)
    (hb : ∀ x : K, ∃ m, rowDiff s t m = 0 ∧ b (m j₀) = x)
    (H : ∀ p j, E p ⊗[K] B j) (V : ∀ i q, A i ⊗[K] F q)
    (hm : ∀ p q, (s q).lTensor _ (H p q.1) - (t q).lTensor _ (H p q.2) =
      (l p).rTensor _ (V p.1 q) - (r p).rTensor _ (V p.2 q))
    (hh : ∃ u, ∀ p, TensorProduct.rid K _ (b.lTensor _ (H p j₀)) = rowDiff l r u p)
    (hv : ∃ v, ∀ q, TensorProduct.lid K _ (a.rTensor _ (V i₀ q)) = rowDiff s t v q) :
    ∃ W : ∀ i j, A i ⊗[K] B j,
      (∀ p j, (l p).rTensor _ (W p.1 j) - (r p).rTensor _ (W p.2 j) = H p j) ∧
      (∀ i q, (s q).lTensor _ (W i q.1) - (t q).lTensor _ (W i q.2) = V i q) := by
  obtain ⟨X, rfl⟩ := (cell_bijective (K := K) (A := E) (B := B)).2 H
  obtain ⟨Y, rfl⟩ := (cell_bijective (K := K) (A := A) (B := F)).2 V
  have h := split_grid (rowDiff l r) (rowDiff s t) (a.comp (proj i₀)) (b.comp (proj j₀))
    hd ha he hb X Y
  obtain ⟨u, hu⟩ := hh
  obtain ⟨v, hv'⟩ := hv
  obtain ⟨w, hw, hw'⟩ := h (cell_ext fun p q => by
      rw [cell_colDiff, cell_rowDiff, hm])
    ⟨u ⊗ₜ[K] 1, (TensorProduct.rid K _).injective (by
      rw [rTensor_tmul, rid_tmul, one_smul]
      exact funext fun p => (row_axis X p j₀ b).trans (hu p))⟩
    ⟨1 ⊗ₜ[K] v, (TensorProduct.lid K _).injective (by
      rw [lTensor_tmul, lid_tmul, one_smul]
      exact funext fun q => (col_axis Y i₀ q a).trans (hv' q))⟩
  refine ⟨cell w, fun p j => ?_, fun i q => ?_⟩
  · rw [← cell_rowDiff, hw]
  · rw [← cell_colDiff, hw']

end MerelFD.Polarization

end

-- Polarization.RectangleAxisBoundary
section

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))

variable {ι : Type u}

theorem difference_row_boundary (U : ι → X.Opens)
    (hU : ∀ z, IsAffineOpen (pairedOpen U z)) {V : Y.Opens} (hV : IsAffineOpen V)
    (y : Spec (.of K) ⟶ Y) (hy : y ≫ q = 𝟙 _) (hy' : ∀ z, y z ∈ V)
    (i : X ⟶ pullback p q) (h₁ : i ≫ pullback.fst p q = 𝟙 X)
    (h₂ : i ≫ pullback.snd p q = p ≫ y)
    (a : ι → Coeff (pullback p q)) (c : Coeff X)
    (hc : ∀ j, ∀ w ∈ U j, SectionAt 1 (coeffPull i (a j) - c) w) :
    let _ (z : ι × ι) := chartAlgebra p (pairedOpen U z)
    let _ := chartAlgebra q V
    ∀ H : ∀ z, Γ(X,pairedOpen U z) ⊗[K] Γ(Y,V),
      (∀ z, ∀ w ∈ rectangle p q (pairedOpen U z) V,
        rectValue p q (hU z) hV (H z) w = a z.1 w - a z.2 w) →
      ∃ u, ∀ z, TensorProduct.rid K _ ((chartEval q y hy V hy').toLinearMap.lTensor _ (H z)) =
        chartDiff p U u z := by
  intro _ _ H hH
  choose u hu using fun j => regular_equation (hc j)
  refine ⟨u, fun z => ?_⟩
  apply TopCat.Presheaf.section_ext X.sheaf
  intro w hw
  have hi : i w ∈ rectangle p q (pairedOpen U z) V := by
    change (i ≫ pullback.fst p q) w ∈ pairedOpen U z ∧ (i ≫ pullback.snd p q) w ∈ V
    rw [h₁, h₂]
    exact ⟨hw, hy' (p w)⟩
  refine (rectValue_row_axis p q (hU z) hV y hy hy' i h₁ h₂ (H z) w hw).trans ?_
  refine Eq.trans ?_ (chartDiff_germ p U u z w hw).symm
  rw [hu _ _ hw.1, hu _ _ hw.2, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_right,
    coeffPull_apply, coeffPull_apply, coeffPull_apply, hH _ _ hi, map_sub]

theorem difference_col_boundary (U : ι → Y.Opens)
    (hU : ∀ z, IsAffineOpen (pairedOpen U z)) {V : X.Opens} (hV : IsAffineOpen V)
    (y : Spec (.of K) ⟶ X) (hy : y ≫ p = 𝟙 _) (hy' : ∀ z, y z ∈ V)
    (i : Y ⟶ pullback p q) (h₁ : i ≫ pullback.fst p q = q ≫ y)
    (h₂ : i ≫ pullback.snd p q = 𝟙 Y)
    (a : ι → Coeff (pullback p q)) (c : Coeff Y)
    (hc : ∀ j, ∀ w ∈ U j, SectionAt 1 (coeffPull i (a j) - c) w) :
    let _ (z : ι × ι) := chartAlgebra q (pairedOpen U z)
    let _ := chartAlgebra p V
    ∀ H : ∀ z, Γ(X,V) ⊗[K] Γ(Y,pairedOpen U z),
      (∀ z, ∀ w ∈ rectangle p q V (pairedOpen U z),
        rectValue p q hV (hU z) (H z) w = a z.1 w - a z.2 w) →
      ∃ u, ∀ z, TensorProduct.lid K _ ((chartEval p y hy V hy').toLinearMap.rTensor _ (H z)) =
        chartDiff q U u z := by
  intro _ _ H hH
  choose u hu using fun j => regular_equation (hc j)
  refine ⟨u, fun z => ?_⟩
  apply TopCat.Presheaf.section_ext Y.sheaf
  intro w hw
  have hi : i w ∈ rectangle p q V (pairedOpen U z) := by
    change (i ≫ pullback.fst p q) w ∈ V ∧ (i ≫ pullback.snd p q) w ∈ pairedOpen U z
    rw [h₁, h₂]
    exact ⟨hy' (q w), hw⟩
  refine (rectValue_col_axis p q hV (hU z) y hy hy' i h₁ h₂ (H z) w hw).trans ?_
  refine Eq.trans ?_ (chartDiff_germ q U u z w hw).symm
  rw [hu _ _ hw.1, hu _ _ hw.2, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_right,
    coeffPull_apply, coeffPull_apply, coeffPull_apply, hH _ _ hi, map_sub]

end

end MerelFD.Polarization

end

-- Polarization.RectangleGlue
section

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))

variable {ι κ : Type u} (U : ι → X.Opens) (V : κ → Y.Opens)
    (a b : ι → κ → Coeff (pullback p q))

theorem glue_rectangles (hU : iSup U = ⊤) (hV : iSup V = ⊤)
    (hb : ∀ i j, ∀ w ∈ rectangle p q (U i) (V j), SectionAt 1 (b i j) w)
    (hr : ∀ z j, ∀ w ∈ rectangle p q (pairedOpen U z) (V j),
      b z.1 j w - b z.2 j w = a z.1 j w - a z.2 j w)
    (hc : ∀ i z, ∀ w ∈ rectangle p q (U i) (pairedOpen V z),
      b i z.1 w - b i z.2 w = a i z.1 w - a i z.2 w) :
    ∃ d : Coeff (pullback p q), ∀ i j, ∀ w ∈ rectangle p q (U i) (V j),
      SectionAt 1 (a i j - d) w := by
  have cov (w : (pullback p q : Scheme.{u})) : ∃ i j, w ∈ rectangle p q (U i) (V j) := by
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show pullback.fst p q w ∈ iSup U by rw [hU]; trivial)
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.mp
      (show pullback.snd p q w ∈ iSup V by rw [hV]; trivial)
    exact ⟨i, j, hi, hj⟩
  choose f g hw using cov
  let d : Coeff (pullback p q) := fun w => a (f w) (g w) w - b (f w) (g w) w
  refine ⟨d, fun i j w h => sectionAt_congr (hb i j w h) h ?_⟩
  intro z hz
  have t := hr (i,f z) j z ⟨⟨hz.1,(hw z).1⟩,hz.2⟩
  have u := hc (f z) (j,g z) z ⟨(hw z).1,hz.2,(hw z).2⟩
  have h' := congrArg₂ (· + ·) t u
  dsimp only at h'
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at h'
  rw [Pi.sub_apply]
  dsimp only [d]
  rw [sub_sub_eq_add_sub, ← sub_add_eq_add_sub]
  exact sub_eq_iff_eq_add.mp h'


end

end MerelFD.Polarization

end

-- Polarization.RectangleMixed
section

namespace MerelFD.Polarization

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct MerelFD.Seesaw

universe u
noncomputable section

variable {K : Type u} [Field K] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of K)) (q : Y ⟶ Spec (.of K))

variable {ι κ : Type u} (U : ι → X.Opens) (V : κ → Y.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hV : ∀ j, IsAffineOpen (V j))

theorem mixed_rectangle (hE : ∀ z, IsAffineOpen (pairedOpen U z))
    (hF : ∀ t, IsAffineOpen (pairedOpen V t)) (a : ι → κ → Coeff (pullback p q)) :
    let _ (i : ι) := chartAlgebra p (U i)
    let _ (j : κ) := chartAlgebra q (V j)
    let _ (z : ι × ι) := chartAlgebra p (pairedOpen U z)
    let _ (t : κ × κ) := chartAlgebra q (pairedOpen V t)
    ∀ (H : ∀ z j, Γ(X,pairedOpen U z) ⊗[K] Γ(Y,V j))
      (T : ∀ i t, Γ(X,U i) ⊗[K] Γ(Y,pairedOpen V t)),
      (∀ z j, ∀ w ∈ rectangle p q (pairedOpen U z) (V j),
        rectValue p q (hE z) (hV j) (H z j) w = a z.1 j w - a z.2 j w) →
      (∀ i t, ∀ w ∈ rectangle p q (U i) (pairedOpen V t),
        rectValue p q (hU i) (hF t) (T i t) w = a i t.1 w - a i t.2 w) →
      ∀ z t, (changeLeft q V t).lTensor _ (H z t.1) - (changeRight q V t).lTensor _ (H z t.2) =
        (changeLeft p U z).rTensor _ (T z.1 t) - (changeRight p U z).rTensor _ (T z.2 t) := by
  intro _ _ _ _ H T hH hT z t
  apply rectValue_ext p q (hE z) (hF t)
  intro w hw
  rw [rectValue_sub _ _ _ _ _ _ _ hw, rectValue_sub _ _ _ _ _ _ _ hw]
  have h₁ := rectValue_right p q (hE z) (hV t.1) (hF t)
    (show pairedOpen V t ≤ V t.1 from inf_le_left) (H z t.1) w hw
  have h₂ := rectValue_right p q (hE z) (hV t.2) (hF t)
    (show pairedOpen V t ≤ V t.2 from inf_le_right) (H z t.2) w hw
  have h₃ := rectValue_left p q (hU z.1) (hF t) (hE z)
    (show pairedOpen U z ≤ U z.1 from inf_le_left) (T z.1 t) w hw
  have h₄ := rectValue_left p q (hU z.2) (hF t) (hE z)
    (show pairedOpen U z ≤ U z.2 from inf_le_right) (T z.2 t) w hw
  refine (congrArg₂ (· - ·) h₁ h₂).trans (Eq.trans ?_ (congrArg₂ (· - ·) h₃ h₄).symm)
  rw [hH _ _ w ⟨hw.1,hw.2.1⟩, hH _ _ w ⟨hw.1,hw.2.2⟩,
    hT _ _ w ⟨hw.1.1,hw.2⟩, hT _ _ w ⟨hw.1.2,hw.2⟩, sub_sub_sub_comm]

end

end MerelFD.Polarization

end
