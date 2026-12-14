import Conjectures.Erdos.MerelFrobeniusDegree.S04
import Conjectures.Erdos.MerelFrobeniusDegree.S02
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Conjectures.Erdos.MerelFrobeniusDegree.S03
import Mathlib.AlgebraicGeometry.Noetherian

-- Seesaw.ChartFibre
section

/-! # Detection of compatible function tuples on a fibre -/

namespace MerelFD.Seesaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} {ι : Type*}
    (K : Type u) [Field K] [Algebra R K] (p : X ⟶ Spec (.of R))


theorem chart_tensor_res {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : V ≤ U) :
    let _ := chartAlgebra p U
    let _ := chartAlgebra p V
    ∀ z : K ⊗[R] Γ(X,U),
      (pullback p (Spec.map (CommRingCat.ofHom (algebraMap R K)))).presheaf.map (homOfLE (show (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ V ≤ (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U from
        fun _ hx => h hx)).op (chartTensor K p hU z) =
        chartTensor K p hV (extendMap K (chartRestriction p h) z) := by
  intro _ _ z
  have he : extendMap K (chartRestriction p h) z = (chartRestriction p h).toLinearMap.lTensor K z := by
    induction z using TensorProduct.inductionOn with
    | tmul _ _ => rfl
    | add a b ha hb => rw [map_add, map_add, ha, hb]
  rw [he]
  exact chartTensor_restrict K p hU hV h z

variable [IsProper p] [PreconnectedSpace (pullback p
    (Spec.map (CommRingCat.ofHom (algebraMap R K))) : Scheme.{u})]
    [IsReduced (pullback p (Spec.map (CommRingCat.ofHom (algebraMap R K))))]
    (s : Spec (.of R) ⟶ X) (hs : s ≫ p = 𝟙 _)
    (U : ι → X.Opens) (ha : ∀ i, IsAffineOpen (U i)) (hc : iSup U = ⊤)
    (i₀ : ι) (hu : ∀ x, s x ∈ U i₀)

include ha hc in
theorem chart_fibre_detects :
    let _ (i : ι) := chartAlgebra p (U i)
    let _ (i j : ι) := chartAlgebra p (U i ⊓ U j)
    ∀ a : ∀ i, K ⊗[R] Γ(X,U i),
      (∀ i j, extendMap K (chartRestriction p (show U i ⊓ U j ≤ U i from inf_le_left)) (a i) =
        extendMap K (chartRestriction p (show U i ⊓ U j ≤ U j from inf_le_right)) (a j)) →
      extendEval (chartEval p s hs (U i₀) hu) K (a i₀) = 0 → a = 0 := by
  intro _ _ a h h0
  let V : ι → (pullback p (Spec.map (CommRingCat.ofHom (algebraMap R K)))).Opens := fun i => (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U i
  let b : ∀ i, Γ(pullback p (Spec.map (CommRingCat.ofHom (algebraMap R K))), V i) := fun i => chartTensor K p (ha i) (a i)
  have hV : iSup V = ⊤ := by
    simp only [V, ← Scheme.Hom.preimage_iSup, hc, Scheme.Hom.preimage_top]
  have hb : ChartCompatible V b := by
    intro i j
    have hij := affine_overlap p _ _ (ha i) (ha j)
    exact (chart_tensor_res K p (ha i) hij inf_le_left (a i)).trans
      ((congrArg (chartTensor K p hij) (h i j)).trans
        (chart_tensor_res K p (ha j) hij inf_le_right (a j)).symm)
  have hz : (chartBaseSection K p s hs).app (V i₀) (b i₀) = 0 :=
    (chartEval_eq_zero_iff (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) (chartBaseSection K p s hs) (chartBaseSection_snd K p s hs)
      (V i₀) (chartBaseSection_mem K p s hs hu) _).mp
        ((chartEval_chartTensor K p s hs (ha i₀) hu (a i₀)).trans h0)
  have hb0 := chart_eq_zero_of_app_eq_zero (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) (chartBaseSection K p s hs) V hV i₀
    (chartBaseSection_mem K p s hs hu) b hb hz
  funext i
  let _ := chartAlgebra (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U i)
  apply (chartTensor K p (ha i)).injective
  exact (congrFun hb0 i).trans (map_zero _).symm

end MerelFD.Seesaw

end

-- Seesaw.Transitions
section

/-! Transition functions and their pullbacks to arbitrary schemes. -/

namespace MerelFD.Seesaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

variable {X Y : Scheme.{u}} {ι : Type*}

/-- A section on every pairwise overlap. -/
abbrev OverlapFunctions (U : ι → X.Opens) :=
  ∀ ij : ι × ι, Γ(X, U ij.1 ⊓ U ij.2)

/-- Triviality after pullback, expressed by invertible sections on the pulled-back charts. -/
def TrivialOn (U : ι → X.Opens) (t : OverlapFunctions U) (f : Y ⟶ X) : Prop :=
  ∃ b : ∀ i, Γ(Y,f ⁻¹ᵁ U i), IsUnit b ∧ ∀ i j,
    Y.presheaf.map (homOfLE (show f ⁻¹ᵁ (U i ⊓ U j) ≤ f ⁻¹ᵁ U i from
      fun _ h => h.1)).op (b i) =
    f.app (U i ⊓ U j) (t (i,j)) *
    Y.presheaf.map (homOfLE (show f ⁻¹ᵁ (U i ⊓ U j) ≤ f ⁻¹ᵁ U j from
      fun _ h => h.2)).op (b j)

variable {R : Type u} [CommRing R] (K : Type u) [Field K] [Algebra R K]
    (p : X ⟶ Spec (.of R)) [IsSeparated p] (U : ι → X.Opens)
    (ha : ∀ i, IsAffineOpen (U i)) (t : OverlapFunctions U)


include ha in
theorem chart_fibre_frame (ht : TrivialOn U t (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K))))) :
    let _ (i : ι) := chartAlgebra p (U i)
    let _ (i j : ι) := chartAlgebra p (U i ⊓ U j)
    ∃ a : ∀ i, K ⊗[R] Γ(X,U i), IsUnit a ∧ ∀ i j,
      extendMap K (chartRestriction p (show U i ⊓ U j ≤ U i from inf_le_left)) (a i) =
        (1 ⊗ₜ[R] t (i,j)) *
          extendMap K (chartRestriction p (show U i ⊓ U j ≤ U j from inf_le_right)) (a j) := by
  intro _ _
  let _ (i : ι) := chartAlgebra (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ U i)
  obtain ⟨b, hb, he⟩ := ht
  let a := fun i => (chartTensor K p (ha i)).symm (b i)
  refine ⟨a, Pi.isUnit_iff.mpr (fun i => (hb.apply i).map (chartTensor K p (ha i)).symm), ?_⟩
  intro i j
  let _ := chartAlgebra (pullback.snd p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ((pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap R K)))) ⁻¹ᵁ (U i ⊓ U j))
  have hij := affine_overlap p _ _ (ha i) (ha j)
  apply (chartTensor K p hij).injective
  rw [map_mul, chartTensor_one_tmul, ← chart_tensor_res K p (ha i) hij,
    ← chart_tensor_res K p (ha j) hij]
  simp only [a, AlgEquiv.apply_symm_apply]
  exact he i j

end MerelFD.Seesaw

end

-- Seesaw.AffineCoboundary
section

/-! # See-saw in chart coordinates over an integral affine base -/

namespace MerelFD.Seesaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

variable {X : Scheme.{u}} {ι : Type*}

/-- The given transition functions form the coboundary of a family of units. -/
def Coboundary (U : ι → X.Opens) (t : OverlapFunctions U) : Prop :=
  ∃ a : ∀ i, Γ(X,U i), IsUnit a ∧ ∀ i j,
    X.presheaf.map (homOfLE (show U i ⊓ U j ≤ U i from inf_le_left)).op (a i) =
      t (i,j) * X.presheaf.map (homOfLE (show U i ⊓ U j ≤ U j from inf_le_right)).op (a j)

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (p : X ⟶ Spec (.of R)) [IsProper p] [Flat p] [GeometricallyConnected p]
    [GeometricallyReduced p] (s : Spec (.of R) ⟶ X) (hs : s ≫ p = 𝟙 _)
    [Finite ι] (U : ι → X.Opens) (ha : ∀ i, IsAffineOpen (U i)) (hc : iSup U = ⊤)
    (i₀ : ι) (hu : ∀ x, s x ∈ U i₀)

include ha hc hs hu in
/-- It suffices that the fibres over all residue fields have trivializations.
No compatibility among those trivializations is required. -/
theorem affine_coboundary (t : OverlapFunctions U) (ht : IsUnit t)
    (hf : ∀ (K : Type u) [Field K] (q : Spec (.of K) ⟶ Spec (.of R)),
      TrivialOn U t (pullback.fst p q)) : Coboundary U t := by
  let _ (i : ι) := chartAlgebra p (U i)
  let _ (ij : ι × ι) := chartAlgebra p (U ij.1 ⊓ U ij.2)
  have (i : ι) : Module.Flat R Γ(X, U i) := chart_flat p _ (ha i)
  have (ij : ι × ι) : Module.Flat R Γ(X, U ij.1 ⊓ U ij.2) :=
    flat_overlaps p _ _ (ha _) (ha _)
  let l := fun ij : ι × ι => chartRestriction p
    (show U ij.1 ⊓ U ij.2 ≤ U ij.1 from inf_le_left)
  let r := fun ij : ι × ι => chartRestriction p
    (show U ij.1 ⊓ U ij.2 ≤ U ij.2 from inf_le_right)
  have h := indexed_seesaw (fun i => Γ(X, U i)) (fun ij : ι × ι => Γ(X,U ij.1 ⊓ U ij.2))
    Prod.fst Prod.snd l r i₀ (chartEval p s hs _ hu) t ht
  refine (h ?_ ?_).elim (fun a h' => ⟨a, h'.1, fun i j => h'.2.1 (i,j)⟩)
  · intro P hP a h₁ h₂
    let q := Spec.map (CommRingCat.ofHom (algebraMap R P.ResidueField))
    have : ConnectedSpace (pullback p q : Scheme.{u}) :=
      pullback_of_geometrically (GeometricallyConnected.geometrically_connectedSpace (f := p))
        P.ResidueField q
    have : IsReduced (pullback p q) :=
      pullback_of_geometrically (GeometricallyReduced.geometrically_isReduced (f := p))
        P.ResidueField q
    exact chart_fibre_detects P.ResidueField p s hs U ha hc i₀ hu a (fun i j => h₁ (i,j)) h₂
  · intro P hP
    obtain ⟨a, h₁, h₂⟩ := chart_fibre_frame P.ResidueField p U ha t (hf _ _)
    exact ⟨a, h₁, fun ij => h₂ ij.1 ij.2⟩

end MerelFD.Seesaw

end

-- Seesaw.FrameTransition
section

/-! # Comparing local frames with overlap functions -/

namespace MerelFD.Seesaw

open CategoryTheory AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}} {ι : Type*} {L : GermLine X}
    {a b : UnitField X} {x : X}

theorem frame_ratio (ha : FrameAt L a x) (hb : FrameAt L b x) :
    UnitRegularAt (a / b) x := by
  have h := unit_regular_div ha hb
  rwa [div_div_div_cancel_right] at h

theorem frame_of_ratio (hb : FrameAt L b x) (h : UnitRegularAt (a / b) x) :
    FrameAt L a x := by
  have h' := unit_regular_mul h hb
  rwa [div_mul_div_cancel] at h'

variable (U : ι → X.Opens) (e : ι → UnitField X)

/-- On overlaps the transition from coordinates j to coordinates i
is the ratio of the local frames in the opposite order. -/
def TransitionOf (t : OverlapFunctions U) : Prop :=
  ∀ i j (x : X) (hx : x ∈ U i ⊓ U j), X.presheaf.germ (U i ⊓ U j) x hx (t (i,j)) =
    ((e j x / e i x : (X.presheaf.stalk x)ˣ) : X.presheaf.stalk x)

theorem exists_transition (he : ∀ i x, x ∈ U i → FrameAt L (e i) x) :
    ∃ t : OverlapFunctions U, IsUnit t ∧ TransitionOf U e t := by
  choose z hz using fun i j => (unit_gluing (U i ⊓ U j) (e j / e i)
    (fun x hx => frame_ratio (he j x hx.2) (he i x hx.1))).exists
  exact ⟨fun ij => (z ij.1 ij.2).val, Pi.isUnit_iff.mpr (fun ij => (z ij.1 ij.2).isUnit), hz⟩

variable {t : OverlapFunctions U}

theorem trivialOn_of_frame (he : ∀ i x, x ∈ U i → FrameAt L (e i) x)
    (ht : TransitionOf U e t) (f : Y ⟶ X) (hf : Trivial (linePull f L)) :
    TrivialOn U t f := by
  obtain ⟨a, ha⟩ := hf
  choose z hz using fun i => (unit_gluing (f ⁻¹ᵁ U i) (a / unitPull f (e i))
    (fun y hy => frame_ratio (ha y) (frameAt_pull f (he i _ hy)))).exists
  refine ⟨fun i => (z i).val, Pi.isUnit_iff.mpr (fun i => (z i).isUnit), fun i j => ?_⟩
  apply TopCat.Presheaf.section_ext Y.sheaf (f ⁻¹ᵁ (U i ⊓ U j))
  intro y hy
  have h₁ := Y.presheaf.germ_res_apply
    (homOfLE (show f ⁻¹ᵁ (U i ⊓ U j) ≤ f ⁻¹ᵁ U i from fun _ h => h.1)) y hy (z i).val
  have h₂ := Y.presheaf.germ_res_apply
    (homOfLE (show f ⁻¹ᵁ (U i ⊓ U j) ≤ f ⁻¹ᵁ U j from fun _ h => h.2)) y hy (z j).val
  have h₃ : Y.presheaf.germ (f ⁻¹ᵁ (U i ⊓ U j)) y hy (f.app (U i ⊓ U j) (t (i,j))) =
      ((unitPull f (e j) y / unitPull f (e i) y : (Y.presheaf.stalk y)ˣ) : Y.presheaf.stalk y) := by
    rw [← f.germ_stalkMap_apply (U i ⊓ U j) y hy, ht i j (f y) hy]
    exact congrArg Units.val (map_div (Units.map (f.stalkMap y).hom.toMonoidHom) _ _)
  refine (h₁.trans (hz i y hy.1)).trans ?_
  refine Eq.trans ?_ ((map_mul (Y.presheaf.germ (f ⁻¹ᵁ (U i ⊓ U j)) y hy).hom _ _).trans
    (congrArg₂ (· * ·) h₃ (h₂.trans (hz j y hy.2)))).symm
  exact congrArg Units.val (show a y / unitPull f (e i) y =
    unitPull f (e j) y / unitPull f (e i) y * (a y / unitPull f (e j) y) from
      by rw [mul_comm, div_mul_div_cancel])

theorem trivial_of_coboundary (hc : iSup U = ⊤)
    (he : ∀ i x, x ∈ U i → FrameAt L (e i) x)
    (ht : TransitionOf U e t) (h : Coboundary U t) : Trivial L := by
  obtain ⟨a, ha, hag⟩ := h
  have hi (x : X) : ∃ i, x ∈ U i :=
    TopologicalSpace.Opens.mem_iSup.mp (show x ∈ iSup U from hc.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial))
  choose k hk using hi
  let b (i : ι) (x : X) (hx : x ∈ U i) :=
    Units.map (X.presheaf.germ (U i) x hx).hom.toMonoidHom (ha.apply i).unit
  have agree (i j : ι) (x : X) (hi : x ∈ U i) (hj : x ∈ U j) :
      b i x hi * e i x = b j x hj * e j x := by
    have hx : x ∈ U i ⊓ U j := ⟨hi,hj⟩
    let ρ := X.presheaf.germ (U i ⊓ U j) x hx
    have h₀ : b i x hi = (e j x / e i x) * b j x hj := by
      apply Units.ext
      exact (X.presheaf.germ_res_apply (TopologicalSpace.Opens.infLELeft _ _) x hx (a i)).symm.trans
        ((congrArg ρ (hag i j)).trans ((map_mul ρ.hom _ _).trans
          (congrArg₂ (· * ·) (ht i j x hx)
            (X.presheaf.germ_res_apply (TopologicalSpace.Opens.infLERight _ _) x hx (a j)))))
    rw [h₀, mul_comm _ (b j x hj), mul_assoc, div_mul_cancel]
  let c : UnitField X := fun x => b (k x) x (hk x) * e (k x) x
  refine ⟨c, fun x => frame_of_ratio (he (k x) x (hk x)) ?_⟩
  refine ⟨U (k x), hk x, (ha.apply (k x)).unit, fun y hy => ?_⟩
  refine congrArg Units.val (show b (k x) y hy = c y / e (k x) y from ?_)
  have heq : c y = b (k x) y hy * e (k x) y := (agree (k x) (k y) y hy (hk y)).symm
  rw [heq, mul_div_cancel_right]

end MerelFD.Seesaw

end

-- Seesaw.AffineSeesaw
section

/-! # Local see-saw with a distinguished affine chart -/

namespace MerelFD.Seesaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable {X Y : Scheme.{u}}

/-- Triviality after pullback to the fibre over every field-valued point,
including those with non-closed image. -/
def FibreTrivial (p : X ⟶ Y) (L : GermLine X) : Prop :=
  ∀ (K : Type u) [Field K] (q : Spec (.of K) ⟶ Y), Trivial (linePull (pullback.fst p q) L)

theorem fibre_trivial_pull (p : X ⟶ Y) (L : GermLine X) (h : FibreTrivial p L)
    {Z : Scheme.{u}} (j : Z ⟶ Y) :
    FibreTrivial (pullback.snd p j) (linePull (pullback.fst p j) L) := by
  intro K _ q
  let f := pullback.fst (pullback.snd p j) q
  let g := pullback.snd (pullback.snd p j) q
  have e : (f ≫ pullback.fst p j) ≫ p = g ≫ q ≫ j := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ j) (pullback.condition (f := pullback.snd p j) (g := q))
  let r := pullback.lift _ _ e
  have hr : r ≫ pullback.fst p (q ≫ j) = f ≫ pullback.fst p j := pullback.lift_fst _ _ _
  rw [← linePull_comp, ← hr, linePull_comp]
  exact trivial_pull r (h K (q ≫ j))

theorem affine_seesaw {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    (p : X ⟶ Spec (.of R)) [IsProper p] [Flat p] [GeometricallyConnected p]
    [GeometricallyReduced p] (s : Spec (.of R) ⟶ X) (hs : s ≫ p = 𝟙 _)
    (L : GermLine X) (hf : FibreTrivial p L)
    (V : X.Opens) (hV : IsAffineOpen V) (hsv : ∀ x, s x ∈ V)
    (b : UnitField X) (hb : ∀ x ∈ V, FrameAt L b x) : Trivial L := by
  have := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨ι, hι, U, e, ha, hc, he, i, hi⟩ := finite_frame_cover L V hV b hb
  obtain ⟨t, ht, h⟩ := exists_transition U e he
  refine trivial_of_coboundary U e hc he h (affine_coboundary p s hs U ha hc i
    (by rw [hi]; exact hsv) t ht ?_)
  intro K _ q
  exact trivialOn_of_frame U e he h _ (hf K q)

end MerelFD.Seesaw

end

-- Seesaw.LocalSeesaw
section

/-! # Relative local triviality
A finite collection of local frames can be chosen anew on every base
chart. The section need not lie in a single affine open globally. -/

namespace MerelFD.Seesaw

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u

variable {X Y V : Scheme.{u}} (p : X ⟶ Y) (s : Y ⟶ X) (hs : s ≫ p = 𝟙 _)

noncomputable def sectionLift (j : V ⟶ Y) : V ⟶ pullback p j :=
  pullback.lift (j ≫ s) (𝟙 V) (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])

theorem sectionLift_fst (j : V ⟶ Y) :
    sectionLift p s hs j ≫ pullback.fst p j = j ≫ s :=
  pullback.lift_fst _ _ _

theorem sectionLift_snd (j : V ⟶ Y) :
    sectionLift p s hs j ≫ pullback.snd p j = 𝟙 _ :=
  pullback.lift_snd _ _ _

include hs in
theorem local_seesaw [Y.IsSeparated] [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsProper p] [Flat p] [GeometricallyConnected p] [GeometricallyReduced p]
    (L : GermLine X) (hf : FibreTrivial p L) (y : Y) :
    ∃ (V : Y.Opens) (hV : IsAffineOpen V), y ∈ V ∧
      Trivial (linePull (pullback.fst p hV.fromSpec) L) := by
  obtain ⟨V, hV, hy, _, U, _, hU, hU', e, he⟩ := exists_adapted_base p s L y
  let j := hV.fromSpec
  have : Nonempty V := ⟨⟨y, hy⟩⟩
  have : IsNoetherianRing Γ(Y, V) :=
    IsLocallyNoetherian.component_noetherian (X := Y) ⟨V, hV⟩
  refine ⟨V, hV, hy, affine_seesaw (pullback.snd p j) (sectionLift p s hs j)
    (sectionLift_snd p s hs j) _ (fibre_trivial_pull p L hf j) _ hU' ?_
    (unitPull (pullback.fst p j) e) (fun x hx => frameAt_pull _ (he _ hx))⟩
  intro z
  change (sectionLift p s hs j ≫ pullback.fst p j) z ∈ U
  rw [sectionLift_fst]
  exact hU (show j z ∈ V from (show j z ∈ (V : Set Y) by
    rw [← hV.range_fromSpec]
    exact ⟨z, rfl⟩))

end MerelFD.Seesaw

end
