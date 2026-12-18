import Mathlib

noncomputable section

open scoped Classical
open Module MeasureTheory

namespace Conjectures.Erdos.P1101

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

abbrev Grid (E : Type) [AddCommGroup E] := Submodule ℤ E

def locallyFiniteGrid (L : Grid E) : Prop :=
  ∀ R : ℝ, Set.Finite {x : E | x ∈ L ∧ ‖x‖ ≤ R}

def realHull (L : Grid E) : Submodule ℝ E := Submodule.span ℝ (L : Set E)

def gridRank (L : Grid E) : ℕ := Module.finrank ℝ (realHull L)

abbrev GridBasis (L : Grid E) := Module.Basis (Fin (gridRank L)) ℤ L

def frameSq {r : ℕ} (x : Fin r → E) : ℝ := (Matrix.gram ℝ x).det

def covolSq (L : Grid E) : ℝ :=
  if h : Nonempty (GridBasis L) then
    frameSq (fun i => ((Classical.choice h) i : E)) else 0

def covol (L : Grid E) : ℝ := Real.sqrt (covolSq L)

def insideSat (L H : Grid E) : Grid E := L ⊓ (realHull H).restrictScalars ℤ

def isFullSlice (L H : Grid E) : Prop := insideSat L H = H

def gridIndex (H L : Grid E) : ℕ := H.toAddSubgroup.relIndex L.toAddSubgroup

def gridImage (T : E →ₗ[ℝ] F) (H : Grid E) : Grid F := H.map (T.restrictScalars ℤ)

def offHull (H : Grid E) : E →ₗ[ℝ] E :=
  LinearMap.id - (realHull H).starProjection.toLinearMap

def smallMap (T : E →ₗ[ℝ] F) (a : ℝ) : Prop := ∀ x, ‖T x‖ ≤ a * ‖x‖

variable {A B H L : Grid E}

theorem grid_down {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H L : Grid E} (hL : locallyFiniteGrid L) (hle : H ≤ L) :
    locallyFiniteGrid H :=
  fun radius => (hL radius).subset fun _ hx => ⟨hle hx.1, hx.2⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem grid_bot_finite : locallyFiniteGrid (⊥ : Grid E) := by
  intro radius
  exact (Set.finite_singleton (0 : E)).subset fun _ hx => hx.1

omit [FiniteDimensional ℝ E] in
theorem grid_le_hull (L : Grid E) : L ≤ (realHull L).restrictScalars ℤ :=
  fun _ hx => Submodule.subset_span hx

omit [FiniteDimensional ℝ E] in
theorem grid_hull_mono (hle : H ≤ L) : realHull H ≤ realHull L :=
  Submodule.span_mono hle

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem grid_discrete (hL : locallyFiniteGrid L) : DiscreteTopology L := by
  let bad := {x : E | x ∈ L ∧ ‖x‖ ≤ 1} \ {0}
  have closed : IsClosed bad := (hL 1).sdiff.isClosed
  refine discreteTopology_iff_isOpen_singleton_zero.mpr
    ⟨Metric.ball (0 : E) 1 ∩ badᶜ, Metric.isOpen_ball.inter closed.isOpen_compl, ?_⟩
  ext point
  rw [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball, dist_zero_right,
    Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hnorm, hnot⟩
    by_contra hne
    exact hnot ⟨⟨point.property, hnorm.le⟩, fun hz => hne (Subtype.ext hz)⟩
  · rintro rfl
    simp [bad]

private def gridOn (L : Grid E) (plane : Submodule ℝ E) : Grid plane :=
  L.comap (plane.restrictScalars ℤ).subtype

omit [FiniteDimensional ℝ E] in
private theorem on_discrete (hL : locallyFiniteGrid L) (plane : Submodule ℝ E) :
    DiscreteTopology (gridOn L plane) := by
  apply grid_discrete
  intro radius
  exact (hL radius).preimage (f := plane.subtype) plane.subtype_injective.injOn

omit [FiniteDimensional ℝ E] in
private theorem on_full (_hL : locallyFiniteGrid L) {plane : Submodule ℝ E}
    (heq : realHull L = plane) [DiscreteTopology (gridOn L plane)] :
    IsZLattice ℝ (gridOn L plane) := by
  subst plane
  exact ⟨Submodule.span_span_coe_preimage (s := (L : Set E))⟩

private def onEquiv (L : Grid E) : gridOn L (realHull L) ≃ₗ[ℤ] L :=
  Submodule.comapSubtypeEquivOfLe (grid_le_hull L)

theorem grid_basis (hL : locallyFiniteGrid L) : Nonempty (GridBasis L) := by
  let lattice := gridOn L (realHull L)
  let : DiscreteTopology lattice := on_discrete hL _
  let : IsZLattice ℝ lattice := on_full hL rfl
  let := ZLattice.module_finite ℝ lattice
  let := ZLattice.module_free ℝ lattice
  exact ⟨(finBasisOfFinrankEq ℤ lattice (ZLattice.rank ℝ lattice)).map (onEquiv L)⟩

omit [FiniteDimensional ℝ E] in
theorem grid_basis_span {ι : Type} (basis : Basis ι ℤ L) :
    Submodule.span ℝ (Set.range fun idx => (basis idx : E)) = realHull L := by
  change Submodule.span ℝ (Set.range (L.subtype ∘ basis)) = _
  rw [← Submodule.span_span_of_tower ℤ, Set.range_comp, ← Submodule.map_span,
    basis.span_eq, Submodule.map_top, Submodule.range_subtype]
  rfl

private theorem lattice_gram_sq [MeasurableSpace E] [BorelSpace E]
    [DiscreteTopology L] [IsZLattice ℝ L] {ι : Type} [Fintype ι] [DecidableEq ι]
    (basis : Basis ι ℤ L) :
    ZLattice.covolume L volume ^ 2 = (Matrix.gram ℝ fun idx => (basis idx : E)).det := by
  let ortho := (stdOrthonormalBasis ℝ E).reindex
    (Fintype.equivOfCardEq (show Fintype.card (Fin (finrank ℝ E)) = Fintype.card ι by
      rw [Fintype.card_fin, finrank_eq_card_basis (basis.ofZLatticeBasis ℝ L)]))
  have unitVol : volume.real (ZSpan.fundamentalDomain ortho.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped ortho.toBasis volume),
      OrthonormalBasis.coe_toBasis, measureReal_def, ortho.volume_parallelepiped, ENNReal.toReal_one]
  rw [ZLattice.covolume_eq_det_mul_measureReal L volume basis ortho.toBasis, unitVol,
    mul_one, sq_abs, Basis.det_apply, Matrix.gram_eq_conjTranspose_mul ortho,
    Matrix.det_mul, Matrix.det_conjTranspose, star_trivial, sq]
  have coords : ortho.toBasis.toMatrix (Subtype.val ∘ basis) =
      Matrix.of fun row col => ortho.repr (basis col) row := by
    ext row col
    exact ortho.coe_toBasis_repr_apply _ _
  rw [coords]

private theorem on_gram_sq {plane : Submodule ℝ E} [MeasurableSpace plane] [BorelSpace plane]
    (hL : locallyFiniteGrid L) (heq : realHull L = plane)
    {ι : Type} [Fintype ι] [DecidableEq ι] (basis : Basis ι ℤ L) :
    ZLattice.covolume (gridOn L plane) volume ^ 2 =
      (Matrix.gram ℝ fun idx => (basis idx : E)).det := by
  subst plane
  let := on_discrete hL (realHull L)
  let := on_full hL rfl
  rw [lattice_gram_sq (basis.map (onEquiv L).symm)]
  rfl

private theorem covolSq_eq_on {plane : Submodule ℝ E} [MeasurableSpace plane] [BorelSpace plane]
    (hL : locallyFiniteGrid L) (heq : realHull L = plane) :
    covolSq L = ZLattice.covolume (gridOn L plane) volume ^ 2 := by
  rw [covolSq, dite_eq_left (grid_basis hL), on_gram_sq hL heq (Classical.choice (grid_basis hL))]
  rfl

private theorem covol_eq_on {plane : Submodule ℝ E} [MeasurableSpace plane] [BorelSpace plane]
    (hL : locallyFiniteGrid L) (heq : realHull L = plane) :
    covol L = ZLattice.covolume (gridOn L plane) volume := by
  let := on_discrete hL plane
  let := on_full hL heq
  rw [covol, covolSq_eq_on hL heq, Real.sqrt_sq (ZLattice.covolume_pos _ volume).le]

theorem grid_gram (v : GridBasis L) (hL : locallyFiniteGrid L) :
    covolSq L = frameSq (fun i => (v i : E)) := by
  let : MeasurableSpace (realHull L) := borel _
  let : BorelSpace (realHull L) := ⟨rfl⟩
  exact (covolSq_eq_on hL rfl).trans (on_gram_sq hL rfl v)

theorem grid_covol_sq {ι : Type} [Fintype ι] [DecidableEq ι]
    (basis : Basis ι ℤ L) (hL : locallyFiniteGrid L) :
    covol L ^ 2 = (Matrix.gram ℝ fun idx => (basis idx : E)).det := by
  let : MeasurableSpace (realHull L) := borel _
  let : BorelSpace (realHull L) := ⟨rfl⟩
  rw [covol_eq_on hL rfl, on_gram_sq hL rfl basis]

theorem grid_pos (hL : locallyFiniteGrid L) : 0 < covol L := by
  let : MeasurableSpace (realHull L) := borel _
  let : BorelSpace (realHull L) := ⟨rfl⟩
  let := on_discrete hL (realHull L)
  let := on_full hL rfl
  rw [covol_eq_on hL rfl]
  exact ZLattice.covolume_pos _ volume

omit [FiniteDimensional ℝ E] in
theorem grid_hull_bot : realHull (⊥ : Grid E) = ⊥ := by
  simp [realHull]

theorem grid_empty : covol (⊥ : Grid E) = 1 := by
  obtain ⟨basis⟩ := grid_basis (grid_bot_finite (E := E))
  have hrank : gridRank (⊥ : Grid E) = 0 := by simp [gridRank, grid_hull_bot]
  let : IsEmpty (Fin (gridRank (⊥ : Grid E))) := by rw [hrank]; infer_instance
  rw [covol, grid_gram basis grid_bot_finite, frameSq, Matrix.det_isEmpty, Real.sqrt_one]

omit [FiniteDimensional ℝ E] in
private theorem grid_index_on (H L : Grid E) :
    gridIndex (gridOn H (realHull L)) (gridOn L (realHull L)) = gridIndex H L := by
  let incl := ((realHull L).restrictScalars ℤ).subtype
  change (H.toAddSubgroup.comap incl.toAddMonoidHom).relIndex (L.comap incl).toAddSubgroup = _
  rw [AddSubgroup.relIndex_comap]
  change H.toAddSubgroup.relIndex ((L.comap incl).map incl).toAddSubgroup = _
  unfold incl
  rw [Submodule.map_comap_subtype, inf_eq_right.mpr (grid_le_hull L)]
  rfl

theorem grid_index_mul (hL : locallyFiniteGrid L) (hle : H ≤ L) (heq : realHull H = realHull L) :
    0 < gridIndex H L ∧ covol H = (gridIndex H L : ℝ) * covol L := by
  have hH := grid_down hL hle
  let : MeasurableSpace (realHull L) := borel _
  let : BorelSpace (realHull L) := ⟨rfl⟩
  let := on_discrete hL (realHull L)
  let := on_discrete hH (realHull L)
  let := on_full hL rfl
  let := on_full hH heq
  have ratio : covol H / covol L = (gridIndex H L : ℝ) := by
    rw [covol_eq_on hH heq, covol_eq_on hL rfl, ← grid_index_on H L]
    exact ZLattice.covolume_div_covolume_eq_relIndex' _ _ (fun _ hx => hle hx)
  have hpos := div_pos (grid_pos hH) (grid_pos hL)
  rw [ratio] at hpos
  exact ⟨by exact_mod_cast hpos, (div_eq_iff (grid_pos hL).ne').mp ratio⟩

theorem grid_index_kill {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {H L : Grid E} (_hle : H ≤ L) (x : E) (hx : x ∈ L) :
    (gridIndex H L) • x ∈ H :=
  H.toAddSubgroup.nsmul_relIndex_mem (K := L.toAddSubgroup) hx

theorem grid_sat (hL : locallyFiniteGrid L) (hle : H ≤ L) :
    H ≤ insideSat L H ∧ realHull (insideSat L H) = realHull H ∧ covol (insideSat L H) ≤ covol H := by
  have lower : H ≤ insideSat L H := le_inf hle (grid_le_hull H)
  have hull : realHull (insideSat L H) = realHull H :=
    le_antisymm (Submodule.span_le.mpr fun _ hx => hx.2) (grid_hull_mono lower)
  have hsat : locallyFiniteGrid (insideSat L H) := grid_down hL inf_le_left
  obtain ⟨hpos, heq⟩ := grid_index_mul hsat lower hull.symm
  refine ⟨lower, hull, ?_⟩
  rw [heq]
  exact le_mul_of_one_le_left (grid_pos hsat).le (by exact_mod_cast hpos)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem grid_hull_image (T : E →ₗ[ℝ] F) (L : Grid E) :
    realHull (gridImage T L) = (realHull L).map T := by
  rw [realHull, realHull, Submodule.map_span, gridImage, Submodule.map_coe]
  rfl

theorem grid_off_apply (H : Grid E) (point : E) :
    offHull H point = point - (realHull H).starProjection point := rfl

theorem grid_off_eq_zero (H : Grid E) {point : E} :
    offHull H point = 0 ↔ point ∈ realHull H := by
  rw [grid_off_apply, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

theorem grid_off_ker (H : Grid E) : LinearMap.ker (offHull H) = realHull H := by
  ext point
  exact grid_off_eq_zero H

theorem grid_off_small (H : Grid E) : smallMap (offHull H) 1 := by
  intro point
  rw [one_mul, grid_off_apply, ← Submodule.starProjection_orthogonal_val]
  exact Submodule.norm_starProjection_apply_le _ _

theorem grid_off_orthogonal (H : Grid E) (point : E) {vec : E} (hv : vec ∈ realHull H) :
    inner ℝ vec (offHull H point) = 0 := by
  rw [real_inner_comm, grid_off_apply]
  exact Submodule.starProjection_inner_eq_zero _ _ hv

theorem grid_round (hH : locallyFiniteGrid H) :
    ∃ bound : ℝ, ∀ point ∈ realHull H, ∃ member ∈ H, ‖point - member‖ ≤ bound := by
  let lattice := gridOn H (realHull H)
  have : DiscreteTopology lattice := on_discrete hH _
  have : IsZLattice ℝ lattice := on_full hH rfl
  obtain ⟨basis⟩ := grid_basis hH
  let intBasis := basis.map (onEquiv H).symm
  let realBasis := intBasis.ofZLatticeBasis ℝ lattice
  refine ⟨∑ idx, ‖realBasis idx‖, ?_⟩
  intro point hp
  let vec : realHull H := ⟨point, hp⟩
  let member : realHull H := ZSpan.floor realBasis vec
  have hmem : member ∈ lattice := by
    rw [← intBasis.ofZLatticeBasis_span ℝ lattice]
    exact (ZSpan.floor realBasis vec).property
  exact ⟨member, hmem, ZSpan.norm_fract_le realBasis vec⟩

theorem grid_off_finite (hL : locallyFiniteGrid L) (hle : H ≤ L) :
    locallyFiniteGrid (gridImage (offHull H) L) := by
  obtain ⟨bound, hround⟩ := grid_round (grid_down hL hle)
  intro radius
  apply ((hL (radius + bound)).image (offHull H)).subset
  rintro _ ⟨⟨point, hp, rfl⟩, hnorm⟩
  change ‖offHull H point‖ ≤ radius at hnorm
  obtain ⟨member, hm, hdist⟩ := hround _ ((realHull H).starProjection_apply_mem point)
  refine ⟨point - member, ⟨L.sub_mem hp (hle hm), ?_⟩, ?_⟩
  · have decomp : point - member = offHull H point + ((realHull H).starProjection point - member) := by
      rw [grid_off_apply, sub_add_sub_cancel]
    rw [decomp]
    exact (norm_add_le _ _).trans (add_le_add hnorm hdist)
  · rw [map_sub, (grid_off_eq_zero H).mpr (grid_le_hull H hm), sub_zero]
    rfl

private theorem grid_shear_gram {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (base : Basis ι ℤ H) (extra : κ → E) :
    (Matrix.gram ℝ (Sum.elim (fun idx => (base idx : E)) extra)).det =
      (Matrix.gram ℝ (fun idx => (base idx : E))).det *
      (Matrix.gram ℝ fun idx => offHull H (extra idx)).det := by
  let left : ι → E := fun idx => base idx
  let proj := (realHull H).starProjection
  have span : Submodule.span ℝ (Set.range left) = realHull H := grid_basis_span base
  have coeffExists : ∀ col, ∃ coeff : ι → ℝ, ∑ row, coeff row • left row = proj (extra col) := by
    intro col
    rw [← Submodule.mem_span_range_iff_exists_fun, span]
    exact (realHull H).starProjection_apply_mem _
  choose coeff hcoeff using coeffExists
  let coord : Matrix ι κ ℝ := Matrix.of fun row col => coeff col row
  let upper : Matrix ι κ ℝ := Matrix.of fun row col => inner ℝ (left row) (extra col)
  let lower : Matrix κ ι ℝ := Matrix.of fun row col => inner ℝ (extra row) (left col)
  let shear := Matrix.fromBlocks (1 : Matrix ι ι ℝ) (-coord) 0 (1 : Matrix κ κ ℝ)
  have detShear : shear.det = 1 := by simp [shear]
  have blocks : Matrix.gram ℝ (Sum.elim left extra) =
      Matrix.fromBlocks (Matrix.gram ℝ left) upper lower (Matrix.gram ℝ extra) := by
    ext row col
    cases row <;> cases col <;> rfl
  have sumCoord (vec : E) (col : κ) :
      ∑ idx, inner ℝ vec (left idx) * coord idx col = inner ℝ vec (proj (extra col)) := by
    rw [← hcoeff col, inner_sum]
    exact Finset.sum_congr rfl fun idx _ => by rw [real_inner_smul_right, mul_comm]; rfl
  have zeroBlock : -(Matrix.gram ℝ left * coord) + upper = 0 := by
    ext row col
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.gram_apply, sumCoord,
      upper, Matrix.of_apply, Matrix.zero_apply]
    rw [add_comm, ← sub_eq_add_neg, ← inner_sub_right]
    exact grid_off_orthogonal H _ (grid_le_hull H (base row).property)
  have lastBlock : -(lower * coord) + Matrix.gram ℝ extra =
      Matrix.gram ℝ fun idx => offHull H (extra idx) := by
    ext row col
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, lower, Matrix.of_apply,
      Matrix.gram_apply, sumCoord]
    rw [add_comm, ← sub_eq_add_neg, ← inner_sub_right]
    change inner ℝ (extra row) (offHull H (extra col)) = _
    rw [grid_off_apply H (extra row), inner_sub_left,
      grid_off_orthogonal H _ ((realHull H).starProjection_apply_mem _), sub_zero]
  change (Matrix.gram ℝ (Sum.elim left extra)).det = _
  rw [← mul_one (Matrix.gram ℝ (Sum.elim left extra)).det, ← detShear, ← Matrix.det_mul, blocks]
  unfold shear
  rw [Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg,
    Matrix.mul_one, zeroBlock, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg,
    Matrix.mul_one, lastBlock, Matrix.det_fromBlocks_zero₁₂]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem grid_split_equiv (T : E →ₗ[ℝ] F) (hker : H = L ⊓ T.ker.restrictScalars ℤ)
    (target : GridBasis (gridImage T L)) :
    ∃ equiv : (H × gridImage T L) ≃ₗ[ℤ] L,
      (∀ point : H, (equiv (point, 0) : E) = point) ∧
      ∀ point : gridImage T L, T (equiv (0, point)) = point := by
  have sub : H ≤ L := hker.le.trans inf_le_left
  let image := gridImage T L
  let onto : L →ₗ[ℤ] image := ((T.restrictScalars ℤ).domRestrict L).codRestrict image
    (fun point => ⟨point, point.property, rfl⟩)
  have onto_surj : Function.Surjective onto := by
    rintro ⟨_, point, hp, rfl⟩
    exact ⟨⟨point, hp⟩, rfl⟩
  have : Module.Free ℤ image := Module.Free.of_basis target
  obtain ⟨lift, hlift⟩ := onto.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto_surj)
  have right (point : image) : T (lift point) = point :=
    congrArg Subtype.val (DFunLike.congr_fun hlift point)
  let combine := (Submodule.inclusion sub).coprod lift
  have combined (pair : H × image) : (combine pair : E) = (pair.1 : E) + (lift pair.2 : E) := rfl
  have bij : Function.Bijective combine := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      rintro ⟨first, second⟩ hzero
      have hz : (first : E) + (lift second : E) = 0 := congrArg Subtype.val hzero
      have hfirst : T first = 0 := (hker.le first.property).2
      have him := congrArg T hz
      rw [map_add, hfirst, zero_add, right, map_zero] at him
      have hs : second = 0 := Subtype.ext him
      subst second
      rw [map_zero, Submodule.coe_zero, add_zero] at hz
      exact Prod.ext (Subtype.ext hz) rfl
    · intro point
      let second := onto point
      have rem : (point : E) - (lift second : E) ∈ H := by
        rw [hker]
        refine ⟨L.sub_mem point.property (lift second).property, ?_⟩
        change T ((point : E) - (lift second : E)) = 0
        rw [map_sub, right, sub_eq_zero]
        rfl
      refine ⟨(⟨_, rem⟩, second), Subtype.ext ?_⟩
      rw [combined]
      exact sub_add_cancel _ _
  refine ⟨LinearEquiv.ofBijective combine bij, ?_, ?_⟩
  · intro point
    rw [LinearEquiv.ofBijective_apply, combined]
    simp
  · intro point
    rw [LinearEquiv.ofBijective_apply, combined]
    simpa using right point

omit [FiniteDimensional ℝ F] in
private theorem grid_split_gram (T : E →ₗ[ℝ] F) (hL : locallyFiniteGrid L)
    (hker : H = L ⊓ T.ker.restrictScalars ℤ) (target : GridBasis (gridImage T L)) :
    ∃ reps : Fin (gridRank (gridImage T L)) → E,
      (∀ idx, T (reps idx) = target idx) ∧
      covol L ^ 2 = covol H ^ 2 * (Matrix.gram ℝ fun idx => offHull H (reps idx)).det := by
  have hH := grid_down hL (hker.le.trans inf_le_left)
  obtain ⟨base⟩ := grid_basis hH
  obtain ⟨equiv, left, right⟩ := grid_split_equiv T hker target
  let reps := fun idx => (equiv (0, target idx) : E)
  let joint := (base.prod target).map equiv
  have hjoint : (fun idx => (joint idx : E)) = Sum.elim (fun idx => (base idx : E)) reps := by
    funext idx
    unfold joint
    rw [Basis.map_apply, Basis.prod_apply]
    cases idx with
    | inl row => exact left (base row)
    | inr col => rfl
  refine ⟨reps, fun idx => right (target idx), ?_⟩
  rw [grid_covol_sq joint hL, hjoint, grid_shear_gram, grid_covol_sq base hH]

theorem grid_drop (hL : locallyFiniteGrid L) (hle : H ≤ L) :
    locallyFiniteGrid (gridImage (offHull H) L) ∧
    covol L = covol (insideSat L H) * covol (gridImage (offHull H) L) := by
  have imageFinite := grid_off_finite hL hle
  have satFinite : locallyFiniteGrid (insideSat L H) := grid_down hL inf_le_left
  have same : offHull (insideSat L H) = offHull H :=
    congrArg (fun plane : Submodule ℝ E => LinearMap.id - plane.starProjection.toLinearMap)
      (grid_sat hL hle).2.1
  obtain ⟨target⟩ := grid_basis imageFinite
  have hker : insideSat L H = L ⊓ (offHull H).ker.restrictScalars ℤ := by
    rw [grid_off_ker]; rfl
  obtain ⟨reps, mapped, hsq⟩ := grid_split_gram (offHull H) hL hker target
  refine ⟨imageFinite, (sq_eq_sq₀ (grid_pos hL).le
    (mul_pos (grid_pos satFinite) (grid_pos imageFinite)).le).mp ?_⟩
  rw [hsq, same, funext mapped, mul_pow, grid_covol_sq target imageFinite]

theorem grid_singular_le (T : E →ₗ[ℝ] F) {a : ℝ} (hsmall : smallMap T a)
    {idx : ℕ} (hidx : idx < finrank ℝ E) : T.singularValues idx ≤ a := by
  obtain ⟨vec, hvec⟩ :=
    (T.hasEigenvalue_adjoint_comp_self_sq_singularValues hidx).exists_hasEigenvector
  have heq : LinearMap.adjoint T (T vec) = T.singularValues idx ^ 2 • vec := hvec.apply_eq_smul
  have hnorm : ‖T vec‖ = T.singularValues idx * ‖vec‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (T.singularValues_nonneg _) (norm_nonneg _))).mp
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left, heq,
      real_inner_smul_left, real_inner_self_eq_norm_sq, mul_pow]
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hvec.2)).mp (hnorm ▸ hsmall vec)

theorem grid_normDet_le (T : E →ₗ[ℝ] F) {a : ℝ} (hsmall : smallMap T a) :
    T.normDet ≤ a ^ finrank ℝ E := by
  rw [LinearMap.normDet_eq_prod_singularValues]
  calc
    _ ≤ ∏ _idx ∈ Finset.range (finrank ℝ E), a :=
      Finset.prod_le_prod₀ (fun idx _ => T.singularValues_nonneg idx)
        (fun _ hidx => grid_singular_le T hsmall (Finset.mem_range.mp hidx))
    _ = _ := by simp

omit [FiniteDimensional ℝ E] in
theorem grid_frame_bound (T : E →ₗ[ℝ] F) {a : ℝ} (hsmall : smallMap T a)
    {r : ℕ} (vectors : Fin r → E) :
    Real.sqrt (frameSq (T ∘ vectors)) ≤ a ^ r * Real.sqrt (frameSq vectors) := by
  let ortho := EuclideanSpace.basisFun (Fin r) ℝ
  let synth := ortho.toBasis.constr ℝ vectors
  have evalVec (idx : Fin r) : synth (ortho idx) = vectors idx :=
    ortho.toBasis.constr_basis ℝ vectors idx
  have src : Real.sqrt (frameSq vectors) = synth.normDet := by
    have hsq : synth.normDet ^ 2 = (Matrix.gram ℝ fun idx => synth (ortho idx)).det :=
      synth.normDet_sq_eq_det_gram ortho
    rw [funext evalVec] at hsq
    rw [frameSq, ← hsq, Real.sqrt_sq synth.normDet_nonneg]
  have dst : Real.sqrt (frameSq (T ∘ vectors)) = (T.comp synth).normDet := by
    have hsq : (T.comp synth).normDet ^ 2 =
        (Matrix.gram ℝ fun idx => T.comp synth (ortho idx)).det :=
      (T.comp synth).normDet_sq_eq_det_gram ortho
    simp only [LinearMap.comp_apply, evalVec] at hsq
    rw [frameSq, Function.comp_def, ← hsq, Real.sqrt_sq (T.comp synth).normDet_nonneg]
  rw [src, dst, LinearMap.normDet_comp]
  by_cases hz : synth.normDet = 0
  · simp [hz]
  have hinj : Function.Injective synth := LinearMap.ker_eq_bot.mp
    (by_contra fun hne => hz (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hne))
  have bound := grid_normDet_le (T.domRestrict synth.range) (a := a) (fun vec => hsmall vec)
  rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin] at bound
  exact mul_le_mul_of_nonneg_right bound synth.normDet_nonneg

omit [FiniteDimensional ℝ F] in
theorem grid_map_off_kernel (T : E →ₗ[ℝ] F) (L : Grid E) (point : E) :
    T (offHull (L ⊓ T.ker.restrictScalars ℤ) point) = T point := by
  let kernel := L ⊓ T.ker.restrictScalars ℤ
  have leKer : realHull kernel ≤ T.ker := Submodule.span_le.mpr fun _ hx => hx.2
  have hz : T ((realHull kernel).starProjection point) = 0 :=
    leKer ((realHull kernel).starProjection_apply_mem point)
  rw [grid_off_apply, map_sub, hz, sub_zero]

theorem grid_image_volume (T : E →ₗ[ℝ] F) {a : ℝ} (hL : locallyFiniteGrid L)
    (himage : locallyFiniteGrid (gridImage T L)) (hsmall : smallMap T a) :
    covol (gridImage T L) ≤ a ^ gridRank (gridImage T L) * covol L /
      covol (L ⊓ T.ker.restrictScalars ℤ) := by
  let kernel := L ⊓ T.ker.restrictScalars ℤ
  have hker : locallyFiniteGrid kernel := grid_down hL inf_le_left
  obtain ⟨target⟩ := grid_basis himage
  obtain ⟨reps, mapped, hsq⟩ := grid_split_gram T hL (H := kernel) rfl target
  let vectors := fun idx => offHull kernel (reps idx)
  have factored : covol L = covol kernel * Real.sqrt (frameSq vectors) := by
    rw [← Real.sqrt_sq (grid_pos hL).le, hsq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (grid_pos hker).le]
    rfl
  have eqTarget : T ∘ vectors = fun idx => (target idx : F) := by
    funext idx
    exact (grid_map_off_kernel T L (reps idx)).trans (mapped idx)
  have bound := grid_frame_bound T hsmall vectors
  rw [eqTarget, ← grid_gram target himage] at bound
  apply (le_div_iff₀ (grid_pos hker)).mpr
  rw [factored, mul_left_comm (a ^ _), mul_comm (covol kernel)]
  exact mul_le_mul_of_nonneg_right bound (grid_pos hker).le

theorem grid_hull_of_index_pos (hle : H ≤ L) (hpos : 0 < gridIndex H L) :
    realHull H = realHull L := by
  refine le_antisymm (grid_hull_mono hle) (Submodule.span_le.mpr ?_)
  intro point hp
  have hne : (gridIndex H L : ℝ) ≠ 0 := by positivity
  apply ((realHull H).smul_mem_iff hne).mp
  rw [Nat.cast_smul_eq_nsmul]
  exact grid_le_hull H (grid_index_kill hle point hp)

omit [FiniteDimensional ℝ E] in
private theorem grid_diamond_index (A B : Grid E) :
    gridIndex A (insideSat (A ⊔ B) A) = gridIndex (A ⊓ B) (insideSat B A) := by
  have join : insideSat (A ⊔ B) A = A ⊔ insideSat B A :=
    sup_inf_assoc_of_le B (grid_le_hull A)
  have meet : A ⊓ B = A ⊓ insideSat B A := by
    unfold insideSat
    rw [← inf_assoc, inf_eq_left.mpr (inf_le_left.trans (grid_le_hull A))]
  rw [join, meet, gridIndex, gridIndex, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_left]
  exact (AddSubgroup.inf_relIndex_right _ _).symm

theorem grid_off_sup (A B : Grid E) :
    gridImage (offHull A) (A ⊔ B) = gridImage (offHull A) B := by
  have hz : gridImage (offHull A) A = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    rintro _ ⟨point, hp, rfl⟩
    exact (grid_off_eq_zero A).mpr (grid_le_hull A hp)
  unfold gridImage at hz ⊢
  rw [Submodule.map_sup, hz, bot_sup_eq]

theorem grid_diamond (hL : locallyFiniteGrid L) (hA : A ≤ L) (hB : B ≤ L) :
    covol (A ⊔ B) * covol (A ⊓ B) ≤ covol A * covol B := by
  have hsum := grid_down hL (sup_le hA hB)
  have hsub := grid_down hL hB
  have hleft : A ≤ A ⊔ B := le_sup_left
  obtain ⟨imageFinite, product⟩ := grid_drop hsum hleft
  rw [grid_off_sup] at imageFinite product
  obtain ⟨leSat, hull, _⟩ := grid_sat hsum hleft
  have hs : locallyFiniteGrid (insideSat (A ⊔ B) A) := grid_down hsum inf_le_left
  obtain ⟨hpos, indexEq⟩ := grid_index_mul hs leSat hull.symm
  rw [grid_diamond_index] at hpos indexEq
  have hslice : locallyFiniteGrid (insideSat B A) := grid_down hsub inf_le_left
  have incl : A ⊓ B ≤ insideSat B A := le_inf inf_le_right (inf_le_left.trans (grid_le_hull A))
  have meetEq := (grid_index_mul hslice incl (grid_hull_of_index_pos incl hpos)).2
  have imageBound := grid_image_volume (offHull A) hsub imageFinite (grid_off_small A)
  rw [one_pow, one_mul, grid_off_ker] at imageBound
  have bound := (le_div_iff₀ (grid_pos hslice)).mp imageBound
  rw [product, meetEq]
  calc
    _ = covol A * (covol (gridImage (offHull A) B) * covol (insideSat B A)) := by
      rw [indexEq]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (grid_pos (grid_down hL hA)).le

private theorem grid_cube [MeasurableSpace E] [BorelSpace E] {radius : ℝ} (hr : 0 ≤ radius) :
    ∃ cube : Set E, MeasurableSet cube ∧ (volume cube).toReal = (2 * radius) ^ finrank ℝ E ∧
      ∀ point ∈ cube, ‖point‖ ≤ (finrank ℝ E : ℝ) * radius := by
  let ortho := stdOrthonormalBasis ℝ E
  let coords : E → Fin (finrank ℝ E) → ℝ := fun point => (ortho.repr point).ofLp
  let lower : Fin (finrank ℝ E) → ℝ := fun _ => -radius
  let upper : Fin (finrank ℝ E) → ℝ := fun _ => radius
  have preserve : MeasurePreserving coords volume volume :=
    (PiLp.volume_preserving_ofLp _).comp ortho.measurePreserving_repr
  have order : lower ≤ upper := fun _ => neg_le_self hr
  refine ⟨coords ⁻¹' Set.Icc lower upper, measurableSet_Icc.preimage preserve.measurable, ?_, ?_⟩
  · rw [preserve.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi_toReal order]
    simp [lower, upper, two_mul]
  · intro point hpoint
    change lower ≤ coords point ∧ coords point ≤ upper at hpoint
    calc
      ‖point‖ = ‖∑ idx, coords point idx • ortho idx‖ := congrArg norm (ortho.sum_repr point).symm
      _ ≤ ∑ idx, ‖coords point idx • ortho idx‖ := norm_sum_le _ _
      _ ≤ ∑ _idx : Fin (finrank ℝ E), radius := by
        apply Finset.sum_le_sum
        intro idx _
        rw [norm_smul, ortho.orthonormal.1 idx, mul_one, Real.norm_eq_abs]
        exact abs_le.mpr ⟨hpoint.1 idx, hpoint.2 idx⟩
      _ = _ := by simp

private theorem grid_lattice_short [MeasurableSpace E] [BorelSpace E]
    [DiscreteTopology L] [IsZLattice ℝ L] (hrank : 0 < finrank ℝ E) :
    ∃ point : L, point ≠ 0 ∧
      ‖(point : E)‖ ≤ 4 * (finrank ℝ E : ℝ) * max 1 (ZLattice.covolume L volume) := by
  let scale := max 1 (ZLattice.covolume L volume)
  have scaleOne : 1 ≤ scale := le_max_left _ _
  have scaleVol : ZLattice.covolume L volume ≤ scale := le_max_right _ _
  obtain ⟨cube, measurable, cubeVol, cubeNorm⟩ :=
    grid_cube (E := E) (radius := 2 * scale) (by linarith)
  let basis := Module.Free.chooseBasis ℤ L
  let domain := ZSpan.fundamentalDomain (basis.ofZLatticeBasis ℝ L)
  have fundamental : IsAddFundamentalDomain L domain volume :=
    ZLattice.isAddFundamentalDomain basis volume
  have finiteVol : volume domain ≠ ⊤ := (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne
  have larger : volume domain < volume cube := by
    have strict : (volume domain).toReal < (volume cube).toReal := by
      rw [cubeVol]
      change volume.real domain < _
      rw [← ZLattice.covolume_eq_measure_fundamentalDomain L volume fundamental]
      exact lt_of_lt_of_le (by linarith : ZLattice.covolume L volume < 2 * (2 * scale))
        (le_self_pow₀ (by linarith) hrank.ne')
    exact lt_of_not_ge fun hle => strict.not_ge (ENNReal.toReal_mono finiteVol hle)
  have : MeasurableVAdd L E := inferInstanceAs (MeasurableVAdd L.toAddSubgroup E)
  have : VAddInvariantMeasure L E volume :=
    inferInstanceAs (VAddInvariantMeasure L.toAddSubgroup E volume)
  obtain ⟨first, second, hne, overlap⟩ :=
    exists_pair_mem_lattice_not_disjoint_vadd fundamental measurable.nullMeasurableSet larger
  obtain ⟨_, ⟨left, hleft, rfl⟩, right, hright, heq⟩ := Set.not_disjoint_iff.mp overlap
  refine ⟨first - second, sub_ne_zero.mpr hne, ?_⟩
  change (second : E) + right = (first : E) + left at heq
  have difference : (first : E) - (second : E) = right - left := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm right]
    exact heq.symm
  rw [Submodule.coe_sub, difference]
  apply (norm_sub_le _ _).trans
  apply (add_le_add (cubeNorm _ hright) (cubeNorm _ hleft)).trans
  unfold scale
  exact le_of_eq (by ring)

theorem grid_short_vector (hL : locallyFiniteGrid L) (hrank : 0 < gridRank L) :
    ∃ w ∈ L, w ≠ 0 ∧ ‖w‖ ≤ 4 * (gridRank L : ℝ) * max 1 (covol L) := by
  let : MeasurableSpace (realHull L) := borel _
  have : BorelSpace (realHull L) := ⟨rfl⟩
  have := on_discrete hL (realHull L)
  have := on_full hL rfl
  obtain ⟨point, hne, bound⟩ := grid_lattice_short (L := gridOn L (realHull L)) hrank
  refine ⟨(point.val : E), point.property, fun hz => hne (Subtype.ext (Subtype.ext hz)), ?_⟩
  rw [covol_eq_on hL rfl]
  exact bound

theorem grid_rank_zero_iff : gridRank L = 0 ↔ L = ⊥ := by
  rw [gridRank, Submodule.finrank_eq_zero]
  constructor
  · intro heq
    refine (Submodule.eq_bot_iff _).mpr fun point hp => ?_
    have mem : point ∈ realHull L := grid_le_hull L hp
    rw [heq] at mem
    exact mem
  · rintro rfl
    exact grid_hull_bot

theorem grid_rank_mono (hle : H ≤ L) : gridRank H ≤ gridRank L :=
  Submodule.finrank_mono (grid_hull_mono hle)

omit [FiniteDimensional ℝ F] in
theorem grid_image_rank_le (T : E →ₗ[ℝ] F) (L : Grid E) : gridRank (gridImage T L) ≤ gridRank L := by
  rw [gridRank, grid_hull_image]
  exact Submodule.finrank_map_le T _

theorem grid_int_rank (hL : locallyFiniteGrid L) : finrank ℤ L = gridRank L := by
  obtain ⟨basis⟩ := grid_basis hL
  rw [finrank_eq_card_basis basis, Fintype.card_fin]

theorem grid_rank_split (T : E →ₗ[ℝ] F) (hL : locallyFiniteGrid L)
    (himage : locallyFiniteGrid (gridImage T L)) :
    gridRank (gridImage T L) + gridRank (L ⊓ T.ker.restrictScalars ℤ) = gridRank L := by
  let kernel := L ⊓ T.ker.restrictScalars ℤ
  obtain ⟨base⟩ := grid_basis (grid_down hL (show kernel ≤ L from inf_le_left))
  obtain ⟨target⟩ := grid_basis himage
  obtain ⟨equiv, _⟩ := grid_split_equiv T (H := kernel) rfl target
  rw [← grid_int_rank hL, finrank_eq_card_basis ((base.prod target).map equiv),
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm]

theorem grid_hull_kernel (T : E →ₗ[ℝ] F) (hL : locallyFiniteGrid L)
    (himage : locallyFiniteGrid (gridImage T L)) :
    realHull (L ⊓ T.ker.restrictScalars ℤ) = realHull L ⊓ T.ker := by
  have leHull := grid_hull_mono (show L ⊓ T.ker.restrictScalars ℤ ≤ L from inf_le_left)
  refine Submodule.eq_of_le_of_finrank_eq
    (le_inf leHull (Submodule.span_le.mpr fun _ hx => hx.2)) ?_
  have realRank := (T.domRestrict (realHull L)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq (realHull L), Submodule.map_comap_subtype] at realRank
  have gridRankEq := grid_rank_split T hL himage
  unfold gridRank at gridRankEq
  rw [grid_hull_image] at gridRankEq
  exact Nat.add_left_cancel (gridRankEq.trans realRank.symm)

theorem grid_rank_drop (hL : locallyFiniteGrid L) (hle : H ≤ L) :
    gridRank (gridImage (offHull H) L) + gridRank H = gridRank L := by
  have ranks := grid_rank_split (offHull H) hL (grid_off_finite hL hle)
  rw [grid_off_ker] at ranks
  have equal : gridRank (insideSat L H) = gridRank H := by
    rw [gridRank, (grid_sat hL hle).2.1, gridRank]
  exact (congrArg (gridRank (gridImage (offHull H) L) + ·) equal.symm).trans ranks

theorem grid_rank_drop_lt (hL : locallyFiniteGrid L) (hle : H ≤ L) (hne : H ≠ ⊥) :
    gridRank (gridImage (offHull H) L) < gridRank L := by
  have hpos := mt grid_rank_zero_iff.mp hne
  have ranks := grid_rank_drop hL hle
  omega

omit [FiniteDimensional ℝ E] in
theorem grid_hull_sup (A B : Grid E) : realHull (A ⊔ B) = realHull A ⊔ realHull B := by
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (sup_le (grid_hull_mono le_sup_left) (grid_hull_mono le_sup_right))
  intro point hp
  obtain ⟨left, hl, right, hr, rfl⟩ := Submodule.mem_sup.mp hp
  exact Submodule.mem_sup.mpr ⟨left, grid_le_hull A hl, right, grid_le_hull B hr, rfl⟩

theorem grid_hull_inf (hL : locallyFiniteGrid L) (hA : A ≤ L) (hB : B ≤ L) :
    realHull (A ⊓ B) = realHull A ⊓ realHull B := by
  have hsum := grid_down hL (sup_le hA hB)
  have hleft : A ≤ A ⊔ B := le_sup_left
  obtain ⟨leSat, hull, _⟩ := grid_sat hsum hleft
  have hs : locallyFiniteGrid (insideSat (A ⊔ B) A) := grid_down hsum inf_le_left
  have hpos := (grid_index_mul hs leSat hull.symm).1
  rw [grid_diamond_index] at hpos
  have incl : A ⊓ B ≤ insideSat B A := le_inf inf_le_right (inf_le_left.trans (grid_le_hull A))
  have imageFinite := grid_off_finite hsum hleft
  rw [grid_off_sup] at imageFinite
  have kernel := grid_hull_kernel (offHull A) (grid_down hL hB) imageFinite
  rw [grid_off_ker, inf_comm (realHull B)] at kernel
  exact (grid_hull_of_index_pos incl hpos).trans kernel

theorem grid_sat_full (hL : locallyFiniteGrid L) (hle : H ≤ L) : isFullSlice L (insideSat L H) := by
  unfold isFullSlice
  change L ⊓ (realHull (insideSat L H)).restrictScalars ℤ = insideSat L H
  rw [(grid_sat hL hle).2.1]
  rfl

theorem grid_sat_eq_iff (hL : locallyFiniteGrid L) (hle : H ≤ L) :
    covol (insideSat L H) = covol H ↔ isFullSlice L H := by
  constructor
  · intro heq
    obtain ⟨incl, hull, _⟩ := grid_sat hL hle
    have hs : locallyFiniteGrid (insideSat L H) := grid_down hL inf_le_left
    have indexEq := (grid_index_mul hs incl hull.symm).2
    have indexOne : (gridIndex H (insideSat L H) : ℝ) = 1 := by
      apply mul_right_cancel₀ (grid_pos hs).ne'
      rw [one_mul, ← indexEq, heq]
    have one : gridIndex H (insideSat L H) = 1 := by exact_mod_cast indexOne
    refine le_antisymm (fun point hp => ?_) incl
    simpa only [one, one_smul] using grid_index_kill incl point hp
  · intro full
    exact congrArg covol full

theorem grid_off_mem_hull_iff (hle : A ≤ H) (point : E) :
    offHull A point ∈ realHull (gridImage (offHull A) H) ↔ point ∈ realHull H := by
  rw [grid_hull_image]
  constructor
  · rintro ⟨rep, hrep, heq⟩
    have diff : point - rep ∈ realHull A := by
      rw [← grid_off_eq_zero, map_sub, heq, sub_self]
    exact (sub_add_cancel point rep) ▸ (realHull H).add_mem (grid_hull_mono hle diff) hrep
  · exact fun hp => ⟨point, hp, rfl⟩

theorem grid_off_full (hH : H ≤ L) (hA : A ≤ H) (full : isFullSlice L H) :
    isFullSlice (gridImage (offHull A) L) (gridImage (offHull A) H) := by
  have incl : gridImage (offHull A) H ≤ gridImage (offHull A) L := Submodule.map_mono hH
  refine le_antisymm ?_ (le_inf incl (grid_le_hull _))
  rintro _ ⟨⟨point, hp, rfl⟩, hspan⟩
  have hmem : point ∈ insideSat L H := ⟨hp, (grid_off_mem_hull_iff hA point).mp hspan⟩
  exact ⟨point, full.le hmem, rfl⟩

theorem grid_off_recover (hH : H ≤ L) (hA : A ≤ H) (full : isFullSlice L H) :
    L ⊓ (gridImage (offHull A) H).comap ((offHull A).restrictScalars ℤ) = H := by
  refine le_antisymm ?_ (le_inf hH (fun point hp => ⟨point, hp, rfl⟩))
  intro point hp
  have imageMem : offHull A point ∈ gridImage (offHull A) H := hp.2
  exact full.le ⟨hp.1, (grid_off_mem_hull_iff hA point).mp (grid_le_hull _ imageMem)⟩

theorem grid_off_pullback (hL : locallyFiniteGrid L) (hle : H ≤ L)
    {D : Grid E} (hD : D ≤ gridImage (offHull H) L) :
    let pre := L ⊓ D.comap ((offHull H).restrictScalars ℤ)
    H ≤ pre ∧ pre ≤ L ∧ gridImage (offHull H) pre = D ∧
      covol pre = covol (insideSat L H) * covol D := by
  let pre := L ⊓ D.comap ((offHull H).restrictScalars ℤ)
  have memZero (point : E) (hp : point ∈ realHull H) : offHull H point ∈ D := by
    rw [(grid_off_eq_zero H).mpr hp]
    exact D.zero_mem
  have lower : H ≤ pre := le_inf hle (fun point hp => memZero point (grid_le_hull H hp))
  have upper : pre ≤ L := inf_le_left
  have imageEq : gridImage (offHull H) pre = D := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨point, hp, rfl⟩
      exact hp.2
    · intro point hp
      obtain ⟨rep, hr, rfl⟩ := hD hp
      exact ⟨rep, ⟨hr, hp⟩, rfl⟩
  have satEq : insideSat pre H = insideSat L H := by
    exact le_antisymm (inf_le_inf_right _ upper)
      (fun point hp => ⟨⟨hp.1, memZero point hp.2⟩, hp.2⟩)
  have product := (grid_drop (grid_down hL upper) lower).2
  rw [satEq, imageEq] at product
  exact ⟨lower, upper, imageEq, product⟩

omit [FiniteDimensional ℝ E] in
theorem grid_line_rank {point : E} (hne : point ≠ 0) :
    gridRank (Submodule.span ℤ ({point} : Set E)) = 1 := by
  rw [gridRank, realHull, Submodule.span_span_of_tower, finrank_span_singleton hne]

theorem grid_line_covol (hL : locallyFiniteGrid L) {point : E} (hp : point ∈ L) (hne : point ≠ 0) :
    covol (Submodule.span ℤ ({point} : Set E)) = ‖point‖ := by
  let vectors := fun _idx : Unit => point
  have realIndep : LinearIndependent ℝ vectors := linearIndependent_unique_iff.mpr hne
  have indep : LinearIndependent ℤ vectors := realIndep.restrict_scalars' ℤ
  have rangeEq : Set.range vectors = {point} := Set.range_const
  have sub : Submodule.span ℤ (Set.range vectors) ≤ L := by
    rw [rangeEq, Submodule.span_singleton_le_iff_mem]
    exact hp
  have finiteLine := grid_down hL sub
  rw [← rangeEq, ← sq_eq_sq₀ (grid_pos finiteLine).le (norm_nonneg _),
    grid_covol_sq (Basis.span indep) finiteLine, Matrix.det_unique, Matrix.gram_apply,
    real_inner_self_eq_norm_sq, Basis.span_apply]

theorem grid_drop_inside_full (hL : locallyFiniteGrid L) (hH : H ≤ L) (hA : A ≤ H)
    (full : isFullSlice L H) :
    covol H = covol (insideSat L A) * covol (gridImage (offHull A) H) := by
  have same : insideSat H A = insideSat L A := by
    refine le_antisymm (inf_le_inf_right _ hH) ?_
    intro point hp
    exact ⟨full.le ⟨hp.1, grid_hull_mono hA hp.2⟩, hp.2⟩
  rw [← same]
  exact (grid_drop (grid_down hL hH) hA).2

theorem grid_short_le (hL : locallyFiniteGrid L) (hle : H ≤ L) (hne : H ≠ ⊥)
    {bound : ℝ} (hvol : covol H ≤ bound) :
    ∃ point ∈ H, point ≠ 0 ∧ ‖point‖ ≤ 4 * (gridRank L : ℝ) * max 1 bound := by
  have rankPos : 0 < gridRank H := Nat.pos_of_ne_zero (mt grid_rank_zero_iff.mp hne)
  obtain ⟨point, hp, hn, hnorm⟩ := grid_short_vector (grid_down hL hle) rankPos
  refine ⟨point, hp, hn, hnorm.trans ?_⟩
  have ranks := grid_rank_mono hle
  gcongr

end Conjectures.Erdos.P1101
