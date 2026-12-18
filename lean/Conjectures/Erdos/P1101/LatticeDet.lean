import Mathlib
import Conjectures.Erdos.P1101.GridVolumes

noncomputable section

open scoped Classical
open Module

namespace Conjectures.Erdos.P1101

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F]

def d_min (L : Grid E) : ℝ := sInf {v : ℝ | ∃ H ≤ L, covol H = v}

def isStable (L : Grid E) : Prop := d_min L = 1

def isBottomSlice (L H : Grid E) : Prop :=
  H ≤ L ∧ covol H = d_min L ∧ ∀ A ≤ L, covol A = d_min L → A ≤ H

def bottomSlice (L : Grid E) : Grid E :=
  if h : ∃ H, isBottomSlice L H then Classical.choose h else ⊥

def cleanMap (L : Grid E) : E →ₗ[ℝ] E := offHull (bottomSlice L)

def cleanGrid (L : Grid E) : Grid E := gridImage (cleanMap L) L

def throughCost (L : Grid E) (f : E) (B : ℝ) : Prop :=
  ∀ H ≤ L, f ∈ realHull H → B ≤ covol H

def addFraction (L : Grid E) (f : E) (b : ℕ) : Grid E :=
  L ⊔ Submodule.span ℤ ({(b : ℝ)⁻¹ • f} : Set E)

variable {A B H J L : Grid E} {D : Grid F} {f : E} {b : ℕ} {z : ℤ} {R : ℝ}

private def boundedSlices (L : Grid E) (bound : ℝ) : Set (Grid E) :=
  {H | H ≤ L ∧ isFullSlice L H ∧ covol H ≤ bound}

private theorem slices_through_finite (hL : locallyFiniteGrid L) (bound : ℝ)
    (hsmall : (boundedSlices (gridImage (offHull A) L) (bound / covol (insideSat L A))).Finite) :
    {H ∈ boundedSlices L bound | A ≤ H}.Finite := by
  let lift := fun sub : Grid E => L ⊓ sub.comap ((offHull A).restrictScalars ℤ)
  have hpos := grid_pos (grid_down hL (show insideSat L A ≤ L from inf_le_left))
  apply (hsmall.image lift).subset
  rintro sub ⟨⟨hsub, full, hbound⟩, hle⟩
  refine ⟨gridImage (offHull A) sub,
    ⟨Submodule.map_mono hsub, grid_off_full hsub hle full, ?_⟩, grid_off_recover hsub hle full⟩
  rw [le_div_iff₀ hpos, mul_comm, ← grid_drop_inside_full hL hsub hle full]
  exact hbound

private theorem boundedSlices_finite (rank : ℕ) :
    ∀ {L : Grid E}, locallyFiniteGrid L → gridRank L ≤ rank →
      ∀ bound : ℝ, (boundedSlices L bound).Finite := by
  induction rank with
  | zero =>
    intro ambient hgrid hrank bound
    have hz : ambient = ⊥ := grid_rank_zero_iff.mp (Nat.eq_zero_of_le_zero hrank)
    exact (Set.finite_singleton (⊥ : Grid E)).subset fun _ hsub =>
      le_bot_iff.mp (hsub.1.trans hz.le)
  | succ rank ih =>
    intro ambient hgrid hrank bound
    let radius := 4 * (gridRank ambient : ℝ) * max 1 bound
    let points := {point : E | point ∈ ambient ∧ ‖point‖ ≤ radius ∧ point ≠ 0}
    let line := fun point : E => Submodule.span ℤ ({point} : Set E)
    let through := fun point => {sub ∈ boundedSlices ambient bound | line point ≤ sub}
    have pointsFinite : points.Finite := (hgrid radius).subset fun _ hp => ⟨hp.1, hp.2.1⟩
    have eachFinite (point : E) (hp : point ∈ points) : (through point).Finite := by
      have hle : line point ≤ ambient := (Submodule.span_singleton_le_iff_mem _ _).mpr hp.1
      have hne : line point ≠ ⊥ := mt Submodule.span_singleton_eq_bot.mp hp.2.2
      have drop := grid_rank_drop_lt hgrid hle hne
      exact slices_through_finite hgrid bound
        (ih (grid_off_finite hgrid hle) (by omega) _)
    apply ((pointsFinite.biUnion eachFinite).insert (⊥ : Grid E)).subset
    intro sub hsub
    by_cases hz : sub = ⊥
    · exact Or.inl hz
    obtain ⟨point, hp, hne, hnorm⟩ := grid_short_le hgrid hsub.1 hz hsub.2.2
    exact Set.mem_insert_of_mem _ (Set.mem_biUnion ⟨hsub.1 hp, hnorm, hne⟩
      (show sub ∈ through point from ⟨hsub, (Submodule.span_singleton_le_iff_mem _ _).mpr hp⟩))

theorem grid_full_finite (hL : locallyFiniteGrid L) (bound : ℝ) :
    Set.Finite {H : Grid E | H ≤ L ∧ isFullSlice L H ∧ covol H ≤ bound} :=
  boundedSlices_finite (gridRank L) hL le_rfl bound

theorem grid_min_le (hL : locallyFiniteGrid L) (hle : H ≤ L) : d_min L ≤ covol H := by
  apply csInf_le _ (show covol H ∈ {value : ℝ | ∃ sub ≤ L, covol sub = value} from ⟨H, hle, rfl⟩)
  refine ⟨0, ?_⟩
  rintro _ ⟨sub, hsub, rfl⟩
  exact (grid_pos (grid_down hL hsub)).le

theorem grid_min_attained (hL : locallyFiniteGrid L) : ∃ H ≤ L, covol H = d_min L := by
  have finiteSet := boundedSlices_finite (gridRank L) hL le_rfl 1
  have emptyMem : (⊥ : Grid E) ∈ boundedSlices L 1 := by
    refine ⟨bot_le, ?_, grid_empty.le⟩
    simp [isFullSlice, insideSat, grid_hull_bot]
  obtain ⟨chosen, hc, least⟩ := finiteSet.toFinset.exists_min_image covol
    ⟨⊥, finiteSet.mem_toFinset.mpr emptyMem⟩
  have hcand := finiteSet.mem_toFinset.mp hc
  refine ⟨chosen, hcand.1, Eq.symm ?_⟩
  unfold d_min
  apply IsLeast.csInf_eq
  refine ⟨⟨chosen, hcand.1, rfl⟩, ?_⟩
  rintro _ ⟨sub, hsub, rfl⟩
  rcases le_total 1 (covol sub) with hlarge | hsmall
  · exact hcand.2.2.trans hlarge
  have bound := (grid_sat hL hsub).2.2
  exact (least (insideSat L sub) (finiteSet.mem_toFinset.mpr
    ⟨inf_le_left, grid_sat_full hL hsub, bound.trans hsmall⟩)).trans bound

theorem grid_min_bounds (hL : locallyFiniteGrid L) : 0 < d_min L ∧ d_min L ≤ 1 := by
  obtain ⟨sub, hsub, heq⟩ := grid_min_attained hL
  exact ⟨heq ▸ grid_pos (grid_down hL hsub), (grid_min_le hL bot_le).trans grid_empty.le⟩

theorem grid_min_full (hL : locallyFiniteGrid L) (hle : H ≤ L) (heq : covol H = d_min L) :
    isFullSlice L H := by
  apply (grid_sat_eq_iff hL hle).mp
  refine le_antisymm (grid_sat hL hle).2.2 ?_
  rw [heq]
  exact grid_min_le hL inf_le_left

theorem grid_min_join (hL : locallyFiniteGrid L) (hle : H ≤ L) (hA : A ≤ H) (hB : B ≤ L)
    (ha : covol A = d_min H) (hb : covol B = d_min L) : covol (A ⊔ B) = d_min L := by
  have hsum := sup_le (hA.trans hle) hB
  have meet := grid_min_le (grid_down hL hle) (show A ⊓ B ≤ H from inf_le_left.trans hA)
  refine le_antisymm ?_ (grid_min_le hL hsum)
  apply (mul_le_mul_iff_left₀ (grid_min_bounds (grid_down hL hle)).1).mp
  calc
    _ ≤ covol (A ⊔ B) * covol (A ⊓ B) :=
      mul_le_mul_of_nonneg_left meet (grid_pos (grid_down hL hsum)).le
    _ ≤ covol A * covol B := grid_diamond hL (hA.trans hle) hB
    _ = _ := by rw [ha, hb, mul_comm]

private theorem bottom_exists (hL : locallyFiniteGrid L) : ∃ H, isBottomSlice L H := by
  let minima := {sub : Grid E | sub ≤ L ∧ covol sub = d_min L}
  have finiteSet : minima.Finite := by
    apply (grid_full_finite hL 1).subset
    rintro sub ⟨hsub, heq⟩
    exact ⟨hsub, grid_min_full hL hsub heq, heq.le.trans (grid_min_bounds hL).2⟩
  obtain ⟨chosen, hchosen, maximal⟩ := finiteSet.exists_maximal (grid_min_attained hL)
  refine ⟨chosen, hchosen.1, hchosen.2, ?_⟩
  intro sub hsub heq
  have hj : chosen ⊔ sub ∈ minima :=
    ⟨sup_le hchosen.1 hsub, grid_min_join hL le_rfl hchosen.1 hsub hchosen.2 heq⟩
  exact le_sup_right.trans (maximal hj le_sup_left)

theorem grid_min (hL : locallyFiniteGrid L) : isBottomSlice L (bottomSlice L) := by
  rw [bottomSlice, dite_eq_left (bottom_exists hL)]
  exact Classical.choose_spec (bottom_exists hL)

theorem grid_bottom_full (hL : locallyFiniteGrid L) : isFullSlice L (bottomSlice L) :=
  grid_min_full hL (grid_min hL).1 (grid_min hL).2.1

theorem grid_stable_iff (hL : locallyFiniteGrid L) :
    isStable L ↔ ∀ H ≤ L, 1 ≤ covol H := by
  constructor
  · intro stable sub hsub
    exact stable.ge.trans (grid_min_le hL hsub)
  · intro lower
    have bottom := grid_min hL
    exact le_antisymm (grid_min_bounds hL).2 ((lower _ bottom.1).trans bottom.2.1.le)

theorem grid_bottom_mono (hL : locallyFiniteGrid L) (hle : H ≤ L) :
    bottomSlice H ≤ bottomSlice L := by
  have small := grid_min (grid_down hL hle)
  have big := grid_min hL
  have joint := grid_min_join hL hle small.1 big.1 small.2.1 big.2.1
  exact le_sup_left.trans (big.2.2 _ (sup_le (small.1.trans hle) big.1) joint)

theorem grid_clean_small (L : Grid E) : smallMap (cleanMap L) 1 := grid_off_small _

theorem grid_clean_zero_iff (L : Grid E) {point : E} :
    cleanMap L point = 0 ↔ point ∈ realHull (bottomSlice L) :=
  grid_off_eq_zero _

theorem grid_clean_finite (hL : locallyFiniteGrid L) : locallyFiniteGrid (cleanGrid L) :=
  grid_off_finite hL (grid_min hL).1

theorem grid_clean_volume (hL : locallyFiniteGrid L) :
    covol L = d_min L * covol (cleanGrid L) := by
  have factored := (grid_drop hL (grid_min hL).1).2
  rw [show insideSat L (bottomSlice L) = bottomSlice L from grid_bottom_full hL,
    (grid_min hL).2.1] at factored
  exact factored

theorem grid_clean_lift (hL : locallyFiniteGrid L) (hA : A ≤ cleanGrid L) :
    ∃ sub ≤ L, bottomSlice L ≤ sub ∧ gridImage (cleanMap L) sub = A ∧
      covol sub = d_min L * covol A := by
  obtain ⟨hlower, hupper, hmap, hvol⟩ := grid_off_pullback hL (grid_min hL).1 hA
  rw [show insideSat L (bottomSlice L) = bottomSlice L from grid_bottom_full hL,
    (grid_min hL).2.1] at hvol
  exact ⟨_, hupper, hlower, hmap, hvol⟩

theorem grid_clean (hL : locallyFiniteGrid L) :
    locallyFiniteGrid (cleanGrid L) ∧ isStable (cleanGrid L) := by
  have hfinite := grid_clean_finite hL
  refine ⟨hfinite, (grid_stable_iff hfinite).mpr ?_⟩
  intro sub hsub
  obtain ⟨pre, hpre, _, _, heq⟩ := grid_clean_lift hL hsub
  apply (mul_le_mul_iff_right₀ (grid_min_bounds hL).1).mp
  rw [mul_one, ← heq]
  exact grid_min_le hL hpre

theorem grid_clean_strict (hL : locallyFiniteGrid L) (hA : A ≤ cleanGrid L) (hne : A ≠ ⊥) :
    1 < covol A := by
  obtain ⟨finiteGrid, stable⟩ := grid_clean hL
  refine lt_of_le_of_ne ((grid_stable_iff finiteGrid).mp stable _ hA) ?_
  intro heq
  obtain ⟨pre, hpre, _, hmap, hvol⟩ := grid_clean_lift hL hA
  rw [← heq, mul_one] at hvol
  have leBottom := (grid_min hL).2.2 pre hpre hvol
  apply hne
  rw [← hmap]
  apply (Submodule.eq_bot_iff _).mpr
  rintro _ ⟨point, hp, rfl⟩
  exact (grid_clean_zero_iff L).mpr (grid_le_hull _ (leBottom hp))

theorem grid_clean_cost (hL : locallyFiniteGrid L) (cost : throughCost L f R) :
    throughCost (cleanGrid L) (cleanMap L f) R := by
  intro sub hsub hmem
  obtain ⟨pre, hpre, hlower, hmap, hvol⟩ := grid_clean_lift hL hsub
  rw [← hmap] at hmem
  have hin := (grid_off_mem_hull_iff hlower f).mp hmem
  refine (cost pre hpre hin).trans ?_
  rw [hvol]
  exact mul_le_of_le_one_left (grid_pos (grid_down (grid_clean_finite hL) hsub)).le
    (grid_min_bounds hL).2

theorem grid_stable_norm (hL : locallyFiniteGrid L) (stable : isStable L) (hf : f ∈ L)
    (hne : f ≠ 0) : 1 ≤ ‖f‖ := by
  rw [← grid_line_covol hL hf hne]
  exact (grid_stable_iff hL).mp stable _ ((Submodule.span_singleton_le_iff_mem _ _).mpr hf)

theorem grid_clean_norm (hL : locallyFiniteGrid L) (hf : f ∈ cleanGrid L) (hne : f ≠ 0) :
    1 < ‖f‖ := by
  rw [← grid_line_covol (grid_clean_finite hL) hf hne]
  exact grid_clean_strict hL ((Submodule.span_singleton_le_iff_mem _ _).mpr hf)
    (mt Submodule.span_singleton_eq_bot.mp hne)

theorem grid_short_zero (hL : locallyFiniteGrid L) (hf : f ∈ L) (hshort : ‖f‖ < 1) :
    cleanMap L f = 0 := by
  by_contra hne
  have lower := grid_clean_norm hL ⟨f, hf, rfl⟩ hne
  have upper := grid_clean_small L f
  rw [one_mul] at upper
  exact hshort.not_ge (lower.le.trans upper)

theorem grid_image_bound (T : E →ₗ[ℝ] F) (hL : locallyFiniteGrid L) (hD : locallyFiniteGrid D)
    (hmap : gridImage T L ≤ D) (hsmall : smallMap T 1) (stable : isStable L) :
    covol (gridImage T L) ≤ covol L := by
  have bound := grid_image_volume T hL (grid_down hD hmap) hsmall
  rw [one_pow, one_mul] at bound
  exact bound.trans (div_le_self (grid_pos hL).le ((grid_stable_iff hL).mp stable _ inf_le_left))

theorem grid_image_near_min (T : E →ₗ[ℝ] F) {a u : ℝ} (hJ : locallyFiniteGrid J)
    (hH : H ≤ J) (himage : locallyFiniteGrid (gridImage T H)) (hsmall : smallMap T a)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hu : 1 ≤ u) (hvol : covol H ≤ u * d_min J)
    (hprod : a * u ≤ 1) : covol (gridImage T H) ≤ 1 := by
  by_cases empty : gridImage T H = ⊥
  · rw [empty, grid_empty]
  let kernel := H ⊓ T.ker.restrictScalars ℤ
  have incl : kernel ≤ J := inf_le_left.trans hH
  have kernelPos := grid_pos (grid_down hJ incl)
  have rankPos := mt grid_rank_zero_iff.mp empty
  refine (grid_image_volume T (grid_down hJ hH) himage hsmall).trans ?_
  rw [div_le_iff₀ kernelPos, one_mul]
  calc
    _ ≤ a * covol H := mul_le_mul_of_nonneg_right (pow_le_of_le_one ha ha1 rankPos)
      (grid_pos (grid_down hJ hH)).le
    _ ≤ a * (u * covol kernel) := mul_le_mul_of_nonneg_left
      (hvol.trans (mul_le_mul_of_nonneg_left (grid_min_le hJ incl) (zero_le_one.trans hu))) ha
    _ ≤ covol kernel := by rw [← mul_assoc]; exact mul_le_of_le_one_left kernelPos.le hprod

theorem grid_clean_factor_quant (T : E →ₗ[ℝ] F) {a u : ℝ} (hJ : locallyFiniteGrid J)
    (hD : locallyFiniteGrid D) (hmap : gridImage T J ≤ D) (hsmall : smallMap T a)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hH : H ≤ J) (hu : 1 ≤ u)
    (hvol : covol H ≤ u * d_min J) (hprod : a * u ≤ 1) :
    ∀ x ∈ realHull H, cleanMap D (T x) = 0 := by
  let composed := (cleanMap D).comp T
  have sub : gridImage composed H ≤ cleanGrid D := by
    rintro _ ⟨point, hp, rfl⟩
    exact ⟨T point, hmap ⟨point, hH hp, rfl⟩, rfl⟩
  have contraction : smallMap composed a := by
    intro point
    have hn := grid_clean_small D (T point)
    rw [one_mul] at hn
    exact hn.trans (hsmall point)
  have bound := grid_image_near_min composed hJ hH (grid_down (grid_clean_finite hD) sub)
    contraction ha ha1 hu hvol hprod
  have hz : gridImage composed H = ⊥ := by
    by_contra hne
    exact bound.not_gt (grid_clean_strict hD sub hne)
  have leKer : realHull H ≤ composed.ker := by
    apply Submodule.span_le.mpr
    intro point hp
    have mem : composed point ∈ gridImage composed H := ⟨point, hp, rfl⟩
    rw [hz] at mem
    exact mem
  exact fun _ hx => leKer hx

theorem grid_clean_factor (T : E →ₗ[ℝ] F) (hL : locallyFiniteGrid L) (hD : locallyFiniteGrid D)
    (hmap : gridImage T L ≤ D) (hsmall : smallMap T 1) :
    ∀ x, cleanMap D (T (cleanMap L x)) = cleanMap D (T x) := by
  have bottom := grid_min hL
  have vanish := grid_clean_factor_quant T (u := 1) hL hD hmap hsmall zero_le_one le_rfl
    bottom.1 le_rfl (by rw [one_mul, bottom.2.1]) (by simp)
  intro point
  change cleanMap D (T (offHull (bottomSlice L) point)) = _
  rw [grid_off_apply, map_sub, map_sub,
    vanish _ ((realHull (bottomSlice L)).starProjection_apply_mem point), sub_zero]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem grid_cyclic_index (L : Grid E) (point : E) :
    gridIndex L (L ⊔ Submodule.span ℤ ({point} : Set E)) =
      addOrderOf (QuotientAddGroup.mk' L.toAddSubgroup point) := by
  have cyclic : (Submodule.span ℤ ({point} : Set E)).toAddSubgroup =
      AddSubgroup.zmultiples point := by
    ext vec
    rw [Submodule.mem_toAddSubgroup, Submodule.mem_span_singleton, AddSubgroup.mem_zmultiples_iff]
  rw [gridIndex, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_left, cyclic]
  have index := AddSubgroup.relIndex_ker (AddSubgroup.zmultiples point)
    (QuotientAddGroup.mk' L.toAddSubgroup)
  rw [QuotientAddGroup.ker_mk', AddMonoidHom.map_zmultiples, Nat.card_zmultiples] at index
  exact index

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem grid_cyclic_order (L : Grid E) (point : E) (z : ℤ) :
    z • point ∈ L ↔ (gridIndex L (L ⊔ Submodule.span ℤ ({point} : Set E)) : ℤ) ∣ z := by
  rw [grid_cyclic_index, addOrderOf_dvd_iff_zsmul_eq_zero, ← map_zsmul,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  rfl

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem grid_index_chain (hL : L ≤ H) (hH : H ≤ J) :
    gridIndex L H * gridIndex H J = gridIndex L J :=
  AddSubgroup.relIndex_mul_relIndex _ _ _ hL hH

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem grid_index_inter (L H : Grid E) : gridIndex (L ⊓ H) H = gridIndex L (L ⊔ H) := by
  rw [gridIndex, gridIndex, Submodule.sup_toAddSubgroup, AddSubgroup.relIndex_sup_left]
  exact AddSubgroup.inf_relIndex_right L.toAddSubgroup H.toAddSubgroup

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem grid_index_restrict_dvd (hL : L ≤ J) (hH : H ≤ J) : gridIndex (L ⊓ H) H ∣ gridIndex L J := by
  rw [grid_index_inter]
  exact ⟨gridIndex (L ⊔ H) J, (grid_index_chain le_sup_left (sup_le hL hH)).symm⟩

theorem grid_inter_index_volume (hJ : locallyFiniteGrid J) (hL : L ≤ J) (hH : H ≤ J)
    (hpos : 0 < gridIndex L J) :
    covol (L ⊓ H) = (gridIndex (L ⊓ H) H : ℝ) * covol H ∧
      covol (L ⊓ H) ≤ (gridIndex L J : ℝ) * covol H := by
  have hfinite := grid_down hJ hH
  have dvd := grid_index_restrict_dvd hL hH
  have pos := Nat.pos_of_dvd_of_pos dvd hpos
  have incl : L ⊓ H ≤ H := inf_le_right
  have product := (grid_index_mul hfinite incl (grid_hull_of_index_pos incl pos)).2
  exact ⟨product, product.le.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.le_of_dvd hpos dvd)) (grid_pos hfinite).le)⟩

theorem grid_index_cost (hJ : locallyFiniteGrid J) (hle : L ≤ J) (hpos : 0 < gridIndex L J)
    (cost : throughCost L f R) : throughCost J f (R / (gridIndex L J : ℝ)) := by
  intro sub hsub hspan
  have dvd := grid_index_restrict_dvd hle hsub
  have pos := Nat.pos_of_dvd_of_pos dvd hpos
  have incl : L ⊓ sub ≤ sub := inf_le_right
  have hull := grid_hull_of_index_pos incl pos
  apply (div_le_iff₀ (Nat.cast_pos.mpr hpos)).mpr
  calc
    R ≤ covol (L ⊓ sub) := cost _ inf_le_left (hull.ge hspan)
    _ ≤ (gridIndex L J : ℝ) * covol sub := (grid_inter_index_volume hJ hle hsub hpos).2
    _ = _ := mul_comm _ _

omit [FiniteDimensional ℝ E] in
theorem fraction_mem (L : Grid E) (f : E) (b : ℕ) : (b : ℝ)⁻¹ • f ∈ addFraction L f b :=
  (show Submodule.span ℤ ({(b : ℝ)⁻¹ • f} : Set E) ≤ addFraction L f b from le_sup_right)
    (Submodule.subset_span (Set.mem_singleton _))

omit [FiniteDimensional ℝ E] in
theorem fraction_mem_iff {point : E} : point ∈ addFraction L f b ↔
    ∃ base ∈ L, ∃ coeff : ℤ, base + coeff • ((b : ℝ)⁻¹ • f) = point := by
  rw [addFraction, Submodule.mem_sup]
  constructor
  · rintro ⟨base, hbase, extra, hextra, rfl⟩
    obtain ⟨coeff, rfl⟩ := Submodule.mem_span_singleton.mp hextra
    exact ⟨base, hbase, coeff, rfl⟩
  · rintro ⟨base, hbase, coeff, rfl⟩
    exact ⟨base, hbase, _, Submodule.mem_span_singleton.mpr ⟨coeff, rfl⟩, rfl⟩

omit [FiniteDimensional ℝ E] in
theorem fraction_scaled (hf : f ∈ L) (hb : 0 < b) {point : E} (hp : point ∈ addFraction L f b) :
    (b : ℝ) • point ∈ L := by
  have hne : (b : ℝ) ≠ 0 := by positivity
  obtain ⟨base, hbase, coeff, rfl⟩ := fraction_mem_iff.mp hp
  rw [smul_add, smul_comm (b : ℝ) coeff, smul_inv_smul₀ hne, Nat.cast_smul_eq_nsmul]
  exact L.add_mem (L.toAddSubgroup.nsmul_mem hbase b) (L.smul_mem coeff hf)

omit [FiniteDimensional ℝ E] in
theorem fraction_finite (hL : locallyFiniteGrid L) (hf : f ∈ L) (hb : 0 < b) :
    locallyFiniteGrid (addFraction L f b) := by
  have hpos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  intro radius
  apply ((hL ((b : ℝ) * radius)).preimage (smul_right_injective E hpos.ne').injOn).subset
  rintro point ⟨hp, hnorm⟩
  refine ⟨fraction_scaled hf hb hp, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_left hnorm hpos.le

theorem fraction_order {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Grid E} {f : E} {b : ℕ} {z : ℤ}
    (_hL : locallyFiniteGrid L) (_hf : f ∈ L) (_hb : 0 < b) :
    z • ((b : ℝ)⁻¹ • f) ∈ L ↔ (gridIndex L (addFraction L f b) : ℤ) ∣ z :=
  grid_cyclic_order L _ z

theorem fraction_grid (hL : locallyFiniteGrid L) (hf : f ∈ L) (hb : 0 < b) :
    locallyFiniteGrid (addFraction L f b) ∧ L ≤ addFraction L f b ∧
    0 < gridIndex L (addFraction L f b) ∧ gridIndex L (addFraction L f b) ∣ b := by
  have dvd : gridIndex L (addFraction L f b) ∣ b := by
    apply Int.natCast_dvd_natCast.mp
    rw [← fraction_order hL hf hb, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_natCast,
      smul_inv_smul₀ (Nat.cast_pos.mpr hb).ne']
    exact hf
  exact ⟨fraction_finite hL hf hb, le_sup_left, Nat.pos_of_dvd_of_pos dvd hb, dvd⟩

theorem fraction_full (hL : locallyFiniteGrid L) (hf : f ∈ L) (hb : 0 < b)
    (full : ∀ a : ℤ, a • ((b : ℝ)⁻¹ • f) ∈ L → (b : ℤ) ∣ a) :
    gridIndex L (addFraction L f b) = b := by
  apply Nat.dvd_antisymm (fraction_grid hL hf hb).2.2.2
  exact Int.natCast_dvd_natCast.mp (full _ ((fraction_order hL hf hb).mpr (dvd_refl _)))

theorem fraction_nested {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {L : Grid E} {f : E} {b a : ℕ} (hb : 0 < b) (hab : a ∣ b) :
    addFraction L f a ≤ addFraction L f b := by
  obtain ⟨mult, rfl⟩ := hab
  have hn : (mult : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hb).ne'
  refine sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).mpr ?_)
  have mem := (addFraction L f (a * mult)).toAddSubgroup.nsmul_mem
    (fraction_mem L f (a * mult)) mult
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_mul, mul_inv_rev,
    ← mul_assoc, mul_inv_cancel₀ hn, one_mul] at mem
  exact mem

theorem fraction_cost (hL : locallyFiniteGrid L) (hf : f ∈ L) (hb : 0 < b)
    (cost : throughCost L f R) : throughCost (addFraction L f b) f (R / (b : ℝ)) := by
  obtain ⟨finiteGrid, hle, hpos, dvd⟩ := fraction_grid hL hf hb
  intro sub hsub hspan
  have bound := grid_index_cost finiteGrid hle hpos cost sub hsub hspan
  rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
  exact ((div_le_iff₀ (Nat.cast_pos.mpr hpos)).mp bound).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_of_dvd hb dvd))
      (grid_pos (grid_down finiteGrid hsub)).le)

theorem grid_normDet_le_singular (T : E →ₗ[ℝ] F) (hsmall : smallMap T 1)
    {idx : ℕ} (hidx : idx < finrank ℝ E) : T.normDet ≤ T.singularValues idx := by
  rw [LinearMap.normDet_eq_prod_singularValues,
    ← Finset.prod_erase_mul _ _ (Finset.mem_range.mpr hidx)]
  refine mul_le_of_le_one_left (T.singularValues_nonneg idx) ?_
  apply Finset.prod_le_one₀ (fun col _ => T.singularValues_nonneg col)
  intro col hcol
  exact grid_singular_le T hsmall (Finset.mem_range.mp (Finset.mem_of_mem_erase hcol))

theorem grid_normDet_lower (T : E →ₗ[ℝ] F) (hsmall : smallMap T 1) (point : E) :
    T.normDet * ‖point‖ ≤ ‖T point‖ := by
  let basis := T.isSymmetric_adjoint_comp_self.eigenvectorBasis rfl
  have coord (idx : Fin (finrank ℝ E)) :
      inner ℝ (basis idx) (LinearMap.adjoint T (T point)) =
        T.singularValues idx ^ 2 * inner ℝ (basis idx) point := by
    have heq := T.isSymmetric_adjoint_comp_self.eigenvectorBasis_apply_self_apply rfl point idx
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply,
      ← T.sq_singularValues_fin] at heq
    exact heq
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← LinearMap.adjoint_inner_right, ← basis.sum_inner_mul_inner point point,
    ← basis.sum_inner_mul_inner point (LinearMap.adjoint T (T point)), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro idx _
  rw [coord idx, real_inner_comm (basis idx) point]
  have leSq := pow_le_pow_left₀ T.normDet_nonneg (grid_normDet_le_singular T hsmall idx.isLt) 2
  calc
    _ ≤ T.singularValues idx ^ 2 * (inner ℝ (basis idx) point * inner ℝ (basis idx) point) :=
      mul_le_mul_of_nonneg_right leSq (mul_self_nonneg _)
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private theorem grid_image_equiv (T : E →ₗ[ℝ] F) (hinj : ∀ point ∈ L, T point = 0 → point = 0) :
    ∃ equiv : L ≃ₗ[ℤ] gridImage T L, ∀ point : L, (equiv point : F) = T point := by
  let induced : L →ₗ[ℤ] gridImage T L :=
    ((T.restrictScalars ℤ).domRestrict L).codRestrict (gridImage T L)
      (fun point => ⟨point, point.property, rfl⟩)
  have inj : Function.Injective induced := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro point hz
    exact Subtype.ext (hinj point point.property (congrArg Subtype.val hz))
  have surj : Function.Surjective induced := by
    rintro ⟨_, point, hp, rfl⟩
    exact ⟨⟨point, hp⟩, rfl⟩
  exact ⟨LinearEquiv.ofBijective induced ⟨inj, surj⟩, fun _ => rfl⟩

private theorem grid_basis_normDet {rank : ℕ} (hL : locallyFiniteGrid L)
    (basis : Basis (Fin rank) ℤ L) (synth : EuclideanSpace ℝ (Fin rank) →ₗ[ℝ] E)
    (heval : ∀ idx, synth (EuclideanSpace.basisFun (Fin rank) ℝ idx) = basis idx) :
    covol L = synth.normDet := by
  have hsq : synth.normDet ^ 2 =
      (Matrix.gram ℝ fun idx => synth (EuclideanSpace.basisFun (Fin rank) ℝ idx)).det :=
    synth.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin rank) ℝ)
  rw [funext heval] at hsq
  exact (sq_eq_sq₀ (grid_pos hL).le synth.normDet_nonneg).mp ((grid_covol_sq basis hL).trans hsq.symm)

theorem grid_image_normDet (T : E →ₗ[ℝ] F) (hL : locallyFiniteGrid L)
    (himage : locallyFiniteGrid (gridImage T L)) (hinj : ∀ point ∈ L, T point = 0 → point = 0) :
    covol (gridImage T L) = (T.domRestrict (realHull L)).normDet * covol L := by
  obtain ⟨basis⟩ := grid_basis hL
  obtain ⟨equiv, hequiv⟩ := grid_image_equiv T hinj
  let ortho := EuclideanSpace.basisFun (Fin (gridRank L)) ℝ
  let vectors := fun idx => (basis idx : E)
  let synth := ortho.toBasis.constr ℝ vectors
  have evalVec (idx : Fin (gridRank L)) : synth (ortho idx) = (basis idx : E) :=
    ortho.toBasis.constr_basis ℝ vectors idx
  have hrange : synth.range = realHull L := by
    rw [LinearMap.range_eq_map, ← ortho.toBasis.span_eq, Submodule.map_span,
      ← Set.range_comp, OrthonormalBasis.coe_toBasis, Function.comp_def,
      funext evalVec, grid_basis_span]
  have evalImage (idx : Fin (gridRank L)) :
      T.comp synth (ortho idx) = ((basis.map equiv) idx : F) := by
    rw [LinearMap.comp_apply, evalVec, Basis.map_apply, hequiv]
  have restricted := congrArg (fun plane : Submodule ℝ E => (T.domRestrict plane).normDet) hrange
  rw [grid_basis_normDet himage (basis.map equiv) (T.comp synth) evalImage,
    grid_basis_normDet hL basis synth evalVec, LinearMap.normDet_comp]
  exact congrArg (· * synth.normDet) restricted

theorem grid_image_lower (T : E →ₗ[ℝ] F) (hL : locallyFiniteGrid L)
    (himage : locallyFiniteGrid (gridImage T L)) (hsmall : smallMap T 1)
    (hinj : ∀ point ∈ L, T point = 0 → point = 0) {point : E} (hp : point ∈ realHull L) :
    covol (gridImage T L) * ‖point‖ ≤ covol L * ‖T point‖ := by
  have lower := grid_normDet_lower (T.domRestrict (realHull L)) (fun vec => hsmall vec) ⟨point, hp⟩
  rw [grid_image_normDet T hL himage hinj, mul_comm _ (covol L), mul_assoc]
  exact mul_le_mul_of_nonneg_left lower (grid_pos hL).le

theorem grid_off_comp (hle : H ≤ A) (point : E) :
    offHull A (offHull H point) = offHull A point := by
  have proj : (realHull H).starProjection point ∈ realHull A :=
    grid_hull_mono hle ((realHull H).starProjection_apply_mem point)
  rw [grid_off_apply H, map_sub, (grid_off_eq_zero A).mpr proj, sub_zero]

theorem grid_inter_projection (A B : Grid E) :
    gridImage (offHull A) (gridImage (offHull (A ⊓ B)) B) = gridImage (offHull A) B := by
  have comp := grid_off_comp (show A ⊓ B ≤ A from inf_le_left)
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨point, hp, rfl⟩, rfl⟩
    exact ⟨point, hp, (comp point).symm⟩
  · rintro _ ⟨point, hp, rfl⟩
    exact ⟨offHull (A ⊓ B) point, ⟨point, hp, rfl⟩, comp point⟩

theorem grid_inter_projection_inj (hL : locallyFiniteGrid L) (hA : A ≤ L) (hB : B ≤ L) :
    ∀ point ∈ gridImage (offHull (A ⊓ B)) B, offHull A point = 0 → point = 0 := by
  rintro _ ⟨point, hp, rfl⟩ hz
  change offHull A (offHull (A ⊓ B) point) = 0 at hz
  rw [grid_off_comp inf_le_left, grid_off_eq_zero] at hz
  apply (grid_off_eq_zero (A ⊓ B)).mpr
  rw [grid_hull_inf hL hA hB]
  exact ⟨hz, grid_le_hull B hp⟩

theorem grid_inter_sat (hL : locallyFiniteGrid L) (hA : A ≤ L) (hB : B ≤ L) :
    insideSat B (A ⊓ B) = insideSat B A := by
  unfold insideSat
  rw [grid_hull_inf hL hA hB]
  exact le_antisymm (fun _ hx => ⟨hx.1, hx.2.1⟩)
    (fun _ hx => ⟨hx.1, hx.2, grid_le_hull B hx.1⟩)

theorem grid_inter_sat_index (hL : locallyFiniteGrid L) (hA : A ≤ L) (hB : B ≤ L) :
    gridIndex (A ⊓ B) (insideSat B (A ⊓ B)) = gridIndex A (insideSat (A ⊔ B) A) := by
  rw [grid_inter_sat hL hA hB]
  have meet : A ⊓ insideSat B A = A ⊓ B := by
    rw [insideSat, ← inf_assoc, inf_eq_left.mpr (inf_le_left.trans (grid_le_hull A))]
  have sumSat : insideSat (A ⊔ B) A = A ⊔ insideSat B A :=
    sup_inf_assoc_of_le B (grid_le_hull A)
  rw [sumSat, ← grid_index_inter, meet]

theorem grid_sat_index_volume (hL : locallyFiniteGrid L) (hle : H ≤ L) :
    covol H = (gridIndex H (insideSat L H) : ℝ) * covol (insideSat L H) := by
  obtain ⟨incl, hull, _⟩ := grid_sat hL hle
  exact (grid_index_mul (grid_down hL inf_le_left) incl hull.symm).2

theorem grid_diamond_ratio (hL : locallyFiniteGrid L) (hA : A ≤ L) (hB : B ≤ L) :
    covol A * covol B * covol (gridImage (offHull A) B) =
      covol (A ⊔ B) * covol (A ⊓ B) * covol (gridImage (offHull (A ⊓ B)) B) := by
  have hsum := grid_down hL (sup_le hA hB)
  have hsub := grid_down hL hB
  have incl : A ≤ A ⊔ B := le_sup_left
  have inter : A ⊓ B ≤ B := inf_le_right
  have sumEq := (grid_drop hsum incl).2
  rw [grid_off_sup] at sumEq
  rw [grid_sat_index_volume hsum incl, grid_sat_index_volume hsub inter,
    grid_inter_sat_index hL hA hB, sumEq, (grid_drop hsub inter).2]
  ring

theorem grid_diamond_dist (hL : locallyFiniteGrid L) (hA : A ≤ L) (hB : B ≤ L)
    {w : E} (hw : w ∈ realHull B) :
    covol (A ⊔ B) * covol (A ⊓ B) * ‖offHull (A ⊓ B) w‖ ≤
      covol A * covol B * ‖offHull A w‖ := by
  have finiteB := grid_down hL hB
  have inter : A ⊓ B ≤ B := inf_le_right
  have projected := grid_off_finite finiteB inter
  have finiteSum := grid_off_finite (grid_down hL (sup_le hA hB))
    (show A ≤ A ⊔ B from le_sup_left)
  rw [grid_off_sup] at finiteSum
  have finiteImage : locallyFiniteGrid (gridImage (offHull A) (gridImage (offHull (A ⊓ B)) B)) := by
    rw [grid_inter_projection]
    exact finiteSum
  have mem := (grid_off_mem_hull_iff inter w).mpr hw
  have lower := grid_image_lower (offHull A) projected finiteImage (grid_off_small A)
    (grid_inter_projection_inj hL hA hB) mem
  rw [grid_inter_projection, grid_off_comp inf_le_left] at lower
  apply (mul_le_mul_iff_left₀ (grid_pos projected)).mp
  calc
    _ = (covol (A ⊔ B) * covol (A ⊓ B) * covol (gridImage (offHull (A ⊓ B)) B)) *
          ‖offHull (A ⊓ B) w‖ := mul_right_comm _ _ _
    _ = covol A * covol B * (covol (gridImage (offHull A) B) * ‖offHull (A ⊓ B) w‖) := by
      rw [← grid_diamond_ratio hL hA hB, mul_assoc (covol A * covol B)]
    _ ≤ covol A * covol B * (covol (gridImage (offHull (A ⊓ B)) B) * ‖offHull A w‖) :=
      mul_le_mul_of_nonneg_left lower (mul_pos (grid_pos (grid_down hL hA)) (grid_pos finiteB)).le
    _ = _ := by rw [← mul_assoc, mul_right_comm]

theorem grid_diamond_angle {u : ℝ} (hL : locallyFiniteGrid L) (hA : A ≤ L) (hB : B ≤ L)
    (_hu : 1 ≤ u) (hvol : covol A * covol B ≤ u * (covol (A ⊔ B) * covol (A ⊓ B))) :
    ∀ w ∈ realHull B, ‖offHull (A ⊓ B) w‖ ≤ u * ‖offHull A w‖ := by
  intro point hpoint
  have hsum := grid_pos (grid_down hL (sup_le hA hB))
  have hmeet := grid_pos (grid_down hL (show A ⊓ B ≤ L from inf_le_left.trans hA))
  apply (mul_le_mul_iff_right₀ (mul_pos hsum hmeet)).mp
  refine (grid_diamond_dist hL hA hB hpoint).trans ?_
  rw [← mul_assoc, mul_comm _ u]
  exact mul_le_mul_of_nonneg_right hvol (norm_nonneg _)

theorem grid_min_antitone (hL : locallyFiniteGrid L) (hle : H ≤ L) : d_min L ≤ d_min H := by
  have bottom := grid_min (grid_down hL hle)
  exact (grid_min_le hL (bottom.1.trans hle)).trans bottom.2.1.le

theorem grid_min_diamond (hL : locallyFiniteGrid L) (hA : A ≤ L) (hB : B ≤ L) :
    d_min L * d_min (A ⊓ B) ≤ d_min A * d_min B := by
  have left := grid_min (grid_down hL hA)
  have right := grid_min (grid_down hL hB)
  have sumIncl := sup_le (left.1.trans hA) (right.1.trans hB)
  have meetIncl := inf_le_inf left.1 right.1
  have meetFinite := grid_down hL (show A ⊓ B ≤ L from inf_le_left.trans hA)
  calc
    _ ≤ covol (bottomSlice A ⊔ bottomSlice B) * covol (bottomSlice A ⊓ bottomSlice B) :=
      mul_le_mul (grid_min_le hL sumIncl) (grid_min_le meetFinite meetIncl)
        (grid_min_bounds meetFinite).1.le (grid_pos (grid_down hL sumIncl)).le
    _ ≤ _ := by
      rw [← left.2.1, ← right.2.1]
      exact grid_diamond hL (left.1.trans hA) (right.1.trans hB)

theorem grid_min_index (hJ : locallyFiniteGrid J) (hle : L ≤ J) (hpos : 0 < gridIndex L J) :
    d_min L ≤ (gridIndex L J : ℝ) * d_min J := by
  have bottom := grid_min hJ
  have bound := (grid_inter_index_volume hJ hle bottom.1 hpos).2
  rw [bottom.2.1] at bound
  exact (grid_min_le (grid_down hJ hle) inf_le_left).trans bound

theorem grid_near_sat_index (hL : locallyFiniteGrid L) (hle : H ≤ L) {u : ℝ}
    (hvol : covol H ≤ u * d_min L) : (gridIndex H (insideSat L H) : ℝ) ≤ u := by
  apply (mul_le_mul_iff_left₀ (grid_min_bounds hL).1).mp
  calc
    _ ≤ (gridIndex H (insideSat L H) : ℝ) * covol (insideSat L H) :=
      mul_le_mul_of_nonneg_left (grid_min_le hL inf_le_left) (Nat.cast_nonneg _)
    _ = covol H := (grid_sat_index_volume hL hle).symm
    _ ≤ _ := hvol

theorem grid_adjoin_volume (hL : locallyFiniteGrid L) (hle : H ≤ L) (hf : f ∈ L)
    (hne : offHull H f ≠ 0) :
    covol (H ⊔ Submodule.span ℤ ({f} : Set E)) ≤ covol H * ‖offHull H f‖ := by
  let line := Submodule.span ℤ ({f} : Set E)
  have hline : line ≤ L := (Submodule.span_singleton_le_iff_mem _ _).mpr hf
  have hsum := grid_down hL (sup_le hle hline)
  have incl : H ≤ H ⊔ line := le_sup_left
  have proj := grid_drop hsum incl
  have image : gridImage (offHull H) (H ⊔ line) =
      Submodule.span ℤ ({offHull H f} : Set E) := by
    rw [grid_off_sup, gridImage, show line = Submodule.span ℤ ({f} : Set E) from rfl,
      Submodule.map_span, Set.image_singleton, LinearMap.restrictScalars_apply]
  have pointMem : offHull H f ∈ gridImage (offHull H) (H ⊔ line) :=
    ⟨f, (show line ≤ H ⊔ line from le_sup_right) (Submodule.subset_span (Set.mem_singleton _)), rfl⟩
  have volumeEq := proj.2
  rw [image, grid_line_covol proj.1 pointMem hne] at volumeEq
  exact volumeEq.le.trans (mul_le_mul_of_nonneg_right (grid_sat hsum incl).2.2 (norm_nonneg _))

theorem grid_near_short (hL : locallyFiniteGrid L) (hle : H ≤ L) {u : ℝ}
    (hvol : covol H ≤ u * d_min L) (hf : f ∈ L) (hshort : u * ‖offHull H f‖ < 1) :
    f ∈ realHull H := by
  by_contra hnot
  have hne := mt (grid_off_eq_zero H).mp hnot
  have hline : Submodule.span ℤ ({f} : Set E) ≤ L :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr hf
  have hmin := (grid_min_bounds hL).1
  apply lt_irrefl (d_min L)
  calc
    d_min L ≤ covol (H ⊔ Submodule.span ℤ ({f} : Set E)) := grid_min_le hL (sup_le hle hline)
    _ ≤ covol H * ‖offHull H f‖ := grid_adjoin_volume hL hle hf hne
    _ ≤ u * d_min L * ‖offHull H f‖ := mul_le_mul_of_nonneg_right hvol (norm_nonneg _)
    _ < d_min L := by
      rw [mul_right_comm]
      exact mul_lt_of_lt_one_left hmin hshort

theorem grid_near_short_multiple (hL : locallyFiniteGrid L) (hle : H ≤ L) {u : ℝ}
    (hvol : covol H ≤ u * d_min L) (hf : f ∈ L) (hshort : u * ‖offHull H f‖ < 1) :
    gridIndex H (insideSat L H) • f ∈ H :=
  grid_index_kill (grid_sat hL hle).1 f ⟨hf, grid_near_short hL hle hvol hf hshort⟩

theorem fraction_covol (hL : locallyFiniteGrid L) (hf : f ∈ L) (hb : 0 < b) :
    covol L = (gridIndex L (addFraction L f b) : ℝ) * covol (addFraction L f b) := by
  obtain ⟨hgrid, hle, hpos, _⟩ := fraction_grid hL hf hb
  exact (grid_index_mul hgrid hle (grid_hull_of_index_pos hle hpos)).2

theorem fraction_min_bounds (hL : locallyFiniteGrid L) (hf : f ∈ L) (hb : 0 < b) :
    d_min (addFraction L f b) ≤ d_min L ∧ d_min L ≤ (b : ℝ) * d_min (addFraction L f b) := by
  obtain ⟨hgrid, hle, hpos, dvd⟩ := fraction_grid hL hf hb
  exact ⟨grid_min_antitone hgrid hle, (grid_min_index hgrid hle hpos).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_dvd hb dvd)) (grid_min_bounds hgrid).1.le)⟩

theorem fraction_stable_bound (hL : locallyFiniteGrid L) (stable : isStable L) (hf : f ∈ L)
    (hb : 0 < b) (hH : H ≤ addFraction L f b) :
    1 ≤ (gridIndex L (addFraction L f b) : ℝ) * covol H := by
  obtain ⟨hgrid, hle, hpos, _⟩ := fraction_grid hL hf hb
  exact ((grid_stable_iff hL).mp stable _ inf_le_left).trans
    (grid_inter_index_volume hgrid hle hH hpos).2

omit [FiniteDimensional ℝ E] in
private theorem fraction_inter_residue {mult divisor : ℕ} (hf : f ∈ L) (hb : 0 < b)
    (hfactor : mult * divisor = b) (hmem : mult • ((b : ℝ)⁻¹ • f) ∈ L ⊔ H) :
    ∃ shift ∈ L, f + (divisor : ℝ) • shift ∈ L ⊓ H := by
  obtain ⟨base, hbase, extra, hextra, heq⟩ := Submodule.mem_sup.mp hmem
  have scaled : (divisor : ℝ) • base + (divisor : ℝ) • extra = f := by
    rw [← smul_add, heq, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm, ← Nat.cast_mul,
      hfactor, smul_inv_smul₀ (Nat.cast_pos.mpr hb).ne']
  refine ⟨-base, L.neg_mem hbase, L.add_mem hf ?_, ?_⟩
  · rw [Nat.cast_smul_eq_nsmul]
    exact L.toAddSubgroup.nsmul_mem (L.neg_mem hbase) divisor
  · rw [smul_neg, ← sub_eq_add_neg, ← scaled, add_sub_cancel_left, Nat.cast_smul_eq_nsmul]
    exact H.toAddSubgroup.nsmul_mem hextra divisor

theorem fraction_intersection (hL : locallyFiniteGrid L) (hf : f ∈ L) (hb : 0 < b)
    (hH : H ≤ addFraction L f b) :
    ∃ mult divisor : ℕ, 0 < mult ∧ 0 < divisor ∧ mult * divisor = b ∧ divisor ∣ b ∧
      gridIndex (L ⊓ H) H * mult = gridIndex L (addFraction L f b) ∧
      (mult : ℝ) * covol (L ⊓ H) = (gridIndex L (addFraction L f b) : ℝ) * covol H ∧
      ∃ shift ∈ L, f + (divisor : ℝ) • shift ∈ L ⊓ H := by
  obtain ⟨hgrid, hle, hpos, dvd⟩ := fraction_grid hL hf hb
  let mult := gridIndex (L ⊔ H) (addFraction L f b)
  have joinIncl := sup_le hle hH
  have product : gridIndex (L ⊓ H) H * mult = gridIndex L (addFraction L f b) := by
    rw [grid_index_inter]
    exact grid_index_chain le_sup_left joinIncl
  have divides : mult ∣ b := (dvd_of_mul_left_eq _ product).trans dvd
  obtain ⟨divisor, hfactor⟩ := divides
  have both : 0 < mult * divisor := hfactor ▸ hb
  refine ⟨mult, divisor, Nat.pos_of_mul_pos_right both, Nat.pos_of_mul_pos_left both,
    hfactor.symm, dvd_of_mul_left_eq _ hfactor.symm, product, ?_, ?_⟩
  · rw [(grid_inter_index_volume hgrid hle hH hpos).1, ← product, Nat.cast_mul]
    ring
  · exact fraction_inter_residue hf hb hfactor.symm
      (grid_index_kill joinIncl _ (fraction_mem L f b))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem fraction_map (T : E →ₗ[ℝ] F) (L : Grid E) (f : E) (b : ℕ) :
    gridImage T (addFraction L f b) = addFraction (gridImage T L) (T f) b := by
  unfold gridImage addFraction
  rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton, LinearMap.restrictScalars_apply,
    map_smul]

theorem fraction_clean_image (L : Grid E) (f : E) (b : ℕ) :
    gridImage (cleanMap L) (addFraction L f b) = addFraction (cleanGrid L) (cleanMap L f) b :=
  fraction_map (cleanMap L) L f b

theorem fraction_clean_order (hL : locallyFiniteGrid L) (hf : f ∈ L) (hb : 0 < b) :
    z • ((b : ℝ)⁻¹ • cleanMap L f) ∈ cleanGrid L ↔
      (gridIndex (cleanGrid L) (gridImage (cleanMap L) (addFraction L f b)) : ℤ) ∣ z := by
  rw [fraction_clean_image]
  exact fraction_order (grid_clean_finite hL) ⟨f, hf, rfl⟩ hb

theorem grid_clean_bottom_eq_bot (hL : locallyFiniteGrid L) : bottomSlice (cleanGrid L) = ⊥ := by
  obtain ⟨hfinite, stable⟩ := grid_clean hL
  have bottom := grid_min hfinite
  by_contra hne
  exact (grid_clean_strict hL bottom.1 hne).ne (bottom.2.1.trans stable).symm

theorem grid_clean_idem (L : Grid E) (point : E) :
    cleanMap L (cleanMap L point) = cleanMap L point :=
  grid_off_comp (le_refl (bottomSlice L)) point

end Conjectures.Erdos.P1101
