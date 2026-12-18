import Conjectures.Erdos.P269.Part26
noncomputable section
/- Inlined local module SourceRootDensity. -/
section


/-! The enlarged body's density excludes each positive-dimensional ordinary kernel. -/

namespace Erdos269Proof

open MeasureTheory
open scoped ENNReal


theorem sourceRoot_dense_ordinary_projection {E F G ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Fintype ι]
    (L : Submodule ℤ E) (M : Submodule ℤ F)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (f : E →ₗ[ℝ] F) (hmap : ∀ x ∈ L, f x ∈ M)
    (hsurj : ∀ y ∈ M, ∃ x ∈ L, f x = y)
    (integralEmbedding : E →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hinteger : ∀ x : L, ∃ z : ι → ℤ,
      integralEmbedding (x : E) = WithLp.toLp 2 (fun i => (z i : ℝ)))
    {B : Set E} (hconvex : Convex ℝ B) (hzero : (0 : E) ∈ B)
    (hsymmetric : ∀ x ∈ B, -x ∈ B) (hbounded : Bornology.IsBounded B)
    (hB : MeasurableSet B) (hspan : Submodule.span ℝ (B ∩ (L : Set E)) = ⊤)
    (points : Finset L) (hpoints : ∀ x ∈ points, (x : E) ∈ B)
    {T : Set F} (hT : MeasurableSet T) (hTfinite : volume T ≠ ∞)
    (hsupport : ∀ x ∈ B, f x ∈ T) {occupied K₀ O : ℝ}
    (hn : 0 < occupied) (hK₀ : 0 < K₀) (hdense : occupied * K₀ ≤ points.card)
    (hOrdinary : volume.real T / ZLattice.covolume M ≤ O * K₀)
    (embed : f.ker →ₗᵢ[ℝ] G)
    (time : E →ₗ[ℝ] ℝ) (phase : E →ₗ[ℝ] G) (direction : G)
    (hsplit : ∀ y : f.ker, embed y = time (y : E) • direction + phase (y : E))
    {δ R Broad Height Gap : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 0 ≤ R)
    (hBroad : 0 ≤ Broad) (hHeight : 0 ≤ Height) (hGap : 0 ≤ Gap)
    (hdir : ‖direction‖ ≤ R) (hphase : ∀ x ∈ B, ‖phase x‖ ≤ δ)
    (htime : ∀ x ∈ B, |time x| ≤ Broad)
    (hHighRankMargin :
      ((2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E * O) *
        ((2 * Broad + 2 * δ) * (4 * R + 4) ^ Module.finrank ℝ E * δ) < occupied)
    (hLineData : ∀ v : f.ker, v ≠ 0 → (v : E) ∈ L →
      ∃ heightRow gapRow : E →ₗ[ℝ] ℝ,
        heightRow (v : E) ≠ 0 ∧ gapRow (v : E) ≠ 0 ∧
        (∀ x ∈ B, |heightRow x| ≤ Height) ∧ (∀ x ∈ B, |gapRow x| ≤ Gap) ∧
        (|heightRow (v : E)| ≤
            (((2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E * O) * (2 * Height)) /
              occupied →
          |gapRow (v : E)| ≤
            (((2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E * O) * (2 * Gap)) /
              occupied → False)) :
    Function.Injective f := by
  let K := L.comap (f.ker.subtype.restrictScalars ℤ)
  let : DiscreteTopology K := ZLattice.comap_discreteTopology ℝ L
    f.ker.subtype.continuous_of_finiteDimensional (by exact Subtype.coe_injective)
  let : IsZLattice ℝ K := by
    obtain ⟨s, hs, hsection⟩ := exists_lattice_preserving_real_section L M f hmap hsurj
    exact ⟨kernel_lattice_spans L M f s hs hmap hsection⟩
  have hCov : 1 ≤ ZLattice.covolume K :=
    covolume_ge_one_of_integral_isometry K (integralEmbedding.comp f.ker.subtypeₗᵢ)
      (fun x => hinteger ⟨(x : f.ker), x.property⟩)
  let Pack : ℝ := (2 + Module.finrank ℝ E : ℝ) ^ Module.finrank ℝ E
  have hCount (c : ℝ) (hc : 0 ≤ c)
      (hFiber : ∀ z : E, volume {y : f.ker | z + y ∈ B} /
        ENNReal.ofReal (ZLattice.covolume K) ≤ ENNReal.ofReal c) :
      occupied * K₀ ≤ (Pack * O) * K₀ * c := by
    have hcount := sourceRoot_projection_count_from_normalized_fibers L M f hmap hsurj
      hconvex hzero hsymmetric hbounded hB hspan points hpoints hT hTfinite
      hsupport hc hOrdinary hFiber
    calc
      occupied * K₀ ≤ (points.card : ℝ) := hdense
      _ ≤ Pack * (O * K₀ * c) := hcount
      _ = _ := by ring
  let C : ℝ := (2 * Broad + 2 * δ) * (4 * R + 4) ^ Module.finrank ℝ E
  have hCancel (c : ℝ) (h : occupied * K₀ ≤ (Pack * O) * K₀ * c) :
      occupied ≤ (Pack * O) * c := by
    apply (mul_le_mul_iff_of_pos_right hK₀).mp
    simpa only [mul_right_comm (Pack * O)] using h
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  by_contra hNonzero
  by_cases hLine : Module.finrank ℝ f.ker = 1
  · let : Module.Free ℤ K := ZLattice.module_free ℝ K
    let : Module.Finite ℤ K := ZLattice.module_finite ℝ K
    let := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ K)
    let b₀ := Module.Free.chooseBasis ℤ K
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ K) = Fintype.card (Fin 1) := by
      rw [Fintype.card_fin, ← Module.finrank_eq_card_basis b₀, ZLattice.rank ℝ K, hLine]
    let b := b₀.reindex (Fintype.equivOfCardEq hcard)
    have hv : (b 0 : f.ker) ≠ 0 := fun he => (b.ne_zero 0) (Subtype.ext he)
    obtain ⟨heightRow, gapRow, hh, hg, hcapH, hcapG, hForbid⟩ :=
      hLineData (b 0 : f.ker) hv (b 0).property
    have hRowBound (row : E →ₗ[ℝ] ℝ) {cap : ℝ} (hcap : 0 ≤ cap)
        (hrow : row (b 0 : f.ker) ≠ 0) (hbound : ∀ x ∈ B, |row x| ≤ cap) :
        |row (b 0 : f.ker)| ≤ (Pack * O) * (2 * cap) / occupied := by
      have hfiber (z : E) : volume {y : f.ker | z + y ∈ B} /
          ENNReal.ofReal (ZLattice.covolume K) ≤
          ENNReal.ofReal (2 * cap / |row (b 0 : f.ker)|) := by
        have hz : MeasurableSet {y : f.ker | z + y ∈ B} :=
          hB.preimage (continuous_const.add continuous_subtype_val).measurable
        apply sourceRoot_line_normalized_volume K b hz (row.comp f.ker.subtype)
          (offset := row z) hcap hrow
        intro y hy
        simpa only [LinearMap.comp_apply, Submodule.subtype_apply, map_add, add_comm]
          using hbound (z + y) hy
      have hc := hCancel _ (hCount _ (by positivity) hfiber)
      rw [← mul_div_assoc] at hc
      have hcross := (le_div_iff₀ (abs_pos.mpr hrow)).mp hc
      exact (le_div_iff₀ hn).mpr (by simpa only [mul_comm (|row (b 0 : f.ker)|)] using hcross)
    exact hForbid (hRowBound heightRow hHeight hh hcapH) (hRowBound gapRow hGap hg hcapG)
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hNonzero
    have hkpos : 1 ≤ k := by omega
    have hpowδ : δ ^ k ≤ δ := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [pow_succ]
      exact mul_le_of_le_one_left hδ.le (pow_le_one₀ hδ.le hδ1)
    have hkE : k + 1 ≤ Module.finrank ℝ E := by
      have hdim := Submodule.finrank_le f.ker
      omega
    have hPowR := pow_le_pow_right₀ (by linarith : 1 ≤ 4 * R + 4) hkE
    have hVolume (z : E) : volume {y : f.ker | z + y ∈ B} /
        ENNReal.ofReal (ZLattice.covolume K) ≤ ENNReal.ofReal (C * δ) := by
      have hvol := sourceRoot_kernel_fiber_volume f embed time phase direction hsplit z
        hδ hR hBroad hdir hphase htime hk
      have hvol' : volume {y : f.ker | z + y ∈ B} ≤ ENNReal.ofReal (C * δ) := by
        refine hvol.trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hPowR (by positivity)) hpowδ
          (by positivity) (by dsimp [C]; positivity)
      have hCov' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (ZLattice.covolume K) :=
        ENNReal.one_le_ofReal.mpr hCov
      exact (ENNReal.div_le_div hvol' hCov').trans_eq (div_one _)
    have hcount := hCancel _ (hCount _ (by dsimp [C]; positivity) hVolume)
    exact (not_lt_of_ge hcount) hHighRankMargin

end Erdos269Proof

end

/- Inlined local module SourceRootRelativeKernel. -/
section



/-! The pure kernel only sees the relative own-to-reference time cap. -/

namespace Erdos269Proof

open MeasureTheory
open scoped ENNReal

noncomputable def sourceRootRelativeTime {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (V : Submodule ℝ (WithLp 2 (F × G))) (time : G →ₗ[ℝ] ℝ) (own : F →ₗ[ℝ] ℝ) : V →ₗ[ℝ] ℝ :=
  time.comp (verticalProjection V) - own.comp (horizontalProjection V)

noncomputable def sourceRootPhase {F G : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (V : Submodule ℝ (WithLp 2 (F × G))) (time : G →ₗ[ℝ] ℝ) (direction : G) : V →ₗ[ℝ] G :=
  verticalProjection V - (time.comp (verticalProjection V)).smulRight direction

theorem sourceRoot_relative_kernel_split {F G : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (V : Submodule ℝ (WithLp 2 (F × G))) (time : G →ₗ[ℝ] ℝ) (own : F →ₗ[ℝ] ℝ)
    (direction : G) (y : (horizontalProjection V).ker) :
    verticalKernelIsometry V y = sourceRootRelativeTime V time own (y : V) • direction +
      sourceRootPhase V time direction (y : V) := by
  have hy : horizontalProjection V (y : V) = 0 := LinearMap.mem_ker.mp y.property
  change verticalProjection V (y : V) = _
  simp only [sourceRootRelativeTime, sourceRootPhase, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.smulRight_apply, hy, map_zero, sub_zero]
  abel

theorem sourceRoot_dense_relative_ordinary_projection {F G ι : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [Fintype ι]
    (V : Submodule ℝ (WithLp 2 (F × G))) [MeasurableSpace V] [BorelSpace V]
    (L : Submodule ℤ V) (M : Submodule ℤ (horizontalProjection V).range)
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M] [IsZLattice ℝ M]
    (hmap : ∀ x ∈ L, (horizontalProjection V).rangeRestrict x ∈ M)
    (hsurj : ∀ y ∈ M, ∃ x ∈ L, (horizontalProjection V).rangeRestrict x = y)
    (embed : V →ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (hinteger : ∀ x : L, ∃ z : ι → ℤ, embed (x : V) = WithLp.toLp 2 (fun i => (z i : ℝ)))
    {B : Set V} (hconvex : Convex ℝ B) (hzero : (0 : V) ∈ B)
    (hsymmetric : ∀ x ∈ B, -x ∈ B) (hbounded : Bornology.IsBounded B)
    (hB : MeasurableSet B) (hspan : Submodule.span ℝ (B ∩ (L : Set V)) = ⊤)
    (points : Finset L) (hpoints : ∀ x ∈ points, (x : V) ∈ B)
    {T : Set (horizontalProjection V).range} (hT : MeasurableSet T) (hTfinite : volume T ≠ ∞)
    (hsupport : ∀ x ∈ B, (horizontalProjection V).rangeRestrict x ∈ T) {occupied K₀ O : ℝ}
    (hn : 0 < occupied) (hK₀ : 0 < K₀) (hdense : occupied * K₀ ≤ points.card)
    (hOrdinary : volume.real T / ZLattice.covolume M ≤ O * K₀)
    (time : G →ₗ[ℝ] ℝ) (own : F →ₗ[ℝ] ℝ) (direction : G)
    {δ R Broad Height Gap : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 0 ≤ R)
    (hBroad : 0 ≤ Broad) (hHeight : 0 ≤ Height) (hGap : 0 ≤ Gap)
    (hdir : ‖direction‖ ≤ R) (hphase : ∀ x ∈ B, ‖sourceRootPhase V time direction x‖ ≤ δ)
    (htime : ∀ x ∈ B, |sourceRootRelativeTime V time own x| ≤ Broad)
    (hHighRankMargin : ((2 + Module.finrank ℝ V : ℝ)^Module.finrank ℝ V * O) *
      ((2 * Broad + 2 * δ) * (4 * R + 4)^Module.finrank ℝ V * δ) < occupied)
    {c κ : ℝ}
    (hLineData : ∀ v : (horizontalProjection V).ker, v ≠ 0 → (v : V) ∈ L →
      ∃ heightRow gapRow : V →ₗ[ℝ] ℝ,
        heightRow (v : V) ≠ 0 ∧ gapRow (v : V) ≠ 0 ∧
        (∀ x ∈ B, |heightRow x| ≤ Height) ∧ (∀ x ∈ B, |gapRow x| ≤ Gap) ∧
        c / |heightRow (v : V)|^κ ≤ |gapRow (v : V)|)
    (hLineMargin : ∀ H g : ℝ, 0 < H → c / H^κ ≤ g →
      H ≤ ((2 + Module.finrank ℝ V : ℝ)^Module.finrank ℝ V * O) * (2 * Height) / occupied →
      g ≤ ((2 + Module.finrank ℝ V : ℝ)^Module.finrank ℝ V * O) * (2 * Gap) / occupied → False) :
    Function.Injective (horizontalProjection V) := by
  let f := (horizontalProjection V).rangeRestrict
  let toKernel : f.ker →ₗᵢ[ℝ] (horizontalProjection V).ker :=
    { toFun := fun v => ⟨v, LinearMap.mem_ker.mpr
        (congrArg Subtype.val (LinearMap.mem_ker.mp v.property))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := fun _ => rfl }
  have hinj : Function.Injective f := by
    apply sourceRoot_dense_ordinary_projection L M f hmap hsurj embed hinteger
      hconvex hzero hsymmetric hbounded hB hspan points hpoints hT hTfinite hsupport hn hK₀ hdense hOrdinary
      ((verticalKernelIsometry V).comp toKernel) (sourceRootRelativeTime V time own)
      (sourceRootPhase V time direction) direction
      (fun v => sourceRoot_relative_kernel_split V time own direction (toKernel v))
      hδ hδ1 hR hBroad hHeight hGap hdir hphase htime hHighRankMargin
    intro v hv hL
    obtain ⟨a, b, ha, hb, hA, hB, hsep⟩ :=
      hLineData (toKernel v) (fun hz => hv (toKernel.injective (hz.trans toKernel.map_zero.symm))) hL
    exact ⟨a, b, ha, hb, hA, hB, hLineMargin _ _ (abs_pos.mpr ha) hsep⟩
  intro x y hxy
  exact hinj (Subtype.ext hxy)

end Erdos269Proof

end

/- Inlined local module SourceRootBodyGeometry. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Ordinary coordinate, phase, and relative time rows of the initial root body. -/
namespace Erdos269Proof




noncomputable section

inductive SourceRootLiftRow (r : ℕ)
  | ordinary (j : Fin r)
  | residual
  | time
  | phase (j : Fin r)
  | relative

noncomputable def sourceRootLiftRow {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (period : Fin r → ℝ)
    (time : W →ₗ[ℝ] ℝ) (direction : W) (ownTime : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ) :
    SourceRootLiftRow r → WithLp 2 (EuclideanSpace ℝ (Fin r) × W) →ₗ[ℝ] ℝ :=
  let ord := (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin r)) W).toLinearMap
  let pure := (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin r)) W).toLinearMap
  let phase := pure - (time.comp pure).smulRight direction
  fun row => match row with
    | .ordinary j => (EuclideanSpace.proj j).toLinearMap.comp ord
    | .residual => (∑ j, period j • (EuclideanSpace.proj j).toLinearMap).comp ord
    | .time => time.comp pure
    | .phase j => ((EuclideanSpace.proj j).toLinearMap.comp W.subtype).comp phase
    | .relative => time.comp pure - ownTime.comp ord

theorem sourceRoot_euclideanNorm_cap {r : ℕ} (x : EuclideanSpace ℝ (Fin r)) {D : ℝ}
    (hD : 0 ≤ D) (hx : ∀ j, |x j| ≤ D) : ‖x‖ ≤ (r + 1 : ℝ) * D := by
  have hs : ‖x‖^2 ≤ (r : ℝ) * D^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _j : Fin r, D^2 := Finset.sum_le_sum (fun j _ => sq_le_sq' (neg_le_of_abs_le (hx j))
        (le_of_abs_le (hx j)))
      _ = _ := by simp
  have hr : (r : ℝ) ≤ (r + 1 : ℝ)^2 := by
    nlinarith [sq_nonneg (r : ℝ), Nat.cast_nonneg (α := ℝ) r]
  have h := hs.trans (mul_le_mul_of_nonneg_right hr (sq_nonneg D))
  rw [← mul_pow] at h
  exact le_of_sq_le_sq h (by positivity)

theorem sourceRoot_lift_body_compact {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (period : Fin r → ℝ) (time : W →ₗ[ℝ] ℝ) (direction : W)
    (ownTime : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ)
    (radius : SourceRootLiftRow r → ℝ) (hRadius : ∀ row, 0 ≤ radius row) :
    let rows := sourceRootLiftRow W period time direction ownTime
    let B := sourceRootBody rows radius
    IsCompact B ∧ Convex ℝ B ∧ (0 : WithLp 2 (EuclideanSpace ℝ (Fin r) × W)) ∈ B ∧
      (∀ x ∈ B, -x ∈ B) := by
  let rows := sourceRootLiftRow W period time direction ownTime
  let B := sourceRootBody rows radius
  refine ⟨Metric.isCompact_of_isClosed_isBounded (sourceRootBody_closed rows radius) ?_,
    sourceRootBody_convex rows radius, sourceRootBody_zero rows hRadius,
    fun x hx => sourceRootBody_symmetric rows radius hx⟩
  let A := ∑ j : Fin r, radius (.ordinary j)
  let P := ∑ j : Fin r, radius (.phase j)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun j _ => hRadius (.ordinary j))
  have hP : 0 ≤ P := Finset.sum_nonneg (fun j _ => hRadius (.phase j))
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨(r + 1 : ℝ) * A + radius .time * ‖direction‖ + (r + 1 : ℝ) * P, ?_⟩
  intro x hx
  let pure := x.snd
  let phase : W := pure - time pure • direction
  have hord (j : Fin r) : |(x.fst : EuclideanSpace ℝ (Fin r)) j| ≤ A :=
    (hx (.ordinary j)).trans (Finset.single_le_sum (fun j _ => hRadius (.ordinary j)) (Finset.mem_univ j))
  have hphase (j : Fin r) : |(phase : EuclideanSpace ℝ (Fin r)) j| ≤ P :=
    (hx (.phase j)).trans (Finset.single_le_sum (fun j _ => hRadius (.phase j)) (Finset.mem_univ j))
  have ht : |time pure| ≤ radius .time := hx .time
  have hpure : ‖pure‖ ≤ radius .time * ‖direction‖ + (r + 1 : ℝ) * P := calc
    _ = ‖time pure • direction + phase‖ := by rw [show time pure • direction + phase = pure by dsimp [phase]; abel]
    _ ≤ ‖time pure • direction‖ + ‖phase‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
        (sourceRoot_euclideanNorm_cap (phase : EuclideanSpace ℝ (Fin r)) hP hphase)
  have hparts : ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := by
    have hs := WithLp.prod_norm_sq_eq_of_L2 x
    have h0 := mul_nonneg (norm_nonneg x.fst) (norm_nonneg x.snd)
    nlinarith only [hs, h0, norm_nonneg x, norm_nonneg x.fst, norm_nonneg x.snd]
  exact hparts.trans ((add_le_add (sourceRoot_euclideanNorm_cap x.fst hA hord) hpure).trans_eq (by ring))

theorem sourceRoot_lift_body_ordinary_dilation {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (period : Fin r → ℝ) (i : Fin r) (time : W →ₗ[ℝ] ℝ) (direction : W)
    (ownTime : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ)
    {A Y γ ε width D : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands)
    (radius : SourceRootLiftRow r → ℝ) (hD : 0 < D)
    (hCoord :
      letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      ∀ j, radius (.ordinary j) ≤ D *
      mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band j))
    (hResid : radius .residual ≤ D * width)
    {x : WithLp 2 (EuclideanSpace ℝ (Fin r) × W)}
    (hx : x ∈ sourceRootBody (sourceRootLiftRow W period time direction ownTime) radius) :
    ∃ u ∈ mainFundedOrdinaryBody period i s width,
      (fun j => (x.fst : EuclideanSpace ℝ (Fin r)) j) = D • u := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  let u : Fin r → ℝ := fun j => (x.fst : EuclideanSpace ℝ (Fin r)) j / D
  refine ⟨u, (main_funded_ordinary_body_mem period i s width u).mpr ⟨?_, ?_⟩, ?_⟩
  · intro j
    dsimp [u]
    rw [abs_div, abs_of_pos hD]
    exact (div_le_iff₀ hD).mpr ((hx (.ordinary j)).trans ((hCoord j).trans_eq (mul_comm _ _)))
  · have hlog : |∑ j, (x.fst : EuclideanSpace ℝ (Fin r)) j * period j| ≤ D * width := by
      simpa [sourceRootLiftRow, LinearMap.sum_apply, mul_comm] using (hx .residual).trans hResid
    have heq : (∑ j, u j * period j) = (∑ j, (x.fst : EuclideanSpace ℝ (Fin r)) j * period j) / D := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [u]
      ring
    rw [heq, abs_div, abs_of_pos hD]
    exact (div_le_iff₀ hD).mpr (hlog.trans_eq (mul_comm _ _))
  · funext j
    change _ = D * ((x.fst : EuclideanSpace ℝ (Fin r)) j / D)
    field_simp [hD.ne']

theorem sourceRoot_lift_body_time_phase {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (V : Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin r) × W))) (period : Fin r → ℝ)
    (time : W →ₗ[ℝ] ℝ) (direction : W) (ownTime : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ)
    (radius : SourceRootLiftRow r → ℝ) {δ₀ : ℝ} (hδ : 0 ≤ δ₀)
    (hPhase : ∀ i, radius (.phase i) ≤ δ₀)
    (x : V) (hx : (x : WithLp 2 (EuclideanSpace ℝ (Fin r) × W)) ∈
      sourceRootBody (sourceRootLiftRow W period time direction ownTime) radius) :
    |time (verticalProjection V x)| ≤ radius .time ∧
      |sourceRootRelativeTime V time ownTime x| ≤ radius .relative ∧
      ‖sourceRootPhase V time direction x‖ ≤ (r + 1 : ℝ) * δ₀ := by
  refine ⟨hx .time, hx .relative, ?_⟩
  exact sourceRoot_euclideanNorm_cap
    (sourceRootPhase V time direction x : EuclideanSpace ℝ (Fin r)) hδ
    (fun j => (hx (.phase j)).trans (hPhase j))

end

end Erdos269Proof

end

/- Inlined local module SourceRootWitnessRows. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Exact crossing rows and protected zero-own witnesses for the initial enclosure. -/
namespace Erdos269Proof




noncomputable section

noncomputable def sourceRootProtectedRadius {r : ℕ} {A Y γ ε : ℝ} {bands : ℕ}
    (i : Fin r) (s : MainFundedChart i A Y γ ε bands) (width : ℝ) : SourceRootLiftRow r → ℝ
  | .ordinary j =>
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    2 * (mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band j) : ℝ)
  | .residual => 2 * width
  | _ => 0

theorem sourceRoot_protected_witness_rows {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (period : Fin r → ℝ) (i : Fin r) {A Y γ ε width : ℝ} {bands : ℕ}
    (s : MainFundedChart i A Y γ ε bands)
    (time : W →ₗ[ℝ] ℝ) (direction : W) {z : Fin r → ℤ}
    (hz : z ∈ mainFundedZeroOwn period i s width) :
    sourceRootOwnProjection (SourceRootOwnReal.integerOwn i W) (sourceRootProtect i W z) = 0 ∧
    sourceRootSignedLift i W (sourceRootProtect i W z) ∈
      sourceRootBody (sourceRootLiftRow W period time direction (SourceRootOwnReal.ordinaryTime i (period i)))
        (sourceRootProtectedRadius i s width) := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨hcoord, hi, hlog⟩ := (main_funded_zero_own_mem period i s width z).mp hz
  refine ⟨SourceRootOwnReal.protect_projection i W z hi, ?_⟩
  rw [sourceRootSignedLift_protect]
  intro row
  cases row with
  | ordinary j =>
    change |(z j : ℝ)| ≤ 2 * (mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band j) : ℝ)
    exact_mod_cast hcoord j
  | residual =>
    simpa [sourceRootProtectedRadius, sourceRootLiftRow, LinearMap.sum_apply, mainLogRow,
      integerEuclideanCast_apply, mul_comm] using hlog
  | time =>
    change |time 0| ≤ 0
    simp
  | phase j =>
    change |((0 - time 0 • direction : W) : EuclideanSpace ℝ (Fin r)) j| ≤ 0
    simp
  | relative =>
    change |time 0 - (-period i * (z i : ℝ))| ≤ 0
    simp [hi]

theorem sourceRoot_relative_witness_cap {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (period : Fin r → ℝ) (i : Fin r) (time : W →ₗ[ℝ] ℝ) (direction : W)
    (z : MainComplement (Fin r) i → ℤ) (x : witnessIntegerLattice W) (h : ℤ)
    {H δ : ℝ} (hpi : 0 ≤ period i) (hh : |(h : ℝ)| ≤ H)
    (hbase : |period i * ((x : W) : EuclideanSpace ℝ (Fin r)) i - time (x : W)| ≤ δ) :
    |sourceRootLiftRow W period time direction (SourceRootOwnReal.ordinaryTime i (period i)) .relative
      (sourceRootSignedLift i W ((z, SourceRootOwnReal.integerOwn i W x + h), x))| ≤ period i * H + δ := by
  rw [sourceRootSignedLift_apply]
  change |time (x : W) - (-period i * (mainSignedOrdinaryLift i z
    (SourceRootOwnReal.integerOwn i W x + h) i : ℝ))| ≤ _
  rw [main_signed_ordinary_lift_own, Int.cast_neg, mul_neg, neg_mul, neg_neg, abs_sub_comm]
  exact sourceRootBody_relative_bound (by rw [Int.cast_add, SourceRootOwnReal.integerOwn_cast])
    hpi hh hbase

theorem sourceRoot_actual_crossing_log_row {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (period : Fin r → ℝ) (ref i : Fin r) {A Y γ ε low high length : ℝ} {bands : ℕ}
    (s : MainFundedChart i A Y γ ε bands)
    (step : MainRowReturn (MainComplement (Fin r) i) (Fin r → ℤ))
    (hStep : MainFundedReturnSpec period ref i A Y γ ε low high length bands s step)
    (time : W →ₗ[ℝ] ℝ) (direction : W) (ownTime : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ)
    (θ : ℝ) (m n : ℤ) (hm : 0 ≤ m) (x : witnessIntegerLattice W)
    (z : MainComplement (Fin r) i → ℤ)
    (hz :
      letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      z ∈ mainCrossingSet (fun j : MainComplement (Fin r) i => period j) s.box
      (period i) θ step.source (step.clock i) m n) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    let center := θ + (mainLogRow (fun j : MainComplement (Fin r) i => period j) step.source +
      period i * (step.clock i : ℝ)) / 2
    |sourceRootLiftRow W period time direction ownTime .residual
      (sourceRootSignedLift i W ((z, n), x)) - (m : ℝ) * center| ≤ (m : ℝ) * step.width / 2 := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  simpa [sourceRootLiftRow, sourceRootSignedLift_apply, integerEuclideanCast_apply,
    LinearMap.sum_apply, mainLogRow, mul_comm] using
    main_funded_crossing_log_center period ref i s step hStep θ m n hm z hz

theorem sourceRoot_actual_crossing_capped_row {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (period : Fin r → ℝ) (i : Fin r)
    {A Y γ ε : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands)
    (step : MainRowReturn (MainComplement (Fin r) i) (Fin r → ℤ))
    (time : W →ₗ[ℝ] ℝ) (direction : W) (ownTime : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ)
    (θ : ℝ) (m n : ℤ) (hm : 0 ≤ m) (x : witnessIntegerLattice W)
    (z : MainComplement (Fin r) i → ℤ)
    (hz :
      letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      z ∈ mainCrossingSet (fun j : MainComplement (Fin r) i => period j) s.box
      (period i) θ step.source (step.clock i) m n)
    (j : MainComplement (Fin r) i) (k : ℕ)
    (hk : letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      s.band j = some k)
    (u : ℤ) (hu : letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      (s.box j).upper = some u) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    |sourceRootLiftRow W period time direction ownTime (.ordinary j)
      (sourceRootSignedLift i W ((z, n), x)) -
      (m : ℝ) * (((s.box j).lower + (u : ℝ)) / 2)| ≤
      (m : ℝ) * (mainFundedBandCap A Y γ ε k : ℝ) / 2 := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  rw [sourceRootSignedLift_apply]
  change |(mainSignedOrdinaryLift i z n (j : Fin r) : ℝ) -
    (m : ℝ) * (((s.box j).lower + (u : ℝ)) / 2)| ≤ _
  rw [main_signed_ordinary_lift_source i z n j]
  exact main_funded_crossing_offset_center period i s step θ m n hm z hz j k hk u hu

end

end Erdos269Proof

end

/- Inlined local module SourceRootQuantileVolume. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The early own-index quantile bounds the normalized root projection volume. -/
namespace Erdos269Proof

open MeasureTheory
open scoped Pointwise

noncomputable section


theorem sourceRoot_quantile_projection_volume {F : Type*} {r k : ℕ}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (M : Submodule ℤ F) [DiscreteTopology M] [IsZLattice ℝ M]
    {T : Set F} (hT : MeasurableSet T) (hconv : Convex ℝ T)
    (hsym : ∀ y ∈ T, -y ∈ T) (points : Finset M)
    (hpoints : ∀ y : M, (y : F) ∈ (2 : ℝ) • T → y ∈ points)
    (ordinaryMap : M → Fin r → ℤ) (hmap : Function.Injective ordinaryMap)
    (period : Fin r → ℝ) (i : Fin r) {A Y γ ε ν width L : ℝ} {bands : ℕ}
    (s : MainFundedChart i A Y γ ε bands)
    (hA : 0 ≤ A) (hY : 0 ≤ Y) (hwidth : 0 ≤ width)
    (hw : mainFundedQuantileWidth period i s ν width)
    (hL : 0 ≤ L) (hk : 0 < k) (hscale : 2 * L ≤ k)
    (hDilation : ∀ y ∈ points, ∃ u ∈ mainFundedOrdinaryBody period i s width,
      realVector (ordinaryMap y) = L • u) :
    volume.real T / ZLattice.covolume M ≤
      ((k : ℝ) ^ r * (mainFundedThreshold Y ν + 1)) *
        (mainFundedZeroOwn period i s width).card := by
  obtain ⟨hK, hKsym, hKzero⟩ := main_funded_ordinary_body_geometry period i s hA hY hwidth
  have hv := sourceRoot_ordinary_normalized_volume M hT hconv hsym points hpoints ordinaryMap hmap
    hK hKsym hKzero hL hk hscale (mainFundedOrdinary period i s width)
    (mainFundedZeroOwn period i s width) i (mainFundedOwnIndices period i s width) hDilation
    (fun z hz => (main_funded_ordinary_body_integer_mem period i s width z).mp hz)
    (main_funded_ordinary_own_mem period i s width)
    (fun a ha b hb hab => main_funded_ordinary_zero_own_diff period i s width a b ha hb hab)
  refine hv.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
  exact_mod_cast main_funded_own_indices_card period i s hw

theorem sourceRoot_quantile_zero_own_pos {r : ℕ} (period : Fin r → ℝ) (i : Fin r)
    {A Y γ ε width : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands)
    (hA : 0 ≤ A) (hY : 0 ≤ Y) (hwidth : 0 ≤ width) :
    0 < (mainFundedZeroOwn period i s width).card := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  apply Finset.card_pos.mpr
  refine ⟨0, (main_funded_zero_own_mem period i s width 0).mpr ⟨?_, rfl, ?_⟩⟩
  · intro j
    simpa only [Pi.zero_apply, abs_zero] using
      mul_nonneg (by norm_num : (0 : ℤ) ≤ 2)
        (main_funded_slab_nonneg (γ := γ) (ε := ε) hA hY (mainRowFullBand i s.band j))
  · simpa only [map_zero, abs_zero] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hwidth

end

end Erdos269Proof

end

/- Inlined local module SourceRootIntrinsicProjection. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The projection is normalized inside its own real image. -/
namespace Erdos269Proof

open MeasureTheory
open scoped ENNReal Pointwise

namespace SourceRootIntrinsic




variable {r : ℕ} {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
variable (V : Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin r) × W)))

noncomputable abbrev ordinary := (horizontalProjection V).rangeRestrict

noncomputable def lattice : Submodule ℤ (horizontalProjection V).range :=
  (sourceRootIntegralLattice W V).map ((ordinary V).restrictScalars ℤ)

theorem lattice_discrete : DiscreteTopology (lattice V) := by
  apply discrete_sublattice (lattice V) (witnessIntegerLattice (horizontalProjection V).range)
  rintro _ ⟨x, hx, rfl⟩
  exact sourceRootIntegralLattice_ordinary W V x hx

theorem lattice_full
    (hSpan : Submodule.span ℝ (sourceRootIntegralLattice W V : Set V) = ⊤) :
    letI : DiscreteTopology (lattice V) := lattice_discrete V
    IsZLattice ℝ (lattice V) := by
  letI : DiscreteTopology (lattice V) := lattice_discrete V
  constructor
  change Submodule.span ℝ ((sourceRootIntegralLattice W V).map
    ((ordinary V).restrictScalars ℤ) : Set (horizontalProjection V).range) = ⊤
  rw [Submodule.map_coe]
  change Submodule.span ℝ (ordinary V '' (sourceRootIntegralLattice W V : Set V)) = ⊤
  rw [← Submodule.map_span, hSpan, Submodule.map_top,
    LinearMap.range_eq_top.mpr (LinearMap.surjective_rangeRestrict _)]

theorem lattice_image (x : V) (hx : x ∈ sourceRootIntegralLattice W V) :
    ordinary V x ∈ lattice V := ⟨x, hx, rfl⟩

theorem lattice_lift (y : (horizontalProjection V).range) (hy : y ∈ lattice V) :
    ∃ x ∈ sourceRootIntegralLattice W V, ordinary V x = y := hy

theorem lattice_integral (y : lattice V) :
    ∃ z : Fin r → ℤ, integerEuclideanCast r z =
      (((y : (horizontalProjection V).range) : EuclideanSpace ℝ (Fin r))) := by
  obtain ⟨x, hx, hxy⟩ := lattice_lift V y y.property
  obtain ⟨z, hz⟩ := (mem_integerEuclideanLattice _).mp (sourceRootIntegralLattice_ordinary W V x hx)
  exact ⟨z, hz.symm.trans (congrArg Subtype.val hxy)⟩

noncomputable def integerCoordinates (y : lattice V) : Fin r → ℤ :=
  Classical.choose (lattice_integral V y)

theorem integerCoordinates_cast (y : lattice V) :
    integerEuclideanCast r (integerCoordinates V y) =
      (((y : (horizontalProjection V).range) : EuclideanSpace ℝ (Fin r))) :=
  Classical.choose_spec (lattice_integral V y)

theorem integerCoordinates_injective : Function.Injective (integerCoordinates V) := by
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  rw [← integerCoordinates_cast V x, ← integerCoordinates_cast V y, h]

theorem projected_body {B : Set V} (hB : IsCompact B) (hconv : Convex ℝ B)
    (hsym : ∀ x ∈ B, -x ∈ B) :
    let T := (ordinary V) '' B
    MeasurableSet T ∧ volume T ≠ ∞ ∧ Convex ℝ T ∧ (∀ y ∈ T, -y ∈ T) ∧
      ∃ points : Finset (lattice V), ∀ y : lattice V, y ∈ points ↔
        (y : (horizontalProjection V).range) ∈ (2 : ℝ) • T := by
  classical
  let T := (ordinary V) '' B
  have hT : IsCompact T := hB.image (ordinary V).continuous_of_finiteDimensional
  refine ⟨hT.isClosed.measurableSet, hT.isBounded.measure_lt_top.ne, hconv.linear_image _, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨-x, hsym x hx, map_neg _ _⟩
  · have hf : (((2 : ℝ) • T) ∩ ((lattice V).toAddSubgroup :
        Set (horizontalProjection V).range)).Finite :=
      by
        letI : DiscreteTopology (lattice V).toAddSubgroup := lattice_discrete V
        exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
          (hT.isBounded.smul₀ _) inferInstance
    have hfin : ((fun y : lattice V => (y : (horizontalProjection V).range)) ⁻¹'
        (((2 : ℝ) • T) ∩ ((lattice V).toAddSubgroup : Set (horizontalProjection V).range))).Finite :=
      hf.preimage Subtype.coe_injective.injOn
    refine ⟨hfin.toFinset, fun y => ?_⟩
    rw [Set.Finite.mem_toFinset]
    exact ⟨fun h => h.1, fun h => ⟨h, y.property⟩⟩

end SourceRootIntrinsic

end Erdos269Proof

end

/- Inlined local module OrdinaryWallSeparation. -/
section



/-! Perturbation estimates for small integer forms on model clock speeds and walls. -/

namespace Erdos269Proof

private theorem pair_form_perturbation {r : ℕ} {u v : Fin r → ℝ} {δ : ℝ}
    (hnear : ∀ i, |u i - v i| ≤ δ) (i j : Fin r) (a b : ℝ) :
    |(a * v i + b * v j) - (a * u i + b * u j)| ≤ (|a| + |b|) * δ := by
  calc
    _ = |a * (v i - u i) + b * (v j - u j)| := by congr 1; ring
    _ ≤ |a * (v i - u i)| + |b * (v j - u j)| := abs_add_le _ _
    _ ≤ |a| * δ + |b| * δ := by
      rw [abs_mul, abs_mul, abs_sub_comm (v i) _, abs_sub_comm (v j) _]
      exact add_le_add (mul_le_mul_of_nonneg_left (hnear i) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hnear j) (abs_nonneg _))
    _ = _ := by ring

/-- A fixed height cap and a coordinatewise error yield bounded-height separation on the model. -/
theorem twoCoordinateSeparation_stable {r : ℕ} {u v : Fin r → ℝ} {c κ B δ : ℝ}
    (hc : 0 ≤ c) (hκ : 0 ≤ κ) (_hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (hsep : TwoCoordinateSeparation v c κ) (hnear : ∀ i, |u i - v i| ≤ δ)
    (hbudget : (B - 1) * δ ≤ c * B ^ (-κ) / 2) {i j : Fin r} (hij : i ≠ j)
    {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) (hheight : 1 + |(a : ℝ)| + |(b : ℝ)| ≤ B) :
    c * B ^ (-κ) / 2 ≤ |(a : ℝ) * u i + (b : ℝ) * u j| := by
  have hpos : 0 < 1 + |(a : ℝ)| + |(b : ℝ)| := by positivity
  have hlower : c * B ^ (-κ) ≤ |(a : ℝ) * v i + (b : ℝ) * v j| :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos hheight
      (neg_nonpos.mpr hκ)) hc).trans (hsep i j hij a b hab)
  have hsmall := (pair_form_perturbation hnear i j (a : ℝ) (b : ℝ)).trans
    (mul_le_mul_of_nonneg_right (show |(a : ℝ)| + |(b : ℝ)| ≤ B - 1 by linarith) hδ)
  have htriangle : |(a : ℝ) * v i + (b : ℝ) * v j| ≤
      |((a : ℝ) * v i + (b : ℝ) * v j) - ((a : ℝ) * u i + (b : ℝ) * u j)| +
          |(a : ℝ) * u i + (b : ℝ) * u j| := by
    simpa using (abs_sub_le ((a : ℝ) * v i + (b : ℝ) * v j) ((a : ℝ) * u i + (b : ℝ) * u j) 0)
  linarith [hsmall.trans hbudget]

theorem bounded_inverse_perturbation {x y δ m : ℝ}
    (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) (hxy : |x - y| ≤ δ) :
    |x⁻¹ - y⁻¹| ≤ δ / m ^ 2 := by
  have hx0 := hm.trans_le hx
  have hy0 := hm.trans_le hy
  have hprod : m ^ 2 ≤ x * y := by
    rw [sq]
    exact mul_le_mul hx hy hm.le hx0.le
  rw [inv_sub_inv hx0.ne' hy0.ne', abs_div, abs_of_pos (mul_pos hx0 hy0), abs_sub_comm y x]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hm _) hprod |>.trans
    (div_le_div_of_nonneg_right hxy (by positivity))

theorem PrimeLogSeparation.two_coordinate_ordinary {r : ℕ} {p : Fin r → ℕ}
    {c κ B : ℝ} (hsep : PrimeLogSeparation p c κ) (hB : 1 ≤ B)
    {i j : Fin r} (hij : i ≠ j) {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0)
    (ha : |(a : ℝ)| ≤ B) (hb : |(b : ℝ)| ≤ B) :
    c * B ^ (-κ) ≤ |(a : ℝ) * Real.log (p i) - (b : ℝ) * Real.log (p j)| := by
  let z : Fin r → ℤ := fun k => (if k = i then a else 0) - (if k = j then b else 0)
  have hz (k : Fin r) : |(z k : ℝ)| ≤ B := by
    rcases eq_or_ne k i with rfl | hi
    · simpa [z, hij] using ha
    rcases eq_or_ne k j with rfl | hj
    · simpa [z, hi] using hb
    · have : (0 : ℝ) ≤ B := by linarith
      simpa [z, hi, hj] using this
  have hzero : ∃ k, z k ≠ 0 := by
    rcases hab with h | h
    · exact ⟨i, by simpa [z, hij] using h⟩
    · exact ⟨j, by simpa [z, hij.symm] using h⟩
  have heq : primeLogForm p z = (a : ℝ) * Real.log (p i) - (b : ℝ) * Real.log (p j) := by
    simp only [primeLogForm, z, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
    simp [apply_ite, ite_mul]
  rw [← heq]
  exact hsep B hB z hz hzero

/-- An integer ray either lies on the rational coordinate slice or has a separated wall value. -/
theorem ordinary_wall_ray_separation {r : ℕ} {p : Fin r → ℕ} {u : Fin r → ℝ}
    {c κ B δ m : ℝ} (hsep : PrimeLogSeparation p c κ) (hB : 1 ≤ B) (hm : 0 < m)
    (hu : ∀ i, m ≤ u i) (hv : ∀ i, m ≤ spectralReciprocals p i)
    (hnear : ∀ i, |u i - spectralReciprocals p i| ≤ δ)
    (hbudget : 2 * B * (δ / m ^ 2) ≤ c * B ^ (-κ) / 2)
    {i j : Fin r} (hij : i ≠ j) {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0)
    (ha : |(a : ℝ)| ≤ B) (hb : |(b : ℝ)| ≤ B) :
    c * B ^ (-κ) / 2 ≤ |(a : ℝ) * (u i)⁻¹ - (b : ℝ) * (u j)⁻¹| := by
  have hclose (i : Fin r) : |(u i)⁻¹ - Real.log (p i)| ≤ δ / m ^ 2 := by
    simpa [spectralReciprocals] using bounded_inverse_perturbation hm (hu i) (hv i) (hnear i)
  have hδ : 0 ≤ δ / m ^ 2 := (abs_nonneg _).trans (hclose i)
  have hdiff : |((a : ℝ) * Real.log (p i) - (b : ℝ) * Real.log (p j)) -
      ((a : ℝ) * (u i)⁻¹ - (b : ℝ) * (u j)⁻¹)| ≤ 2 * B * (δ / m ^ 2) := by
    have h := pair_form_perturbation hclose i j (a : ℝ) (-(b : ℝ))
    simp only [neg_mul, ← sub_eq_add_neg, abs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hδ)
  have htriangle : |(a : ℝ) * Real.log (p i) - (b : ℝ) * Real.log (p j)| ≤
      |((a : ℝ) * Real.log (p i) - (b : ℝ) * Real.log (p j)) -
          ((a : ℝ) * (u i)⁻¹ - (b : ℝ) * (u j)⁻¹)| +
        |(a : ℝ) * (u i)⁻¹ - (b : ℝ) * (u j)⁻¹| := by
    simpa using (abs_sub_le ((a : ℝ) * Real.log (p i) - (b : ℝ) * Real.log (p j))
      ((a : ℝ) * (u i)⁻¹ - (b : ℝ) * (u j)⁻¹) 0)
  have hlower := hsep.two_coordinate_ordinary hB hij hab ha hb
  linarith [hdiff.trans hbudget]

end Erdos269Proof



end

/- Inlined local module SourceRootPrimeKernel. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The height and the nonzero physical pair gap of an integral pure kernel vector. -/

namespace Erdos269Proof

noncomputable def sourceRootHeightRow {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (V : Submodule ℝ (WithLp 2 (F × W))) (own : F →ₗ[ℝ] ℝ) (direction : W) (i : Fin r) : V →ₗ[ℝ] ℝ :=
  ((EuclideanSpace.proj i).toLinearMap.comp W.subtype).comp
    (verticalProjection V - (own.comp (horizontalProjection V)).smulRight direction)

noncomputable def sourceRootGapRow {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (V : Submodule ℝ (WithLp 2 (F × W))) (period : Fin r → ℝ) (i j : Fin r) : V →ₗ[ℝ] ℝ :=
  let pair : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ :=
    period i • (EuclideanSpace.proj i).toLinearMap - period j • (EuclideanSpace.proj j).toLinearMap
  (pair.comp W.subtype).comp (verticalProjection V)

theorem sourceRoot_height_row_cap {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (V : Submodule ℝ (WithLp 2 (F × W)))
    (time : W →ₗ[ℝ] ℝ) (own : F →ₗ[ℝ] ℝ) (direction : W)
    {x : V} {R Broad δ : ℝ} (hR : ‖direction‖ ≤ R)
    (htime : |sourceRootRelativeTime V time own x| ≤ Broad)
    (hphase : ‖sourceRootPhase V time direction x‖ ≤ δ) (i : Fin r) :
    |sourceRootHeightRow W V own direction i x| ≤ R * Broad + δ := by
  let G : W := sourceRootRelativeTime V time own x • direction + sourceRootPhase V time direction x
  have hG : verticalProjection V x - own (horizontalProjection V x) • direction = G := by
    dsimp [G, sourceRootRelativeTime, sourceRootPhase]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smulRight_apply, sub_smul]
    abel
  have hnorm : ‖G‖ ≤ R * Broad + δ := calc
    _ ≤ ‖sourceRootRelativeTime V time own x • direction‖ + ‖sourceRootPhase V time direction x‖ :=
      norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm R Broad]
      exact add_le_add (mul_le_mul htime hR (norm_nonneg _) ((abs_nonneg _).trans htime)) hphase
  unfold sourceRootHeightRow
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smulRight_apply]
  change |((verticalProjection V x - own (horizontalProjection V x) • direction : W) :
    EuclideanSpace ℝ (Fin r)) i| ≤ _
  rw [hG]
  have hi : |(G : EuclideanSpace ℝ (Fin r)) i| ≤ ‖(G : EuclideanSpace ℝ (Fin r))‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (G : EuclideanSpace ℝ (Fin r)) i
  exact hi.trans hnorm

theorem sourceRoot_prime_line_data {r : ℕ} {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (hr : 2 ≤ r) (p : Fin r → ℕ) {c κ : ℝ} (hc : 0 < c) (hsep : PrimeLogSeparation p c κ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (V : Submodule ℝ (WithLp 2 (F × W)))
    (L : Submodule ℤ V) (own : F →ₗ[ℝ] ℝ) (direction : W) {B : Set V} {Height Gap : ℝ}
    (hheight : ∀ x ∈ B, ∀ i, |sourceRootHeightRow W V own direction i x| ≤ Height)
    (hgap : ∀ x ∈ B, ∀ i j, |sourceRootGapRow W V (fun j => Real.log (p j)) i j x| ≤ Gap)
    (hintegral : ∀ x ∈ L, ∃ z : Fin r → ℤ, ∀ i,
      ((verticalProjection V x : W) : EuclideanSpace ℝ (Fin r)) i = z i) :
    ∀ v : (horizontalProjection V).ker, v ≠ 0 → (v : V) ∈ L →
      ∃ heightRow gapRow : V →ₗ[ℝ] ℝ,
        heightRow (v : V) ≠ 0 ∧ gapRow (v : V) ≠ 0 ∧
        (∀ x ∈ B, |heightRow x| ≤ Height) ∧ (∀ x ∈ B, |gapRow x| ≤ Gap) ∧
        c / |heightRow (v : V)|^κ ≤ |gapRow (v : V)| := by
  classical
  intro v hv hvL
  obtain ⟨z, hz⟩ := hintegral (v : V) hvL
  have hNonzero : ∃ i, z i ≠ 0 := by
    by_contra! hall
    apply hv
    apply (verticalKernelIsometry V).injective
    change verticalProjection V (v : V) = verticalProjection V (0 : V)
    rw [map_zero]
    apply Subtype.ext
    ext i
    change ((verticalProjection V (v : V) : W) : EuclideanSpace ℝ (Fin r)) i = 0
    simp only [hz, hall, Int.cast_zero]
  have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
    ⟨(⟨0, by omega⟩ : Fin r), Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r)) (fun j => |(z j : ℝ)|) hne
  have hMax (j : Fin r) : |(z j : ℝ)| ≤ |(z i : ℝ)| := hi j (Finset.mem_univ _)
  have hi₁ : (1 : ℝ) ≤ |(z i : ℝ)| := by
    obtain ⟨k, hk⟩ := hNonzero
    exact (by exact_mod_cast (show (1 : ℤ) ≤ |z k| from Int.add_one_le_iff.mpr (abs_pos.mpr hk)) :
      (1 : ℝ) ≤ |(z k : ℝ)|).trans (hMax k)
  have hzi : z i ≠ 0 := by
    intro h
    norm_num [h] at hi₁
  obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card
    (by simpa only [Fintype.card_fin] using (show 1 < r by omega)) i
  let a := sourceRootHeightRow W V own direction i
  let b := sourceRootGapRow W V (fun j => Real.log (p j)) i j
  have hv0 : horizontalProjection V (v : V) = 0 := LinearMap.mem_ker.mp v.property
  have ha : a (v : V) = (z i : ℝ) := by
    simp [a, sourceRootHeightRow, hv0, hz]
  have hb : b (v : V) = (z i : ℝ) * Real.log (p i) - (z j : ℝ) * Real.log (p j) := by
    simp [b, sourceRootGapRow, hz, mul_comm]
  have hcmp := hsep.two_coordinate_ordinary hi₁ hji.symm (Or.inl hzi) le_rfl (hMax j)
  have hsep' : c / |a (v : V)|^κ ≤ |b (v : V)| := by
    rw [ha, hb, div_eq_mul_inv, ← Real.rpow_neg (abs_nonneg _)]
    exact hcmp
  have ha' : a (v : V) ≠ 0 := ha.trans_ne (by exact_mod_cast hzi)
  exact ⟨a, b, ha', abs_pos.mp ((div_pos hc (Real.rpow_pos_of_pos (abs_pos.mpr ha') _)).trans_le hsep'),
    fun x hx => hheight x hx i, fun x hx => hgap x hx i j, hsep'⟩

theorem sourceRoot_pair_gap_cap {r : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (V : Submodule ℝ (WithLp 2 (F × W)))
    (time : W →ₗ[ℝ] ℝ) (direction : W) (period : Fin r → ℝ)
    (i j : Fin r) {x : V} {T δ Λ err : ℝ}
    (hT : |time (verticalProjection V x)| ≤ T) (hphase : ‖sourceRootPhase V time direction x‖ ≤ δ)
    (hΛi : |period i| ≤ Λ) (hΛj : |period j| ≤ Λ)
    (hErr : |period i * (direction : EuclideanSpace ℝ (Fin r)) i -
      period j * (direction : EuclideanSpace ℝ (Fin r)) j| ≤ err) :
    |sourceRootGapRow W V period i j x| ≤ T * err + 2 * Λ * δ := by
  let pair : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ :=
    period i • (EuclideanSpace.proj i).toLinearMap - period j • (EuclideanSpace.proj j).toLinearMap
  let a : W →ₗ[ℝ] ℝ := pair.comp W.subtype
  have ha (y : W) : a y = period i * (y : EuclideanSpace ℝ (Fin r)) i -
      period j * (y : EuclideanSpace ℝ (Fin r)) j := rfl
  have hsplit : verticalProjection V x =
      time (verticalProjection V x) • direction + sourceRootPhase V time direction x := by
    simp [sourceRootPhase, add_sub_cancel]
  change |a (verticalProjection V x)| ≤ _
  rw [hsplit, map_add, map_smul, smul_eq_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul, ha]
    exact mul_le_mul hT hErr (abs_nonneg _) ((abs_nonneg _).trans hT)
  · let y := sourceRootPhase V time direction x
    have hcoord (k : Fin r) : |(y : EuclideanSpace ℝ (Fin r)) k| ≤ δ := by
      have hk : |(y : EuclideanSpace ℝ (Fin r)) k| ≤ ‖(y : EuclideanSpace ℝ (Fin r))‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (y : EuclideanSpace ℝ (Fin r)) k
      exact hk.trans hphase
    change |a y| ≤ _
    rw [ha]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, two_mul, add_mul]
    exact add_le_add (mul_le_mul hΛi (hcoord i) (abs_nonneg _) ((abs_nonneg _).trans hΛi))
      (mul_le_mul hΛj (hcoord j) (abs_nonneg _) ((abs_nonneg _).trans hΛj))

end Erdos269Proof

end

/- Inlined local module SourceRootFundedDensity. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Compare the actual early quantile volume with the protected root sample. -/
namespace Erdos269Proof

open MeasureTheory
open scoped Pointwise

noncomputable section



theorem sourceRoot_funded_density_injective {r k : ℕ} (hr : 2 ≤ r) (p : Fin r → ℕ)
    {c κ : ℝ} (hc : 0 < c) (hsep : PrimeLogSeparation p c κ)
    (i : Fin r) (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (B : Set (WithLp 2 (EuclideanSpace ℝ (Fin r) × W))) (hB : IsCompact B)
    (hBconv : Convex ℝ B) (hBzero : 0 ∈ B) (hBsym : ∀ x ∈ B, -x ∈ B)
    {A Y γ ε ν width dilation : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands)
    (hA : 0 ≤ A) (hY : 0 ≤ Y) (hwidth : 0 ≤ width)
    (hq : mainFundedQuantileWidth (fun j => Real.log (p j)) i s ν width)
    (hdilation : 0 ≤ dilation) (hk : 0 < k) (hscale : 4 * dilation ≤ k)
    (hordinary : ∀ x ∈ B, ∃ u ∈ mainFundedOrdinaryBody (fun j => Real.log (p j)) i s width,
      (fun j => (x.fst : EuclideanSpace ℝ (Fin r)) j) = dilation • u)
    (sample : Finset (((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W))
    (hsample : ∀ x ∈ sample, sourceRootSignedLift i W x ∈ B)
    {occupied : ℝ} (hn : 0 < occupied)
    (hdense : occupied * (mainFundedZeroOwn (fun j => Real.log (p j)) i s width).card ≤ sample.card)
    (time : W →ₗ[ℝ] ℝ) (own : EuclideanSpace ℝ (Fin r) →ₗ[ℝ] ℝ) (direction : W)
    {δ R Broad Height Gap : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hR : 0 ≤ R)
    (hBroad : 0 ≤ Broad) (hHeight : 0 ≤ Height) (hGap : 0 ≤ Gap)
    (hdir : ‖direction‖ ≤ R) (hHeightCap : R * Broad + δ ≤ Height) :
    let V := sourceRootSpan (sourceRootSignedLift i W) B
    let O := (k : ℝ)^r * (mainFundedThreshold Y ν + 1)
    let Pack := (2 + Module.finrank ℝ V : ℝ)^Module.finrank ℝ V
    (∀ x : V, (x : WithLp 2 (EuclideanSpace ℝ (Fin r) × W)) ∈ B →
      ‖sourceRootPhase V time direction x‖ ≤ δ) →
    (∀ x : V, (x : WithLp 2 (EuclideanSpace ℝ (Fin r) × W)) ∈ B →
      |sourceRootRelativeTime V time own x| ≤ Broad) →
    (∀ x : V, (x : WithLp 2 (EuclideanSpace ℝ (Fin r) × W)) ∈ B → ∀ j l,
      |sourceRootGapRow W V (fun a => Real.log (p a)) j l x| ≤ Gap) →
    (Pack * O * ((2 * Broad + 2 * δ) * (4 * R + 4)^Module.finrank ℝ V * δ) < occupied) →
    (∀ H g : ℝ, 0 < H → c / H^κ ≤ g → H ≤ (Pack * O) * (2 * Height) / occupied →
      g ≤ (Pack * O) * (2 * Gap) / occupied → False) →
    Function.Injective (horizontalProjection V) := by
  classical
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  dsimp only
  let j := sourceRootSignedLift i W
  let V := sourceRootSpan j B
  let L := sourceRootIntegralLattice W V
  let M := SourceRootIntrinsic.lattice V
  let B' : Set V := V.subtype ⁻¹' B
  intro hphase htime hgap hlarge hline
  have hspan := sourceRoot_integral_lift_span i W B
  have hSpanL : Submodule.span ℝ (L : Set V) = ⊤ :=
    top_le_iff.mp (hspan ▸ Submodule.span_mono Set.inter_subset_right)
  letI : NormedSpace ℝ (WithLp 2 (EuclideanSpace ℝ (Fin r) × W)) :=
    WithLp.instProdNormedSpace 2 ℝ (EuclideanSpace ℝ (Fin r)) W
  letI normedV : NormedAddCommGroup V := Submodule.normedAddCommGroup V
  letI : @NormedSpace ℝ V _ normedV.toSeminormedAddCommGroup :=
    ⟨fun a x => norm_smul_le a (x : WithLp 2 (EuclideanSpace ℝ (Fin r) × W))⟩
  letI : DiscreteTopology L := sourceRootIntegralLattice_discrete W V
  letI : IsZLattice ℝ L := ⟨hSpanL⟩
  letI : DiscreteTopology M := SourceRootIntrinsic.lattice_discrete V
  letI : IsZLattice ℝ M := SourceRootIntrinsic.lattice_full V hSpanL
  have hB' : IsCompact B' :=
    V.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal.isCompact_preimage hB
  have hconv' : Convex ℝ B' := hBconv.linear_preimage _
  have hzero' : (0 : V) ∈ B' := hBzero
  have hsym' (x : V) (hx : x ∈ B') : -x ∈ B' := hBsym x hx
  let lift (q : sample) : L :=
    ⟨⟨j q.1, sourceRootSpan_mem j (hsample q.1 q.2)⟩, by
      rcases q with ⟨⟨⟨z, n⟩, x⟩, _⟩
      exact sourceRoot_signed_lift_integral i W z n x⟩
  have hLift : Function.Injective lift := by
    intro a b he
    apply Subtype.ext
    apply sourceRootSignedLift_injective i W
    exact congrArg (fun q : L => (((q : V) : WithLp 2 (EuclideanSpace ℝ (Fin r) × W)))) he
  let pts := sample.attach.map ⟨lift, hLift⟩
  have hpts : ∀ a ∈ pts, (a : V) ∈ B' := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
    exact hsample x.1 x.2
  have hptsCard : pts.card = sample.card := by simp [pts]
  obtain ⟨hT, hTfinite, hTc, hTs, projected, hprojected⟩ :=
    SourceRootIntrinsic.projected_body V hB' hconv' hsym'
  have hscale' : 2 * (2 * dilation) ≤ k := by linarith
  have hvolume := sourceRoot_quantile_projection_volume M hT hTc hTs projected
    (fun y hy => (hprojected y).mpr hy) (SourceRootIntrinsic.integerCoordinates V)
    (SourceRootIntrinsic.integerCoordinates_injective V) (fun l => Real.log (p l)) i
    s hA hY hwidth hq (by positivity : 0 ≤ 2 * dilation) hk hscale' (by
      intro y hy
      obtain ⟨v, ⟨x, hx, rfl⟩, he⟩ := (hprojected y).mp hy
      obtain ⟨u, hu, huEq⟩ := hordinary (x : WithLp 2 (EuclideanSpace ℝ (Fin r) × W)) hx
      refine ⟨u, hu, ?_⟩
      have hi (l : Fin r) : (SourceRootIntrinsic.integerCoordinates V y l : ℝ) =
          (((y : (horizontalProjection V).range) : EuclideanSpace ℝ (Fin r)) l) :=
        congrArg (fun z : EuclideanSpace ℝ (Fin r) => z l) (SourceRootIntrinsic.integerCoordinates_cast V y)
      have he' (l : Fin r) := congrArg (fun z : (horizontalProjection V).range =>
        (z : EuclideanSpace ℝ (Fin r)) l) he
      funext l
      change (SourceRootIntrinsic.integerCoordinates V y l : ℝ) = ((2 * dilation) • u) l
      rw [hi l, ← he']
      change 2 * ((x : WithLp 2 (EuclideanSpace ℝ (Fin r) × W)).fst : EuclideanSpace ℝ (Fin r)) l =
        (2 * dilation) * u l
      rw [congrFun huEq l]
      change 2 * (dilation * u l) = (2 * dilation) * u l
      ring)
  apply sourceRoot_dense_relative_ordinary_projection V L M
    (SourceRootIntrinsic.lattice_image V) (SourceRootIntrinsic.lattice_lift V)
    ((sourceRootIntegralEmbedding W).comp V.subtypeₗᵢ) (sourceRootIntegralLattice_integral W V)
    hconv' hzero' hsym' hB'.isBounded hB'.isClosed.measurableSet hspan pts hpts
    hT hTfinite (fun x hx => ⟨x, hx, rfl⟩) hn
    (by exact_mod_cast sourceRoot_quantile_zero_own_pos (fun j => Real.log (p j)) i s hA hY hwidth)
    (by simpa only [hptsCard] using hdense) hvolume time own direction
    hδ hδ1 hR hBroad hHeight hGap hdir hphase htime hlarge ?_ hline
  exact sourceRoot_prime_line_data hr p hc hsep W V L own direction
    (fun x hx j => (sourceRoot_height_row_cap W V time own direction hdir
      (htime x hx) (hphase x hx) j).trans hHeightCap)
    hgap (sourceRootIntegralLattice_pure W V)

end

end Erdos269Proof

end

/- Inlined local module SourceRootFundedSlice. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! A single actual occupied slice starts the funded root and its common chart. -/
namespace Erdos269Proof

open MeasureTheory

noncomputable section



theorem sourceRoot_funded_fixed_slice {r k : ℕ} (hr : 2 ≤ r) (p : Fin r → ℕ)
    {c κ : ℝ} (hc : 0 < c) (hsep : PrimeLogSeparation p c κ)
    (i : Fin r) (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    [IsZLattice ℝ (witnessIntegerLattice W)]
    (t : W →L[ℝ] ℝ) (direction : W) (ht : t direction = 1)
    (tube : SourceStageProspectiveTube (witnessIntegerLattice W) t direction ht)
    (bases : Finset (witnessIntegerLattice W)) (htube : tube.bases ⊆ bases)
    {A Y γ ε ν width : ℝ} {bands : ℕ} (s : MainFundedChart i A Y γ ε bands)
    (hA : 0 ≤ A) (hY : 0 ≤ Y)
    (hq : mainFundedQuantileWidth (fun j => Real.log (p j)) i s ν width)
    (θ : ℝ) (d : MainComplement (Fin r) i → ℤ) (e : ℤ)
    (labels : Finset (ℤ × ℤ)) {label : ℤ × ℤ} (hl : label ∈ labels)
    (origin scaled physical : SourceRootLiftRow r → ℝ)
    (hscaled : ∀ l, 0 ≤ scaled l) (hphysical : ∀ l, 0 ≤ physical l)
    {envelope loss : ℝ} (hcap : 1 ≤ envelope) (hLoss : 0 < loss)
    (hlabels : ∀ a ∈ labels, 0 < a.2 ∧ (a.2 : ℝ) ≤ envelope)
    {dilation δ₀ R Height Gap err Λ : ℝ}
    (hDil : 0 < dilation) (hk : 0 < k) (hscale : 4 * dilation ≤ k)
    (hδ₀ : 0 < δ₀) (hR : 0 ≤ R) (hHeight : 0 ≤ Height) (hGap : 0 ≤ Gap)
    (hdir : ‖direction‖ ≤ R)
    (hπ : ∀ j, |Real.log (p j)| ≤ Λ)
    (hErr : ∀ j l, |Real.log (p j) * (direction : EuclideanSpace ℝ (Fin r)) j -
      Real.log (p l) * (direction : EuclideanSpace ℝ (Fin r)) l| ≤ err)
    (hmesh : tube.ε * (2 + (Module.finrank ℝ (WithLp 2 (ℝ × t.toLinearMap.ker)) : ℝ) * tube.ε) ^
      Module.finrank ℝ (WithLp 2 (ℝ × t.toLinearMap.ker)) * loss < 1) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    let period := fun j : Fin r => Real.log (p j)
    let own := SourceRootOwnReal.integerOwn i W
    let timeOwn := SourceRootOwnReal.ordinaryTime i (period i)
    let row := sourceRootLiftRow W period t.toLinearMap direction timeOwn
    let protectedRadius := sourceRootProtectedRadius i s width
    let radius : SourceRootLiftRow r → ℝ := fun l => 2 * envelope^2 * scaled l +
      2 * envelope * physical l + protectedRadius l
    let B := sourceRootBody row radius
    let j := sourceRootSignedLift i W
    let V := sourceRootSpan j B
    let ownProj := sourceRootOwnProjection (ι := MainComplement (Fin r) i) own
    let H := ((V.restrictScalars ℤ).comap j).map ownProj
    let D := (H.comap (LinearMap.inl ℤ (witnessIntegerLattice W) ℤ)).toAddSubgroup.index
    let O := (k : ℝ)^r * (mainFundedThreshold Y ν + 1)
    let Pack := (2 + Module.finrank ℝ V : ℝ)^Module.finrank ℝ V
    let occupied := sourceRootFixedLabelOccupied tube.bases own
      (fun j : MainComplement (Fin r) i => period j) s.box (period i) θ d e label.1 label.2
    let δ := (r + 1 : ℝ) * δ₀
    let Broad := radius .relative
    let C (a : ℤ × ℤ) (x : witnessIntegerLattice W) :=
      mainCrossingSet (fun j : MainComplement (Fin r) i => period j) s.box (period i) θ d e a.2 (own x + a.1)
    (∀ a ∈ labels, ∀ x ∈ bases, ∀ z ∈ C a x, ∀ l,
      |row l (j (sourceRootFixedWitness own a.1 x z)) - (a.2 : ℝ) * origin l| ≤
        (a.2 : ℝ) * scaled l + physical l) →
    (tube.nominalPopulation / loss ≤ occupied.card) →
    (∀ j, radius (.ordinary j) ≤ dilation * mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band j)) →
    radius .residual ≤ dilation * width →
    (∀ j, radius (.phase j) ≤ δ₀) →
    δ ≤ 1 → R * Broad + δ ≤ Height → radius .time * err + 2 * Λ * δ ≤ Gap →
    Pack * O * ((2 * Broad + 2 * δ) * (4 * R + 4)^Module.finrank ℝ V * δ) < tube.nominalPopulation / loss →
    (∀ H g : ℝ, 0 < H → c / H^κ ≤ g →
      H ≤ (Pack * O) * (2 * Height) / (tube.nominalPopulation / loss) →
      g ≤ (Pack * O) * (2 * Gap) / (tube.nominalPopulation / loss) → False) →
    Function.Injective (horizontalProjection V) ∧ 0 < D ∧
    (D : ℝ) ≤ (2 + Module.finrank ℝ W : ℝ)^Module.finrank ℝ W * ((2 : ℝ)^Module.finrank ℝ W * loss) ∧
    (∀ y : W, (y, (0 : ℝ)) ∈ (SourceRootOwnReal.projection i W V).range) ∧
    ∃ anchor ∈ occupied, ∃ z₀ ∈ C label anchor,
      let reference := (label.2 : ℝ)⁻¹ • j (sourceRootFixedWitness own label.1 anchor z₀)
      ∀ a ∈ labels, ∀ x ∈ bases, ∀ z ∈ C a x,
        (sourceRootFixedWitness own a.1 x z, a.2) ∈ sourceRootAffineLattice V j reference := by
  classical
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  dsimp only
  let period := fun j : Fin r => Real.log (p j)
  let own := SourceRootOwnReal.integerOwn i W
  let timeOwn := SourceRootOwnReal.ordinaryTime i (period i)
  let row := sourceRootLiftRow W period t.toLinearMap direction timeOwn
  let protectedRadius := sourceRootProtectedRadius i s width
  let radius := fun l => 2 * envelope^2 * scaled l + 2 * envelope * physical l + protectedRadius l
  let B := sourceRootBody row radius
  let j := sourceRootSignedLift i W
  let V := sourceRootSpan j B
  intro hrows hdense hCoord hResid hPhase hδ₁ hHt hGap' hLarge hLine
  have hwidth : 0 < width := hq.1
  have hProtected (l : SourceRootLiftRow r) : 0 ≤ protectedRadius l := by
    cases l
    · apply mul_nonneg (by norm_num)
      exact_mod_cast main_funded_slab_nonneg (γ := γ) (ε := ε) hA hY _
    · exact mul_nonneg (by norm_num) hwidth.le
    all_goals exact le_rfl
  have hRadius (l : SourceRootLiftRow r) : 0 ≤ radius l := by
    dsimp [radius]
    have hs := hscaled l
    have hp := hphysical l
    have hz := hProtected l
    have hcap₀ : 0 ≤ envelope := zero_le_one.trans hcap
    positivity
  let K₀ := mainFundedZeroOwn period i s width
  have hProtect (z : Fin r → ℤ) (hz : z ∈ K₀) :=
    sourceRoot_protected_witness_rows W period i s t.toLinearMap direction hz
  obtain ⟨hD, hDcap, anchor, ha, z₀, hz₀, hSpan, hHoriz, ⟨sample, hcard, hsample⟩, hAffine⟩ :=
    sourceRoot_fixed_slice_anchor (witnessIntegerLattice W) t direction ht tube bases htube own
      (fun j : MainComplement (Fin r) i => period j) s.box (period i) θ d e labels j row origin scaled
      physical protectedRadius hscaled hphysical hProtected hcap hlabels hrows K₀ (sourceRootProtect i W)
      (sourceRootProtect_injective i W) (fun z hz => (hProtect z hz).1) (fun z hz => (hProtect z hz).2)
      hl hLoss hdense hmesh
  have hMass : 0 < tube.nominalPopulation / loss := by
    apply lt_of_le_of_lt _ hLarge
    have hBroad : 0 ≤ 2 * radius .relative + 2 * ((r + 1 : ℝ) * δ₀) :=
      (add_nonneg) (mul_nonneg zero_le_two (hRadius .relative)) (by positivity)
    exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hBroad (by positivity)) (by positivity))
  obtain ⟨hBc, hBconv, hBzero, hBsym⟩ :=
    sourceRoot_lift_body_compact W period t.toLinearMap direction timeOwn radius hRadius
  have hCaps (x : V) (hx : (x : WithLp 2 (EuclideanSpace ℝ (Fin r) × W)) ∈ B) :=
    sourceRoot_lift_body_time_phase W V period t.toLinearMap direction timeOwn radius hδ₀.le hPhase x hx
  have hCard : tube.nominalPopulation / loss * (K₀.card : ℝ) ≤ (sample.card : ℝ) := by
    rw [hcard, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right hdense (by positivity)
  have hOrd := sourceRoot_funded_density_injective hr p hc hsep i W B hBc hBconv hBzero hBsym
    s hA hY hwidth.le hq hDil.le hk hscale
    (fun x hx => sourceRoot_lift_body_ordinary_dilation W period i t.toLinearMap direction timeOwn
      s radius hDil hCoord hResid hx) sample hsample hMass hCard
    t.toLinearMap timeOwn direction (by positivity) hδ₁ hR (hRadius .relative) hHeight hGap hdir hHt
    (fun x hx => (hCaps x hx).2.2) (fun x hx => (hCaps x hx).2.1)
    (fun x hx j l => (sourceRoot_pair_gap_cap W V t.toLinearMap direction period j l
      (hCaps x hx).1 (hCaps x hx).2.2 (hπ j) (hπ l) (hErr j l)).trans hGap') hLarge hLine
  exact ⟨hOrd, hD, hDcap, sourceRoot_signed_horizontal_range i W V _ anchor hSpan hHoriz,
    anchor, ha, z₀, hz₀, hAffine⟩

end
end Erdos269Proof



end

/- Inlined local module SourceRootFlatCoordinates. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Integral signed ordinary and pure coordinates in one finite-index family. -/
namespace Erdos269Proof




noncomputable def sourceRootFlatCoordinates {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) :
    (((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W) →ₗ[ℤ] (Fin (r + r) → ℤ) :=
  LinearMap.pi fun j => match (finSumFinEquiv : Fin r ⊕ Fin r ≃ Fin (r + r)).symm j with
    | .inl a => ((LinearMap.proj a).comp (sourceRootSignedOrdinary i)).comp (LinearMap.fst ℤ _ _)
    | .inr a => (SourceRootOwnReal.integerOwn a W).comp (LinearMap.snd ℤ _ _)

theorem sourceRootFlatCoordinates_inl {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (z : MainComplement (Fin r) i → ℤ)
    (n : ℤ) (x : witnessIntegerLattice W) (j : Fin r) :
    sourceRootFlatCoordinates i W ((z, n), x) (finSumFinEquiv (.inl j : Fin r ⊕ Fin r)) =
      mainSignedOrdinaryLift i z n j := by
  simp only [sourceRootFlatCoordinates, LinearMap.pi_apply, Equiv.symm_apply_apply]
  rfl

theorem sourceRootFlatCoordinates_inr {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (z : MainComplement (Fin r) i → ℤ)
    (n : ℤ) (x : witnessIntegerLattice W) (j : Fin r) :
    sourceRootFlatCoordinates i W ((z, n), x) (finSumFinEquiv (.inr j : Fin r ⊕ Fin r)) =
      SourceRootOwnReal.integerOwn j W x := by
  simp only [sourceRootFlatCoordinates, LinearMap.pi_apply, Equiv.symm_apply_apply]
  rfl

theorem sourceRootFlatCoordinates_injective {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) : Function.Injective (sourceRootFlatCoordinates i W) := by
  rintro ⟨⟨z, n⟩, x⟩ ⟨⟨z', n'⟩, x'⟩ h
  apply Prod.ext
  · apply main_signed_ordinary_lift_injective i
    funext j
    change mainSignedOrdinaryLift i z n j = mainSignedOrdinaryLift i z' n' j
    rw [← sourceRootFlatCoordinates_inl i W z n x j, ← sourceRootFlatCoordinates_inl i W z' n' x' j, h]
  · apply Subtype.ext
    apply Subtype.ext
    ext j
    rw [← SourceRootOwnReal.integerOwn_cast j W x, ← SourceRootOwnReal.integerOwn_cast j W x',
      ← sourceRootFlatCoordinates_inr i W z n x j, ← sourceRootFlatCoordinates_inr i W z' n' x' j, h]

noncomputable def sourceRootFlatEmbedding {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) :
    WithLp 2 (EuclideanSpace ℝ (Fin r) × W) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (r + r)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv : Fin r ⊕ Fin r ≃ Fin (r + r))).toLinearIsometry.comp
    (sourceRootIntegralEmbedding W)

theorem sourceRootFlatEmbedding_compatible {r : ℕ} (i : Fin r)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (z : MainComplement (Fin r) i → ℤ)
    (n : ℤ) (x : witnessIntegerLattice W) :
    sourceRootFlatEmbedding W (sourceRootSignedLift i W ((z, n), x)) =
      integerEuclideanCast (r + r) (sourceRootFlatCoordinates i W ((z, n), x)) := by
  ext j
  obtain ⟨j, rfl⟩ := (finSumFinEquiv : Fin r ⊕ Fin r ≃ Fin (r + r)).surjective j
  rw [integerEuclideanCast_apply, sourceRootFlatEmbedding]
  change (sourceRootIntegralEmbedding W (sourceRootSignedLift i W ((z, n), x)))
    ((finSumFinEquiv : Fin r ⊕ Fin r ≃ Fin (r + r)).symm (finSumFinEquiv j)) = _
  rw [Equiv.symm_apply_apply]
  cases j with
  | inl j =>
    change (mainSignedOrdinaryLift i z n j : ℝ) =
      (sourceRootFlatCoordinates i W ((z, n), x) (finSumFinEquiv (.inl j : Fin r ⊕ Fin r)) : ℝ)
    rw [sourceRootFlatCoordinates_inl]
  | inr j =>
    change ((x : W) : EuclideanSpace ℝ (Fin r)) j =
      (sourceRootFlatCoordinates i W ((z, n), x) (finSumFinEquiv (.inr j : Fin r ⊕ Fin r)) : ℝ)
    rw [sourceRootFlatCoordinates_inr, SourceRootOwnReal.integerOwn_cast]

end Erdos269Proof

end

/- Inlined local module MainFilterInitialClassify. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Classify an actual early root over every allowed pure tube and fixed label. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section
namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
    (i : Fin r) (a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i)

def initialOccupied (bases : Finset (witnessIntegerLattice W)) (h m : ℤ) :
    Finset (witnessIntegerLattice W) :=
  bases.filter fun x => (G.initialTermCrossing i a m (SourceRootOwnReal.integerOwn i W x + h)).Nonempty

def InitialDenseFiber (bases : Finset (witnessIntegerLattice W))
    (labels : Finset (ℤ × ℤ)) (cap : Finset ℤ) : Prop :=
  ∀ x ∈ bases, ∀ t ∈ labels, (G.initialTermCrossing i a t.2 (SourceRootOwnReal.integerOwn i W x + t.1)).ncard ≤
    cap.card ^ (r - Module.finrank ℝ W)

def InitialRatio (bases : Finset (witnessIntegerLattice W)) (labels : Finset (ℤ × ℤ)) (M U : ℤ) : Prop :=
  ∀ x ∈ bases, ∀ x' ∈ bases, ∀ {B c u u' μ μ' : ℤ},
    B ≠ 0 → 0 ≤ μ → 0 ≤ μ' → μ < 2 * M → μ' < 2 * M → |u| ≤ U → |u'| ≤ U →
    (u + μ * c,B * μ) ∈ labels → (u' + μ' * c,B * μ') ∈ labels →
    (G.initialTermCrossing i a (B * μ) (SourceRootOwnReal.integerOwn i W x + (u + μ * c))).Nonempty →
    (G.initialTermCrossing i a (B * μ') (SourceRootOwnReal.integerOwn i W x' + (u' + μ' * c))).Nonempty →
    μ' * u = μ * u'

def InitialIndexBound (loss : ℝ) : ℝ :=
  (2 + Module.finrank ℝ W : ℝ)^Module.finrank ℝ W * ((2 : ℝ)^Module.finrank ℝ W * loss)

structure InitialDenseData (bases : Finset (witnessIntegerLattice W))
    (labels : Finset (ℤ × ℤ)) (loss : ℝ) where
  space : Submodule ℝ (WithLp 2 (EuclideanSpace ℝ (Fin r) × W))
  witnesses : Set (((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W)
  span_exact : space = Submodule.span ℝ ((sourceRootSignedLift i W) '' witnesses)
  ordinary : Function.Injective (horizontalProjection space)
  horizontal : ∀ y : W, (y, (0 : ℝ)) ∈ (SourceRootOwnReal.projection i W space).range
  anchor : ((MainComplement (Fin r) i → ℤ) × ℤ) × witnessIntegerLattice W
  m₀ : ℤ
  m₀_pos : 0 < m₀
  anchor_actual : ∃ x ∈ bases, ∃ l ∈ labels,
    ∃ z ∈ G.initialTermCrossing i a l.2 (SourceRootOwnReal.integerOwn i W x + l.1),
      anchor = sourceRootFixedWitness (SourceRootOwnReal.integerOwn i W) l.1 x z ∧ m₀ = l.2
  index_pos :
    let H := ((space.restrictScalars ℤ).comap (sourceRootSignedLift i W)).map
      (sourceRootOwnProjection (ι := MainComplement (Fin r) i) (SourceRootOwnReal.integerOwn i W))
    0 < (H.comap (LinearMap.inl ℤ (witnessIntegerLattice W) ℤ)).toAddSubgroup.index
  index_bound :
    let H := ((space.restrictScalars ℤ).comap (sourceRootSignedLift i W)).map
      (sourceRootOwnProjection (ι := MainComplement (Fin r) i) (SourceRootOwnReal.integerOwn i W))
    ((H.comap (LinearMap.inl ℤ (witnessIntegerLattice W) ℤ)).toAddSubgroup.index : ℝ) ≤
      InitialIndexBound (W := W) loss
  covers : ∀ x ∈ bases, ∀ t ∈ labels,
    ∀ z ∈ G.initialTermCrossing i a t.2 (SourceRootOwnReal.integerOwn i W x + t.1),
      (sourceRootFixedWitness (SourceRootOwnReal.integerOwn i W) t.1 x z, t.2) ∈
        sourceRootAffineLattice space (sourceRootSignedLift i W) ((m₀ : ℝ)⁻¹ • sourceRootSignedLift i W anchor)

def InitialDenseData.rangeMask {bases : Finset (witnessIntegerLattice W)} {labels : Finset (ℤ × ℤ)}
    {loss : ℝ} (R : G.InitialDenseData i a bases labels loss)
    (x : witnessIntegerLattice W) (h m : ℤ) : Prop :=
  ((x,h),m) ∈ (sourceRootAugmentProjection
    (sourceRootAffineLattice R.space (sourceRootSignedLift i W)
      ((R.m₀ : ℝ)⁻¹ • sourceRootSignedLift i W R.anchor))
    (sourceRootOwnProjection (SourceRootOwnReal.integerOwn i W))).range

def InitialDenseData.verticalPeriod {bases : Finset (witnessIntegerLattice W)} {labels : Finset (ℤ × ℤ)}
    {loss : ℝ} (R : G.InitialDenseData i a bases labels loss) (q : ℤ) : Prop :=
  (0,q) ∈ ((R.space.restrictScalars ℤ).comap (sourceRootSignedLift i W)).map
    (sourceRootOwnProjection (ι := MainComplement (Fin r) i) (SourceRootOwnReal.integerOwn i W))

def InitialDenseData.witnessBound {bases : Finset (witnessIntegerLattice W)} {labels : Finset (ℤ × ℤ)}
    {loss : ℝ} (R : G.InitialDenseData i a bases labels loss) (H : ℝ) : Prop :=
  ∀ z ∈ R.witnesses, ∀ k, |(sourceRootFlatCoordinates i W z k : ℝ)| ≤ H



theorem initial_root_classification [IsZLattice ℝ (witnessIntegerLattice W)]
    (hP : ∀ q ∈ P, q.Prime)
    (t : W →L[ℝ] ℝ) (direction : W) (ht : t direction = 1)
    (allowed : Set (SourceStageProspectiveTube (witnessIntegerLattice W) t direction ht))
    (bases : Finset (witnessIntegerLattice W)) (labels : Finset (ℤ × ℤ)) (loss : ℝ)
    {M U B MaxM : ℤ} (hM : 0 < M) (hU : 0 < U) (hB : 0 ≤ B)
    (hLabels : ∀ l ∈ labels, 0 < l.2 ∧ l.2 ≤ MaxM)
    (cap : Finset ℤ) (hCap : 0 < cap.card)
    (hBox : ∀ x ∈ bases, ∀ l ∈ labels, ∀ z ∈
      G.initialTermCrossing i a l.2 (SourceRootOwnReal.integerOwn i W x + l.1),
      (∀ k, |z k| ≤ B * l.2) ∧ ∀ k, mainSignedOrdinaryLift i z (SourceRootOwnReal.integerOwn i W x + l.1) k ∈ cap)
    (property : G.InitialDenseData i a bases labels loss → Prop)
    (hDense : ∀ tube ∈ allowed, ∀ l ∈ labels,
      tube.nominalPopulation / loss ≤ (G.initialOccupied i a tube.bases l.1 l.2).card →
        ∃ R, property R) :
    (∀ tube ∈ allowed, ∀ l ∈ labels,
      ((G.initialOccupied i a tube.bases l.1 l.2).card : ℝ) ≤ tube.nominalPopulation / loss) ∨
    G.InitialDenseFiber i a bases labels cap ∧
      (G.InitialRatio i a bases labels M U ∨
        ∃ root : SourceRootRetainedChart (fun x : witnessIntegerLattice W => (x : W))
          (fun x h m => x ∈ bases ∧ (h,m) ∈ labels) (G.initialCount i a) (r - Module.finrank ℝ W - 1),
          (root.data.period : ℝ) ≤ InitialIndexBound (W := W) loss * (4 * M * U) ∧
          root.raw.gates.length = 2 + 4 * (letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
            Fintype.card (MainComplement (Fin r) i)) ∧
          ∃ R : G.InitialDenseData i a bases labels loss,
            root.data.integrality = [InitialDenseData.rangeMask G i a R] ∧
            InitialDenseData.verticalPeriod G i a R root.data.period ∧ property R) := by
  classical
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  by_cases dense : ∃ tube ∈ allowed, ∃ l ∈ labels,
      tube.nominalPopulation / loss ≤ (G.initialOccupied i a tube.bases l.1 l.2).card
  · obtain ⟨tube,hTube,l,hL,hl⟩ := dense
    obtain ⟨R,hR⟩ := hDense tube hTube l hL hl
    let period := mainRowPeriods (fun k => (p k : ℕ))
    have hp (j : Fin r) : 0 < period j := Real.log_pos (by exact_mod_cast (hP (p j) (p j).property).one_lt)
    obtain ⟨hFiber,hResult⟩ := sourceRoot_dense_initial_choice i W R.space R.ordinary R.horizontal
      R.anchor R.m₀_pos hM hU period hp (mainFundedChartBox a.2.1) (period i * G.initialTermLogOffset i a)
      (G.returns i a.2.1).source ((G.returns i a.2.1).clock i) bases labels cap hCap hB hLabels
      R.index_pos (fun x hx l hl z hz => ⟨R.covers x hx l hl z hz, hBox x hx l hl z hz⟩)
    refine Or.inr ⟨hFiber, ?_⟩
    rcases hResult with hRatio | ⟨q,hq,hBound,root,hRoot,hGates,hMask,hPeriod⟩
    · exact Or.inl hRatio
    · have hVert : InitialDenseData.verticalPeriod G i a R root.data.period := by
        rw [hRoot, Int.toNat_of_nonneg hq.le]
        exact hPeriod
      refine Or.inr ⟨root,?_,hGates,⟨R,hMask,hVert,hR⟩⟩
      rw [hRoot]
      have hqR : (q.toNat : ℝ) = q := by exact_mod_cast Int.toNat_of_nonneg hq.le
      rw [hqR]
      let H := ((R.space.restrictScalars ℤ).comap (sourceRootSignedLift i W)).map
        (sourceRootOwnProjection (ι := MainComplement (Fin r) i) (SourceRootOwnReal.integerOwn i W))
      let D := (H.comap (LinearMap.inl ℤ (witnessIntegerLattice W) ℤ)).toAddSubgroup.index
      have hBoundR : (q : ℝ) ≤ (D : ℝ) * (4 * M * U) := by exact_mod_cast hBound
      exact hBoundR.trans (mul_le_mul_of_nonneg_right R.index_bound (by positivity))
  · exact Or.inl (fun tube hT l hL => le_of_lt (lt_of_not_ge (fun h => dense ⟨tube,hT,l,hL,h⟩)))

end MainPrimeOrientedRoster
end
end Erdos269Proof

end

/- Inlined local module SourceRootTerminalProfileAdapter. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Direct terminal roots use the same exact box cap and root-range profile as fitted terminals. -/
namespace Erdos269Proof

namespace SourceRootRetainedChart

variable {G E P : Type*} [AddCommGroup G] [AddCommGroup E] [Module ℝ E]
    [DecidableEq (SourceStageSavedMaskBase G)]
    {point : G →+ E} {domain : SourceStageDomain G} {original : G → ℤ → ℤ → ℤ} {bound : ℕ}
    (chart : SourceRootRetainedChart point domain original bound)
    {root : P → Submodule ℤ ((G × ℤ) × ℤ)}

theorem terminalChart_length_le {r : ℕ} (hraw : chart.raw.gates.length ≤ 4 * r) (hsmall : chart.rank ≤ 1) :
    chart.terminalChart.gates.length ≤ 4 * r + 2 := by
  change (chart.raw.gates ++ sourceStageBoxGates chart.data.low chart.data.high).length ≤ _
  rw [List.length_append, sourceStageBoxGates_length]
  omega

theorem raw_length_le_of_root_rows {r : ℕ} (i : Fin r)
    (hraw : chart.raw.gates.length = 2 + 4 * Fintype.card (MainComplement (Fin r) i)) :
    chart.raw.gates.length ≤ 4 * r := by
  have hcard : Fintype.card (MainComplement (Fin r) i) = r - 1 := by
    simpa only [Fintype.card_fin, Fintype.card_unique] using
      (Fintype.card_subtype_compl (fun j : Fin r => j = i))
  rw [hraw, hcard]
  have := i.isLt
  omega

theorem terminalChart_hasTerminalCertificate (i : P)
    (hMask : chart.data.integrality = [fun x h m => ((x, h), m) ∈ root i])
    (saved : Finset (SourceStageSavedMaskBase G)) :
    Nonempty (SourceStageTerminalTableCertificate point root (fun j : saved => j.1)
      (fun _ _ => chart.terminalChart)) := by
  have hAffine (g : SourceStageGate G chart.rank) (hg : g ∈ chart.raw.gates) :
      ∃ (L : E →ₗ[ℝ] ℝ) (c : ℝ), ∀ x, g.base x = L (point x) + c := by
    obtain ⟨L, hL⟩ := chart.data.linear g hg
    exact ⟨L, 0, fun x => (hL x).trans (add_zero _).symm⟩
  obtain ⟨shapes, hShapes⟩ := sourceStage_terminal_shapes_of_affine point chart.raw.gates hAffine
  have hMask' : chart.raw.masks = [fun x h m => ((x, h), m) ∈ root i] := by
    simpa only [sourceStageSeparateMasks, chart.frozen_empty, hMask, List.map_nil, List.append_nil] using chart.data.masks
  refine ⟨{
    shapes := shapes ++ sourceStageTerminalBoxShapes (G := G) chart.data.low chart.data.high
    gates_match := fun _ _ => List.rel_append hShapes
      (sourceStageTerminalBoxShapes_match point chart.data.low chart.data.high)
    masks := fun _ _ => ?_
    gated := ?_
    lower := ?_
    upper := ?_ }⟩
  · change chart.raw.masks.HasTerminalForms root (fun j : saved => j.1)
    rw [hMask']
    exact SourceStageMasks.root_hasTerminalForms root (fun j : saved => j.1) i
  · intro x h m z hold
    change z ∈ chart.raw.points x h m
    rw [chart.data.points x h m]
    apply (sourceStage_box_gates_hold chart.data.low chart.data.high z x h m).mp
    exact fun g hg => hold g (List.mem_append.mpr (Or.inr hg))
  · intro hr h m
    let j : Fin chart.rank := ⟨0, by omega⟩
    let g : SourceStageGate G chart.rank := sourceStageBoxLower chart.data.low j
    refine ⟨g, List.mem_append.mpr (Or.inr ?_), ?_⟩
    · exact List.mem_flatMap.mpr ⟨j, by simp, by simp [g]⟩
    · norm_num [g, sourceStageBoxLower]
  · intro hr h m
    let j : Fin chart.rank := ⟨0, by omega⟩
    let g : SourceStageGate G chart.rank := sourceStageBoxUpper chart.data.high j
    refine ⟨g, List.mem_append.mpr (Or.inr ?_), ?_⟩
    · exact List.mem_flatMap.mpr ⟨j, by simp, by simp [g]⟩
    · norm_num [g, sourceStageBoxUpper]

theorem rootBranch_hasProfileRegistryWithFrozen (i : P)
    (hMask : chart.data.integrality = [fun x h m => ((x, h), m) ∈ root i]) :
    chart.recursive.HasProfileRegistryWithFrozen point root ∅ [] := by
  unfold recursive
  split
  · exact chart.terminalChart_hasTerminalCertificate i hMask ∅
  · refine ⟨chart.data, chart.frozen_empty, ?_⟩
    rw [hMask]
    exact SourceStageMasks.root_hasTerminalForms root (fun j : (∅ : Finset (SourceStageSavedMaskBase G)) => j.1) i

theorem rootBranch_hasProfileRegistry (i : P)
    (hMask : chart.data.integrality = [fun x h m => ((x, h), m) ∈ root i]) :
    chart.recursive.HasProfileRegistry point root ∅ :=
  RecursiveSourceChart.HasProfileRegistryWithFrozen.base
    (chart.rootBranch_hasProfileRegistryWithFrozen i hMask)

end SourceRootRetainedChart

theorem sourceRootTerminalBasePeriod_funded_bound {G Z F : Type*}
    [AddCommGroup G] [AddCommGroup Z] [AddCommGroup F] [Module ℝ F]
    (V : Submodule ℝ F) (j : Z →ₗ[ℤ] F) (reference : F) (pureOwn : Z →ₗ[ℤ] (G × ℤ))
    {D s r : ℕ} {loss Y p : ℝ} (hs : s ≤ r)
    (hD : D = ((((V.restrictScalars ℤ).comap j).map pureOwn).comap
      (LinearMap.inl ℤ G ℤ)).toAddSubgroup.index)
    (hD0 : 0 < D) (hCap : (D : ℝ) ≤ sourceStageIndexCap s loss)
    (hLoss0 : 0 ≤ loss) (hLoss : loss ≤ Y ^ p) :
    let period := sourceRootTerminalBasePeriod
      (sourceRootAugmentProjection (sourceRootAffineLattice V j reference) pureOwn).range
    Finite (G ⧸ period) ∧
      (Nat.card (G ⧸ period) : ℝ) ≤ ((2 + (r : ℝ)) ^ r * (2 : ℝ) ^ r) * Y ^ p := by
  dsimp only
  obtain ⟨hFin, hCard⟩ := sourceRootTerminalBasePeriod_card V j reference pureOwn hD hD0
  exact ⟨hFin, by rw [hCard]; exact hCap.trans (sourceStageIndexCap_le_of_density hs hLoss hLoss0)⟩

end Erdos269Proof

end

/- Inlined local module SourceStageProfileInitialBudget. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The root period registry is indexed by the actual retained initial occurrences. -/
namespace Erdos269Proof

open scoped BigOperators Classical

theorem SourceStageMasks.HasTerminalForms.mapRoots {G P P' S : Type*} [AddCommGroup G]
    {root : P → Submodule ℤ ((G × ℤ) × ℤ)} {root' : P' → Submodule ℤ ((G × ℤ) × ℤ)}
    {saved : S → SourceStageSavedMaskBase G} {masks : SourceStageMasks G}
    (hmasks : masks.HasTerminalForms root saved) (index : P → P') (hIndex : ∀ p, root' (index p) = root p) :
    masks.HasTerminalForms root' saved := by
  intro f hf h m
  rcases hmasks f hf h m with ⟨p, h', m', he⟩ | hSaved
  · exact Or.inl ⟨index p, h', m', fun x => by rw [hIndex p]; exact he x⟩
  · exact Or.inr hSaved

theorem RecursiveSourceChart.HasProfileRegistry.mapRoots {G E P P' : Type*}
    [AddCommGroup G] [AddCommGroup E] [Module ℝ E]
    {point : G →+ E} {root : P → Submodule ℤ ((G × ℤ) × ℤ)} {root' : P' → Submodule ℤ ((G × ℤ) × ℤ)}
    {saved : Finset (SourceStageSavedMaskBase G)} {chart : RecursiveSourceChart G}
    (h : chart.HasProfileRegistry point root saved) (index : P → P') (hIndex : ∀ p, root' (index p) = root p) :
    chart.HasProfileRegistry point root' saved := by
  cases chart with
  | deferred => trivial
  | continued k raw =>
    obtain ⟨data, hmasks⟩ := h
    exact ⟨data, SourceStageMasks.HasTerminalForms.mapRoots hmasks index hIndex⟩
  | terminal k small table =>
    obtain ⟨C⟩ := h
    exact ⟨⟨C.shapes, C.gates_match, fun h m => SourceStageMasks.HasTerminalForms.mapRoots
      (C.masks h m) index hIndex, C.gated, C.lower, C.upper⟩⟩

theorem RecursiveSourceChart.HasProfileRegistryWithFrozen.mapRoots {G E P P' : Type*}
    [AddCommGroup G] [AddCommGroup E] [Module ℝ E]
    {point : G →+ E} {root : P → Submodule ℤ ((G × ℤ) × ℤ)} {root' : P' → Submodule ℤ ((G × ℤ) × ℤ)}
    {saved : Finset (SourceStageSavedMaskBase G)} {frozen : List (SourceStageFrozenGuard E)}
    {chart : RecursiveSourceChart G}
    (h : chart.HasProfileRegistryWithFrozen point root saved frozen) (index : P → P')
    (hIndex : ∀ p, root' (index p) = root p) :
    chart.HasProfileRegistryWithFrozen point root' saved frozen := by
  cases chart with
  | deferred => trivial
  | continued k raw =>
    obtain ⟨data, hfrozen, hmask⟩ := h
    exact ⟨data, hfrozen, SourceStageMasks.HasTerminalForms.mapRoots hmask index hIndex⟩
  | terminal k small table =>
    change (RecursiveSourceChart.terminal k small table).HasProfileRegistry point root' saved
    exact RecursiveSourceChart.HasProfileRegistry.mapRoots
      (RecursiveSourceChart.HasProfileRegistryWithFrozen.base h) index hIndex

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
  {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
  (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
  (domain : SourceStageDomain (witnessIntegerLattice W))
  (choices : ∀ i a, G.InitialChoice domain i a)

abbrev InitialRootProfileIndex := Σ i : Fin r, Fin ((G.initialSourceRoster domain choices i).length)

theorem initialRootProfileIndex_card :
    Fintype.card (G.InitialRootProfileIndex domain choices) ≤ sourceForcingRootCap r bands := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∑ i, (G.initialTerms i).length := Finset.sum_le_sum fun i _ =>
      List.length_filterMap_le (fun a => (choices i a).entry) (G.initialTerms i)
    _ ≤ _ := sourceForcingMain_actual_labels_bound (fun i (e : Fin r → ℤ) => e i) G.clocks G.terms
      G.clock_count (fun i => (G.term_bounds i).1) (fun i t ht => ((G.term_bounds i).2.2 t ht).1)


theorem exists_initialRootProfileRegistry_withFrozen
    {Cdensity density : ℝ}
    (hChoice : ∀ i a, a ∈ G.initialTerms i → match choices i a with
      | .retained _ chart => ∃ H : Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ),
          chart.data.integrality = [fun x h m => ((x,h),m) ∈ H] ∧
          Finite (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod H) ∧
          (Nat.card (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod H) : ℝ) ≤ Cdensity * density ∧
          chart.raw.gates.length ≤ 4 * r
      | _ => True) :
    let point : witnessIntegerLattice W →+ W := (witnessIntegerLattice W).subtype.toAddMonoidHom
    ∃ root : G.InitialRootProfileIndex domain choices → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ),
      (∀ i, Finite (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod (root i))) ∧
      (∀ i, (Nat.card (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod (root i)) : ℝ) ≤ Cdensity * density) ∧
      ∀ i t, t ∈ G.initialSourceRoster domain choices i →
        t.2.HasProfileRegistryWithFrozen point root ∅ [] ∧
        match t.2 with
        | .terminal _ _ table => ∀ h m, (table h m).gates.length ≤ 4 * r + 2
        | .continued _ chart => chart.gates.length ≤ 4 * r + 2
        | .deferred .. => True := by
  dsimp only
  let point : witnessIntegerLattice W →+ W := (witnessIntegerLattice W).subtype.toAddMonoidHom
  let K := G.InitialRootProfileIndex domain choices
  let GateValid (c : RecursiveSourceChart (witnessIntegerLattice W)) := match c with
    | .terminal _ _ table => ∀ h m, (table h m).gates.length ≤ 4 * r + 2
    | .continued _ chart => chart.gates.length ≤ 4 * r + 2
    | .deferred .. => True
  have hEach (i : Fin r) (t : ℤ × RecursiveSourceChart (witnessIntegerLattice W))
      (ht : t ∈ G.initialSourceRoster domain choices i) :
      ∃ H : Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ),
        Finite (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod H) ∧
        (Nat.card (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod H) : ℝ) ≤ Cdensity * density ∧
        t.2.HasProfileRegistryWithFrozen point (fun _ : Unit => H) ∅ [] ∧ GateValid t.2 := by
    obtain ⟨a, ha, hEntry⟩ := List.mem_filterMap.mp ht
    have hc := hChoice i a ha
    cases hEq : choices i a with
    | sparse p | ratio p | originalTerminal p => simp [InitialChoice.entry, hEq] at hEntry
    | retained early chart =>
      rw [hEq] at hc
      obtain ⟨H, hMask, hFin, hBound, hLen⟩ := hc
      have hPair : some ((-1 : ℤ)^G.physical.reversed.length * a.1 * G.initialTermSign i a, chart.recursive) =
          some t := by simpa only [hEq, InitialChoice.entry] using hEntry
      have he : chart.recursive = t.2 := congrArg Prod.snd (Option.some.inj hPair)
      refine ⟨H, hFin, hBound, ?_, ?_⟩
      · rw [← he]
        exact SourceRootRetainedChart.rootBranch_hasProfileRegistryWithFrozen (point := point) chart
          (root := fun _ : Unit => H) () hMask
      · rw [← he]
        by_cases hsmall : chart.rank ≤ 1
        · simp only [SourceRootRetainedChart.recursive, dif_pos hsmall, GateValid]
          exact fun _ _ => SourceRootRetainedChart.terminalChart_length_le (point := point) chart hLen hsmall
        · simp only [SourceRootRetainedChart.recursive, dif_neg hsmall, GateValid]
          exact hLen.trans (by omega)
  let get (j : K) := (G.initialSourceRoster domain choices j.1).get j.2
  let evidence (j : K) := hEach j.1 (get j) (List.get_mem _ _)
  let root (j : K) := (evidence j).choose
  refine ⟨root, fun j => (evidence j).choose_spec.1, fun j => (evidence j).choose_spec.2.1, ?_⟩
  intro i t ht
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp ht
  let k : K := ⟨i, j⟩
  have h := (evidence k).choose_spec.2.2
  have hRegistry := RecursiveSourceChart.HasProfileRegistryWithFrozen.mapRoots h.1 (fun _ : Unit => k)
    (root' := root) (fun _ => rfl)
  exact (congrArg (fun term : ℤ × RecursiveSourceChart (witnessIntegerLattice W) =>
    term.2.HasProfileRegistryWithFrozen point root ∅ [] ∧ GateValid term.2) hj).mp ⟨hRegistry, h.2⟩

theorem exists_initialRootProfileRegistry
    {Cdensity density : ℝ}
    (hChoice : ∀ i a, a ∈ G.initialTerms i → match choices i a with
      | .retained _ chart => ∃ H : Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ),
          chart.data.integrality = [fun x h m => ((x,h),m) ∈ H] ∧
          Finite (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod H) ∧
          (Nat.card (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod H) : ℝ) ≤ Cdensity * density ∧
          chart.raw.gates.length ≤ 4 * r
      | _ => True) :
    let point : witnessIntegerLattice W →+ W := (witnessIntegerLattice W).subtype.toAddMonoidHom
    ∃ root : G.InitialRootProfileIndex domain choices → Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ),
      (∀ i, Finite (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod (root i))) ∧
      (∀ i, (Nat.card (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod (root i)) : ℝ) ≤ Cdensity * density) ∧
      ∀ i t, t ∈ G.initialSourceRoster domain choices i →
        t.2.HasProfileRegistry point root ∅ ∧
        match t.2 with
        | .terminal _ _ table => ∀ h m, (table h m).gates.length ≤ 4 * r + 2
        | .continued _ chart => chart.gates.length ≤ 4 * r + 2
        | .deferred .. => True := by
  obtain ⟨root, hFinite, hIndex, hValid⟩ := G.exists_initialRootProfileRegistry_withFrozen domain choices hChoice
  refine ⟨root, hFinite, hIndex, fun i t hm => ?_⟩
  exact ⟨RecursiveSourceChart.HasProfileRegistryWithFrozen.base (hValid i t hm).1, (hValid i t hm).2⟩

end MainPrimeOrientedRoster

end Erdos269Proof

end

/- Inlined local module SourceStageProfileDenseRoot. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The dense root evidence supplies the exact root quotient budget for terminal coloring. -/
namespace Erdos269Proof.MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref i : Fin r}
  {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
  {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
  (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)
  {a : InitialTerm (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) i}
  {bases : Finset (witnessIntegerLattice W)} {labels : Finset (ℤ × ℤ)} {loss : ℝ}
  (R : G.InitialDenseData i a bases labels loss)

noncomputable def InitialDenseData.profileRange : Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ) :=
  (sourceRootAugmentProjection
    (sourceRootAffineLattice R.space (sourceRootSignedLift i W)
      ((R.m₀ : ℝ)⁻¹ • sourceRootSignedLift i W R.anchor))
    (sourceRootOwnProjection (ι := MainComplement (Fin r) i) (SourceRootOwnReal.integerOwn i W))).range

theorem InitialDenseData.profileRange_funded_bound
    {pExp : ℝ} (hrank : Module.finrank ℝ W ≤ r) (hLoss0 : 0 ≤ loss) (hLoss : loss ≤ Y ^ pExp) :
    Finite (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod (R.profileRange G)) ∧
      (Nat.card (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod (R.profileRange G)) : ℝ) ≤
        ((2 + (r : ℝ)) ^ r * (2 : ℝ) ^ r) * Y ^ pExp := by
  exact sourceRootTerminalBasePeriod_funded_bound R.space (sourceRootSignedLift i W)
    ((R.m₀ : ℝ)⁻¹ • sourceRootSignedLift i W R.anchor)
    (sourceRootOwnProjection (ι := MainComplement (Fin r) i) (SourceRootOwnReal.integerOwn i W))
    hrank rfl R.index_pos R.index_bound hLoss0 hLoss

theorem InitialDenseData.retained_profile_evidence
    {domain : SourceStageDomain (witnessIntegerLattice W)} {original : witnessIntegerLattice W → ℤ → ℤ → ℤ}
    {bound : ℕ} (chart : SourceRootRetainedChart (fun x : witnessIntegerLattice W => (x : W))
      domain original bound)
    (hMask : chart.data.integrality = [InitialDenseData.rangeMask G i a R])
    (hRows : chart.raw.gates.length = 2 + 4 * Fintype.card (MainComplement (Fin r) i))
    {pExp : ℝ} (hrank : Module.finrank ℝ W ≤ r) (hLoss0 : 0 ≤ loss) (hLoss : loss ≤ Y ^ pExp) :
    ∃ H : Submodule ℤ ((witnessIntegerLattice W × ℤ) × ℤ),
      chart.data.integrality = [fun x h m => ((x,h),m) ∈ H] ∧
      Finite (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod H) ∧
      (Nat.card (witnessIntegerLattice W ⧸ sourceRootTerminalBasePeriod H) : ℝ) ≤
        ((2 + (r : ℝ)) ^ r * (2 : ℝ) ^ r) * Y ^ pExp ∧
      chart.raw.gates.length ≤ 4 * r := by
  classical
  obtain ⟨hFinite, hIndex⟩ := R.profileRange_funded_bound G hrank hLoss0 hLoss
  have hLen := SourceRootRetainedChart.raw_length_le_of_root_rows
    (point := (witnessIntegerLattice W).subtype.toAddMonoidHom) chart i hRows
  exact ⟨R.profileRange G, hMask, hFinite, hIndex, hLen⟩

end Erdos269Proof.MainPrimeOrientedRoster

end

/- Inlined local module SourceRootActualEnclosure. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Uniform homogeneous centers and physical bounds for one original roster term. -/
namespace Erdos269Proof

noncomputable section




def sourceRootCappedAxis {r : ℕ} {i : Fin r} {A Y γ ε : ℝ} {bands : ℕ}
    (s : MainFundedChart i A Y γ ε bands) (j : Fin r) : Option (Fin r) :=
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  if h : j ≠ i then (s.band ⟨j,h⟩).map fun _ => j else none

noncomputable def sourceRootCrossingCenter {r : ℕ} {i : Fin r} {A Y γ ε : ℝ} {bands : ℕ}
    (period : Fin r → ℝ) (s : MainFundedChart i A Y γ ε bands)
    (step : MainRowReturn (MainComplement (Fin r) i) (Fin r → ℤ)) (θ : ℝ) :
    SourceRootLiftRow r → ℝ
  | .ordinary j =>
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    if hj : j ≠ i then
      ((s.box ⟨j,hj⟩).upper.map fun u => ((s.box ⟨j,hj⟩).lower + (u : ℝ)) / 2).getD 0
      else 0
  | .residual =>
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    θ + (mainLogRow (fun j : MainComplement (Fin r) i => period j) step.source +
      period i * (step.clock i : ℝ)) / 2
  | _ => 0

noncomputable def sourceRootCrossingScaledRadius {r : ℕ} {i : Fin r} {A Y γ ε : ℝ} {bands : ℕ}
    (s : MainFundedChart i A Y γ ε bands) (width : ℝ) : SourceRootLiftRow r → ℝ
  | .ordinary j =>
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    if h : j ≠ i then
      ((s.band ⟨j,h⟩).map fun k => (mainFundedBandCap A Y γ ε k : ℝ) / 2).getD 0 else 0
  | .residual => width / 2
  | _ => 0

noncomputable def sourceRootCrossingPhysicalRadius {r : ℕ} {i : Fin r} {A Y γ ε : ℝ} {bands : ℕ}
    (s : MainFundedChart i A Y γ ε bands) (L T P Relative : ℝ) : SourceRootLiftRow r → ℝ
  | .ordinary j =>
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    if (sourceRootCappedAxis s j).isSome then 0 else
      L * mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band j)
  | .residual => 0
  | .time => T
  | .phase _ => P
  | .relative => Relative

theorem sourceRoot_actual_enclosure_rows {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    (period : Fin r → ℝ) (ref i : Fin r) {A Y γ ε low high length : ℝ} {bands : ℕ}
    (s : MainFundedChart i A Y γ ε bands)
    (step : MainRowReturn (MainComplement (Fin r) i) (Fin r → ℤ))
    (hStep : MainFundedReturnSpec period ref i A Y γ ε low high length bands s step)
    (time : W →ₗ[ℝ] ℝ) (direction : W)
    (θ : ℝ) (m n : ℤ) (hm : 0 ≤ m) (x : witnessIntegerLattice W)
    (z : MainComplement (Fin r) i → ℤ)
    (hz :
      letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      z ∈ mainCrossingSet (fun j : MainComplement (Fin r) i => period j) s.box
      (period i) θ step.source (step.clock i) m n)
    {L T P Relative : ℝ}
    (hFree :
      letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      ∀ j : Fin r, sourceRootCappedAxis s j = none →
      |(mainSignedOrdinaryLift i z n j : ℝ)| ≤
        L * mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band j))
    (hTime : |time (x : W)| ≤ T)
    (hPhase : ∀ j, |(((x : W) - time (x : W) • direction : W) : EuclideanSpace ℝ (Fin r)) j| ≤ P)
    (hRelative : |time (x : W) - period i * n| ≤ Relative) :
    ∀ l, |sourceRootLiftRow W period time direction (SourceRootOwnReal.ordinaryTime i (period i)) l
      (sourceRootSignedLift i W ((z, n), x)) - (m : ℝ) * sourceRootCrossingCenter period s step θ l| ≤
      (m : ℝ) * sourceRootCrossingScaledRadius s step.width l +
        sourceRootCrossingPhysicalRadius s L T P Relative l := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  intro l
  cases l with
  | ordinary j =>
    by_cases hj : j = i
    · subst j
      simpa [sourceRootCrossingCenter, sourceRootCrossingScaledRadius, sourceRootCrossingPhysicalRadius,
        sourceRootCappedAxis, sourceRootLiftRow, sourceRootSignedLift_apply, integerEuclideanCast_apply] using
        hFree i (by simp [sourceRootCappedAxis])
    · let j' : MainComplement (Fin r) i := ⟨j,hj⟩
      cases hb : s.band j' with
      | none =>
        have hu : (s.box j').upper = none := by
          cases hu' : (s.box j').upper with
          | none => rfl
          | some u => simpa [hu', hb] using (s.valid j').1
        have hb' : s.band (⟨j,hj⟩ : MainComplement (Fin r) i) = none := hb
        have hu' : (s.box (⟨j,hj⟩ : MainComplement (Fin r) i)).upper = none := hu
        simpa [sourceRootCrossingCenter, sourceRootCrossingScaledRadius, sourceRootCrossingPhysicalRadius,
          sourceRootCappedAxis, sourceRootLiftRow, sourceRootSignedLift_apply, integerEuclideanCast_apply,
          hj, hb', hu'] using hFree j (by simp [sourceRootCappedAxis, hj, hb'])
      | some k =>
        have hsome : (s.box j').upper.isSome = true := by simpa [hb] using (s.valid j').1
        obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hsome
        have hb' : s.band (⟨j,hj⟩ : MainComplement (Fin r) i) = some k := hb
        have hu' : (s.box (⟨j,hj⟩ : MainComplement (Fin r) i)).upper = some u := hu
        simpa [sourceRootCrossingCenter, sourceRootCrossingScaledRadius, sourceRootCrossingPhysicalRadius,
          sourceRootCappedAxis, hj, hb', hu', mul_div_assoc] using
          sourceRoot_actual_crossing_capped_row W period i s step time direction
            (SourceRootOwnReal.ordinaryTime i (period i)) θ m n hm x z hz j' k hb u hu
  | residual =>
    simpa only [sourceRootCrossingCenter, sourceRootCrossingScaledRadius, sourceRootCrossingPhysicalRadius,
      (add_zero), mul_div_assoc] using
      sourceRoot_actual_crossing_log_row W period ref i s step hStep time direction
        (SourceRootOwnReal.ordinaryTime i (period i)) θ m n hm x z hz
  | time =>
    simpa [sourceRootLiftRow, sourceRootSignedLift_apply, sourceRootCrossingCenter,
      sourceRootCrossingScaledRadius, sourceRootCrossingPhysicalRadius] using hTime
  | phase j =>
    simpa [sourceRootLiftRow, sourceRootSignedLift_apply, sourceRootCrossingCenter,
      sourceRootCrossingScaledRadius, sourceRootCrossingPhysicalRadius] using hPhase j
  | relative =>
    rw [sourceRootSignedLift_apply]
    change |time (x : W) - (-period i * (mainSignedOrdinaryLift i z n i : ℝ)) - (m : ℝ) * 0| ≤
      (m : ℝ) * 0 + Relative
    simpa only [main_signed_ordinary_lift_own, Int.cast_neg, mul_neg, neg_mul, neg_neg,
      mul_zero, sub_zero, zero_add] using hRelative

theorem sourceRoot_actual_enclosure_radii {r : ℕ} (i : Fin r) {A Y γ ε width : ℝ} {bands : ℕ}
    (s : MainFundedChart i A Y γ ε bands) (hA : 0 ≤ A) (hY : 0 ≤ Y) (hwidth : 0 ≤ width)
    {L T P Relative envelope : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hP : 0 ≤ P)
    (hRelative : 0 ≤ Relative) (hcap : 1 ≤ envelope) :
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    let scaled := sourceRootCrossingScaledRadius s width
    let physical := sourceRootCrossingPhysicalRadius s L T P Relative
    let radius : SourceRootLiftRow r → ℝ := fun l => 2 * envelope^2 * scaled l + 2 * envelope * physical l +
      sourceRootProtectedRadius i s width l
    let dilation : ℝ := envelope^2 + 2 * envelope * L + 2
    (∀ l, 0 ≤ scaled l) ∧ (∀ l, 0 ≤ physical l) ∧
    (∀ j, radius (.ordinary j) ≤ dilation * mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band j)) ∧
    radius .residual ≤ dilation * width ∧ radius .time = 2 * envelope * T ∧
    (∀ j, radius (.phase j) = 2 * envelope * P) ∧ radius .relative = 2 * envelope * Relative := by
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  dsimp only
  let cap (j : Fin r) : ℝ := mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band j)
  have hCap (j : Fin r) : 0 ≤ cap j := by
    change (0 : ℝ) ≤ (mainFundedSlabRadius A Y γ ε (mainRowFullBand i s.band j) : ℝ)
    exact_mod_cast main_funded_slab_nonneg (γ := γ) (ε := ε) hA hY (mainRowFullBand i s.band j)
  have hOrdScaled (j : Fin r) :
      sourceRootCrossingScaledRadius s width (.ordinary j) = 0 ∨
      sourceRootCrossingScaledRadius s width (.ordinary j) = cap j / 2 := by
    by_cases hj : j = i
    · left
      simp [sourceRootCrossingScaledRadius, hj]
    · cases hb : s.band (⟨j,hj⟩ : MainComplement (Fin r) i) with
      | none =>
        left
        simp [sourceRootCrossingScaledRadius, hj, hb]
      | some k =>
        right
        simp [sourceRootCrossingScaledRadius, hj, cap, mainRowFullBand, hb, mainFundedSlabRadius]
  have hPhys (j : Fin r) :
      sourceRootCrossingPhysicalRadius s L T P Relative (.ordinary j) = 0 ∨
      sourceRootCrossingPhysicalRadius s L T P Relative (.ordinary j) = L * cap j := by
    simp only [sourceRootCrossingPhysicalRadius]
    split_ifs <;> simp [cap]
  have hcap₀ : 0 ≤ envelope := zero_le_one.trans hcap
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    cases l
    case ordinary j =>
      rcases hOrdScaled j with h | h
      · exact h.ge
      · rw [h]
        exact div_nonneg (hCap j) (by norm_num)
    case residual => exact div_nonneg hwidth (by norm_num)
    all_goals exact le_rfl
  · intro l
    cases l
    case ordinary j =>
      rcases hPhys j with h | h
      · exact h.ge
      · rw [h]
        exact mul_nonneg hL (hCap j)
    case residual => exact le_rfl
    case time => exact hT
    case phase => exact hP
    case relative => exact hRelative
  · intro j
    have hcapPos := hCap j
    have h₁ := mul_nonneg (sq_nonneg envelope) hcapPos
    have h₂ := mul_nonneg (mul_nonneg hcap₀ hL) hcapPos
    change _ + _ + 2 * cap j ≤ (envelope^2 + 2 * envelope * L + 2) * cap j
    rcases hOrdScaled j with hs | hs <;> rcases hPhys j with hp | hp <;> rw [hs, hp] <;>
      nlinarith only [h₁, h₂]
  · simp only [sourceRootCrossingScaledRadius, sourceRootCrossingPhysicalRadius, sourceRootProtectedRadius]
    nlinarith only [mul_nonneg (mul_nonneg hcap₀ hL) hwidth]
  · simp [sourceRootCrossingScaledRadius, sourceRootCrossingPhysicalRadius, sourceRootProtectedRadius]
  · intro j
    simp [sourceRootCrossingScaledRadius, sourceRootCrossingPhysicalRadius, sourceRootProtectedRadius]
  · simp [sourceRootCrossingScaledRadius, sourceRootCrossingPhysicalRadius, sourceRootProtectedRadius]

end
end Erdos269Proof

end

/- Inlined local module SourceRootHeight. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Bounded sections for the image of a bounded integer root projection. -/

namespace Erdos269Proof

open Matrix

theorem sourceRoot_bounded_image_section {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ i j, |(A i j : ℝ)| ≤ B) :
    ∃ r ≤ m, ∃ imageBasis : Module.Basis (Fin r) ℤ A.mulVecLin.range,
      ∃ sectionMap : A.mulVecLin.range →ₗ[ℤ] (Fin n → ℤ),
        A.mulVecLin.rangeRestrict.comp sectionMap = LinearMap.id ∧
        (∀ i j, |(sectionMap (imageBasis i) j : ℝ)| ≤
          integerMatrixRepresentativeBound n r (integerImageMatrixBound m n r B) 1) ∧
        (∀ i j, |((imageBasis i : Fin m → ℤ) j : ℝ)| ≤ integerImageBasisBound m n B) := by
  obtain ⟨r, hr, imageBasis, hImage⟩ := bounded_integer_matrix_image_basis A hB hA
  let K : ℝ := integerImageBasisBound m n B
  have hK : 0 ≤ K := by
    change (0 : ℝ) ≤ (integerImageBasisBound m n B : ℝ)
    exact_mod_cast generatedLatticeBasisBound_nonnegative m n (Int.ceil_nonneg hB)
  have hImageReal : ∀ i j, |((imageBasis i : Fin m → ℤ) j : ℝ)| ≤ K := by
    intro i j
    change |((imageBasis i : Fin m → ℤ) j : ℝ)| ≤ (integerImageBasisBound m n B : ℝ)
    exact_mod_cast hImage i j
  let Q := integerImageCoordinateMatrix A imageBasis
  have hQ : ∀ i j, |(Q i j : ℝ)| ≤ integerImageMatrixBound m n r B :=
    fun i j => integer_image_coordinate_matrix_bound A imageBasis hB hK hA hImageReal i j
  have hBQ : 0 ≤ integerImageMatrixBound m n r B := by
    change 0 ≤ (Nat.factorial r : ℝ) * ((m : ℝ) * K ^ 2 + m * K * B) ^ r
    positivity
  obtain ⟨S, hS, hSBound⟩ := bounded_integer_matrix_section Q
    (integerImageCoordinateMatrix_surjective A imageBasis) hBQ hQ
  let sectionMap := S.comp imageBasis.equivFun.toLinearMap
  refine ⟨r, hr, imageBasis, sectionMap, ?_, ?_, hImageReal⟩
  · apply LinearMap.ext
    intro x
    apply imageBasis.equivFun.injective
    change integerImageCoordinateMap A imageBasis (S (imageBasis.equivFun x)) =
      imageBasis.equivFun x
    rw [← integerImageCoordinateMatrix_map]
    exact LinearMap.congr_fun hS _
  · intro i j
    have hi : imageBasis.equivFun (imageBasis i) = Pi.basisFun ℤ (Fin r) i := by
      funext j
      simp [Module.Basis.equivFun_self, Pi.basisFun_apply, Pi.single_apply, eq_comm]
    change |(S (imageBasis.equivFun (imageBasis i)) j : ℝ)| ≤ _
    rw [hi]
    simpa only [Fintype.card_fin] using hSBound i j

theorem sourceRoot_projected_section_height_polynomial (m n r : ℕ) :
    PolynomialUpperBound (fun B =>
      integerMatrixRepresentativeBound n r (integerImageMatrixBound m n r B) 1) :=
  (integerMatrixRepresentativeBound_polynomial n r).comp
    (integerImageMatrixBound_polynomial m n r)

/-- Extending an image section in the intrinsic pure coordinates uses one
denominator, independent of the actual multiplier and offset. -/
noncomputable def sourceRootRationalSection {H κ : Type*} [AddCommGroup H]
    (image : Submodule ℤ H) (sectionMap : image →ₗ[ℤ] (κ → ℤ)) (D : ℤ)
    (hD : ∀ y : H, D • y ∈ image) : H →ₗ[ℤ] (κ → ℚ) :=
  (D : ℚ)⁻¹ • ((integerVectorRatCast κ).comp
    (sectionMap.comp ((D • (LinearMap.id : H →ₗ[ℤ] H)).codRestrict image hD)))

theorem sourceRootRationalSection_exact {H κ : Type*} [AddCommGroup H]
    (image : Submodule ℤ H) (sectionMap : image →ₗ[ℤ] (κ → ℤ)) {D : ℤ}
    (hD0 : D ≠ 0) (hD : ∀ y : H, D • y ∈ image) (y : image) :
    sourceRootRationalSection image sectionMap D hD (y : H) =
      integerVectorRatCast κ (sectionMap y) := by
  have hzero : (D : ℚ) ≠ 0 := by exact_mod_cast hD0
  change (D : ℚ)⁻¹ • integerVectorRatCast κ (sectionMap ⟨D • (y : H), hD y⟩) =
    integerVectorRatCast κ (sectionMap y)
  rw [show (⟨D • (y : H), hD y⟩ : image) = D • y by rfl,
    map_zsmul, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, smul_smul,
    inv_mul_cancel₀ hzero, one_smul]

theorem sourceRootRationalSection_index_multiple {H : Type*} [AddCommGroup H]
    (image : Submodule ℤ H) (y : H) :
    (image.toAddSubgroup.index : ℤ) • y ∈ image := by
  change (image.toAddSubgroup.index : ℤ) • y ∈ image.toAddSubgroup
  simpa only [natCast_zsmul] using image.toAddSubgroup.nsmul_index_mem y

end Erdos269Proof

end

/- Inlined local module SourceRootAugmentedHeight. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The augmented affine lattice is generated at bounded witness height. -/

namespace Erdos269Proof

noncomputable def sourceRootRealAffineSpace {E : Type*} [AddCommGroup E] [Module ℝ E]
    (V : Submodule ℝ E) (reference : E) : Submodule ℝ (E × ℝ) :=
  V.comap ((LinearMap.fst ℝ E ℝ) - (LinearMap.snd ℝ E ℝ).smulRight reference)

theorem sourceRoot_real_augmented_span {E : Type*} [AddCommGroup E] [Module ℝ E]
    (S : Set E) (a : E) {m : ℝ} (hm : m ≠ 0) :
    sourceRootRealAffineSpace (Submodule.span ℝ S) (m⁻¹ • a) =
      Submodule.span ℝ ((fun x => (x, (0 : ℝ))) '' S ∪ {(a, m)}) := by
  let V := Submodule.span ℝ S
  let span := Submodule.span ℝ ((fun x => (x, (0 : ℝ))) '' S ∪ {(a, m)})
  apply le_antisymm
  · rintro ⟨x, t⟩ hx
    change x - t • (m⁻¹ • a) ∈ Submodule.span ℝ S at hx
    have hpure : (x - t • (m⁻¹ • a), (0 : ℝ)) ∈ span := by
      have h := Submodule.mem_map_of_mem (f := LinearMap.inl ℝ E ℝ) hx
      rw [Submodule.map_span] at h
      exact Submodule.span_mono Set.subset_union_left h
    have ha : (a, m) ∈ span :=
      Submodule.subset_span (Or.inr (Set.mem_singleton _))
    have hsum := span.add_mem hpure (span.smul_mem (t * m⁻¹) ha)
    have heq : (x - t • (m⁻¹ • a), (0 : ℝ)) + (t * m⁻¹) • (a, m) = (x, t) := by
      simp [Prod.smul_mk, smul_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hm]
    rwa [heq] at hsum
  · apply Submodule.span_le.mpr
    rintro _ (⟨z, hz, rfl⟩ | hz)
    · change z - (0 : ℝ) • (m⁻¹ • a) ∈ Submodule.span ℝ S
      rw [zero_smul, sub_zero]
      change z ∈ (Submodule.span ℝ S : Set E)
      exact Submodule.subset_span hz
    · rcases hz with rfl
      change a - m • (m⁻¹ • a) ∈ V
      rw [smul_smul, mul_inv_cancel₀ hm, one_smul, sub_self]
      exact V.zero_mem

abbrev sourceRootAppend {A : Type*} {n : ℕ} (z : Fin n → A) (m : A) :
    Fin (n + 1) → A :=
  Fin.snoc (α := fun _ => A) z m

noncomputable def sourceRootAppendEquiv (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) × ℝ where
  toFun x := (WithLp.toLp 2 (Fin.init (WithLp.ofLp x)), x (Fin.last n))
  invFun x := WithLp.toLp 2 (sourceRootAppend (WithLp.ofLp x.1) x.2)
  left_inv x := by
    apply WithLp.ofLp_injective
    exact Fin.snoc_init_self _
  right_inv x := by
    apply Prod.ext
    · exact congrArg (WithLp.toLp 2) (Fin.init_snoc _ _)
    · change sourceRootAppend (WithLp.ofLp x.1) x.2 (Fin.last n) = x.2
      simp only [sourceRootAppend, Fin.snoc_last]
  map_add' x y := rfl
  map_smul' c x := rfl

theorem sourceRootAppendEquiv_cast {n : ℕ} (z : Fin n → ℤ) (m : ℤ) :
    sourceRootAppendEquiv n (integerEuclideanCast (n + 1) (sourceRootAppend z m)) =
      (integerEuclideanCast n z, (m : ℝ)) := by
  apply Prod.ext
  · apply WithLp.ofLp_injective
    funext i
    change ((sourceRootAppend z m i.castSucc : ℤ) : ℝ) = (z i : ℝ)
    simp only [sourceRootAppend, Fin.snoc_castSucc]
  · change ((sourceRootAppend z m (Fin.last n) : ℤ) : ℝ) = (m : ℝ)
    simp only [sourceRootAppend, Fin.snoc_last]

theorem sourceRoot_augmented_witness_height {n : ℕ} (S : Set (Fin n → ℤ))
    (a : Fin n → ℤ) {m : ℤ} (hm : m ≠ 0) {H : ℝ} (hH : 0 ≤ H)
    (hS : ∀ z ∈ S, ∀ i, |(z i : ℝ)| ≤ H) (ha : ∀ i, |(a i : ℝ)| ≤ H)
    (hmHeight : |(m : ℝ)| ≤ H) :
    let augmented := (fun z => sourceRootAppend z (0 : ℤ)) '' S ∪ {sourceRootAppend a m}
    let U := integerWitnessSpace augmented
    U.map (sourceRootAppendEquiv n).toLinearMap =
      sourceRootRealAffineSpace (integerWitnessSpace S)
        ((m : ℝ)⁻¹ • integerEuclideanCast n a) ∧
    ∃ k ≤ n + 1, ∃ basis : Module.Basis (Fin k) ℤ (witnessIntegerLattice U),
      Module.finrank ℝ U = k ∧
      ∀ i j, |(((basis i : U) : EuclideanSpace ℝ (Fin (n + 1))) j)| ≤
        (witnessLatticeBasisBound (n + 1) H : ℝ) := by
  dsimp only
  let augmented := (fun z => sourceRootAppend z (0 : ℤ)) '' S ∪ {sourceRootAppend a m}
  change (integerWitnessSpace augmented).map _ = _ ∧ _
  constructor
  · unfold integerWitnessSpace
    rw [Submodule.map_span, sourceRoot_real_augmented_span _ _ (by exact_mod_cast hm)]
    congr 1
    simp only [augmented, Set.image_union, Set.image_singleton, Set.image_image]
    change (fun z => sourceRootAppendEquiv n
        (integerEuclideanCast (n + 1) (sourceRootAppend z 0))) '' S ∪
        {sourceRootAppendEquiv n (integerEuclideanCast (n + 1) (sourceRootAppend a m))} =
      (fun z => (integerEuclideanCast n z, (0 : ℝ))) '' S ∪
        {(integerEuclideanCast n a, (m : ℝ))}
    simp only [sourceRootAppendEquiv_cast, Int.cast_zero]
  · apply bounded_integer_witness_lattice_basis augmented hH
    rintro z (⟨z', hz, rfl⟩ | hz) i
    · induction i using Fin.lastCases with
      | last => simpa only [sourceRootAppend, Fin.snoc_last, Int.cast_zero, abs_zero] using hH
      | cast j => simpa only [sourceRootAppend, Fin.snoc_castSucc] using hS z' hz j
    · rcases hz with rfl
      induction i using Fin.lastCases with
      | last => simpa only [sourceRootAppend, Fin.snoc_last] using hmHeight
      | cast j => simpa only [sourceRootAppend, Fin.snoc_castSucc] using ha j

end Erdos269Proof

end
