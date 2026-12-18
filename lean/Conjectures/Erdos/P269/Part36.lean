import Conjectures.Erdos.P269.Part35
noncomputable section
/- Inlined local module OrdinaryWallQuantitativeLift. -/
section



/-! Extend the bounded wall-chart coordinates to the whole reference section. -/
namespace Erdos269Proof

noncomputable def wallChartDualExtend {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ E) (b : Module.Basis (Fin d) ℝ W) :
    (Fin d → ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  ∑ j, (ContinuousLinearMap.proj j).smulRight
    ((ContinuousLinearMap.proj j).comp
      (b.equivFunL.toContinuousLinearMap.comp W.orthogonalProjectionOnto))

section Lift

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem wallChartDualExtend_apply (W : Submodule ℝ E) (b : Module.Basis (Fin d) ℝ W)
    (y : Fin d → ℝ) (x : E) :
    wallChartDualExtend W b y x =
      ∑ j, b.equivFunL (W.orthogonalProjectionOnto x) j * y j := by
  simp [wallChartDualExtend, mul_comm]

theorem wallChartDualExtend_apply_wall (W : Submodule ℝ E) (b : Module.Basis (Fin d) ℝ W)
    (y : Fin d → ℝ) (x : W) :
    wallChartDualExtend W b y x =
      ∑ j, b.equivFunL x j * y j := by
  rw [wallChartDualExtend_apply, W.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem wallChartDualExtend_norm_le (W : Submodule ℝ E) (b : Module.Basis (Fin d) ℝ W)
    {M : ℝ} (hM : 0 ≤ M) (hchart : ‖b.equivFunL.toContinuousLinearMap‖ ≤ M) :
    ‖wallChartDualExtend W b‖ ≤ (d : ℝ) * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hcoord (j : Fin d) : |b.equivFunL (W.orthogonalProjectionOnto x) j| ≤ M * ‖x‖ := by
    calc
      _ ≤ ‖b.equivFunL (W.orthogonalProjectionOnto x)‖ := by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm
          (b.equivFunL (W.orthogonalProjectionOnto x)) j
      _ ≤ ‖b.equivFunL.toContinuousLinearMap‖ * ‖W.orthogonalProjectionOnto x‖ :=
        b.equivFunL.toContinuousLinearMap.le_opNorm _
      _ ≤ _ := mul_le_mul hchart (W.norm_orthogonalProjectionOnto_apply_le x) (norm_nonneg _) hM
  rw [Real.norm_eq_abs, wallChartDualExtend_apply]
  calc
    _ ≤ ∑ j, |b.equivFunL (W.orthogonalProjectionOnto x) j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin d, (M * ‖x‖) * ‖y‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (hcoord j)
        (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y j) (abs_nonneg _) (by positivity)
    _ = _ := by simp; ring

/-- A well-conditioned chart gives the ambient lifts for all integer interpolation nodes. -/
theorem exists_wall_grid_covector_lift_of_chart {σ ι : Type*} [Fintype σ]
    (chart : E ≃L[ℝ] (σ → ℝ)) (W : Submodule ℝ E) (b : Module.Basis (Fin d) ℝ W)
    (rays : Finset ι) (v : ι → W) (rationalCoord : ι → Fin d → ℚ)
    (hcompat : ∀ i ∈ rays, ∀ j, (rationalCoord i j : ℝ) = b.equivFunL (v i) j)
    {k : ℕ} {M A : ℝ}
    (hM : 0 ≤ M) (hchart : ‖b.equivFunL.toContinuousLinearMap‖ ≤ M)
    (hsize : (d : ℝ) * M * (k : ℝ) * ‖chart.symm.toContinuousLinearMap‖ ≤ A)
    (x : Fin d → ℕ) (hx : ∀ j, x j ≤ k) :
    ∃ base : σ → ℝ, (∀ j, |base j| ≤ A) ∧ ∀ i ∈ rays,
      (∑ j, chart (v i) j * base j) = ((∑ j, rationalCoord i j * (x j : ℚ) : ℚ) : ℝ) := by
  apply exists_wall_grid_covector_lift chart (wallChartDualExtend W b) rays
    (fun i => (v i : E)) rationalCoord ?_ ?_ x hx
  · intro i hi y
    rw [wallChartDualExtend_apply_wall]
    exact Finset.sum_congr rfl fun j _ => by rw [hcompat i hi j]
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (wallChartDualExtend_norm_le W b hM hchart) (Nat.cast_nonneg k))
      (norm_nonneg _)).trans hsize

end Lift
end Erdos269Proof

end

/- Inlined local module OrdinaryWallQuantitativeReferenceChart. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Quantitative conditioning for the physical reference wall chart. -/
namespace Erdos269Proof

open Matrix MeasureTheory

variable {r : ℕ}


private theorem wall_opNorm_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [domainNormed : NormedSpace ℝ E] [NormedSpace ℝ F] (f : E →L[ℝ] F)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ x, ‖f x‖ ≤ M * ‖x‖) : ‖f‖ ≤ M :=
  f.opNorm_le_bound hM h

theorem clockWallSliceToReference_inverse_norm
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
    (ref p q : Fin r) (hu : u ∈ W) (href : u ref ≠ 0) (hp : u p ≠ 0) (hq : u q ≠ 0) :
    ‖(clockWallSliceToReference W u ref p q hu href hp hq).symm.toContinuousLinearMap‖ ≤
      1 + ‖u‖ / |u p| := by
  refine wall_opNorm_le (domainNormed := clockReferenceWallNormedSpace W u ref p q)
    (clockWallSliceToReference W u ref p q hu href hp hq).symm.toContinuousLinearMap
    (by positivity) ?_
  intro y
  exact clockWallReferenceProjection_norm u (y : EuclideanSpace ℝ (Fin r)) p

/-- Integral chart bounds carry to the physical wall with the reference distortion factor. -/
theorem clockWallSliceToReference_chart_norm {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
    (ref p q : Fin r) (hu : u ∈ W) (href : u ref ≠ 0) (hp : u p ≠ 0) (hq : u q ≠ 0)
    (b : Module.Basis (Fin d) ℝ (coordinateZeroSubspace W {p, q}))
    (A : Matrix (Fin r) (Fin d) ℤ) (hAinj : Function.Injective A.mulVec)
    (hb : ∀ j, (b j : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (A.col j))
    {H : ℝ} (hH : 1 ≤ H) (hA : ∀ i j, |(A i j : ℝ)| ≤ H) :
    let F := clockWallSliceToReference W u ref p q hu href hp hq
    let bp := b.map F.toLinearEquiv
    ‖bp.equivFunL.toContinuousLinearMap‖ ≤
      wallIntegerBasisCoordinateBound r d H * (1 + ‖u‖ / |u p|) := by
  let F := clockWallSliceToReference W u ref p q hu href hp hq
  let bp := b.map F.toLinearEquiv
  refine wall_opNorm_le (domainNormed := clockReferenceWallNormedSpace W u ref p q)
    bp.equivFunL.toContinuousLinearMap (by
      exact mul_nonneg (wallIntegerBasisCoordinateBound_pos r d H).le (by positivity)) ?_
  intro x
  change ‖b.equivFunL (F.symm x)‖ ≤ _
  have hx : ‖F.symm x‖ ≤ (1 + ‖u‖ / |u p|) * ‖x‖ :=
    clockWallReferenceProjection_norm u (x : EuclideanSpace ℝ (Fin r)) p
  have hchart := wall_integer_basis_coordinate_norm_le b A hAinj hb hH hA
  calc
    _ ≤ ‖b.equivFunL.toContinuousLinearMap‖ * ‖F.symm x‖ :=
      b.equivFunL.toContinuousLinearMap.le_opNorm _
    _ ≤ wallIntegerBasisCoordinateBound r d H * ((1 + ‖u‖ / |u p|) * ‖x‖) :=
      mul_le_mul hchart hx (norm_nonneg _) (wallIntegerBasisCoordinateBound_pos r d H).le
    _ = _ := mul_assoc _ _ _ |>.symm

end Erdos269Proof

end

/- Inlined local module OrdinaryWallQuantitativeScale. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The common spectral ordinary-wall scale after transporting the integral basis. -/
namespace Erdos269Proof

open Matrix MeasureTheory

noncomputable def wallChartIntrinsicHaarConversion {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [wallInner : InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Module.Basis (Fin d) ℝ E) : ℝ :=
  coneHaarConversion b (volume : Measure E)

private theorem wallChartIntrinsicHaarConversion_mul_jump_lower {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [wallInner : InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (b : Module.Basis (Fin d) ℝ E)
    {M g jump : ℝ} (hM : 0 < M) (hchart : ‖b.equivFunL.toContinuousLinearMap‖ ≤ M)
    (hg : 0 < g) (hjump : g ≤ |jump|) :
    0 < ((Nat.factorial d : ℝ) * M ^ d)⁻¹ * g ∧
      ((Nat.factorial d : ℝ) * M ^ d)⁻¹ * g ≤ |wallChartIntrinsicHaarConversion b * jump| :=
  coneHaarConversion_mul_jump_lower b hM hchart hg hjump

/-- Bound the product of the physical wall Haar conversion and the ordinary jump. -/
theorem clockReferenceWall_volumeTimesJump_lower {r d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
    (ref p q : Fin r) (hu : u ∈ W) (href : u ref ≠ 0) (hp : u p ≠ 0) (hq : u q ≠ 0)
    (b : Module.Basis (Fin d) ℝ (coordinateZeroSubspace W {p, q}))
    (A : Matrix (Fin r) (Fin d) ℤ) (hAinj : Function.Injective A.mulVec)
    (hb : ∀ j, (b j : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (A.col j))
    {H g jump : ℝ} (hH : 1 ≤ H) (hA : ∀ i j, |(A i j : ℝ)| ≤ H)
    (hg : 0 < g) (hjump : g ≤ |jump|) :
    let F := clockWallSliceToReference W u ref p q hu href hp hq
    let bp := b.map F.toLinearEquiv
    let M := wallIntegerBasisCoordinateBound r d H * (1 + ‖u‖ / |u p|)
    let C := ((Nat.factorial d : ℝ) * M ^ d)⁻¹ * g
    0 < C ∧ C ≤ |wallChartIntrinsicHaarConversion
      (wallInner := Submodule.innerProductSpace (clockReferenceWall W u ref p q)) bp * jump| := by
  let M := wallIntegerBasisCoordinateBound r d H * (1 + ‖u‖ / |u p|)
  have hM : 0 < M := mul_pos (wallIntegerBasisCoordinateBound_pos r d H) (by positivity)
  exact wallChartIntrinsicHaarConversion_mul_jump_lower
    (wallInner := Submodule.innerProductSpace (clockReferenceWall W u ref p q))
    (M := M) _ hM
    (clockWallSliceToReference_chart_norm W u ref p q hu href hp hq b A hAinj hb hH hA) hg hjump

end Erdos269Proof

end

/- Inlined local module OrdinaryWallClockTargetQuantitative. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Norm and coefficient bounds for the measure-preserving ordinary-wall chart. -/
namespace Erdos269Proof

open Matrix MeasureTheory



section SplitBounds

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]
  [FiniteDimensional ℝ P]

theorem wallNormalSplit_norm_le (L : P →L[ℝ] ℝ) (hL : L ≠ 0) :
    ‖(wallNormalSplit L hL).toContinuousLinearMap‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  let y := (wallNormalIsometry L hL).symm x
  change ‖WithLp.ofLp y‖ ≤ 1 * ‖x‖
  rw [Prod.norm_def, one_mul, ← (wallNormalIsometry L hL).symm.norm_map x]
  exact max_le (WithLp.norm_fst_le ↥(L.ker) y) (WithLp.norm_snd_le ↥(L.ker) y)

theorem wallNormalSplit_symm_norm_le (L : P →L[ℝ] ℝ) (hL : L ≠ 0) :
    ‖(wallNormalSplit L hL).symm.toContinuousLinearMap‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun y => ?_
  change ‖(wallNormalSplit L hL).symm y‖ ≤ 2 * ‖y‖
  rw [wallNormalSplit_symm_apply]
  calc
    _ ≤ ‖y.1‖ + ‖y.2 • transverseWallUnitNormal L‖ := norm_add_le _ _
    _ = ‖y.1‖ + ‖y.2‖ := by
      rw [norm_smul, transverseWallUnitNormal_norm L hL, mul_one]
    _ ≤ ‖y‖ + ‖y‖ := by
      rw [Prod.norm_def]
      exact add_le_add (le_max_left _ _) (le_max_right _ _)
    _ = _ := (two_mul _).symm

end SplitBounds

section TargetBounds

variable {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : EuclideanSpace ℝ (Fin r))
  (ref p q : Fin r) (hwall : clockWallTargetForm W u ref p q ≠ 0)



theorem clockWallTargetSplit_norm_le :
    ‖(clockWallTargetSplit W u ref p q hwall).toContinuousLinearMap‖ ≤ 1 :=
  wallNormalSplit_norm_le _ hwall

theorem clockWallTargetSplit_symm_norm_le :
    ‖(clockWallTargetSplit W u ref p q hwall).symm.toContinuousLinearMap‖ ≤ 2 :=
  wallNormalSplit_symm_norm_le _ hwall

/-- A chart of the actual reference section in canonical product coordinates. -/
noncomputable def clockWallTargetProductChart {σ : Type*} [Fintype σ]
    (chart : clockReferenceSection W ref ≃L[ℝ] (σ → ℝ)) : ((Erdos269Proof.clockWallTargetBase W u ref p q) × ℝ) ≃L[ℝ] (σ → ℝ) :=
  (clockWallTargetSplit W u ref p q hwall).symm.trans chart

theorem clockWallTargetProductChart_split_apply {σ : Type*} [Fintype σ]
    (chart : clockReferenceSection W ref ≃L[ℝ] (σ → ℝ)) (x : clockReferenceSection W ref) :
    clockWallTargetProductChart W u ref p q hwall chart (clockWallTargetSplit W u ref p q hwall x) =
      chart x := by
  simp [clockWallTargetProductChart]

theorem clockWallTargetProductChart_bounds {σ : Type*} [Fintype σ]
    (chart : clockReferenceSection W ref ≃L[ℝ] (σ → ℝ)) :
    let productChart := clockWallTargetProductChart W u ref p q hwall chart
    ‖productChart.toContinuousLinearMap‖ ≤ 2 * ‖chart.toContinuousLinearMap‖ ∧
      ‖productChart.symm.toContinuousLinearMap‖ ≤ ‖chart.symm.toContinuousLinearMap‖ := by
  let wallProduct : NormedSpace ℝ (clockWallTargetBase W u ref p q × ℝ) :=
    @Prod.normedSpace ℝ (clockWallTargetBase W u ref p q) ℝ _ _ _
      (clockReferenceWallNormedSpace W u ref p q) _
  let e := clockWallTargetSplit W u ref p q hwall
  change ‖chart.toContinuousLinearMap.comp e.symm.toContinuousLinearMap‖ ≤ _ ∧
    ‖e.toContinuousLinearMap.comp chart.symm.toContinuousLinearMap‖ ≤ _
  constructor
  · rw [mul_comm 2]
    exact (@ContinuousLinearMap.opNorm_comp_le ℝ ℝ ℝ
      (clockWallTargetBase W u ref p q × ℝ) (clockReferenceSection W ref) (σ → ℝ)
      _ _ _ _ _ _ wallProduct _ _ _ _ _ _ _ _
      chart.toContinuousLinearMap e.symm.toContinuousLinearMap).trans
      (mul_le_mul_of_nonneg_left (clockWallTargetSplit_symm_norm_le W u ref p q hwall)
        (norm_nonneg chart.toContinuousLinearMap))
  · rw [← one_mul ‖chart.symm.toContinuousLinearMap‖]
    exact (@ContinuousLinearMap.opNorm_comp_le ℝ ℝ ℝ
      (σ → ℝ) (clockReferenceSection W ref) (clockWallTargetBase W u ref p q × ℝ)
      _ _ _ _ _ _ _ _ wallProduct _ _ _ _ _ _
      e.toContinuousLinearMap chart.symm.toContinuousLinearMap).trans
      (mul_le_mul_of_nonneg_right (clockWallTargetSplit_norm_le W u ref p q hwall)
        (norm_nonneg chart.symm.toContinuousLinearMap))

/-- A target basis transported out to the graph base pulls back to the original integral basis. -/
theorem clockWallTargetBasis_pullback {d : ℕ} (hu : u ∈ W) (hs : ∀ i, 0 < u i)
    (basis : Module.Basis (Fin d) ℝ (coordinateZeroSubspace W {p, q})) :
    let f := clockWallTargetSliceEquiv W u ref p q hu hs
    let e := clockWallGraphBaseEquiv (E := Erdos269Proof.clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) p q hu hs
      (clockWallTargetSplit_transverse W u ref p q hwall)
    (basis.map f.toLinearEquiv).map e.symm.toLinearEquiv = basis := by
  dsimp only
  rw [clockWallTargetBaseEquiv_eq]
  apply DFunLike.ext
  intro j
  rw [Module.Basis.map_apply, Module.Basis.map_apply]
  exact ContinuousLinearEquiv.symm_apply_apply _ _

/-- The ordinary wall jump scale when the minimum is differentiated in the unit direction. -/
noncomputable def clockWallTargetJump (prime : Fin r → ℕ) : ℝ :=
  ((prime p : ℝ) - 1) * ((prime q : ℝ) - 1) * ‖clockWallTargetForm W u ref p q‖

theorem clockWallTargetJump_eq_slope (prime : Fin r → ℕ) :
    let a := clockGraphSlope (E := Erdos269Proof.clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall)
    clockWallTargetJump W u ref p q prime =
      ((prime p : ℝ) - 1) * ((prime q : ℝ) - 1) * |a p - a q| := by
  dsimp only
  rw [clockWallTargetJump, clockWallTargetSplit_slope_sub,
    abs_of_nonneg (norm_nonneg (clockWallTargetForm W u ref p q))]

/-- The exact Haar conversion of the canonical target graph times its ordinary jump magnitude. -/
theorem clockWallTarget_scale_lower {d : ℕ} (hu : u ∈ W) (hs : ∀ i, 0 < u i)
    (basis : Module.Basis (Fin d) ℝ (coordinateZeroSubspace W {p, q}))
    (A : Matrix (Fin r) (Fin d) ℤ) (hAinj : Function.Injective A.mulVec)
    (hb : ∀ j, (basis j : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (A.col j))
    (prime : Fin r → ℕ) {H G : ℝ} (hH : 1 ≤ H) (hA : ∀ i j, |(A i j : ℝ)| ≤ H)
    (hG : 0 < G) (hjump : G ≤ |clockWallTargetJump W u ref p q prime|) :
    let M := wallIntegerBasisCoordinateBound r d H * (1 + ‖u‖ / |u p|)
    let C := ((Nat.factorial d : ℝ) * M ^ d)⁻¹ * G
    let μ := clockWallGraphHaar (E := Erdos269Proof.clockWallTargetBase W u ref p q) (wallNormed := clockReferenceWallNormedSpace W u ref p q) W u ref (clockWallTargetSplit W u ref p q hwall) p q hu hs
      (clockWallTargetSplit_transverse W u ref p q hwall) (@volume (Erdos269Proof.clockWallTargetBase W u ref p q) _)
    0 < C ∧ C ≤ |coneHaarConversion basis μ * clockWallTargetJump W u ref p q prime| := by
  dsimp only
  rw [clockWallTargetHaar_conversion]
  exact clockReferenceWall_volumeTimesJump_lower W u ref p q hu (hs ref).ne' (hs p).ne'
    (hs q).ne' basis A hAinj hb hH hA hG hjump

include hwall in
/-- The two-logarithm separation budget supplies the jump lower bound with the canonical orientation. -/
theorem clockWallTargetJump_lower {d : ℕ} (huW : u ∈ W) (hpq : p ≠ q) {prime : Fin r → ℕ}
    (hp : Nat.Prime (prime p)) (hq : Nat.Prime (prime q))
    (basis : Module.Basis (Fin d) ℝ W) (A : Matrix (Fin r) (Fin d) ℤ)
    (hbasis : ∀ j, (basis j : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (A.col j))
    {c κ R bHeight δ m : ℝ} (hsep : PrimeLogSeparation prime c κ) (hc : 0 < c)
    (hκ : 0 ≤ κ) (hR : 1 ≤ R) (hb : 0 ≤ bHeight) (hm : 0 < m)
    (hu : ∀ i, m ≤ u i) (hv : ∀ i, m ≤ spectralReciprocals prime i)
    (hnear : ∀ i, |u i - spectralReciprocals prime i| ≤ δ)
    (hbudget : 2 * R ^ bHeight * (δ / m ^ 2) ≤ c * (R ^ bHeight) ^ (-κ) / 2)
    (hheight : ∀ i j, |(A i j : ℝ)| ≤ R ^ bHeight) :
    let g := min 1 (c / 2) * R ^ (-(bHeight * κ))
    let G := g / ((1 + ‖u‖ / |u ref|) * (Real.sqrt r * R ^ bHeight))
    0 < G ∧ G ≤ |clockWallTargetJump W u ref p q prime| := by
  let L := clockWallTargetForm W u ref p q
  let e := (clockWallTargetSplit W u ref p q hwall).symm (0, 1)
  obtain ⟨hG, hjump⟩ := exists_clockReferenceWall_normal_jump W u ref p q huW hpq hp hq
    basis A hbasis hsep hc hκ hR hb hm hu hv hnear hbudget hheight hwall
  dsimp only at hG hjump ⊢
  have hp' : (1 : ℝ) ≤ prime p := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hp.two_le)
  have hq' : (1 : ℝ) ≤ prime q := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hq.two_le)
  have he : |L e| = ‖L‖ := by
    rw [show L e = ‖L‖ from clockWallTargetSplit_normal_value W u ref p q hwall,
      abs_of_nonneg (norm_nonneg L)]
  refine ⟨hG, ?_⟩
  rw [clockWallTargetJump, abs_of_nonneg (mul_nonneg
    (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq')) (norm_nonneg L))]
  have h := wall_jump_lower_of_norm_attaining_normal L hp' hq' e he (by
    obtain ⟨e', he', _, h⟩ := hjump
    exact ⟨e', he', h⟩)
  simpa only [he] using h

end TargetBounds

end Erdos269Proof

end

/- Inlined local module SpectralClockCurvatureGeometry. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Identify the actual reference-time kernel and the fixed model for the canonical product. -/
namespace Erdos269Proof

open MeasureTheory



section Reference

variable {r : ℕ} (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : W) (ref : Fin r)

/-- The mesh reference-time kernel is the zero-reference-coordinate section, isometrically. -/
noncomputable def meshReferenceSectionIsometry (href : (u : EuclideanSpace ℝ (Fin r)) ref ≠ 0) :
    (meshReferenceTime W u ref).toLinearMap.ker ≃ₗᵢ[ℝ] clockReferenceSection W ref := by
  let t := meshReferenceTime W u ref
  let f : t.toLinearMap.ker →ₗ[ℝ] clockReferenceSection W ref :=
    { toFun := fun y => ⟨(y : W), (mem_coordinateZeroSubspace _ _ _).mpr ⟨(y : W).property, by
        have h : meshReferenceTime W u ref (y : W) = 0 := LinearMap.mem_ker.mp y.property
        rw [meshReferenceTime_apply] at h
        intro i hi
        have hi' := Finset.mem_singleton.mp hi
        subst i
        exact (div_eq_zero_iff.mp h).resolve_right href⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩, fun _ => rfl⟩
  · intro y z h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun y : clockReferenceSection W ref => (y : EuclideanSpace ℝ (Fin r))) h
  · intro y
    have hy := (mem_coordinateZeroSubspace W {ref} _).mp y.property
    let x : W := ⟨y, hy.1⟩
    have hx : x ∈ t.toLinearMap.ker := by
      apply LinearMap.mem_ker.mpr
      change meshReferenceTime W u ref x = 0
      rw [meshReferenceTime_apply]
      change (y : EuclideanSpace ℝ (Fin r)) ref / (u : EuclideanSpace ℝ (Fin r)) ref = 0
      rw [hy.2 ref (by simp), zero_div]
    exact ⟨⟨x, hx⟩, Subtype.ext rfl⟩

theorem meshReferenceSectionIsometry_coe (href : (u : EuclideanSpace ℝ (Fin r)) ref ≠ 0)
    (y : (meshReferenceTime W u ref).toLinearMap.ker) :
    (meshReferenceSectionIsometry W u ref href y : EuclideanSpace ℝ (Fin r)) = (y : W) := rfl

theorem meshReferenceSectionIsometry_projection
    (href : (u : EuclideanSpace ℝ (Fin r)) ref ≠ 0) (hu : meshReferenceTime W u ref u = 1)
    (x : W) :
    (meshReferenceSectionIsometry W u ref href
      (sourceChamberPhaseCoordinate (meshReferenceTime W u ref) u hu x) :
      EuclideanSpace ℝ (Fin r)) = clockWallReferenceProjection u ref x := by
  rw [meshReferenceSectionIsometry_coe, clockWallReferenceProjection_apply, ← meshReferenceTime_apply]
  rfl

end Reference

/-- The fixed max-norm product used by the bump argument at wall rank `d`. -/
abbrev ClockCurvatureModel (d : ℕ) := EuclideanSpace ℝ (Fin d) × ℝ

noncomputable def clockCurvatureModelChart (d : ℕ) :
    ClockCurvatureModel d ≃L[ℝ] ((Fin d ⊕ Unit) → ℝ) :=
  ((EuclideanSpace.basisFun (Fin d) ℝ).toBasis.prod (Module.Basis.singleton Unit ℝ)).equivFunL

theorem clockCurvatureModelChart_inverse_norm (d : ℕ) :
    ‖(clockCurvatureModelChart d).symm.toContinuousLinearMap‖ ≤ (d : ℝ) + 1 := by
  let o := EuclideanSpace.basisFun (Fin d) ℝ
  let b := o.toBasis.prod (Module.Basis.singleton Unit ℝ)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  change ‖b.equivFun.symm z‖ ≤ ((d : ℝ) + 1) * ‖z‖
  have hn (i : Fin d ⊕ Unit) : ‖b i‖ = 1 := by
    cases i with
    | inl j =>
      rw [Prod.norm_def, Module.Basis.prod_apply_inl_fst, Module.Basis.prod_apply_inl_snd]
      change max ‖o j‖ ‖(0 : ℝ)‖ = 1
      rw [o.orthonormal.norm_eq_one, norm_zero, max_eq_left zero_le_one]
    | inr j => simp [b, Prod.norm_def]
  rw [b.equivFun_symm_apply]
  calc
    _ ≤ ∑ j, ‖z j • b j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d ⊕ Unit, ‖z‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, hn, mul_one]
      exact norm_le_pi_norm z j
    _ = _ := by simp [Fintype.card_sum, add_mul]

section FixedModel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def clockCurvatureOrthonormalBasis {d : ℕ} (hd : Module.finrank ℝ E = d) :
    OrthonormalBasis (Fin d) ℝ E :=
  (stdOrthonormalBasis ℝ E).reindex (finCongr hd)

noncomputable def clockCurvatureProductIsometry {d : ℕ} (hd : Module.finrank ℝ E = d) :
    (E × ℝ) ≃ₗᵢ[ℝ] ClockCurvatureModel d where
  toLinearEquiv := (clockCurvatureOrthonormalBasis hd).repr.toLinearEquiv.prodCongr (LinearEquiv.refl ℝ ℝ)
  norm_map' x := by
    change max ‖(clockCurvatureOrthonormalBasis hd).repr x.1‖ ‖x.2‖ = max ‖x.1‖ ‖x.2‖
    rw [(clockCurvatureOrthonormalBasis hd).repr.norm_map]

theorem clockCurvatureProductIsometry_measurePreserving {d : ℕ} (hd : Module.finrank ℝ E = d) :
    MeasurePreserving (clockCurvatureProductIsometry hd)
      ((volume : Measure E).prod volume) ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod volume) :=
  (clockCurvatureOrthonormalBasis hd).repr.measurePreserving.prod (MeasurePreserving.id volume)

omit [MeasurableSpace E] [BorelSpace E] in
theorem clockCurvatureProductChart_inverse_norm {d : ℕ} (hd : Module.finrank ℝ E = d) :
    ‖((clockCurvatureProductIsometry hd).toContinuousLinearEquiv.trans
      (clockCurvatureModelChart d)).symm.toContinuousLinearMap‖ ≤ (d : ℝ) + 1 := by
  let i := clockCurvatureProductIsometry hd
  let c := clockCurvatureModelChart d
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  change ‖i.symm (c.symm z)‖ ≤ _
  rw [i.symm.norm_map]
  exact (c.symm.toContinuousLinearMap.le_opNorm z).trans
    (mul_le_mul_of_nonneg_right (clockCurvatureModelChart_inverse_norm d) (norm_nonneg z))

end FixedModel

end Erdos269Proof

end

/- Inlined local module SpectralClockCurvaturePhase. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The canonical split on the phase kernel used to select actual lattice corners. -/
namespace Erdos269Proof.PrimeSpectralMeshFrame



private theorem real_opNorm_le {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [domainSpace : NormedSpace ℝ E] [rangeSpace : NormedSpace ℝ F]
    (f : E →L[ℝ] F) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ y, ‖f y‖ ≤ M * ‖y‖) : ‖f‖ ≤ M :=
  f.opNorm_le_bound hM h

private theorem real_apply_le_opNorm {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [domainSpace : NormedSpace ℝ E] [rangeSpace : NormedSpace ℝ F]
    (f : E →L[ℝ] F) (y : E) : ‖f y‖ ≤ ‖f‖ * ‖y‖ :=
  f.le_opNorm y

variable {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
  (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c) (hc : 0 < c) (p q : Fin r)




noncomputable abbrev clockCurvatureReferenceIsometry :
    frame.time.toLinearMap.ker ≃ₗᵢ[ℝ] clockReferenceSection (Erdos269Proof.integerColumnSpace frame.columns) ref :=
  meshReferenceSectionIsometry (Erdos269Proof.integerColumnSpace frame.columns) frame.speed ref (hc.trans_le (frame.speed_ge ref)).ne'

variable (hwall : clockWallTargetForm (integerColumnSpace frame.columns)
  (frame.speed : EuclideanSpace ℝ (Fin r)) ref p q ≠ 0)





/-- From the physical time kernel into the canonical wall times normal line. -/
noncomputable def clockCurvaturePhaseSplit : frame.time.toLinearMap.ker ≃L[ℝ] ((Erdos269Proof.clockWallTargetBase (Erdos269Proof.integerColumnSpace frame.columns) ((frame.speed : EuclideanSpace ℝ (Fin r))) ref p q) × ℝ) :=
  ((Erdos269Proof.PrimeSpectralMeshFrame.clockCurvatureReferenceIsometry frame hc)).toContinuousLinearEquiv.trans (Erdos269Proof.clockWallTargetSplit (Erdos269Proof.integerColumnSpace frame.columns) ((frame.speed : EuclideanSpace ℝ (Fin r))) ref p q hwall)

theorem clockCurvaturePhaseSplit_point_norm_le (y : frame.time.toLinearMap.ker) :
    ‖frame.clockCurvaturePhaseSplit hc p q hwall y‖ ≤ ‖y‖ := by
  let W := integerColumnSpace frame.columns
  let u : EuclideanSpace ℝ (Fin r) := frame.speed
  let wallProduct : NormedSpace ℝ (clockWallTargetBase W u ref p q × ℝ) :=
    @Prod.normedSpace ℝ (clockWallTargetBase W u ref p q) ℝ _ _ _
      (clockReferenceWallNormedSpace W u ref p q) _
  let split := clockWallTargetSplit W u ref p q hwall
  let iso := frame.clockCurvatureReferenceIsometry hc
  change ‖split (iso y)‖ ≤ ‖y‖
  calc
    _ ≤ ‖split.toContinuousLinearMap‖ * ‖iso y‖ :=
      real_apply_le_opNorm (rangeSpace := wallProduct) split.toContinuousLinearMap (iso y)
    _ ≤ _ := by
      rw [iso.norm_map]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (clockWallTargetSplit_norm_le W u ref p q hwall) (norm_nonneg y)

theorem clockCurvaturePhaseSplit_inverse_norm_le :
    ‖(frame.clockCurvaturePhaseSplit hc p q hwall).symm.toContinuousLinearMap‖ ≤ 2 := by
  let W := integerColumnSpace frame.columns
  let u : EuclideanSpace ℝ (Fin r) := frame.speed
  let wallProduct : NormedSpace ℝ (clockWallTargetBase W u ref p q × ℝ) :=
    @Prod.normedSpace ℝ (clockWallTargetBase W u ref p q) ℝ _ _ _
      (clockReferenceWallNormedSpace W u ref p q) _
  let split := clockWallTargetSplit W u ref p q hwall
  let iso := frame.clockCurvatureReferenceIsometry hc
  refine real_opNorm_le (domainSpace := wallProduct)
    (rangeSpace := Submodule.normedSpace frame.time.toLinearMap.ker) (M := 2)
    (frame.clockCurvaturePhaseSplit hc p q hwall).symm.toContinuousLinearMap (by norm_num) ?_
  intro z
  change ‖iso.symm (split.symm z)‖ ≤ _
  rw [iso.symm.norm_map]
  exact (real_apply_le_opNorm (domainSpace := wallProduct) split.symm.toContinuousLinearMap z).trans
    (mul_le_mul_of_nonneg_right (clockWallTargetSplit_symm_norm_le W u ref p q hwall) (norm_nonneg z))

theorem clockCurvaturePhaseSplit_projection (x : (Erdos269Proof.integerColumnSpace frame.columns)) :
    frame.clockCurvaturePhaseSplit hc p q hwall
      (sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed x) =
    (Erdos269Proof.clockWallTargetSplit (Erdos269Proof.integerColumnSpace frame.columns) ((frame.speed : EuclideanSpace ℝ (Fin r))) ref p q hwall) ⟨clockWallReferenceProjection ((frame.speed : EuclideanSpace ℝ (Fin r))) ref x,
      clockWallReferenceProjection_mem_section (Erdos269Proof.integerColumnSpace frame.columns) ((frame.speed : EuclideanSpace ℝ (Fin r))) x ref frame.speed.property
        (hc.trans_le (frame.speed_ge ref)).ne' x.property⟩ := by
  change (Erdos269Proof.clockWallTargetSplit (Erdos269Proof.integerColumnSpace frame.columns) ((frame.speed : EuclideanSpace ℝ (Fin r))) ref p q hwall) ((Erdos269Proof.PrimeSpectralMeshFrame.clockCurvatureReferenceIsometry frame hc) (sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed x)) = _
  apply congrArg (fun y => (Erdos269Proof.clockWallTargetSplit (Erdos269Proof.integerColumnSpace frame.columns) ((frame.speed : EuclideanSpace ℝ (Fin r))) ref p q hwall) y)
  apply Subtype.ext
  exact meshReferenceSectionIsometry_projection (Erdos269Proof.integerColumnSpace frame.columns) frame.speed ref _ frame.reference_time_speed x

end Erdos269Proof.PrimeSpectralMeshFrame

end

/- Inlined local module OrdinaryWallQuantitativePhaseChart. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Upper bounds for the normal coordinates in an orthonormal phase chart. -/
namespace Erdos269Proof

theorem clockWallCovector_restrict_norm_le {r : ℕ} (u : EuclideanSpace ℝ (Fin r)) (p q : Fin r)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin r))) {m : ℝ}
    (hm : 0 < m) (hp : m ≤ u p) (hq : m ≤ u q) :
    ‖(clockWallCovector u p q).comp V.subtypeL‖ ≤ 2 / m := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  change ‖clockWallCovector u p q (x : EuclideanSpace ℝ (Fin r))‖ ≤ _
  rw [Real.norm_eq_abs, clockWallCovector_apply]
  have hnorm (i : Fin r) : |(x : EuclideanSpace ℝ (Fin r)) i| ≤ ‖x‖ := by
    change |(x : EuclideanSpace ℝ (Fin r)) i| ≤ ‖(x : EuclideanSpace ℝ (Fin r))‖
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x : EuclideanSpace ℝ (Fin r)) i
  calc
    _ ≤ |(x : EuclideanSpace ℝ (Fin r)) p / u p| +
        |(x : EuclideanSpace ℝ (Fin r)) q / u q| := abs_sub _ _
    _ ≤ ‖x‖ / m + ‖x‖ / m := by
      rw [abs_div, abs_div, abs_of_pos (hm.trans_le hp), abs_of_pos (hm.trans_le hq)]
      exact add_le_add ((div_le_div_of_nonneg_right (hnorm p) (hm.trans_le hp).le).trans
        (div_le_div_of_nonneg_left (norm_nonneg x) hm hp))
        ((div_le_div_of_nonneg_right (hnorm q) (hm.trans_le hq).le).trans
          (div_le_div_of_nonneg_left (norm_nonneg x) hm hq))
    _ = _ := by ring

theorem orthonormalBasis_equivFunL_symm_norm_le {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis (Fin d) ℝ E) :
    ‖b.toBasis.equivFunL.symm.toContinuousLinearMap‖ ≤ (d : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) ?_
  intro x
  change ‖b.toBasis.equivFun.symm x‖ ≤ _
  rw [b.toBasis.equivFun_symm_apply]
  calc
    _ ≤ ∑ j, ‖x j • b.toBasis j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      have hb : ‖b.toBasis j‖ = 1 := b.orthonormal.norm_eq_one _
      rw [norm_smul, hb, mul_one]
      exact norm_le_pi_norm x j
    _ = _ := by simp

end Erdos269Proof

end

/- Inlined local module ForcingClockSpectralBridge. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]






/-! The differential roster and actual clock copies use the same projected phase forms. -/

namespace Erdos269Proof

theorem orient_forcing_main_clock_word {P : Finset ℕ} (ref : P) (word : List (P → ℤ))
    {low : ℝ} (hlow : 0 < low)
    (hphase : ∀ e ∈ word, ∃ p, low ≤ |forcingClockRelativePhase ref e p|) :
    ∃ reverse : Fin word.length → Bool,
      let signed (a : Fin word.length) := if reverse a then -word.get a else word.get a
      ∀ U : Finset (Fin word.length), U.Nonempty → ∃ p,
        low / (2 * Fintype.card P * (word.length + 1)) ≤
          |forcingClockRelativePhase ref (∑ a ∈ U, signed a) p| := by
  let _ : Nonempty P := ⟨ref⟩
  obtain ⟨_, reverse, _, hspread⟩ :=
    main_common_word_phase_spread (fun p : P => Real.log (p : ℕ)) ref word hlow
      (fun e he => by simpa only [mainClockPhase, forcingClockRelativePhase_apply, mul_comm] using hphase e he)
  exact ⟨reverse, by
    simpa only [mainClockPhase, forcingClockRelativePhase_apply, mul_comm] using hspread⟩

theorem forcingWeightedMinimum_equiv_univ {I J : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (prime phase : J → ℝ) :
    forcingWeightedMinimum (prime ∘ e) (phase ∘ e) Finset.univ =
      forcingWeightedMinimum prime phase Finset.univ := by
  classical
  let rel (i j : I) := phase (e i) ≤ phase (e j)
  let all : List I := (Finset.univ : Finset I).toList
  let ordered := all.mergeSort (fun i j => decide (rel i j))
  have hperm : ordered.Perm all := List.mergeSort_perm all _
  have hn : ordered.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have : IsTrans I rel := ⟨fun _ _ _ => le_trans⟩
  have : Std.Total rel := ⟨fun i j => le_total (phase (e i)) (phase (e j))⟩
  have hs : ordered.Pairwise rel := List.pairwise_mergeSort' rel all
  have hs' : (ordered.map e).Pairwise (fun i j => phase i ≤ phase j) := by
    rw [List.pairwise_map]
    exact hs
  have hmem (i : I) : i ∈ ordered := hperm.mem_iff.mpr (by simp [all])
  have hs₀ : ordered.toFinset = Finset.univ := by
    ext i
    simp [hmem i]
  have hs₁ : (ordered.map e).toFinset = Finset.univ := by
    ext j
    obtain ⟨i, rfl⟩ := e.surjective j
    simp [List.mem_map_of_mem (hmem i)]
  calc
    _ = forcingWeightedMinimum (prime ∘ e) (phase ∘ e) ordered.toFinset := by rw [hs₀]
    _ = clockDigitSum (ordered.map (fun i => ((prime ∘ e) i, (phase ∘ e) i))) :=
      (chronological_clockDigitSum_eq_weightedMinimum _ _ _ hn hs).symm
    _ = clockDigitSum ((ordered.map e).map (fun j => (prime j, phase j))) := by rw [List.map_map]; rfl
    _ = _ := by
      rw [chronological_clockDigitSum_eq_weightedMinimum _ _ _ (hn.map e.injective) hs', hs₁]

section Chart

variable {r : ℕ} {P : Finset ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (labels : Fin r ≃ P) (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
  (u : EuclideanSpace ℝ (Fin r)) (ref : Fin r) (split : clockReferenceSection W ref ≃L[ℝ] E × ℝ)

noncomputable def forcingClockProductChart (p : P) : (E × ℝ) →L[ℝ] ℝ :=
  (clockReferencePhaseForm W u ref (labels.symm p)).comp split.symm.toContinuousLinearMap

noncomputable def forcingClockProductPhasePoint (hu : u ∈ W) (href : u ref ≠ 0)
    (z : Fin r → ℤ) (hz : integerEuclideanCast r z ∈ W) : E × ℝ :=
  split ⟨clockWallReferenceProjection u ref (integerEuclideanCast r z),
    clockWallReferenceProjection_mem_section W u _ ref hu href hz⟩

theorem forcingClockProductChart_norm_le {m S : ℝ} (hm : 0 < m) (hu : ∀ i, m ≤ u i)
    (hS : ‖split.symm.toContinuousLinearMap‖ ≤ S) (p : P) :
    ‖forcingClockProductChart labels W u ref split p‖ ≤ (2 / m) * S := by
  unfold forcingClockProductChart
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
    (clockWallCovector_restrict_norm_le u _ _ _ hm (hu _) (hu _)) hS
      (norm_nonneg split.symm.toContinuousLinearMap)
      (div_nonneg zero_le_two hm.le))

theorem forcingClockProductChart_minimum (order : List P) (hall : ∀ p, p ∈ order)
    (y : E × ℝ) :
    verticalWeightedMinimum (Finset.univ : Finset (Fin r)) (fun i => ((labels i : ℕ) : ℝ))
      (clockGraphSlope W u ref split) (fun x i => clockGraphOffset W u ref split i x) y =
    forcingWeightedMinimum (fun p : P => ((p : ℕ) : ℝ))
      (fun p => forcingClockProductChart labels W u ref split p y) order.toFinset := by
  have hs : order.toFinset = Finset.univ := by ext p; simp [hall p]
  have he (i : Fin r) : clockGraphSlope W u ref split i * y.2 +
      clockGraphOffset W u ref split i y.1 = forcingClockProductChart labels W u ref split (labels i) y := by
    simp only [forcingClockProductChart, Equiv.symm_apply_apply, ContinuousLinearMap.comp_apply]
    exact (transverseWall_eval split (clockReferencePhaseForm W u ref i) y.1 y.2).symm
  unfold verticalWeightedMinimum
  simp_rw [he]
  rw [hs]
  exact forcingWeightedMinimum_equiv_univ labels (fun p : P => ((p : ℕ) : ℝ))
    (fun p => forcingClockProductChart labels W u ref split p y)

theorem forcingClockProductChart_phase_error (huW : u ∈ W) (z : Fin r → ℤ)
    (hz : integerEuclideanCast r z ∈ W) {m δ H : ℝ} (hm : 0 < m)
    (hδ : 0 ≤ δ) (hH : 0 ≤ H) (hu : ∀ i, m ≤ u i)
    (hv : ∀ i, m ≤ spectralReciprocals (fun i => (labels i : ℕ)) i)
    (hnear : ∀ i, |u i - spectralReciprocals (fun i => (labels i : ℕ)) i| ≤ δ)
    (hheight : ∀ i, |(z i : ℝ)| ≤ H) (i : Fin r) :
    |forcingClockProductChart labels W u ref split (labels i)
        (forcingClockProductPhasePoint W u ref split huW (hm.trans_le (hu ref)).ne' z hz) -
      forcingClockRelativePhase (labels ref) (fun p => z (labels.symm p)) (labels i)| ≤
        2 * (H * δ / m ^ 2) := by
  simp only [forcingClockProductChart, forcingClockProductPhasePoint, Equiv.symm_apply_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  change |clockWallCovector u i ref (clockWallReferenceProjection u ref (integerEuclideanCast r z)) -
    forcingClockRelativePhase (labels ref) (fun p => z (labels.symm p)) (labels i)| ≤ _
  rw [clockWallCovector_reference_integer u (hm.trans_le (hu i)).ne'
    (hm.trans_le (hu ref)).ne', forcingClockRelativePhase_apply]
  simp only [Equiv.symm_apply_apply]
  have h := clock_phase_error_of_model_close u (spectralReciprocals (fun j => (labels j : ℕ)))
    (fun j => (z j : ℝ)) ref i hm hδ hH hu hv
    (fun j => by rw [abs_sub_comm]; exact hnear j) hheight
  simpa only [spectralReciprocals, div_inv_eq_mul] using h

end Chart

end Erdos269Proof

end

/- Inlined local module SpectralClockOrientedMain. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! The initial-scale occurrences of the realized main word in the canonical wall chart. -/
namespace Erdos269Proof

open scoped Classical




section Main

variable {r : ℕ} {P : Finset ℕ} {labels : Fin r ≃ P} {ref : Fin r}
  {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
  (G : MainPrimeOrientedRoster labels ref W A Q Y γ ε c₀ a₀ ν b bands)

def spectralClockOrientedMainClock (m : ℤ) (k : Fin G.clocks.length) (j : P) : ℤ :=
  (m • mainOrientedOccurrence G.clocks G.physical.reverse k) (labels.symm j)

theorem spectralClockOrientedMainClock_sum (m : ℤ) (S : Finset (Fin G.clocks.length)) (j : P) :
    (∑ k ∈ S, spectralClockOrientedMainClock G m k) j =
      (m • ∑ k ∈ S, mainOrientedOccurrence G.clocks G.physical.reverse k) (labels.symm j) := by
  simp only [spectralClockOrientedMainClock, Finset.smul_sum, Finset.sum_apply]

theorem spectralClockOrientedMainClock_phase (m : ℤ) (S : Finset (Fin G.clocks.length))
    (j : Fin r) :
    forcingClockRelativePhase (labels ref) (∑ k ∈ S, spectralClockOrientedMainClock G m k)
        (labels j) =
      (m : ℝ) * mainClockPhase (mainRowPeriods (fun i => (labels i : ℕ))) ref
        (∑ k ∈ S, mainOrientedOccurrence G.clocks G.physical.reverse k) j := by
  rw [forcingClockRelativePhase_apply, spectralClockOrientedMainClock_sum,
    spectralClockOrientedMainClock_sum, labels.symm_apply_apply, labels.symm_apply_apply]
  simp only [Pi.smul_apply, Int.zsmul_eq_mul, Int.cast_mul, mainClockPhase, mainRowPeriods]
  ring

theorem spectralClockOrientedMainClock_time (m : ℤ) (S : Finset (Fin G.clocks.length)) :
    forcingClockTime (labels ref) (∑ k ∈ S, spectralClockOrientedMainClock G m k) =
      (m : ℝ) * (mainRowPeriods (fun i => (labels i : ℕ)) ref *
        (((∑ k ∈ S, mainOrientedOccurrence G.clocks G.physical.reverse k) (ref) : ℤ) : ℝ)) := by
  change ((∑ k ∈ S, spectralClockOrientedMainClock G m k) (labels ref) : ℝ) * _ = _
  rw [spectralClockOrientedMainClock_sum, labels.symm_apply_apply]
  simp only [Pi.smul_apply, Int.zsmul_eq_mul, Int.cast_mul, mainRowPeriods]
  ring

theorem spectralClockOrientedMainClock_actual_word {ι : Type*}
    (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ)
    (steps : ℕ) (μ₀ : ℤ) (short : P → ℤ) :
    let long := sourceStageScaledClocks slots clock amp steps μ₀
    let m := sourceStageInitialScale amp steps μ₀
    forcingClockRosterWord (spectralClockOrientedMainClock G m) long.get short =
      forcingSourcePhysicalFactors slots clock amp steps μ₀ short
        (G.physical.word.map (fun z j => z (labels.symm j))) := by
  simp only [forcingClockRosterWord, forcingClockRosterValue, forcingClockRosterTags,
    List.map_append, List.map_cons, List.map_ofFn,
    Function.comp_def, List.ofFn_get, forcingSourcePhysicalFactors, MainOrientedPhysical.word,
    List.map_map]
  rw [List.ofFn_eq_map]
  rfl

end Main

noncomputable def spectralClockOrientedMainPoint {r : ℕ} {P : Finset ℕ} (labels : Fin r ≃ P)
    {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (labels i : ℕ))) ref X h H τ ℓ μ g c)
    (p q : Fin r)
    (hwall : clockWallTargetForm (integerColumnSpace frame.columns)
      (frame.speed : EuclideanSpace ℝ (Fin r)) ref p q ≠ 0)
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster labels ref (integerColumnSpace frame.columns) A Q Y γ ε c₀ a₀ ν b bands)
    (hc : 0 < c) (m : ℤ) (k : Fin G.clocks.length) :
    clockWallTargetBase (integerColumnSpace frame.columns) (frame.speed : EuclideanSpace ℝ (Fin r)) ref p q × ℝ :=
  frame.clockCurvaturePhaseSplit hc p q hwall
    (sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed (m • G.physical.model k))

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 1500000 in
theorem spectralClockOrientedMainPoint_controls {r : ℕ} {P : Finset ℕ} (labels : Fin r ≃ P)
    {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (labels i : ℕ))) ref X h H τ ℓ μ g c)
    (p q : Fin r)
    (hwall : clockWallTargetForm (integerColumnSpace frame.columns)
      (frame.speed : EuclideanSpace ℝ (Fin r)) ref p q ≠ 0)
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster labels ref (integerColumnSpace frame.columns) A Q Y γ ε c₀ a₀ ν b bands)
    (hc : 0 < c)
    (hprimeMin : ∀ i, c ≤ spectralReciprocals (fun i => (labels i : ℕ)) i)
    (hY : 0 < Y) (hQ : 0 ≤ Q) (hHigh : Y ^ (-c₀) ≤ Y ^ (1 - ε))
    (m : ℤ) (hm : 0 < m) :
    let N := r * mainPrimeRosterBound r bands
    let low := (m : ℝ) * (Y ^ (-a₀) / (2 * (r : ℝ) * (N + 1)))
    let M := (m : ℝ) * (N : ℝ) * Y ^ (-c₀)
    let η := 2 * ((m : ℝ) * (2 * Q * (N : ℝ) * Y ^ (1 - ε)) * X ^ (g - τ - ℓ) / c ^ 2)
    let chart := @forcingClockProductChart r P
      (clockWallTargetBase (integerColumnSpace frame.columns) frame.speed ref p q) _
      (clockReferenceWallNormedSpace (integerColumnSpace frame.columns) frame.speed ref p q)
      labels (integerColumnSpace frame.columns) frame.speed ref
      (clockWallTargetSplit (integerColumnSpace frame.columns) frame.speed ref p q hwall)
    let mainClock := spectralClockOrientedMainClock G m
    let mainPoint := spectralClockOrientedMainPoint labels frame p q hwall G hc m
    (∀ S : Finset (Fin G.clocks.length), S.Nonempty →
      ∃ j, low ≤ |forcingClockRelativePhase (labels ref) (∑ k ∈ S, mainClock k) j|) ∧
    (∀ (S : Finset (Fin G.clocks.length)) j, |chart j (∑ k ∈ S, mainPoint k) -
      forcingClockRelativePhase (labels ref) (∑ k ∈ S, mainClock k) j| ≤ η) ∧
    (∀ (S : Finset (Fin G.clocks.length)) j, |chart j (∑ k ∈ S, mainPoint k)| ≤ M + η) ∧
    ∀ S : Finset (Fin G.clocks.length),
      |forcingClockTime (labels ref) (∑ k ∈ S, mainClock k)| ≤
        (m : ℝ) * (2 * (N : ℝ) * Y ^ (1 - ε)) := by
  intro N low M η chart mainClock mainPoint
  let W := integerColumnSpace frame.columns
  let u : EuclideanSpace ℝ (Fin r) := frame.speed
  let split := clockWallTargetSplit W u ref p q hwall
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hb S := G.uniform_physical_bounds hY hQ hHigh S
  have happ (S : Finset (Fin G.clocks.length)) (j : P) :
      |chart j (∑ k ∈ S, mainPoint k) -
      forcingClockRelativePhase (labels ref) (∑ k ∈ S, mainClock k) j| ≤ η := by
    let z := m • ∑ k ∈ S, mainOrientedOccurrence G.clocks G.physical.reverse k
    let x : W := m • ∑ k ∈ S, G.physical.model k
    have hx : (x : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r z := by
      change m • ((∑ k ∈ S, G.physical.model k : W) : EuclideanSpace ℝ (Fin r)) = _
      rw [G.physical.model_sum, map_zsmul]
    have hz : integerEuclideanCast r z ∈ W := hx ▸ x.property
    have hpoint : (∑ k ∈ S, mainPoint k) =
        @forcingClockProductPhasePoint witnessLatticeDiscrete columnSpaceLatticeFull r (clockWallTargetBase W u ref p q) _
          (clockReferenceWallNormedSpace W u ref p q) W u ref split frame.speed.property
          (hc.trans_le (frame.speed_ge ref)).ne' z hz := by
      simp only [mainPoint, spectralClockOrientedMainPoint, ← map_sum, ← Finset.smul_sum]
      rw [frame.clockCurvaturePhaseSplit_projection hc p q hwall]
      unfold forcingClockProductPhasePoint
      congr 1
      apply Subtype.ext
      exact congrArg (fun t : EuclideanSpace ℝ (Fin r) => clockWallReferenceProjection u ref t) hx
    have hclock : (∑ k ∈ S, mainClock k) = fun i => z (labels.symm i) :=
      funext (spectralClockOrientedMainClock_sum G m S)
    have hh (i : Fin r) : |(z i : ℝ)| ≤ (m : ℝ) * (2 * Q * (N : ℝ) * Y ^ (1 - ε)) := by
      simp only [z, Pi.smul_apply, Int.zsmul_eq_mul, Int.cast_mul, abs_mul, abs_of_pos hm']
      exact mul_le_mul_of_nonneg_left ((hb S).2.2.2 i) hm'.le
    rw [hpoint, hclock, ← labels.apply_symm_apply j]
    exact @forcingClockProductChart_phase_error witnessLatticeDiscrete columnSpaceLatticeFull r P (clockWallTargetBase W u ref p q) _
      (clockReferenceWallNormedSpace W u ref p q) labels W u ref split frame.speed.property z hz _ _ _
      hc ((abs_nonneg _).trans (frame.speed_close ref)) (by positivity) frame.speed_ge hprimeMin
      (fun i => by rw [abs_sub_comm]; exact frame.speed_close i) hh (labels.symm j)
  refine ⟨?_, happ, ?_, ?_⟩
  · intro S hS
    obtain ⟨j, hj⟩ := (hb S).1 hS
    refine ⟨labels j, ?_⟩
    rw [show mainClock = spectralClockOrientedMainClock G m from rfl,
      spectralClockOrientedMainClock_phase, abs_mul, abs_of_pos hm']
    exact mul_le_mul_of_nonneg_left hj hm'.le
  · intro S j
    have hraw : |forcingClockRelativePhase (labels ref) (∑ k ∈ S, mainClock k) j| ≤ M := by
      rw [← labels.apply_symm_apply j, show mainClock = spectralClockOrientedMainClock G m from rfl,
        spectralClockOrientedMainClock_phase, abs_mul, abs_of_pos hm']
      exact (mul_le_mul_of_nonneg_left ((hb S).2.1 (labels.symm j)) hm'.le).trans_eq (by dsimp [M]; ring)
    have ht := abs_add_le (chart j (∑ k ∈ S, mainPoint k) -
      forcingClockRelativePhase (labels ref) (∑ k ∈ S, mainClock k) j)
      (forcingClockRelativePhase (labels ref) (∑ k ∈ S, mainClock k) j)
    rw [sub_add_cancel] at ht
    exact ht.trans ((add_le_add (happ S j) hraw).trans_eq (add_comm _ _))
  · intro S
    rw [show mainClock = spectralClockOrientedMainClock G m from rfl,
      spectralClockOrientedMainClock_time, abs_mul, abs_of_pos hm']
    exact mul_le_mul_of_nonneg_left ((hb S).2.2.1 ref) hm'.le

end Erdos269Proof






end

/- Inlined local module SpectralClockActualCopies. -/
section



/-! Localization and analytic controls for the actual signed factor occurrences. -/
namespace Erdos269Proof

open MeasureTheory Set
open scoped Classical

section Roster

variable {P : Finset ℕ} {m n : ℕ}
  (mainClock : Fin m → P → ℤ) (long : Fin n → P → ℤ) (short : P → ℤ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def forcingClockRosterPhase (order : List P) (ref : P)
    (chart : P → E →L[ℝ] ℝ) (mainPoint : Fin m → E)
    (i : ForcingClockRosterIndex mainClock long short) (y : E) : ℝ :=
  forcingCentralPhaseModel order fun a =>
    (∑ j ∈ forcingClockRosterSelected mainClock long short i,
      forcingClockRosterTagPhase ref chart mainPoint long short j a.1) + chart a.1 y

theorem forcingClockRosterWord_shift (ref : P) (i : ForcingClockRosterIndex mainClock long short) :
    let S := forcingClockRosterSelected mainClock long short i
    forcingClockTime ref (forcingPacketShift (forcingClockRosterWord mainClock long short) i) =
      (if none ∈ S then forcingClockTime ref short else 0) +
        forcingClockTime ref (∑ k ∈ forcingClockMainTags S, mainClock k) +
        forcingClockTime ref (∑ k ∈ forcingClockLongTags S, long k) := by
  intro S
  let value := forcingClockRosterValue mainClock long short
  let word := forcingClockRosterTags n m
  have hshift : (forcingClockCopyAt value word i).shift =
      forcingPacketShift (forcingClockRosterWord mainClock long short) i :=
    congrArg Prod.snd (forcingClockCopyAt_forget value word i)
  have hspec := (forcingClockCopyAt_spec value (forcingClockRosterTags_nodup n m) i).2.2
  rw [← hshift, hspec, forcing_clock_tag_sum]
  change forcingClockTime ref ((if none ∈ S then short else 0) +
    (∑ k ∈ forcingClockMainTags S, mainClock k) + (∑ k ∈ forcingClockLongTags S, long k)) = _
  rw [map_add, map_add]
  by_cases hs : none ∈ S <;> simp [hs]

theorem forcingClockRosterPhase_controls
    (hP : ∀ p ∈ P, p.Prime) (order : List P) (hn : order.Nodup) (ref : P)
    (chart : P → E →L[ℝ] ℝ) (mainPoint : Fin m → E) {C L δM δA δshort : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hchart : ∀ p, ‖chart p‖ ≤ L)
    (hcost : (let labels := order.map (fun p => (p, (0 : ℤ)))
      let prime (a : P × ℤ) : ℝ := (a.1 : ℕ)
      labels.toFinset.prod prime + (labels.map prime).prod - 1) ≤ C)
    (hmain : ∀ U : Finset (Fin m), ∀ p, |chart p (∑ j ∈ U, mainPoint j)| ≤ δM)
    (hlong : ∀ U : Finset (Fin n), ∀ p, |forcingClockRelativePhase ref (∑ j ∈ U, long j) p| ≤ δA)
    (hshort : ∀ p, |forcingClockRelativePhase ref short p| ≤ δshort)
    (i : ForcingClockRosterIndex mainClock long short) :
    let f := forcingClockRosterPhase mainClock long short order ref chart mainPoint i
    Continuous f ∧ (∀ x y, |f x - f y| ≤ (C * L) * dist x y) ∧
      ∀ y, |f y| ≤ C * (δM + δA + δshort + L * ‖y‖) := by
  intro f
  let S := forcingClockRosterSelected mainClock long short i
  let gap (p : P) := ∑ j ∈ S, forcingClockRosterTagPhase ref chart mainPoint long short j p
  have hshort₀ : 0 ≤ δshort := (abs_nonneg _).trans (hshort ref)
  have hgap (p : P) : |gap p| ≤ δM + δA + δshort := by
    dsimp only [gap]
    rw [forcing_clock_tag_sum]
    simp only [forcingClockRosterTagPhase, ← map_sum, ← Finset.sum_apply]
    change |(if none ∈ S then forcingClockRelativePhase ref short p else 0) +
      chart p (∑ j ∈ forcingClockMainTags S, mainPoint j) +
      forcingClockRelativePhase ref (∑ j ∈ forcingClockLongTags S, long j) p| ≤ _
    have hs : |(if none ∈ S then forcingClockRelativePhase ref short p else 0)| ≤ δshort := by
      split
      · exact hshort p
      · simpa only [abs_zero] using hshort₀
    calc
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ (δshort + δM) + δA := add_le_add
        (add_le_add hs (hmain _ p)) (hlong _ p)
      _ = _ := by ring
  exact forcingCentralPhaseModel_chart_controls hP order hn gap chart hL hC
    ((abs_nonneg _).trans (hgap ref)) hchart hgap hcost

theorem forcingClockRoster_shift_bound (ref : P)
    {Bmain Blong Bshort : ℝ}
    (hmain : ∀ U : Finset (Fin m), |forcingClockTime ref (∑ j ∈ U, mainClock j)| ≤ Bmain)
    (hlong : ∀ U : Finset (Fin n), |forcingClockTime ref (∑ j ∈ U, long j)| ≤ Blong)
    (hshort : |forcingClockTime ref short| ≤ Bshort)
    (i : ForcingClockRosterIndex mainClock long short) :
    |forcingClockTime ref (forcingPacketShift (forcingClockRosterWord mainClock long short) i)| ≤
      Bshort + Bmain + Blong := by
  let S := forcingClockRosterSelected mainClock long short i
  have hs : |(if none ∈ S then forcingClockTime ref short else 0)| ≤ Bshort := by
    split
    · exact hshort
    · simpa only [abs_zero] using (abs_nonneg _).trans hshort
  rw [forcingClockRosterWord_shift]
  exact (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hs (hmain _))) (hlong _))

end Roster

end Erdos269Proof





end

/- Inlined local module ForcingClockActualSourcePacket. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Fund the actual source-stage and oriented main occurrences in the common clock packet. -/
namespace Erdos269Proof

open scoped Classical

private def clockRoleCap {m n : ℕ} (s u v : ℝ) : Option (Fin m ⊕ Fin n) → ℝ
  | none => s
  | some (.inl _) => u
  | some (.inr _) => v

private theorem sum_clockRoleCap {m n : ℕ} (s u v : ℝ) :
    (∑ j ∈ (forcingClockRosterTags n m).toFinset, clockRoleCap s u v j) =
      s + (m : ℝ) * u + (n : ℝ) * v := by
  have h : (forcingClockRosterTags n m).toFinset = Finset.univ := by
    ext i
    cases i with
    | none => simp [forcingClockRosterTags]
    | some i =>
      cases i with
      | inl k =>
        simp only [List.mem_toFinset, Finset.mem_univ, iff_true, forcingClockRosterTags,
          List.mem_append, List.mem_cons]
        exact Or.inr (Or.inr (List.mem_ofFn.mpr ⟨k, rfl⟩))
      | inr k =>
        simp only [List.mem_toFinset, Finset.mem_univ, iff_true, forcingClockRosterTags,
          List.mem_append]
        exact Or.inl (List.mem_ofFn.mpr ⟨k, rfl⟩)
  rw [h, Fintype.sum_option, Fintype.sum_sum_type]
  simp [clockRoleCap, add_assoc]




theorem forcing_actual_source_clock_packet {r : ℕ} {P : Finset ℕ} {ι I : Type*}
    (hP : ∀ p ∈ P, p.Prime) (labels : Fin r ≃ P) {ref : Fin r}
    {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (labels i : ℕ))) ref X h H τ ℓ μ g c)
    (hc : 0 < c) (p q : Fin r)
    (hwall : clockWallTargetForm (integerColumnSpace frame.columns)
      (frame.speed : EuclideanSpace ℝ (Fin r)) ref p q ≠ 0)
    (hprimeMin : ∀ i, c ≤ spectralReciprocals (fun i => (labels i : ℕ)) i)
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster labels ref (integerColumnSpace frame.columns) A Q Y γ ε c₀ a₀ ν b bands)
    (hY : 0 < Y) (hQ : 0 ≤ Q) (hHigh : Y ^ (-c₀) ≤ Y ^ (1 - ε))
    (order : List P) {B ℓ₀ D cgap κ M T V : ℝ} (hℓ₀ : 0 < ℓ₀)
    (hperiod : ∀ i : P, ℓ₀ ≤ Real.log (i : ℕ) ∧ Real.log (i : ℕ) ≤ M)
    (hsep : PrimeLogSeparation (fun i : P => (i : ℕ)) cgap κ)
    (setup : ForcingClockPreband P (labels ref) Y B ℓ₀ D cgap κ)
    (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ)
    (steps : ℕ) (μ₀ : ℤ) (hamp : ∀ k < steps, 0 < amp k) (hμ₀ : 0 < μ₀)
    (height spread : ℕ → ℝ)
    (hheight : ∀ k < steps, ∀ a ∈ slots k, ∀ i, |(clock k a i : ℝ)| ≤ height k)
    (hspread : ∀ k < steps, ∀ a ∈ slots k, ∀ i,
      |forcingClockRelativePhase (labels ref) (clock k a) i| ≤ spread k)
    {longHeight longSpread : ℝ}
    (hLongHeight : ∀ k < steps, (sourceStageFactorScale amp steps μ₀ k : ℝ) * height k ≤ longHeight)
    (hLongSpread : ∀ k < steps, (sourceStageFactorScale amp steps μ₀ k : ℝ) * spread k ≤ longSpread)
    (x : I → frame.lattice) (base : I → P → ℤ) {εbase εchart phaseError : ℝ} :
    let W := integerColumnSpace frame.columns
    let u : EuclideanSpace ℝ (Fin r) := frame.speed
    let split := clockWallTargetSplit W u ref p q hwall
    let wallProduct : NormedSpace ℝ (clockWallTargetBase W u ref p q × ℝ) :=
      @Prod.normedSpace ℝ (clockWallTargetBase W u ref p q) ℝ _ _ _
        (clockReferenceWallNormedSpace W u ref p q) _
    let chart :=
      @forcingClockProductChart r P (clockWallTargetBase W u ref p q) _
        (clockReferenceWallNormedSpace W u ref p q) labels W u ref split
    let y (i : I) := frame.clockCurvaturePhaseSplit hc p q hwall
      (sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed (x i))
    let time (i : I) := frame.time (x i)
    let long := sourceStageScaledClocks slots clock amp steps μ₀
    let m := sourceStageInitialScale amp steps μ₀
    let mainClock := spectralClockOrientedMainClock G m
    let mainPoint := spectralClockOrientedMainPoint labels frame p q hwall G hc m
    let cap := (setup.U : ℝ) +
      (G.clocks.length : ℝ) * ((m : ℝ) * (Q * (Y ^ (1 - ε) + Y ^ (-c₀)))) +
      (long.length : ℝ) * longHeight
    let width := (Real.log Y) ^ (-D)
    let N := r * mainPrimeRosterBound r bands
    let η := 2 * ((m : ℝ) * (2 * Q * (N : ℝ) * Y ^ (1 - ε)) * X ^ (g - τ - ℓ) / c ^ 2)
    let win := ⌈(B * Real.log Y + 2) / ℓ₀⌉₊
    (∀ i, T / 2 ≤ time i ∧ time i ≤ T) →
    (∀ i j, |(base i j : ℝ) * Real.log (j : ℕ) - time i| ≤ εbase) →
    (∀ i j, |(base i j : ℝ) * Real.log (j : ℕ) - time i - chart j (y i)| ≤ εchart) →
    εbase + (width / 4 + (G.clocks.length : ℝ) * ((m : ℝ) * Y ^ (-c₀)) +
      (long.length : ℝ) * longSpread) ≤ width →
    ((win : ℝ) + cap) * M + εbase < T / 2 →
    B * Real.log Y + 1 + M * cap < T / 2 →
    T + M * cap ≤ V * Y - B * Real.log Y - 1 →
    (((order.map (fun j => (j, (0 : ℤ)))).toFinset.prod fun a => ((a.1 : ℕ) : ℝ)) +
        (order.map (fun j : P => ((j : ℕ) : ℝ))).prod - 1) *
      (εchart + (G.clocks.length : ℝ) * η) ≤ phaseError →
    let word := forcingClockRosterWord mainClock long.get setup.short
    let Copies := ForcingClockRosterIndex mainClock long.get setup.short
    let center (i : I × Copies) := base i.1 + forcingPacketShift word i.2
    let reference (i : I × Copies) := time i.1 + forcingClockTime (labels ref) (forcingPacketShift word i.2)
    let phase := @forcingClockRosterPhase P _ _ mainClock long.get setup.short
      (clockWallTargetBase W u ref p q × ℝ) _ wallProduct order (labels ref) chart mainPoint
    word = forcingSourcePhysicalFactors slots clock amp steps μ₀ setup.short
      (G.physical.word.map (fun z j => z (labels.symm j))) ∧
    ((∑ i, |(forcingPacketSign word i : ℝ)|) = (2 : ℝ) ^ (long.length + (1 + G.clocks.length))) ∧
    ∃ packet : NoncentralClockPacket P reference center win (B * Real.log Y) (2 * width) width,
      packet.leftCut = setup.cuts.left ∧ packet.rightCut = setup.cuts.right ∧
      (∀ i, B * Real.log Y + 1 < reference i) ∧
      (∀ i, reference i + B * Real.log Y + 1 ≤ V * Y) ∧
      (∀ i j, (win : ℤ) < center i j) ∧
      (∀ i j, |clockCopyOffset (center i) (reference i) (j, 0)| ≤ width) ∧
      (∀ i d, |forcingCentralPhaseModel order (clockCopyOffset (center (i, d)) (reference (i, d))) -
        phase d (y i)| ≤ phaseError) ∧
      (∀ a ∈ clockOffsetRoster P win, ∀ i, 0 ≤ center i a.1 + a.2) := by
  intro W u split wallProduct chart y time long m mainClock mainPoint cap width N η win ht hbase hbaseChart
    hbudget hroom hleft hright herr word Copies center reference phase
  have hm : 0 < m := sourceStageInitialScale_pos amp hamp hμ₀
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  let tags := forcingClockRosterTags long.length G.clocks.length
  let value := forcingClockRosterValue mainClock long.get setup.short
  let Hcap : Option (Fin G.clocks.length ⊕ Fin long.length) → ℝ :=
    clockRoleCap setup.U ((m : ℝ) * (Q * (Y ^ (1 - ε) + Y ^ (-c₀)))) longHeight
  let Scap : Option (Fin G.clocks.length ⊕ Fin long.length) → ℝ :=
    clockRoleCap (width / 4) ((m : ℝ) * Y ^ (-c₀)) longSpread
  let Ecap : Option (Fin G.clocks.length ⊕ Fin long.length) → ℝ := clockRoleCap 0 η 0
  let gap := @forcingClockRosterTagPhase P (clockWallTargetBase W u ref p q × ℝ) _ _ _ wallProduct
    (labels ref) chart mainPoint long.get setup.short
  have hlong (k : Fin long.length) (j : P) :
      |(long.get k j : ℝ)| ≤ longHeight ∧
        |forcingClockRelativePhase (labels ref) (long.get k) j| ≤ longSpread := by
    obtain ⟨a, ha, i, hi, he, hb⟩ := sourceStageScaledClocks_physical_bounds
      (labels ref) slots clock amp hamp hμ₀ height spread hheight hspread (List.get_mem long k)
    exact ⟨(hb j).1.trans (hLongHeight a ha), (hb j).2.trans (hLongSpread a ha)⟩
  have hmheight (k : Fin G.clocks.length) (j : P) :
      |(mainClock k j : ℝ)| ≤ (m : ℝ) * (Q * (Y ^ (1 - ε) + Y ^ (-c₀))) := by
    have hb := G.physical.height_cap {k} (labels.symm j)
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at hb
    change |((m * (mainOrientedOccurrence G.clocks G.physical.reverse k) (labels.symm j) : ℤ) : ℝ)| ≤ _
    rw [Int.cast_mul, abs_mul, abs_of_pos hm']
    exact mul_le_mul_of_nonneg_left hb hm'.le
  have hmspread (k : Fin G.clocks.length) (j : P) :
      |forcingClockRelativePhase (labels ref) (mainClock k) j| ≤ (m : ℝ) * Y ^ (-c₀) := by
    have hb := G.physical.phase_cap {k} (labels.symm j)
    simp only [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at hb
    have he := spectralClockOrientedMainClock_phase G m {k} (labels.symm j)
    simp only [Finset.sum_singleton, Equiv.apply_symm_apply] at he
    rw [show mainClock = spectralClockOrientedMainClock G m from rfl, he, abs_mul, abs_of_pos hm']
    exact mul_le_mul_of_nonneg_left hb hm'.le
  have hmerror :=
    (spectralClockOrientedMainPoint_controls labels frame p q hwall G hc hprimeMin hY hQ hHigh m hm).2.1
  have htagH : ∀ a ∈ tags, ∀ j, |(value a j : ℝ)| ≤ Hcap a := by
    intro a _ j
    cases a with
    | none =>
      have hs := setup.height j
      have habs : |(setup.short j : ℝ)| = ((setup.short j).natAbs : ℝ) := by
        rw [abs_of_neg (by exact_mod_cast setup.negative j), ← Int.cast_neg]
        have he : -setup.short j = ((setup.short j).natAbs : ℤ) := by
          have hn := setup.negative j
          omega
        rw [he, Int.cast_natCast]
      change |(setup.short j : ℝ)| ≤ setup.U
      rw [habs]
      exact_mod_cast (show (setup.short j).natAbs ≤ setup.U by omega)
    | some a =>
      cases a with
      | inl k => exact hmheight k j
      | inr k => exact (hlong k j).1
  have htagS : ∀ a ∈ tags, ∀ j, |forcingClockRelativePhase (labels ref) (value a) j| ≤ Scap a := by
    intro a _ j
    cases a with
    | none => exact setup.spread j
    | some a =>
      cases a with
      | inl k => exact hmspread k j
      | inr k => exact (hlong k j).2
  have htagE : ∀ a ∈ tags, ∀ j,
      |forcingClockRelativePhase (labels ref) (value a) j - gap a j| ≤ Ecap a := by
    intro a _ j
    cases a with
    | none => simp [gap, value, Ecap, clockRoleCap, forcingClockRosterTagPhase]
    | some a =>
      cases a with
      | inr k => simp [gap, value, Ecap, clockRoleCap, forcingClockRosterTagPhase]
      | inl k =>
        change |forcingClockRelativePhase (labels ref) (mainClock k) j - chart j (mainPoint k)| ≤ η
        simpa only [Finset.sum_singleton, abs_sub_comm] using hmerror {k} j
  have heq : word = forcingSourcePhysicalFactors slots clock amp steps μ₀ setup.short
      (G.physical.word.map (fun z j => z (labels.symm j))) :=
    spectralClockOrientedMainClock_actual_word G slots clock amp steps μ₀ setup.short
  refine ⟨heq, ?_, ?_⟩
  · rw [forcingPacketSign_mass]
    congr 1
    simp only [word, forcingClockRosterWord, forcingClockRosterTags, List.length_map,
      List.length_append, List.length_cons, List.length_ofFn]
    omega
  · apply @forcing_actual_clock_packet_of_corners P _ I (clockWallTargetBase W u ref p q × ℝ) _ _ wallProduct
      hP (labels ref) order Y B ℓ₀ D cgap κ M T V hℓ₀ hperiod hsep setup
      value tags (forcingClockRosterTags_nodup _ _) Hcap Scap Ecap gap chart
      htagH htagS htagE base time y εbase εchart ht hbase hbaseChart
    · simpa only [Scap, tags, sum_clockRoleCap] using hbudget
    · simpa only [Hcap, tags, sum_clockRoleCap] using hroom
    · simpa only [Hcap, tags, sum_clockRoleCap] using hleft
    · simpa only [Hcap, tags, sum_clockRoleCap] using hright
    · simpa only [Ecap, tags, sum_clockRoleCap, mul_zero, zero_add, add_zero] using herr

end Erdos269Proof

end

/- Inlined local module ForcingFrameBasePhaseError. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Actual base clock times compared with the model reference used to select the corners. -/

namespace Erdos269Proof.PrimeSpectralMeshFrame

theorem forcing_base_model_time_error
    {r : ℕ} {P : Finset ℕ} (labels : Fin r ≃ P) {ref : Fin r}
    {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (labels i : ℕ)))
      ref X h H τ ℓ μ g c)
    (hc : 0 < c) (hprime : ∀ i, c ≤ spectralReciprocals (fun j => (labels j : ℕ)) i)
    (p q : Fin r)
    (hwall : clockWallTargetForm (integerColumnSpace frame.columns)
      (frame.speed : EuclideanSpace ℝ (Fin r)) ref p q ≠ 0)
    (x : frame.lattice) {B : ℝ} (hB : 0 ≤ B)
    (hheight : ∀ i, |(frame.integralCoordinates x i : ℝ)| ≤ B) (i : Fin r) :
    let W := integerColumnSpace frame.columns
    let u := (frame.speed : EuclideanSpace ℝ (Fin r))
    let split := clockWallTargetSplit W u ref p q hwall
    let phase := frame.clockCurvaturePhaseSplit hc p q hwall
      (sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed
        (x : W))
    |(frame.integralCoordinates x i : ℝ) * Real.log (labels i : ℕ) - frame.time x -
      (@forcingClockProductChart r P (clockWallTargetBase W u ref p q) _
        (clockReferenceWallNormedSpace W u ref p q) labels W u ref split) (labels i) phase| ≤
        B * X ^ (g - τ - ℓ) / c ^ 2 := by
  dsimp only
  let W := integerColumnSpace frame.columns
  let u := (frame.speed : EuclideanSpace ℝ (Fin r))
  let z := ((x : W) : EuclideanSpace ℝ (Fin r))
  let v := spectralReciprocals (fun j => (labels j : ℕ))
  let δ := X ^ (g - τ - ℓ)
  have hui : 0 < u i := hc.trans_le (frame.speed_ge i)
  have hur : 0 < u ref := hc.trans_le (frame.speed_ge ref)
  have hvi : 0 < v i := hc.trans_le (hprime i)
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (frame.speed_close i)
  rw [frame.integral_coordinates_apply x i, frame.clockCurvaturePhaseSplit_projection hc p q hwall,
    meshReferenceTime_apply]
  simp only [forcingClockProductChart, Equiv.symm_apply_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
  change |z i * Real.log (labels i : ℕ) - z ref / u ref -
    clockWallCovector u i ref (clockWallReferenceProjection u ref z)| ≤ B * δ / c ^ 2
  rw [clockWallCovector_apply_reference u z hui.ne' hur.ne' ref, clockWallCovector_apply]
  have hlog : z i * Real.log (labels i : ℕ) = z i / v i := by
    simp [v, spectralReciprocals, div_inv_eq_mul]
  rw [hlog, show z i / v i - z ref / u ref - (z i / u i - z ref / u ref) =
    z i / v i - z i / u i by ring]
  rw [show z i / v i - z i / u i = z i * (u i - v i) / (u i * v i) by
    field_simp [hui.ne', hvi.ne'] <;> ring]
  rw [abs_div, abs_mul, abs_sub_comm (u i), abs_of_pos (mul_pos hui hvi)]
  have hnum : |z i| * |v i - u i| ≤ B * δ :=
    mul_le_mul (by simpa only [frame.integral_coordinates_apply] using hheight i)
      (frame.speed_close i) (abs_nonneg _) hB
  have hden : c ^ 2 ≤ u i * v i := by
    simpa only [pow_two] using mul_le_mul (frame.speed_ge i) (hprime i) hc.le hui.le
  exact div_le_div₀ (mul_nonneg hB hδ) hnum (sq_pos_of_pos hc) hden

theorem forcing_base_integral_coordinates_bounds
    {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c) (hc : 0 < c)
    (x : frame.lattice) {T w : ℝ} (ht₀ : 0 ≤ frame.time x) (ht : frame.time x ≤ T)
    (hphase : ‖sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed x‖ ≤ w)
    (i : Fin r) :
    c * frame.time x - w ≤ (frame.integralCoordinates x i : ℝ) ∧
      |(frame.integralCoordinates x i : ℝ)| ≤ T * (‖WithLp.toLp 2 v‖ + (r : ℝ) * c) + w := by
  let W := integerColumnSpace frame.columns
  let φ := sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed
  let y := φ (x : W)
  let yᵢ := ((y : W) : EuclideanSpace ℝ (Fin r)) i
  let u := frame.speed
  let t := frame.time (x : W)
  let M := ‖WithLp.toLp 2 v‖ + (r : ℝ) * c
  have hdecomp : (x : W) = t • u + (y : W) := by
    change (x : W) = t • u + ((x : W) - t • u)
    abel
  have hcoord : (frame.integralCoordinates x i : ℝ) = t * (u : EuclideanSpace ℝ (Fin r)) i + yᵢ := by
    rw [frame.integral_coordinates_apply]
    exact congrArg (fun z : W => (z : EuclideanSpace ℝ (Fin r)) i) hdecomp
  have hy : |yᵢ| ≤ w := by
    apply le_trans _ hphase
    change |((y : W) : EuclideanSpace ℝ (Fin r)) i| ≤ ‖((y : W) : EuclideanSpace ℝ (Fin r))‖
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ i
  have hu := frame.speed_ge i
  have hAbsU : |(u : EuclideanSpace ℝ (Fin r)) i| ≤ M := by
    have h := (frame.uniform_reference_bounds hc).2.1
    apply le_trans _ h
    change |(u : EuclideanSpace ℝ (Fin r)) i| ≤ ‖(u : EuclideanSpace ℝ (Fin r))‖
    rw [← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ i
  constructor
  · rw [hcoord]
    have hlow := mul_le_mul_of_nonneg_left hu ht₀
    linarith only [hlow, (abs_le.mp hy).1]
  · rw [hcoord]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg ht₀]
    exact add_le_add (mul_le_mul ht hAbsU (abs_nonneg _) (ht₀.trans ht)) hy

end Erdos269Proof.PrimeSpectralMeshFrame


end

/- Inlined local module ForcingFrameCornerClock. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Actual base exponents and relative times on the selected forcing tube. -/
namespace Erdos269Proof.PrimeSpectralMeshFrame



theorem forcing_corner_base_clock_bounds
    {r : ℕ} {P : Finset ℕ} (labels : Fin r ≃ P) {ref : Fin r}
    {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (labels i : ℕ)))
      ref X h H τ ℓ μ g c)
    (hc : 0 < c) (hprime : ∀ i, c ≤ spectralReciprocals (fun j => (labels j : ℕ)) i)
    (p q : Fin r)
    (hwall : clockWallTargetForm (integerColumnSpace frame.columns)
      (frame.speed : EuclideanSpace ℝ (Fin r)) ref p q ≠ 0)
    (x : frame.lattice) {T w : ℝ} (ht₀ : 0 ≤ frame.time x) (ht : frame.time x ≤ T)
    (hphase : ‖sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed x‖ ≤ w) :
    let W := integerColumnSpace frame.columns
    let u := (frame.speed : EuclideanSpace ℝ (Fin r))
    let split := clockWallTargetSplit W u ref p q hwall
    let y := frame.clockCurvaturePhaseSplit hc p q hwall
      (sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed (x : W))
    let Hbase := T * (‖WithLp.toLp 2 (spectralReciprocals (fun i => (labels i : ℕ)))‖ + (r : ℝ) * c) + w
    let εchart := Hbase * X ^ (g - τ - ℓ) / c ^ 2
    ∀ j : P, let base := (frame.integralCoordinates x (labels.symm j) : ℝ)
      |base * Real.log (j : ℕ) - frame.time x -
        (@forcingClockProductChart r P (clockWallTargetBase W u ref p q) _
          (clockReferenceWallNormedSpace W u ref p q) labels W u ref split) j y| ≤ εchart ∧
      |base * Real.log (j : ℕ) - frame.time x| ≤ εchart + (2 / c) * 2 * w := by
  intro W u split y Hbase εchart j base
  let wallProduct : NormedSpace ℝ (clockWallTargetBase W u ref p q × ℝ) :=
    @Prod.normedSpace ℝ (clockWallTargetBase W u ref p q) ℝ _ _ _
      (clockReferenceWallNormedSpace W u ref p q) _
  let chart :=
    @forcingClockProductChart r P (clockWallTargetBase W u ref p q) _
      (clockReferenceWallNormedSpace W u ref p q) labels W u ref split
  have hT : 0 ≤ T := ht₀.trans ht
  have hw : 0 ≤ w := (norm_nonneg _).trans hphase
  have hHbase : 0 ≤ Hbase := by dsimp [Hbase]; positivity
  have hheight (i : Fin r) : |(frame.integralCoordinates x i : ℝ)| ≤ Hbase :=
    (frame.forcing_base_integral_coordinates_bounds hc x ht₀ ht hphase i).2
  have hb := frame.forcing_base_model_time_error labels hc hprime p q hwall x hHbase hheight
    (labels.symm j)
  have hbase : |base * Real.log (j : ℕ) - frame.time x -
      chart j y| ≤ εchart := by
    simpa only [Equiv.apply_symm_apply] using hb
  refine ⟨hbase, ?_⟩
  have hchart := @forcingClockProductChart_norm_le witnessLatticeDiscrete columnSpaceLatticeFull r P (clockWallTargetBase W u ref p q) _
    (clockReferenceWallNormedSpace W u ref p q) labels W u ref split c 2 hc frame.speed_ge
    (clockWallTargetSplit_symm_norm_le W u ref p q hwall) j
  have hy : ‖y‖ ≤ w :=
    (frame.clockCurvaturePhaseSplit_point_norm_le hc p q hwall _).trans hphase
  have hp : |chart j y| ≤ (2 / c) * 2 * w := by
    rw [← Real.norm_eq_abs]
    exact (@ContinuousLinearMap.le_opNorm ℝ ℝ (clockWallTargetBase W u ref p q × ℝ) ℝ
      _ _ _ _ wallProduct _ _ _ (chart j) y).trans
      (mul_le_mul hchart hy (norm_nonneg _) (by positivity))
  have htri := abs_add_le (base * Real.log (j : ℕ) - frame.time x -
    chart j y) (chart j y)
  rw [sub_add_cancel] at htri
  exact htri.trans (add_le_add hbase hp)

end Erdos269Proof.PrimeSpectralMeshFrame

end

/- Inlined local module ForcingSelectedCornerClock. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! The base clock estimates for any four corners selected from a bounded phase cell. -/
namespace Erdos269Proof.PrimeSpectralMeshFrame



theorem forcing_selected_corner_clock_bounds
    {r : ℕ} {P : Finset ℕ} (labels : Fin r ≃ P) {ref : Fin r}
    {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun i => (labels i : ℕ)))
      ref X h H τ ℓ μ g c)
    (hc : 0 < c) (hprime : ∀ i, c ≤ spectralReciprocals (fun j => (labels j : ℕ)) i)
    (p q : Fin r)
    (hwall : clockWallTargetForm (integerColumnSpace frame.columns)
      (frame.speed : EuclideanSpace ℝ (Fin r)) ref p q ≠ 0)
    {Profile : Type*} {bad : Finset frame.lattice} {profile : frame.lattice → Profile}
    {times : Set ℝ} {phaseCenter : frame.time.toLinearMap.ker}
    {curvature : ℝ → frame.time.toLinearMap.ker → ℝ}
    {T T₀ t₀ b ρ m q₀ w : ℝ} {x : Fin 4 → frame.lattice}
    (selected : ForcingSelectedCorners frame.time frame.speed frame.reference_time_speed
      bad profile times phaseCenter curvature T T₀ t₀ b ρ m q₀ x)
    (hT : 0 ≤ T) (hw : ‖phaseCenter‖ + b ≤ w) :
    let W := integerColumnSpace frame.columns
    let u : EuclideanSpace ℝ (Fin r) := frame.speed
    let chart :=
      @forcingClockProductChart r P (clockWallTargetBase W u ref p q) _
        (clockReferenceWallNormedSpace W u ref p q) labels W u ref (clockWallTargetSplit W u ref p q hwall)
    let y (i : Fin 4) := frame.clockCurvaturePhaseSplit hc p q hwall
      (sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed (x i))
    let Hbase := T * (‖WithLp.toLp 2 (spectralReciprocals (fun i => (labels i : ℕ)))‖ + (r : ℝ) * c) + w
    let εchart := Hbase * X ^ (g - τ - ℓ) / c ^ 2
    let base (i : Fin 4) (j : P) : ℤ := frame.integralCoordinates (x i) (labels.symm j)
    (∀ i, T / 2 ≤ frame.time (x i) ∧ frame.time (x i) ≤ T) ∧
    (∀ i j, |(base i j : ℝ) * Real.log (j : ℕ) - frame.time (x i)| ≤ εchart + (2 / c) * 2 * w) ∧
    (∀ i j, |(base i j : ℝ) * Real.log (j : ℕ) - frame.time (x i) - chart j (y i)| ≤ εchart) := by
  intro W u chart y Hbase εchart base
  have hphase (i : Fin 4) :
      ‖sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed (x i)‖ ≤ w := by
    have hi := Metric.mem_closedBall.mp (selected.phase_mem i)
    rw [dist_eq_norm] at hi
    let z := sourceChamberPhaseCoordinate frame.time frame.speed frame.reference_time_speed (x i)
    calc
      ‖z‖ = ‖z - phaseCenter + phaseCenter‖ := by rw [sub_add_cancel]
      _ ≤ ‖z - phaseCenter‖ + ‖phaseCenter‖ := norm_add_le _ _
      _ ≤ w := by change ‖z - phaseCenter‖ ≤ b at hi; linarith only [hw, hi]
  have hb (i : Fin 4) (j : P) :=
    frame.forcing_corner_base_clock_bounds labels hc hprime p q hwall (x i)
      ((by positivity : 0 ≤ T / 2).trans (selected.window_mem i).1) (selected.window_mem i).2 (hphase i) j
  exact ⟨selected.window_mem, fun i j => (hb i j).2, fun i j => (hb i j).1⟩

end Erdos269Proof.PrimeSpectralMeshFrame

end

/- Inlined local module ForcingClockBandWordBounds. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Bounds on the realized initial, short and recursive factors in one multiplier band. -/
namespace Erdos269Proof

open scoped Classical

theorem ForcingClockPreband.short_controls {P : Finset ℕ} {ref : P} {Y B ℓ D c κ : ℝ}
    (setup : ForcingClockPreband P ref Y B ℓ D c κ) :
    (1 : ℝ) ≤ setup.U ∧
      (∀ p, setup.short p < 0 ∧ |(setup.short p : ℝ)| ≤ (setup.U : ℝ)) ∧
      (∀ p, |forcingClockRelativePhase ref setup.short p| ≤ 1 / 4) := by
  have hU : 1 ≤ setup.U :=
    setup.H_pos.trans_le ((Nat.le_add_right _ _).trans (setup.height ref))
  refine ⟨by exact_mod_cast hU, fun p => ⟨setup.negative p, ?_⟩, fun p => ?_⟩
  · have hle : (setup.short p).natAbs ≤ setup.U :=
      (Nat.le_add_left _ _).trans (setup.height p)
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hle
  · exact (setup.spread p).trans
      (div_le_div_of_nonneg_right setup.tolerance_le_one (by norm_num))

theorem sourceStageScaledClocks_subset_controls {P : Finset ℕ} {ι : Type*}
    (ref : P) (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ)
    (steps : ℕ) (μ₀ : ℤ) (hamp : ∀ k < steps, 0 < amp k) (hμ₀ : 0 < μ₀)
    (height spread : ℕ → ℝ)
    (hheight : ∀ k < steps, ∀ j ∈ slots k, ∀ p, |(clock k j p : ℝ)| ≤ height k)
    (hspread : ∀ k < steps, ∀ j ∈ slots k, ∀ p,
      |forcingClockRelativePhase ref (clock k j) p| ≤ spread k)
    {maxLong : ℕ} (hcount : ∑ k ∈ Finset.range steps, (slots k).card ≤ maxLong)
    {longHeight longSpread : ℝ} (hheight₀ : 0 ≤ longHeight) (hspread₀ : 0 ≤ longSpread)
    (hLongHeight : ∀ k < steps, (sourceStageFactorScale amp steps μ₀ k : ℝ) * height k ≤ longHeight)
    (hLongSpread : ∀ k < steps, (sourceStageFactorScale amp steps μ₀ k : ℝ) * spread k ≤ longSpread) :
    let long := sourceStageScaledClocks slots clock amp steps μ₀
    long.length ≤ maxLong ∧ ∀ V : Finset (Fin long.length), ∀ p,
      |((∑ i ∈ V, long.get i) p : ℝ)| ≤ (maxLong : ℝ) * longHeight ∧
      |forcingClockRelativePhase ref (∑ i ∈ V, long.get i) p| ≤ (maxLong : ℝ) * longSpread := by
  intro long
  have hlen : long.length ≤ maxLong := (sourceStageScaledClocks_length slots clock amp steps μ₀).le.trans hcount
  have hget (j : Fin long.length) :
      ∀ p, |(long.get j p : ℝ)| ≤ longHeight ∧ |forcingClockRelativePhase ref (long.get j) p| ≤ longSpread := by
    obtain ⟨k, hk, _, _, _, hb⟩ := sourceStageScaledClocks_physical_bounds ref slots clock amp
      hamp hμ₀ height spread hheight hspread (List.get_mem long j)
    exact fun p => ⟨(hb p).1.trans (hLongHeight k hk), (hb p).2.trans (hLongSpread k hk)⟩
  refine ⟨hlen, fun V p => ?_⟩
  have hcard : (V.card : ℝ) ≤ maxLong := by
    exact_mod_cast (show V.card ≤ long.length by simpa using Finset.card_le_univ V).trans hlen
  constructor
  · rw [Finset.sum_apply, Int.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => (hget j p).1).trans ?_)
    simpa using mul_le_mul_of_nonneg_right hcard hheight₀
  · rw [map_sum, Finset.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => (hget j p).2).trans ?_)
    simpa using mul_le_mul_of_nonneg_right hcard hspread₀

end Erdos269Proof

end

/- Inlined local module ForcingLiteralArcEvaluation. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! The terminal arc evaluation is independent of the finite-type enumeration. -/
namespace Erdos269Proof.PrimeSpectralMeshFrame

open scoped Classical

theorem mainArcAt_with_instances
    {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ} {Clock : Type*}
    (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)
    (period : Fin r → ℝ) (own : Fin r → Clock → ℤ)
    (label : ForcingOriginalArc r Clock) (x : frame.lattice)
    (F : Fintype (MainComplement (Fin r) label.row))
    (D : DecidableEq (MainComplement (Fin r) label.row)) :
    frame.mainArcAt period own label x =
      @mainRowTerminalArc (MainComplement (Fin r) label.row) Clock F D
        (fun k => period k) (period label.row) (own label.row) label.ret label.box label.free
        label.multiplier (frame.integralCoordinates x label.row + (label.eventOffset + label.longOffset -
          label.shortIndex + label.multiplier * label.unused)) := by
  dsimp only [mainArcAt]
  congr! 1 <;> exact Subsingleton.elim _ _

theorem mainBadOn_with_instances
    {r : ℕ} {v : Fin r → ℝ} {ref : Fin r} {X h H τ ℓ μ g c : ℝ} {Clock : Type*}
    (frame : PrimeSpectralMeshFrame v ref X h H τ ℓ μ g c)
    (tube : SourceStageProspectiveTube frame.lattice frame.time frame.speed frame.reference_time_speed)
    (period : Fin r → ℝ) (own : Fin r → Clock → ℤ)
    (label : ForcingOriginalArc r Clock)
    (F : Fintype (MainComplement (Fin r) label.row))
    (D : DecidableEq (MainComplement (Fin r) label.row)) :
    frame.mainBadOn tube period own label =
      tube.bases.filter (fun x =>
        @mainRowTerminalArc (MainComplement (Fin r) label.row) Clock F D
          (fun k => period k) (period label.row) (own label.row) label.ret label.box label.free
          label.multiplier (frame.integralCoordinates x label.row + (label.eventOffset + label.longOffset -
            label.shortIndex + label.multiplier * label.unused)) ≠ 0) := by
  ext x
  simp only [mainBadOn, Finset.mem_filter, frame.mainArcAt_with_instances period own label x F D]

end Erdos269Proof.PrimeSpectralMeshFrame

end

/- Inlined local module ForcingLiteralArcDigits. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The actual right and central copied digits with a base-independent drift. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section

private theorem ownClockPacket_mul_translate (L : List ℤ) (f : ℤ → ℤ) (k d n : ℤ) :
    ownClockPacket L (fun t => k * f (t - d)) n = k * ownClockPacket L f (n - d) := by
  induction L generalizing n with
  | nil => rfl
  | cons e L ih =>
    simp only [ownClockPacket, ownClockDifference, ih]
    rw [show n + e - d = n - d + e by ring]
    ring

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)

def literalOrientedWord : List (P → ℤ) := G.physical.word.map (fun e q => e (p.symm q))

def literalRowDrift (i : Fin r) (s : MainFundedChart i A Y γ ε bands) (m : ℤ) : ℤ :=
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  if mainRowTerminal s.band then mainRowTerminalDrift s.box (G.literalArcFree i s) (G.returns i s) m
  else mainRowEarlyDrift (G.returns i s) s m

def literalDigitDrift (m : ℤ) (long : List (P → ℤ)) (short : P → ℤ) (a : P × ℤ) : ℝ :=
  (-1 : ℝ) ^ G.physical.reversed.length *
    (-((forcingPacketTerms (long.map (forcingOwnClock a.1))).map (fun t => (t.1 : ℝ) *
      ∑ _j ∈ Finset.range (short a.1).natAbs, ((G.literalRootTerms a).map
        (fun b => (b.1 : ℝ) * (G.literalRowDrift (p.symm a.1) b.2.1 m : ℝ))).sum)).sum)


theorem literalRoot_error_bound {X h H τ ℓ μ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun k => (p k : ℕ))) ref X h H τ ℓ μ g c)
    (events : Finset (P × ℤ)) (long : List (P → ℤ)) (short : P → ℤ)
    (x : frame.lattice) (m : ℤ)
    (a : P × ℤ) (t : ℤ × ℤ) (j : ℕ)
    (s : LiteralRootTerm (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) a)
    (ha : a ∈ events) (ht : t ∈ forcingPacketTerms (long.map (forcingOwnClock a.1)))
    (hj : j < (short a.1).natAbs) (hs : s ∈ G.literalRootTerms a)
    (hP : ∀ q ∈ P, q.Prime) (hY : 0 < Y) (hA : 0 ≤ A) (hm : 0 ≤ m)
    {B : ℝ} (hB : 0 ≤ B) :
    let period := mainRowPeriods (fun k => (p k : ℕ))
    let i := p.symm a.1
    let ret := G.returns i s.2.1
    let n := frame.integralCoordinates x i +
      (a.2 + t.2 - (j : ℤ) + m * (s.2.2 - G.literalReflection i))
    letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
    mainRowCutoffReady (fun k : MainComplement (Fin r) i => period k) (period i)
      bands (mainFundedBandCap A Y γ ε bands) (ret.clock i) m n →
    ((m : ℝ) * (4 * Y ^ (-b)) / period (G.literalArcFree i s.2.1) < 1) →
    (∀ key ∈ G.literalArcKeys events long short,
      frame.mainArcAt period (fun i e => e i) (G.literalArc m key) x = 0) →
    (¬mainRowTerminal s.2.1.band →
      |(mainRowCrossing (fun k : MainComplement (Fin r) i => period k)
        (period i) (fun e => e i) ret s.2.1 m n : ℝ)| ≤ B) →
    |(mainPrimeRowError (fun k => (p k : ℕ)) G.returns i s.2.1 m n : ℝ) -
      (G.literalRowDrift i s.2.1 m : ℝ)| ≤ B := by
  intro period i ret n hcut hsmall hzero hearly
  have hp (k : Fin r) : 0 < period k :=
    Real.log_pos (by exact_mod_cast (hP (p k) (p k).property).one_lt)
  letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
  have he := main_funded_return_error_on_cutoff period hp ref i hA hY bands s.2.1 ret
    (G.returns_valid i s.2.1).1 m n hm hcut
  dsimp only at he
  by_cases hterm : mainRowTerminal s.2.1.band
  · have ⟨hfree,hbot,hw,_,hsupp⟩ := G.literalArcFree_spec i s.2.1 hterm
    have ht' := he.2 _ hfree hbot hsupp (hw ▸ hsmall)
    let key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) :=
      ⟨a,t,j,s⟩
    have hk := (G.mem_literalArcKeys events long short key).mpr ⟨ha,ht,hj,hs,hterm⟩
    have hz := hzero key hk
    have hArcEq := frame.mainArcAt_with_instances period (fun i (e : Fin r → ℤ) => e i)
      (G.literalArc m key) x inferInstance inferInstance
    rw [hArcEq] at hz
    dsimp only [literalArc, key] at hz
    let arc := mainRowTerminalArc (fun k : MainComplement (Fin r) i => period k)
      (period i) (fun e => e i) ret s.2.1.box (G.literalArcFree i s.2.1) m n
    have hArcZero : arc = 0 := by
      dsimp only [arc, i, ret, n]
      convert hz using 1 <;> congr! 1
    rw [mainFundedTerminalError] at ht'
    have heval : mainPrimeRowError (fun k => (p k : ℕ)) G.returns i s.2.1 m n =
        mainRowTerminalDrift s.2.1.box (G.literalArcFree i s.2.1) ret m + arc := by
      dsimp only [mainPrimeRowError, arc]
      convert ht' using 2 <;> congr! 1
    rw [heval, hArcZero, add_zero, literalRowDrift, ite_eq_left hterm, sub_self, abs_zero]
    exact hB
  · change |((mainRowError (fun k : MainComplement (Fin r) i => period k) (period i)
      (fun e => e i) ret s.2.1 m n : ℤ) : ℝ) - _| ≤ B
    rw [he.1 hterm, literalRowDrift, ite_eq_right hterm, Int.cast_add, add_sub_cancel_left]
    exact hearly hterm


theorem literal_own_digit_bound (hP : ∀ q ∈ P, q.Prime) (a : P × ℤ)
    (long : List (P → ℤ)) (short : P → ℤ) (m n : ℤ) (hm : 0 < m) (hshort : short a.1 < 0)
    {B : ℝ} (hB : 0 ≤ B)
    (hroot : ∀ t ∈ forcingPacketTerms (long.map (forcingOwnClock a.1)),
      ∀ j < (short a.1).natAbs, ∀ s ∈ G.literalRootTerms a,
        |(mainPrimeRowError (fun k => (p k : ℕ)) G.returns (p.symm a.1) s.2.1 m
           (n + (a.2 + t.2 - (j : ℤ) + m * (s.2.2 - G.literalReflection (p.symm a.1)))) : ℝ) -
          (G.literalRowDrift (p.symm a.1) s.2.1 m : ℝ)| ≤ B) :
    |(ownClockPacket ((long.map (forcingOwnClock a.1)) ++
        short a.1 :: (G.physical.word.map fun e => m * e (p.symm a.1)))
      (forcingSmoothOwnCount P (a.1 : ℕ)) (n + a.2) : ℝ) -
      G.literalDigitDrift m long short a| ≤
      ((2 : ℝ) ^ long.length * (short a.1).natAbs) *
        (mainPrimeRosterBound r bands * (2 : ℝ) ^ (r * mainPrimeRosterBound r bands)) * B := by
  let i := p.symm a.1
  let f := forcingSmoothOwnCount P (a.1 : ℕ)
  let L := long.map (forcingOwnClock a.1)
  let k := (-1 : ℤ) ^ G.physical.reversed.length
  let d := m * G.literalReflection i
  let v := n + a.2 - d
  have hq : p i = a.1 := p.apply_symm_apply _
  have hneg : short a.1 = -((short a.1).natAbs : ℤ) := by omega
  have hsign : (k : ℝ) = (-1 : ℝ) ^ G.physical.reversed.length := by simp [k]
  have hmain : mainRosterOperator (fun e => e i) m G.clocks
      (forcingSmoothOwnCount (P.erase (a.1 : ℕ)) (a.1 : ℕ)) =
      mainRosterValue (fun e => e i) (mainPrimeRowError (fun j => (p j : ℕ)) G.returns i) m
        (G.terms i) := by simpa only [hq] using G.unreflected_exact i m hm
  have hrefl :
      ownClockPacket (L ++ short a.1 :: (G.physical.word.map fun e => m * e i)) f (n + a.2) =
        k * ownClockPacket (L ++ short a.1 :: (G.clocks.map fun e => m * e i)) f v := by
    have h1 := funext (G.physical.reflected_row i m f)
    change ownClockPacket (G.physical.word.map fun e => m * e i) f =
      (fun t => k * ownClockPacket (G.clocks.map fun e => m * e i) f (t - d)) at h1
    let preword := L ++ [short a.1]
    have hcat (E : List ℤ) : L ++ short a.1 :: E = preword ++ E := by
      simp [preword, List.append_assoc]
    rw [hcat, hcat]
    change ownClockPacket (preword ++ (G.physical.word.map fun e => m * e i)) f (n + a.2) =
        k * ownClockPacket (preword ++ (G.clocks.map fun e => m * e i)) f v
    rw [ownClockPacket_append preword (G.physical.word.map fun e => m * e i) f,
      ownClockPacket_append preword (G.clocks.map fun e => m * e i) f, h1, ownClockPacket_mul_translate]
  have he := forcing_main_roster_clock_digit_bound hP a.1 (fun e => e i)
    (mainPrimeRowError (fun j => (p j : ℕ)) G.returns i) G.clocks (G.terms i) m v
    (short a.1).natAbs L (fun _ _ s => G.literalRowDrift i s.2.1 m) hmain
    (fun t ht j hj s hs => by
      rw [show v + t.2 - (j : ℤ) + m * s.2.2 =
        n + (a.2 + t.2 - (j : ℤ) + m * (s.2.2 - G.literalReflection i)) by dsimp [v, d]; ring]
      exact hroot t ht j (Finset.mem_range.mp hj) s hs)
  have hs := G.term_bounds i
  have hmass := main_unit_roster_mass (G.terms i) G.clocks.length hs.2.1
    (fun a ha => (hs.2.2 a ha).1)
  have hpow := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) G.clock_count
  have hcount : ((G.terms i).length : ℝ) ≤ mainPrimeRosterBound r bands := by exact_mod_cast hs.1
  have hmass' := hmass.trans (mul_le_mul hcount hpow (by positivity) (by positivity))
  have hk : |(k : ℝ)| = 1 := by rw [hsign, abs_pow]; norm_num
  dsimp only at he
  rw [hrefl, Int.cast_mul, literalDigitDrift, ← hsign, ← mul_sub, abs_mul, hk, one_mul]
  nth_rw 1 [hneg]
  apply he.trans
  rw [List.length_map, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hmass' (by positivity)) hB


theorem literal_source_digit_bound (hP : ∀ q ∈ P, q.Prime) (a : P × ℤ)
    {ι : Type*} (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ)
    (steps : ℕ) (μ : ℤ) (short : P → ℤ) (base : P → ℤ)
    (hshort : short a.1 < 0) {B : ℝ} (hB : 0 ≤ B) :
    let long := sourceStageScaledClocks slots clock amp steps μ
    let m := sourceStageInitialScale amp steps μ
    let word := forcingSourcePhysicalFactors slots clock amp steps μ short G.literalOrientedWord
    0 < m →
    (∀ d, 0 ≤ (base + forcingPacketShift word d) a.1 + a.2) →
    (∀ t ∈ forcingPacketTerms (long.map (forcingOwnClock a.1)),
      ∀ j < (short a.1).natAbs, ∀ s ∈ G.literalRootTerms a,
        |(mainPrimeRowError (fun k => (p k : ℕ)) G.returns (p.symm a.1) s.2.1 m
           (base a.1 + (a.2 + t.2 - (j : ℤ) + m * (s.2.2 - G.literalReflection (p.symm a.1)))) : ℝ) -
          (G.literalRowDrift (p.symm a.1) s.2.1 m : ℝ)| ≤ B) →
    |forcingCopySum (forcingPacketSign word) (fun d =>
        (primeClockDigit P (clockCopyEvent (base + forcingPacketShift word d) a)).2) -
      G.literalDigitDrift m long short a| ≤
      ((2 : ℝ) ^ long.length * (short a.1).natAbs) *
        (mainPrimeRosterBound r bands * (2 : ℝ) ^ (r * mainPrimeRosterBound r bands)) * B := by
  intro long m word hm hlive hroot
  rw [forcing_actual_filtered_digit P word base a hlive]
  have hw : word.map (forcingOwnClock a.1) =
      long.map (forcingOwnClock a.1) ++
        short a.1 :: (G.physical.word.map fun e => m * e (p.symm a.1)) := by
    dsimp only [word, long, m]
    rw [forcingSourcePhysicalFactors_own, sourceStageScaledClocks_map]
    simp only [literalOrientedWord, List.map_map, Function.comp_def]
    rfl
  rw [hw]
  exact G.literal_own_digit_bound hP a long short m (base a.1) hm hshort hB hroot

end MainPrimeOrientedRoster
end
end Erdos269Proof

end

/- Inlined local module ForcingLiteralArcEndgame. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! A common digit estimate at the literal labels of all surviving bases. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
    {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))}
    {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
    (G : MainPrimeOrientedRoster p ref W A Q Y γ ε c₀ a₀ ν b bands)


theorem literal_source_digit_bound_of_crossings
    {X h H τ ℓ μₛ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun k => (p k : ℕ))) ref X h H τ ℓ μₛ g c)
    (x : frame.lattice) (hP : ∀ q ∈ P, q.Prime) (a : P × ℤ)
    (events : Finset (P × ℤ)) (ha : a ∈ events)
    {ι : Type*} (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ)
    (steps : ℕ) (μ : ℤ) (short : P → ℤ) (hshort : short a.1 < 0)
    (L U : ℕ) (hL : ∑ k ∈ Finset.range steps, (slots k).card ≤ L)
    (hU : (short a.1).natAbs ≤ U)
    (hY : 0 < Y) (hA : 0 ≤ A)
    {boost B : ℝ} (hB : 0 ≤ B)
    (hπ : ∀ i, (mainRowPeriods (fun k => (p k : ℕ)) i)⁻¹ ≤ Q)
    (hsmall : 4 * Q * Y ^ (-(b - boost)) < 1) :
    let period := mainRowPeriods (fun k => (p k : ℕ))
    let m := sourceStageInitialScale amp steps μ
    let long := sourceStageScaledClocks slots clock amp steps μ
    let base (q : P) := frame.integralCoordinates x (p.symm q)
    let word := forcingSourcePhysicalFactors slots clock amp steps μ short G.literalOrientedWord
    0 < m → (m : ℝ) ≤ Y ^ boost →
    (∀ d, 0 ≤ (base + forcingPacketShift word d) a.1 + a.2) →
    (∀ key ∈ G.literalAllKeys events long short,
      let i := p.symm key.1.1
      letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      mainRowCutoffReady (fun j : MainComplement (Fin r) i => period j) (period i)
        bands (mainFundedBandCap A Y γ ε bands) ((G.returns i key.2.2.2.2.1).clock i) m
        (frame.integralCoordinates x i + G.literalOffset m key)) →
    (∀ key ∈ G.literalArcKeys events long short,
      frame.mainArcAt period (fun i e => e i) (G.literalArc m key) x = 0) →
    (∀ key ∈ G.literalCrossingKeys events long short, |(G.literalCrossingAt frame m key x : ℝ)| ≤ B) →
    |forcingCopySum (forcingPacketSign word) (fun d =>
        (primeClockDigit P (clockCopyEvent (base + forcingPacketShift word d) a)).2) -
      G.literalDigitDrift m long short a| ≤
      ((2 : ℝ) ^ L * U) *
        (mainPrimeRosterBound r bands * (2 : ℝ) ^ (r * mainPrimeRosterBound r bands)) * B := by
  intro period m long base word hm hmCap hlive hcut hzero hfiber
  have hscale (j : Fin r) : (m : ℝ) * (4 * Y ^ (-b)) / period j < 1 := by
    have hp : 0 < period j :=
      Real.log_pos (by exact_mod_cast (hP (p j) (p j).property).one_lt)
    have hmR : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.le
    have he := forcing_main_terminal_scaled_width hY hp
      hmR (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (0 : ℝ) ≤ 1)
      (by simpa using hmCap) (show |4 * Y ^ (-b)| ≤ 4 * Y ^ (-b) by
        rw [abs_of_nonneg (by positivity)]) (hπ j)
    exact (le_abs_self _).trans_lt ((by simpa only [one_mul] using he :
      |(m : ℝ) * (4 * Y ^ (-b)) / period j| ≤ 4 * Q * Y ^ (-(b - boost))).trans_lt hsmall)
  have hd := G.literal_source_digit_bound hP a slots clock amp steps μ short base hshort hB hm hlive
    (fun t ht j hj s hs => by
      let key : LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands) :=
        ⟨a,t,j,s⟩
      have hk := (G.mem_literalAllKeys events long short key).mpr ⟨ha,ht,hj,hs⟩
      exact G.literalRoot_error_bound frame events long short x m a t j s ha ht hj hs hP hY hA hm.le hB
        (hcut key hk) (hscale _) hzero (fun hs' => by
          have hkc := (G.mem_literalCrossingKeys events long short key).mpr ⟨ha,ht,hj,hs,hs'⟩
          exact hfiber key hkc))
  have hlen : long.length ≤ L := by
    dsimp only [long]
    rw [sourceStageScaledClocks_length]
    exact hL
  exact hd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) hlen) (by exact_mod_cast hU)
      (by positivity) (by positivity)) (by positivity)) hB)

theorem literal_crossing_bound_of_sparse_dense
    {X h H τ ℓ μₛ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun k => (p k : ℕ))) ref X h H τ ℓ μₛ g c)
    (x : frame.lattice) (m : ℤ) (events : Finset (P × ℤ))
    (long : List (P → ℤ)) (short : P → ℤ)
    (sparse : Finset (LiteralArcKey (p := p) (A := A) (Y := Y) (γ := γ) (ε := ε) (bands := bands)))
    {B : ℝ} (hB : 0 ≤ B)
    (hs : ∀ key ∈ sparse, G.literalCrossingAt frame m key x = 0)
    (hd : ∀ key ∈ G.literalCrossingKeys events long short, key ∉ sparse →
      ((G.literalCrossingSet frame m key x).ncard : ℝ) ≤ B) :
    ∀ key ∈ G.literalCrossingKeys events long short, |(G.literalCrossingAt frame m key x : ℝ)| ≤ B := by
  intro key hk
  by_cases h : key ∈ sparse
  · simpa only [hs key h, Int.cast_zero, abs_zero] using hB
  · exact (G.abs_literalCrossingAt frame m key x).trans_le (hd key hk h)

end MainPrimeOrientedRoster
end
end Erdos269Proof

end

/- Inlined local module ForcingLiteralPacketDigits. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]


/-! Simultaneous digit bounds on the roster used by the genuine copy word. -/
namespace Erdos269Proof

open scoped Classical

noncomputable section


def forcingLiteralDigitBudget (r bands L U : ℕ) (B : ℝ) : ℝ :=
  ((2 : ℝ) ^ L * U) *
    (mainPrimeRosterBound r bands * (2 : ℝ) ^ (r * mainPrimeRosterBound r bands)) * B

theorem forcingLiteralDigitBudget_nonneg (r bands L U : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    0 ≤ forcingLiteralDigitBudget r bands L U B := by
  unfold forcingLiteralDigitBudget
  positivity

namespace MainPrimeOrientedRoster

variable {r : ℕ} {P : Finset ℕ} {p : Fin r ≃ P} {ref : Fin r}
  {W : Submodule ℝ (EuclideanSpace ℝ (Fin r))} {A Q Y γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}

theorem literal_packet_digits
    {X h H τ ℓ μₛ g c : ℝ}
    (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun k => (p k : ℕ))) ref X h H τ ℓ μₛ g c)
    (G : MainPrimeOrientedRoster p ref (integerColumnSpace frame.columns) A Q Y γ ε c₀ a₀ ν b bands)
    (x : Fin 4 → frame.lattice) (hP : ∀ q ∈ P, q.Prime) (events : Finset (P × ℤ))
    {ι : Type*} (slots : ℕ → Finset ι) (clock : ℕ → ι → P → ℤ) (amp : ℕ → ℤ)
    (steps : ℕ) (μ : ℤ) (short : P → ℤ) (hshort : ∀ p, short p < 0)
    (L U : ℕ) (hL : ∑ k ∈ Finset.range steps, (slots k).card ≤ L)
    (hU : ∀ p, (short p).natAbs ≤ U)
    (hY : 0 < Y) (hA : 0 ≤ A)
    {boost B : ℝ} (hB : 0 ≤ B)
    (hπ : ∀ i, (mainRowPeriods (fun k => (p k : ℕ)) i)⁻¹ ≤ Q)
    (hsmall : 4 * Q * Y ^ (-(b - boost)) < 1)
    (word : List (P → ℤ))
    (hword : word = forcingSourcePhysicalFactors slots clock amp steps μ short G.literalOrientedWord) :
    let period := mainRowPeriods (fun k => (p k : ℕ))
    let m := sourceStageInitialScale amp steps μ
    let long := sourceStageScaledClocks slots clock amp steps μ
    let base (i : Fin 4) (q : P) := frame.integralCoordinates (x i) (p.symm q)
    let D := Fin (forcingPacketTerms word).length
    let center (i : Fin 4 × D) := base i.1 + forcingPacketShift word i.2
    0 < m → (m : ℝ) ≤ Y ^ boost →
    (∀ a ∈ events, ∀ i, 0 ≤ center i a.1 + a.2) →
    (∀ i key, key ∈ G.literalAllKeys events long short →
      let j := p.symm key.1.1
      letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
      mainRowCutoffReady (fun k : MainComplement (Fin r) j => period k) (period j)
        bands (mainFundedBandCap A Y γ ε bands) ((G.returns j key.2.2.2.2.1).clock j) m
        (frame.integralCoordinates (x i) j + G.literalOffset m key)) →
    (∀ i key, key ∈ G.literalArcKeys events long short →
      frame.mainArcAt period (fun i e => e i) (G.literalArc m key) (x i) = 0) →
    (∀ i key, key ∈ G.literalCrossingKeys events long short →
      |(G.literalCrossingAt frame m key (x i) : ℝ)| ≤ B) →
    ∀ a ∈ events, ∀ i,
      |forcingCopySum (forcingPacketSign word) (fun d =>
          (primeClockDigit P (clockCopyEvent (center (i, d)) a)).2) -
        G.literalDigitDrift m long short a| ≤ forcingLiteralDigitBudget r bands L U B := by
  subst word
  intro period m long base D center hm hmcap hlive hcut hzero hcross a ha i
  exact G.literal_source_digit_bound_of_crossings frame (x i) hP a events ha
    slots clock amp steps μ short (hshort a.1) L U hL (hU a.1)
    hY hA hB hπ hsmall hm hmcap (fun d => hlive a ha (i, d))
    (hcut i) (hzero i) (hcross i)

end MainPrimeOrientedRoster

end

end Erdos269Proof

end

/- Inlined local module ForcingAdaptiveSourceSample. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]







/-! The realized source trace and selected spectral corners give an actual initial segment sample. -/
namespace Erdos269Proof

open Filter Set
open scoped Classical

noncomputable section





theorem eventually_forcing_actual_source_prefix_sample
    {P : Finset ℕ} (hP : ∀ j ∈ P, j.Prime) (hr : 3 ≤ P.card) {p₀ : ℕ} (hp₀ : p₀ ∈ P)
    (denominator : ℤ) (order : List P) (horder : order.Nodup) (hall : ∀ j, j ∈ order)
    {s : ℕ} {a σ phaseSaving fiberSlack loss cForce B V S L C₀ C₁ C₂ Cp Cf : ℝ}
    (hcForce : 0 < cForce) (hphaseLoss : loss < 3 * a)
    (htaylor : 7 * a + loss < 1) (hcount : 7 * a + loss < σ)
    (hreplace : 7 * a + loss < phaseSaving)
    (hfiber : 7 * a + loss < (s : ℝ) - 1 - fiberSlack)
    (hB : (P.card : ℝ) + 1 < (P.card : ℝ) * B) (hV : 1 ≤ V)
    (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hCp : 0 ≤ Cp) (hCf : 0 ≤ Cf)
    (hwindow : ∀ Y : ℝ, 1 ≤ Y → ∀ t ∈ Icc (1 : ℝ) (V * Y),
      |(smoothLogCount P t : ℝ) - forcingPrincipal P 0 t| ≤ C₀ * Y ^ ((P.card : ℝ) - 1 - σ) ∧
      |forcingPrincipal P 1 t| ≤ C₁ * Y ^ (P.card - 1) ∧
      |forcingPrincipal P 2 t| ≤ C₂ * Y ^ (P.card - 2)) :
    ∀ᶠ Y : ℝ in atTop,
      ∀ {r : ℕ} (labels : Fin r ≃ P) {ref : Fin r} {X h H τ ℓ μFrame g c : ℝ}
        (frame : PrimeSpectralMeshFrame (spectralReciprocals (fun j => (labels j : ℕ))) ref X h H τ ℓ μFrame g c)
        (hc : 0 < c) (p q : Fin r)
        (hwall : clockWallTargetForm (integerColumnSpace frame.columns)
          (frame.speed : EuclideanSpace ℝ (Fin r)) ref p q ≠ 0)
        (_hprime : ∀ j, c ≤ spectralReciprocals (fun i => (labels i : ℕ)) j)
        {A Q γ ε c₀ a₀ ν b : ℝ} {bands : ℕ}
        (G : MainPrimeOrientedRoster labels ref (integerColumnSpace frame.columns) A Q Y γ ε c₀ a₀ ν b bands)
        (_hA : 0 ≤ A) (_hQ : 0 ≤ Q) (_hHigh : Y ^ (-c₀) ≤ Y ^ (1 - ε))
        {ℓ₀ D cgap κ M : ℝ} (_hℓ₀ : 0 < ℓ₀)
        (_hperiod : ∀ j : P, ℓ₀ ≤ Real.log (j : ℕ) ∧ Real.log (j : ℕ) ≤ M)
        (_hsep : PrimeLogSeparation (fun j : P => (j : ℕ)) cgap κ)
        (setup : ForcingClockPreband P (labels ref) Y B ℓ₀ D cgap κ)
        {ι Profile : Type*} {steps bandStart arity maxLong : ℕ}
        {scaleCap shiftCap ampCap stepCap : ℕ → ℤ}
        (run : SourceStageRealizedTrace (Fin r) frame.lattice ι steps bandStart setup.U arity
          scaleCap shiftCap ampCap stepCap)
        (μ : ℤ) (_hμ : 0 < μ)
        (spread : ℕ → ℝ)
        (_hspread : ∀ k < steps, ∀ z ∈ run.slots k, ∀ j,
          |forcingClockRelativePhase (labels ref) ((run.forcingPrimeClock labels) k z) j| ≤ spread k)
        (_hslots : ∑ k ∈ Finset.range steps, (run.slots k).card ≤ maxLong)
        {longHeight longSpread : ℝ} (_hspread₀ : 0 ≤ longSpread)
        (_hLongHeight : ∀ k < steps, (sourceStageFactorScale run.amplifier steps μ k : ℝ) *
          (stepCap k : ℝ) ≤ longHeight)
        (_hLongSpread : ∀ k < steps, (sourceStageFactorScale run.amplifier steps μ k : ℝ) *
          spread k ≤ longSpread)
        (bad : Finset frame.lattice) (profile : frame.lattice → Profile) {n : ℕ}
        (block : Fin n) {T T₀ radius q₀ w : ℝ} (phaseCenter : frame.time.toLinearMap.ker)
        (x : Fin 4 → frame.lattice) (_hT : 0 ≤ T) (_hball : ‖phaseCenter‖ + radius ≤ w)
        {K : ℝ} (_hK : 0 ≤ K)
        (_hcost : ((order.map (fun j => (j, (0 : ℤ)))).toFinset.prod fun e => ((e.1 : ℕ) : ℝ)) +
          (order.map fun j : P => ((j : ℕ) : ℝ)).prod - 1 ≤ K)
        (_hLclock : K * ((2 / c) * 2) ≤ L)
        {boost crossingBound : ℝ} (_hcrossingBound : 0 ≤ crossingBound)
        (_hπ : ∀ i, (mainRowPeriods (fun k => (labels k : ℕ)) i)⁻¹ ≤ Q)
        (_hsmall : 4 * Q * Y ^ (-(b - boost)) < 1),
      let W := integerColumnSpace frame.columns
      let u : EuclideanSpace ℝ (Fin r) := frame.speed
      let wallProduct : NormedSpace ℝ (clockWallTargetBase W u ref p q × ℝ) :=
        @Prod.normedSpace ℝ (clockWallTargetBase W u ref p q) ℝ _ _ _
          (clockReferenceWallNormedSpace W u ref p q) _
      let chart :=
        @forcingClockProductChart r P (clockWallTargetBase W u ref p q) _
          (clockReferenceWallNormedSpace W u ref p q) labels W u ref (clockWallTargetSplit W u ref p q hwall)
      let long := sourceStageScaledClocks run.slots (run.forcingPrimeClock labels) run.amplifier steps μ
      let m := sourceStageInitialScale run.amplifier steps μ
      let mainClock := spectralClockOrientedMainClock G m
      let mainPoint := spectralClockOrientedMainPoint labels frame p q hwall G hc m
      let word := forcingClockRosterWord mainClock long.get setup.short
      let Copies := ForcingClockRosterIndex mainClock long.get setup.short
      let phase (d : Copies) (z : frame.time.toLinearMap.ker) :=
        @forcingClockRosterPhase P _ _ mainClock long.get setup.short
          (clockWallTargetBase W u ref p q × ℝ) _ wallProduct order (labels ref) chart mainPoint d
          (frame.clockCurvaturePhaseSplit hc p q hwall z)
      let shift (d : Copies) := forcingClockTime (labels ref) (forcingPacketShift word d)
      let width := (Real.log Y) ^ (-D)
      let Hword := ⌈(B * Real.log Y + 2) / ℓ₀⌉₊
      let events := forcingCommonLiteralEvents P Hword setup.cuts.left (2 * width) setup.cuts.right
      let base (x : frame.lattice) (j : P) := frame.integralCoordinates x (labels.symm j)
      let N := r * mainPrimeRosterBound r bands
      let η := 2 * ((m : ℝ) * (2 * Q * (N : ℝ) * Y ^ (1 - ε)) * X ^ (g - τ - ℓ) / c ^ 2)
      let cap := (setup.U : ℝ) +
        (G.clocks.length : ℝ) * ((m : ℝ) * (Q * (Y ^ (1 - ε) + Y ^ (-c₀)))) +
        (long.length : ℝ) * longHeight
      let εchart := (T * (‖WithLp.toLp 2 (spectralReciprocals (fun i => (labels i : ℕ)))‖ +
        (r : ℝ) * c) + w) * X ^ (g - τ - ℓ) / c ^ 2
      let εbase := εchart + (2 / c) * 2 * w
      let digitBudget := forcingLiteralDigitBudget r bands maxLong setup.U crossingBound
      ForcingSelectedCorners frame.time frame.speed frame.reference_time_speed bad profile
        (forcingFullBlock T T₀ block) phaseCenter
        (forcingProjectedCurvature P shift (forcingPacketSign word) phase) T T₀
        (T / 2 + ((block.val : ℝ) + 1 / 2) * T₀) radius (Y ^ (-10 * a)) (Y ^ (1 - 3 * a)) q₀ x →
      cForce * Y ^ ((P.card : ℝ) - 3 - a - loss) ≤ q₀ →
      (2 : ℝ) ^ (maxLong + (1 + N)) ≤ S →
      εbase + (width / 4 + (G.clocks.length : ℝ) * ((m : ℝ) * Y ^ (-c₀)) +
        (long.length : ℝ) * longSpread) ≤ width →
      ((Hword : ℝ) + cap) * M + εbase < T / 2 →
      B * Real.log Y + 1 + M * cap < T / 2 →
      T + M * cap ≤ V * Y - B * Real.log Y - 1 →
      K * (εchart + (G.clocks.length : ℝ) * η) ≤ Cp * Y ^ (-phaseSaving) →
      (m : ℝ) ≤ Y ^ boost →
      digitBudget ≤ Cf * Y ^ ((P.card : ℝ) - s + fiberSlack) →
      (∀ (row : Fin r) (v : ℤ), -(setup.U : ℤ) ≤ v → v ≤ -1 →
        let j := labels row
        let root := fun (z : frame.lattice) h m => ownClockPacket
          ((G.literalOrientedWord.map (forcingOwnClock j)).map (fun e => m * e))
          (forcingSmoothOwnCount (P.erase (j : ℕ)) (j : ℕ)) (base z j + h)
        let value := fun i => recursiveSourceWord run.slots (fun k z => run.clock k z row)
          run.amplifier root steps (x i) v μ
        value 0 + value 3 = value 1 + value 2) →
      (∀ i key, key ∈ G.literalAllKeys events long setup.short →
        let j := labels.symm key.1.1
        let period := mainRowPeriods (fun k => (labels k : ℕ))
        letI : DecidableEq (Fin r) := fun a b => Classical.propDecidable (a = b)
        mainRowCutoffReady (fun k : MainComplement (Fin r) j => period k) (period j)
          bands (mainFundedBandCap A Y γ ε bands) ((G.returns j key.2.2.2.2.1).clock j) m
          (frame.integralCoordinates (x i) j + G.literalOffset m key)) →
      (∀ i key, key ∈ G.literalArcKeys events long setup.short →
        frame.mainArcAt (mainRowPeriods (fun k => (labels k : ℕ))) (fun i e => e i)
          (G.literalArc m key) (x i) = 0) →
      ∀ (sparse : Finset (MainPrimeOrientedRoster.LiteralArcKey (p := labels) (A := A)
        (Y := Y) (γ := γ) (ε := ε) (bands := bands))),
      (∀ i key, key ∈ sparse → G.literalCrossingAt frame m key (x i) = 0) →
      (∀ i key, key ∈ G.literalCrossingKeys events long setup.short → key ∉ sparse →
        ((G.literalCrossingSet frame m key (x i)).ncard : ℝ) ≤ crossingBound) →
      Nonempty (PrefixForcingSample (P : Set ℕ) (Fin 4 × Copies) denominator) := by
  have heventual := eventually_forcing_actual_prefix_sample hP hr hp₀ denominator order horder hall
    (M := 2) hcForce hphaseLoss htaylor hcount hreplace hfiber hB hV hS hL hC₀ hC₁ hC₂ hCp hCf hwindow
  filter_upwards [heventual, eventually_gt_atTop (0 : ℝ)] with Y hend hY
  intro r labels ref X h H τ ℓ μFrame g c frame hc p q hwall hprime A Q γ ε c₀ a₀ ν b bands G hA hQ
    hHigh ℓ₀ D cgap κ M hℓ₀ hperiod hsep setup ι Profile steps bandStart arity maxLong scaleCap shiftCap
    ampCap stepCap run μ hμ spread hspread hslots longHeight longSpread hspread₀ hLongHeight hLongSpread
    bad profile n block T T₀ radius q₀ w phaseCenter x hT hball K hK hcost hLclock boost crossingBound
    hcrossingBound hπ hsmall W u wallProduct chart long m mainClock mainPoint word Copies phase shift width Hword
    events base N η cap εchart εbase digitBudget hs hq hmass hwidth hheightRoom hleftRoom hrightRoom herr
    hmcap hbudget hbalance hcut hzero sparse hsparse hdense
  have hamp (k : ℕ) (hk : k < steps) : 0 < run.amplifier k := by
    rw [run.amplifier_on ⟨k, hk⟩]
    exact (run.link ⟨k, hk⟩).amplifier_bounds.1
  have hm : 0 < m := sourceStageInitialScale_pos run.amplifier hamp hμ
  have hweight (k : ℕ) (hk : k < steps) (z : ι) (hz : z ∈ run.slots k) (j : P) :
      |((run.forcingPrimeClock labels) k z j : ℝ)| ≤ (stepCap k : ℝ) := by
    have hslot : z ∈ (run.link ⟨k, hk⟩).slots := by simpa only [run.slots_on ⟨k, hk⟩] using hz
    obtain ⟨hlo, hneg⟩ := (run.link ⟨k, hk⟩).clock_bounds z hslot (labels.symm j)
    rw [SourceStageRealizedTrace.forcingPrimeClock, run.clock_on ⟨k, hk⟩,
      abs_of_neg (by exact_mod_cast hneg), ← Int.cast_neg]
    exact_mod_cast (neg_le.mp hlo)
  obtain ⟨ht, hb, hmchart⟩ := frame.forcing_selected_corner_clock_bounds labels hc hprime
    p q hwall hs hT hball
  have hnear : 0 ≤ εchart + (G.clocks.length : ℝ) * η := by
    have huv := (abs_nonneg _).trans (hmchart 0 (labels ref))
    have hδ := (abs_nonneg _).trans (frame.speed_close ref)
    have hm₀ : 0 ≤ (m : ℝ) := by exact_mod_cast hm.le
    have hη : 0 ≤ η := by dsimp [η]; positivity
    exact add_nonneg huv (mul_nonneg (Nat.cast_nonneg _) hη)
  obtain ⟨hword, hmassExact, packet, hleft, hright, hstart, hfinish, hcenter, hoffset, htrue, hlive⟩ :=
    forcing_actual_source_clock_packet hP labels frame hc p q hwall hprime G hY hQ hHigh order
      hℓ₀ hperiod hsep setup run.slots (run.forcingPrimeClock labels) run.amplifier steps μ hamp hμ
      (fun k => (stepCap k : ℝ)) spread hweight hspread hLongHeight hLongSpread
      x (fun i => base (x i)) ht hb hmchart hwidth hheightRoom hleftRoom hrightRoom
      ((mul_le_mul_of_nonneg_right hcost hnear).trans herr)
  have hliveEvents (e : P × ℤ) (he : e ∈ events) (i : Fin 4 × Copies) :
      0 ≤ (base (x i.1) + forcingPacketShift word i.2) e.1 + e.2 :=
    hlive e (forcingCommonLiteralEvents_subset _ _ _ _ _ he) i
  have hleftZero := run.packet_left_zero_of_row_balance labels hP μ base x setup.short
    G.literalOrientedWord word setup.negative hword setup.height packet hcenter hbalance
  have hdigit := G.literal_packet_digits frame x hP events run.slots (run.forcingPrimeClock labels)
    run.amplifier steps μ setup.short setup.negative maxLong setup.U hslots
    (fun j => (Nat.le_add_left _ _).trans (setup.height j)) hY hA hcrossingBound hπ hsmall
    word hword hm hmcap hliveEvents hcut hzero (fun i =>
      G.literal_crossing_bound_of_sparse_dense frame (x i) m events long setup.short sparse
        hcrossingBound (hsparse i) (hdense i))
  let drift := G.literalDigitDrift m long setup.short
  have hrightDigit (e : P × ℤ) (he : e ∈ bareClockWord P Hword (2 * width) packet.rightCut)
      (i : Fin 4) := hdigit e ((mem_forcingLiteralEvents _ _ e).mpr
        (Or.inr (Or.inr (hright ▸ he)))) i
  have hcenterDigit (j : P) (_ : j ∈ order) (i : Fin 4) :=
    hdigit (j, 0) ((mem_forcingLiteralEvents _ _ (j, 0)).mpr (Or.inr (Or.inl rfl))) i
  have hlen : long.length ≤ maxLong :=
    (sourceStageScaledClocks_length run.slots (run.forcingPrimeClock labels) run.amplifier steps μ).le.trans hslots
  have hmass' : (∑ i : Copies, |(forcingPacketSign word i : ℝ)|) ≤ S := by
    rw [hmassExact]
    exact (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add hlen
      (Nat.add_le_add_left G.clock_count 1))).trans hmass
  have hlip (d : Copies) (y z : frame.time.toLinearMap.ker) :
      |phase d y - phase d z| ≤ L * dist y z := by
    let split := frame.clockCurvaturePhaseSplit hc p q hwall
    have hchart := @forcingClockProductChart_norm_le witnessLatticeDiscrete columnSpaceLatticeFull r P (clockWallTargetBase W u ref p q) _
      (clockReferenceWallNormedSpace W u ref p q) labels W u ref
      (clockWallTargetSplit W u ref p q hwall) c 2 hc frame.speed_ge
      (clockWallTargetSplit_symm_norm_le W u ref p q hwall)
    have hmain := (spectralClockOrientedMainPoint_controls labels frame p q hwall G hc
      hprime hY hQ hHigh m hm).2.2.1
    have hlong (J : Finset (Fin long.length)) (j : P) :
        |forcingClockRelativePhase (labels ref) (∑ k ∈ J, long.get k) j| ≤ (maxLong : ℝ) * longSpread :=
      ((sourceStageScaledClocks_subset_controls (labels ref) run.slots (run.forcingPrimeClock labels)
        run.amplifier steps μ hamp hμ (fun k => (stepCap k : ℝ)) spread hweight hspread hslots
        (longHeight := max 0 longHeight) (le_max_left _ _) hspread₀
        (fun k hk => (hLongHeight k hk).trans (le_max_right _ _)) hLongSpread).2 J j).2
    have hcost' :
        (let labels := order.map (fun j => (j, (0 : ℤ)))
         let prime (e : P × ℤ) : ℝ := (e.1 : ℕ)
         labels.toFinset.prod prime + (labels.map prime).prod - 1) ≤ K := by
      simpa only [List.map_map, Function.comp_def] using hcost
    have hl := (@forcingClockRosterPhase_controls P _ _ mainClock long.get setup.short
      (clockWallTargetBase W u ref p q × ℝ) _ wallProduct hP order horder (labels ref) chart mainPoint
      K ((2 / c) * 2) _ _ _ hK (by positivity) hchart hcost' hmain hlong setup.spread d).2.1 (split y) (split z)
    have hd : dist (split y) (split z) ≤ dist y z := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact frame.clockCurvaturePhaseSplit_point_norm_le hc p q hwall (y - z)
    exact hl.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans
      (mul_le_mul_of_nonneg_right hLclock dist_nonneg))
  let _ : Nonempty Copies := ⟨Classical.choose (forcingClockCopyAt_empty
    (forcingClockRosterValue mainClock long.get setup.short)
    (forcingClockRosterTags_nodup long.length G.clocks.length))⟩
  have hc₀ (i : Fin 4 × Copies) (j : P) : 0 ≤ (base (x i.1) + forcingPacketShift word i.2) j :=
    (Int.natCast_nonneg Hword).trans (hcenter i j).le
  exact hend frame.time frame.speed frame.reference_time_speed shift (forcingPacketSign word) phase
    bad profile block phaseCenter x hs hq hmass' hlip _ packet setup.buffer le_rfl
    (by linarith only [setup.tolerance_le_one]) setup.tolerance_pos.le setup.tolerance_le_one
    hstart hfinish htrue hc₀ hoffset hleftZero drift (fun j => drift (j, 0))
    (forcingLiteralDigitBudget_nonneg r bands maxLong setup.U hcrossingBound) hbudget hbudget
    hrightDigit hcenterDigit

end

end Erdos269Proof

end
