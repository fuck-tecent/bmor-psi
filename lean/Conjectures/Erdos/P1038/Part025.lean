import Conjectures.Erdos.P1038.Part025L

section
open Filter MeasureTheory Set
open scoped Topology
namespace Erdos1038
noncomputable section
variable {iota : Type*} [Fintype iota] [LinearOrder iota]
theorem sum_platformHalfCircleBoundaryLogDifference_right_sub_left
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (theta : ℝ) :
    (∑ i,
      (platformHalfCircleBoundaryLogDifference theta
          (platformResidualBlockRight C k a hk ha ha2 hthreshold i) -
        platformHalfCircleBoundaryLogDifference theta
          (platformResidualBlockLeft C k a hk ha ha2 hthreshold i))) = 0 := by
  let F : Icc (0 : ℝ) 1 → ℝ := fun u ↦
    platformHalfCircleBoundaryLogDifference theta
      (platformReferenceCut k a hk ha ha2 hthreshold u)
  have htel := sum_apply_orderedResidualRight_sub_left_Icc C F
  change (∑ i,
      (F ⟨orderedResidualRightMass C i,
          orderedResidualRightMass_mem_Icc C i⟩ -
        F ⟨orderedResidualLeftMass C i,
          orderedResidualLeftMass_mem_Icc C i⟩)) = 0
  rw [htel]
  dsimp only [F]
  rw [platformReferenceCut_one, platformReferenceCut_zero]
  simp
theorem continuousAt_platformHalfCircleBoundaryLogDifference_of_ne
    {theta phi : ℝ} (htheta : theta ∈ Ioo 0 Real.pi)
    (hphi : phi ∈ Icc 0 Real.pi) (hne : theta ≠ phi) :
    ContinuousAt (platformHalfCircleBoundaryLogDifference theta) phi := by
  have hthetaIcc : theta ∈ Icc 0 Real.pi :=
    ⟨htheta.1.le, htheta.2.le⟩
  have hminus : 0 < platformBoundaryPoissonDenominator (theta - phi) :=
    platformBoundaryPoissonDenominator_sub_pos_of_ne
      hthetaIcc hphi hne
  have horder : platformBoundaryPoissonDenominator (theta - phi) ≤
      platformBoundaryPoissonDenominator (theta + phi) := by
    rw [← sub_nonneg, platformBoundaryPoissonDenominator_sub]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (Real.sin_nonneg_of_nonneg_of_le_pi hthetaIcc.1 hthetaIcc.2))
      (Real.sin_nonneg_of_nonneg_of_le_pi hphi.1 hphi.2)
  have hplus : 0 < platformBoundaryPoissonDenominator (theta + phi) :=
    hminus.trans_le horder
  have hplusCont : ContinuousAt
      (fun x : ℝ ↦ platformBoundaryPoissonDenominator (theta + x)) phi := by
    unfold platformBoundaryPoissonDenominator
    fun_prop
  have hminusCont : ContinuousAt
      (fun x : ℝ ↦ platformBoundaryPoissonDenominator (theta - x)) phi := by
    unfold platformBoundaryPoissonDenominator
    fun_prop
  unfold platformHalfCircleBoundaryLogDifference
  exact ((hplusCont.log hplus.ne').sub
    (hminusCont.log hminus.ne')).const_mul (1 / 2)
def platformResidualMaterialRegularizedBoundaryBlock
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (i j : iota) (theta : ℝ) : ℝ :=
  (1 / Real.pi) *
    ∫ phi in
      platformResidualBlockLeft C k a hk ha ha2 hthreshold j..
      platformResidualBlockRight C k a hk ha ha2 hthreshold j,
      (platformResidualMaterialSmoothBlock C k a i theta -
          platformResidualMaterialSmoothBlock C k a j phi) /
        (platformAngularDistance a theta - platformAngularDistance a phi)
private theorem platformAngularDistance_sub_ne_of_mem_block_ne
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (i j : iota) {theta phi : ℝ}
    (htheta : theta ∈ Ioo
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
    (hphi : phi ∈ Icc
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold j)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold j))
    (hne : phi ≠ theta) :
    platformAngularDistance a theta - platformAngularDistance a phi ≠ 0 := by
  have hthetaIcc : theta ∈ Icc 0 Real.pi :=
    ⟨(platformResidualBlockLeft_mem_Icc C k a hk ha ha2
        hthreshold i).1.trans htheta.1.le,
      htheta.2.le.trans
        (platformResidualBlockRight_mem_Icc C k a hk ha ha2
          hthreshold i).2⟩
  have hphiIcc : phi ∈ Icc 0 Real.pi :=
    ⟨(platformResidualBlockLeft_mem_Icc C k a hk ha ha2
        hthreshold j).1.trans hphi.1,
      hphi.2.trans
        (platformResidualBlockRight_mem_Icc C k a hk ha ha2
          hthreshold j).2⟩
  rcases lt_or_gt_of_ne hne with hphiTheta | hthetaPhi
  · exact (sub_pos.mpr (platformAngularDistance_strictMonoOn ha2
      hphiIcc hthetaIcc hphiTheta)).ne'
  · exact (sub_neg.mpr (platformAngularDistance_strictMonoOn ha2
      hthetaIcc hphiIcc hthetaPhi)).ne
omit [LinearOrder iota] in
theorem platformResidualMaterial_regularizedQuotient_eq
    (C : ResidualConfiguration iota)
    (k a : ℝ) (i j : iota) {theta phi : ℝ}
    (ha : 0 < a) (ha2 : a < 2)
    (hden : platformAngularDistance a theta -
      platformAngularDistance a phi ≠ 0) :
    (platformResidualMaterialSmoothBlock C k a i theta -
        platformResidualMaterialSmoothBlock C k a j phi) /
          (platformAngularDistance a theta -
            platformAngularDistance a phi) =
      platformAngularDensity k a phi *
          ((platformResidualBlockMaterialVelocity C a i theta -
              platformResidualBlockMaterialVelocity C a j phi) /
            (platformAngularDistance a theta -
              platformAngularDistance a phi)) +
        platformResidualBlockMaterialVelocity C a i theta *
          (k * Real.sqrt (2 * a) /
            (platformAngularDistance a theta *
              platformAngularDistance a phi)) := by
  have hdtheta : platformAngularDistance a theta ≠ 0 :=
    (ha.trans_le (platformAngularDistance_ge_all ha2.le theta)).ne'
  have hdphi : platformAngularDistance a phi ≠ 0 :=
    (ha.trans_le (platformAngularDistance_ge_all ha2.le phi)).ne'
  unfold platformResidualMaterialSmoothBlock
    platformResidualBlockMaterialVelocity platformAngularDensity
    platformDensityCoefficient
  field_simp [hden, hdtheta, hdphi]
  ring
omit [LinearOrder iota] in
private theorem continuous_platformAngularDensity_for_boundaryIdentification
    (k : ℝ) {a : ℝ} (ha : 0 < a) (ha2 : a < 2) :
    Continuous (platformAngularDensity k a) := by
  have hd : Continuous (platformAngularDistance a) := by
    unfold platformAngularDistance
    fun_prop
  have hdne (theta : ℝ) : platformAngularDistance a theta ≠ 0 :=
    (ha.trans_le (platformAngularDistance_ge_all ha2.le theta)).ne'
  unfold platformAngularDensity platformDensityCoefficient
  exact continuous_const.sub (continuous_const.div hd hdne)
private theorem intervalIntegrable_platformResidualVelocityQuotient
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (i j : iota) {theta : ℝ}
    (htheta : theta ∈ Ioo
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i)) :
    IntervalIntegrable
      (fun phi : ℝ ↦ platformAngularDensity k a phi *
        ((platformResidualBlockMaterialVelocity C a i theta -
            platformResidualBlockMaterialVelocity C a j phi) /
          (platformAngularDistance a theta -
            platformAngularDistance a phi)))
      volume
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold j)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold j) := by
  let left := platformResidualBlockLeft C k a hk ha ha2 hthreshold j
  let right := platformResidualBlockRight C k a hk ha ha2 hthreshold j
  have hleftRight : left ≤ right :=
    (platformResidualBlockLeft_lt_right C k a hk ha ha2
      hthreshold j).le
  by_cases hji : j = i
  · subst j
    have hdensityFull := intervalIntegrable_platformAngularDensity k ha ha2.le
    have hdensity : IntervalIntegrable (platformAngularDensity k a)
        volume left right := by
      apply hdensityFull.mono_set
      rw [uIcc_of_le hleftRight, uIcc_of_le Real.pi_pos.le]
      exact Icc_subset_Icc
        (platformResidualBlockLeft_mem_Icc C k a hk ha ha2
          hthreshold i).1
        (platformResidualBlockRight_mem_Icc C k a hk ha ha2
          hthreshold i).2
    apply hdensity.neg.congr_ae
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae
        (Measure.ae_ne (volume : Measure ℝ) theta)]
      with phi hphi hphiNe
    rw [uIoc_of_le hleftRight] at hphi
    have hphiIcc : phi ∈ Icc left right := ⟨hphi.1.le, hphi.2⟩
    have hden := platformAngularDistance_sub_ne_of_mem_block_ne
      C k a hk ha ha2 hthreshold i i htheta hphiIcc hphiNe
    unfold platformResidualBlockMaterialVelocity
    field_simp [hden]
    simp only [Pi.neg_apply]
    ring
  · have hleftMem := platformResidualBlockLeft_mem_Icc
      C k a hk ha ha2 hthreshold j
    have hrightMem := platformResidualBlockRight_mem_Icc
      C k a hk ha ha2 hthreshold j
    have hden (phi : ℝ) (hphi : phi ∈ Icc left right) :
        platformAngularDistance a theta -
            platformAngularDistance a phi ≠ 0 := by
      apply platformAngularDistance_sub_ne_of_mem_block_ne
        C k a hk ha ha2 hthreshold i j htheta hphi
      intro hEq
      subst phi
      have hthetaInJ : theta ∈ Icc left right := hphi
      rcases lt_or_gt_of_ne hji with hjiLt | hijLt
      · have hordered := platformResidualBlocks_ordered
          C k a hk ha ha2 hthreshold hjiLt
        exact (not_lt_of_ge hthetaInJ.2)
          (hordered.trans_lt htheta.1)
      · have hordered := platformResidualBlocks_ordered
          C k a hk ha ha2 hthreshold hijLt
        exact (not_lt_of_ge hthetaInJ.1)
          (htheta.2.trans_le hordered)
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hleftRight]
    have hd : Continuous (platformAngularDistance a) := by
      unfold platformAngularDistance
      fun_prop
    have hv : Continuous (platformResidualBlockMaterialVelocity C a j) := by
      unfold platformResidualBlockMaterialVelocity
      exact continuous_const.sub hd
    exact (continuous_platformAngularDensity_for_boundaryIdentification
      k ha ha2).continuousOn.mul
        ((continuous_const.sub hv).continuousOn.div
          (continuous_const.sub hd).continuousOn hden)
private theorem intervalIntegrable_platformResidualDensityCorrection
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (i j : iota) (theta : ℝ) :
    IntervalIntegrable
      (fun phi : ℝ ↦
        platformResidualBlockMaterialVelocity C a i theta *
          (k * Real.sqrt (2 * a) /
            (platformAngularDistance a theta *
              platformAngularDistance a phi)))
      volume
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold j)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold j) := by
  have hreciprocal := intervalIntegrable_one_div_platformAngularDistance
    ha ha2.le
  have hblock : IntervalIntegrable
      (fun phi : ℝ ↦ 1 / platformAngularDistance a phi)
      volume
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold j)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold j) := by
    apply hreciprocal.mono_set
    rw [uIcc_of_le
        (platformResidualBlockLeft_lt_right C k a hk ha ha2
          hthreshold j).le,
      uIcc_of_le Real.pi_pos.le]
    exact Icc_subset_Icc
      (platformResidualBlockLeft_mem_Icc C k a hk ha ha2
        hthreshold j).1
      (platformResidualBlockRight_mem_Icc C k a hk ha ha2
        hthreshold j).2
  have hscaled := hblock.const_mul
    (platformResidualBlockMaterialVelocity C a i theta *
      (k * Real.sqrt (2 * a) / platformAngularDistance a theta))
  convert! hscaled using 1
  funext phi
  ring
private theorem intervalIntegrable_platformResidualMaterialRegularizedQuotient
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (i j : iota) {theta : ℝ}
    (htheta : theta ∈ Ioo
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i)) :
    IntervalIntegrable
      (fun phi : ℝ ↦
        (platformResidualMaterialSmoothBlock C k a i theta -
            platformResidualMaterialSmoothBlock C k a j phi) /
          (platformAngularDistance a theta -
            platformAngularDistance a phi))
      volume
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold j)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold j) := by
  let left := platformResidualBlockLeft C k a hk ha ha2 hthreshold j
  let right := platformResidualBlockRight C k a hk ha ha2 hthreshold j
  have hleftRight : left ≤ right :=
    (platformResidualBlockLeft_lt_right C k a hk ha ha2
      hthreshold j).le
  have hmain := intervalIntegrable_platformResidualVelocityQuotient
    C k a hk ha ha2 hthreshold i j htheta
  have hcorrection := intervalIntegrable_platformResidualDensityCorrection
    C k a hk ha ha2 hthreshold i j theta
  have hsum := hmain.add hcorrection
  apply hsum.congr_ae
  filter_upwards [ae_restrict_mem measurableSet_uIoc,
    ae_restrict_of_ae (Measure.ae_ne (volume : Measure ℝ) theta)]
    with phi hphi hphiNe
  rw [uIoc_of_le hleftRight] at hphi
  have hphiIcc : phi ∈ Icc left right := ⟨hphi.1.le, hphi.2⟩
  have hden := platformAngularDistance_sub_ne_of_mem_block_ne
    C k a hk ha ha2 hthreshold i j htheta hphiIcc hphiNe
  exact (platformResidualMaterial_regularizedQuotient_eq
    C k a i j ha ha2 hden).symm
private theorem hasDerivAt_platformResidualMaterialRegularizedBoundaryPrimitive
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (i j : iota) {theta phi : ℝ}
    (htheta : theta ∈ Ioo
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
    (hphi : phi ∈ Ioo
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold j)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold j))
    (hphiNe : phi ≠ theta) :
    HasDerivAt
      (fun x : ℝ ↦
        (platformResidualMaterialSmoothBlock C k a j x -
            platformResidualMaterialSmoothBlock C k a i theta) *
          platformHalfCircleBoundaryLogDifference theta x)
      (deriv (platformResidualMaterialSmoothBlock C k a j) phi *
          platformHalfCircleBoundaryLogDifference theta phi -
        platformRadius a * Real.sin theta *
          ((platformResidualMaterialSmoothBlock C k a i theta -
              platformResidualMaterialSmoothBlock C k a j phi) /
            (platformAngularDistance a theta -
              platformAngularDistance a phi))) phi := by
  have hthetaHalf : theta ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨(platformResidualBlockLeft_mem_Icc C k a hk ha ha2
        hthreshold i).1.trans_lt htheta.1,
      htheta.2.trans_le
        (platformResidualBlockRight_mem_Icc C k a hk ha ha2
          hthreshold i).2⟩
  have hphiHalf : phi ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨(platformResidualBlockLeft_mem_Icc C k a hk ha ha2
        hthreshold j).1.trans_lt hphi.1,
      hphi.2.trans_le
        (platformResidualBlockRight_mem_Icc C k a hk ha ha2
          hthreshold j).2⟩
  have hphiIcc : phi ∈ Icc
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold j)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold j) :=
    ⟨hphi.1.le, hphi.2.le⟩
  have hden := platformAngularDistance_sub_ne_of_mem_block_ne
    C k a hk ha ha2 hthreshold i j htheta hphiIcc hphiNe
  have hcos : Real.cos phi - Real.cos theta ≠ 0 := by
    intro hzero
    apply hden
    rw [sub_eq_zero] at hzero ⊢
    unfold platformAngularDistance
    rw [hzero]
  have hdistance :
      platformAngularDistance a theta - platformAngularDistance a phi =
        platformRadius a * (Real.cos phi - Real.cos theta) := by
    unfold platformAngularDistance
    ring
  have hG := hasDerivAt_platformResidualMaterialSmoothBlock
    C k ha ha2 j phi
  have hK := hasDerivAt_platformHalfCircleBoundaryLogDifference_phi
    hthetaHalf hphiHalf hphiNe.symm
  convert! (hG.sub_const
    (platformResidualMaterialSmoothBlock C k a i theta)).mul hK using 1
  field_simp [hden, hcos]
  rw [hdistance]
  ring
private theorem platformResidualObservationPoint_ne_of_mem_other_block
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (i j : iota) {theta phi : ℝ}
    (htheta : theta ∈ Ioo
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
    (hphi : phi ∈ Icc
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold j)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold j))
    (hji : j ≠ i) :
    phi ≠ theta := by
  intro hEq
  subst phi
  rcases lt_or_gt_of_ne hji with hjiLt | hijLt
  · have hordered := platformResidualBlocks_ordered
      C k a hk ha ha2 hthreshold hjiLt
    exact (not_lt_of_ge hphi.2) (hordered.trans_lt htheta.1)
  · have hordered := platformResidualBlocks_ordered
      C k a hk ha ha2 hthreshold hijLt
    exact (not_lt_of_ge hphi.1) (htheta.2.trans_le hordered)
private theorem platformResidualMaterialBoundaryBlock_eq_regularized_of_ne
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (i j : iota) {theta : ℝ}
    (htheta : theta ∈ Ioo
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
    (hji : j ≠ i) :
    (platformResidualMaterialSmoothBlock C k a j
          (platformResidualBlockRight C k a hk ha ha2 hthreshold j) -
        platformResidualMaterialSmoothBlock C k a i theta) *
          platformHalfCircleBoundaryLogDifference theta
            (platformResidualBlockRight C k a hk ha ha2 hthreshold j) -
      (platformResidualMaterialSmoothBlock C k a j
          (platformResidualBlockLeft C k a hk ha ha2 hthreshold j) -
        platformResidualMaterialSmoothBlock C k a i theta) *
          platformHalfCircleBoundaryLogDifference theta
            (platformResidualBlockLeft C k a hk ha ha2 hthreshold j) -
      (∫ phi in
          platformResidualBlockLeft C k a hk ha ha2 hthreshold j..
          platformResidualBlockRight C k a hk ha ha2 hthreshold j,
        deriv (platformResidualMaterialSmoothBlock C k a j) phi *
          platformHalfCircleBoundaryLogDifference theta phi) =
      -platformRadius a * Real.sin theta *
        (∫ phi in
          platformResidualBlockLeft C k a hk ha ha2 hthreshold j..
          platformResidualBlockRight C k a hk ha ha2 hthreshold j,
          (platformResidualMaterialSmoothBlock C k a i theta -
              platformResidualMaterialSmoothBlock C k a j phi) /
            (platformAngularDistance a theta -
              platformAngularDistance a phi)) := by
  let left := platformResidualBlockLeft C k a hk ha ha2 hthreshold j
  let right := platformResidualBlockRight C k a hk ha ha2 hthreshold j
  let G := platformResidualMaterialSmoothBlock C k a j
  let Gi := platformResidualMaterialSmoothBlock C k a i theta
  let K := platformHalfCircleBoundaryLogDifference theta
  let Q : ℝ → ℝ := fun phi ↦
    (Gi - G phi) /
      (platformAngularDistance a theta - platformAngularDistance a phi)
  let P : ℝ → ℝ := fun phi ↦ (G phi - Gi) * K phi
  let c := platformRadius a * Real.sin theta
  let D : ℝ → ℝ := fun phi ↦
    deriv G phi * K phi - c * Q phi
  have hleftRight : left ≤ right :=
    (platformResidualBlockLeft_lt_right C k a hk ha ha2
      hthreshold j).le
  have hthetaHalf : theta ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨(platformResidualBlockLeft_mem_Icc C k a hk ha ha2
        hthreshold i).1.trans_lt htheta.1,
      htheta.2.trans_le
        (platformResidualBlockRight_mem_Icc C k a hk ha ha2
          hthreshold i).2⟩
  have hblockHalf : Icc left right ⊆ Icc (0 : ℝ) Real.pi := by
    exact Icc_subset_Icc
      (platformResidualBlockLeft_mem_Icc C k a hk ha ha2
        hthreshold j).1
      (platformResidualBlockRight_mem_Icc C k a hk ha ha2
        hthreshold j).2
  have hne (phi : ℝ) (hphi : phi ∈ Icc left right) : phi ≠ theta := by
    exact platformResidualObservationPoint_ne_of_mem_other_block
      C k a hk ha ha2 hthreshold i j htheta hphi hji
  have hPcont : ContinuousOn P (Icc left right) := by
    intro phi hphi
    have hphiHalf := hblockHalf hphi
    have hGcont : ContinuousAt (fun x ↦ G x - Gi) phi := by
      dsimp only [G, Gi]
      exact ((contDiff_platformResidualMaterialSmoothBlock
        C k ha ha2 j).continuous.continuousAt).sub_const _
    have hKcont : ContinuousAt K phi := by
      dsimp only [K]
      exact continuousAt_platformHalfCircleBoundaryLogDifference_of_ne
        hthetaHalf hphiHalf (hne phi hphi).symm
    exact (hGcont.mul hKcont).continuousWithinAt
  have hDderiv (phi : ℝ) (hphi : phi ∈ Ioo left right) :
      HasDerivAt P (D phi) phi := by
    dsimp only [P, D, G, Gi, K, Q, c]
    exact hasDerivAt_platformResidualMaterialRegularizedBoundaryPrimitive
      C k a hk ha ha2 hthreshold i j htheta hphi (hne phi ⟨hphi.1.le, hphi.2.le⟩)
  have hGK : IntervalIntegrable (fun phi ↦ deriv G phi * K phi)
      volume left right := by
    have hKint := intervalIntegrable_platformHalfCircleBoundaryLogDifference
      theta left right
    have hG'cont : ContinuousOn (deriv G) (uIcc left right) := by
      dsimp only [G]
      exact (contDiff_platformResidualMaterialSmoothBlock
        C k ha ha2 j).continuous_deriv (by norm_num) |>.continuousOn
    exact hKint.continuousOn_mul hG'cont
  have hQ : IntervalIntegrable Q volume left right := by
    dsimp only [Q, G, Gi, left, right]
    exact intervalIntegrable_platformResidualMaterialRegularizedQuotient
      C k a hk ha ha2 hthreshold i j htheta
  have hDint : IntervalIntegrable D volume left right := by
    dsimp only [D]
    exact hGK.sub (hQ.const_mul c)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    hleftRight hPcont hDderiv hDint
  dsimp only [D] at hFTC
  rw [intervalIntegral.integral_sub hGK (hQ.const_mul c),
    intervalIntegral.integral_const_mul] at hFTC
  dsimp only [P, Q, G, Gi, K, c, left, right] at hFTC ⊢
  linarith
omit [LinearOrder iota] in
private theorem tendsto_platformResidualMaterialRegularizedBoundaryPrimitive_diagonal
    (C : ResidualConfiguration iota) (k : ℝ) {a theta : ℝ}
    (ha : 0 < a) (ha2 : a < 2) (i : iota)
    (hdiag : Tendsto
      (fun phi : ℝ ↦ (phi - theta) *
        platformHalfCircleBoundaryLogDifference theta phi)
      (𝓝 theta) (𝓝 0)) :
    Tendsto
        (fun phi : ℝ ↦
          (platformResidualMaterialSmoothBlock C k a i phi -
              platformResidualMaterialSmoothBlock C k a i theta) *
            platformHalfCircleBoundaryLogDifference theta phi)
        (𝓝[<] theta) (𝓝 0) ∧
      Tendsto
        (fun phi : ℝ ↦
          (platformResidualMaterialSmoothBlock C k a i phi -
              platformResidualMaterialSmoothBlock C k a i theta) *
            platformHalfCircleBoundaryLogDifference theta phi)
        (𝓝[>] theta) (𝓝 0) := by
  let G := platformResidualMaterialSmoothBlock C k a i
  let K := platformHalfCircleBoundaryLogDifference theta
  have hG := hasDerivAt_platformResidualMaterialSmoothBlock
    C k ha ha2 i theta
  have hslope := hasDerivAt_iff_tendsto_slope_left_right.mp hG
  have hdiagLeft : Tendsto (fun phi : ℝ ↦ (phi - theta) * K phi)
      (𝓝[<] theta) (𝓝 0) :=
    hdiag.mono_left inf_le_left
  have hdiagRight : Tendsto (fun phi : ℝ ↦ (phi - theta) * K phi)
      (𝓝[>] theta) (𝓝 0) :=
    hdiag.mono_left inf_le_left
  constructor
  · have hprod := hslope.1.mul hdiagLeft
    have hprod0 : Tendsto
        (fun x ↦ slope G theta x * ((x - theta) * K x))
        (𝓝[<] theta) (𝓝 0) := by simpa using! hprod
    apply hprod0.congr'
    filter_upwards [self_mem_nhdsWithin] with phi hphi
    have hlt : phi < theta := hphi
    dsimp only [G, K]
    rw [slope_def_field]
    field_simp [sub_ne_zero.mpr hlt.ne]
  · have hprod := hslope.2.mul hdiagRight
    have hprod0 : Tendsto
        (fun x ↦ slope G theta x * ((x - theta) * K x))
        (𝓝[>] theta) (𝓝 0) := by simpa using! hprod
    apply hprod0.congr'
    filter_upwards [self_mem_nhdsWithin] with phi hphi
    have hgt : theta < phi := hphi
    dsimp only [G, K]
    rw [slope_def_field]
    field_simp [sub_ne_zero.mpr hgt.ne']
private theorem platformResidualMaterialBoundaryBlock_eq_regularized_self
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (i : iota) {theta : ℝ}
    (htheta : theta ∈ Ioo
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i)) :
    (platformResidualMaterialSmoothBlock C k a i
          (platformResidualBlockRight C k a hk ha ha2 hthreshold i) -
        platformResidualMaterialSmoothBlock C k a i theta) *
          platformHalfCircleBoundaryLogDifference theta
            (platformResidualBlockRight C k a hk ha ha2 hthreshold i) -
      (platformResidualMaterialSmoothBlock C k a i
          (platformResidualBlockLeft C k a hk ha ha2 hthreshold i) -
        platformResidualMaterialSmoothBlock C k a i theta) *
          platformHalfCircleBoundaryLogDifference theta
            (platformResidualBlockLeft C k a hk ha ha2 hthreshold i) -
      (∫ phi in
          platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
          platformResidualBlockRight C k a hk ha ha2 hthreshold i,
        deriv (platformResidualMaterialSmoothBlock C k a i) phi *
          platformHalfCircleBoundaryLogDifference theta phi) =
      -platformRadius a * Real.sin theta *
        (∫ phi in
          platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
          platformResidualBlockRight C k a hk ha ha2 hthreshold i,
          (platformResidualMaterialSmoothBlock C k a i theta -
              platformResidualMaterialSmoothBlock C k a i phi) /
            (platformAngularDistance a theta -
              platformAngularDistance a phi)) := by
  let left := platformResidualBlockLeft C k a hk ha ha2 hthreshold i
  let right := platformResidualBlockRight C k a hk ha ha2 hthreshold i
  let G := platformResidualMaterialSmoothBlock C k a i
  let Gi := G theta
  let K := platformHalfCircleBoundaryLogDifference theta
  let Q : ℝ → ℝ := fun phi ↦
    (Gi - G phi) /
      (platformAngularDistance a theta - platformAngularDistance a phi)
  let P : ℝ → ℝ := fun phi ↦ (G phi - Gi) * K phi
  let c := platformRadius a * Real.sin theta
  let D : ℝ → ℝ := fun phi ↦
    deriv G phi * K phi - c * Q phi
  have hleftTheta : left < theta := htheta.1
  have hthetaRight : theta < right := htheta.2
  have hleftRight : left ≤ right := hleftTheta.le.trans hthetaRight.le
  have hthetaHalf : theta ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨(platformResidualBlockLeft_mem_Icc C k a hk ha ha2
        hthreshold i).1.trans_lt htheta.1,
      htheta.2.trans_le
        (platformResidualBlockRight_mem_Icc C k a hk ha ha2
          hthreshold i).2⟩
  have hleftHalf := platformResidualBlockLeft_mem_Icc
    C k a hk ha ha2 hthreshold i
  have hrightHalf := platformResidualBlockRight_mem_Icc
    C k a hk ha ha2 hthreshold i
  have hGK : IntervalIntegrable (fun phi ↦ deriv G phi * K phi)
      volume left right := by
    have hKint := intervalIntegrable_platformHalfCircleBoundaryLogDifference
      theta left right
    have hG'cont : ContinuousOn (deriv G) (uIcc left right) := by
      dsimp only [G]
      exact (contDiff_platformResidualMaterialSmoothBlock
        C k ha ha2 i).continuous_deriv (by norm_num) |>.continuousOn
    exact hKint.continuousOn_mul hG'cont
  have hQ : IntervalIntegrable Q volume left right := by
    dsimp only [Q, G, Gi, left, right]
    exact intervalIntegrable_platformResidualMaterialRegularizedQuotient
      C k a hk ha ha2 hthreshold i i htheta
  have hDint : IntervalIntegrable D volume left right := by
    dsimp only [D]
    exact hGK.sub (hQ.const_mul c)
  have hDleft : IntervalIntegrable D volume left theta := by
    apply hDint.mono_set
    rw [uIcc_of_le hleftTheta.le, uIcc_of_le hleftRight]
    exact Icc_subset_Icc_right hthetaRight.le
  have hDright : IntervalIntegrable D volume theta right := by
    apply hDint.mono_set
    rw [uIcc_of_le hthetaRight.le, uIcc_of_le hleftRight]
    exact Icc_subset_Icc_left hleftTheta.le
  have hPleftCont : ContinuousAt P left := by
    have hGcont : ContinuousAt (fun x ↦ G x - Gi) left := by
      dsimp only [G, Gi]
      exact ((contDiff_platformResidualMaterialSmoothBlock
        C k ha ha2 i).continuous.continuousAt).sub_const _
    have hKcont : ContinuousAt K left := by
      dsimp only [K]
      exact continuousAt_platformHalfCircleBoundaryLogDifference_of_ne
        hthetaHalf hleftHalf hleftTheta.ne'
    exact hGcont.mul hKcont
  have hPrightCont : ContinuousAt P right := by
    have hGcont : ContinuousAt (fun x ↦ G x - Gi) right := by
      dsimp only [G, Gi]
      exact ((contDiff_platformResidualMaterialSmoothBlock
        C k ha ha2 i).continuous.continuousAt).sub_const _
    have hKcont : ContinuousAt K right := by
      dsimp only [K]
      exact continuousAt_platformHalfCircleBoundaryLogDifference_of_ne
        hthetaHalf hrightHalf hthetaRight.ne
    exact hGcont.mul hKcont
  have hPdiag :=
    tendsto_platformResidualMaterialRegularizedBoundaryPrimitive_diagonal
      C k ha ha2 i
        (tendsto_sub_mul_platformHalfCircleBoundaryLogDifference hthetaHalf)
  have hleftFTC : (∫ phi in left..theta, D phi) = 0 - P left := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      hleftTheta
    · intro phi hphi
      dsimp only [P, D, G, Gi, K, Q, c]
      exact hasDerivAt_platformResidualMaterialRegularizedBoundaryPrimitive
        C k a hk ha ha2 hthreshold i i htheta
          ⟨hphi.1, hphi.2.trans hthetaRight⟩ hphi.2.ne
    · exact hDleft
    · exact tendsto_nhdsWithin_of_tendsto_nhds hPleftCont.tendsto
    · exact hPdiag.1
  have hrightFTC : (∫ phi in theta..right, D phi) = P right - 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
      hthetaRight
    · intro phi hphi
      dsimp only [P, D, G, Gi, K, Q, c]
      exact hasDerivAt_platformResidualMaterialRegularizedBoundaryPrimitive
        C k a hk ha ha2 hthreshold i i htheta
          ⟨hleftTheta.trans hphi.1, hphi.2⟩ hphi.1.ne'
    · exact hDright
    · exact hPdiag.2
    · exact tendsto_nhdsWithin_of_tendsto_nhds hPrightCont.tendsto
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    hDleft hDright
  have hFTC : (∫ phi in left..right, D phi) = P right - P left := by
    linarith
  dsimp only [D] at hFTC
  rw [intervalIntegral.integral_sub hGK (hQ.const_mul c),
    intervalIntegral.integral_const_mul] at hFTC
  dsimp only [P, Q, G, Gi, K, c, left, right] at hFTC ⊢
  linarith
private theorem platformResidualMaterialBoundaryBlock_eq_regularized
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (i j : iota) {theta : ℝ}
    (htheta : theta ∈ Ioo
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i)) :
    (platformResidualMaterialSmoothBlock C k a j
          (platformResidualBlockRight C k a hk ha ha2 hthreshold j) -
        platformResidualMaterialSmoothBlock C k a i theta) *
          platformHalfCircleBoundaryLogDifference theta
            (platformResidualBlockRight C k a hk ha ha2 hthreshold j) -
      (platformResidualMaterialSmoothBlock C k a j
          (platformResidualBlockLeft C k a hk ha ha2 hthreshold j) -
        platformResidualMaterialSmoothBlock C k a i theta) *
          platformHalfCircleBoundaryLogDifference theta
            (platformResidualBlockLeft C k a hk ha ha2 hthreshold j) -
      (∫ phi in
          platformResidualBlockLeft C k a hk ha ha2 hthreshold j..
          platformResidualBlockRight C k a hk ha ha2 hthreshold j,
        deriv (platformResidualMaterialSmoothBlock C k a j) phi *
          platformHalfCircleBoundaryLogDifference theta phi) =
      -platformRadius a * Real.sin theta *
        (∫ phi in
          platformResidualBlockLeft C k a hk ha ha2 hthreshold j..
          platformResidualBlockRight C k a hk ha ha2 hthreshold j,
          (platformResidualMaterialSmoothBlock C k a i theta -
              platformResidualMaterialSmoothBlock C k a j phi) /
            (platformAngularDistance a theta -
              platformAngularDistance a phi)) := by
  by_cases hji : j = i
  · subst j
    exact platformResidualMaterialBoundaryBlock_eq_regularized_self
      C k a hk ha ha2 hthreshold i htheta
  · exact platformResidualMaterialBoundaryBlock_eq_regularized_of_ne
      C k a hk ha ha2 hthreshold i j htheta hji
theorem platformResidualMaterialBoundaryLogRepresentation_eq_integral_sum
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (i : iota) {theta : ℝ}
    (htheta : theta ∈ Ioo
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i)) :
    platformResidualMaterialBoundaryLogRepresentation C k a
        hk ha ha2 hthreshold theta =
      -(platformRadius a * Real.sin theta) / 2 *
        ∑ j, ∫ phi in
          platformResidualBlockLeft C k a hk ha ha2 hthreshold j..
          platformResidualBlockRight C k a hk ha ha2 hthreshold j,
          (platformResidualMaterialSmoothBlock C k a i theta -
              platformResidualMaterialSmoothBlock C k a j phi) /
            (platformAngularDistance a theta -
              platformAngularDistance a phi) := by
  classical
  let Gi := platformResidualMaterialSmoothBlock C k a i theta
  let L : iota → ℝ := fun j ↦
    platformResidualBlockLeft C k a hk ha ha2 hthreshold j
  let R : iota → ℝ := fun j ↦
    platformResidualBlockRight C k a hk ha ha2 hthreshold j
  let G : iota → ℝ → ℝ := fun j ↦
    platformResidualMaterialSmoothBlock C k a j
  let K := platformHalfCircleBoundaryLogDifference theta
  let I : iota → ℝ := fun j ↦
    ∫ phi in L j..R j, deriv (G j) phi * K phi
  let Q : iota → ℝ := fun j ↦
    ∫ phi in L j..R j,
      (Gi - G j phi) /
        (platformAngularDistance a theta - platformAngularDistance a phi)
  let E : iota → ℝ := fun j ↦
    G j (R j) * K (R j) - G j (L j) * K (L j) - I j
  let A : iota → ℝ := fun j ↦
    (G j (R j) - Gi) * K (R j) -
      (G j (L j) - Gi) * K (L j) - I j
  have htel : (∑ j, (K (R j) - K (L j))) = 0 := by
    dsimp only [K, R, L]
    exact sum_platformHalfCircleBoundaryLogDifference_right_sub_left
      C k a hk ha ha2 hthreshold theta
  have hEA : (∑ j, E j) = ∑ j, A j := by
    calc
      (∑ j, E j) = ∑ j, (A j + Gi * (K (R j) - K (L j))) := by
        apply Finset.sum_congr rfl
        intro j _hj
        dsimp only [E, A]
        ring
      _ = (∑ j, A j) + Gi * ∑ j, (K (R j) - K (L j)) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ j, A j := by rw [htel]; ring
  have hAQ : ∀ j, A j =
      -(platformRadius a * Real.sin theta) * Q j := by
    intro j
    dsimp only [A, Q, G, Gi, K, I, L, R]
    simpa only [neg_mul] using!
      (platformResidualMaterialBoundaryBlock_eq_regularized
        C k a hk ha ha2 hthreshold i j htheta)
  calc
    platformResidualMaterialBoundaryLogRepresentation C k a
        hk ha ha2 hthreshold theta = (1 / 2 : ℝ) * ∑ j, E j := by
      unfold platformResidualMaterialBoundaryLogRepresentation
      dsimp only [E, G, K, I, L, R]
      rw [Finset.mul_sum]
    _ = (1 / 2 : ℝ) * ∑ j, A j := by rw [hEA]
    _ = (1 / 2 : ℝ) * ∑ j,
        (-(platformRadius a * Real.sin theta) * Q j) := by
      congr 1
      apply Finset.sum_congr rfl
      intro j _hj
      exact hAQ j
    _ = -(platformRadius a * Real.sin theta) / 2 * ∑ j, Q j := by
      rw [← Finset.mul_sum]
      ring
    _ = _ := by rfl
theorem platformResidualMaterialRegularizedBoundaryBlock_eq_velocity_add_correction
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (i j : iota) {theta : ℝ}
    (htheta : theta ∈ Ioo
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i)) :
    platformResidualMaterialRegularizedBoundaryBlock C k a
        hk ha ha2 hthreshold i j theta =
      (1 / Real.pi) *
        (∫ phi in
          platformResidualBlockLeft C k a hk ha ha2 hthreshold j..
          platformResidualBlockRight C k a hk ha ha2 hthreshold j,
          platformAngularDensity k a phi *
            ((platformResidualBlockMaterialVelocity C a i theta -
                platformResidualBlockMaterialVelocity C a j phi) /
              (platformAngularDistance a theta -
                platformAngularDistance a phi))) +
      (1 / Real.pi) *
        (∫ phi in
          platformResidualBlockLeft C k a hk ha ha2 hthreshold j..
          platformResidualBlockRight C k a hk ha ha2 hthreshold j,
          platformResidualBlockMaterialVelocity C a i theta *
            (k * Real.sqrt (2 * a) /
              (platformAngularDistance a theta *
                platformAngularDistance a phi))) := by
  let left := platformResidualBlockLeft C k a hk ha ha2 hthreshold j
  let right := platformResidualBlockRight C k a hk ha ha2 hthreshold j
  have hleftRight : left ≤ right :=
    (platformResidualBlockLeft_lt_right C k a hk ha ha2
      hthreshold j).le
  have hmain := intervalIntegrable_platformResidualVelocityQuotient
    C k a hk ha ha2 hthreshold i j htheta
  have hcorrection := intervalIntegrable_platformResidualDensityCorrection
    C k a hk ha ha2 hthreshold i j theta
  have heq : ∀ᵐ phi ∂volume, phi ∈ uIoc left right →
      (platformResidualMaterialSmoothBlock C k a i theta -
          platformResidualMaterialSmoothBlock C k a j phi) /
          (platformAngularDistance a theta -
            platformAngularDistance a phi) =
        platformAngularDensity k a phi *
            ((platformResidualBlockMaterialVelocity C a i theta -
                platformResidualBlockMaterialVelocity C a j phi) /
              (platformAngularDistance a theta -
                platformAngularDistance a phi)) +
          platformResidualBlockMaterialVelocity C a i theta *
            (k * Real.sqrt (2 * a) /
              (platformAngularDistance a theta *
                platformAngularDistance a phi)) := by
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) theta]
      with phi hphiNe
    intro hphi
    rw [uIoc_of_le hleftRight] at hphi
    have hphiIcc : phi ∈ Icc left right := ⟨hphi.1.le, hphi.2⟩
    have hden := platformAngularDistance_sub_ne_of_mem_block_ne
      C k a hk ha ha2 hthreshold i j htheta hphiIcc hphiNe
    exact platformResidualMaterial_regularizedQuotient_eq
      C k a i j ha ha2 hden
  unfold platformResidualMaterialRegularizedBoundaryBlock
  change (1 / Real.pi) * (∫ phi in left..right, _) = _
  rw [intervalIntegral.integral_congr_ae heq,
    intervalIntegral.integral_add hmain hcorrection]
  ring
theorem sum_platformResidualVelocityQuotient_eq_offBlock_sub_weight
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (i : iota) {theta : ℝ}
    (htheta : theta ∈ Ioo
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i)) :
    (∑ j, (1 / Real.pi) *
      (∫ phi in
        platformResidualBlockLeft C k a hk ha ha2 hthreshold j..
        platformResidualBlockRight C k a hk ha ha2 hthreshold j,
        platformAngularDensity k a phi *
          ((platformResidualBlockMaterialVelocity C a i theta -
              platformResidualBlockMaterialVelocity C a j phi) /
            (platformAngularDistance a theta -
              platformAngularDistance a phi)))) =
      (∑ j ∈ Finset.univ.erase i,
        platformResidualOffBlockDirectionalTerm C k a hk ha ha2
          hthreshold i j theta) - C.weight i := by
  classical
  let left := platformResidualBlockLeft C k a hk ha ha2 hthreshold i
  let right := platformResidualBlockRight C k a hk ha ha2 hthreshold i
  let selfTerm : ℝ := (1 / Real.pi) *
    (∫ phi in left..right,
      platformAngularDensity k a phi *
        ((platformResidualBlockMaterialVelocity C a i theta -
            platformResidualBlockMaterialVelocity C a i phi) /
          (platformAngularDistance a theta -
            platformAngularDistance a phi)))
  have hleftRight : left ≤ right :=
    (platformResidualBlockLeft_lt_right C k a hk ha ha2
      hthreshold i).le
  have hselfIntegral :
      (∫ phi in left..right,
        platformAngularDensity k a phi *
          ((platformResidualBlockMaterialVelocity C a i theta -
              platformResidualBlockMaterialVelocity C a i phi) /
            (platformAngularDistance a theta -
              platformAngularDistance a phi))) =
        ∫ phi in left..right, -platformAngularDensity k a phi := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [Measure.ae_ne (volume : Measure ℝ) theta]
      with phi hphiNe
    intro hphi
    rw [uIoc_of_le hleftRight] at hphi
    have hphiIcc : phi ∈ Icc left right := ⟨hphi.1.le, hphi.2⟩
    have hden := platformAngularDistance_sub_ne_of_mem_block_ne
      C k a hk ha ha2 hthreshold i i htheta hphiIcc hphiNe
    unfold platformResidualBlockMaterialVelocity
    field_simp [hden]
    ring
  have hmass := platformReferenceIntervalMass_residualBlock
    C k a hk ha ha2 hthreshold i
  have hself : selfTerm = -C.weight i := by
    dsimp only [selfTerm]
    rw [hselfIntegral, intervalIntegral.integral_neg]
    change (1 / Real.pi) * (∫ phi in left..right,
      platformAngularDensity k a phi) = C.weight i at hmass
    rw [← hmass]
    ring
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hoff :
      (∑ j ∈ Finset.univ.erase i, (1 / Real.pi) *
        (∫ phi in
          platformResidualBlockLeft C k a hk ha ha2 hthreshold j..
          platformResidualBlockRight C k a hk ha ha2 hthreshold j,
          platformAngularDensity k a phi *
            ((platformResidualBlockMaterialVelocity C a i theta -
                platformResidualBlockMaterialVelocity C a j phi) /
              (platformAngularDistance a theta -
                platformAngularDistance a phi)))) =
        ∑ j ∈ Finset.univ.erase i,
          platformResidualOffBlockDirectionalTerm C k a hk ha ha2
            hthreshold i j theta := by
    apply Finset.sum_congr rfl
    intro j _hj
    rfl
  rw [hoff]
  change selfTerm = -C.weight i at hself
  change
    (∑ j ∈ Finset.univ.erase i,
      platformResidualOffBlockDirectionalTerm C k a hk ha ha2
        hthreshold i j theta) + selfTerm = _
  rw [hself]
  ring
theorem sum_platformResidualDensityCorrection_eq_outside
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (i : iota) (theta : ℝ) :
    (∑ j, (1 / Real.pi) *
      (∫ phi in
        platformResidualBlockLeft C k a hk ha ha2 hthreshold j..
        platformResidualBlockRight C k a hk ha ha2 hthreshold j,
        platformResidualBlockMaterialVelocity C a i theta *
          (k * Real.sqrt (2 * a) /
            (platformAngularDistance a theta *
              platformAngularDistance a phi)))) =
      k * (platformResidualBlockMaterialVelocity C a i theta /
        platformAngularDistance a theta) := by
  let v := platformResidualBlockMaterialVelocity C a i theta
  let d := platformAngularDistance a theta
  let S := Real.sqrt (2 * a)
  let correction : ℝ → ℝ := fun phi ↦
    v * (k * S / (d * platformAngularDistance a phi))
  have hd : 0 < d := by
    dsimp only [d]
    exact ha.trans_le (platformAngularDistance_ge_all ha2.le theta)
  have hS : 0 < S := by
    dsimp only [S]
    exact Real.sqrt_pos.2 (mul_pos (by norm_num) ha)
  have hcorrection : IntervalIntegrable correction volume 0 Real.pi := by
    have hreciprocal := intervalIntegrable_one_div_platformAngularDistance
      ha ha2.le
    have hscaled := hreciprocal.const_mul (v * (k * S / d))
    convert! hscaled using 1
    funext phi
    dsimp only [correction]
    ring
  have hpartition := sum_intervalIntegral_platformResidualBlocks
    C k a hk ha ha2 hthreshold hcorrection
  have hreciprocal := integral_one_div_platformAngularDistance ha ha2.le
  have hfun : correction = fun phi : ℝ ↦
      (v * (k * S / d)) * (1 / platformAngularDistance a phi) := by
    funext phi
    dsimp only [correction]
    ring
  calc
    (∑ j, (1 / Real.pi) *
        (∫ phi in
          platformResidualBlockLeft C k a hk ha ha2 hthreshold j..
          platformResidualBlockRight C k a hk ha ha2 hthreshold j,
          platformResidualBlockMaterialVelocity C a i theta *
            (k * Real.sqrt (2 * a) /
              (platformAngularDistance a theta *
                platformAngularDistance a phi)))) =
        (1 / Real.pi) *
          ∑ j, ∫ phi in
            platformResidualBlockLeft C k a hk ha ha2 hthreshold j..
            platformResidualBlockRight C k a hk ha ha2 hthreshold j,
            correction phi := by
              rw [Finset.mul_sum]
    _ = (1 / Real.pi) * (∫ phi in 0..Real.pi, correction phi) := by
      rw [hpartition]
    _ = (1 / Real.pi) *
        ((v * (k * S / d)) *
          (∫ phi in 0..Real.pi,
            1 / platformAngularDistance a phi)) := by
      rw [hfun, intervalIntegral.integral_const_mul]
    _ = k * (platformResidualBlockMaterialVelocity C a i theta /
        platformAngularDistance a theta) := by
      rw [hreciprocal]
      dsimp only [v, d, S]
      field_simp [Real.pi_ne_zero, hS.ne', hd.ne']
theorem sum_platformResidualMaterialRegularizedBoundaryBlock_eq_reducedDirectionalField
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (i : iota) {theta : ℝ}
    (htheta : theta ∈ Ioo
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i)) :
    (∑ j, platformResidualMaterialRegularizedBoundaryBlock C k a
      hk ha ha2 hthreshold i j theta) =
      platformResidualReducedDirectionalField C k a
        hk ha ha2 hthreshold i theta := by
  classical
  have hsplit :
      (∑ j, platformResidualMaterialRegularizedBoundaryBlock C k a
        hk ha ha2 hthreshold i j theta) =
        (∑ j, (1 / Real.pi) *
          (∫ phi in
            platformResidualBlockLeft C k a hk ha ha2 hthreshold j..
            platformResidualBlockRight C k a hk ha ha2 hthreshold j,
            platformAngularDensity k a phi *
              ((platformResidualBlockMaterialVelocity C a i theta -
                  platformResidualBlockMaterialVelocity C a j phi) /
                (platformAngularDistance a theta -
                  platformAngularDistance a phi)))) +
        (∑ j, (1 / Real.pi) *
          (∫ phi in
            platformResidualBlockLeft C k a hk ha ha2 hthreshold j..
            platformResidualBlockRight C k a hk ha ha2 hthreshold j,
            platformResidualBlockMaterialVelocity C a i theta *
              (k * Real.sqrt (2 * a) /
                (platformAngularDistance a theta *
                  platformAngularDistance a phi)))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _hj
    exact platformResidualMaterialRegularizedBoundaryBlock_eq_velocity_add_correction
      C k a hk ha ha2 hthreshold i j htheta
  rw [hsplit,
    sum_platformResidualVelocityQuotient_eq_offBlock_sub_weight
      C k a hk ha ha2 hthreshold i htheta,
    sum_platformResidualDensityCorrection_eq_outside
      C k a hk ha ha2 hthreshold i theta]
  unfold platformResidualReducedDirectionalField
  ring
theorem scaled_platformResidualMaterialBoundaryLogRepresentation_eq_reducedDirectionalField
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (i : iota) {theta : ℝ}
    (htheta : theta ∈ Ioo
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i)) :
    -(2 / platformRadius a) * (1 / Real.pi) *
        platformResidualMaterialBoundaryLogRepresentation C k a
          hk ha ha2 hthreshold theta /
      Real.sin theta =
      platformResidualReducedDirectionalField C k a
        hk ha ha2 hthreshold i theta := by
  classical
  have hthetaHalf : theta ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨(platformResidualBlockLeft_mem_Icc C k a hk ha ha2
        hthreshold i).1.trans_lt htheta.1,
      htheta.2.trans_le
        (platformResidualBlockRight_mem_Icc C k a hk ha ha2
          hthreshold i).2⟩
  have hr : 0 < platformRadius a := platformRadius_pos ha2
  have hsin : 0 < Real.sin theta :=
    Real.sin_pos_of_pos_of_lt_pi hthetaHalf.1 hthetaHalf.2
  have hrepresentation :=
    platformResidualMaterialBoundaryLogRepresentation_eq_integral_sum
      C k a hk ha ha2 hthreshold i htheta
  have hregularized :
      (∑ j, platformResidualMaterialRegularizedBoundaryBlock C k a
        hk ha ha2 hthreshold i j theta) =
      (1 / Real.pi) *
        ∑ j, ∫ phi in
          platformResidualBlockLeft C k a hk ha ha2 hthreshold j..
          platformResidualBlockRight C k a hk ha ha2 hthreshold j,
          (platformResidualMaterialSmoothBlock C k a i theta -
              platformResidualMaterialSmoothBlock C k a j phi) /
            (platformAngularDistance a theta -
              platformAngularDistance a phi) := by
    unfold platformResidualMaterialRegularizedBoundaryBlock
    rw [Finset.mul_sum]
  calc
    -(2 / platformRadius a) * (1 / Real.pi) *
          platformResidualMaterialBoundaryLogRepresentation C k a
            hk ha ha2 hthreshold theta /
        Real.sin theta =
        (1 / Real.pi) *
          ∑ j, ∫ phi in
            platformResidualBlockLeft C k a hk ha ha2 hthreshold j..
            platformResidualBlockRight C k a hk ha ha2 hthreshold j,
            (platformResidualMaterialSmoothBlock C k a i theta -
                platformResidualMaterialSmoothBlock C k a j phi) /
              (platformAngularDistance a theta -
                platformAngularDistance a phi) := by
      rw [hrepresentation]
      field_simp [hr.ne', hsin.ne', Real.pi_ne_zero]
    _ = ∑ j, platformResidualMaterialRegularizedBoundaryBlock C k a
          hk ha ha2 hthreshold i j theta := hregularized.symm
    _ = platformResidualReducedDirectionalField C k a
          hk ha ha2 hthreshold i theta :=
      sum_platformResidualMaterialRegularizedBoundaryBlock_eq_reducedDirectionalField
        C k a hk ha ha2 hthreshold i htheta
end
end Erdos1038
end
section
open MeasureTheory Set
namespace Erdos1038
noncomputable section
variable {iota : Type*} [Fintype iota] [LinearOrder iota]
def platformResidualMaterialBoundaryPairingMajorant
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (xMinus xPlus sigmaMinus sigmaPlus theta : ℝ) : ℝ :=
  (1 / (platformRadius a * Real.pi)) *
    ∑ i, (
      |platformResidualMaterialSmoothBlock C k a i
          (platformResidualBlockRight C k a hk ha ha2 hthreshold i)| *
          platformAdjointBoundaryEndpointKernel
            a xMinus xPlus sigmaMinus sigmaPlus
            (platformResidualBlockRight C k a hk ha ha2 hthreshold i) theta +
        |platformResidualMaterialSmoothBlock C k a i
          (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)| *
          platformAdjointBoundaryEndpointKernel
            a xMinus xPlus sigmaMinus sigmaPlus
            (platformResidualBlockLeft C k a hk ha ha2 hthreshold i) theta +
        (platformResidualMaterialSmoothBlockDerivativeBound C k a i *
            Real.pi) *
          platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta)
theorem intervalIntegrable_platformResidualMaterialBoundaryPairingMajorant
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (xMinus xPlus sigmaMinus sigmaPlus : ℝ)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus) :
    IntervalIntegrable
      (platformResidualMaterialBoundaryPairingMajorant C k a
        hk ha ha2 hthreshold xMinus xPlus sigmaMinus sigmaPlus)
      volume 0 Real.pi := by
  have hB : IntervalIntegrable
      (platformAngularAdjointDensity
        a xMinus xPlus sigmaMinus sigmaPlus)
      volume 0 Real.pi :=
    (continuous_platformAngularAdjointDensity
      hxMinus hxPlus ha2).intervalIntegrable _ _
  have hterm (i : iota) : IntervalIntegrable
      (fun theta : ℝ ↦
        |platformResidualMaterialSmoothBlock C k a i
            (platformResidualBlockRight C k a hk ha ha2 hthreshold i)| *
            platformAdjointBoundaryEndpointKernel
              a xMinus xPlus sigmaMinus sigmaPlus
              (platformResidualBlockRight C k a hk ha ha2 hthreshold i)
              theta +
          |platformResidualMaterialSmoothBlock C k a i
            (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)| *
            platformAdjointBoundaryEndpointKernel
              a xMinus xPlus sigmaMinus sigmaPlus
              (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
              theta +
          (platformResidualMaterialSmoothBlockDerivativeBound C k a i *
              Real.pi) *
            platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta)
      volume 0 Real.pi := by
    have hright :=
      intervalIntegrable_platformAdjointBoundaryEndpointKernel
        hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
          (platformResidualBlockRight_mem_Icc
            C k a hk ha ha2 hthreshold i)
    have hleft :=
      intervalIntegrable_platformAdjointBoundaryEndpointKernel
        hxMinus hxPlus hsigmaMinus hsigmaPlus ha2
          (platformResidualBlockLeft_mem_Icc
            C k a hk ha ha2 hthreshold i)
    exact ((hright.const_mul
      |platformResidualMaterialSmoothBlock C k a i
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i)|).add
      (hleft.const_mul
        |platformResidualMaterialSmoothBlock C k a i
          (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)|)).add
      (hB.const_mul
        (platformResidualMaterialSmoothBlockDerivativeBound C k a i *
          Real.pi))
  have hsum : IntervalIntegrable
      (fun theta : ℝ ↦ ∑ i, (
        |platformResidualMaterialSmoothBlock C k a i
            (platformResidualBlockRight C k a hk ha ha2 hthreshold i)| *
            platformAdjointBoundaryEndpointKernel
              a xMinus xPlus sigmaMinus sigmaPlus
              (platformResidualBlockRight C k a hk ha ha2 hthreshold i)
              theta +
          |platformResidualMaterialSmoothBlock C k a i
            (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)| *
            platformAdjointBoundaryEndpointKernel
              a xMinus xPlus sigmaMinus sigmaPlus
              (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
              theta +
          (platformResidualMaterialSmoothBlockDerivativeBound C k a i *
              Real.pi) *
            platformAngularAdjointDensity
              a xMinus xPlus sigmaMinus sigmaPlus theta))
      volume 0 Real.pi :=
    by
      have ht := IntervalIntegrable.sum Finset.univ (fun i _hi ↦ hterm i)
      convert! ht using 1
      funext theta
      simp only [Finset.sum_apply]
  unfold platformResidualMaterialBoundaryPairingMajorant
  exact hsum.const_mul (1 / (platformRadius a * Real.pi))
private theorem norm_platformResidualMaterialAbelLogRepresentation_canonical_le
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) {theta : ℝ}
    (htheta : theta ∈ Ioo (0 : ℝ) Real.pi)
    (hleftNe : ∀ i, theta ≠
      platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
    (hrightNe : ∀ i, theta ≠
      platformResidualBlockRight C k a hk ha ha2 hthreshold i)
    {n : ℕ} (hn : 0 < n) :
    ‖platformResidualMaterialAbelLogRepresentation C k a
        hk ha ha2 hthreshold (canonicalAbelParameter n) theta‖ ≤
      (1 / 2 : ℝ) * ∑ i,
        (|platformResidualMaterialSmoothBlock C k a i
            (platformResidualBlockRight C k a hk ha ha2 hthreshold i)| *
            platformHalfCircleBoundaryLogDifference theta
              (platformResidualBlockRight C k a hk ha ha2 hthreshold i) +
          |platformResidualMaterialSmoothBlock C k a i
            (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)| *
            platformHalfCircleBoundaryLogDifference theta
              (platformResidualBlockLeft C k a hk ha ha2 hthreshold i) +
          platformResidualMaterialSmoothBlockDerivativeBound C k a i *
            Real.pi * Real.sin theta) := by
  classical
  have hrho0 : 0 < canonicalAbelParameter n := by
    unfold canonicalAbelParameter
    positivity
  have hrho1 : canonicalAbelParameter n < 1 := by
    have habs := canonicalAbelParameter_isInteriorApproach.1 n
    rw [abs_of_pos hrho0] at habs
    exact habs
  have hthetaIcc : theta ∈ Icc (0 : ℝ) Real.pi :=
    ⟨htheta.1.le, htheta.2.le⟩
  have hterm (i : iota) :
      ‖(1 / 2 : ℝ) *
        (platformResidualMaterialSmoothBlock C k a i
              (platformResidualBlockRight C k a hk ha ha2 hthreshold i) *
            platformHalfCircleAbelLogDifference
              (canonicalAbelParameter n) theta
              (platformResidualBlockRight C k a hk ha ha2 hthreshold i) -
          platformResidualMaterialSmoothBlock C k a i
              (platformResidualBlockLeft C k a hk ha ha2 hthreshold i) *
            platformHalfCircleAbelLogDifference
              (canonicalAbelParameter n) theta
              (platformResidualBlockLeft C k a hk ha ha2 hthreshold i) -
          ∫ phi in
              platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
              platformResidualBlockRight C k a hk ha ha2 hthreshold i,
            deriv (platformResidualMaterialSmoothBlock C k a i) phi *
              platformHalfCircleAbelLogDifference
                (canonicalAbelParameter n) theta phi)‖ ≤
        (1 / 2 : ℝ) *
          (|platformResidualMaterialSmoothBlock C k a i
              (platformResidualBlockRight C k a hk ha ha2 hthreshold i)| *
              platformHalfCircleBoundaryLogDifference theta
                (platformResidualBlockRight C k a hk ha ha2 hthreshold i) +
            |platformResidualMaterialSmoothBlock C k a i
              (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)| *
              platformHalfCircleBoundaryLogDifference theta
                (platformResidualBlockLeft C k a hk ha ha2 hthreshold i) +
            platformResidualMaterialSmoothBlockDerivativeBound C k a i *
              Real.pi * Real.sin theta) := by
    let left := platformResidualBlockLeft C k a hk ha ha2 hthreshold i
    let right := platformResidualBlockRight C k a hk ha ha2 hthreshold i
    let G := platformResidualMaterialSmoothBlock C k a i
    let KA := platformHalfCircleAbelLogDifference
      (canonicalAbelParameter n) theta
    let KB := platformHalfCircleBoundaryLogDifference theta
    let J := ∫ phi in left..right,
      deriv G phi * KA phi
    have hleftMem := platformResidualBlockLeft_mem_Icc
      C k a hk ha ha2 hthreshold i
    have hrightMem := platformResidualBlockRight_mem_Icc
      C k a hk ha ha2 hthreshold i
    have hKAleft :=
      platformHalfCircleAbelLogDifference_nonneg_le_boundary
        hrho0 hrho1 hthetaIcc hleftMem (hleftNe i)
    have hKAright :=
      platformHalfCircleAbelLogDifference_nonneg_le_boundary
        hrho0 hrho1 hthetaIcc hrightMem (hrightNe i)
    have hnormLeft : ‖G left * KA left‖ ≤ |G left| * KB left := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hKAleft.1]
      exact mul_le_mul_of_nonneg_left hKAleft.2 (abs_nonneg _)
    have hnormRight : ‖G right * KA right‖ ≤ |G right| * KB right := by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hKAright.1]
      exact mul_le_mul_of_nonneg_left hKAright.2 (abs_nonneg _)
    have hnormJ : ‖J‖ ≤
        platformResidualMaterialSmoothBlockDerivativeBound C k a i *
          Real.pi * Real.sin theta := by
      dsimp only [J, G, KA, left, right]
      exact norm_integral_deriv_mul_platformHalfCircleAbelLogDifference_le
        C k ha ha2 hrho0 hrho1 i htheta hleftMem.1
          (platformResidualBlockLeft_lt_right
            C k a hk ha ha2 hthreshold i).le hrightMem.2
    have htri : ‖G right * KA right - G left * KA left - J‖ ≤
        |G right| * KB right + |G left| * KB left +
          platformResidualMaterialSmoothBlockDerivativeBound C k a i *
            Real.pi * Real.sin theta := by
      calc
        ‖G right * KA right - G left * KA left - J‖ ≤
            ‖G right * KA right - G left * KA left‖ + ‖J‖ :=
          norm_sub_le _ _
        _ ≤ (‖G right * KA right‖ + ‖G left * KA left‖) + ‖J‖ := by
          gcongr
          exact norm_sub_le _ _
        _ ≤ |G right| * KB right + |G left| * KB left +
            platformResidualMaterialSmoothBlockDerivativeBound C k a i *
              Real.pi * Real.sin theta :=
          show _ from add_le_add (add_le_add hnormRight hnormLeft) hnormJ
    dsimp only [G, KA, KB, J, left, right] at htri ⊢
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num :
      (0 : ℝ) ≤ 1 / 2)]
    exact mul_le_mul_of_nonneg_left htri (by norm_num)
  unfold platformResidualMaterialAbelLogRepresentation
  calc
    ‖∑ i, (1 / 2 : ℝ) *
        (platformResidualMaterialSmoothBlock C k a i
              (platformResidualBlockRight C k a hk ha ha2 hthreshold i) *
            platformHalfCircleAbelLogDifference
              (canonicalAbelParameter n) theta
              (platformResidualBlockRight C k a hk ha ha2 hthreshold i) -
          platformResidualMaterialSmoothBlock C k a i
              (platformResidualBlockLeft C k a hk ha ha2 hthreshold i) *
            platformHalfCircleAbelLogDifference
              (canonicalAbelParameter n) theta
              (platformResidualBlockLeft C k a hk ha ha2 hthreshold i) -
          ∫ phi in
              platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
              platformResidualBlockRight C k a hk ha ha2 hthreshold i,
            deriv (platformResidualMaterialSmoothBlock C k a i) phi *
              platformHalfCircleAbelLogDifference
                (canonicalAbelParameter n) theta phi)‖ ≤
        ∑ i, ‖(1 / 2 : ℝ) *
          (platformResidualMaterialSmoothBlock C k a i
                (platformResidualBlockRight C k a hk ha ha2 hthreshold i) *
              platformHalfCircleAbelLogDifference
                (canonicalAbelParameter n) theta
                (platformResidualBlockRight C k a hk ha ha2 hthreshold i) -
            platformResidualMaterialSmoothBlock C k a i
                (platformResidualBlockLeft C k a hk ha ha2 hthreshold i) *
              platformHalfCircleAbelLogDifference
                (canonicalAbelParameter n) theta
                (platformResidualBlockLeft C k a hk ha ha2 hthreshold i) -
            ∫ phi in
                platformResidualBlockLeft C k a hk ha ha2 hthreshold i..
                platformResidualBlockRight C k a hk ha ha2 hthreshold i,
              deriv (platformResidualMaterialSmoothBlock C k a i) phi *
                platformHalfCircleAbelLogDifference
                  (canonicalAbelParameter n) theta phi)‖ := norm_sum_le _ _
    _ ≤ ∑ i, (1 / 2 : ℝ) *
        (|platformResidualMaterialSmoothBlock C k a i
            (platformResidualBlockRight C k a hk ha ha2 hthreshold i)| *
            platformHalfCircleBoundaryLogDifference theta
              (platformResidualBlockRight C k a hk ha ha2 hthreshold i) +
          |platformResidualMaterialSmoothBlock C k a i
            (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)| *
            platformHalfCircleBoundaryLogDifference theta
              (platformResidualBlockLeft C k a hk ha ha2 hthreshold i) +
          platformResidualMaterialSmoothBlockDerivativeBound C k a i *
            Real.pi * Real.sin theta) := by
      apply Finset.sum_le_sum
      intro i _hi
      exact hterm i
    _ = (1 / 2 : ℝ) * ∑ i,
        (|platformResidualMaterialSmoothBlock C k a i
            (platformResidualBlockRight C k a hk ha ha2 hthreshold i)| *
            platformHalfCircleBoundaryLogDifference theta
              (platformResidualBlockRight C k a hk ha ha2 hthreshold i) +
          |platformResidualMaterialSmoothBlock C k a i
            (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)| *
            platformHalfCircleBoundaryLogDifference theta
              (platformResidualBlockLeft C k a hk ha ha2 hthreshold i) +
          platformResidualMaterialSmoothBlockDerivativeBound C k a i *
            Real.pi * Real.sin theta) := by
      rw [Finset.mul_sum]
theorem norm_platformResidualMaterialAbelHilbertPairing_canonical_le_majorant
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (xMinus xPlus sigmaMinus sigmaPlus : ℝ)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    {theta : ℝ} (htheta : theta ∈ Ioo (0 : ℝ) Real.pi)
    (hleftNe : ∀ i, theta ≠
      platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
    (hrightNe : ∀ i, theta ≠
      platformResidualBlockRight C k a hk ha ha2 hthreshold i) :
    ∀ n,
      ‖platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformAbelHilbertSeries (platformRadius a)
            (platformResidualMaterialCosineCoefficient
              C k a hk ha ha2 hthreshold)
            (canonicalAbelParameter n) theta‖ ≤
        platformResidualMaterialBoundaryPairingMajorant C k a
          hk ha ha2 hthreshold xMinus xPlus sigmaMinus sigmaPlus theta := by
  classical
  intro n
  let B := platformAngularAdjointDensity
    a xMinus xPlus sigmaMinus sigmaPlus theta
  let H := platformAbelHilbertSeries (platformRadius a)
    (platformResidualMaterialCosineCoefficient
      C k a hk ha ha2 hthreshold)
    (canonicalAbelParameter n) theta
  let A := platformResidualMaterialAbelLogRepresentation C k a
    hk ha ha2 hthreshold (canonicalAbelParameter n) theta
  let T : iota → ℝ := fun i ↦
    |platformResidualMaterialSmoothBlock C k a i
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i)| *
        platformHalfCircleBoundaryLogDifference theta
          (platformResidualBlockRight C k a hk ha ha2 hthreshold i) +
      |platformResidualMaterialSmoothBlock C k a i
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)| *
        platformHalfCircleBoundaryLogDifference theta
          (platformResidualBlockLeft C k a hk ha ha2 hthreshold i) +
      platformResidualMaterialSmoothBlockDerivativeBound C k a i *
        Real.pi * Real.sin theta
  let U : iota → ℝ := fun i ↦
    |platformResidualMaterialSmoothBlock C k a i
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i)| *
        platformAdjointBoundaryEndpointKernel
          a xMinus xPlus sigmaMinus sigmaPlus
          (platformResidualBlockRight C k a hk ha ha2 hthreshold i) theta +
      |platformResidualMaterialSmoothBlock C k a i
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)| *
        platformAdjointBoundaryEndpointKernel
          a xMinus xPlus sigmaMinus sigmaPlus
          (platformResidualBlockLeft C k a hk ha ha2 hthreshold i) theta +
      (platformResidualMaterialSmoothBlockDerivativeBound C k a i *
          Real.pi) * B
  have hthetaIcc : theta ∈ Icc (0 : ℝ) Real.pi :=
    ⟨htheta.1.le, htheta.2.le⟩
  have hr : 0 < platformRadius a := platformRadius_pos ha2
  have hsin : 0 < Real.sin theta :=
    Real.sin_pos_of_pos_of_lt_pi htheta.1 htheta.2
  have hB0 : 0 ≤ B := by
    dsimp only [B]
    exact platformAngularAdjointDensity_nonneg
      hxMinus hxPlus hsigmaMinus hsigmaPlus ha2 hthetaIcc
  have hT0 (i : iota) : 0 ≤ T i := by
    have hleftMem := platformResidualBlockLeft_mem_Icc
      C k a hk ha ha2 hthreshold i
    have hrightMem := platformResidualBlockRight_mem_Icc
      C k a hk ha ha2 hthreshold i
    have hKleft := platformHalfCircleBoundaryLogDifference_nonneg
      hthetaIcc hleftMem (hleftNe i)
    have hKright := platformHalfCircleBoundaryLogDifference_nonneg
      hthetaIcc hrightMem (hrightNe i)
    have hD := platformResidualMaterialSmoothBlockDerivativeBound_nonneg
      C k ha ha2 i
    dsimp only [T]
    positivity
  have hUTerm (i : iota) : U i = (B / Real.sin theta) * T i := by
    dsimp only [U, T, B, platformAdjointBoundaryEndpointKernel]
    field_simp [hsin.ne']
  have hUSum : (∑ i, U i) =
      (B / Real.sin theta) * ∑ i, T i := by
    calc
      (∑ i, U i) = ∑ i, (B / Real.sin theta) * T i := by
        apply Finset.sum_congr rfl
        intro i _hi
        exact hUTerm i
      _ = (B / Real.sin theta) * ∑ i, T i := by
        rw [Finset.mul_sum]
  have hU0 (i : iota) : 0 ≤ U i := by
    rw [hUTerm]
    exact mul_nonneg (div_nonneg hB0 hsin.le) (hT0 i)
  have hmajorant0 : 0 ≤
      platformResidualMaterialBoundaryPairingMajorant C k a
        hk ha ha2 hthreshold xMinus xPlus sigmaMinus sigmaPlus theta := by
    unfold platformResidualMaterialBoundaryPairingMajorant
    change 0 ≤ (1 / (platformRadius a * Real.pi)) * ∑ i, U i
    exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg hr.le Real.pi_pos.le))
      (Finset.sum_nonneg fun i _hi ↦ hU0 i)
  have hrho := canonicalAbelParameter_isInteriorApproach.1 n
  have hseriesSin :=
    platformResidualMaterialAbelHilbertSeries_mul_sin_eq_conjugatePoisson
      C k a hk ha ha2 hthreshold hrho theta
  rw [integral_platformResidualMaterial_mul_conjugatePoisson_eq_abelLogRepresentation
    C k a hk ha ha2 hthreshold hrho theta] at hseriesSin
  by_cases hn : n = 0
  · subst n
    have hA0 : platformResidualMaterialAbelLogRepresentation C k a
        hk ha ha2 hthreshold (canonicalAbelParameter 0) theta = 0 := by
      unfold platformResidualMaterialAbelLogRepresentation
        canonicalAbelParameter
      simp only [Nat.cast_zero, zero_add, zero_div,
        platformHalfCircleAbelLogDifference_rho_zero, mul_zero,
        intervalIntegral.integral_zero, sub_zero,
        Finset.sum_const_zero]
    rw [hA0] at hseriesSin
    simp only [mul_zero] at hseriesSin
    have hH0 : platformAbelHilbertSeries (platformRadius a)
        (platformResidualMaterialCosineCoefficient
          C k a hk ha ha2 hthreshold)
        (canonicalAbelParameter 0) theta = 0 :=
      (mul_eq_zero.mp hseriesSin).resolve_right hsin.ne'
    rw [hH0, mul_zero, norm_zero]
    exact hmajorant0
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hAbound : ‖A‖ ≤ (1 / 2 : ℝ) * ∑ i, T i := by
      dsimp only [A, T]
      exact norm_platformResidualMaterialAbelLogRepresentation_canonical_le
        C k a hk ha ha2 hthreshold htheta hleftNe hrightNe hnpos
    have hH : H =
        -(2 / (platformRadius a * Real.pi * Real.sin theta)) * A := by
      dsimp only [H, A]
      calc
        platformAbelHilbertSeries (platformRadius a)
            (platformResidualMaterialCosineCoefficient
              C k a hk ha ha2 hthreshold)
            (canonicalAbelParameter n) theta =
            (-(2 / platformRadius a) * (1 / Real.pi) *
              platformResidualMaterialAbelLogRepresentation C k a
                hk ha ha2 hthreshold (canonicalAbelParameter n) theta) /
              Real.sin theta :=
          (eq_div_iff hsin.ne').2 hseriesSin
        _ = -(2 / (platformRadius a * Real.pi * Real.sin theta)) *
            platformResidualMaterialAbelLogRepresentation C k a
              hk ha ha2 hthreshold (canonicalAbelParameter n) theta := by
          field_simp [hr.ne', Real.pi_ne_zero, hsin.ne']
    let c : ℝ := 2 /
      (platformRadius a * Real.pi * Real.sin theta)
    have hc : 0 ≤ c := by
      dsimp only [c]
      positivity
    calc
      ‖platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformAbelHilbertSeries (platformRadius a)
            (platformResidualMaterialCosineCoefficient
              C k a hk ha ha2 hthreshold)
            (canonicalAbelParameter n) theta‖ =
          B * (c * ‖A‖) := by
        change ‖B * H‖ = _
        rw [hH, norm_mul, norm_mul, Real.norm_eq_abs,
          abs_of_nonneg hB0, Real.norm_eq_abs, abs_neg,
          abs_of_nonneg hc]
      _ ≤ B * (c * ((1 / 2 : ℝ) * ∑ i, T i)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hAbound hc) hB0
      _ = (1 / (platformRadius a * Real.pi)) * ∑ i, U i := by
        rw [hUSum]
        dsimp only [c]
        field_simp [hr.ne', Real.pi_ne_zero, hsin.ne']
      _ = platformResidualMaterialBoundaryPairingMajorant C k a
          hk ha ha2 hthreshold xMinus xPlus sigmaMinus sigmaPlus theta := by
        unfold platformResidualMaterialBoundaryPairingMajorant
        rfl
end
end Erdos1038
end
section
open MeasureTheory Set
open scoped BigOperators
namespace Erdos1038
noncomputable section
variable {iota : Type*} [Fintype iota] [LinearOrder iota]
omit [Fintype iota] in
private theorem exists_mem_ordered_cumulative_interval
    (s : Finset iota) (w : iota → ℝ)
    (hw : ∀ i ∈ s, 0 < w i) {u : ℝ}
    (hu0 : 0 < u) (hu : u ≤ ∑ i ∈ s, w i) :
    ∃ i ∈ s,
      (∑ j ∈ s with j < i, w j) ≤ u ∧
        u ≤ (∑ j ∈ s with j < i, w j) + w i := by
  classical
  induction s using Finset.induction_on_max with
  | empty =>
      simp only [Finset.sum_empty] at hu
      linarith
  | insert a s ha ih =>
      have has : a ∉ s := by
        intro has
        exact (lt_irrefl a) (ha a has)
      have hinner (i : iota) (hi : i ∈ s) :
          (∑ j ∈ insert a s with j < i, w j) =
            ∑ j ∈ s with j < i, w j := by
        rw [Finset.filter_insert]
        simp only [not_lt_of_ge (ha i hi).le, ↓reduceIte]
      have htop :
          (∑ j ∈ insert a s with j < a, w j) = ∑ j ∈ s, w j := by
        have hfilter :
            Finset.filter (fun j : iota ↦ j < a) (insert a s) = s := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hjaEq | hjs, hja⟩
            · exact False.elim ((ne_of_lt hja) hjaEq)
            · exact hjs
          · intro hjs
            exact ⟨Or.inr hjs, ha j hjs⟩
        rw [hfilter]
      by_cases huOld : u ≤ ∑ i ∈ s, w i
      · have hwOld : ∀ i ∈ s, 0 < w i := by
          intro i hi
          exact hw i (Finset.mem_insert_of_mem hi)
        rcases ih hwOld huOld with ⟨i, hi, hleft, hright⟩
        refine ⟨i, Finset.mem_insert_of_mem hi, ?_⟩
        rw [hinner i hi]
        exact ⟨hleft, hright⟩
      · refine ⟨a, Finset.mem_insert_self a s, ?_⟩
        rw [htop]
        constructor
        · exact (lt_of_not_ge huOld).le
        · rw [Finset.sum_insert has] at hu
          linarith
private theorem exists_mem_Icc_platformResidualBlock
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) {theta : ℝ}
    (htheta : theta ∈ Ioc (0 : ℝ) Real.pi) :
    ∃ i, theta ∈ Icc
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i) := by
  classical
  have hthetaIcc : theta ∈ Icc (0 : ℝ) Real.pi :=
    ⟨htheta.1.le, htheta.2⟩
  let u : ℝ := platformReferenceCumulative k a theta
  have huMem := platformReferenceCumulative_mem_Icc
    hk ha ha2 hthreshold hthetaIcc
  have hu0 : 0 < u := by
    dsimp only [u]
    have hmono := platformReferenceCumulative_strictMonoOn
      hk ha ha2 hthreshold
    simpa only [platformReferenceCumulative_zero] using!
      hmono (left_mem_Icc.2 Real.pi_pos.le) hthetaIcc htheta.1
  have hcover := exists_mem_ordered_cumulative_interval
    (Finset.univ : Finset iota) C.weight
      (fun i _hi ↦ C.weight_pos i) hu0 (by
        dsimp only [u]
        rw [C.sum_weight]
        exact huMem.2)
  rcases hcover with ⟨i, _hi, hleft, hright⟩
  have hmass : orderedResidualLeftMass C i ≤ u ∧
      u ≤ orderedResidualRightMass C i := by
    unfold orderedResidualLeftMass
    rw [orderedResidualRightMass_eq_left_add_weight]
    simpa only [Finset.mem_univ, true_and] using! And.intro hleft hright
  let usub : Icc (0 : ℝ) 1 := ⟨u, huMem⟩
  let lsub : Icc (0 : ℝ) 1 :=
    ⟨orderedResidualLeftMass C i,
      orderedResidualLeftMass_mem_Icc C i⟩
  let rsub : Icc (0 : ℝ) 1 :=
    ⟨orderedResidualRightMass C i,
      orderedResidualRightMass_mem_Icc C i⟩
  have hcutTheta :
      platformReferenceCut k a hk ha ha2 hthreshold usub = theta := by
    apply (platformReferenceCumulative_strictMonoOn
      hk ha ha2 hthreshold).injOn
      (platformReferenceCut_mem_Icc k a hk ha ha2 hthreshold usub)
      hthetaIcc
    simp only [platformReferenceCumulative_cut]
    rfl
  have hcutMono :=
    (platformReferenceCut_strictMono k a hk ha ha2 hthreshold).monotone
  refine ⟨i, ?_⟩
  constructor
  · unfold platformResidualBlockLeft
    change platformReferenceCut k a hk ha ha2 hthreshold lsub ≤ theta
    rw [← hcutTheta]
    exact hcutMono hmass.1
  · unfold platformResidualBlockRight
    change theta ≤ platformReferenceCut k a hk ha ha2 hthreshold rsub
    rw [← hcutTheta]
    exact hcutMono hmass.2
theorem ae_exists_mem_Ioo_platformResidualBlock
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    ∀ᵐ theta ∂volume, theta ∈ uIoc (0 : ℝ) Real.pi →
      ∃ i, theta ∈ Ioo
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i) := by
  have hneLeft : ∀ᵐ theta ∂volume, ∀ i,
      theta ≠ platformResidualBlockLeft C k a hk ha ha2 hthreshold i :=
    ae_all_iff.2 (fun i ↦ Measure.ae_ne (volume : Measure ℝ)
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i))
  have hneRight : ∀ᵐ theta ∂volume, ∀ i,
      theta ≠ platformResidualBlockRight C k a hk ha ha2 hthreshold i :=
    ae_all_iff.2 (fun i ↦ Measure.ae_ne (volume : Measure ℝ)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
  filter_upwards [hneLeft, hneRight] with theta hleftNe hrightNe
  intro htheta
  rw [uIoc_of_le Real.pi_pos.le] at htheta
  rcases exists_mem_Icc_platformResidualBlock
    C k a hk ha ha2 hthreshold htheta with ⟨i, hi⟩
  exact ⟨i,
    lt_of_le_of_ne hi.1 (hleftNe i).symm,
    lt_of_le_of_ne hi.2 (hrightNe i)⟩
end
end Erdos1038
end
section
open Filter MeasureTheory Set
open scoped Topology
namespace Erdos1038
noncomputable section
variable {iota : Type*} [Fintype iota] [LinearOrder iota]
theorem tendsto_platformResidualMaterialAbelHilbertPairing_pointwise
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (xMinus xPlus sigmaMinus sigmaPlus : ℝ)
    {theta : ℝ} (i : iota)
    (htheta : theta ∈ Ioo
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
    (hleftNe : ∀ j, theta ≠
      platformResidualBlockLeft C k a hk ha ha2 hthreshold j)
    (hrightNe : ∀ j, theta ≠
      platformResidualBlockRight C k a hk ha ha2 hthreshold j) :
    Tendsto
      (fun n ↦ platformAngularAdjointDensity
          a xMinus xPlus sigmaMinus sigmaPlus theta *
        platformAbelHilbertSeries (platformRadius a)
          (platformResidualMaterialCosineCoefficient
            C k a hk ha ha2 hthreshold)
          (canonicalAbelParameter n) theta)
      atTop
      (𝓝 (platformAngularAdjointDensity
          a xMinus xPlus sigmaMinus sigmaPlus theta *
        platformResidualPiecewiseReducedDirectionalField C k a
          hk ha ha2 hthreshold theta)) := by
  let B := platformAngularAdjointDensity
    a xMinus xPlus sigmaMinus sigmaPlus theta
  let scalar := -(2 / platformRadius a) * (1 / Real.pi)
  have hthetaHalf : theta ∈ Ioo (0 : ℝ) Real.pi :=
    ⟨(platformResidualBlockLeft_mem_Icc C k a hk ha ha2
        hthreshold i).1.trans_lt htheta.1,
      htheta.2.trans_le
        (platformResidualBlockRight_mem_Icc C k a hk ha ha2
          hthreshold i).2⟩
  have hsin : 0 < Real.sin theta :=
    Real.sin_pos_of_pos_of_lt_pi hthetaHalf.1 hthetaHalf.2
  have hrep :=
    tendsto_platformResidualMaterialAbelLogRepresentation_canonical
      C k a hk ha ha2 hthreshold hthetaHalf hleftNe hrightNe
  have hscaled : Tendsto
      (fun n ↦ scalar * (B / Real.sin theta) *
        platformResidualMaterialAbelLogRepresentation C k a
          hk ha ha2 hthreshold (canonicalAbelParameter n) theta)
      atTop
      (𝓝 (scalar * (B / Real.sin theta) *
        platformResidualMaterialBoundaryLogRepresentation C k a
          hk ha ha2 hthreshold theta)) := by
    simpa only [mul_assoc] using!
      (hrep.const_mul (B / Real.sin theta)).const_mul scalar
  have hpair (n : ℕ) :
      platformAngularAdjointDensity
          a xMinus xPlus sigmaMinus sigmaPlus theta *
        platformAbelHilbertSeries (platformRadius a)
          (platformResidualMaterialCosineCoefficient
            C k a hk ha ha2 hthreshold)
          (canonicalAbelParameter n) theta =
        scalar * (B / Real.sin theta) *
          platformResidualMaterialAbelLogRepresentation C k a
            hk ha ha2 hthreshold (canonicalAbelParameter n) theta := by
    have hconjugate :=
      platformResidualMaterialAbelHilbertSeries_mul_sin_eq_conjugatePoisson
        C k a hk ha ha2 hthreshold
          (canonicalAbelParameter_isInteriorApproach.1 n) theta
    rw [integral_platformResidualMaterial_mul_conjugatePoisson_eq_abelLogRepresentation
        C k a hk ha ha2 hthreshold
          (canonicalAbelParameter_isInteriorApproach.1 n) theta] at hconjugate
    dsimp only [scalar, B]
    calc
      platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformAbelHilbertSeries (platformRadius a)
            (platformResidualMaterialCosineCoefficient
              C k a hk ha ha2 hthreshold)
            (canonicalAbelParameter n) theta =
        (platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta /
              Real.sin theta) *
          (platformAbelHilbertSeries (platformRadius a)
            (platformResidualMaterialCosineCoefficient
              C k a hk ha ha2 hthreshold)
            (canonicalAbelParameter n) theta * Real.sin theta) := by
              field_simp [hsin.ne']
      _ = _ := by rw [hconjugate]; ring
  have hidentification :=
    scaled_platformResidualMaterialBoundaryLogRepresentation_eq_reducedDirectionalField
      C k a hk ha ha2 hthreshold i htheta
  have hpiecewise :=
    platformResidualPiecewiseReducedDirectionalField_eq_on_block
      C k a hk ha ha2 hthreshold i
        (show theta ∈ Ioc
          (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
          (platformResidualBlockRight C k a hk ha ha2 hthreshold i) from
            ⟨htheta.1, htheta.2.le⟩)
  have htarget :
      scalar * (B / Real.sin theta) *
          platformResidualMaterialBoundaryLogRepresentation C k a
            hk ha ha2 hthreshold theta =
        platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformResidualPiecewiseReducedDirectionalField C k a
            hk ha ha2 hthreshold theta := by
    rw [hpiecewise, ← hidentification]
    dsimp only [scalar, B]
    field_simp [hsin.ne']
  rw [← htarget]
  refine hscaled.congr' ?_
  exact Eventually.of_forall fun n ↦ (hpair n).symm
theorem ae_tendsto_platformResidualMaterialAbelHilbertPairing_canonical
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (xMinus xPlus sigmaMinus sigmaPlus : ℝ) :
    ∀ᵐ theta ∂volume, theta ∈ uIoc (0 : ℝ) Real.pi →
      Tendsto
        (fun n ↦ platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformAbelHilbertSeries (platformRadius a)
            (platformResidualMaterialCosineCoefficient
              C k a hk ha ha2 hthreshold)
            (canonicalAbelParameter n) theta)
        atTop
        (𝓝 (platformAngularAdjointDensity
            a xMinus xPlus sigmaMinus sigmaPlus theta *
          platformResidualPiecewiseReducedDirectionalField C k a
            hk ha ha2 hthreshold theta)) := by
  have hleftNe : ∀ᵐ theta ∂volume, ∀ i,
      theta ≠ platformResidualBlockLeft C k a hk ha ha2 hthreshold i :=
    ae_all_iff.2 (fun i ↦ Measure.ae_ne (volume : Measure ℝ)
      (platformResidualBlockLeft C k a hk ha ha2 hthreshold i))
  have hrightNe : ∀ᵐ theta ∂volume, ∀ i,
      theta ≠ platformResidualBlockRight C k a hk ha ha2 hthreshold i :=
    ae_all_iff.2 (fun i ↦ Measure.ae_ne (volume : Measure ℝ)
      (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
  have hblock := ae_exists_mem_Ioo_platformResidualBlock
    C k a hk ha ha2 hthreshold
  filter_upwards [hleftNe, hrightNe, hblock]
    with theta hleft hright hcontains
  intro htheta
  rcases hcontains htheta with ⟨i, hi⟩
  exact tendsto_platformResidualMaterialAbelHilbertPairing_pointwise
    C k a hk ha ha2 hthreshold
    xMinus xPlus sigmaMinus sigmaPlus i hi hleft hright
theorem platformResidualMaterialFiniteJumpPairingCertificate
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (xMinus xPlus sigmaMinus sigmaPlus : ℝ)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus) :
    PlatformResidualMaterialFiniteJumpPairingCertificate C k a
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold := by
  let bound := platformResidualMaterialBoundaryPairingMajorant C k a
    hk ha ha2 hthreshold xMinus xPlus sigmaMinus sigmaPlus
  refine ⟨bound, ?_, ?_, ?_, ?_⟩
  · dsimp only [bound]
    exact intervalIntegrable_platformResidualMaterialBoundaryPairingMajorant
      C k a hk ha ha2 hthreshold
        xMinus xPlus sigmaMinus sigmaPlus
        hxMinus hxPlus hsigmaMinus hsigmaPlus
  · intro n
    exact
      aestronglyMeasurable_platformResidualMaterialAbelHilbertPairing_canonical
        C k a xMinus xPlus sigmaMinus sigmaPlus
          hk ha ha2 hthreshold n
  · intro n
    have hleftNe : ∀ᵐ theta ∂volume, ∀ i,
        theta ≠ platformResidualBlockLeft C k a hk ha ha2 hthreshold i :=
      ae_all_iff.2 (fun i ↦ Measure.ae_ne (volume : Measure ℝ)
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i))
    have hrightNe : ∀ᵐ theta ∂volume, ∀ i,
        theta ≠ platformResidualBlockRight C k a hk ha ha2 hthreshold i :=
      ae_all_iff.2 (fun i ↦ Measure.ae_ne (volume : Measure ℝ)
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
    filter_upwards [hleftNe, hrightNe,
      Measure.ae_ne (volume : Measure ℝ) Real.pi]
      with theta hleft hright hpi
    intro htheta
    rw [uIoc_of_le Real.pi_pos.le] at htheta
    have hthetaIoo : theta ∈ Ioo (0 : ℝ) Real.pi :=
      ⟨htheta.1, lt_of_le_of_ne htheta.2 hpi⟩
    dsimp only [bound]
    exact
      norm_platformResidualMaterialAbelHilbertPairing_canonical_le_majorant
        C k a hk ha ha2 hthreshold
          xMinus xPlus sigmaMinus sigmaPlus
          hxMinus hxPlus hsigmaMinus hsigmaPlus
          hthetaIoo hleft hright n
  · exact ae_tendsto_platformResidualMaterialAbelHilbertPairing_canonical
      C k a hk ha ha2 hthreshold
        xMinus xPlus sigmaMinus sigmaPlus
end
end Erdos1038
end
section
open Polynomial
namespace Erdos1038
noncomputable section
def HighKNormalizedPlatformCertificate : Prop :=
  ∀ (g : Polynomial ℝ) (h : EndpointNormalizationHypotheses g),
    ∀ hres : endpointResidualRoots h.normalizedPolynomial ≠ 0,
      29 / 20 < normalizedEndpointResidualRatio h →
        ∃ (platformA xMinus xPlus : ℝ)
          (hk : 1 ≤ normalizedEndpointResidualRatio h)
          (ha : 0 < platformA) (_ha1 : 1 ≤ platformA)
          (ha2 : platformA < 2)
          (hthreshold : platformThreshold
            (normalizedEndpointResidualRatio h) ≤ platformA),
          PlatformExplicitExteriorCrossingCertificate
              (normalizedEndpointResidualRatio h) platformA
              xMinus xPlus ∧
            PlatformEffectiveCalibration
              (normalizedEndpointResidualRatio h) platformA
              xMinus xPlus
              (-1 / platformExteriorWx (normalizedEndpointResidualRatio h)
                platformA xMinus)
              (1 / platformExteriorWx (normalizedEndpointResidualRatio h)
                platformA xPlus) ∧
            PlatformResidualMaterialFiniteJumpPairingCertificate
              (h.normalizedResidualConfiguration hres)
              (normalizedEndpointResidualRatio h) platformA
              xMinus xPlus
              (platformReferenceNegativeCrossingAdjointWeight
                (h.normalizedResidualConfiguration hres)
                (normalizedEndpointResidualRatio h) platformA
                hk ha ha2 hthreshold xMinus)
              (platformReferencePositiveCrossingAdjointWeight
                (h.normalizedResidualConfiguration hres)
                (normalizedEndpointResidualRatio h) platformA
                hk ha ha2 hthreshold xPlus)
              hk ha ha2 hthreshold
def HighKExplicitPlatformCalibrationCover : Prop :=
  ∀ k : ℝ, 29 / 20 < k →
    ∃ (platformA xMinus xPlus : ℝ)
      (_hk : 1 ≤ k) (_ha : 0 < platformA)
      (_ha1 : 1 ≤ platformA) (_ha2 : platformA < 2)
      (_hthreshold : platformThreshold k ≤ platformA),
      PlatformExplicitExteriorCrossingCertificate
          k platformA xMinus xPlus ∧
        PlatformEffectiveCalibration k platformA xMinus xPlus
          (-1 / platformExteriorWx k platformA xMinus)
          (1 / platformExteriorWx k platformA xPlus)
def PlatformResidualMaterialUniformFiniteJumpCertificate : Prop :=
  ∀ {iota : Type} [Fintype iota] [LinearOrder iota]
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (xMinus xPlus sigmaMinus sigmaPlus : ℝ)
    (_hxMinus : xMinus < a) (_hxPlus : xPlus < a)
    (_hsigmaMinus : 0 < sigmaMinus) (_hsigmaPlus : 0 < sigmaPlus),
    PlatformResidualMaterialFiniteJumpPairingCertificate
      C k a xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
theorem platformResidualMaterialUniformFiniteJumpCertificate :
    PlatformResidualMaterialUniformFiniteJumpCertificate := by
  intro iota _instFintype _instLinearOrder C
    k a hk ha ha2 hthreshold
    xMinus xPlus sigmaMinus sigmaPlus
    hxMinus hxPlus hsigmaMinus hsigmaPlus
  exact platformResidualMaterialFiniteJumpPairingCertificate
    C k a hk ha ha2 hthreshold
      xMinus xPlus sigmaMinus sigmaPlus
      hxMinus hxPlus hsigmaMinus hsigmaPlus
theorem highKNormalizedPlatformCertificate_of_cover_and_uniformFiniteJump
    (hcover : HighKExplicitPlatformCalibrationCover)
    (hfiniteJump : PlatformResidualMaterialUniformFiniteJumpCertificate) :
    HighKNormalizedPlatformCertificate := by
  intro g h hres hkHigh
  let k := normalizedEndpointResidualRatio h
  let C := h.normalizedResidualConfiguration hres
  rcases hcover k hkHigh with
    ⟨platformA, xMinus, xPlus, hk, ha, ha1, ha2, hthreshold,
      hcrossing, hcalibration⟩
  have hcanonical := hcrossing.toCanonical C hk ha ha2 hthreshold
  have hjump := hfiniteJump C k platformA hk ha ha2 hthreshold
    xMinus xPlus
    (platformReferenceNegativeCrossingAdjointWeight C k platformA
      hk ha ha2 hthreshold xMinus)
    (platformReferencePositiveCrossingAdjointWeight C k platformA
      hk ha ha2 hthreshold xPlus)
    (hcrossing.xMinus_neg.trans ha) hcrossing.xPlus_lt_platform
    hcanonical.negativeWeight_pos hcanonical.positiveWeight_pos
  exact ⟨platformA, xMinus, xPlus, hk, ha, ha1, ha2, hthreshold,
    hcrossing, hcalibration, hjump⟩
theorem highKNormalizedFunctional_of_platformCertificate
    (hcertificate : HighKNormalizedPlatformCertificate) :
    HighKNormalizedFunctionalStrictLowerBound := by
  intro g h hres hkHigh
  rcases hcertificate g h hres hkHigh with
    ⟨platformA, xMinus, xPlus, hk, ha, ha1, ha2, hthreshold,
      hcrossing, hcalibration, hfiniteJump⟩
  exact h.normalized_functional_strict_of_finiteJumpExplicitCrossing
    hres hk ha ha1 ha2 hthreshold hcrossing hcalibration hfiniteJump
theorem mainTheorem_of_highKNormalizedPlatformCertificate
    (hcertificate : HighKNormalizedPlatformCertificate) : MainTheorem := by
  apply mainTheorem_of_highKEndpointStrictLowerBound
  apply highKEndpointStrictLowerBound_of_normalizedFunctional
  exact highKNormalizedFunctional_of_platformCertificate hcertificate
theorem mainTheorem_of_explicitPlatformCover_and_uniformFiniteJump
    (hcover : HighKExplicitPlatformCalibrationCover)
    (hfiniteJump : PlatformResidualMaterialUniformFiniteJumpCertificate) :
    MainTheorem := by
  apply mainTheorem_of_highKNormalizedPlatformCertificate
  exact highKNormalizedPlatformCertificate_of_cover_and_uniformFiniteJump
    hcover hfiniteJump
theorem mainTheorem_of_explicitPlatformCover
    (hcover : HighKExplicitPlatformCalibrationCover) : MainTheorem :=
  mainTheorem_of_explicitPlatformCover_and_uniformFiniteJump
    hcover platformResidualMaterialUniformFiniteJumpCertificate
end
end Erdos1038
end
section
open Filter MeasureTheory Set
namespace Erdos1038
noncomputable section
open HighKPlatformFormula
def terminalPlatformRatio (q : ℝ) : ℝ :=
  positiveBufferRatio (A q)
def terminalPlatformEdge (q : ℝ) : ℝ :=
  positiveBufferDistanceLeft (s q)
def terminalPlatformXMinus (q : ℝ) : ℝ :=
  oneCutExteriorDistance q (uMinus q)
def terminalPlatformXPlus (q : ℝ) : ℝ :=
  oneCutExteriorDistance q (uPlus q)
theorem terminalPlatform_parameters
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    0 ≤ terminalPlatformRatio q ∧
      0 < terminalPlatformEdge q ∧
      terminalPlatformEdge q < 2 ∧
      platformThreshold (terminalPlatformRatio q) ≤
        terminalPlatformEdge q := by
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hs := s_mem_Ioo_of_mem_Ioo hqdom
  have hA := A_mem_Ioo_of_mem_Ioo hqdom
  have hAs := A_le_s_of_pos_le_qSoft hq hqs.le
  exact ⟨positiveBufferRatio_nonneg hA.1.le hA.2,
    positiveBufferDistanceLeft_pos hs.1,
    positiveBufferDistanceLeft_lt_two hs.1 hs.2,
    positiveBuffer_threshold_le hs.1.le hs.2 hA.1.le hAs⟩
theorem terminalPlatform_potentialConstant_eq_zero
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    platformPotentialConstant (terminalPlatformRatio q)
      (terminalPlatformEdge q) = 0 := by
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hA := A_mem_Ioo_of_mem_Ioo hqdom
  have hden : 1 - A q ≠ 0 := sub_ne_zero.mpr hA.2.ne'
  have hscale :
      (1 - A q) *
          platformPotentialConstant (terminalPlatformRatio q)
            (terminalPlatformEdge q) =
        positiveBufferPlatformValue (s q) (A q) := by
    unfold terminalPlatformRatio terminalPlatformEdge
      positiveBufferRatio platformPotentialConstant
      positiveBufferPlatformValue
    field_simp [hden]
  have hzero := positiveBufferPlatformValue_s_A_eq_zero hqdom
  have hmul : (1 - A q) *
      platformPotentialConstant (terminalPlatformRatio q)
        (terminalPlatformEdge q) = 0 := by
    rw [hscale, hzero]
  exact (mul_eq_zero.mp hmul).resolve_left hden
theorem platformExteriorCorrection_pos
    {a x : ℝ} (ha : 0 < a) (ha2 : a < 2) (hx : x < a) :
    0 < 1 -
      ((Real.sqrt 2 - Real.sqrt a) /
        (Real.sqrt 2 + Real.sqrt a)) * platformRho a x := by
  have hsqrtTwo : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsqrtA : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsqrtTwoSq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrtASq : (Real.sqrt a) ^ 2 = a := Real.sq_sqrt ha.le
  have hsqrtLt : Real.sqrt a < Real.sqrt 2 := by
    nlinarith
  have hden : 0 < Real.sqrt 2 + Real.sqrt a := add_pos hsqrtTwo hsqrtA
  let rho0 := (Real.sqrt 2 - Real.sqrt a) /
    (Real.sqrt 2 + Real.sqrt a)
  have hrho0Pos : 0 < rho0 := by
    exact div_pos (sub_pos.mpr hsqrtLt) hden
  have hrho0Lt : rho0 < 1 := by
    exact (div_lt_one hden).2 (by linarith)
  have hrho := platformRho_mem_Ioo hx ha2
  have hmulLt : rho0 * platformRho a x < rho0 := by
    simpa only [mul_one] using!
      mul_lt_mul_of_pos_left hrho.2 hrho0Pos
  dsimp only [rho0] at hrho0Pos hrho0Lt hmulLt ⊢
  linarith
theorem positiveBufferPotential_terminal_eq_mul_platformExteriorW
    {q x : ℝ} (hq : 0 < q) (hqs : q < qSoft)
    (hx : x < terminalPlatformEdge q) (hx0 : x ≠ 0) :
    positiveBufferPotential (s q) (A q) (x - 1) =
      (1 - A q) *
        platformExteriorW (terminalPlatformRatio q)
          (terminalPlatformEdge q) x := by
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hs := s_mem_Ioo_of_mem_Ioo hqdom
  have hA := A_mem_Ioo_of_mem_Ioo hqdom
  have hAs := A_le_s_of_pos_le_qSoft hq hqs.le
  obtain ⟨hk, ha, ha2, hthreshold⟩ :=
    terminalPlatform_parameters hq hqs
  have hsplit := positiveBufferPotential_eq_atom_add_continuous
    (s := s q) (alpha := A q) (x := x - 1)
    hs.1 hs.2 hA.1.le hAs
  have hangular :=
    integral_platformConstantReferenceMeasure_log_kernel_eq_angular
      hk ha ha2 hthreshold (d := x)
  change
      (∫ e : ℝ, Real.log |x - e|
        ∂(positiveBufferContinuousDistanceMeasure (s q) (A q))) =
        (1 / Real.pi) *
          ∫ theta : ℝ in 0..Real.pi,
            Real.log
                |x - platformAngularDistance (terminalPlatformEdge q) theta| *
              platformAngularDensity (terminalPlatformRatio q)
                (terminalPlatformEdge q) theta at hangular
  have hangular' :
      (∫ e : ℝ, Real.log |x - e|
        ∂(positiveBufferContinuousDistanceMeasure (s q) (A q))) =
        (1 / Real.pi) *
          ∫ theta : ℝ in 0..Real.pi,
            Real.log
                (platformAngularDistance (terminalPlatformEdge q) theta - x) *
              platformAngularDensity (terminalPlatformRatio q)
                (terminalPlatformEdge q) theta := by
    rw [hangular]
    congr 1
    apply intervalIntegral.integral_congr
    intro theta htheta
    rw [uIcc_of_le Real.pi_pos.le] at htheta
    have hdistance :
        x < platformAngularDistance (terminalPlatformEdge q) theta :=
      hx.trans_le (platformAngularDistance_mem_Icc ha2.le htheta).1
    change
      Real.log |x - platformAngularDistance (terminalPlatformEdge q) theta| *
          platformAngularDensity (terminalPlatformRatio q)
            (terminalPlatformEdge q) theta =
        Real.log (platformAngularDistance (terminalPlatformEdge q) theta - x) *
          platformAngularDensity (terminalPlatformRatio q)
            (terminalPlatformEdge q) theta
    rw [abs_of_neg (sub_neg.mpr hdistance)]
    ring_nf
  have hW := platformExteriorW_eq_angularPotential
    ha ha2 hx hx0 (k := terminalPlatformRatio q)
  rw [hsplit]
  simp only [sub_add_cancel]
  rw [hangular', hW]
  have hratio :
      (1 - A q) * terminalPlatformRatio q = A q := by
    unfold terminalPlatformRatio positiveBufferRatio
    field_simp [sub_ne_zero.mpr hA.2.ne']
  conv_lhs =>
    lhs
    rw [← hratio]
  ring
theorem terminalPlatform_crossing_bounds
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    terminalPlatformXMinus q < 0 ∧
      0 < terminalPlatformXPlus q ∧
      terminalPlatformXMinus q < terminalPlatformXPlus q ∧
      terminalPlatformXPlus q < terminalPlatformEdge q := by
  have hcross := zeroPlatformNegativeEndpoints_order hq hqs
  unfold zeroPlatformNegativeLeftEndpoint
    zeroPlatformNegativeRightEndpoint at hcross
  unfold terminalPlatformXMinus terminalPlatformXPlus terminalPlatformEdge
  constructor
  · linarith [hcross.2.2.1]
  constructor
  · linarith [hcross.1]
  constructor
  · linarith [hcross.2.2.2]
  · linarith [hcross.2.1]
theorem terminalPlatformXPlus_zero
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    platformExteriorW (terminalPlatformRatio q) (terminalPlatformEdge q)
      (terminalPlatformXPlus q) = 0 := by
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hup := uPlus_spec hq hqs
  have hU := positiveBufferPotential_zeroPlatform_oneCut_inner
    hqdom hqs.le hup.1 hup.2.1
  have hroot := exteriorEquation_iff_exteriorFunction_eq_zero.mp hup.2.2
  rw [hroot, neg_zero] at hU
  have hbounds := terminalPlatform_crossing_bounds hq hqs
  have hbridge := positiveBufferPotential_terminal_eq_mul_platformExteriorW
    hq hqs hbounds.2.2.2 hbounds.2.1.ne'
  have hUzero :
      positiveBufferPotential (s q) (A q)
        (terminalPlatformXPlus q - 1) = 0 := by
    simpa [terminalPlatformXPlus] using! hU
  rw [hUzero] at hbridge
  have hqdomain := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hA := A_mem_Ioo_of_mem_Ioo hqdomain
  exact (mul_eq_zero.mp hbridge.symm).resolve_left
    (sub_ne_zero.mpr hA.2.ne')
theorem terminalPlatformXMinus_zero
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    platformExteriorW (terminalPlatformRatio q) (terminalPlatformEdge q)
      (terminalPlatformXMinus q) = 0 := by
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hum := uMinus_spec hq hqs.le
  have hU := positiveBufferPotential_zeroPlatform_oneCut_outer
    hqdom hqs.le hum.1
  have hroot := exteriorEquation_iff_exteriorFunction_eq_zero.mp hum.2
  rw [hroot, neg_zero] at hU
  have hbounds := terminalPlatform_crossing_bounds hq hqs
  have hedge := (terminalPlatform_parameters hq hqs).2.1
  have hbridge := positiveBufferPotential_terminal_eq_mul_platformExteriorW
    hq hqs (hbounds.1.trans hedge) hbounds.1.ne
  have hUzero :
      positiveBufferPotential (s q) (A q)
        (terminalPlatformXMinus q - 1) = 0 := by
    simpa [terminalPlatformXMinus] using! hU
  rw [hUzero] at hbridge
  have hA := A_mem_Ioo_of_mem_Ioo hqdom
  exact (mul_eq_zero.mp hbridge.symm).resolve_left
    (sub_ne_zero.mpr hA.2.ne')
theorem platformExteriorW_terminal_inner
    {q u : ℝ} (hq : 0 < q) (hqs : q < qSoft)
    (hu : 1 < u) (huq : u < q⁻¹) :
    platformExteriorW (terminalPlatformRatio q) (terminalPlatformEdge q)
        (oneCutExteriorDistance q u) =
      -exteriorFunction q u / (1 - A q) := by
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hq1 := mem_Ioo_zero_qCeiling_imp_lt_one hqdom
  have hanti := oneCutExteriorDistance_strictAntiOn_Ici hq
  have hxlt : oneCutExteriorDistance q u < terminalPlatformEdge q := by
    have hstrict := hanti (show (1 : ℝ) ∈ Ici 1 by simp)
      (show u ∈ Ici 1 by exact hu.le) hu
    rw [oneCutExteriorDistance_one hq] at hstrict
    exact hstrict
  have hxpos : 0 < oneCutExteriorDistance q u := by
    have hinv1 := one_lt_inv_q hq hq1
    have hstrict := hanti (show u ∈ Ici 1 by exact hu.le)
      (show q⁻¹ ∈ Ici 1 by exact hinv1.le) huq
    rw [oneCutExteriorDistance_inv] at hstrict
    exact hstrict
  have hbridge := positiveBufferPotential_terminal_eq_mul_platformExteriorW
    hq hqs hxlt hxpos.ne'
  have hU := positiveBufferPotential_zeroPlatform_oneCut_inner
    hqdom hqs.le hu huq
  rw [hU] at hbridge
  have hA := A_mem_Ioo_of_mem_Ioo hqdom
  apply (eq_div_iff (sub_ne_zero.mpr hA.2.ne')).2
  calc
    platformExteriorW (terminalPlatformRatio q) (terminalPlatformEdge q)
          (oneCutExteriorDistance q u) * (1 - A q) =
        (1 - A q) *
          platformExteriorW (terminalPlatformRatio q) (terminalPlatformEdge q)
            (oneCutExteriorDistance q u) := by ring
    _ = -exteriorFunction q u := hbridge.symm
theorem platformExteriorW_terminal_outer
    {q u : ℝ} (hq : 0 < q) (hqs : q < qSoft)
    (huq : q⁻¹ < u) :
    platformExteriorW (terminalPlatformRatio q) (terminalPlatformEdge q)
        (oneCutExteriorDistance q u) =
      -exteriorFunction q u / (1 - A q) := by
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hq1 := mem_Ioo_zero_qCeiling_imp_lt_one hqdom
  have hinv1 := one_lt_inv_q hq hq1
  have hu : 1 < u := hinv1.trans huq
  have hanti := oneCutExteriorDistance_strictAntiOn_Ici hq
  have hxlt : oneCutExteriorDistance q u < terminalPlatformEdge q := by
    have hstrict := hanti (show (1 : ℝ) ∈ Ici 1 by simp)
      (show u ∈ Ici 1 by exact hu.le) hu
    rw [oneCutExteriorDistance_one hq] at hstrict
    exact hstrict
  have hxneg : oneCutExteriorDistance q u < 0 := by
    have hstrict := hanti (show q⁻¹ ∈ Ici 1 by exact hinv1.le)
      (show u ∈ Ici 1 by exact hu.le) huq
    rw [oneCutExteriorDistance_inv] at hstrict
    exact hstrict
  have hbridge := positiveBufferPotential_terminal_eq_mul_platformExteriorW
    hq hqs hxlt hxneg.ne
  have hU := positiveBufferPotential_zeroPlatform_oneCut_outer
    hqdom hqs.le huq
  rw [hU] at hbridge
  have hA := A_mem_Ioo_of_mem_Ioo hqdom
  apply (eq_div_iff (sub_ne_zero.mpr hA.2.ne')).2
  calc
    platformExteriorW (terminalPlatformRatio q) (terminalPlatformEdge q)
          (oneCutExteriorDistance q u) * (1 - A q) =
        (1 - A q) *
          platformExteriorW (terminalPlatformRatio q) (terminalPlatformEdge q)
            (oneCutExteriorDistance q u) := by ring
    _ = -exteriorFunction q u := hbridge.symm
theorem terminalPlatformXPlus_slope_pos
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    0 < platformExteriorWx (terminalPlatformRatio q)
      (terminalPlatformEdge q) (terminalPlatformXPlus q) := by
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hq1 := mem_Ioo_zero_qCeiling_imp_lt_one hqdom
  have hA := A_mem_Ioo_of_mem_Ioo hqdom
  have hup := uPlus_spec hq hqs
  have hbounds := terminalPlatform_crossing_bounds hq hqs
  have hparams := terminalPlatform_parameters hq hqs
  have hcorr :
      1 -
          ((Real.sqrt 2 - Real.sqrt (terminalPlatformEdge q)) /
            (Real.sqrt 2 + Real.sqrt (terminalPlatformEdge q))) *
            platformRho (terminalPlatformEdge q) (terminalPlatformXPlus q) ≠ 0 :=
    (platformExteriorCorrection_pos hparams.2.1 hparams.2.2.1
      hbounds.2.2.2).ne'
  have hW := hasDerivAt_platformExteriorW_x
    (k := terminalPlatformRatio q)
    hbounds.2.2.2 hparams.2.2.1 hbounds.2.1.ne' hcorr
  have hD := hasDerivAt_oneCutExteriorDistance
    (q := q) (u := uPlus q) (by linarith [hup.1])
  have hleft := hW.comp (uPlus q) hD
  have hext := hasDerivAt_exteriorFunction_inner hq
    (by linarith [hup.1]) (hq1.trans hup.1) hup.2.1
  have hright : HasDerivAt
      (fun u : ℝ ↦ -exteriorFunction q u / (1 - A q))
      (-innerPartialU q (uPlus q) / (1 - A q)) (uPlus q) := by
    simpa [innerPartialU, innerNumerator, exteriorB] using!
      hext.neg.div_const (1 - A q)
  have hevent :
      (fun u : ℝ ↦
        platformExteriorW (terminalPlatformRatio q) (terminalPlatformEdge q)
          (oneCutExteriorDistance q u)) =ᶠ[nhds (uPlus q)]
        (fun u : ℝ ↦ -exteriorFunction q u / (1 - A q)) := by
    filter_upwards [Ioi_mem_nhds hup.1, Iio_mem_nhds hup.2.1] with u hu1 huq
    exact platformExteriorW_terminal_inner hq hqs hu1 huq
  have hslope :
      platformExteriorWx (terminalPlatformRatio q) (terminalPlatformEdge q)
            (terminalPlatformXPlus q) *
          (H q * (-1 + ((uPlus q) ^ 2)⁻¹)) =
        -innerPartialU q (uPlus q) / (1 - A q) := by
    change
      platformExteriorWx (terminalPlatformRatio q) (terminalPlatformEdge q)
            (oneCutExteriorDistance q (uPlus q)) *
          (H q * (-1 + ((uPlus q) ^ 2)⁻¹)) =
        -innerPartialU q (uPlus q) / (1 - A q)
    exact hleft.unique (hright.congr_of_eventuallyEq hevent)
  have hinv : ((uPlus q) ^ 2)⁻¹ < 1 := by
    rw [inv_lt_one₀ (sq_pos_of_pos (by linarith [hup.1]))]
    nlinarith [hup.1]
  have hDneg : H q * (-1 + ((uPlus q) ^ 2)⁻¹) < 0 :=
    mul_neg_of_pos_of_neg (H_pos hq) (by linarith)
  have hrightNeg :
      -innerPartialU q (uPlus q) / (1 - A q) < 0 :=
    div_neg_of_neg_of_pos (neg_lt_zero.mpr (innerPartialU_uPlus_pos hq hqs))
      (sub_pos.mpr hA.2)
  by_contra hn
  have hWxNonpos :
      platformExteriorWx (terminalPlatformRatio q) (terminalPlatformEdge q)
          (terminalPlatformXPlus q) ≤ 0 := le_of_not_gt hn
  have hprodNonneg := mul_nonneg_of_nonpos_of_nonpos hWxNonpos hDneg.le
  rw [hslope] at hprodNonneg
  linarith
theorem terminalPlatformXMinus_slope_neg
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    platformExteriorWx (terminalPlatformRatio q)
        (terminalPlatformEdge q) (terminalPlatformXMinus q) < 0 := by
  have hqdom := q_mem_Ioo_of_pos_le_qSoft hq hqs.le
  have hq1 := mem_Ioo_zero_qCeiling_imp_lt_one hqdom
  have hA := A_mem_Ioo_of_mem_Ioo hqdom
  have hinv1 := one_lt_inv_q hq hq1
  have hum := uMinus_spec hq hqs.le
  have hu1 : 1 < uMinus q := hinv1.trans hum.1
  have hbounds := terminalPlatform_crossing_bounds hq hqs
  have hparams := terminalPlatform_parameters hq hqs
  have hxminusa : terminalPlatformXMinus q < terminalPlatformEdge q :=
    hbounds.1.trans hparams.2.1
  have hcorr :
      1 -
          ((Real.sqrt 2 - Real.sqrt (terminalPlatformEdge q)) /
            (Real.sqrt 2 + Real.sqrt (terminalPlatformEdge q))) *
            platformRho (terminalPlatformEdge q) (terminalPlatformXMinus q) ≠ 0 :=
    (platformExteriorCorrection_pos hparams.2.1 hparams.2.2.1
      hxminusa).ne'
  have hW := hasDerivAt_platformExteriorW_x
    (k := terminalPlatformRatio q)
    hxminusa hparams.2.2.1 hbounds.1.ne hcorr
  have hD := hasDerivAt_oneCutExteriorDistance
    (q := q) (u := uMinus q) (by linarith [hu1])
  have hleft := hW.comp (uMinus q) hD
  have hext := hasDerivAt_exteriorFunction_outer hq hq1 hum.1
  have hright : HasDerivAt
      (fun u : ℝ ↦ -exteriorFunction q u / (1 - A q))
      (-outerPartialU q (uMinus q) / (1 - A q)) (uMinus q) := by
    simpa [outerPartialU] using! hext.neg.div_const (1 - A q)
  have hevent :
      (fun u : ℝ ↦
        platformExteriorW (terminalPlatformRatio q) (terminalPlatformEdge q)
          (oneCutExteriorDistance q u)) =ᶠ[nhds (uMinus q)]
        (fun u : ℝ ↦ -exteriorFunction q u / (1 - A q)) := by
    filter_upwards [Ioi_mem_nhds hum.1] with u huq
    exact platformExteriorW_terminal_outer hq hqs huq
  have hslope :
      platformExteriorWx (terminalPlatformRatio q) (terminalPlatformEdge q)
            (terminalPlatformXMinus q) *
          (H q * (-1 + ((uMinus q) ^ 2)⁻¹)) =
        -outerPartialU q (uMinus q) / (1 - A q) := by
    change
      platformExteriorWx (terminalPlatformRatio q) (terminalPlatformEdge q)
            (oneCutExteriorDistance q (uMinus q)) *
          (H q * (-1 + ((uMinus q) ^ 2)⁻¹)) =
        -outerPartialU q (uMinus q) / (1 - A q)
    exact hleft.unique (hright.congr_of_eventuallyEq hevent)
  have hinv : ((uMinus q) ^ 2)⁻¹ < 1 := by
    rw [inv_lt_one₀ (sq_pos_of_pos (by linarith [hu1]))]
    nlinarith [hu1]
  have hDneg : H q * (-1 + ((uMinus q) ^ 2)⁻¹) < 0 :=
    mul_neg_of_pos_of_neg (H_pos hq) (by linarith)
  have hrightPos :
      0 < -outerPartialU q (uMinus q) / (1 - A q) :=
    div_pos (neg_pos.mpr (outerPartialU_uMinus_neg hq hqs.le))
      (sub_pos.mpr hA.2)
  by_contra hn
  have hWxNonneg :
      0 ≤ platformExteriorWx (terminalPlatformRatio q) (terminalPlatformEdge q)
          (terminalPlatformXMinus q) := le_of_not_gt hn
  have hprodNonpos := mul_nonpos_of_nonneg_of_nonpos hWxNonneg hDneg.le
  rw [hslope] at hprodNonpos
  linarith
theorem terminalPlatform_crossing_width (q : ℝ) :
    terminalPlatformXPlus q - terminalPlatformXMinus q = Lambda q := by
  have hwidth := zeroPlatformNegativeEndpoints_length q
  unfold zeroPlatformNegativeRightEndpoint
    zeroPlatformNegativeLeftEndpoint at hwidth
  unfold terminalPlatformXPlus terminalPlatformXMinus
  linarith
theorem terminalPlatform_crossing_data
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    terminalPlatformXMinus q < 0 ∧
      0 < terminalPlatformXPlus q ∧
      terminalPlatformXMinus q < terminalPlatformXPlus q ∧
      terminalPlatformXPlus q < terminalPlatformEdge q ∧
      platformExteriorW (terminalPlatformRatio q) (terminalPlatformEdge q)
          (terminalPlatformXMinus q) = 0 ∧
      platformExteriorW (terminalPlatformRatio q) (terminalPlatformEdge q)
          (terminalPlatformXPlus q) = 0 ∧
      platformExteriorWx (terminalPlatformRatio q) (terminalPlatformEdge q)
          (terminalPlatformXMinus q) < 0 ∧
      0 < platformExteriorWx (terminalPlatformRatio q) (terminalPlatformEdge q)
          (terminalPlatformXPlus q) ∧
      terminalPlatformXPlus q - terminalPlatformXMinus q = Lambda q := by
  have hbounds := terminalPlatform_crossing_bounds hq hqs
  exact ⟨hbounds.1, hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2,
    terminalPlatformXMinus_zero hq hqs,
    terminalPlatformXPlus_zero hq hqs,
    terminalPlatformXMinus_slope_neg hq hqs,
    terminalPlatformXPlus_slope_pos hq hqs,
    terminalPlatform_crossing_width q⟩
theorem terminalPlatform_explicitCrossingCertificate
    {q : ℝ} (hq : 0 < q) (hqs : q < qSoft) :
    PlatformExplicitExteriorCrossingCertificate
      (terminalPlatformRatio q) (terminalPlatformEdge q)
      (terminalPlatformXMinus q) (terminalPlatformXPlus q) := by
  have hdata := terminalPlatform_crossing_data hq hqs
  exact
    { xMinus_neg := hdata.1
      xPlus_pos := hdata.2.1
      xPlus_lt_platform := hdata.2.2.2.1
      xMinus_zero := hdata.2.2.2.2.1
      xPlus_zero := hdata.2.2.2.2.2.1
      xMinus_slope_neg := hdata.2.2.2.2.2.2.1
      xPlus_slope_pos := hdata.2.2.2.2.2.2.2.1 }
end
end Erdos1038
end
