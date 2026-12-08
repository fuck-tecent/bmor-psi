import Conjectures.Erdos.P1038.Part004L

section
open Set
namespace Erdos1038
noncomputable section
open HighKPlatformFormula
namespace HighKPlatformFormula
def ContinuousPlatformCrossingPair.restrict
    {edge : HighKPlatformEdge}
    {kLo kHi xmLo xmHi xpLo xpHi localLo localHi : ℝ}
    (branches : ContinuousPlatformCrossingPair edge
      kLo kHi xmLo xmHi xpLo xpHi)
    (hparam : ∀ k : Icc localLo localHi,
      (k : ℝ) ∈ Icc kLo kHi) :
    ContinuousPlatformCrossingPair edge
      localLo localHi xmLo xmHi xpLo xpHi where
  xMinus := fun k ↦ branches.xMinus ⟨k, hparam k⟩
  xPlus := fun k ↦ branches.xPlus ⟨k, hparam k⟩
  continuous_xMinus := branches.continuous_xMinus.comp
    (continuous_subtype_val.subtype_mk _)
  continuous_xPlus := branches.continuous_xPlus.comp
    (continuous_subtype_val.subtype_mk _)
  xMinus_mem := fun k ↦ branches.xMinus_mem ⟨k, hparam k⟩
  xPlus_mem := fun k ↦ branches.xPlus_mem ⟨k, hparam k⟩
  xMinus_zero := fun k ↦ by
    simpa using! branches.xMinus_zero ⟨k, hparam k⟩
  xPlus_zero := fun k ↦ by
    simpa using! branches.xPlus_zero ⟨k, hparam k⟩
@[simp] theorem ContinuousPlatformCrossingPair.restrict_xMinus
    {edge : HighKPlatformEdge}
    {kLo kHi xmLo xmHi xpLo xpHi localLo localHi : ℝ}
    (branches : ContinuousPlatformCrossingPair edge
      kLo kHi xmLo xmHi xpLo xpHi)
    (hparam : ∀ k : Icc localLo localHi,
      (k : ℝ) ∈ Icc kLo kHi)
    (k : Icc localLo localHi) :
    (branches.restrict hparam).xMinus k =
      branches.xMinus ⟨k, hparam k⟩ := rfl
@[simp] theorem ContinuousPlatformCrossingPair.restrict_xPlus
    {edge : HighKPlatformEdge}
    {kLo kHi xmLo xmHi xpLo xpHi localLo localHi : ℝ}
    (branches : ContinuousPlatformCrossingPair edge
      kLo kHi xmLo xmHi xpLo xpHi)
    (hparam : ∀ k : Icc localLo localHi,
      (k : ℝ) ∈ Icc kLo kHi)
    (k : Icc localLo localHi) :
    (branches.restrict hparam).xPlus k =
      branches.xPlus ⟨k, hparam k⟩ := rfl
theorem PlatformCrossingBranchCertificate.exterior_injOn
    {logTerms sqrtSteps : ℕ} {edge : HighKPlatformEdge}
    {side : PlatformCrossingSide}
    (cert : PlatformCrossingBranchCertificate
      logTerms sqrtSteps edge side)
    {k xLo xHi other ell pi : ℝ}
    (hcoordinate : ∀ x ∈ Icc xLo xHi,
      CrossingCoordinateHasSide side x)
    (hxa : ∀ x ∈ Icc xLo xHi,
      x < highKPlatformEdge edge k)
    (ha2 : highKPlatformEdge edge k < 2)
    (hcorr : ∀ x ∈ Icc xLo xHi,
      1 - ((Real.sqrt 2 - Real.sqrt (highKPlatformEdge edge k)) /
        (Real.sqrt 2 + Real.sqrt (highKPlatformEdge edge k))) *
          platformRho (highKPlatformEdge edge k) x ≠ 0)
    (henvelope : ∀ x ∈ Icc xLo xHi, ∀ i,
      (cert.envelope i).Contains
        (crossingEnvironment side k x other ell pi i)) :
    Set.InjOn
      (fun x ↦ platformExteriorW k (highKPlatformEdge edge k) x)
      (Icc xLo xHi) := by
  have hx0 : ∀ x ∈ Icc xLo xHi, x ≠ 0 := by
    intro x hx hxzero
    subst x
    have hs := hcoordinate 0 hx
    cases side <;> simp [CrossingCoordinateHasSide] at hs
  have hcontinuous : ContinuousOn
      (fun x ↦ platformExteriorW k (highKPlatformEdge edge k) x)
      (Icc xLo xHi) := by
    intro x hx
    exact (hasDerivAt_platformExteriorW_x
      (hxa x hx) ha2 (hx0 x hx) (hcorr x hx)).continuousAt.continuousWithinAt
  cases side with
  | minus =>
      apply (strictAntiOn_of_deriv_neg
        (convex_Icc xLo xHi) hcontinuous ?_).injOn
      intro x hx
      have hxmem : x ∈ Icc xLo xHi := interior_subset hx
      rw [(hasDerivAt_platformExteriorW_x
        (hxa x hxmem) ha2 (hx0 x hxmem) (hcorr x hxmem)).deriv]
      simpa [TransverseHasSide] using!
        cert.transverse_hasSide (henvelope x hxmem)
  | plus =>
      apply (strictMonoOn_of_deriv_pos
        (convex_Icc xLo xHi) hcontinuous ?_).injOn
      intro x hx
      have hxmem : x ∈ Icc xLo xHi := interior_subset hx
      rw [(hasDerivAt_platformExteriorW_x
        (hxa x hxmem) ha2 (hx0 x hxmem) (hcorr x hxmem)).deriv]
      simpa [TransverseHasSide] using!
        cert.transverse_hasSide (henvelope x hxmem)
theorem crossingPair_xMinus_eq_of_nested_injOn
    {edge : HighKPlatformEdge}
    {kLo kHi xmLo xmHi xpLo xpHi : ℝ}
    {localLo localHi localXmLo localXmHi localXpLo localXpHi : ℝ}
    (global : ContinuousPlatformCrossingPair edge
      kLo kHi xmLo xmHi xpLo xpHi)
    (tight : ContinuousPlatformCrossingPair edge
      localLo localHi localXmLo localXmHi localXpLo localXpHi)
    (hparam : ∀ k : Icc localLo localHi,
      (k : ℝ) ∈ Icc kLo kHi)
    (hxm : Icc localXmLo localXmHi ⊆ Icc xmLo xmHi)
    (hinj : ∀ k : Icc localLo localHi,
      Set.InjOn
        (fun x ↦ platformExteriorW k (highKPlatformEdge edge k) x)
        (Icc xmLo xmHi)) :
    ∀ k : Icc localLo localHi,
      global.xMinus ⟨k, hparam k⟩ = tight.xMinus k := by
  intro k
  apply hinj k
  · exact global.xMinus_mem ⟨k, hparam k⟩
  · exact hxm (tight.xMinus_mem k)
  · simpa using!
      (global.xMinus_zero ⟨k, hparam k⟩).trans
        (tight.xMinus_zero k).symm
theorem crossingPair_xPlus_eq_of_nested_injOn
    {edge : HighKPlatformEdge}
    {kLo kHi xmLo xmHi xpLo xpHi : ℝ}
    {localLo localHi localXmLo localXmHi localXpLo localXpHi : ℝ}
    (global : ContinuousPlatformCrossingPair edge
      kLo kHi xmLo xmHi xpLo xpHi)
    (tight : ContinuousPlatformCrossingPair edge
      localLo localHi localXmLo localXmHi localXpLo localXpHi)
    (hparam : ∀ k : Icc localLo localHi,
      (k : ℝ) ∈ Icc kLo kHi)
    (hxp : Icc localXpLo localXpHi ⊆ Icc xpLo xpHi)
    (hinj : ∀ k : Icc localLo localHi,
      Set.InjOn
        (fun x ↦ platformExteriorW k (highKPlatformEdge edge k) x)
        (Icc xpLo xpHi)) :
    ∀ k : Icc localLo localHi,
      global.xPlus ⟨k, hparam k⟩ = tight.xPlus k := by
  intro k
  apply hinj k
  · exact global.xPlus_mem ⟨k, hparam k⟩
  · exact hxp (tight.xPlus_mem k)
  · simpa using!
      (global.xPlus_zero ⟨k, hparam k⟩).trans
        (tight.xPlus_zero k).symm
theorem crossingPair_eq_of_nested_injOn
    {edge : HighKPlatformEdge}
    {kLo kHi xmLo xmHi xpLo xpHi : ℝ}
    {localLo localHi localXmLo localXmHi localXpLo localXpHi : ℝ}
    (global : ContinuousPlatformCrossingPair edge
      kLo kHi xmLo xmHi xpLo xpHi)
    (tight : ContinuousPlatformCrossingPair edge
      localLo localHi localXmLo localXmHi localXpLo localXpHi)
    (hparam : ∀ k : Icc localLo localHi,
      (k : ℝ) ∈ Icc kLo kHi)
    (hxm : Icc localXmLo localXmHi ⊆ Icc xmLo xmHi)
    (hxp : Icc localXpLo localXpHi ⊆ Icc xpLo xpHi)
    (hinjMinus : ∀ k : Icc localLo localHi,
      Set.InjOn
        (fun x ↦ platformExteriorW k (highKPlatformEdge edge k) x)
        (Icc xmLo xmHi))
    (hinjPlus : ∀ k : Icc localLo localHi,
      Set.InjOn
        (fun x ↦ platformExteriorW k (highKPlatformEdge edge k) x)
        (Icc xpLo xpHi)) :
    (∀ k : Icc localLo localHi,
      global.xMinus ⟨k, hparam k⟩ = tight.xMinus k) ∧
    (∀ k : Icc localLo localHi,
      global.xPlus ⟨k, hparam k⟩ = tight.xPlus k) := by
  exact ⟨crossingPair_xMinus_eq_of_nested_injOn
      global tight hparam hxm hinjMinus,
    crossingPair_xPlus_eq_of_nested_injOn
      global tight hparam hxp hinjPlus⟩
theorem platformAffineCalibration_transfer_crossingPair
    {edge : HighKPlatformEdge}
    {kLo kHi xmLo xmHi xpLo xpHi : ℝ}
    {localLo localHi localXmLo localXmHi localXpLo localXpHi ell : ℝ}
    (global : ContinuousPlatformCrossingPair edge
      kLo kHi xmLo xmHi xpLo xpHi)
    (tight : ContinuousPlatformCrossingPair edge
      localLo localHi localXmLo localXmHi localXpLo localXpHi)
    (hparam : ∀ k : Icc localLo localHi,
      (k : ℝ) ∈ Icc kLo kHi)
    (k : Icc localLo localHi)
    (hminus : global.xMinus ⟨k, hparam k⟩ = tight.xMinus k)
    (hplus : global.xPlus ⟨k, hparam k⟩ = tight.xPlus k)
    (hlocal : PlatformAffineCalibration k (highKPlatformEdge edge k)
      (tight.xMinus k) (tight.xPlus k)
      (-1 / platformExteriorWx k (highKPlatformEdge edge k)
        (tight.xMinus k))
      (1 / platformExteriorWx k (highKPlatformEdge edge k)
        (tight.xPlus k))
      (platformEffectiveConstant ell k (highKPlatformEdge edge k)
        (tight.xMinus k) (tight.xPlus k)
        (-1 / platformExteriorWx k (highKPlatformEdge edge k)
          (tight.xMinus k))
        (1 / platformExteriorWx k (highKPlatformEdge edge k)
          (tight.xPlus k)))) :
    PlatformAffineCalibration k (highKPlatformEdge edge k)
      (global.xMinus ⟨k, hparam k⟩) (global.xPlus ⟨k, hparam k⟩)
      (-1 / platformExteriorWx k (highKPlatformEdge edge k)
        (global.xMinus ⟨k, hparam k⟩))
      (1 / platformExteriorWx k (highKPlatformEdge edge k)
        (global.xPlus ⟨k, hparam k⟩))
      (platformEffectiveConstant ell k (highKPlatformEdge edge k)
        (global.xMinus ⟨k, hparam k⟩) (global.xPlus ⟨k, hparam k⟩)
        (-1 / platformExteriorWx k (highKPlatformEdge edge k)
          (global.xMinus ⟨k, hparam k⟩))
        (1 / platformExteriorWx k (highKPlatformEdge edge k)
          (global.xPlus ⟨k, hparam k⟩))) := by
  rw [hminus, hplus]
  exact hlocal
theorem platformConstantEdgeCalibration_transfer_crossingPair
    {edge : HighKPlatformEdge}
    {kLo kHi xmLo xmHi xpLo xpHi : ℝ}
    {localLo localHi localXmLo localXmHi localXpLo localXpHi ell : ℝ}
    (global : ContinuousPlatformCrossingPair edge
      kLo kHi xmLo xmHi xpLo xpHi)
    (tight : ContinuousPlatformCrossingPair edge
      localLo localHi localXmLo localXmHi localXpLo localXpHi)
    (hparam : ∀ k : Icc localLo localHi,
      (k : ℝ) ∈ Icc kLo kHi)
    (k : Icc localLo localHi)
    (hminus : global.xMinus ⟨k, hparam k⟩ = tight.xMinus k)
    (hplus : global.xPlus ⟨k, hparam k⟩ = tight.xPlus k)
    (hlocal : PlatformConstantEdgeCalibration k (highKPlatformEdge edge k)
      (tight.xMinus k) (tight.xPlus k)
      (-1 / platformExteriorWx k (highKPlatformEdge edge k)
        (tight.xMinus k))
      (1 / platformExteriorWx k (highKPlatformEdge edge k)
        (tight.xPlus k))
      (platformEffectiveConstant ell k (highKPlatformEdge edge k)
        (tight.xMinus k) (tight.xPlus k)
        (-1 / platformExteriorWx k (highKPlatformEdge edge k)
          (tight.xMinus k))
        (1 / platformExteriorWx k (highKPlatformEdge edge k)
          (tight.xPlus k)))) :
    PlatformConstantEdgeCalibration k (highKPlatformEdge edge k)
      (global.xMinus ⟨k, hparam k⟩) (global.xPlus ⟨k, hparam k⟩)
      (-1 / platformExteriorWx k (highKPlatformEdge edge k)
        (global.xMinus ⟨k, hparam k⟩))
      (1 / platformExteriorWx k (highKPlatformEdge edge k)
        (global.xPlus ⟨k, hparam k⟩))
      (platformEffectiveConstant ell k (highKPlatformEdge edge k)
        (global.xMinus ⟨k, hparam k⟩) (global.xPlus ⟨k, hparam k⟩)
        (-1 / platformExteriorWx k (highKPlatformEdge edge k)
          (global.xMinus ⟨k, hparam k⟩))
        (1 / platformExteriorWx k (highKPlatformEdge edge k)
          (global.xPlus ⟨k, hparam k⟩))) := by
  rw [hminus, hplus]
  exact hlocal
end HighKPlatformFormula
end
end Erdos1038
end
section
open scoped BigOperators Real
open Finset
namespace Erdos1038
noncomputable section
def residualBackgroundAt {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) (i : ι) : ℝ := by
  classical
  exact k * Real.log (C.location i) +
    ∑ j ∈ (Finset.univ.erase i),
      C.weight j * Real.log |C.location i - C.location j|
def residualRadius {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) (i : ι) : ℝ :=
  Real.exp (-(C.weight i)⁻¹ * residualBackgroundAt C k i)
def residualPairEnergy {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) : ℝ := by
  classical
  exact ∑ i, C.weight i *
    (∑ j ∈ (Finset.univ.erase i),
      C.weight j * Real.log |C.location i - C.location j|)
theorem residualRadius_pos {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) (i : ι) :
    0 < residualRadius C k i := by
  exact Real.exp_pos _
theorem log_residualRadius {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) (i : ι) :
    Real.log (residualRadius C k i) =
      -(C.weight i)⁻¹ * residualBackgroundAt C k i := by
  exact Real.log_exp _
theorem residualRadius_energy_identity {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) :
    ∑ i, (C.weight i) ^ 2 * Real.log (residualRadius C k i) =
      -k * (∑ i, C.weight i * Real.log (C.location i)) -
        residualPairEnergy C := by
  classical
  simp_rw [log_residualRadius]
  have hcancel (i : ι) :
      (C.weight i) ^ 2 * (-(C.weight i)⁻¹ * residualBackgroundAt C k i) =
        -C.weight i * residualBackgroundAt C k i := by
    field_simp [(C.weight_pos i).ne']
  simp_rw [hcancel]
  rw [residualPairEnergy]
  simp only [residualBackgroundAt]
  have hexpand (i : ι) :
      -C.weight i *
          (k * Real.log (C.location i) +
            ∑ j ∈ Finset.univ.erase i,
              C.weight j * Real.log |C.location i - C.location j|) =
        -k * (C.weight i * Real.log (C.location i)) -
          C.weight i *
            (∑ j ∈ Finset.univ.erase i,
              C.weight j * Real.log |C.location i - C.location j|) := by
    ring
  simp_rw [hexpand]
  rw [Finset.sum_sub_distrib]
  congr 1
  simp only [Finset.mul_sum]
end
end Erdos1038
end
section
open scoped Nat
open Finset Set
namespace Erdos1038
noncomputable section
theorem exp_three_eighths_gt_1489_div_1024 :
    (1489 / 1024 : ℝ) < Real.exp (3 / 8 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (x := (3 / 8 : ℝ)) (by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith
theorem twenty_nine_div_twenty_lt_1489_div_1024 :
    (29 / 20 : ℝ) < 1489 / 1024 := by
  norm_num
theorem twenty_nine_div_twenty_lt_exp_three_eighths :
    (29 / 20 : ℝ) < Real.exp (3 / 8 : ℝ) :=
  twenty_nine_div_twenty_lt_1489_div_1024.trans
    exp_three_eighths_gt_1489_div_1024
theorem exp_three_eighths_rational_chain :
    (29 / 20 : ℝ) < 1489 / 1024 ∧
      (1489 / 1024 : ℝ) < Real.exp (3 / 8 : ℝ) :=
  ⟨twenty_nine_div_twenty_lt_1489_div_1024,
    exp_three_eighths_gt_1489_div_1024⟩
theorem log_twenty_nine_div_twenty_lt_three_eighths :
    Real.log (29 / 20 : ℝ) < 3 / 8 := by
  exact (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 29 / 20)).2
    twenty_nine_div_twenty_lt_exp_three_eighths
theorem exp_neg_gt_taylor_three {z : ℝ} (hz : 0 < z) :
    1 - z + z ^ 2 / 2 - z ^ 3 / 6 < Real.exp (-z) := by
  let f : ℝ → ℝ := fun x => Real.exp ((-1 : ℝ) * x)
  have hf : ContDiff ℝ ⊤ f := by
    fun_prop
  have hwithin (m : ℕ) :
      iteratedDerivWithin m f (Set.Icc 0 z) 0 = iteratedDeriv m f 0 := by
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hz)
      (hf.contDiffAt.of_le le_top) (by exact ⟨le_rfl, hz.le⟩)
  have hiter (m : ℕ) (x : ℝ) :
      iteratedDeriv m f x = (-1 : ℝ) ^ m * Real.exp ((-1 : ℝ) * x) := by
    change iteratedDeriv m (fun s : ℝ => Real.exp ((-1 : ℝ) * s)) x = _
    rw [iteratedDeriv_exp_const_mul]
  have htaylor :
      taylorWithinEval f 3 (Set.Icc 0 z) 0 z =
        1 - z + z ^ 2 / 2 - z ^ 3 / 6 := by
    rw [taylor_within_apply]
    simp_rw [hwithin]
    simp_rw [hiter]
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  obtain ⟨c, hc, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv
      (f := f) (x₀ := 0) (x := z) (n := 3) (ne_of_lt hz)
        (hf.contDiffOn.of_le (by simp))
  have hderiv : iteratedDeriv 4 f c = Real.exp (-c) := by
    rw [hiter]
    norm_num
  have hrem_pos :
      0 < iteratedDeriv 4 f c * (z - 0) ^ 4 / (4 ! : ℕ) := by
    rw [hderiv]
    have hzpow : 0 < (z - 0) ^ 4 := by simpa using! pow_pos hz 4
    exact div_pos (mul_pos (Real.exp_pos _) hzpow) (by norm_num)
  rw [Set.uIcc_of_le hz.le, htaylor] at hrem
  have : 0 < f z - (1 - z + z ^ 2 / 2 - z ^ 3 / 6) := by
    rw [hrem]
    exact hrem_pos
  simpa [f] using! sub_pos.mp this
theorem exp_neg_87_div_392_gt_taylor_three :
    1 - (87 / 392 : ℝ) + (87 / 392 : ℝ) ^ 2 / 2 -
        (87 / 392 : ℝ) ^ 3 / 6 < Real.exp (-(87 / 392 : ℝ)) := by
  exact exp_neg_gt_taylor_three (by norm_num)
theorem eighty_seven_div_392_eq_29_div_49_mul_three_eighths :
    (87 / 392 : ℝ) = (29 / 49 : ℝ) * (3 / 8 : ℝ) := by
  norm_num
theorem endpoint_taylor_rational_identity :
    (49 / 20 : ℝ) *
          (1 - 87 / 392 + (87 / 392) ^ 2 / 2 - (87 / 392) ^ 3 / 6) -
        49 / 25 =
      522631 / 245862400 := by
  norm_num
theorem endpoint_taylor_exact_remainder_pos :
    (0 : ℝ) < 522631 / 245862400 := by
  norm_num
theorem endpoint_taylor_rational_margin :
    0 < (49 / 20 : ℝ) *
          (1 - 87 / 392 + (87 / 392) ^ 2 / 2 - (87 / 392) ^ 3 / 6) -
        49 / 25 := by
  rw [endpoint_taylor_rational_identity]
  exact endpoint_taylor_exact_remainder_pos
theorem endpoint_exp_margin_gt_exact_remainder :
    (522631 / 245862400 : ℝ) <
      (49 / 20 : ℝ) * Real.exp (-(87 / 392 : ℝ)) - 49 / 25 := by
  have h := mul_lt_mul_of_pos_left exp_neg_87_div_392_gt_taylor_three
    (by norm_num : (0 : ℝ) < 49 / 20)
  rw [← endpoint_taylor_rational_identity]
  linarith
theorem forty_nine_div_twenty_mul_exp_neg_z_gt_49_div_25 :
    (49 / 25 : ℝ) <
      (49 / 20 : ℝ) * Real.exp (-(87 / 392 : ℝ)) := by
  linarith [endpoint_taylor_exact_remainder_pos,
    endpoint_exp_margin_gt_exact_remainder]
theorem exp_neg_29_div_49_mul_log_ratio_gt_exp_neg_z :
    Real.exp (-(87 / 392 : ℝ)) <
      Real.exp (-(29 / 49 : ℝ) * Real.log (29 / 20 : ℝ)) := by
  apply Real.exp_strictMono
  rw [eighty_seven_div_392_eq_29_div_49_mul_three_eighths]
  nlinarith [log_twenty_nine_div_twenty_lt_three_eighths]
theorem lowK_endpoint_rpow_product_gt_49_div_25 :
    (49 / 25 : ℝ) <
      (49 / 20 : ℝ) * (29 / 20 : ℝ) ^ (-(29 / 49 : ℝ)) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 29 / 20)]
  have h := mul_lt_mul_of_pos_left
    exp_neg_29_div_49_mul_log_ratio_gt_exp_neg_z
    (by norm_num : (0 : ℝ) < 49 / 20)
  have hbase := forty_nine_div_twenty_mul_exp_neg_z_gt_49_div_25
  rw [mul_comm (Real.log (29 / 20 : ℝ)) (-(29 / 49 : ℝ))]
  exact hbase.trans h
theorem lowK_endpoint_deficit_lt_one_div_25 :
    2 - (49 / 20 : ℝ) * (29 / 20 : ℝ) ^ (-(29 / 49 : ℝ)) < 1 / 25 := by
  linarith [lowK_endpoint_rpow_product_gt_49_div_25]
theorem log_three_gt_263_div_240 :
    (263 / 240 : ℝ) < Real.log 3 := by
  have h := Real.sum_range_le_log_div
    (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith
theorem log_two_lt_1123_div_1620 :
    Real.log 2 < (1123 / 1620 : ℝ) := by
  have h := Real.log_div_le_sum_range_add
    (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h ⊢
  linarith
theorem log_three_sub_29_div_20_mul_log_two_gt_1469_div_16200 :
    (1469 / 16200 : ℝ) <
      Real.log 3 - (29 / 20 : ℝ) * Real.log 2 := by
  nlinarith [log_three_gt_263_div_240, log_two_lt_1123_div_1620]
theorem nine_div_hundred_lt_1469_div_16200 :
    (9 / 100 : ℝ) < 1469 / 16200 := by
  norm_num
theorem log_three_sub_29_div_20_mul_log_two_gt_nine_div_hundred :
    (9 / 100 : ℝ) <
      Real.log 3 - (29 / 20 : ℝ) * Real.log 2 :=
  nine_div_hundred_lt_1469_div_16200.trans
    log_three_sub_29_div_20_mul_log_two_gt_1469_div_16200
theorem exp_one_gt_eight_div_three :
    (8 / 3 : ℝ) < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
  linarith
end
end Erdos1038
end
section
namespace Erdos1038
noncomputable section
theorem mul_log_div_le_div_exp_one {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    t * Real.log (a / t) ≤ a / Real.exp 1 := by
  let y : ℝ := a / (t * Real.exp 1)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hy : 0 < y := by
    dsimp [y]
    positivity
  have hlogy := Real.log_le_sub_one_of_pos hy
  have hfactor : a / t = y * Real.exp 1 := by
    dsimp [y]
    field_simp [ht.ne', he.ne']
  have hlogfactor : Real.log (a / t) = Real.log y + 1 := by
    rw [hfactor, Real.log_mul hy.ne' he.ne', Real.log_exp]
  have hmain : Real.log (a / t) ≤ a / (t * Real.exp 1) := by
    rw [hlogfactor]
    dsimp [y] at hlogy
    linarith
  calc
    t * Real.log (a / t) ≤ t * (a / (t * Real.exp 1)) :=
      mul_le_mul_of_nonneg_left hmain ht.le
    _ = a / Real.exp 1 := by field_simp [ht.ne', he.ne']
theorem entropy_term_lt_nine_div_hundred {ε t : ℝ}
    (hε : 0 < ε) (hεmax : ε < 1 / 25) (ht : 0 < t) :
    t * Real.log (6 * ε / t) < 9 / 100 := by
  have ha : 0 < 6 * ε := mul_pos (by norm_num) hε
  have hentropy := mul_log_div_le_div_exp_one ha ht
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have heLower := exp_one_gt_eight_div_three
  have hratio : (6 * ε) / Real.exp 1 < 9 / 100 := by
    rw [div_lt_iff₀ he]
    have hmul : (9 / 100 : ℝ) * (8 / 3) <
        (9 / 100 : ℝ) * Real.exp 1 :=
      mul_lt_mul_of_pos_left heLower (by norm_num)
    norm_num at hmul ⊢
    linarith
  exact hentropy.trans_lt hratio
theorem lowK_log_margin {k : ℝ} (hk : k ≤ 29 / 20) :
    9 / 100 < Real.log 3 - k * Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul : k * Real.log 2 ≤ (29 / 20 : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right hk hlog2.le
  linarith [log_three_sub_29_div_20_mul_log_two_gt_nine_div_hundred]
theorem lowK_calibration_positive {k ε t : ℝ}
    (hk : k ≤ 29 / 20) (hε : 0 < ε) (hεmax : ε < 1 / 25)
    (ht : 0 ≤ t) :
    0 < Real.log 3 - k * Real.log 2 - t * Real.log (6 * ε / t) := by
  rcases ht.eq_or_lt with rfl | htpos
  · linarith [lowK_log_margin hk]
  · have hent := entropy_term_lt_nine_div_hundred hε hεmax htpos
    linarith [lowK_log_margin hk]
theorem radius_sum_gt_one_third_of_calibration
    {k ε t S : ℝ} (hQ : 0 < 1 - t) (hS : 0 < S)
    (hk : k ≤ 29 / 20) (hε : 0 < ε) (hεmax : ε < 1 / 25)
    (ht : 0 ≤ t)
    (hcal : Real.log 3 - k * Real.log 2 -
        t * Real.log (6 * ε / t) ≤ (1 - t) * Real.log (3 * S)) :
    1 / 3 < S := by
  have hpositive := lowK_calibration_positive hk hε hεmax ht
  have hlog : 0 < Real.log (3 * S) := by
    nlinarith
  have hone : 1 < 3 * S :=
    (Real.log_pos_iff (mul_nonneg (by norm_num) hS.le)).mp hlog
  linarith
theorem sqrt_two_add_twice_gt_two {S : ℝ} (hS : 1 / 3 < S) :
    2 < Real.sqrt 2 + 2 * S := by
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hsquare : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrtLower : (4 / 3 : ℝ) < Real.sqrt 2 := by
    nlinarith
  linarith
end
end Erdos1038
end
section
open scoped BigOperators Real
open Finset Set
namespace Erdos1038
noncomputable section
def residualMeanDeficit {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) : ℝ :=
  ∑ i, C.weight i * (2 - C.location i)
def residualQuadraticMass {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) : ℝ :=
  ∑ i, (C.weight i) ^ 2
def residualOffDiagonalMass {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) : ℝ :=
  1 - residualQuadraticMass C
def offDiagonalPairs (ι : Type*) [Fintype ι] : Finset (ι × ι) := by
  classical
  exact Finset.univ.filter fun p ↦ p.1 ≠ p.2
def residualPairSum {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (φ : ι → ι → ℝ) : ℝ :=
  ∑ p ∈ offDiagonalPairs ι,
    C.weight p.1 * C.weight p.2 * φ p.1 p.2
def residualPairDistance {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) : ℝ :=
  residualPairSum C (fun i j ↦ |C.location i - C.location j|)
def residualRadiusSum {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) : ℝ :=
  ∑ i, residualRadius C k i
def IsResidualSeparationPoint {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k b : ℝ) : Prop :=
  0 < b ∧ (∀ i, b < C.location i) ∧ 0 ≤ residualPotential C k b
lemma residual_index_univ_nonempty {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) : (Finset.univ : Finset ι).Nonempty := by
  classical
  apply Finset.nonempty_iff_ne_empty.mpr
  intro hempty
  have hzero : (∑ i, C.weight i) = 0 := by rw [hempty]; simp
  linarith [C.sum_weight]
lemma weight_le_one {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (i : ι) : C.weight i ≤ 1 := by
  rw [← C.sum_weight]
  exact Finset.single_le_sum (fun j _ ↦ (C.weight_pos j).le) (Finset.mem_univ i)
lemma residualMeanDeficit_nonneg {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) : 0 ≤ residualMeanDeficit C := by
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (C.weight_pos i).le (by linarith [(C.location_mem i).2])
lemma residualQuadraticMass_pos {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) : 0 < residualQuadraticMass C := by
  classical
  apply Finset.sum_pos
  · intro i hi
    exact pow_pos (C.weight_pos i) 2
  · exact residual_index_univ_nonempty C
lemma residualOffDiagonalMass_lt_one {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) : residualOffDiagonalMass C < 1 := by
  rw [residualOffDiagonalMass]
  linarith [residualQuadraticMass_pos C]
lemma sum_weight_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ResidualConfiguration ι) (i : ι) :
    ∑ j ∈ Finset.univ.erase i, C.weight j = 1 - C.weight i := by
  classical
  have h : (∑ j ∈ Finset.univ.erase i, C.weight j) + C.weight i = 1 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), C.sum_weight]
  linarith
lemma sum_offDiagonalPairs_weight {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) :
    ∑ p ∈ offDiagonalPairs ι, C.weight p.1 * C.weight p.2 =
      residualOffDiagonalMass C := by
  classical
  rw [offDiagonalPairs]
  simp only [Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  have hrewrite (i : ι) :
      ∑ j, (if i ≠ j then C.weight i * C.weight j else 0) =
        C.weight i * (1 - C.weight i) := by
    have hfilter :
        Finset.univ.filter (fun j : ι ↦ i ≠ j) = Finset.univ.erase i := by
      ext j
      simp [ne_comm]
    calc
      ∑ j, (if i ≠ j then C.weight i * C.weight j else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : ι ↦ i ≠ j),
            C.weight i * C.weight j := by
        exact (Finset.sum_filter (s := Finset.univ)
          (fun j : ι ↦ i ≠ j) (fun j ↦ C.weight i * C.weight j)).symm
      _ = ∑ j ∈ Finset.univ.erase i, C.weight i * C.weight j := by rw [hfilter]
      _ = C.weight i * (1 - C.weight i) := by
        rw [← Finset.mul_sum, sum_weight_erase]
  simp_rw [hrewrite]
  rw [residualOffDiagonalMass, residualQuadraticMass]
  have hexpand (i : ι) :
      C.weight i * (1 - C.weight i) = C.weight i - (C.weight i) ^ 2 := by
    ring
  simp_rw [hexpand]
  rw [Finset.sum_sub_distrib]
  rw [C.sum_weight]
lemma residualOffDiagonalMass_nonneg {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) : 0 ≤ residualOffDiagonalMass C := by
  rw [← sum_offDiagonalPairs_weight]
  exact Finset.sum_nonneg fun p hp ↦
    mul_nonneg (C.weight_pos p.1).le (C.weight_pos p.2).le
lemma residualPairSum_one {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) :
    residualPairSum C (fun _ _ ↦ 1) = residualOffDiagonalMass C := by
  simpa [residualPairSum] using! sum_offDiagonalPairs_weight C
lemma residualPairEnergy_eq_pairSum {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) :
    residualPairEnergy C =
      residualPairSum C (fun i j ↦
        Real.log |C.location i - C.location j|) := by
  classical
  rw [residualPairEnergy, residualPairSum, offDiagonalPairs]
  simp only [Finset.sum_filter]
  rw [Fintype.sum_prod_type]
  have hrewrite (i : ι) :
      ∑ j, (if i ≠ j then
          C.weight i * C.weight j *
            Real.log |C.location i - C.location j| else 0) =
        C.weight i *
          (∑ j ∈ Finset.univ.erase i,
            C.weight j * Real.log |C.location i - C.location j|) := by
    have hfilter :
        Finset.univ.filter (fun j : ι ↦ i ≠ j) = Finset.univ.erase i := by
      ext j
      simp [ne_comm]
    calc
      ∑ j, (if i ≠ j then
          C.weight i * C.weight j *
            Real.log |C.location i - C.location j| else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : ι ↦ i ≠ j),
            C.weight i * C.weight j *
              Real.log |C.location i - C.location j| := by
        exact (Finset.sum_filter (s := Finset.univ)
          (fun j : ι ↦ i ≠ j)
          (fun j ↦ C.weight i * C.weight j *
            Real.log |C.location i - C.location j|)).symm
      _ = ∑ j ∈ Finset.univ.erase i,
          C.weight i * (C.weight j *
            Real.log |C.location i - C.location j|) := by
        rw [hfilter]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = _ := by rw [Finset.mul_sum]
  simp_rw [hrewrite]
lemma abs_location_sub_le_deficits {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (i j : ι) :
    |C.location i - C.location j| ≤
      (2 - C.location i) + (2 - C.location j) := by
  have hi : 0 ≤ 2 - C.location i := by linarith [(C.location_mem i).2]
  have hj : 0 ≤ 2 - C.location j := by linarith [(C.location_mem j).2]
  calc
    |C.location i - C.location j| =
        |(2 - C.location j) - (2 - C.location i)| := by
          congr 1
          ring
    _ ≤ |2 - C.location j| + |2 - C.location i| := abs_sub _ _
    _ = (2 - C.location i) + (2 - C.location j) := by
      rw [abs_of_nonneg hi, abs_of_nonneg hj]
      ring
lemma residualPairDistance_le_twice_meanDeficit
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι) :
    residualPairDistance C ≤ 2 * residualMeanDeficit C := by
  classical
  let g : ι × ι → ℝ := fun p ↦
    C.weight p.1 * C.weight p.2 *
      ((2 - C.location p.1) + (2 - C.location p.2))
  calc
    residualPairDistance C ≤ ∑ p ∈ offDiagonalPairs ι, g p := by
      apply Finset.sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left
        (abs_location_sub_le_deficits C p.1 p.2)
        (mul_nonneg (C.weight_pos p.1).le (C.weight_pos p.2).le)
    _ ≤ ∑ p, g p := by
      rw [offDiagonalPairs]
      simp only [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro p hp
      split_ifs
      · exact le_rfl
      · dsimp [g]
        exact mul_nonneg
          (mul_nonneg (C.weight_pos p.1).le (C.weight_pos p.2).le)
          (add_nonneg (by linarith [(C.location_mem p.1).2])
            (by linarith [(C.location_mem p.2).2]))
    _ = 2 * residualMeanDeficit C := by
      rw [Fintype.sum_prod_type]
      dsimp only [g]
      simp_rw [mul_add]
      simp_rw [Finset.sum_add_distrib]
      have hleft :
          ∑ i, ∑ j,
              C.weight i * C.weight j * (2 - C.location i) =
            residualMeanDeficit C := by
        calc
          ∑ i, ∑ j,
              C.weight i * C.weight j * (2 - C.location i) =
              ∑ i, (C.weight i * (2 - C.location i)) *
                (∑ j, C.weight j) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            ring
          _ = residualMeanDeficit C := by
            simp_rw [C.sum_weight, mul_one]
            rfl
      have hright :
          ∑ i, ∑ j,
              C.weight i * C.weight j * (2 - C.location j) =
            residualMeanDeficit C := by
        calc
          ∑ i, ∑ j,
              C.weight i * C.weight j * (2 - C.location j) =
              ∑ i, C.weight i * residualMeanDeficit C := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [residualMeanDeficit, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            ring
          _ = residualMeanDeficit C := by
            rw [← Finset.sum_mul, C.sum_weight, one_mul]
      rw [hleft, hright]
      ring
lemma normalized_offDiagonal_weight_sum
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    (ht : residualOffDiagonalMass C ≠ 0) :
    ∑ p ∈ offDiagonalPairs ι,
        (C.weight p.1 * C.weight p.2 / residualOffDiagonalMass C) = 1 := by
  rw [← Finset.sum_div, sum_offDiagonalPairs_weight]
  exact div_self ht
lemma normalized_pairDistance_sum
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι) :
    ∑ p ∈ offDiagonalPairs ι,
        (C.weight p.1 * C.weight p.2 / residualOffDiagonalMass C) *
          |C.location p.1 - C.location p.2| =
      residualPairDistance C / residualOffDiagonalMass C := by
  rw [residualPairDistance, residualPairSum]
  simp_rw [div_mul_eq_mul_div]
  rw [Finset.sum_div]
lemma normalized_pairEnergy_sum
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι) :
    ∑ p ∈ offDiagonalPairs ι,
        (C.weight p.1 * C.weight p.2 / residualOffDiagonalMass C) *
          Real.log |C.location p.1 - C.location p.2| =
      residualPairEnergy C / residualOffDiagonalMass C := by
  rw [residualPairEnergy_eq_pairSum, residualPairSum]
  simp_rw [div_mul_eq_mul_div]
  rw [Finset.sum_div]
theorem residualPairEnergy_le_entropy
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    (hlocation : Function.Injective C.location)
    (ht : 0 < residualOffDiagonalMass C)
    (hε : 0 < residualMeanDeficit C) :
    residualPairEnergy C ≤
      residualOffDiagonalMass C *
        Real.log (2 * residualMeanDeficit C /
          residualOffDiagonalMass C) := by
  classical
  have hpair_ne {p : ι × ι} (hp : p ∈ offDiagonalPairs ι) : p.1 ≠ p.2 := by
    simpa [offDiagonalPairs] using! hp
  have hdistance_pos {p : ι × ι} (hp : p ∈ offDiagonalPairs ι) :
      0 < |C.location p.1 - C.location p.2| := by
    apply abs_pos.mpr
    exact sub_ne_zero.mpr (hlocation.ne (hpair_ne hp))
  have hweight_nonneg {p : ι × ι} (hp : p ∈ offDiagonalPairs ι) :
      0 ≤ C.weight p.1 * C.weight p.2 / residualOffDiagonalMass C := by
    exact div_nonneg
      (mul_nonneg (C.weight_pos p.1).le (C.weight_pos p.2).le) ht.le
  have hweight_sum :
      ∑ p ∈ offDiagonalPairs ι,
          C.weight p.1 * C.weight p.2 / residualOffDiagonalMass C = 1 :=
    normalized_offDiagonal_weight_sum C ht.ne'
  have hjensen :
      (∑ p ∈ offDiagonalPairs ι,
          (C.weight p.1 * C.weight p.2 / residualOffDiagonalMass C) *
            Real.log |C.location p.1 - C.location p.2|) ≤
        Real.log
          (∑ p ∈ offDiagonalPairs ι,
            (C.weight p.1 * C.weight p.2 / residualOffDiagonalMass C) *
              |C.location p.1 - C.location p.2|) := by
    simpa only [smul_eq_mul, Function.comp_apply] using!
      (strictConcaveOn_log_Ioi.concaveOn).le_map_sum
        (t := offDiagonalPairs ι)
        (w := fun p : ι × ι ↦
          C.weight p.1 * C.weight p.2 / residualOffDiagonalMass C)
        (p := fun p : ι × ι ↦ |C.location p.1 - C.location p.2|)
        (fun p hp ↦ hweight_nonneg hp) hweight_sum
        (fun p hp ↦ hdistance_pos hp)
  have hnormalized_pos :
      0 < ∑ p ∈ offDiagonalPairs ι,
          (C.weight p.1 * C.weight p.2 / residualOffDiagonalMass C) *
            |C.location p.1 - C.location p.2| := by
    have hnonempty : (offDiagonalPairs ι).Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro hempty
      rw [hempty] at hweight_sum
      simp at hweight_sum
    exact Finset.sum_pos
      (fun p hp ↦ mul_pos
        (div_pos (mul_pos (C.weight_pos p.1) (C.weight_pos p.2)) ht)
        (hdistance_pos hp)) hnonempty
  have hnormalized_le :
      (∑ p ∈ offDiagonalPairs ι,
          (C.weight p.1 * C.weight p.2 / residualOffDiagonalMass C) *
            |C.location p.1 - C.location p.2|) ≤
        2 * residualMeanDeficit C / residualOffDiagonalMass C := by
    rw [normalized_pairDistance_sum]
    exact (div_le_div_iff_of_pos_right ht).2
      (residualPairDistance_le_twice_meanDeficit C)
  have hupper_pos :
      0 < 2 * residualMeanDeficit C / residualOffDiagonalMass C := by
    positivity
  have hlog_le :
      Real.log
          (∑ p ∈ offDiagonalPairs ι,
            (C.weight p.1 * C.weight p.2 / residualOffDiagonalMass C) *
              |C.location p.1 - C.location p.2|) ≤
        Real.log (2 * residualMeanDeficit C /
          residualOffDiagonalMass C) :=
    Real.strictMonoOn_log.monotoneOn hnormalized_pos hupper_pos hnormalized_le
  rw [normalized_pairEnergy_sum, normalized_pairDistance_sum] at hjensen
  rw [normalized_pairDistance_sum] at hlog_le
  have hquotient :
      residualPairEnergy C / residualOffDiagonalMass C ≤
        Real.log (2 * residualMeanDeficit C /
          residualOffDiagonalMass C) := by
    exact hjensen.trans hlog_le
  have := (div_le_iff₀ ht).1 hquotient
  simpa [mul_comm] using! this
lemma offDiagonalPairs_eq_empty_of_mass_eq_zero
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    (ht : residualOffDiagonalMass C = 0) :
    offDiagonalPairs ι = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  have hsum :
      ∑ p ∈ offDiagonalPairs ι, C.weight p.1 * C.weight p.2 = 0 := by
    rw [sum_offDiagonalPairs_weight, ht]
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun p hp ↦ mul_nonneg (C.weight_pos p.1).le
      (C.weight_pos p.2).le)).1 hsum
  have hpzero := hall p hp
  have hppos := mul_pos (C.weight_pos p.1) (C.weight_pos p.2)
  linarith
lemma residualPairEnergy_eq_zero_of_offDiagonalMass_eq_zero
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    (ht : residualOffDiagonalMass C = 0) :
    residualPairEnergy C = 0 := by
  rw [residualPairEnergy_eq_pairSum, residualPairSum,
    offDiagonalPairs_eq_empty_of_mass_eq_zero C ht]
  simp
theorem residualPairEnergy_le_entropy_continuous
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    (hlocation : Function.Injective C.location)
    (hε : 0 < residualMeanDeficit C) :
    residualPairEnergy C ≤
      residualOffDiagonalMass C *
        Real.log (2 * residualMeanDeficit C /
          residualOffDiagonalMass C) := by
  rcases (residualOffDiagonalMass_nonneg C).eq_or_lt with ht | ht
  · rw [← ht, residualPairEnergy_eq_zero_of_offDiagonalMass_eq_zero C ht.symm]
    simp
  · exact residualPairEnergy_le_entropy C hlocation ht hε
lemma residual_weighted_log_location_le_log_two
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι) :
    ∑ i, C.weight i * Real.log (C.location i) ≤ Real.log 2 := by
  calc
    ∑ i, C.weight i * Real.log (C.location i) ≤
        ∑ i, C.weight i * Real.log 2 := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (C.weight_pos i).le
      exact Real.strictMonoOn_log.monotoneOn
        (by linarith [(C.location_mem i).1] : 0 < C.location i)
        (by norm_num) (C.location_mem i).2
    _ = Real.log 2 := by rw [← Finset.sum_mul, C.sum_weight, one_mul]
theorem residual_weighted_log_radius_lower
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k : ℝ} (hk : 0 ≤ k) (hlocation : Function.Injective C.location)
    (hε : 0 < residualMeanDeficit C) :
    -k * Real.log 2 -
        residualOffDiagonalMass C *
          Real.log (2 * residualMeanDeficit C /
            residualOffDiagonalMass C) ≤
      ∑ i, (C.weight i) ^ 2 * Real.log (residualRadius C k i) := by
  rw [residualRadius_energy_identity]
  have hlocationLog := residual_weighted_log_location_le_log_two C
  have hmul :
      k * (∑ i, C.weight i * Real.log (C.location i)) ≤
        k * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlocationLog hk
  have henergy := residualPairEnergy_le_entropy_continuous
    C hlocation hε
  linarith
lemma normalized_quadratic_weight_sum
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι) :
    ∑ i, (C.weight i) ^ 2 / residualQuadraticMass C = 1 := by
  rw [← Finset.sum_div, residualQuadraticMass]
  exact div_self (residualQuadraticMass_pos C).ne'
lemma normalized_weighted_radius_le_radiusSum
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι) (k : ℝ) :
    (∑ i, ((C.weight i) ^ 2 / residualQuadraticMass C) *
        residualRadius C k i) ≤ residualRadiusSum C k := by
  apply Finset.sum_le_sum
  intro i hi
  have hwile : (C.weight i) ^ 2 / residualQuadraticMass C ≤ 1 := by
    rw [← normalized_quadratic_weight_sum C]
    exact Finset.single_le_sum
      (s := (Finset.univ : Finset ι))
      (f := fun j ↦ (C.weight j) ^ 2 / residualQuadraticMass C)
      (fun j hj ↦ div_nonneg (sq_nonneg _)
        (residualQuadraticMass_pos C).le) (Finset.mem_univ i)
  have hr := residualRadius_pos C k i
  nlinarith [mul_nonneg (sub_nonneg.mpr hwile) hr.le]
lemma normalized_weighted_radius_pos
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι) (k : ℝ) :
    0 < ∑ i, ((C.weight i) ^ 2 / residualQuadraticMass C) *
        residualRadius C k i := by
  apply Finset.sum_pos
  · intro i hi
    exact mul_pos (div_pos (sq_pos_of_pos (C.weight_pos i))
      (residualQuadraticMass_pos C)) (residualRadius_pos C k i)
  · exact residual_index_univ_nonempty C
lemma residualRadiusSum_pos
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι) (k : ℝ) :
    0 < residualRadiusSum C k := by
  apply Finset.sum_pos
  · intro i hi
    exact residualRadius_pos C k i
  · exact residual_index_univ_nonempty C
theorem normalized_weighted_log_radius_le_log_sum
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι) (k : ℝ) :
    (∑ i, ((C.weight i) ^ 2 / residualQuadraticMass C) *
        Real.log (residualRadius C k i)) ≤
      Real.log (residualRadiusSum C k) := by
  have hjensen :
      (∑ i, ((C.weight i) ^ 2 / residualQuadraticMass C) *
          Real.log (residualRadius C k i)) ≤
        Real.log
          (∑ i, ((C.weight i) ^ 2 / residualQuadraticMass C) *
            residualRadius C k i) := by
    simpa only [smul_eq_mul, Function.comp_apply] using!
      (strictConcaveOn_log_Ioi.concaveOn).le_map_sum
        (t := (Finset.univ : Finset ι))
        (w := fun i ↦ (C.weight i) ^ 2 / residualQuadraticMass C)
        (p := fun i ↦ residualRadius C k i)
        (fun i hi ↦ div_nonneg (sq_nonneg _)
          (residualQuadraticMass_pos C).le)
        (normalized_quadratic_weight_sum C)
        (fun i hi ↦ residualRadius_pos C k i)
  have hlogmono :
      Real.log
          (∑ i, ((C.weight i) ^ 2 / residualQuadraticMass C) *
            residualRadius C k i) ≤
        Real.log (residualRadiusSum C k) :=
    Real.strictMonoOn_log.monotoneOn
      (normalized_weighted_radius_pos C k)
      (residualRadiusSum_pos C k)
      (normalized_weighted_radius_le_radiusSum C k)
  exact hjensen.trans hlogmono
lemma normalized_weighted_log_radius_eq_div
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι) (k : ℝ) :
    (∑ i, ((C.weight i) ^ 2 / residualQuadraticMass C) *
        Real.log (residualRadius C k i)) =
      (∑ i, (C.weight i) ^ 2 * Real.log (residualRadius C k i)) /
        residualQuadraticMass C := by
  simp_rw [div_mul_eq_mul_div]
  rw [Finset.sum_div]
lemma residualQuadraticMass_eq_one_sub_offDiagonalMass
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι) :
    residualQuadraticMass C = 1 - residualOffDiagonalMass C := by
  rw [residualOffDiagonalMass]
  ring
theorem residual_radius_log_calibration_base
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k : ℝ} (hk : 0 ≤ k) (hlocation : Function.Injective C.location)
    (hε : 0 < residualMeanDeficit C) :
    -k * Real.log 2 -
        residualOffDiagonalMass C *
          Real.log (2 * residualMeanDeficit C /
            residualOffDiagonalMass C) ≤
      (1 - residualOffDiagonalMass C) *
        Real.log (residualRadiusSum C k) := by
  have hlower := residual_weighted_log_radius_lower C hk hlocation hε
  have hupper := normalized_weighted_log_radius_le_log_sum C k
  rw [normalized_weighted_log_radius_eq_div] at hupper
  have hQ := residualQuadraticMass_pos C
  have hscaled := (div_le_iff₀ hQ).1 hupper
  rw [residualQuadraticMass_eq_one_sub_offDiagonalMass] at hscaled
  exact hlower.trans (by simpa [mul_comm] using! hscaled)
theorem residual_radius_log_calibration
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k : ℝ} (hk : 0 ≤ k) (hlocation : Function.Injective C.location)
    (hε : 0 < residualMeanDeficit C) :
    Real.log 3 - k * Real.log 2 -
        residualOffDiagonalMass C *
          Real.log (6 * residualMeanDeficit C /
            residualOffDiagonalMass C) ≤
      (1 - residualOffDiagonalMass C) *
        Real.log (3 * residualRadiusSum C k) := by
  have hbase := residual_radius_log_calibration_base C hk hlocation hε
  have hS := residualRadiusSum_pos C k
  have hlogS : Real.log (3 * residualRadiusSum C k) =
      Real.log 3 + Real.log (residualRadiusSum C k) := by
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hS.ne']
  rcases (residualOffDiagonalMass_nonneg C).eq_or_lt with ht | ht
  · have ht' : residualOffDiagonalMass C = 0 := ht.symm
    rw [ht'] at hbase ⊢
    simp only [zero_mul, div_zero, Real.log_zero, sub_zero, one_mul]
    rw [hlogS]
    linarith
  · have hratio : 0 < 2 * residualMeanDeficit C /
        residualOffDiagonalMass C := by positivity
    have hsix :
        Real.log (6 * residualMeanDeficit C /
            residualOffDiagonalMass C) =
          Real.log 3 +
            Real.log (2 * residualMeanDeficit C /
              residualOffDiagonalMass C) := by
      have heq : 6 * residualMeanDeficit C /
            residualOffDiagonalMass C =
          3 * (2 * residualMeanDeficit C /
            residualOffDiagonalMass C) := by ring
      rw [heq, Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hratio.ne']
    rw [hsix, hlogS]
    nlinarith
theorem residualRadiusSum_gt_one_third
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ 29 / 20)
    (hlocation : Function.Injective C.location)
    (hε : 0 < residualMeanDeficit C)
    (hεmax : residualMeanDeficit C < 1 / 25) :
    1 / 3 < residualRadiusSum C k := by
  apply radius_sum_gt_one_third_of_calibration
    (k := k) (ε := residualMeanDeficit C)
    (t := residualOffDiagonalMass C)
  · rw [← residualQuadraticMass_eq_one_sub_offDiagonalMass]
    exact residualQuadraticMass_pos C
  · exact residualRadiusSum_pos C k
  · exact hk
  · exact hε
  · exact hεmax
  · exact residualOffDiagonalMass_nonneg C
  · exact residual_radius_log_calibration C hk0 hlocation hε
theorem two_lt_sqrt_two_add_twice_residualRadiusSum
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ 29 / 20)
    (hlocation : Function.Injective C.location)
    (hε : 0 < residualMeanDeficit C)
    (hεmax : residualMeanDeficit C < 1 / 25) :
    2 < Real.sqrt 2 + 2 * residualRadiusSum C k :=
  sqrt_two_add_twice_gt_two
    (residualRadiusSum_gt_one_third C hk0 hk hlocation hε hεmax)
lemma weighted_residual_distance_eq
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι) (b : ℝ) :
    ∑ i, C.weight i * (C.location i - b) =
      2 - residualMeanDeficit C - b := by
  rw [residualMeanDeficit]
  have hexpand (i : ι) :
      C.weight i * (C.location i - b) =
        2 * C.weight i - C.weight i * (2 - C.location i) -
          b * C.weight i := by ring
  simp_rw [hexpand]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, C.sum_weight]
  ring
lemma residual_log_jensen_at_separation
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {b : ℝ} (hb : ∀ i, b < C.location i) :
    (∑ i, C.weight i * Real.log (C.location i - b)) ≤
      Real.log (2 - residualMeanDeficit C - b) := by
  have hjensen :
      (∑ i, C.weight i * Real.log (C.location i - b)) ≤
        Real.log (∑ i, C.weight i * (C.location i - b)) := by
    simpa only [smul_eq_mul, Function.comp_apply] using!
      (strictConcaveOn_log_Ioi.concaveOn).le_map_sum
        (t := (Finset.univ : Finset ι))
        (w := C.weight)
        (p := fun i ↦ C.location i - b)
        (fun i hi ↦ (C.weight_pos i).le)
        C.sum_weight
        (fun i hi ↦ sub_pos.mpr (hb i))
  rw [weighted_residual_distance_eq] at hjensen
  exact hjensen
lemma residualPotential_at_separation
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k b : ℝ} (hb0 : 0 < b) (hb : ∀ i, b < C.location i) :
    residualPotential C k b =
      k * Real.log b +
        ∑ i, C.weight i * Real.log (C.location i - b) := by
  rw [residualPotential, abs_of_pos hb0]
  apply congrArg (fun z ↦ k * Real.log b + z)
  apply Finset.sum_congr rfl
  intro i hi
  rw [abs_of_neg (by linarith [hb i])]
  congr 2
  ring
lemma separationPoint_log_bound
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k b : ℝ} (hsep : IsResidualSeparationPoint C k b) :
    0 ≤ k * Real.log b +
      Real.log (2 - residualMeanDeficit C - b) := by
  rcases hsep with ⟨hb0, hb, hpotential⟩
  rw [residualPotential_at_separation C hb0 hb] at hpotential
  have hjensen := residual_log_jensen_at_separation C hb
  linarith
lemma weighted_residual_distance_pos
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {b : ℝ} (hb : ∀ i, b < C.location i) :
    0 < 2 - residualMeanDeficit C - b := by
  rw [← weighted_residual_distance_eq]
  apply Finset.sum_pos
  · intro i hi
    exact mul_pos (C.weight_pos i) (sub_pos.mpr (hb i))
  · exact residual_index_univ_nonempty C
theorem one_le_separationPoint
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k b : ℝ} (hk : 1 ≤ k)
    (hsep : IsResidualSeparationPoint C k b) : 1 ≤ b := by
  rcases hsep with ⟨hb0, hb, hpotential⟩
  have hlogbound := separationPoint_log_bound C ⟨hb0, hb, hpotential⟩
  have hε0 := residualMeanDeficit_nonneg C
  have havgpos := weighted_residual_distance_pos C hb
  have htwob : 0 < 2 - b := by linarith
  apply le_of_not_gt
  intro hb1
  have hlogb : Real.log b < 0 := Real.log_neg hb0 hb1
  have hklog : k * Real.log b ≤ Real.log b := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr hk) hlogb.le]
  have hlogmono :
      Real.log (2 - residualMeanDeficit C - b) ≤ Real.log (2 - b) :=
    Real.log_le_log havgpos
      (sub_le_sub_right (sub_le_self 2 hε0) b)
  have hprodpos : 0 < b * (2 - b) := mul_pos hb0 htwob
  have hprodlt : b * (2 - b) < 1 := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hb1)]
  have hlogprod : Real.log (b * (2 - b)) < 0 :=
    Real.log_neg hprodpos hprodlt
  have hadd : Real.log b + Real.log (2 - b) =
      Real.log (b * (2 - b)) := by
    rw [Real.log_mul hb0.ne' htwob.ne']
  linarith
theorem meanDeficit_le_endpoint_expression
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k b : ℝ} (hsep : IsResidualSeparationPoint C k b) :
    residualMeanDeficit C ≤ 2 - b - b ^ (-k) := by
  rcases hsep with ⟨hb0, hb, hpotential⟩
  have hlogbound := separationPoint_log_bound C ⟨hb0, hb, hpotential⟩
  have havgpos := weighted_residual_distance_pos C hb
  have hexp :
      Real.exp (-k * Real.log b) ≤
        Real.exp (Real.log (2 - residualMeanDeficit C - b)) := by
    apply Real.exp_le_exp.mpr
    linarith
  rw [Real.exp_log havgpos] at hexp
  have hrpow : Real.exp (-k * Real.log b) = b ^ (-k) := by
    rw [Real.rpow_def_of_pos hb0]
    congr 1
    ring
  rw [hrpow] at hexp
  linarith
theorem endpoint_rpow_minimum {K b : ℝ} (hK : 0 < K) (hb : 0 < b) :
    (K + 1) * K ^ (-K / (K + 1)) ≤ b + b ^ (-K) := by
  have hK1 : 0 < K + 1 := by linarith
  let w₁ : ℝ := K / (K + 1)
  let w₂ : ℝ := 1 / (K + 1)
  let p₁ : ℝ := (K + 1) / K * b
  let p₂ : ℝ := (K + 1) * b ^ (-K)
  have hw₁ : 0 ≤ w₁ := by dsimp [w₁]; positivity
  have hw₂ : 0 ≤ w₂ := by dsimp [w₂]; positivity
  have hp₁ : 0 < p₁ := by dsimp [p₁]; positivity
  have hp₂ : 0 < p₂ := by dsimp [p₂]; positivity
  have hw : w₁ + w₂ = 1 := by
    dsimp [w₁, w₂]
    field_simp [hK1.ne']
  have hamgm : p₁ ^ w₁ * p₂ ^ w₂ ≤ w₁ * p₁ + w₂ * p₂ :=
    Real.geom_mean_le_arith_mean2_weighted
      hw₁ hw₂ hp₁.le hp₂.le hw
  have harith : w₁ * p₁ + w₂ * p₂ = b + b ^ (-K) := by
    dsimp [w₁, w₂, p₁, p₂]
    field_simp [hK.ne', hK1.ne']
  have hgeom :
      p₁ ^ w₁ * p₂ ^ w₂ =
        (K + 1) * K ^ (-K / (K + 1)) := by
    apply Real.log_injOn_pos
    · exact mul_pos (Real.rpow_pos_of_pos hp₁ _) (Real.rpow_pos_of_pos hp₂ _)
    · exact mul_pos hK1 (Real.rpow_pos_of_pos hK _)
    rw [Real.log_mul (Real.rpow_pos_of_pos hp₁ _).ne'
        (Real.rpow_pos_of_pos hp₂ _).ne',
      Real.log_rpow hp₁, Real.log_rpow hp₂,
      Real.log_mul hK1.ne' (Real.rpow_pos_of_pos hK _).ne',
      Real.log_rpow hK]
    have hp₁log : Real.log p₁ =
        Real.log (K + 1) - Real.log K + Real.log b := by
      dsimp [p₁]
      rw [Real.log_mul (div_pos hK1 hK).ne' hb.ne',
        Real.log_div hK1.ne' hK.ne']
    have hp₂log : Real.log p₂ =
        Real.log (K + 1) + (-K) * Real.log b := by
      dsimp [p₂]
      rw [Real.log_mul hK1.ne' (Real.rpow_pos_of_pos hb _).ne',
        Real.log_rpow hb]
    rw [hp₁log, hp₂log]
    dsimp [w₁, w₂]
    field_simp [hK1.ne']
    ring
  rw [hgeom, harith] at hamgm
  exact hamgm
theorem meanDeficit_lt_one_div_twenty_five_of_separation
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k b : ℝ} (hk1 : 1 ≤ k) (hkK : k ≤ 29 / 20)
    (hsep : IsResidualSeparationPoint C k b) :
    residualMeanDeficit C < 1 / 25 := by
  have hb0 := hsep.1
  have hb1 := one_le_separationPoint C hk1 hsep
  have hdeficit := meanDeficit_le_endpoint_expression C hsep
  have hlogb : 0 ≤ Real.log b := Real.log_nonneg hb1
  have hpow : b ^ (-(29 / 20 : ℝ)) ≤ b ^ (-k) := by
    rw [Real.rpow_def_of_pos hb0, Real.rpow_def_of_pos hb0]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hminimum := endpoint_rpow_minimum
    (K := (29 / 20 : ℝ)) (b := b) (by norm_num) hb0
  norm_num at hminimum
  have hcertificate := lowK_endpoint_deficit_lt_one_div_25
  nlinarith
lemma location_eq_two_of_meanDeficit_eq_zero
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    (hε : residualMeanDeficit C = 0) (i : ι) :
    C.location i = 2 := by
  have hsum :
      ∑ i, C.weight i * (2 - C.location i) = 0 := by
    simpa [residualMeanDeficit] using! hε
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j hj ↦ mul_nonneg (C.weight_pos j).le
      (by linarith [(C.location_mem j).2]))).1 hsum
  have hi := hall i (Finset.mem_univ i)
  have hw := C.weight_pos i
  nlinarith
theorem residualRadiusSum_gt_one_third_of_meanDeficit_eq_zero
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k : ℝ} (hk : k ≤ 29 / 20)
    (hlocation : Function.Injective C.location)
    (hε : residualMeanDeficit C = 0) :
    1 / 3 < residualRadiusSum C k := by
  classical
  let i : ι := Classical.choose (residual_index_univ_nonempty C)
  letI : Unique ι :=
    { default := i
      uniq := fun j ↦ hlocation (by
        rw [location_eq_two_of_meanDeficit_eq_zero C hε j,
          location_eq_two_of_meanDeficit_eq_zero C hε i]) }
  have hweight : C.weight (default : ι) = 1 := by
    have hsum := C.sum_weight
    simpa only [Fintype.sum_unique] using! hsum
  have hlocationTwo : C.location (default : ι) = 2 :=
    location_eq_two_of_meanDeficit_eq_zero C hε default
  have hradius : residualRadiusSum C k = Real.exp (-k * Real.log 2) := by
    rw [residualRadiusSum, Fintype.sum_unique, residualRadius,
      residualBackgroundAt]
    simp [hweight, hlocationTwo, Subsingleton.elim]
  have hmargin := lowK_log_margin hk
  have hexp : Real.exp (-Real.log 3) < Real.exp (-k * Real.log 2) := by
    apply Real.exp_lt_exp.mpr
    linarith
  have hthree : Real.exp (-Real.log 3) = (1 / 3 : ℝ) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    norm_num
  rw [hthree] at hexp
  simpa [hradius] using! hexp
theorem residualRadiusSum_gt_one_third_of_separation
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k b : ℝ} (hk1 : 1 ≤ k) (hkK : k ≤ 29 / 20)
    (hlocation : Function.Injective C.location)
    (hsep : IsResidualSeparationPoint C k b) :
    1 / 3 < residualRadiusSum C k := by
  rcases (residualMeanDeficit_nonneg C).eq_or_lt with hε | hε
  · exact residualRadiusSum_gt_one_third_of_meanDeficit_eq_zero
      C hkK hlocation hε.symm
  · exact residualRadiusSum_gt_one_third C (by linarith) hkK
      hlocation hε
      (meanDeficit_lt_one_div_twenty_five_of_separation C hk1 hkK hsep)
theorem two_lt_sqrt_two_add_twice_residualRadiusSum_of_separation
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k b : ℝ} (hk1 : 1 ≤ k) (hkK : k ≤ 29 / 20)
    (hlocation : Function.Injective C.location)
    (hsep : IsResidualSeparationPoint C k b) :
    2 < Real.sqrt 2 + 2 * residualRadiusSum C k :=
  sqrt_two_add_twice_gt_two
    (residualRadiusSum_gt_one_third_of_separation
      C hk1 hkK hlocation hsep)
end
end Erdos1038
end
section
open scoped BigOperators Real
open Finset Set
namespace Erdos1038
noncomputable section
def residualMinLocation {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) : ℝ := by
  classical
  exact (Finset.univ.image C.location).min'
    ((residual_index_univ_nonempty C).image C.location)
lemma residualMinLocation_mem_locations {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) :
    residualMinLocation C ∈ Finset.univ.image C.location := by
  classical
  exact Finset.min'_mem _ _
lemma exists_location_eq_residualMinLocation {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) :
    ∃ i, C.location i = residualMinLocation C := by
  classical
  simpa only [Finset.mem_image, Finset.mem_univ, true_and] using!
    residualMinLocation_mem_locations C
def residualMinIndex {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) : ι :=
  Classical.choose (exists_location_eq_residualMinLocation C)
@[simp]
lemma location_residualMinIndex {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) :
    C.location (residualMinIndex C) = residualMinLocation C :=
  Classical.choose_spec (exists_location_eq_residualMinLocation C)
lemma residualMinLocation_le_location {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (i : ι) :
    residualMinLocation C ≤ C.location i := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
lemma residualMinLocation_mem_Icc {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) :
    residualMinLocation C ∈ Icc (1 : ℝ) 2 := by
  rw [← location_residualMinIndex C]
  exact C.location_mem _
lemma residualMinLocation_pos {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) : 0 < residualMinLocation C :=
  zero_lt_one.trans_le (residualMinLocation_mem_Icc C).1
def residualCriticalBalance {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (y : ℝ) : ℝ :=
  ∑ i, C.weight i * y / (C.location i - y)
def residualScale {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) : ℝ :=
  Real.exp (-(1 / k) * ∑ i, C.weight i * Real.log (C.location i))
def residualPsi {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k y : ℝ) : ℝ :=
  y * Real.exp ((1 / k) *
    ∑ i, C.weight i * Real.log (1 - y / C.location i))
lemma residualScale_pos {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) :
    0 < residualScale C k := by
  exact Real.exp_pos _
lemma residualPsi_pos {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) {k y : ℝ} (hy : 0 < y) :
    0 < residualPsi C k y := by
  exact mul_pos hy (Real.exp_pos _)
lemma residualPsi_zero {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) :
    residualPsi C k 0 = 0 := by
  simp [residualPsi]
lemma residualCriticalBalance_zero {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) :
    residualCriticalBalance C 0 = 0 := by
  simp [residualCriticalBalance]
lemma residual_location_sub_pos {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) {y : ℝ}
    (hy : y < residualMinLocation C) (i : ι) :
    0 < C.location i - y := by
  linarith [residualMinLocation_le_location C i]
theorem residualCriticalBalance_strictMonoOn {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) :
    StrictMonoOn (residualCriticalBalance C)
      (Iio (residualMinLocation C)) := by
  intro x hx y hy hxy
  rw [residualCriticalBalance, residualCriticalBalance]
  apply Finset.sum_lt_sum_of_nonempty (residual_index_univ_nonempty C)
  intro i hi
  have hdx : 0 < C.location i - x := residual_location_sub_pos C hx i
  have hdy : 0 < C.location i - y := residual_location_sub_pos C hy i
  rw [div_lt_div_iff₀ hdx hdy]
  calc
    C.weight i * x * (C.location i - y) <
        C.weight i * x * (C.location i - y) +
          C.weight i * C.location i * (y - x) := by
      exact lt_add_of_pos_right _
        (mul_pos (mul_pos (C.weight_pos i)
            (zero_lt_one.trans_le (C.location_mem i).1))
          (sub_pos.mpr hxy))
    _ = C.weight i * y * (C.location i - x) := by ring
lemma continuousOn_residualCriticalBalance_Iio {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) :
    ContinuousOn (residualCriticalBalance C)
      (Iio (residualMinLocation C)) := by
  intro y hy
  apply ContinuousAt.continuousWithinAt
  unfold residualCriticalBalance
  apply tendsto_finsetSum
  intro i hi
  exact (continuousAt_const.mul continuousAt_id).div
    (continuousAt_const.sub continuousAt_id)
    (residual_location_sub_pos C hy i).ne'
theorem existsUnique_residualCriticalBalance_eq {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) {k : ℝ} (hk : 0 < k) :
    ∃! y, y ∈ Ioo (0 : ℝ) (residualMinLocation C) ∧
      residualCriticalBalance C y = k := by
  let i₀ := residualMinIndex C
  let w := C.weight i₀
  let d := residualMinLocation C
  let upper := d * k / (k + w)
  have hw : 0 < w := C.weight_pos i₀
  have hd : 0 < d := residualMinLocation_pos C
  have hden : 0 < k + w := add_pos hk hw
  have hupper0 : 0 < upper := by
    dsimp [upper]
    positivity
  have hupperd : upper < d := by
    dsimp [upper]
    rw [div_lt_iff₀ hden]
    nlinarith
  have hterm : C.weight i₀ * upper / (C.location i₀ - upper) = k := by
    dsimp only [i₀]
    rw [location_residualMinIndex]
    change w * upper / (d - upper) = k
    dsimp [upper]
    field_simp [hden.ne', hd.ne', hw.ne']
    ring
  have hbalanceUpper : k ≤ residualCriticalBalance C upper := by
    rw [← hterm, residualCriticalBalance]
    apply Finset.single_le_sum
      (f := fun i ↦ C.weight i * upper / (C.location i - upper))
      (s := Finset.univ)
    · intro i hi
      exact div_nonneg (mul_nonneg (C.weight_pos i).le hupper0.le)
        (residual_location_sub_pos C hupperd i).le
    · exact Finset.mem_univ i₀
  have hcont : ContinuousOn (residualCriticalBalance C) (Icc 0 upper) :=
    (continuousOn_residualCriticalBalance_Iio C).mono fun y hy ↦
      lt_of_le_of_lt hy.2 hupperd
  have hkIcc : k ∈ Icc (residualCriticalBalance C 0)
      (residualCriticalBalance C upper) := by
    rw [residualCriticalBalance_zero]
    exact ⟨hk.le, hbalanceUpper⟩
  obtain ⟨y, hyIcc, hyEq⟩ :=
    intermediate_value_Icc hupper0.le hcont hkIcc
  have hy0 : 0 < y := by
    apply lt_of_le_of_ne hyIcc.1
    intro hyzero
    subst y
    have hzero : (0 : ℝ) = k := by
      simpa [residualCriticalBalance_zero] using! hyEq
    exact hk.ne' hzero.symm
  have hyMin : y < residualMinLocation C := hyIcc.2.trans_lt hupperd
  refine ⟨y, ⟨⟨hy0, hyMin⟩, hyEq⟩, ?_⟩
  intro z hz
  by_contra hyz
  rcases lt_or_gt_of_ne hyz with hzy | hyz
  · have := residualCriticalBalance_strictMonoOn C hz.1.2 hyMin hzy
    linarith [hyEq, hz.2]
  · have := residualCriticalBalance_strictMonoOn C hyMin hz.1.2 hyz
    linarith [hyEq, hz.2]
def residualCriticalPoint {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) (hk : 0 < k) : ℝ :=
  Classical.choose (existsUnique_residualCriticalBalance_eq C hk).exists
lemma residualCriticalPoint_mem_Ioo {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) (hk : 0 < k) :
    residualCriticalPoint C k hk ∈
      Ioo (0 : ℝ) (residualMinLocation C) :=
  (Classical.choose_spec (existsUnique_residualCriticalBalance_eq C hk).exists).1
lemma residualCriticalBalance_criticalPoint {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) (hk : 0 < k) :
    residualCriticalBalance C (residualCriticalPoint C k hk) = k :=
  (Classical.choose_spec (existsUnique_residualCriticalBalance_eq C hk).exists).2
lemma residual_one_sub_div_pos {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) {y : ℝ}
    (hy : y < residualMinLocation C) (i : ι) :
    0 < 1 - y / C.location i := by
  have hloc : 0 < C.location i :=
    zero_lt_one.trans_le (C.location_mem i).1
  rw [sub_pos, div_lt_one hloc]
  exact hy.trans_le (residualMinLocation_le_location C i)
lemma residual_abs_sub_location {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) {y : ℝ}
    (hy : y < residualMinLocation C) (i : ι) :
    |y - C.location i| = C.location i - y := by
  rw [abs_of_neg (sub_neg.mpr <|
    hy.trans_le (residualMinLocation_le_location C i))]
  ring
lemma residual_log_factor_add_log_location {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) {y : ℝ}
    (hy : y < residualMinLocation C) (i : ι) :
    Real.log (1 - y / C.location i) + Real.log (C.location i) =
      Real.log |y - C.location i| := by
  have hloc : 0 < C.location i :=
    zero_lt_one.trans_le (C.location_mem i).1
  have hfactor := residual_one_sub_div_pos C hy i
  rw [residual_abs_sub_location C hy i, ← Real.log_mul hfactor.ne' hloc.ne']
  congr 1
  field_simp [hloc.ne']
lemma log_abs_residualPsi {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) {k y : ℝ} (hy0 : y ≠ 0) :
    Real.log |residualPsi C k y| =
      Real.log |y| + (1 / k) *
        ∑ i, C.weight i * Real.log (1 - y / C.location i) := by
  rw [residualPsi, abs_mul,
    Real.log_mul (abs_ne_zero.mpr hy0) (abs_ne_zero.mpr (Real.exp_ne_zero _)),
    abs_of_pos (Real.exp_pos _), Real.log_exp]
lemma log_residualScale {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) :
    Real.log (residualScale C k) =
      -(1 / k) * ∑ i, C.weight i * Real.log (C.location i) := by
  exact Real.log_exp _
lemma residual_weighted_log_distance_eq {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) {y : ℝ}
    (hy : y < residualMinLocation C) :
    ∑ i, C.weight i * Real.log |y - C.location i| =
      (∑ i, C.weight i * Real.log (1 - y / C.location i)) +
        ∑ i, C.weight i * Real.log (C.location i) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← mul_add, residual_log_factor_add_log_location C hy i]
theorem residualPotential_eq_k_mul_log_abs_psi_div_scale
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k y : ℝ} (hk : k ≠ 0) (hy0 : y ≠ 0)
    (hy : y < residualMinLocation C) :
    residualPotential C k y =
      k * Real.log (|residualPsi C k y| / residualScale C k) := by
  have hpsi : |residualPsi C k y| ≠ 0 := by
    rw [abs_ne_zero, residualPsi]
    exact mul_ne_zero hy0 (Real.exp_ne_zero _)
  have hscale : residualScale C k ≠ 0 := (residualScale_pos C k).ne'
  rw [Real.log_div hpsi hscale, log_abs_residualPsi C hy0,
    log_residualScale, residualPotential,
    residual_weighted_log_distance_eq C hy]
  field_simp [hk]
  ring
theorem residualPotential_eq_zero_iff_abs_psi_eq_scale
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k y : ℝ} (hk : k ≠ 0) (hy0 : y ≠ 0)
    (hy : y < residualMinLocation C) :
    residualPotential C k y = 0 ↔
      |residualPsi C k y| = residualScale C k := by
  rw [residualPotential_eq_k_mul_log_abs_psi_div_scale C hk hy0 hy,
    mul_eq_zero]
  simp only [hk, false_or]
  rw [Real.log_eq_zero]
  have hpsi : 0 < |residualPsi C k y| := abs_pos.mpr <| by
    rw [residualPsi]
    exact mul_ne_zero hy0 (Real.exp_ne_zero _)
  have hscale := residualScale_pos C k
  constructor
  · rintro (hratio0 | hratio1 | hratioNeg)
    · exact False.elim ((div_pos hpsi hscale).ne' hratio0)
    · exact (div_eq_one_iff_eq hscale.ne').mp hratio1
    · have hpositive := div_pos hpsi hscale
      rw [hratioNeg] at hpositive
      norm_num at hpositive
  · intro heq
    exact Or.inr <| Or.inl <| (div_eq_one_iff_eq hscale.ne').mpr heq
theorem residualPotential_eq_zero_iff_psi_eq_scale_of_pos
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k y : ℝ} (hk : k ≠ 0) (hy0 : 0 < y)
    (hy : y < residualMinLocation C) :
    residualPotential C k y = 0 ↔
      residualPsi C k y = residualScale C k := by
  rw [residualPotential_eq_zero_iff_abs_psi_eq_scale C hk hy0.ne' hy,
    abs_of_pos (residualPsi_pos C hy0)]
lemma residualCriticalBalance_eq_mul_sum {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (y : ℝ) :
    residualCriticalBalance C y =
      y * ∑ i, C.weight i / (C.location i - y) := by
  rw [residualCriticalBalance, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring
lemma hasDerivAt_residual_log_factor {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) {y : ℝ}
    (hy : y < residualMinLocation C) (i : ι) :
    HasDerivAt
      (fun z ↦ C.weight i * Real.log (1 - z / C.location i))
      (-C.weight i / (C.location i - y)) y := by
  have hloc : C.location i ≠ 0 :=
    (zero_lt_one.trans_le (C.location_mem i).1).ne'
  have harg := residual_one_sub_div_pos C hy i
  have hinner : HasDerivAt (fun z : ℝ ↦ 1 - z / C.location i)
      (-(1 / C.location i)) y :=
    ((hasDerivAt_id y).div_const (C.location i)).const_sub 1
  convert! (hinner.log harg.ne').const_mul (C.weight i) using 1
  field_simp [hloc]
lemma hasDerivAt_residual_psi_exponent {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) {k y : ℝ}
    (hy : y < residualMinLocation C) :
    HasDerivAt
      (fun z ↦ (1 / k) *
        ∑ i, C.weight i * Real.log (1 - z / C.location i))
      (-(1 / k) * ∑ i, C.weight i / (C.location i - y)) y := by
  have hsum : HasDerivAt
      (fun z ↦ ∑ i, C.weight i * Real.log (1 - z / C.location i))
      (∑ i, -C.weight i / (C.location i - y)) y := by
    have hs := HasDerivAt.sum (u := Finset.univ)
      (fun i _ ↦ hasDerivAt_residual_log_factor C hy i)
    convert! hs using 1
    funext z
    simp
  convert! hsum.const_mul (1 / k) using 1
  have hsumneg :
      (∑ i, -C.weight i / (C.location i - y)) =
        -(∑ i, C.weight i / (C.location i - y)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsumneg]
  ring
theorem hasDerivAt_residualPsi {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) {k y : ℝ} (hk : k ≠ 0)
    (hy : y < residualMinLocation C) :
    HasDerivAt (residualPsi C k)
      (Real.exp ((1 / k) *
          ∑ i, C.weight i * Real.log (1 - y / C.location i)) *
        (1 - residualCriticalBalance C y / k)) y := by
  have hexponent := hasDerivAt_residual_psi_exponent C (k := k) hy
  have hproduct := (hasDerivAt_id y).mul hexponent.exp
  simp only [id_eq] at hproduct
  rw [residualCriticalBalance_eq_mul_sum]
  convert! hproduct using 1
  field_simp [hk]
  ring
lemma continuousOn_residualPsi_Iio {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) {k : ℝ} (hk : k ≠ 0) :
    ContinuousOn (residualPsi C k) (Iio (residualMinLocation C)) := by
  intro y hy
  exact (hasDerivAt_residualPsi C hk hy).continuousAt.continuousWithinAt
theorem residualPsi_strictMonoOn_left {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) (hk : 0 < k) :
    StrictMonoOn (residualPsi C k)
      (Icc 0 (residualCriticalPoint C k hk)) := by
  let yc := residualCriticalPoint C k hk
  have hyc := residualCriticalPoint_mem_Ioo C k hk
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · exact (continuousOn_residualPsi_Iio C hk.ne').mono fun y hy ↦
      hy.2.trans_lt hyc.2
  · rw [interior_Icc]
    intro y hy
    rw [(hasDerivAt_residualPsi C hk.ne' (hy.2.trans hyc.2)).deriv]
    have hbalance : residualCriticalBalance C y < k := by
      rw [← residualCriticalBalance_criticalPoint C k hk]
      exact residualCriticalBalance_strictMonoOn C
        (hy.2.trans hyc.2) hyc.2 hy.2
    have hexp : 0 < Real.exp ((1 / k) *
        ∑ i, C.weight i * Real.log (1 - y / C.location i)) :=
      Real.exp_pos _
    have hfactor : 0 < 1 - residualCriticalBalance C y / k := by
      rw [sub_pos, div_lt_one hk]
      exact hbalance
    exact mul_pos hexp hfactor
theorem residualPsi_strictAntiOn_right {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) (hk : 0 < k) :
    StrictAntiOn (residualPsi C k)
      (Ico (residualCriticalPoint C k hk) (residualMinLocation C)) := by
  let yc := residualCriticalPoint C k hk
  have hyc := residualCriticalPoint_mem_Ioo C k hk
  apply strictAntiOn_of_deriv_neg (convex_Ico _ _)
  · exact (continuousOn_residualPsi_Iio C hk.ne').mono fun y hy ↦ hy.2
  · rw [interior_Ico]
    intro y hy
    rw [(hasDerivAt_residualPsi C hk.ne' hy.2).deriv]
    have hbalance : k < residualCriticalBalance C y := by
      rw [← residualCriticalBalance_criticalPoint C k hk]
      exact residualCriticalBalance_strictMonoOn C hyc.2 hy.2 hy.1
    have hexp : 0 < Real.exp ((1 / k) *
        ∑ i, C.weight i * Real.log (1 - y / C.location i)) :=
      Real.exp_pos _
    have hfactor : 1 - residualCriticalBalance C y / k < 0 := by
      rw [sub_neg, one_lt_div hk]
      exact hbalance
    exact mul_neg_of_pos_of_neg hexp hfactor
theorem residualPsi_lt_critical_of_ne {ι : Type*} [Fintype ι]
    (C : ResidualConfiguration ι) (k : ℝ) (hk : 0 < k)
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) (residualMinLocation C))
    (hne : y ≠ residualCriticalPoint C k hk) :
    residualPsi C k y <
      residualPsi C k (residualCriticalPoint C k hk) := by
  have hyc := residualCriticalPoint_mem_Ioo C k hk
  rcases lt_or_gt_of_ne hne with hy_lt | hy_gt
  · exact residualPsi_strictMonoOn_left C k hk
      ⟨hy.1.le, hy_lt.le⟩ ⟨hyc.1.le, le_rfl⟩ hy_lt
  · exact residualPsi_strictAntiOn_right C k hk
      ⟨le_rfl, hyc.2⟩ ⟨hy_gt.le, hy.2⟩ hy_gt
theorem residualPotential_nonneg_iff_scale_le_psi_of_pos
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k y : ℝ} (hk : 0 < k) (hy0 : 0 < y)
    (hy : y < residualMinLocation C) :
    0 ≤ residualPotential C k y ↔
      residualScale C k ≤ residualPsi C k y := by
  have hpsi := residualPsi_pos C (k := k) hy0
  have hscale := residualScale_pos C k
  rw [residualPotential_eq_k_mul_log_abs_psi_div_scale
      C hk.ne' hy0.ne' hy,
    abs_of_pos hpsi, mul_nonneg_iff_of_pos_left hk,
    Real.log_nonneg_iff (div_pos hpsi hscale), one_le_div hscale]
theorem residualPotential_pos_iff_scale_lt_psi_of_pos
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k y : ℝ} (hk : 0 < k) (hy0 : 0 < y)
    (hy : y < residualMinLocation C) :
    0 < residualPotential C k y ↔
      residualScale C k < residualPsi C k y := by
  have hpsi := residualPsi_pos C (k := k) hy0
  have hscale := residualScale_pos C k
  rw [residualPotential_eq_k_mul_log_abs_psi_div_scale
      C hk.ne' hy0.ne' hy,
    abs_of_pos hpsi, mul_pos_iff]
  simp only [hk, true_and, not_lt_of_ge hk.le, false_and, or_false]
  rw [Real.log_pos_iff (div_pos hpsi hscale).le, one_lt_div hscale]
theorem residualPotential_neg_iff_psi_lt_scale_of_pos
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k y : ℝ} (hk : 0 < k) (hy0 : 0 < y)
    (hy : y < residualMinLocation C) :
    residualPotential C k y < 0 ↔
      residualPsi C k y < residualScale C k := by
  have hpsi := residualPsi_pos C (k := k) hy0
  have hscale := residualScale_pos C k
  rw [residualPotential_eq_k_mul_log_abs_psi_div_scale
      C hk.ne' hy0.ne' hy,
    abs_of_pos hpsi, mul_neg_iff]
  simp only [hk, true_and, not_lt_of_ge hk.le, false_and, or_false]
  rw [Real.log_neg_iff (div_pos hpsi hscale), div_lt_one hscale]
theorem residualScale_le_psi_critical_of_separation
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k b : ℝ} (hk : 0 < k) (hsep : IsResidualSeparationPoint C k b) :
    residualScale C k ≤
      residualPsi C k (residualCriticalPoint C k hk) := by
  have hbmin : b < residualMinLocation C := by
    rw [← location_residualMinIndex C]
    exact hsep.2.1 (residualMinIndex C)
  have hbscale : residualScale C k ≤ residualPsi C k b :=
    (residualPotential_nonneg_iff_scale_le_psi_of_pos
      C hk hsep.1 hbmin).mp hsep.2.2
  have hbmax : residualPsi C k b ≤
      residualPsi C k (residualCriticalPoint C k hk) := by
    by_cases hb : b = residualCriticalPoint C k hk
    · exact le_of_eq <| congrArg (residualPsi C k) hb
    · exact (residualPsi_lt_critical_of_ne C k hk ⟨hsep.1, hbmin⟩ hb).le
  exact hbscale.trans hbmax
theorem residualScale_eq_psi_critical_iff_contact
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    (k : ℝ) (hk : 0 < k) :
    residualScale C k =
        residualPsi C k (residualCriticalPoint C k hk) ↔
      residualPotential C k (residualCriticalPoint C k hk) = 0 := by
  have hyc := residualCriticalPoint_mem_Ioo C k hk
  rw [residualPotential_eq_zero_iff_psi_eq_scale_of_pos
    C hk.ne' hyc.1 hyc.2]
  exact eq_comm
theorem residualPotential_neg_off_critical_of_contact
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    (k : ℝ) (hk : 0 < k)
    (hcontact : residualScale C k =
      residualPsi C k (residualCriticalPoint C k hk))
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) (residualMinLocation C))
    (hne : y ≠ residualCriticalPoint C k hk) :
    residualPotential C k y < 0 := by
  apply (residualPotential_neg_iff_psi_lt_scale_of_pos
    C hk hy.1 hy.2).mpr
  rw [hcontact]
  exact residualPsi_lt_critical_of_ne C k hk hy hne
theorem residualScale_lt_psi_critical_iff_exists_potential_pos
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    (k : ℝ) (hk : 0 < k) :
    residualScale C k <
        residualPsi C k (residualCriticalPoint C k hk) ↔
      ∃ y ∈ Ioo (0 : ℝ) (residualMinLocation C),
        0 < residualPotential C k y := by
  constructor
  · intro hstrict
    let yc := residualCriticalPoint C k hk
    have hyc := residualCriticalPoint_mem_Ioo C k hk
    refine ⟨yc, hyc, ?_⟩
    exact (residualPotential_pos_iff_scale_lt_psi_of_pos
      C hk hyc.1 hyc.2).mpr hstrict
  · rintro ⟨y, hy, hpotential⟩
    have hyScale : residualScale C k < residualPsi C k y :=
      (residualPotential_pos_iff_scale_lt_psi_of_pos
        C hk hy.1 hy.2).mp hpotential
    by_cases heq : y = residualCriticalPoint C k hk
    · simpa [heq] using! hyScale
    · exact hyScale.trans
        (residualPsi_lt_critical_of_ne C k hk hy heq)
theorem residual_strictSeparation_or_contact
    {ι : Type*} [Fintype ι] (C : ResidualConfiguration ι)
    {k b : ℝ} (hk : 0 < k) (hsep : IsResidualSeparationPoint C k b) :
    residualScale C k <
        residualPsi C k (residualCriticalPoint C k hk) ∨
      residualScale C k =
        residualPsi C k (residualCriticalPoint C k hk) :=
  (lt_or_eq_of_le <| residualScale_le_psi_critical_of_separation
    C hk hsep)
end
end Erdos1038
end
