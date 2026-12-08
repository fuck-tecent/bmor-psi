import Conjectures.Erdos.P1038.Part005L

section
open scoped BigOperators Real
open Finset Set
namespace Erdos1038
noncomputable section
def refinedCoordinates {iota : Type*} (m : ℕ) (d : iota → ℝ) :
    iota × Fin m → ℝ :=
  fun p ↦ d p.1
def refinedLagrangeWeight {iota : Type*} (m : ℕ) (a : iota → ℝ) :
    iota × Fin m → ℝ :=
  fun p ↦ a p.1 / (m : ℝ)
lemma refinedCoordinates_mem_positiveCoordinates
    {iota : Type*} [Fintype iota] {m : ℕ} {d : iota → ℝ}
    (hd : d ∈ positiveCoordinates iota) :
    refinedCoordinates m d ∈ positiveCoordinates (iota × Fin m) := by
  intro p
  exact hd p.1
lemma refinedLagrangeWeight_pos
    {iota : Type*} {m : ℕ} (hm : 0 < m) {a : iota → ℝ}
    (ha : ∀ i, 0 < a i) (p : iota × Fin m) :
    0 < refinedLagrangeWeight m a p := by
  exact div_pos (ha p.1) (Nat.cast_pos.mpr hm)
lemma refinedCoordinates_lineMap
    {iota : Type*} [Fintype iota] (m : ℕ)
    (reference target : iota → ℝ) (t : ℝ) :
    AffineMap.lineMap (k := ℝ)
        (refinedCoordinates m reference) (refinedCoordinates m target) t =
      refinedCoordinates m
        (AffineMap.lineMap (k := ℝ) reference target t) := by
  funext p
  simp only [AffineMap.lineMap_apply_module, refinedCoordinates,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
private lemma inverseMonomial_refined
    {iota : Type*} [Fintype iota] {m : ℕ} (hm : 0 < m)
    (gamma d : iota → ℝ) :
    inverseMonomial (refinedLagrangeWeight m gamma)
        (refinedCoordinates m d) =
      inverseMonomial gamma d := by
  classical
  unfold inverseMonomial refinedLagrangeWeight refinedCoordinates
  congr 1
  rw [Fintype.sum_prod_type]
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro i _hi
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne']
private lemma lagrangePhi_refined
    {iota : Type*} [Fintype iota] {m : ℕ} (hm : 0 < m)
    (a d : iota → ℝ) :
    PowerSeries.lagrangePhi (refinedLagrangeWeight m a)
        (refinedCoordinates m d) =
      PowerSeries.lagrangePhi a d := by
  classical
  unfold PowerSeries.lagrangePhi refinedLagrangeWeight refinedCoordinates
  rw [Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _hi
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [PowerSeries.lagrangeFactorSeries_pow]
  congr 2
  field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne']
theorem scaledLagrangeCoefficient_refined
    {iota : Type*} [Fintype iota] {m : ℕ} (hm : 0 < m)
    (a d : iota → ℝ) (hd : d ∈ positiveCoordinates iota)
    (n : ℕ) :
    scaledLagrangeCoefficient (refinedLagrangeWeight m a) n
        (refinedCoordinates m d) =
      scaledLagrangeCoefficient a n d := by
  classical
  by_cases hn0 : n = 0
  · subst n
    simp [scaledLagrangeCoefficient, scaledLagrangeTerm,
      scaledLagrangePrefactor]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    rw [scaledLagrangeCoefficient_eq_mul_coeff_phi_pow
      (refinedLagrangeWeight m a) (refinedCoordinates m d)
      (refinedCoordinates_mem_positiveCoordinates hd) hn]
    rw [scaledLagrangeCoefficient_eq_mul_coeff_phi_pow a d hd hn]
    have hweight :
        (fun p : iota × Fin m ↦
            (n : ℝ) * refinedLagrangeWeight m a p) =
          refinedLagrangeWeight m (fun i ↦ (n : ℝ) * a i) := by
      funext p
      unfold refinedLagrangeWeight
      ring
    rw [hweight, inverseMonomial_refined hm,
      lagrangePhi_refined hm]
theorem summable_scaledLagrangeCoefficient_refined_iff
    {iota : Type*} [Fintype iota] {m : ℕ} (hm : 0 < m)
    (a d : iota → ℝ) (hd : d ∈ positiveCoordinates iota) :
    Summable (fun n ↦
      scaledLagrangeCoefficient (refinedLagrangeWeight m a) n
        (refinedCoordinates m d)) ↔
      Summable (fun n ↦ scaledLagrangeCoefficient a n d) := by
  apply summable_congr
  intro n
  exact scaledLagrangeCoefficient_refined hm a d hd n
theorem inverseWidthSeries_refined
    {iota : Type*} [Fintype iota] {m : ℕ} (hm : 0 < m)
    (a d : iota → ℝ) (hd : d ∈ positiveCoordinates iota) :
    inverseWidthSeries (refinedLagrangeWeight m a)
        (refinedCoordinates m d) =
      inverseWidthSeries a d := by
  unfold inverseWidthSeries
  congr 1
  apply tsum_congr
  intro j
  exact scaledLagrangeCoefficient_refined hm a d hd (2 * j + 1)
theorem scaledLagrangeCoefficientDirectional_refined
    {iota : Type*} [Fintype iota] {m : ℕ} (hm : 0 < m)
    (a reference target : iota → ℝ)
    (href : reference ∈ positiveCoordinates iota)
    (htarget : target ∈ positiveCoordinates iota) (n : ℕ) :
    scaledLagrangeCoefficientDirectional
        (refinedLagrangeWeight m a) n
        (refinedCoordinates m reference) (refinedCoordinates m target) =
      scaledLagrangeCoefficientDirectional a n reference target := by
  let refinedLine : ℝ → ℝ :=
    scaledLagrangeCoefficient (refinedLagrangeWeight m a) n ∘
      AffineMap.lineMap (k := ℝ)
        (refinedCoordinates m reference) (refinedCoordinates m target)
  let originalLine : ℝ → ℝ :=
    scaledLagrangeCoefficient a n ∘
      AffineMap.lineMap (k := ℝ) reference target
  have hlines : ∀ t ∈ Icc (0 : ℝ) 1, refinedLine t = originalLine t := by
    intro t ht
    change scaledLagrangeCoefficient (refinedLagrangeWeight m a) n
        (AffineMap.lineMap (k := ℝ)
          (refinedCoordinates m reference) (refinedCoordinates m target) t) =
      scaledLagrangeCoefficient a n
        (AffineMap.lineMap (k := ℝ) reference target t)
    rw [refinedCoordinates_lineMap]
    apply scaledLagrangeCoefficient_refined hm
    intro i
    simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    by_cases ht0 : t = 0
    · subst t
      simpa using! href i
    · have htPos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      by_cases ht1 : t = 1
      · subst t
        simpa using! htarget i
      · have htLt : t < 1 := lt_of_le_of_ne ht.2 ht1
        exact add_pos (mul_pos (sub_pos.mpr htLt) (href i))
          (mul_pos htPos (htarget i))
  have hrefined := hasDerivAt_scaledLagrangeCoefficient_line
    (refinedLagrangeWeight m a) n
    (target := refinedCoordinates m target)
    (refinedCoordinates_mem_positiveCoordinates href)
  have horiginal := hasDerivAt_scaledLagrangeCoefficient_line
    a n (target := target) href
  change HasDerivAt refinedLine _ 0 at hrefined
  change HasDerivAt originalLine _ 0 at horiginal
  have hrefinedWithin : HasDerivWithinAt originalLine
      (scaledLagrangeCoefficientDirectional
        (refinedLagrangeWeight m a) n
        (refinedCoordinates m reference) (refinedCoordinates m target))
      (Icc (0 : ℝ) 1) 0 :=
    hrefined.hasDerivWithinAt.congr_of_mem
      (fun t ht ↦ (hlines t ht).symm) (by simp)
  have hunique := uniqueDiffOn_Icc_zero_one 0
    (show (0 : ℝ) ∈ Set.Icc 0 1 by simp)
  exact (hrefinedWithin.derivWithin hunique).symm.trans
    (horiginal.hasDerivWithinAt.derivWithin hunique)
theorem inverseWidthSeriesDirectional_refined
    {iota : Type*} [Fintype iota] {m : ℕ} (hm : 0 < m)
    (a reference target : iota → ℝ)
    (href : reference ∈ positiveCoordinates iota)
    (htarget : target ∈ positiveCoordinates iota) :
    inverseWidthSeriesDirectional (refinedLagrangeWeight m a)
        (refinedCoordinates m reference) (refinedCoordinates m target) =
      inverseWidthSeriesDirectional a reference target := by
  unfold inverseWidthSeriesDirectional
  congr 1
  apply tsum_congr
  intro j
  exact scaledLagrangeCoefficientDirectional_refined
    hm a reference target href htarget (2 * j + 1)
theorem summable_scaledLagrangeCoefficientDirectional_refined_iff
    {iota : Type*} [Fintype iota] {m : ℕ} (hm : 0 < m)
    (a reference target : iota → ℝ)
    (href : reference ∈ positiveCoordinates iota)
    (htarget : target ∈ positiveCoordinates iota) :
    Summable (fun j ↦ scaledLagrangeCoefficientDirectional
      (refinedLagrangeWeight m a) (2 * j + 1)
      (refinedCoordinates m reference) (refinedCoordinates m target)) ↔
      Summable (fun j ↦ scaledLagrangeCoefficientDirectional
        a (2 * j + 1) reference target) := by
  apply summable_congr
  intro j
  exact scaledLagrangeCoefficientDirectional_refined
    hm a reference target href htarget (2 * j + 1)
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
variable {iota : Type*} [Fintype iota] [LinearOrder iota]
def platformResidualRefinementAlpha
    (C : ResidualConfiguration iota) (k : ℝ) (n : ℕ) :
    iota × Fin (n + 1) → ℝ :=
  refinedLagrangeWeight (n + 1) (residualLagrangeAlpha C k)
def platformResidualRefinementTarget
    (C : ResidualConfiguration iota) (n : ℕ) :
    iota × Fin (n + 1) → ℝ :=
  refinedCoordinates (n + 1) C.location
omit [LinearOrder iota] in
lemma platformResidualRefinementTarget_mem_positiveCoordinates
    (C : ResidualConfiguration iota) (n : ℕ) :
    platformResidualRefinementTarget C n ∈
      positiveCoordinates (iota × Fin (n + 1)) :=
  refinedCoordinates_mem_positiveCoordinates
    (residual_locations_mem_positiveCoordinates C)
def residualRefinementFraction (n : ℕ) (j : Fin (n + 1)) : ℝ :=
  (j : ℕ) / (n + 1 : ℕ)
lemma residualRefinementFraction_mem_Ico (n : ℕ) (j : Fin (n + 1)) :
    residualRefinementFraction n j ∈ Ico (0 : ℝ) 1 := by
  have hden : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) hden.le
  · unfold residualRefinementFraction
    rw [div_lt_one hden]
    exact_mod_cast j.isLt
def platformResidualRefinementMass
    (C : ResidualConfiguration iota) (n : ℕ)
    (p : iota × Fin (n + 1)) : ℝ :=
  orderedResidualLeftMass C p.1 +
    C.weight p.1 * residualRefinementFraction n p.2
lemma orderedResidualLeftMass_le_refinementMass
    (C : ResidualConfiguration iota) (n : ℕ)
    (p : iota × Fin (n + 1)) :
    orderedResidualLeftMass C p.1 ≤ platformResidualRefinementMass C n p := by
  unfold platformResidualRefinementMass
  exact le_add_of_nonneg_right
    (mul_nonneg (C.weight_pos p.1).le
      (residualRefinementFraction_mem_Ico n p.2).1)
lemma platformResidualRefinementMass_lt_rightMass
    (C : ResidualConfiguration iota) (n : ℕ)
    (p : iota × Fin (n + 1)) :
    platformResidualRefinementMass C n p < orderedResidualRightMass C p.1 := by
  rw [orderedResidualRightMass_eq_left_add_weight]
  unfold platformResidualRefinementMass
  have hmul : C.weight p.1 * residualRefinementFraction n p.2 <
      C.weight p.1 * 1 :=
    mul_lt_mul_of_pos_left
      (residualRefinementFraction_mem_Ico n p.2).2 (C.weight_pos p.1)
  linarith
lemma platformResidualRefinementMass_mem_Icc
    (C : ResidualConfiguration iota) (n : ℕ)
    (p : iota × Fin (n + 1)) :
    platformResidualRefinementMass C n p ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact (orderedResidualLeftMass_mem_Icc C p.1).1.trans
      (orderedResidualLeftMass_le_refinementMass C n p)
  · exact (platformResidualRefinementMass_lt_rightMass C n p).le.trans
      (orderedResidualRightMass_mem_Icc C p.1).2
def platformResidualRefinementReference
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ)
    (p : iota × Fin (n + 1)) : ℝ :=
  platformAngularDistance a
    (platformReferenceCut k a hk ha ha2 hthreshold
      ⟨platformResidualRefinementMass C n p,
        platformResidualRefinementMass_mem_Icc C n p⟩)
lemma platformResidualRefinementReference_mem_Icc
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ)
    (p : iota × Fin (n + 1)) :
    platformResidualRefinementReference C k a hk ha ha2 hthreshold n p ∈
      Icc a 2 := by
  apply platformAngularDistance_mem_Icc ha2.le
  exact platformReferenceCut_mem_Icc k a hk ha ha2 hthreshold _
theorem platformResidualRefinementReference_mem_positiveCoordinates
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ) :
    platformResidualRefinementReference C k a hk ha ha2 hthreshold n ∈
      positiveCoordinates (iota × Fin (n + 1)) := by
  intro p
  exact ha.trans_le
    (platformResidualRefinementReference_mem_Icc
      C k a hk ha ha2 hthreshold n p).1
lemma platformResidualBlockLeft_le_refinementCut
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ)
    (p : iota × Fin (n + 1)) :
    platformResidualBlockLeft C k a hk ha ha2 hthreshold p.1 ≤
      platformReferenceCut k a hk ha ha2 hthreshold
        ⟨platformResidualRefinementMass C n p,
          platformResidualRefinementMass_mem_Icc C n p⟩ := by
  exact (platformReferenceCut_strictMono k a hk ha ha2 hthreshold).monotone
    (orderedResidualLeftMass_le_refinementMass C n p)
lemma refinementCut_lt_platformResidualBlockRight
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ)
    (p : iota × Fin (n + 1)) :
    platformReferenceCut k a hk ha ha2 hthreshold
        ⟨platformResidualRefinementMass C n p,
          platformResidualRefinementMass_mem_Icc C n p⟩ <
      platformResidualBlockRight C k a hk ha ha2 hthreshold p.1 := by
  exact platformReferenceCut_strictMono k a hk ha ha2 hthreshold
    (platformResidualRefinementMass_lt_rightMass C n p)
end
end Erdos1038
end
section
open Set
namespace Erdos1038
noncomputable section
def platformReferenceCumulativeMap
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    Icc (0 : ℝ) Real.pi → Icc (0 : ℝ) 1 :=
  fun theta ↦
    ⟨platformReferenceCumulative k a theta,
      platformReferenceCumulative_mem_Icc hk ha ha2 hthreshold theta.property⟩
def platformReferenceCutMap
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    Icc (0 : ℝ) 1 → Icc (0 : ℝ) Real.pi :=
  fun u ↦
    ⟨platformReferenceCut k a hk ha ha2 hthreshold u,
      platformReferenceCut_mem_Icc k a hk ha ha2 hthreshold u⟩
lemma platformReferenceCutMap_leftInverse
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    Function.LeftInverse
      (platformReferenceCutMap k a hk ha ha2 hthreshold)
      (platformReferenceCumulativeMap k a hk ha ha2 hthreshold) := by
  intro theta
  apply Subtype.ext
  apply (platformReferenceCumulative_strictMonoOn hk ha ha2 hthreshold).injOn
  · exact (platformReferenceCutMap k a hk ha ha2 hthreshold
      (platformReferenceCumulativeMap k a hk ha ha2 hthreshold theta)).property
  · exact theta.property
  · change platformReferenceCumulative k a
        (platformReferenceCut k a hk ha ha2 hthreshold
          (platformReferenceCumulativeMap k a hk ha ha2 hthreshold theta)) =
      platformReferenceCumulative k a theta
    exact platformReferenceCumulative_cut
      k a hk ha ha2 hthreshold
      (platformReferenceCumulativeMap k a hk ha ha2 hthreshold theta)
lemma platformReferenceCutMap_rightInverse
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    Function.RightInverse
      (platformReferenceCutMap k a hk ha ha2 hthreshold)
      (platformReferenceCumulativeMap k a hk ha ha2 hthreshold) := by
  intro u
  apply Subtype.ext
  exact platformReferenceCumulative_cut k a hk ha ha2 hthreshold u
def platformReferenceCumulativeEquiv
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    Icc (0 : ℝ) Real.pi ≃ Icc (0 : ℝ) 1 where
  toFun := platformReferenceCumulativeMap k a hk ha ha2 hthreshold
  invFun := platformReferenceCutMap k a hk ha ha2 hthreshold
  left_inv := platformReferenceCutMap_leftInverse
    k a hk ha ha2 hthreshold
  right_inv := platformReferenceCutMap_rightInverse
    k a hk ha ha2 hthreshold
theorem continuous_platformReferenceCumulativeMap
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    Continuous
      (platformReferenceCumulativeMap k a hk ha ha2 hthreshold) := by
  apply Continuous.subtype_mk
  exact continuousOn_iff_continuous_restrict.mp
    (continuous_platformReferenceCumulative k ha ha2.le)
def platformReferenceCumulativeHomeomorph
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    Icc (0 : ℝ) Real.pi ≃ₜ Icc (0 : ℝ) 1 :=
  Continuous.homeoOfEquivCompactToT2
    (f := platformReferenceCumulativeEquiv k a hk ha ha2 hthreshold) (by
      change Continuous
        (platformReferenceCumulativeMap k a hk ha ha2 hthreshold)
      exact continuous_platformReferenceCumulativeMap
        k a hk ha ha2 hthreshold)
theorem continuous_platformReferenceCutMap
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    Continuous (platformReferenceCutMap k a hk ha ha2 hthreshold) := by
  simpa only [platformReferenceCumulativeHomeomorph,
    platformReferenceCumulativeEquiv] using!
      (platformReferenceCumulativeHomeomorph
        k a hk ha ha2 hthreshold).continuous_invFun
def platformReferenceQuantile
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (u : Icc (0 : ℝ) 1) : ℝ :=
  platformAngularDistance a
    (platformReferenceCut k a hk ha ha2 hthreshold u)
theorem continuous_platformReferenceQuantile
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    Continuous (platformReferenceQuantile k a hk ha ha2 hthreshold) := by
  have hcut : Continuous
      (fun u ↦ (platformReferenceCutMap k a hk ha ha2 hthreshold u : ℝ)) :=
    continuous_subtype_val.comp
      (continuous_platformReferenceCutMap k a hk ha ha2 hthreshold)
  unfold platformReferenceQuantile platformAngularDistance
  exact continuous_const.sub
    (continuous_const.mul (Real.continuous_cos.comp hcut))
lemma platformReferenceQuantile_mem_Icc
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (u : Icc (0 : ℝ) 1) :
    platformReferenceQuantile k a hk ha ha2 hthreshold u ∈ Icc a 2 := by
  apply platformAngularDistance_mem_Icc ha2.le
  exact platformReferenceCut_mem_Icc k a hk ha ha2 hthreshold u
@[simp]
lemma platformReferenceQuantile_zero
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    platformReferenceQuantile k a hk ha ha2 hthreshold
      ⟨0, by constructor <;> norm_num⟩ = a := by
  unfold platformReferenceQuantile
  have hcut : platformReferenceCut k a hk ha ha2 hthreshold
      ⟨0, by constructor <;> norm_num⟩ = 0 := by
    apply (platformReferenceCumulative_strictMonoOn
      hk ha ha2 hthreshold).injOn
    · exact platformReferenceCut_mem_Icc k a hk ha ha2 hthreshold _
    · exact left_mem_Icc.mpr Real.pi_pos.le
    · simpa only [platformReferenceCumulative_zero] using!
        platformReferenceCumulative_cut k a hk ha ha2 hthreshold
          ⟨0, by constructor <;> norm_num⟩
  rw [hcut, platformAngularDistance_zero]
@[simp]
lemma platformReferenceQuantile_one
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    platformReferenceQuantile k a hk ha ha2 hthreshold
      ⟨1, by constructor <;> norm_num⟩ = 2 := by
  unfold platformReferenceQuantile
  have hcut : platformReferenceCut k a hk ha ha2 hthreshold
      ⟨1, by constructor <;> norm_num⟩ = Real.pi := by
    apply (platformReferenceCumulative_strictMonoOn
      hk ha ha2 hthreshold).injOn
    · exact platformReferenceCut_mem_Icc k a hk ha ha2 hthreshold _
    · exact right_mem_Icc.mpr Real.pi_pos.le
    · simpa only [platformReferenceCumulative_pi k ha ha2.le] using!
        platformReferenceCumulative_cut k a hk ha ha2 hthreshold
          ⟨1, by constructor <;> norm_num⟩
  rw [hcut, platformAngularDistance_pi]
end
end Erdos1038
end
section
open Filter MeasureTheory Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
def uniformLeftGridPoint (N j : ℕ) : ℝ :=
  j / N
def uniformLeftRiemannSum (f : ℝ → ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ j ∈ Finset.range N, f (uniformLeftGridPoint N j)
lemma uniformLeftGridPoint_zero (N : ℕ) :
    uniformLeftGridPoint N 0 = 0 := by
  simp [uniformLeftGridPoint]
lemma uniformLeftGridPoint_self {N : ℕ} (hN : 0 < N) :
    uniformLeftGridPoint N N = 1 := by
  simp [uniformLeftGridPoint, Nat.ne_of_gt hN]
lemma uniformLeftGridPoint_succ_sub
    {N j : ℕ} (hN : 0 < N) :
    uniformLeftGridPoint N (j + 1) - uniformLeftGridPoint N j =
      1 / (N : ℝ) := by
  unfold uniformLeftGridPoint
  push_cast
  field_simp [Nat.ne_of_gt hN]
  ring
lemma uniformLeftGridPoint_mem_Icc
    {N j : ℕ} (hN : 0 < N) (hj : j ≤ N) :
    uniformLeftGridPoint N j ∈ Icc (0 : ℝ) 1 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · exact div_nonneg (by positivity) hNr.le
  · rw [uniformLeftGridPoint, div_le_one hNr]
    exact_mod_cast hj
lemma uniformLeftGridPoint_mono
    {N i j : ℕ} (hN : 0 < N) (hij : i ≤ j) :
    uniformLeftGridPoint N i ≤ uniformLeftGridPoint N j := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  unfold uniformLeftGridPoint
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) hNr.le
theorem uniformLeftRiemannSum_sub_integral_eq
    (f : ℝ → ℝ) {N : ℕ} (hN : 0 < N)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    uniformLeftRiemannSum f N - (∫ x in (0 : ℝ)..1, f x) =
      ∑ j ∈ Finset.range N,
        ∫ x in uniformLeftGridPoint N j..
            uniformLeftGridPoint N (j + 1),
          (f (uniformLeftGridPoint N j) - f x) := by
  have hwhole : IntervalIntegrable f volume (0 : ℝ) 1 :=
    hf.intervalIntegrable_of_Icc zero_le_one
  have hcell (j : ℕ) (hj : j < N) : IntervalIntegrable f volume
      (uniformLeftGridPoint N j) (uniformLeftGridPoint N (j + 1)) := by
    apply hwhole.mono_set
    rw [uIcc_of_le zero_le_one,
      uIcc_of_le (uniformLeftGridPoint_mono hN (Nat.le_succ j))]
    exact Icc_subset_Icc
      (uniformLeftGridPoint_mem_Icc hN (Nat.le_of_lt hj)).1
      (uniformLeftGridPoint_mem_Icc hN (Nat.succ_le_iff.mpr hj)).2
  have hsumIntegral :
      ∑ j ∈ Finset.range N,
          ∫ x in uniformLeftGridPoint N j..
            uniformLeftGridPoint N (j + 1), f x =
        ∫ x in (0 : ℝ)..1, f x := by
    have hsum := intervalIntegral.sum_integral_adjacent_intervals
      (a := fun j ↦ uniformLeftGridPoint N j)
      (f := f) (μ := volume) (n := N) hcell
    simpa only [uniformLeftGridPoint_zero,
      uniformLeftGridPoint_self hN] using! hsum
  symm
  calc
    ∑ j ∈ Finset.range N,
          ∫ x in uniformLeftGridPoint N j..
              uniformLeftGridPoint N (j + 1),
            (f (uniformLeftGridPoint N j) - f x) =
        ∑ j ∈ Finset.range N,
          ((1 / (N : ℝ)) * f (uniformLeftGridPoint N j) -
            ∫ x in uniformLeftGridPoint N j..
              uniformLeftGridPoint N (j + 1), f x) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjN : j < N := Finset.mem_range.mp hj
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hcell j hjN), intervalIntegral.integral_const,
        uniformLeftGridPoint_succ_sub hN]
      simp only [smul_eq_mul]
    _ = (1 / (N : ℝ)) *
          ∑ j ∈ Finset.range N, f (uniformLeftGridPoint N j) -
        ∑ j ∈ Finset.range N,
          ∫ x in uniformLeftGridPoint N j..
            uniformLeftGridPoint N (j + 1), f x := by
      rw [Finset.sum_sub_distrib, Finset.mul_sum]
    _ = uniformLeftRiemannSum f N - (∫ x in (0 : ℝ)..1, f x) := by
      rw [hsumIntegral]
      rfl
theorem tendsto_uniformLeftRiemannSum
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    Tendsto (fun n : ℕ ↦ uniformLeftRiemannSum f (n + 1)) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rcases Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε) with
    ⟨δ, hδ, hmod⟩
  have hmesh : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < δ :=
    (tendsto_order.mp tendsto_one_div_add_atTop_nhds_zero_nat).2 δ hδ
  filter_upwards [hmesh] with n hn
  have hN : 0 < n + 1 := Nat.succ_pos n
  rw [Real.dist_eq, uniformLeftRiemannSum_sub_integral_eq f hN hf]
  calc
    |∑ j ∈ Finset.range (n + 1),
          ∫ x in uniformLeftGridPoint (n + 1) j..
              uniformLeftGridPoint (n + 1) (j + 1),
            (f (uniformLeftGridPoint (n + 1) j) - f x)| =
        ‖∑ j ∈ Finset.range (n + 1),
          ∫ x in uniformLeftGridPoint (n + 1) j..
              uniformLeftGridPoint (n + 1) (j + 1),
            (f (uniformLeftGridPoint (n + 1) j) - f x)‖ := by
      rw [Real.norm_eq_abs]
    _ ≤ ∑ j ∈ Finset.range (n + 1),
          ‖∫ x in uniformLeftGridPoint (n + 1) j..
              uniformLeftGridPoint (n + 1) (j + 1),
            (f (uniformLeftGridPoint (n + 1) j) - f x)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (n + 1),
          (ε / 2) * (1 / ((n + 1 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjN : j < n + 1 := Finset.mem_range.mp hj
      have hleft := uniformLeftGridPoint_mem_Icc hN (Nat.le_of_lt hjN)
      have hright := uniformLeftGridPoint_mem_Icc hN (Nat.succ_le_iff.mpr hjN)
      have hmono := uniformLeftGridPoint_mono hN (Nat.le_succ j)
      calc
        ‖∫ x in uniformLeftGridPoint (n + 1) j..
              uniformLeftGridPoint (n + 1) (j + 1),
            (f (uniformLeftGridPoint (n + 1) j) - f x)‖ ≤
            (ε / 2) *
              |uniformLeftGridPoint (n + 1) (j + 1) -
                uniformLeftGridPoint (n + 1) j| := by
          apply intervalIntegral.norm_integral_le_of_norm_le_const
          intro x hx
          rw [uIoc_of_le hmono] at hx
          have hxIcc : x ∈ Icc (0 : ℝ) 1 :=
            ⟨hleft.1.trans hx.1.le, hx.2.trans hright.2⟩
          have hdist : dist (uniformLeftGridPoint (n + 1) j) x < δ := by
            rw [Real.dist_eq, abs_sub_comm,
              abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
            calc
              x - uniformLeftGridPoint (n + 1) j ≤
                  uniformLeftGridPoint (n + 1) (j + 1) -
                    uniformLeftGridPoint (n + 1) j := sub_le_sub_right hx.2 _
              _ = 1 / ((n + 1 : ℕ) : ℝ) :=
                uniformLeftGridPoint_succ_sub hN
              _ = 1 / ((n : ℝ) + 1) := by norm_num
              _ < δ := hn
          exact le_of_lt (by
            simpa [Real.dist_eq] using! hmod _ hleft _ hxIcc hdist)
        _ = (ε / 2) * (1 / ((n + 1 : ℕ) : ℝ)) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hmono),
            uniformLeftGridPoint_succ_sub hN]
    _ = ε / 2 := by
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num [Nat.cast_add]
      field_simp
    _ < ε := half_lt_self hε
end
end Erdos1038
end
section
open scoped BigOperators
namespace Erdos1038
noncomputable section
theorem finite_platformDeficitBlock_strict_reduction
    {iota : Type*} [Fintype iota] [Nonempty iota]
    (left right targetRadius : iota → ℝ)
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff M0 L R0 : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : ∀ i, 0 ≤ left i) (hlr : ∀ i, left i < right i)
    (hright : ∀ i, right i ≤ Real.pi)
    (hTargetRadius : ∀ i, 0 < targetRadius i)
    (hAdjointMassSum :
      ∑ i, platformAdjointIntervalMass
        a xMinus xPlus sigmaMinus sigmaPlus (left i) (right i) = R0)
    (hmargin : ∀ i, 0 < circleBlockMargin
      (platformCapacity a) (platformAPi k a)
      (platformBPi a xMinus xPlus sigmaMinus sigmaPlus) Ceff
      (platformReferenceCircleRadius k a (left i) (right i))
      (platformAdjointCircleRadius a xMinus xPlus
        sigmaMinus sigmaPlus (left i) (right i)))
    (hcalibration :
      M0 + (Ceff - platformPotentialConstant k a) * R0 = L) :
    L < M0 + ∑ i, blockRadiusExpression
      (platformReferenceIntervalMass k a (left i) (right i))
      (platformAdjointIntervalMass a xMinus xPlus
        sigmaMinus sigmaPlus (left i) (right i))
      (platformPotentialConstant k a)
      (platformDeficitBlockEnergy k a xMinus xPlus
        sigmaMinus sigmaPlus (left i) (right i))
      (targetRadius i) := by
  apply finite_platformCircleBlock_strict_reduction
    left right
    (fun i ↦ platformDeficitBlockEnergy k a xMinus xPlus
      sigmaMinus sigmaPlus (left i) (right i))
    targetRadius hk ha ha2 hthreshold hxMinus hxPlus
      hsigmaMinus hsigmaPlus hleft hlr hright hTargetRadius
      hAdjointMassSum
  · intro i
    exact circleSelfEnergy_add_gap_le_platformDeficitBlockEnergy_div
      hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
        (hleft i) (hlr i) (hright i)
  · exact hmargin
  · exact hcalibration
theorem finite_platformDeficitBlock_strict_reduction_of_constantEdgeCalibration
    {iota : Type*} [Fintype iota] [Nonempty iota]
    (left right targetRadius : iota → ℝ)
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff M0 L R0 : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : ∀ i, 0 ≤ left i) (hlr : ∀ i, left i < right i)
    (hright : ∀ i, right i ≤ Real.pi)
    (hTargetRadius : ∀ i, 0 < targetRadius i)
    (hAdjointMassSum :
      ∑ i, platformAdjointIntervalMass
        a xMinus xPlus sigmaMinus sigmaPlus (left i) (right i) = R0)
    (hcert : PlatformConstantEdgeCalibration
      k a xMinus xPlus sigmaMinus sigmaPlus Ceff)
    (hcalibration :
      M0 + (Ceff - platformPotentialConstant k a) * R0 = L) :
    L < M0 + ∑ i, blockRadiusExpression
      (platformReferenceIntervalMass k a (left i) (right i))
      (platformAdjointIntervalMass a xMinus xPlus
        sigmaMinus sigmaPlus (left i) (right i))
      (platformPotentialConstant k a)
      (platformDeficitBlockEnergy k a xMinus xPlus
        sigmaMinus sigmaPlus (left i) (right i))
      (targetRadius i) := by
  apply finite_platformDeficitBlock_strict_reduction
    left right targetRadius hk ha ha2 hthreshold hxMinus hxPlus
      hsigmaMinus hsigmaPlus hleft hlr hright hTargetRadius
      hAdjointMassSum
  · intro i
    exact platformCircleBlockMargin_pos_of_constantEdgeCalibration
      hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
        (hleft i) (hlr i) (hright i) hcert
  · exact hcalibration
theorem finite_platformDeficitBlock_strict_reduction_of_affineCalibration
    {iota : Type*} [Fintype iota] [Nonempty iota]
    (left right targetRadius : iota → ℝ)
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff M0 L R0 : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : ∀ i, 0 ≤ left i) (hlr : ∀ i, left i < right i)
    (hright : ∀ i, right i ≤ Real.pi)
    (hTargetRadius : ∀ i, 0 < targetRadius i)
    (hAdjointMassSum :
      ∑ i, platformAdjointIntervalMass
        a xMinus xPlus sigmaMinus sigmaPlus (left i) (right i) = R0)
    (hcert : PlatformAffineCalibration
      k a xMinus xPlus sigmaMinus sigmaPlus Ceff)
    (hcalibration :
      M0 + (Ceff - platformPotentialConstant k a) * R0 = L) :
    L < M0 + ∑ i, blockRadiusExpression
      (platformReferenceIntervalMass k a (left i) (right i))
      (platformAdjointIntervalMass a xMinus xPlus
        sigmaMinus sigmaPlus (left i) (right i))
      (platformPotentialConstant k a)
      (platformDeficitBlockEnergy k a xMinus xPlus
        sigmaMinus sigmaPlus (left i) (right i))
      (targetRadius i) := by
  apply finite_platformDeficitBlock_strict_reduction
    left right targetRadius hk ha ha2 hthreshold hxMinus hxPlus
      hsigmaMinus hsigmaPlus hleft hlr hright hTargetRadius
      hAdjointMassSum
  · intro i
    exact platformCircleBlockMargin_pos_of_affineCalibration
      hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
        (hleft i) (hlr i) (hright i) hcert
  · exact hcalibration
theorem finite_platformDeficitBlock_strict_reduction_of_terminalCalibration
    {iota : Type*} [Fintype iota] [Nonempty iota]
    (left right targetRadius : iota → ℝ)
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff M0 L R0 : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hleft : ∀ i, 0 ≤ left i) (hlr : ∀ i, left i < right i)
    (hright : ∀ i, right i ≤ Real.pi)
    (hTargetRadius : ∀ i, 0 < targetRadius i)
    (hAdjointMassSum :
      ∑ i, platformAdjointIntervalMass
        a xMinus xPlus sigmaMinus sigmaPlus (left i) (right i) = R0)
    (hcert : PlatformTerminalCalibration
      k a xMinus xPlus sigmaMinus sigmaPlus Ceff)
    (hcalibration :
      M0 + (Ceff - platformPotentialConstant k a) * R0 = L) :
    L < M0 + ∑ i, blockRadiusExpression
      (platformReferenceIntervalMass k a (left i) (right i))
      (platformAdjointIntervalMass a xMinus xPlus
        sigmaMinus sigmaPlus (left i) (right i))
      (platformPotentialConstant k a)
      (platformDeficitBlockEnergy k a xMinus xPlus
        sigmaMinus sigmaPlus (left i) (right i))
      (targetRadius i) := by
  apply finite_platformDeficitBlock_strict_reduction
    left right targetRadius hk ha ha2 hthreshold hxMinus hxPlus
      hsigmaMinus hsigmaPlus hleft hlr hright hTargetRadius
      hAdjointMassSum
  · intro i
    exact platformCircleBlockMargin_pos_of_terminalCalibration
      hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
        (hleft i) (hlr i) (hright i) hcert
  · exact hcalibration
end
end Erdos1038
end
section
open Set
open scoped BigOperators
namespace Erdos1038
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
theorem orderedResidual_platformDeficitBlock_strict_reduction
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff M0 L : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hmargin : ∀ i, 0 < circleBlockMargin
      (platformCapacity a) (platformAPi k a)
      (platformBPi a xMinus xPlus sigmaMinus sigmaPlus) Ceff
      (platformReferenceCircleRadius k a
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
      (platformAdjointCircleRadius a xMinus xPlus sigmaMinus sigmaPlus
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i)))
    (hcalibration :
      M0 + (Ceff - platformPotentialConstant k a) *
          platformAdjointMass a xMinus xPlus sigmaMinus sigmaPlus = L) :
    L < M0 + ∑ i, blockRadiusExpression
      (C.weight i)
      (platformAdjointIntervalMass a xMinus xPlus sigmaMinus sigmaPlus
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
      (platformPotentialConstant k a)
      (platformDeficitBlockEnergy k a xMinus xPlus sigmaMinus sigmaPlus
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
      (residualRadius C k i) := by
  classical
  have hindex : (Finset.univ : Finset ι).Nonempty := by
    apply Finset.nonempty_of_sum_ne_zero (f := C.weight)
    simp [C.sum_weight]
  letI : Nonempty ι := hindex.to_type
  have hstrict := finite_platformDeficitBlock_strict_reduction
    (fun i ↦ platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
    (fun i ↦ platformResidualBlockRight C k a hk ha ha2 hthreshold i)
    (fun i ↦ residualRadius C k i)
    hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
    (fun i ↦ (platformResidualBlockLeft_mem_Icc
      C k a hk ha ha2 hthreshold i).1)
    (fun i ↦ platformResidualBlockLeft_lt_right
      C k a hk ha ha2 hthreshold i)
    (fun i ↦ (platformResidualBlockRight_mem_Icc
      C k a hk ha ha2 hthreshold i).2)
    (fun i ↦ residualRadius_pos C k i)
    (sum_platformAdjointIntervalMass_residualBlocks
      C k a hk ha ha2 hthreshold xMinus xPlus sigmaMinus sigmaPlus
        hxMinus hxPlus)
    hmargin hcalibration
  simpa only [platformReferenceIntervalMass_residualBlock] using! hstrict
theorem orderedResidual_platformDeficitBlock_strict_reduction_of_constantEdgeCalibration
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff M0 L : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hcert : PlatformConstantEdgeCalibration
      k a xMinus xPlus sigmaMinus sigmaPlus Ceff)
    (hcalibration :
      M0 + (Ceff - platformPotentialConstant k a) *
          platformAdjointMass a xMinus xPlus sigmaMinus sigmaPlus = L) :
    L < M0 + ∑ i, blockRadiusExpression
      (C.weight i)
      (platformAdjointIntervalMass a xMinus xPlus sigmaMinus sigmaPlus
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
      (platformPotentialConstant k a)
      (platformDeficitBlockEnergy k a xMinus xPlus sigmaMinus sigmaPlus
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
      (residualRadius C k i) := by
  apply orderedResidual_platformDeficitBlock_strict_reduction C
    hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
  · intro i
    exact platformCircleBlockMargin_pos_of_constantEdgeCalibration
      hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
      (platformResidualBlockLeft_mem_Icc
        C k a hk ha ha2 hthreshold i).1
      (platformResidualBlockLeft_lt_right
        C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight_mem_Icc
        C k a hk ha ha2 hthreshold i).2 hcert
  · exact hcalibration
theorem orderedResidual_platformDeficitBlock_strict_reduction_of_affineCalibration
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff M0 L : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hcert : PlatformAffineCalibration
      k a xMinus xPlus sigmaMinus sigmaPlus Ceff)
    (hcalibration :
      M0 + (Ceff - platformPotentialConstant k a) *
          platformAdjointMass a xMinus xPlus sigmaMinus sigmaPlus = L) :
    L < M0 + ∑ i, blockRadiusExpression
      (C.weight i)
      (platformAdjointIntervalMass a xMinus xPlus sigmaMinus sigmaPlus
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
      (platformPotentialConstant k a)
      (platformDeficitBlockEnergy k a xMinus xPlus sigmaMinus sigmaPlus
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
      (residualRadius C k i) := by
  apply orderedResidual_platformDeficitBlock_strict_reduction C
    hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
  · intro i
    exact platformCircleBlockMargin_pos_of_affineCalibration
      hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
      (platformResidualBlockLeft_mem_Icc
        C k a hk ha ha2 hthreshold i).1
      (platformResidualBlockLeft_lt_right
        C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight_mem_Icc
        C k a hk ha ha2 hthreshold i).2 hcert
  · exact hcalibration
theorem orderedResidual_platformDeficitBlock_strict_reduction_of_terminalCalibration
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff M0 L : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hcert : PlatformTerminalCalibration
      k a xMinus xPlus sigmaMinus sigmaPlus Ceff)
    (hcalibration :
      M0 + (Ceff - platformPotentialConstant k a) *
          platformAdjointMass a xMinus xPlus sigmaMinus sigmaPlus = L) :
    L < M0 + ∑ i, blockRadiusExpression
      (C.weight i)
      (platformAdjointIntervalMass a xMinus xPlus sigmaMinus sigmaPlus
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
      (platformPotentialConstant k a)
      (platformDeficitBlockEnergy k a xMinus xPlus sigmaMinus sigmaPlus
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
      (residualRadius C k i) := by
  apply orderedResidual_platformDeficitBlock_strict_reduction C
    hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
  · intro i
    exact platformCircleBlockMargin_pos_of_terminalCalibration
      hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
      (platformResidualBlockLeft_mem_Icc
        C k a hk ha ha2 hthreshold i).1
      (platformResidualBlockLeft_lt_right
        C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight_mem_Icc
        C k a hk ha ha2 hthreshold i).2 hcert
  · exact hcalibration
end
end Erdos1038
end
section
open scoped BigOperators
namespace Erdos1038
noncomputable section
variable {ι : Type*} [Fintype ι] [LinearOrder ι]
def platformResidualTangentBlockTerm
    (C : ResidualConfiguration ι)
    (k a xMinus xPlus sigmaMinus sigmaPlus : ℝ)
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (i : ι) : ℝ :=
  let left := platformResidualBlockLeft C k a hk ha ha2 hthreshold i
  let right := platformResidualBlockRight C k a hk ha ha2 hthreshold i
  platformAdjointIntervalMass
      a xMinus xPlus sigmaMinus sigmaPlus left right *
      (-C.weight i * Real.log (residualRadius C k i) -
        platformPotentialConstant k a - C.weight i) +
    platformDeficitBlockEnergy
      k a xMinus xPlus sigmaMinus sigmaPlus left right
def PlatformResidualSupportingBound
    (C : ResidualConfiguration ι)
    (k a xMinus xPlus sigmaMinus sigmaPlus : ℝ)
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (M0 targetWidth : ℝ) : Prop :=
  M0 + ∑ i, platformResidualTangentBlockTerm C k a
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i ≤
    targetWidth
omit [LinearOrder ι] in
theorem neg_weight_mul_log_residualRadius_eq_background
    (C : ResidualConfiguration ι) (k : ℝ) (i : ι) :
    -C.weight i * Real.log (residualRadius C k i) =
      residualBackgroundAt C k i := by
  rw [log_residualRadius]
  field_simp [(C.weight_pos i).ne']
theorem platformResidualTangentBlockTerm_eq_background
    (C : ResidualConfiguration ι)
    (k a xMinus xPlus sigmaMinus sigmaPlus : ℝ)
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (i : ι) :
    platformResidualTangentBlockTerm C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i =
      let left := platformResidualBlockLeft C k a hk ha ha2 hthreshold i
      let right := platformResidualBlockRight C k a hk ha ha2 hthreshold i
      platformAdjointIntervalMass
          a xMinus xPlus sigmaMinus sigmaPlus left right *
          (residualBackgroundAt C k i -
            platformPotentialConstant k a - C.weight i) +
        platformDeficitBlockEnergy
          k a xMinus xPlus sigmaMinus sigmaPlus left right := by
  unfold platformResidualTangentBlockTerm
  rw [neg_weight_mul_log_residualRadius_eq_background]
theorem blockRadiusExpression_eq_tangentBlockTerm_add_radius
    (C : ResidualConfiguration ι)
    (k a xMinus xPlus sigmaMinus sigmaPlus : ℝ)
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (i : ι) :
    blockRadiusExpression
        (C.weight i)
        (platformAdjointIntervalMass a xMinus xPlus sigmaMinus sigmaPlus
          (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
          (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
        (platformPotentialConstant k a)
        (platformDeficitBlockEnergy k a xMinus xPlus sigmaMinus sigmaPlus
          (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
          (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
        (residualRadius C k i) =
      platformResidualTangentBlockTerm C k a
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i +
        2 * residualRadius C k i := by
  rfl
theorem sum_blockRadiusExpression_eq_tangent_add_twice_radiusSum
    (C : ResidualConfiguration ι)
    (k a xMinus xPlus sigmaMinus sigmaPlus M0 : ℝ)
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) :
    M0 + ∑ i, blockRadiusExpression
        (C.weight i)
        (platformAdjointIntervalMass a xMinus xPlus sigmaMinus sigmaPlus
          (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
          (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
        (platformPotentialConstant k a)
        (platformDeficitBlockEnergy k a xMinus xPlus sigmaMinus sigmaPlus
          (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
          (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
        (residualRadius C k i) =
      (M0 + ∑ i, platformResidualTangentBlockTerm C k a
        xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i) +
        2 * residualRadiusSum C k := by
  simp_rw [blockRadiusExpression_eq_tangentBlockTerm_add_radius
    C k a xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold residualRadiusSum
  ring
theorem orderedResidual_functional_strict_of_margin
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff M0 L targetWidth : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hmargin : ∀ i, 0 < circleBlockMargin
      (platformCapacity a) (platformAPi k a)
      (platformBPi a xMinus xPlus sigmaMinus sigmaPlus) Ceff
      (platformReferenceCircleRadius k a
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i))
      (platformAdjointCircleRadius a xMinus xPlus sigmaMinus sigmaPlus
        (platformResidualBlockLeft C k a hk ha ha2 hthreshold i)
        (platformResidualBlockRight C k a hk ha ha2 hthreshold i)))
    (hcalibration :
      M0 + (Ceff - platformPotentialConstant k a) *
          platformAdjointMass a xMinus xPlus sigmaMinus sigmaPlus = L)
    (hsupport : PlatformResidualSupportingBound C k a
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      M0 targetWidth) :
    L < targetWidth + 2 * residualRadiusSum C k := by
  have hstrict := orderedResidual_platformDeficitBlock_strict_reduction C
    hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
      hmargin hcalibration
  rw [sum_blockRadiusExpression_eq_tangent_add_twice_radiusSum
    C k a xMinus xPlus sigmaMinus sigmaPlus M0
      hk ha ha2 hthreshold] at hstrict
  unfold PlatformResidualSupportingBound at hsupport
  have hle :
      (M0 + ∑ i, platformResidualTangentBlockTerm C k a
          xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold i) +
          2 * residualRadiusSum C k ≤
        targetWidth + 2 * residualRadiusSum C k := by
    linarith
  exact hstrict.trans_le hle
theorem orderedResidual_functional_strict_of_constantEdgeCalibration
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff M0 L targetWidth : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hcert : PlatformConstantEdgeCalibration
      k a xMinus xPlus sigmaMinus sigmaPlus Ceff)
    (hcalibration :
      M0 + (Ceff - platformPotentialConstant k a) *
          platformAdjointMass a xMinus xPlus sigmaMinus sigmaPlus = L)
    (hsupport : PlatformResidualSupportingBound C k a
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      M0 targetWidth) :
    L < targetWidth + 2 * residualRadiusSum C k := by
  apply orderedResidual_functional_strict_of_margin C
    hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
  · intro i
    exact platformCircleBlockMargin_pos_of_constantEdgeCalibration
      hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
      (platformResidualBlockLeft_mem_Icc
        C k a hk ha ha2 hthreshold i).1
      (platformResidualBlockLeft_lt_right
        C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight_mem_Icc
        C k a hk ha ha2 hthreshold i).2 hcert
  · exact hcalibration
  · exact hsupport
theorem orderedResidual_functional_strict_of_affineCalibration
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff M0 L targetWidth : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hcert : PlatformAffineCalibration
      k a xMinus xPlus sigmaMinus sigmaPlus Ceff)
    (hcalibration :
      M0 + (Ceff - platformPotentialConstant k a) *
          platformAdjointMass a xMinus xPlus sigmaMinus sigmaPlus = L)
    (hsupport : PlatformResidualSupportingBound C k a
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      M0 targetWidth) :
    L < targetWidth + 2 * residualRadiusSum C k := by
  apply orderedResidual_functional_strict_of_margin C
    hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
  · intro i
    exact platformCircleBlockMargin_pos_of_affineCalibration
      hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
      (platformResidualBlockLeft_mem_Icc
        C k a hk ha ha2 hthreshold i).1
      (platformResidualBlockLeft_lt_right
        C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight_mem_Icc
        C k a hk ha ha2 hthreshold i).2 hcert
  · exact hcalibration
  · exact hsupport
theorem orderedResidual_functional_strict_of_terminalCalibration
    (C : ResidualConfiguration ι)
    {k a xMinus xPlus sigmaMinus sigmaPlus Ceff M0 L targetWidth : ℝ}
    (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (hxMinus : xMinus < a) (hxPlus : xPlus < a)
    (hsigmaMinus : 0 < sigmaMinus) (hsigmaPlus : 0 < sigmaPlus)
    (hcert : PlatformTerminalCalibration
      k a xMinus xPlus sigmaMinus sigmaPlus Ceff)
    (hcalibration :
      M0 + (Ceff - platformPotentialConstant k a) *
          platformAdjointMass a xMinus xPlus sigmaMinus sigmaPlus = L)
    (hsupport : PlatformResidualSupportingBound C k a
      xMinus xPlus sigmaMinus sigmaPlus hk ha ha2 hthreshold
      M0 targetWidth) :
    L < targetWidth + 2 * residualRadiusSum C k := by
  apply orderedResidual_functional_strict_of_margin C
    hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
  · intro i
    exact platformCircleBlockMargin_pos_of_terminalCalibration
      hk ha ha2 hthreshold hxMinus hxPlus hsigmaMinus hsigmaPlus
      (platformResidualBlockLeft_mem_Icc
        C k a hk ha ha2 hthreshold i).1
      (platformResidualBlockLeft_lt_right
        C k a hk ha ha2 hthreshold i)
      (platformResidualBlockRight_mem_Icc
        C k a hk ha ha2 hthreshold i).2 hcert
  · exact hcalibration
  · exact hsupport
end
end Erdos1038
end
section
open scoped ENNReal Real
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
def IsAdmissible (f : Polynomial ℝ) : Prop :=
  f.Monic ∧ f ≠ 1 ∧
    (f.roots.filter fun x => x ∈ Set.Icc (-1 : ℝ) 1).card = f.natDegree
abbrev AdmissiblePolynomial := {f : Polynomial ℝ // IsAdmissible f}
def sublevelSet (f : Polynomial ℝ) : Set ℝ := {x | |f.eval x| < 1}
def sublevelVolume (f : Polynomial ℝ) : ℝ≥0∞ := volume (sublevelSet f)
def infimumLength : ℝ≥0∞ :=
  ⨅ f : AdmissiblePolynomial, sublevelVolume f.1
def supremumLength : ℝ≥0∞ :=
  ⨆ f : AdmissiblePolynomial, sublevelVolume f.1
def qCeiling : ℝ := 3 - 2 * Real.sqrt 2
def H (q : ℝ) : ℝ := 2 * q / (1 + q) ^ 2
def s (q : ℝ) : ℝ := (1 - q) / (1 + q)
def A (q : ℝ) : ℝ := Real.log (H q) / Real.log q
def IsSoftRoot (q : ℝ) : Prop :=
  q ∈ Set.Ioo 0 qCeiling ∧ A q = s q
def qSoft : ℝ := sInf {q : ℝ | IsSoftRoot q}
def exteriorEquation (q u : ℝ) : Prop :=
  A q * Real.log ((u - q) / |1 - q * u|) = Real.log u
def uMinus (q : ℝ) : ℝ :=
  sInf {u : ℝ | q⁻¹ < u ∧ exteriorEquation q u}
def uPlus (q : ℝ) : ℝ :=
  if q = qSoft then 1 else
    sInf {u : ℝ | 1 < u ∧ u < q⁻¹ ∧ exteriorEquation q u}
def Lambda (q : ℝ) : ℝ :=
  H q * (uMinus q + (uMinus q)⁻¹ - uPlus q - (uPlus q)⁻¹)
def IsLambdaMinimizer (q : ℝ) : Prop :=
  q ∈ Set.Ioc 0 qSoft ∧
    ∀ r ∈ Set.Ioc 0 qSoft, Lambda q ≤ Lambda r
def qStar : ℝ := sInf {q : ℝ | IsLambdaMinimizer q}
def L : ℝ := Lambda qStar
end
end Erdos1038
end
section
open scoped ENNReal Real
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
namespace IsAdmissible
theorem monic {f : Polynomial ℝ} (hf : IsAdmissible f) : f.Monic :=
  hf.1
theorem ne_one {f : Polynomial ℝ} (hf : IsAdmissible f) : f ≠ 1 :=
  hf.2.1
theorem card_roots_eq_natDegree {f : Polynomial ℝ} (hf : IsAdmissible f) :
    f.roots.card = f.natDegree := by
  apply Nat.le_antisymm f.card_roots'
  rw [← hf.2.2]
  exact Multiset.card_le_card (Multiset.filter_le _ _)
theorem splits {f : Polynomial ℝ} (hf : IsAdmissible f) : f.Splits :=
  Polynomial.splits_iff_card_roots.mpr hf.card_roots_eq_natDegree
theorem root_mem_Icc {f : Polynomial ℝ} (hf : IsAdmissible f) {r : ℝ}
    (hr : r ∈ f.roots) : r ∈ Set.Icc (-1 : ℝ) 1 := by
  let p : ℝ → Prop := fun x ↦ x ∈ Set.Icc (-1 : ℝ) 1
  have hfilter : f.roots.filter p = f.roots := by
    apply Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _)
    rw [hf.card_roots_eq_natDegree, hf.2.2]
  exact (Multiset.filter_eq_self.mp hfilter) r hr
theorem eval_eq_prod_roots {f : Polynomial ℝ} (hf : IsAdmissible f) (x : ℝ) :
    f.eval x = (f.roots.map fun r ↦ x - r).prod :=
  hf.splits.eval_eq_prod_roots_of_monic hf.monic x
theorem abs_eval_eq_prod_abs_roots {f : Polynomial ℝ} (hf : IsAdmissible f) (x : ℝ) :
    |f.eval x| = (f.roots.map fun r ↦ |x - r|).prod := by
  rw [hf.eval_eq_prod_roots]
  induction f.roots using Multiset.induction_on with
  | empty => simp
  | cons r s ih => simp [ih, abs_mul]
end IsAdmissible
theorem isOpen_sublevelSet (f : Polynomial ℝ) : IsOpen (sublevelSet f) := by
  simpa only [sublevelSet] using! isOpen_lt f.continuous.abs continuous_const
theorem measurableSet_sublevelSet (f : Polynomial ℝ) : MeasurableSet (sublevelSet f) :=
  (isOpen_sublevelSet f).measurableSet
namespace IsAdmissible
theorem sublevelSet_subset_Ioo {f : Polynomial ℝ} (hf : IsAdmissible f) :
    sublevelSet f ⊆ Set.Ioo (-2 : ℝ) 2 := by
  intro x hx
  change |f.eval x| < 1 at hx
  constructor
  · by_contra hleft
    have hxle : x ≤ -2 := le_of_not_gt hleft
    have hone : 1 ≤ |f.eval x| := by
      rw [hf.abs_eval_eq_prod_abs_roots]
      apply Multiset.one_le_prod
      intro y hy
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
      have hrIcc := hf.root_mem_Icc hr
      rw [abs_of_nonpos (by linarith [hrIcc.1])]
      linarith [hrIcc.1]
    exact (not_lt_of_ge hone) hx
  · by_contra hright
    have hxge : 2 ≤ x := le_of_not_gt hright
    have hone : 1 ≤ |f.eval x| := by
      rw [hf.abs_eval_eq_prod_abs_roots]
      apply Multiset.one_le_prod
      intro y hy
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
      have hrIcc := hf.root_mem_Icc hr
      rw [abs_of_nonneg (by linarith [hrIcc.2])]
      linarith [hrIcc.2]
    exact (not_lt_of_ge hone) hx
theorem sublevelVolume_lt_top {f : Polynomial ℝ} (hf : IsAdmissible f) :
    sublevelVolume f < ⊤ := by
  exact (measure_mono hf.sublevelSet_subset_Ioo).trans_lt measure_Ioo_lt_top
end IsAdmissible
end
end Erdos1038
end
section
open scoped ENNReal Real
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
def empiricalPotential (f : Polynomial ℝ) (x : ℝ) : ℝ :=
  (f.natDegree : ℝ)⁻¹ *
    (f.roots.map fun r => Real.log |x - r|).sum
def potentialNegativeSet (f : Polynomial ℝ) : Set ℝ :=
  {x | empiricalPotential f x < 0}
def rootSet (f : Polynomial ℝ) : Set ℝ := ↑f.roots.toFinset
theorem mem_rootSet_iff {f : Polynomial ℝ} {x : ℝ} :
    x ∈ rootSet f ↔ x ∈ f.roots := by
  simp [rootSet]
theorem rootSet_finite (f : Polynomial ℝ) : (rootSet f).Finite :=
  f.roots.toFinset.finite_toSet
theorem volume_rootSet (f : Polynomial ℝ) : volume (rootSet f) = 0 :=
  (rootSet_finite f).measure_zero volume
theorem log_abs_eval_eq_sum_log_abs_roots {f : Polynomial ℝ}
    (hf : IsAdmissible f) {x : ℝ} (hx : x ∉ rootSet f) :
    Real.log |f.eval x| =
      (f.roots.map fun r => Real.log |x - r|).sum := by
  have hnonzero :
      ∀ y ∈ f.roots.map (fun r => |x - r|), y ≠ 0 := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
    rw [abs_ne_zero]
    intro hxr
    apply hx
    rw [mem_rootSet_iff]
    have heq : x = r := sub_eq_zero.mp hxr
    simpa [heq] using! hr
  have hlog := Real.log_multiset_prod hnonzero
  rw [← hf.abs_eval_eq_prod_abs_roots] at hlog
  simpa only [Multiset.map_map, Function.comp_apply] using! hlog
theorem empiricalPotential_neg_iff_sublevel {f : Polynomial ℝ}
    (hf : IsAdmissible f) {x : ℝ} (hx : x ∉ rootSet f) :
    empiricalPotential f x < 0 ↔ x ∈ sublevelSet f := by
  have hdegree : 0 < (f.natDegree : ℝ) := by
    exact_mod_cast hf.monic.natDegree_pos.mpr hf.ne_one
  have heval : f.eval x ≠ 0 := by
    rw [hf.eval_eq_prod_roots]
    apply Multiset.prod_ne_zero
    intro hmem
    obtain ⟨r, hr, hzero⟩ := Multiset.mem_map.mp hmem
    apply hx
    rw [mem_rootSet_iff]
    have : x = r := sub_eq_zero.mp hzero
    simpa [this] using! hr
  rw [empiricalPotential, ← log_abs_eval_eq_sum_log_abs_roots hf hx]
  have habspos : 0 < |f.eval x| := abs_pos.mpr heval
  have hinvpos : 0 < (f.natDegree : ℝ)⁻¹ := inv_pos.mpr hdegree
  rw [mul_neg_iff]
  simp only [hinvpos, true_and, not_lt_of_ge hinvpos.le, false_and,
    or_false]
  rw [Real.log_neg_iff habspos]
  rfl
theorem sublevelVolume_eq_volume_potentialNegativeSet {f : Polynomial ℝ}
    (hf : IsAdmissible f) :
    sublevelVolume f = volume (potentialNegativeSet f) := by
  rw [sublevelVolume]
  apply MeasureTheory.measure_congr
  have hae : ∀ᵐ x : ℝ ∂volume, x ∉ rootSet f := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_not] using! volume_rootSet f
  filter_upwards [hae] with x hx
  change (x ∈ sublevelSet f) ↔ (empiricalPotential f x < 0)
  exact (empiricalPotential_neg_iff_sublevel hf hx).symm
end
end Erdos1038
end
section
open Set Polynomial
namespace Erdos1038
noncomputable section
theorem frontier_sublevelSet_abs_eval_eq_one (f : Polynomial ℝ) :
    frontier (sublevelSet f) ⊆ {x | |f.eval x| = 1} := by
  intro x hx
  rw [frontier, (isOpen_sublevelSet f).interior_eq] at hx
  have hclosed : IsClosed {y : ℝ | |f.eval y| ≤ 1} :=
    isClosed_le f.continuous.abs continuous_const
  have hsubset : sublevelSet f ⊆ {y : ℝ | |f.eval y| ≤ 1} := by
    intro y hy
    change |f.eval y| < 1 at hy
    exact le_of_lt hy
  have hxle : |f.eval x| ≤ 1 := closure_minimal hsubset hclosed hx.1
  have hxge : 1 ≤ |f.eval x| := by
    apply le_of_not_gt
    intro h
    exact hx.2 h
  exact le_antisymm hxle hxge
theorem sq_sub_one_ne_zero {f : Polynomial ℝ} (hf : IsAdmissible f) :
    f ^ 2 - 1 ≠ 0 := by
  intro hzero
  have heq : f ^ 2 = 1 := sub_eq_zero.mp hzero
  have hdegree : (f ^ 2).natDegree = 2 * f.natDegree :=
    hf.monic.natDegree_pow 2
  rw [heq] at hdegree
  have hpos := hf.monic.natDegree_pos.mpr hf.ne_one
  simp at hdegree
  omega
theorem frontier_sublevelSet_subset_rootSet_sq_sub_one
    {f : Polynomial ℝ} (hf : IsAdmissible f) :
    frontier (sublevelSet f) ⊆ rootSet (f ^ 2 - 1) := by
  intro x hx
  have habs := frontier_sublevelSet_abs_eval_eq_one f hx
  rw [mem_rootSet_iff, Polynomial.mem_roots (sq_sub_one_ne_zero hf)]
  change (f ^ 2 - 1).eval x = 0
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one]
  have hsquare : (f.eval x) ^ 2 = 1 := by
    rw [← sq_abs, habs]
    norm_num
  linarith
theorem finite_frontier_sublevelSet {f : Polynomial ℝ}
    (hf : IsAdmissible f) :
    (frontier (sublevelSet f)).Finite :=
  (rootSet_finite (f ^ 2 - 1)).subset
    (frontier_sublevelSet_subset_rootSet_sq_sub_one hf)
end
end Erdos1038
end
section
namespace Erdos1038
open Set MeasureTheory
lemma interval_sublevel_contains_root {f : Polynomial ℝ} (hf : IsAdmissible f)
    {a b : ℝ} (hab : a < b) (ha : |f.eval a| = 1) (hb : |f.eval b| = 1)
    (hsub : Ioo a b ⊆ sublevelSet f) :
    ∃ r ∈ f.roots, r ∈ Ioo a b := by
  by_contra hnone
  push_neg at hnone
  let l : List ℝ := f.roots.toList
  have hlength : l.length = f.natDegree := by
    simp [l, hf.card_roots_eq_natDegree]
  have hnpos : 0 < l.length := by
    rw [hlength]
    exact hf.monic.natDegree_pos.mpr hf.ne_one
  let m : ℝ := (a + b) / 2
  have hm : m ∈ Ioo a b := by
    constructor <;> dsimp [m] <;> linarith
  have hroot (i : Fin l.length) : l[i.1] ∈ f.roots := by
    rw [← Multiset.mem_toList]
    change l[i.1] ∈ l
    exact List.getElem_mem i.isLt
  have hout (i : Fin l.length) : l[i.1] ≤ a ∨ b ≤ l[i.1] := by
    rcases le_or_gt l[i.1] a with h | h
    · exact Or.inl h
    · right
      exact le_of_not_gt fun hrb => hnone l[i.1] (hroot i) ⟨h, hrb⟩
  have hleftpos (i : Fin l.length) : 0 < |a - l[i.1]| * |b - l[i.1]| := by
    have hane : a - l[i.1] ≠ 0 := by
      intro hz
      have heq : a = l[i.1] := sub_eq_zero.mp hz
      have hzroot : f.eval l[i.1] = 0 := (Polynomial.mem_roots'.mp (hroot i)).2
      rw [← heq] at hzroot
      rw [hzroot] at ha
      norm_num at ha
    have hbne : b - l[i.1] ≠ 0 := by
      intro hz
      have heq : b = l[i.1] := sub_eq_zero.mp hz
      have hzroot : f.eval l[i.1] = 0 := (Polynomial.mem_roots'.mp (hroot i)).2
      rw [← heq] at hzroot
      rw [hzroot] at hb
      norm_num at hb
    exact mul_pos (abs_pos.mpr hane) (abs_pos.mpr hbne)
  have hpoint (i : Fin l.length) :
      |a - l[i.1]| * |b - l[i.1]| < |m - l[i.1]| ^ 2 := by
    have hformula :
        |a - l[i.1]| * |b - l[i.1]| = (a - l[i.1]) * (b - l[i.1]) := by
      rcases hout i with h | h
      · rw [abs_of_nonneg (sub_nonneg.mpr h),
          abs_of_nonneg (sub_nonneg.mpr (h.trans hab.le))]
      · rw [abs_of_nonpos (sub_nonpos.mpr (hab.le.trans h)),
          abs_of_nonpos (sub_nonpos.mpr h)]
        ring
    rw [hformula, sq_abs]
    dsimp [m]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hab)]
  have hprod :
      ∏ i : Fin l.length, (|a - l[i.1]| * |b - l[i.1]|) <
        ∏ i : Fin l.length, |m - l[i.1]| ^ 2 := by
    apply Finset.prod_lt_prod_of_nonempty₀
      (fun i _ => hleftpos i) (fun i _ => hpoint i)
    exact Finset.univ_nonempty_iff.mpr ⟨0, hnpos⟩
  have hprod_eval (x : ℝ) :
      (∏ i : Fin l.length, |x - l[i.1]|) = |f.eval x| := by
    rw [hf.abs_eval_eq_prod_abs_roots]
    have hprodlist :
        (∏ i : Fin l.length, |x - l[i.1]|) =
          (l.map fun r => |x - r|).prod := by
      simpa using! Fin.prod_univ_fun_getElem l (fun r : ℝ => |x - r|)
    rw [hprodlist]
    simp [l]
  rw [Finset.prod_mul_distrib, Finset.prod_pow] at hprod
  simp_rw [hprod_eval] at hprod
  rw [ha, hb, one_mul] at hprod
  have hmabs : |f.eval m| < 1 := hsub hm
  nlinarith [sq_nonneg (|f.eval m|), abs_nonneg (f.eval m)]
end Erdos1038
end
section
open Set Polynomial
namespace Erdos1038
noncomputable section
theorem eq_Ioo_sInf_sSup_of_isOpen_isConnected {s : Set ℝ}
    (ho : IsOpen s) (hc : IsConnected s) (hbelow : BddBelow s)
    (habove : BddAbove s) :
    s = Ioo (sInf s) (sSup s) := by
  apply Subset.antisymm
  · intro x hx
    have hlow : sInf s < x := by
      have hle : sInf s ≤ x := csInf_le hbelow hx
      apply lt_of_le_of_ne hle
      intro heq
      obtain ⟨l, u, hxl, hlu⟩ :=
        mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
      let y : ℝ := (l + x) / 2
      have hyI : y ∈ Ioo l u := by
        constructor
        · dsimp [y]
          linarith [hxl.1]
        · dsimp [y]
          linarith [hxl.1, hxl.2]
      have hy := hlu hyI
      have hinf : sInf s ≤ y := csInf_le hbelow hy
      rw [heq] at hinf
      dsimp [y] at hinf
      linarith [hxl.1]
    have hupp : x < sSup s := by
      have hle : x ≤ sSup s := le_csSup habove hx
      apply lt_of_le_of_ne hle
      intro heq
      obtain ⟨l, u, hxu, hlu⟩ :=
        mem_nhds_iff_exists_Ioo_subset.mp (ho.mem_nhds hx)
      let y : ℝ := (x + u) / 2
      have hyI : y ∈ Ioo l u := by
        constructor
        · dsimp [y]
          linarith [hxu.1, hxu.2]
        · dsimp [y]
          linarith [hxu.2]
      have hy := hlu hyI
      have hsup : y ≤ sSup s := le_csSup habove hy
      rw [← heq] at hsup
      dsimp [y] at hsup
      linarith [hxu.2]
    exact ⟨hlow, hupp⟩
  · exact hc.Ioo_csInf_csSup_subset hbelow habove
def sublevelComponent (f : Polynomial ℝ) (x : ℝ) : Set ℝ :=
  connectedComponentIn (sublevelSet f) x
theorem root_mem_sublevelSet {f : Polynomial ℝ}
    {r : ℝ} (hr : r ∈ f.roots) : r ∈ sublevelSet f := by
  have hz : f.eval r = 0 := (Polynomial.mem_roots'.mp hr).2
  change |f.eval r| < 1
  rw [hz]
  norm_num
theorem rootSet_subset_sublevelSet (f : Polynomial ℝ) :
    rootSet f ⊆ sublevelSet f := by
  intro r hr
  exact root_mem_sublevelSet (mem_rootSet_iff.mp hr)
theorem sublevelComponent_eq_Ioo {f : Polynomial ℝ} (hf : IsAdmissible f)
    {x : ℝ} (hx : x ∈ sublevelSet f) :
    sublevelComponent f x =
      Ioo (sInf (sublevelComponent f x)) (sSup (sublevelComponent f x)) := by
  apply eq_Ioo_sInf_sSup_of_isOpen_isConnected
  · exact (isOpen_sublevelSet f).connectedComponentIn
  · exact isConnected_connectedComponentIn_iff.mpr hx
  · refine ⟨-2, ?_⟩
    intro y hy
    exact (hf.sublevelSet_subset_Ioo
      (connectedComponentIn_subset (sublevelSet f) x hy)).1.le
  · refine ⟨2, ?_⟩
    intro y hy
    exact (hf.sublevelSet_subset_Ioo
      (connectedComponentIn_subset (sublevelSet f) x hy)).2.le
theorem sublevelComponent_sInf_not_mem {f : Polynomial ℝ}
    (hf : IsAdmissible f) {x : ℝ} (hx : x ∈ sublevelSet f) :
    sInf (sublevelComponent f x) ∉ sublevelSet f := by
  intro ha
  let a := sInf (sublevelComponent f x)
  let b := sSup (sublevelComponent f x)
  have hC := sublevelComponent_eq_Ioo hf hx
  have hC' : sublevelComponent f x = Ioo a b := by
    simpa only [a, b] using! hC
  have hxC : x ∈ sublevelComponent f x := mem_connectedComponentIn hx
  have hxI : x ∈ Ioo a b := hC' ▸ hxC
  have hinterval : Icc a x ⊆ sublevelSet f := by
    intro y hy
    rcases hy.1.eq_or_lt with rfl | hay
    · exact ha
    · exact connectedComponentIn_subset (sublevelSet f) x (by
        change y ∈ sublevelComponent f x
        rw [hC']
        exact ⟨hay, hy.2.trans_lt hxI.2⟩)
  have hsubset := isPreconnected_Icc.subset_connectedComponentIn
    (show x ∈ Icc a x by simp [hxI.1.le]) hinterval
  have haa : a ∈ sublevelComponent f x := hsubset (by simp [hxI.1.le])
  rw [hC'] at haa
  exact haa.1.false
theorem sublevelComponent_sSup_not_mem {f : Polynomial ℝ}
    (hf : IsAdmissible f) {x : ℝ} (hx : x ∈ sublevelSet f) :
    sSup (sublevelComponent f x) ∉ sublevelSet f := by
  intro hbmem
  let a := sInf (sublevelComponent f x)
  let b := sSup (sublevelComponent f x)
  have hC := sublevelComponent_eq_Ioo hf hx
  have hC' : sublevelComponent f x = Ioo a b := by
    simpa only [a, b] using! hC
  have hxC : x ∈ sublevelComponent f x := mem_connectedComponentIn hx
  have hxI : x ∈ Ioo a b := hC' ▸ hxC
  have hinterval : Icc x b ⊆ sublevelSet f := by
    intro y hy
    rcases hy.2.eq_or_lt with rfl | hyb
    · exact hbmem
    · exact connectedComponentIn_subset (sublevelSet f) x (by
        change y ∈ sublevelComponent f x
        rw [hC']
        exact ⟨hxI.1.trans_le hy.1, hyb⟩)
  have hsubset := isPreconnected_Icc.subset_connectedComponentIn
    (show x ∈ Icc x b by simp [hxI.2.le]) hinterval
  have hbb : b ∈ sublevelComponent f x := hsubset (by simp [hxI.2.le])
  rw [hC'] at hbb
  exact hbb.2.false
theorem sublevelComponent_endpoints_frontier {f : Polynomial ℝ}
    (hf : IsAdmissible f) {x : ℝ} (hx : x ∈ sublevelSet f) :
    sInf (sublevelComponent f x) ∈ frontier (sublevelSet f) ∧
      sSup (sublevelComponent f x) ∈ frontier (sublevelSet f) := by
  let a := sInf (sublevelComponent f x)
  let b := sSup (sublevelComponent f x)
  have hC := sublevelComponent_eq_Ioo hf hx
  have hC' : sublevelComponent f x = Ioo a b := by
    simpa only [a, b] using! hC
  have hxC : x ∈ sublevelComponent f x := mem_connectedComponentIn hx
  have hxI : x ∈ Ioo a b := hC' ▸ hxC
  have hsub : sublevelComponent f x ⊆ sublevelSet f :=
    connectedComponentIn_subset _ _
  have haclos : a ∈ closure (sublevelSet f) := by
    apply closure_mono hsub
    rw [hC', closure_Ioo (ne_of_lt (hxI.1.trans hxI.2))]
    exact ⟨le_rfl, hxI.1.le.trans hxI.2.le⟩
  have hbclos : b ∈ closure (sublevelSet f) := by
    apply closure_mono hsub
    rw [hC', closure_Ioo (ne_of_lt (hxI.1.trans hxI.2))]
    exact ⟨hxI.1.le.trans hxI.2.le, le_rfl⟩
  rw [frontier, (isOpen_sublevelSet f).interior_eq]
  constructor
  · exact ⟨haclos, sublevelComponent_sInf_not_mem hf hx⟩
  · exact ⟨hbclos, sublevelComponent_sSup_not_mem hf hx⟩
theorem sublevelComponent_contains_root {f : Polynomial ℝ}
    (hf : IsAdmissible f) {x : ℝ} (hx : x ∈ sublevelSet f) :
    ∃ r ∈ f.roots, r ∈ sublevelComponent f x := by
  let a := sInf (sublevelComponent f x)
  let b := sSup (sublevelComponent f x)
  have hC := sublevelComponent_eq_Ioo hf hx
  have hC' : sublevelComponent f x = Ioo a b := by
    simpa only [a, b] using! hC
  have hxC : x ∈ sublevelComponent f x := mem_connectedComponentIn hx
  have hxI : x ∈ Ioo a b := hC' ▸ hxC
  have hend := sublevelComponent_endpoints_frontier hf hx
  have ha := frontier_sublevelSet_abs_eval_eq_one f hend.1
  have hb := frontier_sublevelSet_abs_eval_eq_one f hend.2
  obtain ⟨r, hr, hrI⟩ := interval_sublevel_contains_root hf
    (show a < b from hxI.1.trans hxI.2) ha hb (by
      rw [← hC']
      exact connectedComponentIn_subset _ _)
  exact ⟨r, hr, by rw [hC']; exact hrI⟩
def sublevelComponentFamily (f : Polynomial ℝ) : Set (Set ℝ) :=
  (fun x ↦ sublevelComponent f x) '' sublevelSet f
theorem sublevelComponentFamily_eq_image_rootSet {f : Polynomial ℝ}
    (hf : IsAdmissible f) :
    sublevelComponentFamily f =
      (fun r ↦ sublevelComponent f r) '' rootSet f := by
  ext C
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨r, hr, hrC⟩ := sublevelComponent_contains_root hf hx
    refine ⟨r, mem_rootSet_iff.mpr hr, ?_⟩
    exact (connectedComponentIn_eq hrC).symm
  · rintro ⟨r, hr, rfl⟩
    exact ⟨r, rootSet_subset_sublevelSet f hr, rfl⟩
theorem finite_sublevelComponentFamily {f : Polynomial ℝ}
    (hf : IsAdmissible f) : (sublevelComponentFamily f).Finite := by
  rw [sublevelComponentFamily_eq_image_rootSet hf]
  exact (rootSet_finite f).image _
theorem sublevelSet_eq_biUnion_components (f : Polynomial ℝ) :
    sublevelSet f = ⋃ C ∈ sublevelComponentFamily f, C := by
  apply Subset.antisymm
  · intro x hx
    exact mem_iUnion₂.mpr
      ⟨sublevelComponent f x, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
  · intro x hx
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hx
    obtain ⟨y, hy, rfl⟩ := hC
    exact connectedComponentIn_subset (sublevelSet f) y hxC
end
end Erdos1038
end
section
open scoped BigOperators
open Set
namespace Erdos1038
noncomputable section
def multisetBarycenter (s : Multiset ℝ) : ℝ :=
  s.sum / (s.card : ℝ)
lemma multisetBarycenter_mem_Ioo {s : Multiset ℝ} {a b : ℝ}
    (hs : s ≠ 0) (hmem : ∀ r ∈ s, r ∈ Set.Ioo a b) :
    multisetBarycenter s ∈ Set.Ioo a b := by
  have hcard : 0 < (s.card : ℝ) := by
    exact_mod_cast (Multiset.card_pos.mpr hs)
  have hlo := Multiset.sum_lt_sum_of_nonempty hs
    (fun r hr ↦ (hmem r hr).1 : ∀ r ∈ s, a < r)
  have hhi := Multiset.sum_lt_sum_of_nonempty hs
    (fun r hr ↦ (hmem r hr).2 : ∀ r ∈ s, r < b)
  have hlo' : (s.card : ℝ) * a < s.sum := by
    simpa [nsmul_eq_mul] using! hlo
  have hhi' : s.sum < (s.card : ℝ) * b := by
    simpa [nsmul_eq_mul] using! hhi
  constructor
  · rw [multisetBarycenter, lt_div_iff₀ hcard]
    nlinarith
  · rw [multisetBarycenter, div_lt_iff₀ hcard]
    simpa [mul_comm] using! hhi'
lemma sum_log_le_card_mul_log_average {s : Multiset ℝ}
    (hs : s ≠ 0) (hpos : ∀ y ∈ s, 0 < y) :
    (s.map Real.log).sum ≤
      (s.card : ℝ) * Real.log (s.sum / (s.card : ℝ)) := by
  let l : List ℝ := s.toList
  let w : Fin l.length → ℝ := fun _ ↦ (l.length : ℝ)⁻¹
  let p : Fin l.length → ℝ := fun i ↦ l[i.1]
  have hlength : 0 < l.length := by
    simpa [l] using! Multiset.card_pos.mpr hs
  have hlength_real : 0 < (l.length : ℝ) := by exact_mod_cast hlength
  have hw : ∀ i ∈ (Finset.univ : Finset (Fin l.length)), 0 ≤ w i := by
    intro i hi
    exact (inv_pos.mpr hlength_real).le
  have hwsum : ∑ i, w i = 1 := by
    simp [w, hlength.ne']
  have hp : ∀ i ∈ (Finset.univ : Finset (Fin l.length)), p i ∈ Set.Ioi (0 : ℝ) := by
    intro i hi
    change 0 < l[i.1]
    apply hpos
    rw [← Multiset.mem_toList]
    change l[i.1] ∈ l
    exact List.getElem_mem i.isLt
  have hjensen := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := (Finset.univ : Finset (Fin l.length)))
    (w := w) (p := p) hw hwsum hp
  have hscaled :
      (s.map Real.log).sum / (s.card : ℝ) ≤
        Real.log (s.sum / (s.card : ℝ)) := by
    simpa [l, w, p, div_eq_mul_inv, ← Finset.mul_sum, mul_comm] using! hjensen
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt (by
    exact_mod_cast (Multiset.card_pos.mpr hs))
  calc
    (s.map Real.log).sum =
        (s.card : ℝ) * ((s.map Real.log).sum / (s.card : ℝ)) := by
      field_simp [hcard_ne]
    _ ≤ (s.card : ℝ) * Real.log (s.sum / (s.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hscaled (Nat.cast_nonneg _)
private lemma sum_map_sub_const_BarycentricCollapse (s : Multiset ℝ) (x : ℝ) :
    (s.map fun r ↦ r - x).sum = s.sum - (s.card : ℝ) * x := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons r s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
        Nat.cast_add, Nat.cast_one, ih]
      ring
private lemma sum_map_const_sub (s : Multiset ℝ) (x : ℝ) :
    (s.map fun r ↦ x - r).sum = (s.card : ℝ) * x - s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons r s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons,
        Nat.cast_add, Nat.cast_one, ih]
      ring
lemma average_abs_sub_eq_abs_sub_barycenter_of_le {s : Multiset ℝ}
    {a b x : ℝ} (hs : s ≠ 0) (hmem : ∀ r ∈ s, r ∈ Set.Ioo a b)
    (hx : x ≤ a) :
    (s.map fun r ↦ |x - r|).sum / (s.card : ℝ) =
      |x - multisetBarycenter s| := by
  have hbary := multisetBarycenter_mem_Ioo hs hmem
  have hmap :
      (s.map fun r ↦ |x - r|) = s.map fun r ↦ r - x := by
    apply Multiset.map_congr rfl
    intro r hr
    calc
      |x - r| = -(x - r) := abs_of_nonpos (by linarith [(hmem r hr).1])
      _ = r - x := by ring
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt (by
    exact_mod_cast (Multiset.card_pos.mpr hs))
  rw [hmap, sum_map_sub_const_BarycentricCollapse, abs_of_nonpos]
  · rw [multisetBarycenter]
    field_simp [hcard_ne]
    ring
  · linarith [hbary.1]
lemma average_abs_sub_eq_abs_sub_barycenter_of_ge {s : Multiset ℝ}
    {a b x : ℝ} (hs : s ≠ 0) (hmem : ∀ r ∈ s, r ∈ Set.Ioo a b)
    (hx : b ≤ x) :
    (s.map fun r ↦ |x - r|).sum / (s.card : ℝ) =
      |x - multisetBarycenter s| := by
  have hbary := multisetBarycenter_mem_Ioo hs hmem
  have hmap :
      (s.map fun r ↦ |x - r|) = s.map fun r ↦ x - r := by
    apply Multiset.map_congr rfl
    intro r hr
    exact abs_of_nonneg (by linarith [(hmem r hr).2])
  have hcard_ne : (s.card : ℝ) ≠ 0 := ne_of_gt (by
    exact_mod_cast (Multiset.card_pos.mpr hs))
  rw [hmap, sum_map_const_sub, abs_of_nonneg]
  · rw [multisetBarycenter]
    field_simp [hcard_ne]
  · linarith [hbary.2]
lemma sum_log_abs_sub_le_card_mul_log_abs_sub_barycenter_of_le
    {s : Multiset ℝ} {a b x : ℝ} (hs : s ≠ 0)
    (hmem : ∀ r ∈ s, r ∈ Set.Ioo a b) (hx : x ≤ a) :
    (s.map fun r ↦ Real.log |x - r|).sum ≤
      (s.card : ℝ) * Real.log |x - multisetBarycenter s| := by
  have hd_ne : (s.map fun r ↦ |x - r|) ≠ 0 := by
    simpa using! hs
  have hd_pos : ∀ y ∈ (s.map fun r ↦ |x - r|), 0 < y := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
    rw [abs_pos]
    have : x < r := hx.trans_lt (hmem r hr).1
    exact sub_ne_zero.mpr this.ne
  have hjensen := sum_log_le_card_mul_log_average hd_ne hd_pos
  rw [Multiset.card_map,
    average_abs_sub_eq_abs_sub_barycenter_of_le hs hmem hx] at hjensen
  simpa only [Multiset.map_map, Function.comp_apply] using! hjensen
lemma sum_log_abs_sub_le_card_mul_log_abs_sub_barycenter_of_ge
    {s : Multiset ℝ} {a b x : ℝ} (hs : s ≠ 0)
    (hmem : ∀ r ∈ s, r ∈ Set.Ioo a b) (hx : b ≤ x) :
    (s.map fun r ↦ Real.log |x - r|).sum ≤
      (s.card : ℝ) * Real.log |x - multisetBarycenter s| := by
  have hd_ne : (s.map fun r ↦ |x - r|) ≠ 0 := by
    simpa using! hs
  have hd_pos : ∀ y ∈ (s.map fun r ↦ |x - r|), 0 < y := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
    rw [abs_pos]
    have : r < x := (hmem r hr).2.trans_le hx
    exact sub_ne_zero.mpr this.ne'
  have hjensen := sum_log_le_card_mul_log_average hd_ne hd_pos
  rw [Multiset.card_map,
    average_abs_sub_eq_abs_sub_barycenter_of_ge hs hmem hx] at hjensen
  simpa only [Multiset.map_map, Function.comp_apply] using! hjensen
lemma sum_log_abs_sub_le_card_mul_log_abs_sub_barycenter
    {s : Multiset ℝ} {a b x : ℝ} (hs : s ≠ 0)
    (hmem : ∀ r ∈ s, r ∈ Set.Ioo a b)
    (hx : x ≤ a ∨ b ≤ x) :
    (s.map fun r ↦ Real.log |x - r|).sum ≤
      (s.card : ℝ) * Real.log |x - multisetBarycenter s| := by
  rcases hx with hx | hx
  · exact sum_log_abs_sub_le_card_mul_log_abs_sub_barycenter_of_le hs hmem hx
  · exact sum_log_abs_sub_le_card_mul_log_abs_sub_barycenter_of_ge hs hmem hx
lemma average_log_abs_sub_le_log_abs_sub_barycenter
    {s : Multiset ℝ} {a b x : ℝ} (hs : s ≠ 0)
    (hmem : ∀ r ∈ s, r ∈ Set.Ioo a b)
    (hx : x ≤ a ∨ b ≤ x) :
    (s.map fun r ↦ Real.log |x - r|).sum / (s.card : ℝ) ≤
      Real.log |x - multisetBarycenter s| := by
  have hcard : 0 < (s.card : ℝ) := by
    exact_mod_cast (Multiset.card_pos.mpr hs)
  rw [div_le_iff₀ hcard]
  simpa [mul_comm] using!
    sum_log_abs_sub_le_card_mul_log_abs_sub_barycenter hs hmem hx
end
end Erdos1038
end
section
open scoped BigOperators ENNReal Real
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
def componentRootMultiset (f : Polynomial ℝ) (r : ℝ) : Multiset ℝ :=
  by
    classical
    exact f.roots.filter fun t ↦ sublevelComponent f t = sublevelComponent f r
def componentBarycenter (f : Polynomial ℝ) (r : ℝ) : ℝ :=
  multisetBarycenter (componentRootMultiset f r)
def atomizedRootMultiset (f : Polynomial ℝ) : Multiset ℝ :=
  f.roots.map (componentBarycenter f)
def atomizedPolynomial (f : Polynomial ℝ) : Polynomial ℝ :=
  ((atomizedRootMultiset f).map fun c ↦ X - C c).prod
def rootComponentFinset (f : Polynomial ℝ) : Finset (Set ℝ) := by
  classical
  exact (f.roots.map (sublevelComponent f)).toFinset
def rootsInOldComponent (f : Polynomial ℝ) (D : Set ℝ) : Multiset ℝ := by
  classical
  exact f.roots.filter fun r ↦ sublevelComponent f r = D
@[simp]
lemma mem_rootComponentFinset {f : Polynomial ℝ} {D : Set ℝ} :
    D ∈ rootComponentFinset f ↔
      ∃ r ∈ f.roots, sublevelComponent f r = D := by
  classical
  simp [rootComponentFinset]
theorem coe_rootComponentFinset {f : Polynomial ℝ} (hf : IsAdmissible f) :
    (rootComponentFinset f : Set (Set ℝ)) = sublevelComponentFamily f := by
  rw [sublevelComponentFamily_eq_image_rootSet hf]
  ext D
  simp [mem_rootSet_iff]
@[simp]
lemma mem_componentRootMultiset {f : Polynomial ℝ} {r t : ℝ} :
    t ∈ componentRootMultiset f r ↔
      t ∈ f.roots ∧ sublevelComponent f t = sublevelComponent f r := by
  classical
  simp [componentRootMultiset]
lemma componentRootMultiset_ne_zero {f : Polynomial ℝ} {r : ℝ}
    (hr : r ∈ f.roots) : componentRootMultiset f r ≠ 0 := by
  intro hzero
  have hr' : r ∈ componentRootMultiset f r :=
    mem_componentRootMultiset.mpr ⟨hr, rfl⟩
  rw [hzero] at hr'
  simp at hr'
lemma componentRootMultiset_mem_component {f : Polynomial ℝ} {r t : ℝ}
    (ht : t ∈ componentRootMultiset f r) : t ∈ sublevelComponent f r := by
  have ht' := mem_componentRootMultiset.mp ht
  have hself : t ∈ sublevelComponent f t :=
    mem_connectedComponentIn (root_mem_sublevelSet ht'.1)
  rw [ht'.2] at hself
  exact hself
lemma componentBarycenter_mem_component {f : Polynomial ℝ}
    (hf : IsAdmissible f) {r : ℝ} (hr : r ∈ f.roots) :
    componentBarycenter f r ∈ sublevelComponent f r := by
  have hrE := root_mem_sublevelSet hr
  rw [sublevelComponent_eq_Ioo hf hrE]
  exact multisetBarycenter_mem_Ioo (componentRootMultiset_ne_zero hr) fun t ht ↦ by
    rw [← sublevelComponent_eq_Ioo hf hrE]
    exact componentRootMultiset_mem_component ht
lemma componentBarycenter_mem_sublevelSet {f : Polynomial ℝ}
    (hf : IsAdmissible f) {r : ℝ} (hr : r ∈ f.roots) :
    componentBarycenter f r ∈ sublevelSet f :=
  connectedComponentIn_subset _ _ (componentBarycenter_mem_component hf hr)
lemma multisetBarycenter_mem_Icc {s : Multiset ℝ} {a b : ℝ}
    (hs : s ≠ 0) (hmem : ∀ r ∈ s, r ∈ Icc a b) :
    multisetBarycenter s ∈ Icc a b := by
  have hcard : 0 < (s.card : ℝ) := by
    exact_mod_cast (Multiset.card_pos.mpr hs)
  constructor
  · rw [multisetBarycenter, le_div_iff₀ hcard]
    have hlo := Multiset.card_nsmul_le_sum
      (s := s) (a := a) (fun r hr ↦ (hmem r hr).1)
    simpa [nsmul_eq_mul, mul_comm] using! hlo
  · rw [multisetBarycenter, div_le_iff₀ hcard]
    have hhi := Multiset.sum_le_card_nsmul s b
      (fun r hr ↦ (hmem r hr).2)
    simpa [nsmul_eq_mul, mul_comm] using! hhi
lemma componentBarycenter_mem_Icc {f : Polynomial ℝ}
    (hf : IsAdmissible f) {r : ℝ} (hr : r ∈ f.roots) :
    componentBarycenter f r ∈ Icc (-1 : ℝ) 1 := by
  apply multisetBarycenter_mem_Icc (componentRootMultiset_ne_zero hr)
  intro t ht
  exact hf.root_mem_Icc (mem_componentRootMultiset.mp ht).1
lemma componentRootMultiset_eq_of_component_eq {f : Polynomial ℝ}
    {r s : ℝ} (h : sublevelComponent f r = sublevelComponent f s) :
    componentRootMultiset f r = componentRootMultiset f s := by
  classical
  simp [componentRootMultiset, h]
lemma componentBarycenter_eq_of_component_eq {f : Polynomial ℝ}
    {r s : ℝ} (h : sublevelComponent f r = sublevelComponent f s) :
    componentBarycenter f r = componentBarycenter f s := by
  rw [componentBarycenter, componentBarycenter,
    componentRootMultiset_eq_of_component_eq h]
lemma componentBarycenter_eq_of_mem_component {f : Polynomial ℝ}
    {r s : ℝ} (hs : s ∈ sublevelComponent f r) :
    componentBarycenter f r = componentBarycenter f s :=
  componentBarycenter_eq_of_component_eq (connectedComponentIn_eq hs)
lemma sublevelComponent_componentBarycenter {f : Polynomial ℝ}
    (hf : IsAdmissible f) {r : ℝ} (hr : r ∈ f.roots) :
    sublevelComponent f (componentBarycenter f r) = sublevelComponent f r := by
  exact (connectedComponentIn_eq (componentBarycenter_mem_component hf hr)).symm
lemma componentBarycenter_ne_of_component_ne {f : Polynomial ℝ}
    (hf : IsAdmissible f) {r s : ℝ} (hr : r ∈ f.roots)
    (hs : s ∈ f.roots)
    (h : sublevelComponent f r ≠ sublevelComponent f s) :
    componentBarycenter f r ≠ componentBarycenter f s := by
  intro heq
  apply h
  rw [← sublevelComponent_componentBarycenter hf hr,
    ← sublevelComponent_componentBarycenter hf hs, heq]
lemma componentBarycenter_mem_component_iff {f : Polynomial ℝ}
    (hf : IsAdmissible f) {r s : ℝ} (hs : s ∈ f.roots) :
    componentBarycenter f s ∈ sublevelComponent f r ↔
      sublevelComponent f s = sublevelComponent f r := by
  constructor
  · intro hmem
    have hrc : sublevelComponent f r =
        sublevelComponent f (componentBarycenter f s) :=
      connectedComponentIn_eq hmem
    rw [sublevelComponent_componentBarycenter hf hs] at hrc
    exact hrc.symm
  · intro hcomp
    rw [← hcomp]
    exact componentBarycenter_mem_component hf hs
def atomizedRootsInComponent (f : Polynomial ℝ) (r : ℝ) : Multiset ℝ := by
  classical
  exact (atomizedRootMultiset f).filter
    (fun c ↦ c ∈ sublevelComponent f r)
theorem atomizedRootMultiset_filter_component {f : Polynomial ℝ}
    (hf : IsAdmissible f) (r : ℝ) :
    atomizedRootsInComponent f r =
      Multiset.replicate (componentRootMultiset f r).card
        (componentBarycenter f r) := by
  classical
  rw [atomizedRootsInComponent, atomizedRootMultiset, Multiset.filter_map]
  have hfilter :
      f.roots.filter
          ((fun c ↦ c ∈ sublevelComponent f r) ∘ componentBarycenter f) =
        componentRootMultiset f r := by
    apply Multiset.filter_congr
    intro s hs
    exact componentBarycenter_mem_component_iff hf hs
  rw [hfilter, Multiset.eq_replicate]
  constructor
  · simp
  · intro c hc
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hc
    exact componentBarycenter_eq_of_component_eq
      (mem_componentRootMultiset.mp hs).2
@[simp]
theorem roots_atomizedPolynomial (f : Polynomial ℝ) :
    (atomizedPolynomial f).roots = atomizedRootMultiset f := by
  simp [atomizedPolynomial]
theorem atomizedPolynomial_monic (f : Polynomial ℝ) :
    (atomizedPolynomial f).Monic := by
  exact Polynomial.monic_multisetProd_X_sub_C (atomizedRootMultiset f)
@[simp]
lemma card_atomizedRootMultiset (f : Polynomial ℝ) :
    (atomizedRootMultiset f).card = f.roots.card := by
  simp [atomizedRootMultiset]
@[simp]
theorem natDegree_atomizedPolynomial (f : Polynomial ℝ) :
    (atomizedPolynomial f).natDegree = f.roots.card := by
  simp [atomizedPolynomial]
theorem natDegree_atomizedPolynomial_eq {f : Polynomial ℝ}
    (hf : IsAdmissible f) :
    (atomizedPolynomial f).natDegree = f.natDegree := by
  rw [natDegree_atomizedPolynomial, hf.card_roots_eq_natDegree]
theorem isAdmissible_atomizedPolynomial {f : Polynomial ℝ}
    (hf : IsAdmissible f) : IsAdmissible (atomizedPolynomial f) := by
  refine ⟨atomizedPolynomial_monic f, ?_, ?_⟩
  · intro hone
    have hzero : (atomizedPolynomial f).natDegree = 0 :=
      (atomizedPolynomial_monic f).natDegree_eq_zero.mpr hone
    rw [natDegree_atomizedPolynomial_eq hf] at hzero
    exact (hf.monic.natDegree_eq_zero.not.mpr hf.ne_one) hzero
  · rw [roots_atomizedPolynomial, natDegree_atomizedPolynomial_eq hf]
    have hfilter :
        (atomizedRootMultiset f).filter (fun x ↦ x ∈ Icc (-1 : ℝ) 1) =
          atomizedRootMultiset f := by
      apply Multiset.filter_eq_self.mpr
      intro c hc
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hc
      exact componentBarycenter_mem_Icc hf hr
    rw [hfilter, card_atomizedRootMultiset, hf.card_roots_eq_natDegree]
private lemma multiset_sum_fibers {α β : Type*} [DecidableEq β]
    (s : Multiset α)
    (κ : α → β) (w : α → ℝ) :
    ∑ c ∈ (s.map κ).toFinset,
        ((s.filter fun a ↦ κ a = c).map w).sum =
      (s.map w).sum := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      have hfiber (c : β) :
          (((a ::ₘ s).filter fun x ↦ κ x = c).map w).sum =
            (if κ a = c then w a else 0) +
              ((s.filter fun x ↦ κ x = c).map w).sum := by
        by_cases h : κ a = c <;> simp [h]
      simp only [Multiset.map_cons, Multiset.toFinset_cons, Multiset.sum_cons]
      calc
        ∑ c ∈ insert (κ a) (s.map κ).toFinset,
              (((a ::ₘ s).filter fun x ↦ κ x = c).map w).sum =
            ∑ c ∈ insert (κ a) (s.map κ).toFinset,
              ((if κ a = c then w a else 0) +
                ((s.filter fun x ↦ κ x = c).map w).sum) := by
          apply Finset.sum_congr rfl
          intro c hc
          exact hfiber c
        _ = w a + (s.map w).sum := by
          by_cases ha : κ a ∈ (s.map κ).toFinset
          · simp [Finset.sum_add_distrib, ha, ih]
          · have hnot : ∀ x ∈ s, κ x ≠ κ a := by
              intro x hx hxa
              apply ha
              have hxmap : κ x ∈ s.map κ :=
                Multiset.mem_map.mpr ⟨x, hx, rfl⟩
              have hxfin : κ x ∈ (s.map κ).toFinset := by
                simpa using! hxmap
              rwa [hxa] at hxfin
            have hzero : s.filter (fun x ↦ κ x = κ a) = 0 := by
              rw [Multiset.eq_zero_iff_forall_notMem]
              intro x hx
              exact hnot x (Multiset.mem_filter.mp hx).1
                (Multiset.mem_filter.mp hx).2
            simp [Finset.sum_add_distrib, ha, hzero, ih]
private lemma sum_root_component_fibers (f : Polynomial ℝ) (w : ℝ → ℝ) :
    ∑ D ∈ rootComponentFinset f,
        ((rootsInOldComponent f D).map w).sum = (f.roots.map w).sum := by
  classical
  simpa [rootComponentFinset, rootsInOldComponent] using!
    multiset_sum_fibers f.roots (sublevelComponent f) w
private lemma component_fiber_log_inequality {f : Polynomial ℝ}
    (hf : IsAdmissible f) {x : ℝ}
    (hx : x ∉ sublevelSet f) {D : Set ℝ}
    (hD : D ∈ rootComponentFinset f) :
    ((rootsInOldComponent f D).map fun r ↦ Real.log |x - r|).sum ≤
      ((rootsInOldComponent f D).map fun r ↦
        Real.log |x - componentBarycenter f r|).sum := by
  classical
  have hD' : D ∈ f.roots.map (sublevelComponent f) := by
    simpa [rootComponentFinset] using! hD
  obtain ⟨r, hr, hrD⟩ := Multiset.mem_map.mp hD'
  have hfiber :
      rootsInOldComponent f D = componentRootMultiset f r := by
    rw [rootsInOldComponent, componentRootMultiset]
    apply Multiset.filter_congr
    intro t ht
    rw [hrD]
  let a := sInf (sublevelComponent f r)
  let b := sSup (sublevelComponent f r)
  have hrE := root_mem_sublevelSet hr
  have hcomponent : sublevelComponent f r = Ioo a b := by
    simpa only [a, b] using! sublevelComponent_eq_Ioo hf hrE
  have hmem : ∀ t ∈ componentRootMultiset f r, t ∈ Ioo a b := by
    intro t ht
    rw [← hcomponent]
    exact componentRootMultiset_mem_component ht
  have hxnotI : x ∉ Ioo a b := by
    intro hxI
    apply hx
    have hxcomp : x ∈ sublevelComponent f r :=
      (Set.ext_iff.mp hcomponent x).mpr hxI
    exact connectedComponentIn_subset (sublevelSet f) r hxcomp
  have hxext : x ≤ a ∨ b ≤ x := by
    rcases not_and_or.mp hxnotI with hleft | hright
    · exact Or.inl (le_of_not_gt hleft)
    · exact Or.inr (le_of_not_gt hright)
  have hlocal := sum_log_abs_sub_le_card_mul_log_abs_sub_barycenter
    (componentRootMultiset_ne_zero hr) hmem hxext
  have hconstant :
      ((componentRootMultiset f r).map
          fun t ↦ Real.log |x - componentBarycenter f t|).sum =
        (componentRootMultiset f r).card *
          Real.log |x - componentBarycenter f r| := by
    have hmap :
        (componentRootMultiset f r).map
            (fun t ↦ Real.log |x - componentBarycenter f t|) =
          (componentRootMultiset f r).map
            (fun _ ↦ Real.log |x - componentBarycenter f r|) := by
      apply Multiset.map_congr rfl
      intro t ht
      rw [componentBarycenter_eq_of_component_eq
        (mem_componentRootMultiset.mp ht).2]
    rw [hmap]
    simp [nsmul_eq_mul]
  calc
    ((rootsInOldComponent f D).map fun t ↦ Real.log |x - t|).sum =
        ((componentRootMultiset f r).map
          fun t ↦ Real.log |x - t|).sum := by rw [hfiber]
    _ ≤ (componentRootMultiset f r).card *
        Real.log |x - componentBarycenter f r| := hlocal
    _ = ((componentRootMultiset f r).map
        fun t ↦ Real.log |x - componentBarycenter f t|).sum :=
      hconstant.symm
    _ = ((rootsInOldComponent f D).map fun t ↦
        Real.log |x - componentBarycenter f t|).sum := by rw [hfiber]
theorem sum_log_abs_sub_roots_le_atomized {f : Polynomial ℝ}
    (hf : IsAdmissible f) {x : ℝ} (hx : x ∉ sublevelSet f) :
    (f.roots.map fun r ↦ Real.log |x - r|).sum ≤
      (f.roots.map fun r ↦
        Real.log |x - componentBarycenter f r|).sum := by
  classical
  rw [← sum_root_component_fibers f
      (fun r ↦ Real.log |x - r|),
    ← sum_root_component_fibers f
      (fun r ↦ Real.log |x - componentBarycenter f r|)]
  apply Finset.sum_le_sum
  intro D hD
  exact component_fiber_log_inequality hf hx hD
theorem abs_eval_le_atomized_of_not_mem {f : Polynomial ℝ}
    (hf : IsAdmissible f) {x : ℝ} (hx : x ∉ sublevelSet f) :
    |f.eval x| ≤ |(atomizedPolynomial f).eval x| := by
  have hxroot : ∀ r ∈ f.roots, x ≠ r := by
    intro r hr hxr
    apply hx
    rw [hxr]
    exact root_mem_sublevelSet hr
  have hxatom : ∀ r ∈ f.roots, x ≠ componentBarycenter f r := by
    intro r hr hxr
    apply hx
    rw [hxr]
    exact componentBarycenter_mem_sublevelSet hf hr
  have horig_ne :
      ∀ y ∈ f.roots.map (fun r ↦ |x - r|), y ≠ 0 := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
    exact abs_ne_zero.mpr (sub_ne_zero.mpr (hxroot r hr))
  have hatom_ne :
      ∀ y ∈ f.roots.map
        (fun r ↦ |x - componentBarycenter f r|), y ≠ 0 := by
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
    exact abs_ne_zero.mpr (sub_ne_zero.mpr (hxatom r hr))
  have hsum :
      ((f.roots.map fun r ↦ |x - r|).map Real.log).sum ≤
        ((f.roots.map fun r ↦
          |x - componentBarycenter f r|).map Real.log).sum := by
    simpa only [Multiset.map_map, Function.comp_apply] using!
      sum_log_abs_sub_roots_le_atomized hf hx
  have hlogprod :
      Real.log (f.roots.map (fun r ↦ |x - r|)).prod ≤
        Real.log (f.roots.map
          (fun r ↦ |x - componentBarycenter f r|)).prod := by
    calc
      Real.log (f.roots.map (fun r ↦ |x - r|)).prod =
          ((f.roots.map fun r ↦ |x - r|).map Real.log).sum :=
        Real.log_multiset_prod horig_ne
      _ ≤ ((f.roots.map fun r ↦
          |x - componentBarycenter f r|).map Real.log).sum := hsum
      _ = Real.log (f.roots.map
          (fun r ↦ |x - componentBarycenter f r|)).prod :=
        (Real.log_multiset_prod hatom_ne).symm
  have horig_pos :
      0 < (f.roots.map (fun r ↦ |x - r|)).prod := by
    apply Multiset.prod_pos
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
    exact abs_pos.mpr (sub_ne_zero.mpr (hxroot r hr))
  have hatom_pos :
      0 < (f.roots.map
        (fun r ↦ |x - componentBarycenter f r|)).prod := by
    apply Multiset.prod_pos
    intro y hy
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
    exact abs_pos.mpr (sub_ne_zero.mpr (hxatom r hr))
  have hprod := Real.exp_le_exp.mpr hlogprod
  rw [Real.exp_log horig_pos, Real.exp_log hatom_pos] at hprod
  calc
    |f.eval x| = (f.roots.map fun r ↦ |x - r|).prod :=
      hf.abs_eval_eq_prod_abs_roots x
    _ ≤ (f.roots.map
        (fun r ↦ |x - componentBarycenter f r|)).prod := hprod
    _ = |(atomizedPolynomial f).eval x| := by
      rw [(isAdmissible_atomizedPolynomial hf).abs_eval_eq_prod_abs_roots]
      simp only [roots_atomizedPolynomial, atomizedRootMultiset,
        Multiset.map_map, Function.comp_apply]
theorem sublevelSet_atomized_subset {f : Polynomial ℝ}
    (hf : IsAdmissible f) :
    sublevelSet (atomizedPolynomial f) ⊆ sublevelSet f := by
  intro x hxatom
  by_contra hxold
  apply hxold
  change |f.eval x| < 1
  exact (abs_eval_le_atomized_of_not_mem hf hxold).trans_lt hxatom
theorem sublevelVolume_atomized_le {f : Polynomial ℝ}
    (hf : IsAdmissible f) :
    sublevelVolume (atomizedPolynomial f) ≤ sublevelVolume f := by
  exact measure_mono (sublevelSet_atomized_subset hf)
theorem sum_atomizedRootMultiset (f : Polynomial ℝ) :
    (atomizedRootMultiset f).sum = f.roots.sum := by
  classical
  rw [atomizedRootMultiset]
  rw [← sum_root_component_fibers f (componentBarycenter f)]
  have hid :
      ∑ D ∈ rootComponentFinset f,
          ((rootsInOldComponent f D).map id).sum = f.roots.sum := by
    simpa using! sum_root_component_fibers f id
  rw [← hid]
  apply Finset.sum_congr rfl
  intro D hD
  obtain ⟨r, hr, hrD⟩ := mem_rootComponentFinset.mp hD
  have hfiber : rootsInOldComponent f D = componentRootMultiset f r := by
    rw [rootsInOldComponent, componentRootMultiset]
    apply Multiset.filter_congr
    intro t ht
    rw [hrD]
  rw [hfiber]
  have hmap :
      (componentRootMultiset f r).map (componentBarycenter f) =
        (componentRootMultiset f r).map
          (fun _ ↦ componentBarycenter f r) := by
    apply Multiset.map_congr rfl
    intro t ht
    exact componentBarycenter_eq_of_component_eq
      (mem_componentRootMultiset.mp ht).2
  rw [hmap]
  have hcard : ((componentRootMultiset f r).card : ℝ) ≠ 0 := by
    exact_mod_cast (Multiset.card_pos.mpr
      (componentRootMultiset_ne_zero hr)).ne'
  simp [componentBarycenter, multisetBarycenter, nsmul_eq_mul]
  field_simp [hcard]
end
end Erdos1038
end
section
open scoped BigOperators
open Set Polynomial
open MeasureTheory
namespace Erdos1038
noncomputable section
def empiricalRootMean (f : Polynomial ℝ) : ℝ :=
  f.roots.sum / (f.natDegree : ℝ)
def rootReflection (f : Polynomial ℝ) : Polynomial ℝ :=
  (-1) ^ f.natDegree * f.comp (-X)
lemma eval_rootReflection (f : Polynomial ℝ) (x : ℝ) :
    (rootReflection f).eval x = (-1 : ℝ) ^ f.natDegree * f.eval (-x) := by
  simp [rootReflection, Polynomial.eval_comp]
lemma abs_eval_rootReflection (f : Polynomial ℝ) (x : ℝ) :
    |(rootReflection f).eval x| = |f.eval (-x)| := by
  rw [eval_rootReflection, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
lemma sublevelSet_rootReflection (f : Polynomial ℝ) :
    sublevelSet (rootReflection f) = (fun x : ℝ ↦ -x) ⁻¹' sublevelSet f := by
  ext x
  simp only [sublevelSet, Set.mem_ofPred_eq, Set.mem_preimage]
  rw [abs_eval_rootReflection]
lemma sublevelVolume_rootReflection (f : Polynomial ℝ) :
    sublevelVolume (rootReflection f) = sublevelVolume f := by
  rw [sublevelVolume, sublevelVolume, sublevelSet_rootReflection]
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).measure_preimage
    (measurableSet_sublevelSet f).nullMeasurableSet
lemma IsAdmissible.monic_rootReflection {f : Polynomial ℝ} (hf : IsAdmissible f) :
    (rootReflection f).Monic := by
  exact hf.monic.neg_one_pow_natDegree_mul_comp_neg_X
lemma IsAdmissible.rootReflection_eq_prod_neg_roots {f : Polynomial ℝ}
    (hf : IsAdmissible f) :
    rootReflection f =
      (f.roots.map fun r ↦ X - C (-r)).prod := by
  rw [rootReflection, ← hf.card_roots_eq_natDegree]
  have hcomp := congrArg (fun p : Polynomial ℝ ↦ p.comp (-X))
    (hf.splits.eq_prod_roots_of_monic hf.monic)
  change f.comp (-X) =
    ((f.roots.map fun r ↦ X - C r).prod).comp (-X) at hcomp
  rw [hcomp]
  rw [Polynomial.multiset_prod_comp]
  simp only [Multiset.map_map, Function.comp_apply, sub_comp, X_comp, C_comp,
    map_neg]
  have hfactor (r : ℝ) :
      -(X : Polynomial ℝ) - C r = -(X + C r) := by ring
  simp_rw [hfactor]
  simp only [sub_neg_eq_add]
  have hmap :
      (f.roots.map fun r ↦ -(X + C r)) =
        (f.roots.map fun r ↦ X + C r).map Neg.neg := by
    simp [Multiset.map_map]
  rw [hmap]
  rw [Multiset.prod_map_neg, ← mul_assoc, ← pow_add]
  simp
lemma IsAdmissible.roots_rootReflection {f : Polynomial ℝ}
    (hf : IsAdmissible f) :
    (rootReflection f).roots = f.roots.map fun r ↦ -r := by
  rw [hf.rootReflection_eq_prod_neg_roots]
  simpa only [Multiset.map_map, Function.comp_apply] using!
    Polynomial.roots_multiset_prod_X_sub_C (f.roots.map fun r ↦ -r)
lemma IsAdmissible.natDegree_rootReflection {f : Polynomial ℝ}
    (hf : IsAdmissible f) :
    (rootReflection f).natDegree = f.natDegree := by
  rw [hf.rootReflection_eq_prod_neg_roots]
  have hmap :
      (f.roots.map fun r ↦ X - C (-r)) =
        (f.roots.map fun r ↦ -r).map fun r ↦ X - C r := by
    simp [Multiset.map_map]
  rw [hmap,
    Polynomial.natDegree_multiset_prod_X_sub_C_eq_card,
    Multiset.card_map, hf.card_roots_eq_natDegree]
lemma IsAdmissible.reflection {f : Polynomial ℝ}
    (hf : IsAdmissible f) : IsAdmissible (rootReflection f) := by
  refine ⟨hf.monic_rootReflection, ?_, ?_⟩
  · intro heq
    have hdegree : 0 < f.natDegree :=
      hf.monic.natDegree_pos.mpr hf.ne_one
    have : (rootReflection f).natDegree = 0 := by simp [heq]
    rw [hf.natDegree_rootReflection] at this
    omega
  · have hall : ∀ r ∈ (rootReflection f).roots,
        r ∈ Set.Icc (-1 : ℝ) 1 := by
      intro r hr
      rw [hf.roots_rootReflection] at hr
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hr
      have htIcc := hf.root_mem_Icc ht
      constructor <;> linarith [htIcc.1, htIcc.2]
    rw [Multiset.filter_eq_self.mpr hall, hf.roots_rootReflection,
      Multiset.card_map, hf.card_roots_eq_natDegree,
      hf.natDegree_rootReflection]
lemma IsAdmissible.empiricalRootMean_rootReflection {f : Polynomial ℝ}
    (hf : IsAdmissible f) :
    empiricalRootMean (rootReflection f) = -empiricalRootMean f := by
  rw [empiricalRootMean, empiricalRootMean, hf.roots_rootReflection,
    hf.natDegree_rootReflection]
  simp [Multiset.sum_map_neg']
  ring
lemma abs_sub_le_one_sub_mul {x r : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 0)
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
    |x - r| ≤ 1 - x * r := by
  have hxabs : |x| < 1 := by
    rw [abs_of_neg hx.2]
    linarith [hx.1]
  have hrabs : |r| ≤ 1 := (abs_le).2 hr
  have hxr : x * r < 1 := calc
    x * r ≤ |x * r| := le_abs_self _
    _ = |x| * |r| := abs_mul x r
    _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left hrabs (abs_nonneg x)
    _ < 1 * 1 := mul_lt_mul_of_pos_right hxabs zero_lt_one
    _ = 1 := one_mul 1
  have hz : 0 ≤ 1 - x * r := by linarith
  have hx_sq : x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one x).2 hxabs
  have hr_sq : r ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one r).2 hrabs
  have hfactor : 0 ≤ (1 - x ^ 2) * (1 - r ^ 2) :=
    mul_nonneg (by linarith) (by linarith)
  have hsq : |x - r| ^ 2 ≤ (1 - x * r) ^ 2 := by
    rw [sq_abs]
    nlinarith
  nlinarith [sq_nonneg (|x - r| - (1 - x * r))]
lemma prod_abs_sub_lt_one_of_mean_nonpos {n : ℕ} (hn : 0 < n)
    (r : Fin n → ℝ) (hr : ∀ i, r i ∈ Set.Icc (-1 : ℝ) 1)
    (hmean : (∑ i, r i) / (n : ℝ) ≤ 0)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 0) :
    ∏ i, |x - r i| < 1 := by
  let i₀ : Fin n := ⟨0, hn⟩
  let w : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
  let z : Fin n → ℝ := fun i ↦ 1 - x * r i
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hwpos : ∀ i, 0 < w i := fun _ ↦ inv_pos.mpr hnreal
  have hwsum : ∑ i, w i = 1 := by
    simp [w, hn.ne']
  have hzpos : ∀ i, 0 < z i := by
    intro i
    have hxabs : |x| < 1 := by
      rw [abs_of_neg hx.2]
      linarith [hx.1]
    have hrabs : |r i| ≤ 1 := (abs_le).2 (hr i)
    have hxr : x * r i < 1 := calc
      x * r i ≤ |x * r i| := le_abs_self _
      _ = |x| * |r i| := abs_mul x (r i)
      _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left hrabs (abs_nonneg x)
      _ < 1 * 1 := mul_lt_mul_of_pos_right hxabs zero_lt_one
      _ = 1 := one_mul 1
    dsimp [z]
    linarith
  have harith : ∑ i, w i * z i = 1 - x * ((∑ i, r i) / (n : ℝ)) := by
    simp only [w, z]
    rw [← Finset.mul_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    field_simp
  have harith_le : ∑ i, w i * z i ≤ 1 := by
    rw [harith]
    have hxnonpos : x ≤ 0 := hx.2.le
    have := mul_nonneg_of_nonpos_of_nonpos hxnonpos hmean
    linarith
  have hdist : ∀ i, |x - r i| ≤ z i := by
    intro i
    exact abs_sub_le_one_sub_mul hx (hr i)
  have hprod_dist_le :
      ∏ i, |x - r i| ≤ ∏ i, z i := by
    exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i _ ↦ hdist i)
  by_cases hconstant : ∀ i, r i = r i₀
  · have hmean_eq : (∑ i, r i) / (n : ℝ) = r i₀ := by
      simp_rw [hconstant]
      simp [hn.ne']
    have hr₀_nonpos : r i₀ ≤ 0 := by
      rw [hmean_eq] at hmean
      exact hmean
    have hdist_lt : |x - r i₀| < 1 := by
      have hr₀ := hr i₀
      have hxlow : -1 < x := hx.1
      have hxneg : x < 0 := hx.2
      have hr₀_low : -1 ≤ r i₀ := hr₀.1
      rw [abs_lt]
      constructor <;> linarith
    simp_rw [hconstant]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_lt_one₀ (abs_nonneg _) hdist_lt hn.ne'
  · have hvary : ∃ j ∈ (Finset.univ : Finset (Fin n)),
        ∃ k ∈ (Finset.univ : Finset (Fin n)), z j ≠ z k := by
      push_neg at hconstant
      obtain ⟨j, hj⟩ := hconstant
      refine ⟨j, Finset.mem_univ _, i₀, Finset.mem_univ _, ?_⟩
      dsimp [z]
      intro heq
      apply hj
      have hxne : x ≠ 0 := ne_of_lt hx.2
      apply (mul_left_cancel₀ hxne)
      linarith
    have hamgm :
        ∏ i, z i ^ w i < ∑ i, w i * z i :=
      (Real.geom_mean_lt_arith_mean_weighted_iff_of_pos
        Finset.univ w z (fun i _ ↦ hwpos i) hwsum
        (fun i _ ↦ (hzpos i).le)).2 hvary
    have hroot_lt_one : (∏ i, z i) ^ (n : ℝ)⁻¹ < 1 := by
      rw [← Real.finsetProd_rpow Finset.univ z (fun i _ ↦ (hzpos i).le)]
      exact hamgm.trans_le harith_le
    have hprod_z_nonneg : 0 ≤ ∏ i, z i :=
      Finset.prod_nonneg fun i _ ↦ (hzpos i).le
    have hinvpos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hnreal
    have hprod_z_lt : ∏ i, z i < 1 :=
      (Real.rpow_lt_one_iff' hprod_z_nonneg hinvpos).mp hroot_lt_one
    exact hprod_dist_le.trans_lt hprod_z_lt
theorem Ioo_neg_one_zero_subset_sublevelSet_of_empiricalRootMean_nonpos
    {f : Polynomial ℝ} (hf : IsAdmissible f)
    (hmean : empiricalRootMean f ≤ 0) :
    Set.Ioo (-1 : ℝ) 0 ⊆ sublevelSet f := by
  intro x hx
  let l : List ℝ := f.roots.toList
  have hlength : l.length = f.natDegree := by
    simp [l, hf.card_roots_eq_natDegree]
  have hlength_pos : 0 < l.length := by
    rw [hlength]
    exact hf.monic.natDegree_pos.mpr hf.ne_one
  have hroots : ∀ i : Fin l.length,
      l[i.1] ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i
    apply hf.root_mem_Icc
    rw [← Multiset.mem_toList]
    change l[i.1] ∈ l
    exact List.getElem_mem i.isLt
  have hmean' :
      (∑ i : Fin l.length, l[i.1]) / (l.length : ℝ) ≤ 0 := by
    simpa [empiricalRootMean, l, hf.card_roots_eq_natDegree] using! hmean
  have hprod := prod_abs_sub_lt_one_of_mean_nonpos hlength_pos
    (fun i : Fin l.length ↦ l[i.1]) hroots hmean' hx
  change |f.eval x| < 1
  rw [hf.abs_eval_eq_prod_abs_roots]
  change (∏ i : Fin l.length, |x - l[i.1]|) < 1 at hprod
  have hprod_eq :
      (∏ i : Fin l.length, |x - l[i.1]|) =
        (l.map fun r ↦ |x - r|).prod := by
    simpa using! Fin.prod_univ_fun_getElem l (fun r : ℝ ↦ |x - r|)
  rw [hprod_eq] at hprod
  have hlcoe : (l : Multiset ℝ) = f.roots := by simp [l]
  rw [← hlcoe]
  simpa using! hprod
theorem reflection_orientation_dichotomy {f : Polynomial ℝ}
    (hf : IsAdmissible f) :
    (IsAdmissible f ∧ empiricalRootMean f ≤ 0 ∧
        sublevelVolume f = sublevelVolume f) ∨
      (IsAdmissible (rootReflection f) ∧
        empiricalRootMean (rootReflection f) ≤ 0 ∧
        sublevelVolume (rootReflection f) = sublevelVolume f) := by
  rcases le_total (empiricalRootMean f) 0 with hmean | hmean
  · exact Or.inl ⟨hf, hmean, rfl⟩
  · refine Or.inr ⟨hf.reflection, ?_, sublevelVolume_rootReflection f⟩
    rw [hf.empiricalRootMean_rootReflection]
    exact neg_nonpos.mpr hmean
theorem exists_oriented_admissible_same_sublevelVolume {f : Polynomial ℝ}
    (hf : IsAdmissible f) :
    ∃ g : Polynomial ℝ,
      (g = f ∨ g = rootReflection f) ∧
      IsAdmissible g ∧
      empiricalRootMean g ≤ 0 ∧
      sublevelVolume g = sublevelVolume f ∧
      Set.Ioo (-1 : ℝ) 0 ⊆ sublevelSet g := by
  rcases reflection_orientation_dichotomy hf with h | h
  · refine ⟨f, Or.inl rfl, h.1, h.2.1, h.2.2, ?_⟩
    exact Ioo_neg_one_zero_subset_sublevelSet_of_empiricalRootMean_nonpos
      h.1 h.2.1
  · refine ⟨rootReflection f, Or.inr rfl, h.1, h.2.1, h.2.2, ?_⟩
    exact Ioo_neg_one_zero_subset_sublevelSet_of_empiricalRootMean_nonpos
      h.1 h.2.1
end
end Erdos1038
end
section
open scoped BigOperators ENNReal
open MeasureTheory Set Polynomial
namespace Erdos1038
noncomputable section
def translatePolynomial (f : Polynomial ℝ) (c : ℝ) : Polynomial ℝ :=
  f.comp (X + C c)
@[simp]
lemma eval_translatePolynomial (f : Polynomial ℝ) (c x : ℝ) :
    (translatePolynomial f c).eval x = f.eval (x + c) := by
  simp [translatePolynomial, Polynomial.eval_comp]
lemma IsAdmissible.monic_translatePolynomial {f : Polynomial ℝ}
    (hf : IsAdmissible f) (c : ℝ) :
    (translatePolynomial f c).Monic :=
  hf.monic.comp_X_add_C c
lemma natDegree_translatePolynomial (f : Polynomial ℝ) (c : ℝ) :
    (translatePolynomial f c).natDegree = f.natDegree := by
  simp [translatePolynomial, Polynomial.natDegree_comp]
lemma IsAdmissible.splits_translatePolynomial {f : Polynomial ℝ}
    (hf : IsAdmissible f) (c : ℝ) :
    (translatePolynomial f c).Splits :=
  hf.splits.comp_X_add_C c
lemma IsAdmissible.translatePolynomial_eq_prod_translated_roots
    {f : Polynomial ℝ} (hf : IsAdmissible f) (c : ℝ) :
    translatePolynomial f c =
      (f.roots.map fun r ↦ X - C (r - c)).prod := by
  rw [translatePolynomial]
  have hcomp := congrArg (fun p : Polynomial ℝ ↦ p.comp (X + C c))
    (hf.splits.eq_prod_roots_of_monic hf.monic)
  change f.comp (X + C c) =
    ((f.roots.map fun r ↦ X - C r).prod).comp (X + C c) at hcomp
  rw [hcomp, Polynomial.multiset_prod_comp]
  simp only [Multiset.map_map, Function.comp_apply]
  have hfactor (r : ℝ) :
      (X - C r).comp (X + C c) = X - C (r - c) := by
    simp only [sub_comp, X_comp, C_comp]
    rw [map_sub]
    ring
  simp_rw [hfactor]
lemma IsAdmissible.roots_translatePolynomial {f : Polynomial ℝ}
    (hf : IsAdmissible f) (c : ℝ) :
    (translatePolynomial f c).roots = f.roots.map fun r ↦ r - c := by
  rw [hf.translatePolynomial_eq_prod_translated_roots c]
  simpa only [Multiset.map_map, Function.comp_apply] using!
    Polynomial.roots_multiset_prod_X_sub_C (f.roots.map fun r ↦ r - c)
lemma rootMultiplicity_translatePolynomial (f : Polynomial ℝ) (c x : ℝ) :
    (translatePolynomial f c).rootMultiplicity x =
      f.rootMultiplicity (x + c) := by
  calc
    (translatePolynomial f c).rootMultiplicity x =
        ((translatePolynomial f c).comp (X + C x)).rootMultiplicity 0 :=
      Polynomial.rootMultiplicity_eq_rootMultiplicity
    _ = (f.comp (X + C (x + c))).rootMultiplicity 0 := by
      congr 1
      simp only [translatePolynomial, comp_assoc, add_comp, X_comp, C_comp]
      apply congrArg (fun q : Polynomial ℝ ↦ f.comp q)
      rw [map_add]
      ring
    _ = f.rootMultiplicity (x + c) :=
      Polynomial.rootMultiplicity_eq_rootMultiplicity.symm
lemma IsAdmissible.translated {f : Polynomial ℝ}
    (hf : IsAdmissible f) (c : ℝ)
    (hroots : ∀ r ∈ f.roots, r - c ∈ Set.Icc (-1 : ℝ) 1) :
    IsAdmissible (translatePolynomial f c) := by
  refine ⟨hf.monic_translatePolynomial c, ?_, ?_⟩
  · intro heq
    have hdegree : 0 < f.natDegree :=
      hf.monic.natDegree_pos.mpr hf.ne_one
    have hzero : (translatePolynomial f c).natDegree = 0 := by
      simp [heq]
    rw [natDegree_translatePolynomial f c] at hzero
    omega
  · have hall : ∀ r ∈ (translatePolynomial f c).roots,
        r ∈ Set.Icc (-1 : ℝ) 1 := by
      intro r hr
      rw [hf.roots_translatePolynomial c] at hr
      obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hr
      exact hroots t ht
    rw [Multiset.filter_eq_self.mpr hall,
      hf.roots_translatePolynomial c, Multiset.card_map,
      hf.card_roots_eq_natDegree, natDegree_translatePolynomial f c]
lemma sublevelSet_translatePolynomial (f : Polynomial ℝ) (c : ℝ) :
    sublevelSet (translatePolynomial f c) =
      (fun x : ℝ ↦ x + c) ⁻¹' sublevelSet f := by
  ext x
  simp [sublevelSet]
lemma sublevelVolume_translatePolynomial (f : Polynomial ℝ) (c : ℝ) :
    sublevelVolume (translatePolynomial f c) = sublevelVolume f := by
  rw [sublevelVolume, sublevelVolume, sublevelSet_translatePolynomial]
  exact measure_preimage_add_right (volume : Measure ℝ) c (sublevelSet f)
end
end Erdos1038
end
