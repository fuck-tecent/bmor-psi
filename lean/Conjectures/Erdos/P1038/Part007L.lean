import Conjectures.Erdos.P1038.Part006

/-
External proof source: Shouqiao Wang; plby/lean-proofs revision 8822f7ddef30fadbd92e1c6ab4ed897af356af5e.
Public snapshot: https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e
MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
section
open Filter Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
variable {iota : Type*} [Fintype iota] [LinearOrder iota]
omit [LinearOrder iota] in
theorem sum_platformResidualRefinementAlpha_eq_one_div
    (C : ResidualConfiguration iota) (k : ℝ) (n : ℕ) :
    (∑ p, platformResidualRefinementAlpha C k n p) = 1 / k := by
  have hsum :=
    sum_platformResidualRefinementAlpha_mul C k n (fun _p ↦ (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
  have hden : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [one_div, inv_mul_cancel₀ hden] at hsum
  simp only [mul_one] at hsum
  rw [sum_residualLagrangeAlpha] at hsum
  exact hsum
def platformReferenceResidualConfiguration
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ) :
    ResidualConfiguration (iota × Fin (n + 1)) where
  weight p := k * platformResidualRefinementAlpha C k n p
  weight_pos p := by
    exact mul_pos (zero_lt_one.trans_le hk)
      (refinedLagrangeWeight_pos (Nat.succ_pos n)
        (residualLagrangeAlpha_pos C (zero_lt_one.trans_le hk)) p)
  sum_weight := by
    rw [← Finset.mul_sum,
      sum_platformResidualRefinementAlpha_eq_one_div C k n]
    field_simp [(zero_lt_one.trans_le hk).ne']
  location := platformResidualRefinementReference C k a
    hk ha ha2 hthreshold n
  location_mem p := by
    have hp := platformResidualRefinementReference_mem_Icc
      C k a hk ha ha2 hthreshold n p
    exact ⟨ha1.trans hp.1, hp.2⟩
@[simp]
theorem platformReferenceResidualConfiguration_location
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ) :
    (platformReferenceResidualConfiguration C k a hk ha ha1 ha2
      hthreshold n).location =
      platformResidualRefinementReference C k a hk ha ha2 hthreshold n :=
  rfl
@[simp]
theorem residualLagrangeAlpha_platformReferenceResidualConfiguration
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ) :
    residualLagrangeAlpha
        (platformReferenceResidualConfiguration C k a hk ha ha1 ha2
          hthreshold n) k =
      platformResidualRefinementAlpha C k n := by
  funext p
  unfold residualLagrangeAlpha platformReferenceResidualConfiguration
  field_simp [(zero_lt_one.trans_le hk).ne']
def platformReferenceExteriorPotentialLimit
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (x : ℝ) : ℝ :=
  Real.log |x| +
    platformReferenceBlockObservableLimit C k a hk ha ha2 hthreshold
      (fun _i d ↦ Real.log (d - x))
def platformResidualRefinementExteriorPotential
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ) (x : ℝ) : ℝ :=
  Real.log |x| +
    ∑ p, platformResidualRefinementAlpha C k n p *
      Real.log
        (platformResidualRefinementReference C k a hk ha ha2
          hthreshold n p - x)
theorem tendsto_platformResidualRefinement_exteriorPotential
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {x : ℝ} (hxa : x < a) :
    Tendsto
      (fun n ↦ platformResidualRefinementExteriorPotential C k a
        hk ha ha2 hthreshold n x)
      atTop
      (nhds (platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold x)) := by
  have hobservable := tendsto_platformResidualRefinement_blockObservable
    C k a hk ha ha2 hthreshold
    (fun _i d ↦ Real.log (d - x)) (by
      intro i
      exact (continuousOn_id.sub continuousOn_const).log fun d hd ↦
        (sub_pos.mpr (hxa.trans_le hd.1)).ne')
  simpa only [platformResidualRefinementExteriorPotential,
    platformReferenceExteriorPotentialLimit] using!
      tendsto_const_nhds.add hobservable
theorem platformReferenceExteriorPotentialLimit_eq_logPotentialLimit
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {s : ℝ} (hs : 0 < s) :
    platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold s =
      platformReferenceExteriorLogPotentialLimit C k a
        hk ha ha2 hthreshold s := by
  simp only [platformReferenceExteriorPotentialLimit,
    platformReferenceExteriorLogPotentialLimit, abs_of_pos hs]
theorem residualPotential_platformReferenceResidualConfiguration
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ)
    {x : ℝ} (hxa : x < a) :
    residualPotential
        (platformReferenceResidualConfiguration C k a hk ha ha1 ha2
          hthreshold n) k x =
      k * platformResidualRefinementExteriorPotential C k a
        hk ha ha2 hthreshold n x := by
  let reference := platformResidualRefinementReference C k a
    hk ha ha2 hthreshold n
  have habs (p : iota × Fin (n + 1)) :
      |x - reference p| = reference p - x := by
    rw [abs_of_neg]
    · ring
    · exact sub_neg.mpr (hxa.trans_le
        (platformResidualRefinementReference_mem_Icc
          C k a hk ha ha2 hthreshold n p).1)
  unfold residualPotential platformResidualRefinementExteriorPotential
    platformReferenceResidualConfiguration
  simp only [reference] at habs ⊢
  simp_rw [habs]
  have hfactor :
      (∑ p, k * platformResidualRefinementAlpha C k n p *
          Real.log
            (platformResidualRefinementReference C k a hk ha ha2
              hthreshold n p - x)) =
        k * ∑ p, platformResidualRefinementAlpha C k n p *
          Real.log
            (platformResidualRefinementReference C k a hk ha ha2
              hthreshold n p - x) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _hp
    ring
  rw [hfactor]
  ring
theorem residualScale_platformReferenceResidualConfiguration
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ) :
    residualScale
        (platformReferenceResidualConfiguration C k a hk ha ha1 ha2
          hthreshold n) k =
      inverseMonomial (platformResidualRefinementAlpha C k n)
        (platformResidualRefinementReference C k a hk ha ha2
          hthreshold n) := by
  symm
  simpa only [
    residualLagrangeAlpha_platformReferenceResidualConfiguration,
    platformReferenceResidualConfiguration_location] using!
      inverseMonomial_residualLagrangeAlpha
        (platformReferenceResidualConfiguration C k a hk ha ha1 ha2
          hthreshold n) k
def platformResidualRefinementPositiveInverseValue
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ) : ℝ :=
  lagrangeInverseValue (platformResidualRefinementAlpha C k n)
    (platformResidualRefinementReference C k a hk ha ha2 hthreshold n)
    (inverseMonomial (platformResidualRefinementAlpha C k n)
      (platformResidualRefinementReference C k a hk ha ha2 hthreshold n))
def platformResidualRefinementNegativeInverseValue
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ) : ℝ :=
  lagrangeInverseValue (platformResidualRefinementAlpha C k n)
    (platformResidualRefinementReference C k a hk ha ha2 hthreshold n)
    (-inverseMonomial (platformResidualRefinementAlpha C k n)
      (platformResidualRefinementReference C k a hk ha ha2 hthreshold n))
theorem platformResidualRefinementPositiveInverseValue_eq_residual
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ) :
    platformResidualRefinementPositiveInverseValue C k a
        hk ha ha2 hthreshold n =
      lagrangeInverseValue
        (residualLagrangeAlpha
          (platformReferenceResidualConfiguration C k a hk ha ha1 ha2
            hthreshold n) k)
        (platformReferenceResidualConfiguration C k a hk ha ha1 ha2
          hthreshold n).location
        (residualScale
          (platformReferenceResidualConfiguration C k a hk ha ha1 ha2
            hthreshold n) k) := by
  rw [platformResidualRefinementPositiveInverseValue,
    residualLagrangeAlpha_platformReferenceResidualConfiguration,
    platformReferenceResidualConfiguration_location,
    residualScale_platformReferenceResidualConfiguration]
theorem platformResidualRefinementNegativeInverseValue_eq_residual
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ) :
    platformResidualRefinementNegativeInverseValue C k a
        hk ha ha2 hthreshold n =
      lagrangeInverseValue
        (residualLagrangeAlpha
          (platformReferenceResidualConfiguration C k a hk ha ha1 ha2
            hthreshold n) k)
        (platformReferenceResidualConfiguration C k a hk ha ha1 ha2
          hthreshold n).location
        (-residualScale
          (platformReferenceResidualConfiguration C k a hk ha ha1 ha2
            hthreshold n) k) := by
  rw [platformResidualRefinementNegativeInverseValue,
    residualLagrangeAlpha_platformReferenceResidualConfiguration,
    platformReferenceResidualConfiguration_location,
    residualScale_platformReferenceResidualConfiguration]
theorem lt_residualMinLocation_platformReferenceResidualConfiguration
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ)
    {x : ℝ} (hxa : x < a) :
    x < residualMinLocation
      (platformReferenceResidualConfiguration C k a hk ha ha1 ha2
        hthreshold n) := by
  let Q := platformReferenceResidualConfiguration C k a hk ha ha1 ha2
    hthreshold n
  rw [← location_residualMinIndex Q]
  change x < platformResidualRefinementReference C k a
    hk ha ha2 hthreshold n (residualMinIndex Q)
  exact hxa.trans_le
    (platformResidualRefinementReference_mem_Icc
      C k a hk ha ha2 hthreshold n (residualMinIndex Q)).1
theorem eventually_platformReferenceResidualConfiguration_separated
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {s : ℝ} (hs : 0 < s) (hsa : s < a)
    (hlimit : 0 < platformReferenceExteriorPotentialLimit C k a
      hk ha ha2 hthreshold s) :
    ∀ᶠ n in atTop,
      IsResidualSeparationPoint
        (platformReferenceResidualConfiguration C k a hk ha ha1 ha2
          hthreshold n) k s := by
  have hpotential :=
    (tendsto_platformResidualRefinement_exteriorPotential
      C k a hk ha ha2 hthreshold hsa).eventually (Ioi_mem_nhds hlimit)
  filter_upwards [hpotential] with n hn
  refine ⟨hs, ?_, ?_⟩
  · intro p
    exact hsa.trans_le
      (platformResidualRefinementReference_mem_Icc
        C k a hk ha ha2 hthreshold n p).1
  · rw [residualPotential_platformReferenceResidualConfiguration
      C k a hk ha ha1 ha2 hthreshold n hsa]
    exact mul_nonneg (zero_lt_one.trans_le hk).le hn.le
theorem residualPotential_pos_iff_psi_lt_neg_scale_of_neg
    {jota : Type*} [Fintype jota]
    (C : ResidualConfiguration jota) {k y : ℝ}
    (hk : 0 < k) (hy : y < 0) :
    0 < residualPotential C k y ↔
      residualPsi C k y < -residualScale C k := by
  have hyMin : y < residualMinLocation C :=
    hy.trans (residualMinLocation_pos C)
  have hpsi : residualPsi C k y < 0 := by
    unfold residualPsi
    exact mul_neg_of_neg_of_pos hy (Real.exp_pos _)
  have hscale := residualScale_pos C k
  rw [residualPotential_eq_k_mul_log_abs_psi_div_scale
      C hk.ne' hy.ne hyMin,
    mul_pos_iff]
  simp only [hk, true_and, not_lt_of_ge hk.le, false_and, or_false]
  rw [Real.log_pos_iff
      (div_pos (abs_pos.mpr hpsi.ne) hscale).le,
    one_lt_div hscale, abs_of_neg hpsi]
  constructor <;> intro h <;> linarith
theorem residualPotential_neg_iff_neg_scale_lt_psi_of_neg
    {jota : Type*} [Fintype jota]
    (C : ResidualConfiguration jota) {k y : ℝ}
    (hk : 0 < k) (hy : y < 0) :
    residualPotential C k y < 0 ↔
      -residualScale C k < residualPsi C k y := by
  have hyMin : y < residualMinLocation C :=
    hy.trans (residualMinLocation_pos C)
  have hpsi : residualPsi C k y < 0 := by
    unfold residualPsi
    exact mul_neg_of_neg_of_pos hy (Real.exp_pos _)
  have hscale := residualScale_pos C k
  rw [residualPotential_eq_k_mul_log_abs_psi_div_scale
      C hk.ne' hy.ne hyMin,
    mul_neg_iff]
  simp only [hk, true_and, not_lt_of_ge hk.le, false_and, or_false]
  rw [Real.log_neg_iff (div_pos (abs_pos.mpr hpsi.ne) hscale),
    div_lt_one hscale, abs_of_neg hpsi]
  constructor <;> intro h <;> linarith
theorem lt_platformResidualRefinementPositiveInverseValue_of_separated
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ)
    {y s : ℝ} (hy : 0 < y) (hys : y < s) (hsa : s < a)
    (hsep : IsResidualSeparationPoint
      (platformReferenceResidualConfiguration C k a hk ha ha1 ha2
        hthreshold n) k s)
    (hpotential :
      platformResidualRefinementExteriorPotential C k a
        hk ha ha2 hthreshold n y < 0) :
    y < platformResidualRefinementPositiveInverseValue C k a
      hk ha ha2 hthreshold n := by
  rw [platformResidualRefinementPositiveInverseValue_eq_residual
    C k a hk ha ha1 ha2 hthreshold n]
  let Q := platformReferenceResidualConfiguration C k a hk ha ha1 ha2
    hthreshold n
  let W := lagrangeInverseValue (residualLagrangeAlpha Q k) Q.location
    (residualScale Q k)
  let yc := residualCriticalPoint Q k (zero_lt_one.trans_le hk)
  change y < W
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hyMin : y < residualMinLocation Q := by
    simpa only [Q] using!
      lt_residualMinLocation_platformReferenceResidualConfiguration
        C k a hk ha ha1 ha2 hthreshold n (hys.trans hsa)
  have hsMin : s < residualMinLocation Q := by
    rw [← location_residualMinIndex Q]
    exact hsep.2.1 (residualMinIndex Q)
  have hyPotentialQ : residualPotential Q k y < 0 := by
    have heq := residualPotential_platformReferenceResidualConfiguration
      C k a hk ha ha1 ha2 hthreshold n (hys.trans hsa)
    change residualPotential Q k y < 0
    rw [heq]
    exact mul_neg_of_pos_of_neg hk0 hpotential
  have hyPsiLt : residualPsi Q k y < residualScale Q k :=
    (residualPotential_neg_iff_psi_lt_scale_of_pos
      Q hk0 hy hyMin).mp hyPotentialQ
  have hsScaleLe : residualScale Q k ≤ residualPsi Q k s :=
    (residualPotential_nonneg_iff_scale_le_psi_of_pos
      Q hk0 hsep.1 hsMin).mp hsep.2.2
  have hycMem := residualCriticalPoint_mem_Ioo Q k hk0
  have hyLtYc : y < yc := by
    by_contra hnot
    have hycLeY : yc ≤ y := le_of_not_gt hnot
    have hycLeS : yc ≤ s := hycLeY.trans hys.le
    have hanti := residualPsi_strictAntiOn_right Q k hk0
      ⟨hycLeY, hyMin⟩ ⟨hycLeS, hsMin⟩ hys
    linarith
  have hW0 : 0 ≤ W := by
    unfold W lagrangeInverseValue
    exact tsum_nonneg fun degree ↦ mul_nonneg
      (coeff_lagrangeInversePowerSeries_nonneg
        (residualLagrangeAlpha Q k) Q.location
        (residualLagrangeAlpha_pos Q hk0)
        (residual_locations_mem_positiveCoordinates Q) degree)
      (pow_nonneg (residualScale_pos Q k).le degree)
  have hWle : W ≤ yc :=
    residual_lagrangeInverseValue_le_critical_of_separation Q hk0 hsep
  have hpsiW : residualPsi Q k W = residualScale Q k :=
    residualPsi_lagrangeInverseValue_eq_scale_of_separation Q hk0 hsep
  by_contra hnot
  have hWleY : W ≤ y := le_of_not_gt hnot
  have hpsiLe := (residualPsi_strictMonoOn_left Q k hk0).monotoneOn
    ⟨hW0, hWle⟩ ⟨hy.le, hyLtYc.le⟩ hWleY
  rw [hpsiW] at hpsiLe
  linarith
theorem platformResidualRefinementPositiveInverseValue_lt_of_potential_pos
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ)
    {y : ℝ} (hy : 0 < y) (hya : y < a)
    (hpotential : 0 <
      platformResidualRefinementExteriorPotential C k a
        hk ha ha2 hthreshold n y) :
    platformResidualRefinementPositiveInverseValue C k a
        hk ha ha2 hthreshold n < y := by
  let alpha := platformResidualRefinementAlpha C k n
  let reference := platformResidualRefinementReference C k a
    hk ha ha2 hthreshold n
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have halpha (p : iota × Fin (n + 1)) : 0 < alpha p := by
    exact refinedLagrangeWeight_pos (Nat.succ_pos n)
      (residualLagrangeAlpha_pos C hk0) p
  have href : reference ∈ positiveCoordinates (iota × Fin (n + 1)) :=
    platformResidualRefinementReference_mem_positiveCoordinates
      C k a hk ha ha2 hthreshold n
  have hyr (p : iota × Fin (n + 1)) : y < reference p :=
    hya.trans_le (platformResidualRefinementReference_mem_Icc
      C k a hk ha ha2 hthreshold n p).1
  have hpotential' :
      0 < Real.log y + ∑ p, alpha p * Real.log (reference p - y) := by
    simpa only [platformResidualRefinementExteriorPotential,
      abs_of_pos hy, alpha, reference] using! hpotential
  have hstrict := inverseMonomial_lt_div_lagrangePhiValue_of_logPotential_pos
    alpha reference href hy hyr hpotential'
  simpa only [platformResidualRefinementPositiveInverseValue,
    alpha, reference] using!
      lagrangeInverseValue_lt_comparison alpha reference halpha href
        hy hyr (inverseMonomial_pos alpha reference).le hstrict
theorem lt_platformResidualRefinementNegativeInverseValue_of_potential_pos
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ)
    {y s : ℝ} (hy : y < 0)
    (hsep : IsResidualSeparationPoint
      (platformReferenceResidualConfiguration C k a hk ha ha1 ha2
        hthreshold n) k s)
    (hpotential : 0 <
      platformResidualRefinementExteriorPotential C k a
        hk ha ha2 hthreshold n y) :
    y < platformResidualRefinementNegativeInverseValue C k a
      hk ha ha2 hthreshold n := by
  rw [platformResidualRefinementNegativeInverseValue_eq_residual
    C k a hk ha ha1 ha2 hthreshold n]
  let Q := platformReferenceResidualConfiguration C k a hk ha ha1 ha2
    hthreshold n
  let W := lagrangeInverseValue (residualLagrangeAlpha Q k) Q.location
    (-residualScale Q k)
  change y < W
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hyPotentialQ : 0 < residualPotential Q k y := by
    have heq := residualPotential_platformReferenceResidualConfiguration
      C k a hk ha ha1 ha2 hthreshold n (hy.trans ha)
    change 0 < residualPotential Q k y
    rw [heq]
    exact mul_pos hk0 hpotential
  have hyPsiLt : residualPsi Q k y < -residualScale Q k :=
    (residualPotential_pos_iff_psi_lt_neg_scale_of_neg Q hk0 hy).mp
      hyPotentialQ
  have hWneg : W < 0 :=
    residual_lagrangeInverseValue_neg_lt_zero_of_separation Q hk0 hsep
  have hpsiW : residualPsi Q k W = -residualScale Q k :=
    residualPsi_lagrangeInverseValue_neg_eq_neg_scale_of_separation
      Q hk0 hsep
  by_contra hnot
  have hWleY : W ≤ y := le_of_not_gt hnot
  have hpsiLe := (residualPsi_strictMonoOn_nonpos Q hk0).monotoneOn
    hWneg.le hy.le hWleY
  rw [hpsiW] at hpsiLe
  linarith
theorem platformResidualRefinementNegativeInverseValue_lt_of_potential_neg
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ)
    {y s : ℝ} (hy : y < 0)
    (hsep : IsResidualSeparationPoint
      (platformReferenceResidualConfiguration C k a hk ha ha1 ha2
        hthreshold n) k s)
    (hpotential :
      platformResidualRefinementExteriorPotential C k a
        hk ha ha2 hthreshold n y < 0) :
    platformResidualRefinementNegativeInverseValue C k a
        hk ha ha2 hthreshold n < y := by
  rw [platformResidualRefinementNegativeInverseValue_eq_residual
    C k a hk ha ha1 ha2 hthreshold n]
  let Q := platformReferenceResidualConfiguration C k a hk ha ha1 ha2
    hthreshold n
  let W := lagrangeInverseValue (residualLagrangeAlpha Q k) Q.location
    (-residualScale Q k)
  change W < y
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hyPotentialQ : residualPotential Q k y < 0 := by
    have heq := residualPotential_platformReferenceResidualConfiguration
      C k a hk ha ha1 ha2 hthreshold n (hy.trans ha)
    change residualPotential Q k y < 0
    rw [heq]
    exact mul_neg_of_pos_of_neg hk0 hpotential
  have hyPsiGt : -residualScale Q k < residualPsi Q k y :=
    (residualPotential_neg_iff_neg_scale_lt_psi_of_neg Q hk0 hy).mp
      hyPotentialQ
  have hWneg : W < 0 :=
    residual_lagrangeInverseValue_neg_lt_zero_of_separation Q hk0 hsep
  have hpsiW : residualPsi Q k W = -residualScale Q k :=
    residualPsi_lagrangeInverseValue_neg_eq_neg_scale_of_separation
      Q hk0 hsep
  by_contra hnot
  have hyLeW : y ≤ W := le_of_not_gt hnot
  have hpsiLe := (residualPsi_strictMonoOn_nonpos Q hk0).monotoneOn
    hy.le hWneg.le hyLeW
  rw [hpsiW] at hpsiLe
  linarith
def IsNegativeSlopeExteriorCrossing (P : ℝ → ℝ) (x : ℝ) : Prop :=
  x < 0 ∧
    (∀ l < x, ∃ y, l < y ∧ y < x ∧ 0 < P y) ∧
    (∀ u > x, ∃ y, x < y ∧ y < u ∧ y < 0 ∧ P y < 0)
def IsPositiveSlopeExteriorCrossing
    (P : ℝ → ℝ) (a x : ℝ) : Prop :=
  0 < x ∧ x < a ∧
    (∀ l < x, ∃ y, l < y ∧ 0 < y ∧ y < x ∧ P y < 0) ∧
    (∀ u > x, ∃ y, x < y ∧ y < u ∧ y < a ∧ 0 < P y)
theorem tendsto_platformResidualRefinementPositiveInverseValue
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {xPlus s : ℝ} (hxPlusS : xPlus < s)
    (hs : 0 < s) (hsa : s < a)
    (hbarrier : 0 < platformReferenceExteriorPotentialLimit C k a
      hk ha ha2 hthreshold s)
    (hcrossing : IsPositiveSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold) a xPlus) :
    Tendsto
      (fun n ↦ platformResidualRefinementPositiveInverseValue C k a
        hk ha ha2 hthreshold n)
      atTop (nhds xPlus) := by
  have hsep := eventually_platformReferenceResidualConfiguration_separated
    C k a hk ha ha1 ha2 hthreshold hs hsa hbarrier
  rw [tendsto_order]
  constructor
  · intro l hl
    obtain ⟨y, hly, hy, hyx, hyPotential⟩ := hcrossing.2.2.1 l hl
    have hyS : y < s := hyx.trans hxPlusS
    have hyLimit := tendsto_platformResidualRefinement_exteriorPotential
      C k a hk ha ha2 hthreshold (hyS.trans hsa)
    have hyDiscrete := hyLimit.eventually (Iio_mem_nhds hyPotential)
    filter_upwards [hsep, hyDiscrete] with n hnsep hnPotential
    exact hly.trans
      (lt_platformResidualRefinementPositiveInverseValue_of_separated
        C k a hk ha ha1 ha2 hthreshold n hy hyS hsa
          hnsep hnPotential)
  · intro u hu
    obtain ⟨y, hxy, hyu, hya, hyPotential⟩ := hcrossing.2.2.2 u hu
    have hyLimit := tendsto_platformResidualRefinement_exteriorPotential
      C k a hk ha ha2 hthreshold hya
    have hyDiscrete := hyLimit.eventually (Ioi_mem_nhds hyPotential)
    filter_upwards [hyDiscrete] with n hnPotential
    exact
      (platformResidualRefinementPositiveInverseValue_lt_of_potential_pos
        C k a hk ha ha2 hthreshold n
          (hcrossing.1.trans hxy) hya hnPotential).trans hyu
theorem tendsto_platformResidualRefinementNegativeInverseValue
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {xMinus s : ℝ} (hs : 0 < s) (hsa : s < a)
    (hbarrier : 0 < platformReferenceExteriorPotentialLimit C k a
      hk ha ha2 hthreshold s)
    (hcrossing : IsNegativeSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold) xMinus) :
    Tendsto
      (fun n ↦ platformResidualRefinementNegativeInverseValue C k a
        hk ha ha2 hthreshold n)
      atTop (nhds xMinus) := by
  have hsep := eventually_platformReferenceResidualConfiguration_separated
    C k a hk ha ha1 ha2 hthreshold hs hsa hbarrier
  rw [tendsto_order]
  constructor
  · intro l hl
    obtain ⟨y, hly, hyx, hyPotential⟩ := hcrossing.2.1 l hl
    have hy : y < 0 := hyx.trans hcrossing.1
    have hyLimit := tendsto_platformResidualRefinement_exteriorPotential
      C k a hk ha ha2 hthreshold (hy.trans ha)
    have hyDiscrete := hyLimit.eventually (Ioi_mem_nhds hyPotential)
    filter_upwards [hsep, hyDiscrete] with n hnsep hnPotential
    exact hly.trans
      (lt_platformResidualRefinementNegativeInverseValue_of_potential_pos
        C k a hk ha ha1 ha2 hthreshold n hy hnsep hnPotential)
  · intro u hu
    obtain ⟨y, hxy, hyu, hy, hyPotential⟩ := hcrossing.2.2 u hu
    have hyLimit := tendsto_platformResidualRefinement_exteriorPotential
      C k a hk ha ha2 hthreshold (hy.trans ha)
    have hyDiscrete := hyLimit.eventually (Iio_mem_nhds hyPotential)
    filter_upwards [hsep, hyDiscrete] with n hnsep hnPotential
    exact
      (platformResidualRefinementNegativeInverseValue_lt_of_potential_neg
        C k a hk ha ha1 ha2 hthreshold n hy hnsep hnPotential).trans hyu
theorem eventually_inverseWidthSeries_platformResidualRefinement_eq_roots
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {s : ℝ} (hs : 0 < s) (hsa : s < a)
    (hbarrier : 0 < platformReferenceExteriorPotentialLimit C k a
      hk ha ha2 hthreshold s) :
    ∀ᶠ n in atTop,
      inverseWidthSeries (platformResidualRefinementAlpha C k n)
          (platformResidualRefinementReference C k a
            hk ha ha2 hthreshold n) =
        platformResidualRefinementPositiveInverseValue C k a
            hk ha ha2 hthreshold n -
          platformResidualRefinementNegativeInverseValue C k a
            hk ha ha2 hthreshold n := by
  have hsep := eventually_platformReferenceResidualConfiguration_separated
    C k a hk ha ha1 ha2 hthreshold hs hsa hbarrier
  filter_upwards [hsep] with n hnsep
  let Q := platformReferenceResidualConfiguration C k a hk ha ha1 ha2
    hthreshold n
  have hwidth := inverseWidthSeries_residual_eq_inverseValue_sub_neg
    Q (zero_lt_one.trans_le hk) hnsep
  simpa only [Q,
    residualLagrangeAlpha_platformReferenceResidualConfiguration,
    platformReferenceResidualConfiguration_location,
    residualScale_platformReferenceResidualConfiguration,
    platformResidualRefinementPositiveInverseValue,
    platformResidualRefinementNegativeInverseValue] using! hwidth
theorem tendsto_inverseWidthSeries_platformResidualRefinement_crossings
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {xMinus xPlus s : ℝ} (hxPlusS : xPlus < s)
    (hs : 0 < s) (hsa : s < a)
    (hbarrier : 0 < platformReferenceExteriorPotentialLimit C k a
      hk ha ha2 hthreshold s)
    (hminus : IsNegativeSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold) xMinus)
    (hplus : IsPositiveSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold) a xPlus) :
    Tendsto
      (fun n ↦ inverseWidthSeries
        (platformResidualRefinementAlpha C k n)
        (platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n))
      atTop (nhds (xPlus - xMinus)) := by
  have hpositive := tendsto_platformResidualRefinementPositiveInverseValue
    C k a hk ha ha1 ha2 hthreshold hxPlusS hs hsa hbarrier hplus
  have hnegative := tendsto_platformResidualRefinementNegativeInverseValue
    C k a hk ha ha1 ha2 hthreshold hs hsa hbarrier hminus
  apply (hpositive.sub hnegative).congr'
  filter_upwards
      [eventually_inverseWidthSeries_platformResidualRefinement_eq_roots
        C k a hk ha ha1 ha2 hthreshold hs hsa hbarrier] with n hn
  exact hn.symm
theorem two_mul_tsum_platformReferenceScaledLagrangeCoefficientLimit_eq_crossingWidth
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {xMinus xPlus s : ℝ} (hxPlusS : xPlus < s)
    (hs : 0 < s) (hsa : s < a)
    (hbarrier : 0 < platformReferenceExteriorPotentialLimit C k a
      hk ha ha2 hthreshold s)
    (hminus : IsNegativeSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold) xMinus)
    (hplus : IsPositiveSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold) a xPlus) :
    2 * ∑' j,
        platformReferenceScaledLagrangeCoefficientLimit C k a
          hk ha ha2 hthreshold (2 * j + 1) =
      xPlus - xMinus := by
  have hlogBarrier : 0 < platformReferenceExteriorLogPotentialLimit
      C k a hk ha ha2 hthreshold s := by
    rw [← platformReferenceExteriorPotentialLimit_eq_logPotentialLimit
      C k a hk ha ha2 hthreshold hs]
    exact hbarrier
  have hcoefficient :=
    tendsto_inverseWidthSeries_platformResidualRefinement
      C k a hk ha ha2 hthreshold hs hsa hlogBarrier
  have hcrossings :=
    tendsto_inverseWidthSeries_platformResidualRefinement_crossings
      C k a hk ha ha1 ha2 hthreshold hxPlusS hs hsa hbarrier
        hminus hplus
  exact tendsto_nhds_unique hcoefficient hcrossings
end
end Erdos1038
end
section
open Filter Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
variable {iota : Type*} [Fintype iota] [LinearOrder iota]
def platformReferenceDirectionalCoefficientMajorant
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (s : ℝ)
    (j : ℕ) : ℝ :=
  (2 / a) * (2 * (((2 * j + 1 : ℕ) : ℝ))) *
    platformReferenceBaseCoefficientMajorant C k a
      hk ha ha2 hthreshold s j
theorem summable_platformReferenceDirectionalCoefficientMajorant
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {s : ℝ}
    (hlimit : 0 < platformReferenceExteriorLogPotentialLimit C k a
      hk ha ha2 hthreshold s) :
    Summable (platformReferenceDirectionalCoefficientMajorant C k a
      hk ha ha2 hthreshold s) := by
  let ratio := platformReferenceCoefficientRatio C k a
    hk ha ha2 hthreshold s
  have hratio : ratio ∈ Ioo (0 : ℝ) 1 := by
    simpa only [ratio] using! platformReferenceCoefficientRatio_mem_Ioo
      C k a hk ha ha2 hthreshold hlimit
  have hnorm : ‖ratio‖ < (1 : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_pos hratio.1]
    exact hratio.2
  have hfull : Summable (fun n : ℕ ↦ (n : ℝ) * ratio ^ n) := by
    simpa only [pow_one] using!
      (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 1 hnorm)
  have hinjective : Function.Injective (fun j : ℕ ↦ 2 * j + 1) := by
    intro j l hjl
    apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
    exact Nat.add_right_cancel hjl
  have hodd : Summable (fun j : ℕ ↦
      (((2 * j + 1 : ℕ) : ℝ)) * ratio ^ (2 * j + 1)) :=
    hfull.comp_injective hinjective
  exact (hodd.mul_left ((2 / a) * 2 * s)).congr (fun j ↦ by
    simp only [platformReferenceDirectionalCoefficientMajorant,
      platformReferenceBaseCoefficientMajorant, ratio]
    ring)
theorem eventually_norm_scaledLagrangeCoefficientDirectional_platformResidualRefinement_le
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {s : ℝ} (hs : 0 < s) (hsa : s < a)
    (hlimit : 0 < platformReferenceExteriorLogPotentialLimit C k a
      hk ha ha2 hthreshold s) :
    ∀ᶠ n in atTop, ∀ j,
      ‖scaledLagrangeCoefficientDirectional
          (platformResidualRefinementAlpha C k n) (2 * j + 1)
          (platformResidualRefinementReference C k a
            hk ha ha2 hthreshold n)
          (platformResidualRefinementTarget C n)‖ ≤
        platformReferenceDirectionalCoefficientMajorant C k a
          hk ha ha2 hthreshold s j := by
  filter_upwards
      [eventually_norm_scaledLagrangeCoefficient_platformResidualRefinement_le
        C k a hk ha ha2 hthreshold hs hsa hlimit] with n hbase
  intro j
  let alpha := platformResidualRefinementAlpha C k n
  let reference := platformResidualRefinementReference C k a
    hk ha ha2 hthreshold n
  let target := platformResidualRefinementTarget C n
  let degree : ℕ := 2 * j + 1
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have halpha (p : iota × Fin (n + 1)) : 0 < alpha p := by
    exact refinedLagrangeWeight_pos (Nat.succ_pos n)
      (residualLagrangeAlpha_pos C hk0) p
  have href : reference ∈ positiveCoordinates (iota × Fin (n + 1)) := by
    exact platformResidualRefinementReference_mem_positiveCoordinates
      C k a hk ha ha2 hthreshold n
  have hsumAlpha : (∑ p, alpha p) = 1 / k := by
    have hsum :=
      sum_platformResidualRefinementAlpha_mul C k n (fun _p ↦ (1 : ℝ))
    simp only [platformResidualRefinementAlpha, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum
    have hden : (n : ℝ) + 1 ≠ 0 := by positivity
    rw [one_div, inv_mul_cancel₀ hden] at hsum
    simp only [mul_one] at hsum
    rw [sum_residualLagrangeAlpha] at hsum
    exact hsum
  have hsumAlphaLe : (∑ p, alpha p) ≤ 1 := by
    rw [hsumAlpha]
    exact (div_le_one hk0).2 hk
  have hdegreeSub : (((degree - 1 : ℕ) : ℝ)) ≤ (degree : ℝ) := by
    exact_mod_cast Nat.sub_le degree 1
  have hdegreeNonneg : 0 ≤ (degree : ℝ) := Nat.cast_nonneg degree
  have hdegreeMul : (degree : ℝ) * (∑ p, alpha p) ≤ degree := by
    simpa only [mul_one] using!
      mul_le_mul_of_nonneg_left hsumAlphaLe hdegreeNonneg
  have hdegreeBound :
      (degree : ℝ) * (∑ p, alpha p) + (degree - 1 : ℕ) ≤
        2 * (degree : ℝ) := by
    exact add_le_add hdegreeMul hdegreeSub |>.trans_eq (by ring)
  have hrelative (p : iota × Fin (n + 1)) :
      |(target p - reference p) / reference p| ≤ 2 / a := by
    exact platformResidualRefinement_relativeDisplacement_le
      C hk ha ha2 hthreshold n p
  have hdirection := abs_scaledLagrangeCoefficientDirectional_le
    alpha reference target halpha (n := degree) (by omega)
    (B := 2 / a) hrelative
  have hcoefficientNonneg :
      0 ≤ scaledLagrangeCoefficient alpha degree reference :=
    scaledLagrangeCoefficient_nonneg alpha reference halpha href degree
  have hcoefficientLe :
      scaledLagrangeCoefficient alpha degree reference ≤
        platformReferenceBaseCoefficientMajorant C k a
          hk ha ha2 hthreshold s j := by
    simpa only [alpha, reference, degree, Real.norm_eq_abs,
      abs_of_nonneg hcoefficientNonneg] using! hbase j
  have hBNonneg : 0 ≤ 2 / a := div_nonneg (by norm_num) ha.le
  have htwoDegreeNonneg : 0 ≤ 2 * (degree : ℝ) := by positivity
  rw [Real.norm_eq_abs]
  calc
    |scaledLagrangeCoefficientDirectional alpha degree reference target| ≤
        (2 / a) *
            ((degree : ℝ) * (∑ p, alpha p) + (degree - 1 : ℕ)) *
          scaledLagrangeCoefficient alpha degree reference := hdirection
    _ ≤ (2 / a) * (2 * (degree : ℝ)) *
          scaledLagrangeCoefficient alpha degree reference :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdegreeBound hBNonneg)
        hcoefficientNonneg
    _ ≤ (2 / a) * (2 * (degree : ℝ)) *
          platformReferenceBaseCoefficientMajorant C k a
            hk ha ha2 hthreshold s j :=
      mul_le_mul_of_nonneg_left hcoefficientLe
        (mul_nonneg hBNonneg htwoDegreeNonneg)
    _ = platformReferenceDirectionalCoefficientMajorant C k a
          hk ha ha2 hthreshold s j := by
      rfl
end
end Erdos1038
end
section
open Filter Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
variable {iota : Type*} [Fintype iota] [LinearOrder iota]
theorem tendsto_inverseWidthSeriesDirectional_platformResidualRefinement
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {s : ℝ} (hs : 0 < s) (hsa : s < a)
    (hlimit : 0 < platformReferenceExteriorLogPotentialLimit C k a
      hk ha ha2 hthreshold s) :
    Tendsto
      (fun n ↦ inverseWidthSeriesDirectional
        (platformResidualRefinementAlpha C k n)
        (platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n)
        (platformResidualRefinementTarget C n))
      atTop
      (nhds (2 * ∑' j,
        platformReferenceScaledLagrangeCoefficientDirectionalLimit
          C k a hk ha ha2 hthreshold (2 * j + 1))) := by
  apply tendsto_inverseWidthSeriesDirectional_of_dominated_coefficients
    (fun n ↦ iota × Fin (n + 1))
    (fun n ↦ platformResidualRefinementAlpha C k n)
    (fun n ↦ platformResidualRefinementReference C k a
      hk ha ha2 hthreshold n)
    (fun n ↦ platformResidualRefinementTarget C n)
    (fun j ↦
      platformReferenceScaledLagrangeCoefficientDirectionalLimit
        C k a hk ha ha2 hthreshold (2 * j + 1))
    (platformReferenceDirectionalCoefficientMajorant C k a
      hk ha ha2 hthreshold s)
  · exact summable_platformReferenceDirectionalCoefficientMajorant
      C k a hk ha ha2 hthreshold hlimit
  · intro j
    exact
      tendsto_scaledLagrangeCoefficientDirectional_platformRefinement
        C k a hk ha ha2 hthreshold (by omega)
  · exact
      eventually_norm_scaledLagrangeCoefficientDirectional_platformResidualRefinement_le
        C k a hk ha ha2 hthreshold hs hsa hlimit
end
end Erdos1038
end
section
open Set
open scoped BigOperators
namespace Erdos1038
noncomputable section
theorem lagrangeInverseValue_inverseMonomial_eq_tsum_scaled
    {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) (hd : d ∈ positiveCoordinates iota) :
    lagrangeInverseValue a d (inverseMonomial a d) =
      ∑' n : ℕ, scaledLagrangeCoefficient a n d := by
  unfold lagrangeInverseValue
  apply tsum_congr
  intro n
  exact
    (scaledLagrangeCoefficient_eq_inverseCoeff_mul_pow a d hd n).symm
theorem lagrangeInverseValue_neg_inverseMonomial_eq_tsum_signed_scaled
    {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) (hd : d ∈ positiveCoordinates iota) :
    lagrangeInverseValue a d (-inverseMonomial a d) =
      ∑' n : ℕ, (-1 : ℝ) ^ n * scaledLagrangeCoefficient a n d := by
  unfold lagrangeInverseValue
  apply tsum_congr
  intro n
  rw [show -inverseMonomial a d =
      (-1 : ℝ) * inverseMonomial a d by ring, mul_pow,
    scaledLagrangeCoefficient_eq_inverseCoeff_mul_pow a d hd n]
  ring
theorem inverseWidthSeries_eq_inverseValue_sub_neg
    {iota : Type*} [Fintype iota]
    (a d : iota → ℝ) (hd : d ∈ positiveCoordinates iota)
    (hsum : Summable (fun n : ℕ ↦ scaledLagrangeCoefficient a n d)) :
    inverseWidthSeries a d =
      lagrangeInverseValue a d (inverseMonomial a d) -
        lagrangeInverseValue a d (-inverseMonomial a d) := by
  let coefficient : ℕ → ℝ :=
    fun n ↦ scaledLagrangeCoefficient a n d
  have hsum' : Summable coefficient := by
    simpa only [coefficient] using! hsum
  have hinjEven : Function.Injective (fun j : ℕ ↦ 2 * j) := by
    intro m n hmn
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmn
  have hinjOdd : Function.Injective (fun j : ℕ ↦ 2 * j + 1) := by
    intro m n hmn
    exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel hmn)
  have hEven : Summable (fun j ↦ coefficient (2 * j)) := by
    simpa only [Function.comp_apply] using! hsum'.comp_injective hinjEven
  have hOdd : Summable (fun j ↦ coefficient (2 * j + 1)) := by
    simpa only [Function.comp_apply] using! hsum'.comp_injective hinjOdd
  let signed : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * coefficient n
  have hSignedEven : Summable (fun j ↦ signed (2 * j)) := by
    simpa only [signed, pow_mul, neg_one_sq, one_pow, one_mul] using! hEven
  have hSignedOdd : Summable (fun j ↦ signed (2 * j + 1)) := by
    simpa [signed, pow_add, pow_mul] using! hOdd.neg
  have hsplit :
      (∑' j, coefficient (2 * j)) + (∑' j, coefficient (2 * j + 1)) =
        ∑' n, coefficient n :=
    tsum_even_add_odd hEven hOdd
  have hsplitSigned :
      (∑' j, signed (2 * j)) + (∑' j, signed (2 * j + 1)) =
        ∑' n, signed n :=
    tsum_even_add_odd hSignedEven hSignedOdd
  have hsignedEven :
      (∑' j, signed (2 * j)) = ∑' j, coefficient (2 * j) := by
    apply tsum_congr
    intro j
    simp [signed, pow_mul]
  have hsignedOdd :
      (∑' j, signed (2 * j + 1)) =
        -∑' j, coefficient (2 * j + 1) := by
    rw [← tsum_neg]
    apply tsum_congr
    intro j
    simp [signed, pow_add, pow_mul]
  rw [inverseWidthSeries,
    lagrangeInverseValue_inverseMonomial_eq_tsum_scaled a d hd,
    lagrangeInverseValue_neg_inverseMonomial_eq_tsum_signed_scaled a d hd]
  change 2 * ∑' j, coefficient (2 * j + 1) =
    (∑' n, coefficient n) - ∑' n, signed n
  rw [← hsplit, ← hsplitSigned, hsignedEven, hsignedOdd]
  ring
end
end Erdos1038
end
section
open Filter Metric Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
private lemma inverseMonomial_antitone_coordinates
    {iota : Type*} [Fintype iota]
    (gamma d e : iota → ℝ)
    (hgamma : ∀ i, 0 ≤ gamma i)
    (hd : d ∈ positiveCoordinates iota)
    (hde : ∀ i, d i ≤ e i) :
    inverseMonomial gamma e ≤ inverseMonomial gamma d := by
  unfold inverseMonomial
  apply Real.exp_le_exp.mpr
  apply neg_le_neg
  apply Finset.sum_le_sum
  intro i _hi
  exact mul_le_mul_of_nonneg_left
    (Real.strictMonoOn_log.monotoneOn (hd i)
      ((hd i).trans_le (hde i)) (hde i)) (hgamma i)
private lemma scaledLagrangeCoefficient_antitone_coordinates
    {iota : Type*} [Fintype iota]
    (alpha d e : iota → ℝ)
    (halpha : ∀ i, 0 < alpha i)
    (hd : d ∈ positiveCoordinates iota)
    (hde : ∀ i, d i ≤ e i) (degree : ℕ) :
    scaledLagrangeCoefficient alpha degree e ≤
      scaledLagrangeCoefficient alpha degree d := by
  classical
  by_cases hdegree : degree = 0
  · subst degree
    have he : e ∈ positiveCoordinates iota := fun i ↦
      (hd i).trans_le (hde i)
    rw [scaledLagrangeCoefficient_eq_inverseCoeff_mul_pow alpha e he 0,
      scaledLagrangeCoefficient_eq_inverseCoeff_mul_pow alpha d hd 0,
      PowerSeries.coeff_zero_lagrangeInversePowerSeries]
    simp
  unfold scaledLagrangeCoefficient scaledLagrangeTerm
  apply Finset.sum_le_sum
  intro r hr
  have hgamma := lagrangeExponent_nonneg alpha
    (fun i ↦ (halpha i).le) degree r
  have hmono := inverseMonomial_antitone_coordinates
    (lagrangeExponent alpha degree r) d e hgamma hd hde
  exact mul_le_mul_of_nonneg_left hmono
    (scaledLagrangePrefactor_pos alpha halpha
      (Nat.pos_of_ne_zero hdegree) r).le
private lemma hasDerivAt_scaledLagrangeCoefficient_line_at
    {iota : Type*} [Fintype iota]
    (alpha reference target : iota → ℝ) (degree : ℕ)
    {t : ℝ}
    (ht : AffineMap.lineMap (k := ℝ) reference target t ∈
      positiveCoordinates iota) :
    HasDerivAt
      (scaledLagrangeCoefficient alpha degree ∘
        AffineMap.lineMap (k := ℝ) reference target)
      (scaledLagrangeCoefficientDirectional alpha degree
        (AffineMap.lineMap (k := ℝ) reference target t)
        (AffineMap.lineMap (k := ℝ) reference target (t + 1))) t := by
  let line := AffineMap.lineMap (k := ℝ) reference target
  have hlocal := hasDerivAt_scaledLagrangeCoefficient_line
    alpha degree
    (reference := line t) (target := line (t + 1)) ht
  have hshift : HasDerivAt (fun u : ℝ ↦ u - t) 1 t := by
    simpa using! (hasDerivAt_id t).sub_const t
  have hlocal' : HasDerivAt
      (scaledLagrangeCoefficient alpha degree ∘
        AffineMap.lineMap (k := ℝ) (line t) (line (t + 1)))
      (scaledLagrangeCoefficientDirectional alpha degree
        (line t) (line (t + 1))) (t - t) := by
    simpa using! hlocal
  have hcomp := hlocal'.comp_sub_const t t
  have hfunction :
      (fun u ↦ (scaledLagrangeCoefficient alpha degree ∘
        AffineMap.lineMap (k := ℝ) (line t) (line (t + 1))) (u - t)) =
      (scaledLagrangeCoefficient alpha degree ∘ line) := by
    funext u
    apply congrArg (scaledLagrangeCoefficient alpha degree)
    funext i
    change (u - t) *
        (((t + 1) * (target i - reference i) + reference i) -
          (t * (target i - reference i) + reference i)) +
          (t * (target i - reference i) + reference i) =
      u * (target i - reference i) + reference i
    ring
  rw [hfunction] at hcomp
  exact hcomp
private lemma abs_line_relative_velocity_le_sum
    {iota : Type*} [Fintype iota]
    (reference target lower : iota → ℝ) {t : ℝ}
    (hlower : lower ∈ positiveCoordinates iota)
    (hlt : ∀ i, lower i ≤
      AffineMap.lineMap (k := ℝ) reference target t i) (i : iota) :
    |(AffineMap.lineMap (k := ℝ) reference target (t + 1) i -
          AffineMap.lineMap (k := ℝ) reference target t i) /
        AffineMap.lineMap (k := ℝ) reference target t i| ≤
      ∑ j, |target j - reference j| / lower j := by
  let line := AffineMap.lineMap (k := ℝ) reference target
  have htpos : 0 < line t i := (hlower i).trans_le (hlt i)
  have htermNonneg (j : iota) :
      0 ≤ |target j - reference j| / lower j :=
    div_nonneg (abs_nonneg _) (hlower j).le
  have hsingle : |target i - reference i| / lower i ≤
      ∑ j, |target j - reference j| / lower j :=
    Finset.single_le_sum (fun j _hj ↦ htermNonneg j) (Finset.mem_univ i)
  calc
    |(line (t + 1) i - line t i) / line t i| =
        |target i - reference i| / line t i := by
      rw [abs_div, abs_of_pos htpos]
      congr 1
      change |((t + 1) * (target i - reference i) + reference i) -
          (t * (target i - reference i) + reference i)| =
        |target i - reference i|
      congr 1
      ring
    _ ≤ |target i - reference i| / lower i := by
      exact div_le_div_of_nonneg_left (abs_nonneg _)
        (hlower i) (hlt i)
    _ ≤ ∑ j, |target j - reference j| / lower j := hsingle
private lemma directional_coefficient_degree_majorant
    {iota : Type*} [Fintype iota]
    (alpha reference target : iota → ℝ)
    (halpha : ∀ i, 0 < alpha i)
    (href : reference ∈ positiveCoordinates iota)
    {degree : ℕ} (hdegree : 0 < degree)
    {B : ℝ} (hB : 0 ≤ B)
    (hratio : ∀ i,
      |(target i - reference i) / reference i| ≤ B) :
    |scaledLagrangeCoefficientDirectional alpha degree
        reference target| ≤
      (B * ((∑ i, alpha i) + 1)) *
        (((degree : ℝ) + 1) *
          scaledLagrangeCoefficient alpha degree reference) := by
  have hraw := abs_scaledLagrangeCoefficientDirectional_le
    alpha reference target halpha hdegree hratio
  have hsumAlpha : 0 ≤ ∑ i, alpha i :=
    Finset.sum_nonneg fun i _hi ↦ (halpha i).le
  have hcoeff := scaledLagrangeCoefficient_nonneg
    alpha reference halpha href degree
  have hsub : ((degree - 1 : ℕ) : ℝ) ≤ degree := by
    exact_mod_cast Nat.sub_le degree 1
  have hdegreeBound :
      (degree : ℝ) * (∑ i, alpha i) + (degree - 1 : ℕ) ≤
        ((∑ i, alpha i) + 1) * ((degree : ℝ) + 1) := by
    nlinarith
  calc
    |scaledLagrangeCoefficientDirectional alpha degree reference target| ≤
        B * ((degree : ℝ) * (∑ i, alpha i) + (degree - 1 : ℕ)) *
          scaledLagrangeCoefficient alpha degree reference := hraw
    _ ≤ (B * ((∑ i, alpha i) + 1) * ((degree : ℝ) + 1)) *
          scaledLagrangeCoefficient alpha degree reference := by
      have hconstant :
          B * ((degree : ℝ) * (∑ i, alpha i) + (degree - 1 : ℕ)) ≤
            B * ((∑ i, alpha i) + 1) * ((degree : ℝ) + 1) := by
        calc
          B * ((degree : ℝ) * (∑ i, alpha i) + (degree - 1 : ℕ)) ≤
              B * (((∑ i, alpha i) + 1) * ((degree : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hdegreeBound hB
          _ = B * ((∑ i, alpha i) + 1) * ((degree : ℝ) + 1) := by ring
      exact mul_le_mul_of_nonneg_right
        hconstant hcoeff
    _ = (B * ((∑ i, alpha i) + 1)) *
        (((degree : ℝ) + 1) *
          scaledLagrangeCoefficient alpha degree reference) := by ring
private lemma exists_strict_lower_scale
    {iota : Type*} [Fintype iota]
    (alpha reference : iota → ℝ)
    {s : ℝ} (hsref : ∀ i, s < reference i)
    (hpotential : 0 < Real.log s +
      ∑ i, alpha i * Real.log (reference i - s)) :
    ∃ c < 1, 0 < c ∧ (∀ i, s < c * reference i) ∧
      0 < Real.log s +
        ∑ i, alpha i * Real.log (c * reference i - s) := by
  let potential : ℝ → ℝ := fun c ↦ Real.log s +
    ∑ i, alpha i * Real.log (c * reference i - s)
  have hcontinuous : ContinuousAt potential 1 := by
    have hsum := HasDerivAt.sum (u := Finset.univ) fun i _hi ↦ by
      have hlinear : HasDerivAt
          (fun c : ℝ ↦ c * reference i - s) (reference i) 1 := by
        convert! ((hasDerivAt_id 1).mul_const (reference i)).sub_const s using 1
        ring
      have hgap : 1 * reference i - s ≠ 0 :=
        sub_ne_zero.mpr (by simpa using! ne_of_gt (hsref i))
      exact (hlinear.log hgap).const_mul (alpha i)
    have hc := (hsum.const_add (Real.log s)).continuousAt
    convert! hc using 1
    funext c
    simp only [potential, Finset.sum_apply]
  have hpotentialOne : 0 < potential 1 := by
    simpa only [potential, one_mul] using! hpotential
  have heventPotential : ∀ᶠ c in nhds (1 : ℝ), 0 < potential c :=
    hcontinuous.eventually (Ioi_mem_nhds hpotentialOne)
  have heventPos : ∀ᶠ c in nhds (1 : ℝ), 0 < c :=
    Ioi_mem_nhds zero_lt_one
  have heventGap : ∀ᶠ c in nhds (1 : ℝ),
      ∀ i, s < c * reference i := by
    rw [eventually_all]
    intro i
    have hcontinuousCoordinate : ContinuousAt
        (fun c : ℝ ↦ c * reference i) 1 :=
      continuousAt_id.mul_const (reference i)
    have hvalue : s < (fun c : ℝ ↦ c * reference i) 1 := by
      simpa using! hsref i
    exact hcontinuousCoordinate.eventually (Ioi_mem_nhds hvalue)
  obtain ⟨c, hc, hcpos, hcgap, hcpotential⟩ :=
    (heventPos.and (heventGap.and heventPotential)).exists_lt
  exact ⟨c, hc, hcpos, hcgap, by simpa only [potential] using! hcpotential⟩
private lemma hasDerivAt_tsum_scaledLagrangeCoefficient_line
    {iota : Type*} [Fintype iota]
    (alpha reference target : iota → ℝ)
    (halpha : ∀ i, 0 < alpha i)
    (href : reference ∈ positiveCoordinates iota)
    {s : ℝ} (hs : 0 < s) (hsref : ∀ i, s < reference i)
    (hpotential : 0 < Real.log s +
      ∑ i, alpha i * Real.log (reference i - s))
    (sign : ℝ) (hsign : |sign| ≤ 1) :
    HasDerivAt
      (fun t ↦ ∑' degree : ℕ,
        sign ^ degree * scaledLagrangeCoefficient alpha degree
          (AffineMap.lineMap (k := ℝ) reference target t))
      (∑' degree : ℕ,
        sign ^ degree * scaledLagrangeCoefficientDirectional alpha degree
          reference target) 0 := by
  classical
  obtain ⟨c, hc, hcpos, hcgap, hcpotential⟩ :=
    exists_strict_lower_scale alpha reference hsref hpotential
  let lower : iota → ℝ := fun i ↦ c * reference i
  let line := AffineMap.lineMap (k := ℝ) reference target
  have hlower : lower ∈ positiveCoordinates iota := by
    intro i
    exact mul_pos hcpos (href i)
  have hstrictLower : inverseMonomial alpha lower <
      s / lagrangePhiValue alpha lower s :=
    inverseMonomial_lt_div_lagrangePhiValue_of_logPotential_pos
      alpha lower hlower hs hcgap hcpotential
  have hweighted : Summable (fun degree : ℕ ↦
      ((degree : ℝ) + 1) *
        scaledLagrangeCoefficient alpha degree lower) :=
    summable_degreeWeight_scaledLagrangeCoefficient_of_lt_comparison
      alpha lower halpha hlower hs hcgap hstrictLower
  let B : ℝ := ∑ i, |target i - reference i| / lower i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _hi ↦
    div_nonneg (abs_nonneg _) (hlower i).le
  let K : ℝ := B * ((∑ i, alpha i) + 1)
  let majorant : ℕ → ℝ := fun degree ↦
    K * (((degree : ℝ) + 1) *
      scaledLagrangeCoefficient alpha degree lower)
  have hmajorant : Summable majorant := by
    exact hweighted.mul_left K
  have heventLower : ∀ᶠ t in nhds (0 : ℝ),
      ∀ i, lower i < line t i := by
    rw [eventually_all]
    intro i
    have hcontinuous :=
      (hasDerivAt_lineMap_coordinate reference target i).continuousAt
    have hzero : lower i < line 0 i := by
      simp only [lower, line, AffineMap.lineMap_apply_zero]
      nlinarith [href i]
    exact hcontinuous.eventually (Ioi_mem_nhds hzero)
  rw [Metric.eventually_nhds_iff] at heventLower
  obtain ⟨epsilon, hepsilon, hball⟩ := heventLower
  have hderiv (degree : ℕ) (t : ℝ) (ht : t ∈ ball 0 epsilon) :
      HasDerivAt
        (fun u ↦ sign ^ degree *
          scaledLagrangeCoefficient alpha degree (line u))
        (sign ^ degree * scaledLagrangeCoefficientDirectional alpha degree
          (line t) (line (t + 1))) t := by
    have htLower := hball ht
    have htpos : line t ∈ positiveCoordinates iota := fun i ↦
      (hlower i).trans (htLower i)
    exact (hasDerivAt_scaledLagrangeCoefficient_line_at
      alpha reference target degree htpos).const_mul (sign ^ degree)
  have hbound (degree : ℕ) (t : ℝ) (ht : t ∈ ball 0 epsilon) :
      ‖sign ^ degree * scaledLagrangeCoefficientDirectional alpha degree
          (line t) (line (t + 1))‖ ≤ majorant degree := by
    have htLower := hball ht
    have htpos : line t ∈ positiveCoordinates iota := fun i ↦
      (hlower i).trans (htLower i)
    have hcoordinates : ∀ i, lower i ≤ line t i :=
      fun i ↦ (htLower i).le
    have hcoefficient := scaledLagrangeCoefficient_antitone_coordinates
      alpha lower (line t) halpha hlower hcoordinates degree
    by_cases hdegree : degree = 0
    · subst degree
      have hzeroCoefficient (d : iota → ℝ)
          (hd : d ∈ positiveCoordinates iota) :
          scaledLagrangeCoefficient alpha 0 d = 0 := by
        rw [scaledLagrangeCoefficient_eq_inverseCoeff_mul_pow alpha d hd 0,
          PowerSeries.coeff_zero_lagrangeInversePowerSeries]
        simp
      have hzeroDirectional :
          scaledLagrangeCoefficientDirectional alpha 0
            (line t) (line (t + 1)) = 0 := by
        simp [scaledLagrangeCoefficientDirectional,
          scaledLagrangeTermDirectional, scaledLagrangePrefactor]
      rw [hzeroDirectional, mul_zero, norm_zero]
      simp [majorant, hzeroCoefficient lower hlower]
    · have hdegreePos : 0 < degree := Nat.pos_of_ne_zero hdegree
      have hratio (i : iota) :
          |(line (t + 1) i - line t i) / line t i| ≤ B := by
        exact abs_line_relative_velocity_le_sum reference target lower
          hlower hcoordinates i
      have hdirectional := directional_coefficient_degree_majorant
        alpha (line t) (line (t + 1)) halpha htpos hdegreePos hB hratio
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have hsignPow : |sign| ^ degree ≤ 1 :=
        pow_le_one₀ (abs_nonneg sign) hsign
      calc
        |sign| ^ degree *
            |scaledLagrangeCoefficientDirectional alpha degree
              (line t) (line (t + 1))| ≤
            |scaledLagrangeCoefficientDirectional alpha degree
              (line t) (line (t + 1))| := by
          exact mul_le_of_le_one_left (abs_nonneg _) hsignPow
        _ ≤ K * (((degree : ℝ) + 1) *
              scaledLagrangeCoefficient alpha degree (line t)) := by
          simpa only [K] using! hdirectional
        _ ≤ K * (((degree : ℝ) + 1) *
              scaledLagrangeCoefficient alpha degree lower) := by
          have hK : 0 ≤ K := mul_nonneg hB (by
            have hsumAlpha : 0 ≤ ∑ i, alpha i :=
              Finset.sum_nonneg fun i _hi ↦ (halpha i).le
            linarith)
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcoefficient (by positivity)) hK
        _ = majorant degree := rfl
  have hrefStrict : inverseMonomial alpha reference <
      s / lagrangePhiValue alpha reference s :=
    inverseMonomial_lt_div_lagrangePhiValue_of_logPotential_pos
      alpha reference href hs hsref hpotential
  have hrefWeighted : Summable (fun degree : ℕ ↦
      ((degree : ℝ) + 1) *
        scaledLagrangeCoefficient alpha degree reference) :=
    summable_degreeWeight_scaledLagrangeCoefficient_of_lt_comparison
      alpha reference halpha href hs hsref hrefStrict
  have hrefSum : Summable (fun degree : ℕ ↦
      sign ^ degree * scaledLagrangeCoefficient alpha degree (line 0)) := by
    have hbase := summable_scaledLagrangeCoefficient_of_degreeWeight
      alpha reference halpha href hrefWeighted
    apply Summable.of_norm_bounded hbase
    intro degree
    simp only [line, AffineMap.lineMap_apply_zero, norm_mul, Real.norm_eq_abs]
    have hsignPow : |sign| ^ degree ≤ 1 :=
      pow_le_one₀ (abs_nonneg sign) hsign
    rw [abs_pow, abs_of_nonneg
      (scaledLagrangeCoefficient_nonneg alpha reference halpha href degree)]
    exact mul_le_of_le_one_left
      (scaledLagrangeCoefficient_nonneg alpha reference halpha href degree)
      hsignPow
  have hsum := hasDerivAt_tsum_of_isPreconnected hmajorant
    isOpen_ball (convex_ball (0 : ℝ) epsilon).isPreconnected
    hderiv hbound (mem_ball_self hepsilon) hrefSum
    (mem_ball_self hepsilon)
  simpa only [line, AffineMap.lineMap_apply_zero, zero_add,
    AffineMap.lineMap_apply_one] using! hsum
theorem hasDerivAt_lagrangeInverseValue_inverseMonomial_line
    {iota : Type*} [Fintype iota]
    (alpha reference target : iota → ℝ)
    (halpha : ∀ i, 0 < alpha i)
    (href : reference ∈ positiveCoordinates iota)
    {s : ℝ} (hs : 0 < s) (hsref : ∀ i, s < reference i)
    (hpotential : 0 < Real.log s +
      ∑ i, alpha i * Real.log (reference i - s)) :
    HasDerivAt
      (fun t ↦ lagrangeInverseValue alpha
        (AffineMap.lineMap (k := ℝ) reference target t)
        (inverseMonomial alpha
          (AffineMap.lineMap (k := ℝ) reference target t)))
      (∑' degree : ℕ,
        scaledLagrangeCoefficientDirectional alpha degree
          reference target) 0 := by
  have hseries := hasDerivAt_tsum_scaledLagrangeCoefficient_line
    alpha reference target halpha href hs hsref hpotential 1 (by norm_num)
  have hpositive : ∀ᶠ t in nhds (0 : ℝ),
      AffineMap.lineMap (k := ℝ) reference target t ∈
        positiveCoordinates iota := by
    change ∀ᶠ t in nhds (0 : ℝ), ∀ i, 0 <
      AffineMap.lineMap (k := ℝ) reference target t i
    rw [eventually_all]
    intro i
    exact (hasDerivAt_lineMap_coordinate reference target i).continuousAt
      |>.eventually (Ioi_mem_nhds (by simpa using! href i))
  have heq : (fun t ↦ lagrangeInverseValue alpha
      (AffineMap.lineMap (k := ℝ) reference target t)
      (inverseMonomial alpha
        (AffineMap.lineMap (k := ℝ) reference target t))) =ᶠ[nhds 0]
      (fun t ↦ ∑' degree : ℕ,
        (1 : ℝ) ^ degree * scaledLagrangeCoefficient alpha degree
          (AffineMap.lineMap (k := ℝ) reference target t)) := by
    filter_upwards [hpositive] with t ht
    simpa only [one_pow, one_mul] using!
      lagrangeInverseValue_inverseMonomial_eq_tsum_scaled alpha
        (AffineMap.lineMap (k := ℝ) reference target t) ht
  simpa only [one_pow, one_mul] using! hseries.congr_of_eventuallyEq heq
theorem hasDerivAt_lagrangeInverseValue_neg_inverseMonomial_line
    {iota : Type*} [Fintype iota]
    (alpha reference target : iota → ℝ)
    (halpha : ∀ i, 0 < alpha i)
    (href : reference ∈ positiveCoordinates iota)
    {s : ℝ} (hs : 0 < s) (hsref : ∀ i, s < reference i)
    (hpotential : 0 < Real.log s +
      ∑ i, alpha i * Real.log (reference i - s)) :
    HasDerivAt
      (fun t ↦ lagrangeInverseValue alpha
        (AffineMap.lineMap (k := ℝ) reference target t)
        (-inverseMonomial alpha
          (AffineMap.lineMap (k := ℝ) reference target t)))
      (∑' degree : ℕ,
        (-1 : ℝ) ^ degree *
          scaledLagrangeCoefficientDirectional alpha degree
            reference target) 0 := by
  have hseries := hasDerivAt_tsum_scaledLagrangeCoefficient_line
    alpha reference target halpha href hs hsref hpotential (-1) (by norm_num)
  have hpositive : ∀ᶠ t in nhds (0 : ℝ),
      AffineMap.lineMap (k := ℝ) reference target t ∈
        positiveCoordinates iota := by
    change ∀ᶠ t in nhds (0 : ℝ), ∀ i, 0 <
      AffineMap.lineMap (k := ℝ) reference target t i
    rw [eventually_all]
    intro i
    exact (hasDerivAt_lineMap_coordinate reference target i).continuousAt
      |>.eventually (Ioi_mem_nhds (by simpa using! href i))
  have heq : (fun t ↦ lagrangeInverseValue alpha
      (AffineMap.lineMap (k := ℝ) reference target t)
      (-inverseMonomial alpha
        (AffineMap.lineMap (k := ℝ) reference target t))) =ᶠ[nhds 0]
      (fun t ↦ ∑' degree : ℕ,
        (-1 : ℝ) ^ degree * scaledLagrangeCoefficient alpha degree
          (AffineMap.lineMap (k := ℝ) reference target t)) := by
    filter_upwards [hpositive] with t ht
    exact lagrangeInverseValue_neg_inverseMonomial_eq_tsum_signed_scaled
      alpha (AffineMap.lineMap (k := ℝ) reference target t) ht
  exact hseries.congr_of_eventuallyEq heq
def lagrangeExteriorPotential {iota : Type*} [Fintype iota]
    (alpha d : iota → ℝ) (x : ℝ) : ℝ :=
  Real.log |x| + ∑ i, alpha i * Real.log (d i - x)
def lagrangeExteriorPotentialXDerivative
    {iota : Type*} [Fintype iota]
    (alpha d : iota → ℝ) (x : ℝ) : ℝ :=
  1 / x - ∑ i, alpha i / (d i - x)
def lagrangeExteriorPotentialMaterialVelocity
    {iota : Type*} [Fintype iota]
    (alpha reference target : iota → ℝ) (x : ℝ) : ℝ :=
  ∑ i, alpha i * (target i - reference i) / (reference i - x)
private theorem lagrangeExteriorPotential_eq_zero_of_abs_fixedPoint
    {iota : Type*} [Fintype iota]
    (alpha d : iota → ℝ)
    (hd : d ∈ positiveCoordinates iota) {x : ℝ}
    (hxd : ∀ i, x < d i)
    (hfixed : |x| = inverseMonomial alpha d * lagrangePhiValue alpha d x) :
    lagrangeExteriorPotential alpha d x = 0 := by
  rw [lagrangeExteriorPotential, hfixed,
    inverseMonomial_mul_lagrangePhiValue_eq_exp_logGap alpha d hxd hd,
    Real.log_exp]
  ring
private theorem eventually_lagrangeInverseBranches_exteriorPotential_zero
    {iota : Type*} [Fintype iota]
    (alpha reference target : iota → ℝ)
    (halpha : ∀ i, 0 < alpha i)
    (href : reference ∈ positiveCoordinates iota)
    {s : ℝ} (hs : 0 < s) (hsref : ∀ i, s < reference i)
    (hpotential : 0 < Real.log s +
      ∑ i, alpha i * Real.log (reference i - s)) :
    ∀ᶠ t in nhds (0 : ℝ),
      lagrangeExteriorPotential alpha
          (AffineMap.lineMap (k := ℝ) reference target t)
          (lagrangeInverseValue alpha
            (AffineMap.lineMap (k := ℝ) reference target t)
            (inverseMonomial alpha
              (AffineMap.lineMap (k := ℝ) reference target t))) = 0 ∧
        lagrangeExteriorPotential alpha
          (AffineMap.lineMap (k := ℝ) reference target t)
          (lagrangeInverseValue alpha
            (AffineMap.lineMap (k := ℝ) reference target t)
            (-inverseMonomial alpha
              (AffineMap.lineMap (k := ℝ) reference target t))) = 0 := by
  let line := AffineMap.lineMap (k := ℝ) reference target
  let comparisonPotential : ℝ → ℝ := fun t ↦ Real.log s +
    ∑ i, alpha i * Real.log (line t i - s)
  have hpositive : ∀ᶠ t in nhds (0 : ℝ),
      line t ∈ positiveCoordinates iota := by
    change ∀ᶠ t in nhds (0 : ℝ), ∀ i, 0 < line t i
    rw [eventually_all]
    intro i
    exact (hasDerivAt_lineMap_coordinate reference target i).continuousAt
      |>.eventually (Ioi_mem_nhds (by simpa only [line,
        AffineMap.lineMap_apply_zero] using! href i))
  have hgap : ∀ᶠ t in nhds (0 : ℝ), ∀ i, s < line t i := by
    rw [eventually_all]
    intro i
    exact (hasDerivAt_lineMap_coordinate reference target i).continuousAt
      |>.eventually (Ioi_mem_nhds (by simpa only [line,
        AffineMap.lineMap_apply_zero] using! hsref i))
  have hcomparisonContinuous : ContinuousAt comparisonPotential 0 := by
    have hsum := HasDerivAt.sum (u := Finset.univ) fun i _hi ↦ by
      have hcoordinate := hasDerivAt_lineMap_coordinate reference target i
      have hlog := (hcoordinate.sub_const s).log (by
        simpa only [line, AffineMap.lineMap_apply_zero, sub_ne_zero]
          using! (ne_of_gt (hsref i)))
      exact hlog.const_mul (alpha i)
    have hc := (hsum.const_add (Real.log s)).continuousAt
    convert! hc using 1
    funext t
    simp only [comparisonPotential, line, Finset.sum_apply]
  have hcomparisonZero : 0 < comparisonPotential 0 := by
    simpa only [comparisonPotential, line, AffineMap.lineMap_apply_zero]
      using! hpotential
  have hcomparison : ∀ᶠ t in nhds (0 : ℝ),
      0 < comparisonPotential t :=
    hcomparisonContinuous.eventually (Ioi_mem_nhds hcomparisonZero)
  filter_upwards [hpositive, hgap, hcomparison] with t htpos hts htp
  let d := line t
  let z := inverseMonomial alpha d
  let Wplus := lagrangeInverseValue alpha d z
  let Wminus := lagrangeInverseValue alpha d (-z)
  have hz : 0 < z := inverseMonomial_pos alpha d
  have hstrict : z < s / lagrangePhiValue alpha d s := by
    apply inverseMonomial_lt_div_lagrangePhiValue_of_logPotential_pos
      alpha d htpos hs hts
    simpa only [comparisonPotential, d, line] using! htp
  have hsum := summable_lagrangeInversePowerSeries_of_lt
    alpha d halpha htpos hs hts hz.le hstrict
  have hplusLt : Wplus < s := by
    exact lagrangeInverseValue_lt_comparison
      alpha d halpha htpos hs hts hz.le hstrict
  have hplusD (i : iota) : Wplus < d i := hplusLt.trans (hts i)
  have hplusFixed : Wplus = z * lagrangePhiValue alpha d Wplus :=
    lagrangeInverseValue_fixedPoint_of_lt
      alpha d halpha htpos hs hts hz.le hstrict
  have hplusPhi : 0 < lagrangePhiValue alpha d Wplus :=
    lagrangePhiValue_pos alpha d htpos hplusD
  have hplusPos : 0 < Wplus := by
    rw [hplusFixed]
    exact mul_pos hz hplusPhi
  have hplusAbsFixed :
      |Wplus| = inverseMonomial alpha d * lagrangePhiValue alpha d Wplus := by
    rw [abs_of_pos hplusPos]
    exact hplusFixed
  have hplusZero : lagrangeExteriorPotential alpha d Wplus = 0 :=
    lagrangeExteriorPotential_eq_zero_of_abs_fixedPoint
      alpha d htpos hplusD hplusAbsFixed
  have hminusFixed : Wminus =
      (-z) * lagrangePhiValue alpha d Wminus :=
    (lagrangeInverseValue_neg_fixedPoint_of_pos_summable
      alpha d halpha htpos hz.le hsum hplusD).2
  have hminusAbs : |Wminus| ≤ Wplus := by
    exact abs_lagrangeInverseValue_neg_le_pos
      alpha d halpha htpos hz.le hsum
  have hminusD (i : iota) : Wminus < d i :=
    (le_abs_self Wminus).trans hminusAbs |>.trans_lt (hplusD i)
  have hminusPhi : 0 < lagrangePhiValue alpha d Wminus :=
    lagrangePhiValue_pos alpha d htpos hminusD
  have hminusNeg : Wminus < 0 := by
    rw [hminusFixed]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hz) hminusPhi
  have hminusAbsFixed :
      |Wminus| = inverseMonomial alpha d *
        lagrangePhiValue alpha d Wminus := by
    have hnegated : -Wminus =
        z * lagrangePhiValue alpha d Wminus := by
      linarith [hminusFixed]
    calc
      |Wminus| = -Wminus := abs_of_neg hminusNeg
      _ = z * lagrangePhiValue alpha d Wminus := hnegated
      _ = inverseMonomial alpha d * lagrangePhiValue alpha d Wminus := rfl
  have hminusZero : lagrangeExteriorPotential alpha d Wminus = 0 :=
    lagrangeExteriorPotential_eq_zero_of_abs_fixedPoint
      alpha d htpos hminusD hminusAbsFixed
  exact ⟨by simpa only [d, z, Wplus, line] using! hplusZero,
    by simpa only [d, z, Wminus, line] using! hminusZero⟩
private theorem hasDerivAt_log_abs_local {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.log |y|) (1 / x) x := by
  rcases hx.lt_or_gt with hneg | hpos
  · convert! (Real.hasDerivAt_log (abs_ne_zero.mpr hx)).comp x
      (hasDerivAt_abs_neg hneg) using 1
    rw [abs_of_neg hneg]
    field_simp
  · convert! (Real.hasDerivAt_log (abs_ne_zero.mpr hx)).comp x
      (hasDerivAt_abs_pos hpos) using 1
    rw [abs_of_pos hpos]
    simp [div_eq_mul_inv]
private theorem hasDerivAt_lagrangeExteriorPotential_line
    {iota : Type*} [Fintype iota]
    (alpha reference target : iota → ℝ)
    {W : ℝ → ℝ} {W' : ℝ}
    (hW : HasDerivAt W W' 0) (hWne : W 0 ≠ 0)
    (hWd : ∀ i, W 0 < reference i) :
    HasDerivAt
      (fun t ↦ lagrangeExteriorPotential alpha
        (AffineMap.lineMap (k := ℝ) reference target t) (W t))
      (lagrangeExteriorPotentialMaterialVelocity alpha reference target (W 0) +
        W' * lagrangeExteriorPotentialXDerivative alpha reference (W 0)) 0 := by
  have hlogAbs := (hasDerivAt_log_abs_local hWne).comp 0 hW
  have hsum := HasDerivAt.sum (u := Finset.univ) fun i _hi ↦ by
    have hgap := (hasDerivAt_lineMap_coordinate reference target i).sub hW
    have hgapNe :
        ((fun t ↦ AffineMap.lineMap (k := ℝ) reference target t i) - W) 0 ≠
          0 := by
      simp only [Pi.sub_apply, AffineMap.lineMap_apply_zero]
      exact sub_ne_zero.mpr (ne_of_gt (hWd i))
    have hlog := hgap.log hgapNe
    exact hlog.const_mul (alpha i)
  have hraw := hlogAbs.add hsum
  have hraw' : HasDerivAt
      (fun t ↦ lagrangeExteriorPotential alpha
        (AffineMap.lineMap (k := ℝ) reference target t) (W t))
      (1 / W 0 * W' + ∑ i, alpha i *
        ((target i - reference i) - W') / (reference i - W 0)) 0 := by
    convert! hraw using 1
    · funext t
      simp only [lagrangeExteriorPotential, Function.comp_apply,
        Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    · simp only [Pi.sub_apply, AffineMap.lineMap_apply_zero]
      congr 1
      apply Finset.sum_congr rfl
      intro i _hi
      ring
  let M := lagrangeExteriorPotentialMaterialVelocity
    alpha reference target (W 0)
  let S := ∑ i, alpha i / (reference i - W 0)
  have hsplit :
      (∑ i, alpha i *
        ((target i - reference i) - W') / (reference i - W 0)) =
        M - W' * S := by
    change (∑ i, alpha i *
        ((target i - reference i) - W') / (reference i - W 0)) =
      (∑ i, alpha i * (target i - reference i) /
        (reference i - W 0)) -
        W' * ∑ i, alpha i / (reference i - W 0)
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  convert! hraw' using 1
  change M + W' * (1 / W 0 - S) =
    1 / W 0 * W' + ∑ i, alpha i *
      ((target i - reference i) - W') / (reference i - W 0)
  rw [hsplit]
  ring
theorem tsum_scaledLagrangeCoefficientDirectional_eq_rootVelocity_pos
    {iota : Type*} [Fintype iota]
    (alpha reference target : iota → ℝ)
    (halpha : ∀ i, 0 < alpha i)
    (href : reference ∈ positiveCoordinates iota)
    {s : ℝ} (hs : 0 < s) (hsref : ∀ i, s < reference i)
    (hpotential : 0 < Real.log s +
      ∑ i, alpha i * Real.log (reference i - s))
    (hderivative : lagrangeExteriorPotentialXDerivative alpha reference
      (lagrangeInverseValue alpha reference
        (inverseMonomial alpha reference)) ≠ 0) :
    (∑' degree : ℕ,
      scaledLagrangeCoefficientDirectional alpha degree reference target) =
      -lagrangeExteriorPotentialMaterialVelocity alpha reference target
          (lagrangeInverseValue alpha reference
            (inverseMonomial alpha reference)) /
        lagrangeExteriorPotentialXDerivative alpha reference
          (lagrangeInverseValue alpha reference
            (inverseMonomial alpha reference)) := by
  let W : ℝ → ℝ := fun t ↦ lagrangeInverseValue alpha
    (AffineMap.lineMap (k := ℝ) reference target t)
    (inverseMonomial alpha
      (AffineMap.lineMap (k := ℝ) reference target t))
  let W' := ∑' degree : ℕ,
    scaledLagrangeCoefficientDirectional alpha degree reference target
  have hW : HasDerivAt W W' 0 := by
    simpa only [W, W'] using!
      hasDerivAt_lagrangeInverseValue_inverseMonomial_line
        alpha reference target halpha href hs hsref hpotential
  have hstrict := inverseMonomial_lt_div_lagrangePhiValue_of_logPotential_pos
    alpha reference href hs hsref hpotential
  have hWlt : W 0 < s := by
    simpa only [W, AffineMap.lineMap_apply_zero] using!
      lagrangeInverseValue_lt_comparison alpha reference halpha href
        hs hsref (inverseMonomial_pos alpha reference).le hstrict
  have hWd (i : iota) : W 0 < reference i := hWlt.trans (hsref i)
  have hfixed : W 0 = inverseMonomial alpha reference *
      lagrangePhiValue alpha reference (W 0) := by
    simpa only [W, AffineMap.lineMap_apply_zero] using!
      lagrangeInverseValue_fixedPoint_of_lt alpha reference halpha href
        hs hsref (inverseMonomial_pos alpha reference).le hstrict
  have hWpos : 0 < W 0 := by
    rw [hfixed]
    exact mul_pos (inverseMonomial_pos alpha reference)
      (lagrangePhiValue_pos alpha reference href hWd)
  have hP := hasDerivAt_lagrangeExteriorPotential_line
    alpha reference target hW hWpos.ne' hWd
  have hzeroEvent :=
    eventually_lagrangeInverseBranches_exteriorPotential_zero
      alpha reference target halpha href hs hsref hpotential
  have hPzero : HasDerivAt
      (fun t ↦ lagrangeExteriorPotential alpha
        (AffineMap.lineMap (k := ℝ) reference target t) (W t)) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hzeroEvent] with t ht
    simpa only [W] using! ht.1
  have hequation := hP.unique hPzero
  have hderivative' : lagrangeExteriorPotentialXDerivative alpha reference
      (W 0) ≠ 0 := by
    simpa only [W, AffineMap.lineMap_apply_zero] using! hderivative
  have hformula : W' =
      -lagrangeExteriorPotentialMaterialVelocity alpha reference target (W 0) /
        lagrangeExteriorPotentialXDerivative alpha reference (W 0) := by
    field_simp [hderivative'] at hequation ⊢
    linarith
  simpa only [W', W, AffineMap.lineMap_apply_zero] using! hformula
theorem tsum_signed_scaledLagrangeCoefficientDirectional_eq_rootVelocity_neg
    {iota : Type*} [Fintype iota]
    (alpha reference target : iota → ℝ)
    (halpha : ∀ i, 0 < alpha i)
    (href : reference ∈ positiveCoordinates iota)
    {s : ℝ} (hs : 0 < s) (hsref : ∀ i, s < reference i)
    (hpotential : 0 < Real.log s +
      ∑ i, alpha i * Real.log (reference i - s))
    (hderivative : lagrangeExteriorPotentialXDerivative alpha reference
      (lagrangeInverseValue alpha reference
        (-inverseMonomial alpha reference)) ≠ 0) :
    (∑' degree : ℕ, (-1 : ℝ) ^ degree *
      scaledLagrangeCoefficientDirectional alpha degree reference target) =
      -lagrangeExteriorPotentialMaterialVelocity alpha reference target
          (lagrangeInverseValue alpha reference
            (-inverseMonomial alpha reference)) /
        lagrangeExteriorPotentialXDerivative alpha reference
          (lagrangeInverseValue alpha reference
            (-inverseMonomial alpha reference)) := by
  let W : ℝ → ℝ := fun t ↦ lagrangeInverseValue alpha
    (AffineMap.lineMap (k := ℝ) reference target t)
    (-inverseMonomial alpha
      (AffineMap.lineMap (k := ℝ) reference target t))
  let W' := ∑' degree : ℕ, (-1 : ℝ) ^ degree *
    scaledLagrangeCoefficientDirectional alpha degree reference target
  have hW : HasDerivAt W W' 0 := by
    simpa only [W, W'] using!
      hasDerivAt_lagrangeInverseValue_neg_inverseMonomial_line
        alpha reference target halpha href hs hsref hpotential
  have hstrict := inverseMonomial_lt_div_lagrangePhiValue_of_logPotential_pos
    alpha reference href hs hsref hpotential
  have hsum := summable_lagrangeInversePowerSeries_of_lt
    alpha reference halpha href hs hsref
      (inverseMonomial_pos alpha reference).le hstrict
  let Wplus := lagrangeInverseValue alpha reference
    (inverseMonomial alpha reference)
  have hplusLt : Wplus < s :=
    lagrangeInverseValue_lt_comparison alpha reference halpha href
      hs hsref (inverseMonomial_pos alpha reference).le hstrict
  have hplusD (i : iota) : Wplus < reference i := hplusLt.trans (hsref i)
  have hminusAbs : |W 0| ≤ Wplus := by
    simpa only [W, AffineMap.lineMap_apply_zero] using!
      abs_lagrangeInverseValue_neg_le_pos alpha reference halpha href
        (inverseMonomial_pos alpha reference).le hsum
  have hWd (i : iota) : W 0 < reference i :=
    (le_abs_self (W 0)).trans hminusAbs |>.trans_lt (hplusD i)
  have hfixed : W 0 = (-inverseMonomial alpha reference) *
      lagrangePhiValue alpha reference (W 0) := by
    simpa only [W, AffineMap.lineMap_apply_zero] using!
      (lagrangeInverseValue_neg_fixedPoint_of_pos_summable
        alpha reference halpha href
          (inverseMonomial_pos alpha reference).le hsum hplusD).2
  have hWneg : W 0 < 0 := by
    rw [hfixed]
    exact mul_neg_of_neg_of_pos
      (neg_neg_of_pos (inverseMonomial_pos alpha reference))
      (lagrangePhiValue_pos alpha reference href hWd)
  have hP := hasDerivAt_lagrangeExteriorPotential_line
    alpha reference target hW hWneg.ne hWd
  have hzeroEvent :=
    eventually_lagrangeInverseBranches_exteriorPotential_zero
      alpha reference target halpha href hs hsref hpotential
  have hPzero : HasDerivAt
      (fun t ↦ lagrangeExteriorPotential alpha
        (AffineMap.lineMap (k := ℝ) reference target t) (W t)) 0 0 := by
    apply (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [hzeroEvent] with t ht
    simpa only [W] using! ht.2
  have hequation := hP.unique hPzero
  have hderivative' : lagrangeExteriorPotentialXDerivative alpha reference
      (W 0) ≠ 0 := by
    simpa only [W, AffineMap.lineMap_apply_zero] using! hderivative
  have hformula : W' =
      -lagrangeExteriorPotentialMaterialVelocity alpha reference target (W 0) /
        lagrangeExteriorPotentialXDerivative alpha reference (W 0) := by
    field_simp [hderivative'] at hequation ⊢
    linarith
  simpa only [W', W, AffineMap.lineMap_apply_zero] using! hformula
private theorem summable_scaledLagrangeCoefficientDirectional_full_of_strict
    {iota : Type*} [Fintype iota]
    (alpha reference target : iota → ℝ)
    (halpha : ∀ i, 0 < alpha i)
    (href : reference ∈ positiveCoordinates iota)
    {s : ℝ} (hs : 0 < s) (hsref : ∀ i, s < reference i)
    (hpotential : 0 < Real.log s +
      ∑ i, alpha i * Real.log (reference i - s)) :
    Summable (fun degree : ℕ ↦
      scaledLagrangeCoefficientDirectional alpha degree reference target) := by
  have hstrict := inverseMonomial_lt_div_lagrangePhiValue_of_logPotential_pos
    alpha reference href hs hsref hpotential
  have hweighted : Summable (fun degree : ℕ ↦
      ((degree : ℝ) + 1) *
        scaledLagrangeCoefficient alpha degree reference) :=
    summable_degreeWeight_scaledLagrangeCoefficient_of_lt_comparison
      alpha reference halpha href hs hsref hstrict
  let B : ℝ := ∑ i, |target i - reference i| / reference i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _hi ↦
    div_nonneg (abs_nonneg _) (href i).le
  let K : ℝ := B * ((∑ i, alpha i) + 1)
  have hmajor : Summable (fun degree : ℕ ↦
      K * (((degree : ℝ) + 1) *
        scaledLagrangeCoefficient alpha degree reference)) :=
    hweighted.mul_left K
  apply Summable.of_norm_bounded hmajor
  intro degree
  rw [Real.norm_eq_abs]
  by_cases hdegree : degree = 0
  · subst degree
    have hcoefficientZero :
        scaledLagrangeCoefficient alpha 0 reference = 0 := by
      rw [scaledLagrangeCoefficient_eq_inverseCoeff_mul_pow
        alpha reference href 0,
        PowerSeries.coeff_zero_lagrangeInversePowerSeries]
      simp
    rw [hcoefficientZero]
    simp [scaledLagrangeCoefficientDirectional,
      scaledLagrangeTermDirectional, scaledLagrangePrefactor]
  · have hdegreePos := Nat.pos_of_ne_zero hdegree
    have hratio (i : iota) :
        |(target i - reference i) / reference i| ≤ B := by
      rw [abs_div, abs_of_pos (href i)]
      change |target i - reference i| / reference i ≤
        ∑ j, |target j - reference j| / reference j
      exact Finset.single_le_sum
        (fun j _hj ↦ div_nonneg
          (abs_nonneg (target j - reference j)) (href j).le)
        (Finset.mem_univ i)
    simpa only [K] using! directional_coefficient_degree_majorant
      alpha reference target halpha href hdegreePos hB hratio
private theorem tsum_sub_signed_eq_two_mul_tsum_odd
    (coefficient : ℕ → ℝ) (hsum : Summable coefficient) :
    (∑' n, coefficient n) -
        (∑' n, (-1 : ℝ) ^ n * coefficient n) =
      2 * ∑' j, coefficient (2 * j + 1) := by
  have hinjEven : Function.Injective (fun j : ℕ ↦ 2 * j) := by
    intro m n hmn
    exact Nat.eq_of_mul_eq_mul_left (by omega) hmn
  have hinjOdd : Function.Injective (fun j : ℕ ↦ 2 * j + 1) := by
    intro m n hmn
    exact Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel hmn)
  have hEven : Summable (fun j ↦ coefficient (2 * j)) := by
    simpa only [Function.comp_apply] using! hsum.comp_injective hinjEven
  have hOdd : Summable (fun j ↦ coefficient (2 * j + 1)) := by
    simpa only [Function.comp_apply] using! hsum.comp_injective hinjOdd
  let signed : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n * coefficient n
  have hSignedEven : Summable (fun j ↦ signed (2 * j)) := by
    simpa only [signed, pow_mul, neg_one_sq, one_pow, one_mul] using! hEven
  have hSignedOdd : Summable (fun j ↦ signed (2 * j + 1)) := by
    simpa [signed, pow_add, pow_mul] using! hOdd.neg
  have hsplit :
      (∑' j, coefficient (2 * j)) +
          (∑' j, coefficient (2 * j + 1)) =
        ∑' n, coefficient n :=
    tsum_even_add_odd hEven hOdd
  have hsplitSigned :
      (∑' j, signed (2 * j)) + (∑' j, signed (2 * j + 1)) =
        ∑' n, signed n :=
    tsum_even_add_odd hSignedEven hSignedOdd
  have hsignedEven :
      (∑' j, signed (2 * j)) = ∑' j, coefficient (2 * j) := by
    apply tsum_congr
    intro j
    simp [signed, pow_mul]
  have hsignedOdd :
      (∑' j, signed (2 * j + 1)) =
        -∑' j, coefficient (2 * j + 1) := by
    rw [← tsum_neg]
    apply tsum_congr
    intro j
    simp [signed, pow_add, pow_mul]
  rw [← hsplit, ← hsplitSigned, hsignedEven, hsignedOdd]
  ring
def lagrangeInverseWidthRootVelocity
    {iota : Type*} [Fintype iota]
    (alpha reference target : iota → ℝ) : ℝ :=
  let Wplus := lagrangeInverseValue alpha reference
    (inverseMonomial alpha reference)
  let Wminus := lagrangeInverseValue alpha reference
    (-inverseMonomial alpha reference)
  (-lagrangeExteriorPotentialMaterialVelocity alpha reference target Wplus /
      lagrangeExteriorPotentialXDerivative alpha reference Wplus +
    lagrangeExteriorPotentialMaterialVelocity alpha reference target Wminus /
      lagrangeExteriorPotentialXDerivative alpha reference Wminus)
theorem inverseWidthSeriesDirectional_eq_rootVelocity
    {iota : Type*} [Fintype iota]
    (alpha reference target : iota → ℝ)
    (halpha : ∀ i, 0 < alpha i)
    (href : reference ∈ positiveCoordinates iota)
    {s : ℝ} (hs : 0 < s) (hsref : ∀ i, s < reference i)
    (hpotential : 0 < Real.log s +
      ∑ i, alpha i * Real.log (reference i - s))
    (hplusDerivative : lagrangeExteriorPotentialXDerivative alpha reference
      (lagrangeInverseValue alpha reference
        (inverseMonomial alpha reference)) ≠ 0)
    (hminusDerivative : lagrangeExteriorPotentialXDerivative alpha reference
      (lagrangeInverseValue alpha reference
        (-inverseMonomial alpha reference)) ≠ 0) :
    inverseWidthSeriesDirectional alpha reference target =
      lagrangeInverseWidthRootVelocity alpha reference target := by
  let coefficient : ℕ → ℝ := fun degree ↦
    scaledLagrangeCoefficientDirectional alpha degree reference target
  have hsum : Summable coefficient := by
    simpa only [coefficient] using!
      summable_scaledLagrangeCoefficientDirectional_full_of_strict
        alpha reference target halpha href hs hsref hpotential
  have hparity := tsum_sub_signed_eq_two_mul_tsum_odd coefficient hsum
  have hplus :=
    tsum_scaledLagrangeCoefficientDirectional_eq_rootVelocity_pos
      alpha reference target halpha href hs hsref hpotential hplusDerivative
  have hminus :=
    tsum_signed_scaledLagrangeCoefficientDirectional_eq_rootVelocity_neg
      alpha reference target halpha href hs hsref hpotential hminusDerivative
  rw [inverseWidthSeriesDirectional]
  rw [← hparity]
  simp only [coefficient] at hplus hminus ⊢
  rw [hplus, hminus]
  unfold lagrangeInverseWidthRootVelocity
  ring
end
end Erdos1038
end
section
open Filter Set
open scoped BigOperators Topology
namespace Erdos1038
noncomputable section
variable {iota : Type*} [Fintype iota] [LinearOrder iota]
def platformReferenceExteriorPotentialXDerivativeLimit
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (x : ℝ) : ℝ :=
  1 / x -
    platformReferenceBlockObservableLimit C k a hk ha ha2 hthreshold
      (fun _i d ↦ 1 / (d - x))
def platformReferenceExteriorPotentialMaterialVelocityLimit
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (x : ℝ) : ℝ :=
  platformReferenceBlockObservableLimit C k a hk ha ha2 hthreshold
    (fun i d ↦ (C.location i - d) / (d - x))
def platformReferenceCrossingWidthMaterialVelocity
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    (xMinus xPlus : ℝ) : ℝ :=
  -platformReferenceExteriorPotentialMaterialVelocityLimit C k a
      hk ha ha2 hthreshold xPlus /
      platformReferenceExteriorPotentialXDerivativeLimit C k a
        hk ha ha2 hthreshold xPlus +
    platformReferenceExteriorPotentialMaterialVelocityLimit C k a
      hk ha ha2 hthreshold xMinus /
      platformReferenceExteriorPotentialXDerivativeLimit C k a
        hk ha ha2 hthreshold xMinus
theorem tendsto_platformResidualRefinement_exteriorPotentialMaterialVelocity
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {x : ℝ} (hxa : x < a) :
    Tendsto
      (fun n ↦ lagrangeExteriorPotentialMaterialVelocity
        (platformResidualRefinementAlpha C k n)
        (platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n)
        (platformResidualRefinementTarget C n) x)
      atTop
      (nhds (platformReferenceExteriorPotentialMaterialVelocityLimit
        C k a hk ha ha2 hthreshold x)) := by
  have h := tendsto_platformResidualRefinement_blockObservable
    C k a hk ha ha2 hthreshold
    (fun i d ↦ (C.location i - d) / (d - x)) (by
      intro i
      exact (continuousOn_const.sub continuousOn_id).div
        (continuousOn_id.sub continuousOn_const) fun d hd ↦
          (sub_pos.mpr (hxa.trans_le hd.1)).ne')
  unfold lagrangeExteriorPotentialMaterialVelocity
    platformReferenceExteriorPotentialMaterialVelocityLimit
  simp only [platformResidualRefinementTarget, refinedCoordinates]
  convert! h using 1
  funext n
  apply Finset.sum_congr rfl
  intro p _hp
  ring
theorem tendsto_platformResidualRefinement_exteriorPotentialXDerivative
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {x : ℝ} (hxa : x < a) :
    Tendsto
      (fun n ↦ lagrangeExteriorPotentialXDerivative
        (platformResidualRefinementAlpha C k n)
        (platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n) x)
      atTop
      (nhds (platformReferenceExteriorPotentialXDerivativeLimit
        C k a hk ha ha2 hthreshold x)) := by
  have h := tendsto_platformResidualRefinement_blockObservable
    C k a hk ha ha2 hthreshold
    (fun _i d ↦ 1 / (d - x)) (by
      intro i
      exact continuousOn_const.div
        (continuousOn_id.sub continuousOn_const) fun d hd ↦
          (sub_pos.mpr (hxa.trans_le hd.1)).ne')
  have hconst : Tendsto (fun _n : ℕ ↦ 1 / x) atTop (nhds (1 / x)) :=
    tendsto_const_nhds
  unfold lagrangeExteriorPotentialXDerivative
    platformReferenceExteriorPotentialXDerivativeLimit
  convert! hconst.sub h using 1
  funext n
  congr 1
  apply Finset.sum_congr rfl
  intro p _hp
  ring
private theorem tendsto_weighted_resolvent_moving_of_fixed
    (jota : ℕ → Type*) [∀ n, Fintype (jota n)]
    (alpha location velocity : ∀ n, jota n → ℝ)
    {edge massBound velocityBound x limit : ℝ}
    (hvelocityBound : 0 ≤ velocityBound)
    (halpha : ∀ n i, 0 ≤ alpha n i)
    (hmass : ∀ n, (∑ i, alpha n i) ≤ massBound)
    (hlocation : ∀ n i, edge ≤ location n i)
    (hvelocity : ∀ n i, |velocity n i| ≤ velocityBound)
    {xSequence : ℕ → ℝ} (hxedge : x < edge)
    (hxSequence : Tendsto xSequence atTop (nhds x))
    (hfixed : Tendsto
      (fun n ↦ ∑ i, alpha n i * velocity n i / (location n i - x))
      atTop (nhds limit)) :
    Tendsto
      (fun n ↦ ∑ i,
        alpha n i * velocity n i / (location n i - xSequence n))
      atTop (nhds limit) := by
  let gap : ℝ := (edge - x) / 2
  have hgap : 0 < gap := div_pos (sub_pos.mpr hxedge) (by norm_num)
  have hxclose : ∀ᶠ n in atTop, |xSequence n - x| < gap := by
    have hball := hxSequence.eventually (Metric.ball_mem_nhds x hgap)
    simpa only [Metric.mem_ball, Real.dist_eq] using! hball
  let moving : ℕ → ℝ := fun n ↦ ∑ i,
    alpha n i * velocity n i / (location n i - xSequence n)
  let fixed : ℕ → ℝ := fun n ↦ ∑ i,
    alpha n i * velocity n i / (location n i - x)
  let bound : ℕ → ℝ := fun n ↦
    (massBound * velocityBound / gap ^ 2) * |xSequence n - x|
  have hboundZero : Tendsto bound atTop (nhds 0) := by
    have hconst : Tendsto (fun _n : ℕ ↦ x) atTop (nhds x) :=
      tendsto_const_nhds
    have hdiff := hxSequence.sub hconst
    have habs := hdiff.abs
    have hscaled := habs.const_mul (massBound * velocityBound / gap ^ 2)
    simpa only [bound, sub_self, abs_zero, mul_zero] using! hscaled
  have hnormBound : ∀ᶠ n in atTop, |moving n - fixed n| ≤ bound n := by
    filter_upwards [hxclose] with n hn
    have hxnUpper : xSequence n < x + gap := by
      linarith [(abs_lt.mp hn).2]
    have hgapIdentity : edge - x = 2 * gap := by
      dsimp only [gap]
      ring
    have hlocationMoving (i : jota n) : gap < location n i - xSequence n := by
      have hedge := hlocation n i
      linarith [hgapIdentity]
    have hlocationFixed (i : jota n) : gap < location n i - x := by
      have hedge := hlocation n i
      linarith [hgapIdentity]
    have hreciprocal (i : jota n) :
        |1 / (location n i - xSequence n) -
            1 / (location n i - x)| ≤
          |xSequence n - x| / gap ^ 2 := by
      have hmovingPos := hlocationMoving i
      have hfixedPos := hlocationFixed i
      have hmovingPos' : 0 < location n i - xSequence n :=
        hgap.trans hmovingPos
      have hfixedPos' : 0 < location n i - x := hgap.trans hfixedPos
      have hidentity :
          1 / (location n i - xSequence n) -
              1 / (location n i - x) =
            (xSequence n - x) /
              ((location n i - xSequence n) * (location n i - x)) := by
        field_simp [hmovingPos'.ne', hfixedPos'.ne']
        ring
      have hdenAbs :
          |(location n i - xSequence n) * (location n i - x)| =
            (location n i - xSequence n) * (location n i - x) :=
        abs_of_pos (mul_pos hmovingPos' hfixedPos')
      rw [hidentity, abs_div, hdenAbs]
      have hgapSqPos : 0 < gap ^ 2 := sq_pos_of_pos hgap
      have hdenBound : gap ^ 2 ≤
          (location n i - xSequence n) * (location n i - x) := by
        rw [pow_two]
        exact mul_le_mul hmovingPos.le hfixedPos.le hgap.le hmovingPos'.le
      exact div_le_div_of_nonneg_left (abs_nonneg _)
        hgapSqPos hdenBound
    have hdifference : moving n - fixed n =
        ∑ i, alpha n i * velocity n i *
          (1 / (location n i - xSequence n) -
            1 / (location n i - x)) := by
      dsimp only [moving, fixed]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _hi
      ring
    rw [hdifference]
    calc
      |∑ i, alpha n i * velocity n i *
          (1 / (location n i - xSequence n) -
            1 / (location n i - x))| ≤
          ∑ i, |alpha n i * velocity n i *
            (1 / (location n i - xSequence n) -
              1 / (location n i - x))| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, alpha n i * velocityBound *
          (|xSequence n - x| / gap ^ 2) := by
        apply Finset.sum_le_sum
        intro i _hi
        rw [abs_mul, abs_mul, abs_of_nonneg (halpha n i)]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (hvelocity n i) (halpha n i))
          (hreciprocal i) (abs_nonneg _)
          (mul_nonneg (halpha n i) hvelocityBound)
      _ = (∑ i, alpha n i) *
          (velocityBound * (|xSequence n - x| / gap ^ 2)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _hi
        ring
      _ ≤ massBound *
          (velocityBound * (|xSequence n - x| / gap ^ 2)) := by
        exact mul_le_mul_of_nonneg_right (hmass n)
          (mul_nonneg hvelocityBound
            (div_nonneg (abs_nonneg _) (sq_nonneg gap)))
      _ = bound n := by
        dsimp only [bound]
        field_simp [hgap.ne']
  have hnormZero : Tendsto (fun n ↦ |moving n - fixed n|)
      atTop (nhds 0) :=
    squeeze_zero' (Eventually.of_forall fun n ↦ abs_nonneg _)
      hnormBound hboundZero
  have hdifferenceZero : Tendsto (fun n ↦ moving n - fixed n)
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using! hnormZero
  have hfixed' : Tendsto fixed atTop (nhds limit) := by
    simpa only [fixed] using! hfixed
  have hsum := hdifferenceZero.add hfixed'
  have hmoving : Tendsto moving atTop (nhds limit) := by
    convert! hsum using 1
    · funext n
      ring
    · simp
  simpa only [moving] using! hmoving
private theorem platformResidualRefinement_velocity_abs_le_one
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a) (n : ℕ)
    (p : iota × Fin (n + 1)) :
    |platformResidualRefinementTarget C n p -
        platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n p| ≤ 1 := by
  have href := platformResidualRefinementReference_mem_Icc
    C k a hk ha ha2 hthreshold n p
  have htarget := C.location_mem p.1
  have hrefLower : 1 ≤ platformResidualRefinementReference C k a
      hk ha ha2 hthreshold n p := ha1.trans href.1
  have hrefUpper := href.2
  have htargetLower := htarget.1
  have htargetUpper := htarget.2
  change |C.location p.1 -
    platformResidualRefinementReference C k a
      hk ha ha2 hthreshold n p| ≤ 1
  rw [abs_le]
  constructor <;> linarith
omit [LinearOrder iota] in
private theorem platformResidualRefinement_alpha_sum_le_one
    (C : ResidualConfiguration iota) (k : ℝ) (hk : 1 ≤ k) (n : ℕ) :
    (∑ p, platformResidualRefinementAlpha C k n p) ≤ 1 := by
  rw [sum_platformResidualRefinementAlpha_eq_one_div C k n]
  simpa using! one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hk
theorem tendsto_platformResidualRefinement_exteriorPotentialMaterialVelocity_moving
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {x : ℝ} (hxa : x < a) {xSequence : ℕ → ℝ}
    (hxSequence : Tendsto xSequence atTop (nhds x)) :
    Tendsto
      (fun n ↦ lagrangeExteriorPotentialMaterialVelocity
        (platformResidualRefinementAlpha C k n)
        (platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n)
        (platformResidualRefinementTarget C n) (xSequence n))
      atTop
      (nhds (platformReferenceExteriorPotentialMaterialVelocityLimit
        C k a hk ha ha2 hthreshold x)) := by
  apply tendsto_weighted_resolvent_moving_of_fixed
    (fun n ↦ iota × Fin (n + 1))
    (fun n ↦ platformResidualRefinementAlpha C k n)
    (fun n ↦ platformResidualRefinementReference C k a
      hk ha ha2 hthreshold n)
    (fun n p ↦ platformResidualRefinementTarget C n p -
      platformResidualRefinementReference C k a
        hk ha ha2 hthreshold n p)
    (edge := a) (massBound := 1) (velocityBound := 1)
    (x := x)
    (limit := platformReferenceExteriorPotentialMaterialVelocityLimit
      C k a hk ha ha2 hthreshold x)
  · norm_num
  · intro n p
    exact (refinedLagrangeWeight_pos (Nat.succ_pos n)
      (residualLagrangeAlpha_pos C (zero_lt_one.trans_le hk)) p).le
  · exact platformResidualRefinement_alpha_sum_le_one C k hk
  · intro n p
    exact (platformResidualRefinementReference_mem_Icc
      C k a hk ha ha2 hthreshold n p).1
  · exact platformResidualRefinement_velocity_abs_le_one
      C k a hk ha ha1 ha2 hthreshold
  · exact hxa
  · exact hxSequence
  · simpa only [lagrangeExteriorPotentialMaterialVelocity] using!
      tendsto_platformResidualRefinement_exteriorPotentialMaterialVelocity
        C k a hk ha ha2 hthreshold hxa
private theorem tendsto_platformResidualRefinement_resolvent
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {x : ℝ} (hxa : x < a) :
    Tendsto
      (fun n ↦ ∑ p, platformResidualRefinementAlpha C k n p /
        (platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n p - x))
      atTop
      (nhds (platformReferenceBlockObservableLimit C k a
        hk ha ha2 hthreshold (fun _i d ↦ 1 / (d - x)))) := by
  have h := tendsto_platformResidualRefinement_blockObservable
    C k a hk ha ha2 hthreshold
    (fun _i d ↦ 1 / (d - x)) (by
      intro i
      exact continuousOn_const.div
        (continuousOn_id.sub continuousOn_const) fun d hd ↦
          (sub_pos.mpr (hxa.trans_le hd.1)).ne')
  convert! h using 1
  funext n
  apply Finset.sum_congr rfl
  intro p _hp
  ring
theorem tendsto_platformResidualRefinement_exteriorPotentialXDerivative_moving
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {x : ℝ} (hx0 : x ≠ 0) (hxa : x < a) {xSequence : ℕ → ℝ}
    (hxSequence : Tendsto xSequence atTop (nhds x)) :
    Tendsto
      (fun n ↦ lagrangeExteriorPotentialXDerivative
        (platformResidualRefinementAlpha C k n)
        (platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n) (xSequence n))
      atTop
      (nhds (platformReferenceExteriorPotentialXDerivativeLimit
        C k a hk ha ha2 hthreshold x)) := by
  have hresolvent := tendsto_weighted_resolvent_moving_of_fixed
    (fun n ↦ iota × Fin (n + 1))
    (fun n ↦ platformResidualRefinementAlpha C k n)
    (fun n ↦ platformResidualRefinementReference C k a
      hk ha ha2 hthreshold n)
    (fun _n _p ↦ (1 : ℝ))
    (edge := a) (massBound := 1) (velocityBound := 1)
    (x := x)
    (limit := platformReferenceBlockObservableLimit C k a
      hk ha ha2 hthreshold (fun _i d ↦ 1 / (d - x)))
    (by norm_num)
    (fun n p ↦ (refinedLagrangeWeight_pos (Nat.succ_pos n)
      (residualLagrangeAlpha_pos C (zero_lt_one.trans_le hk)) p).le)
    (platformResidualRefinement_alpha_sum_le_one C k hk)
    (fun n p ↦ (platformResidualRefinementReference_mem_Icc
      C k a hk ha ha2 hthreshold n p).1)
    (fun _n _p ↦ by norm_num) hxa hxSequence
    (by
      simpa using! (tendsto_platformResidualRefinement_resolvent
        C k a hk ha ha2 hthreshold hxa))
  have hinverse := hxSequence.inv₀ hx0
  have hdifference := hinverse.sub hresolvent
  unfold lagrangeExteriorPotentialXDerivative
    platformReferenceExteriorPotentialXDerivativeLimit
  convert! hdifference using 1
  · funext n
    simp only [one_div]
    congr 1
    apply Finset.sum_congr rfl
    intro p _hp
    ring
  · rw [one_div]
theorem tendsto_lagrangeInverseWidthRootVelocity_platformResidualRefinement
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {xMinus xPlus s : ℝ} (hxPlusS : xPlus < s)
    (hs : 0 < s) (hsa : s < a)
    (hbarrier : 0 < platformReferenceExteriorPotentialLimit C k a
      hk ha ha2 hthreshold s)
    (hminus : IsNegativeSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold) xMinus)
    (hplus : IsPositiveSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold) a xPlus)
    (hminusDerivative : platformReferenceExteriorPotentialXDerivativeLimit
      C k a hk ha ha2 hthreshold xMinus ≠ 0)
    (hplusDerivative : platformReferenceExteriorPotentialXDerivativeLimit
      C k a hk ha ha2 hthreshold xPlus ≠ 0) :
    Tendsto
      (fun n ↦ lagrangeInverseWidthRootVelocity
        (platformResidualRefinementAlpha C k n)
        (platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n)
        (platformResidualRefinementTarget C n))
      atTop
      (nhds (platformReferenceCrossingWidthMaterialVelocity C k a
        hk ha ha2 hthreshold xMinus xPlus)) := by
  let Wplus : ℕ → ℝ := fun n ↦
    platformResidualRefinementPositiveInverseValue C k a
      hk ha ha2 hthreshold n
  let Wminus : ℕ → ℝ := fun n ↦
    platformResidualRefinementNegativeInverseValue C k a
      hk ha ha2 hthreshold n
  have hWplus : Tendsto Wplus atTop (nhds xPlus) := by
    simpa only [Wplus] using!
      tendsto_platformResidualRefinementPositiveInverseValue
        C k a hk ha ha1 ha2 hthreshold hxPlusS hs hsa hbarrier hplus
  have hWminus : Tendsto Wminus atTop (nhds xMinus) := by
    simpa only [Wminus] using!
      tendsto_platformResidualRefinementNegativeInverseValue
        C k a hk ha ha1 ha2 hthreshold hs hsa hbarrier hminus
  have hMplus :=
    tendsto_platformResidualRefinement_exteriorPotentialMaterialVelocity_moving
      C k a hk ha ha1 ha2 hthreshold hplus.2.1 hWplus
  have hMminus :=
    tendsto_platformResidualRefinement_exteriorPotentialMaterialVelocity_moving
      C k a hk ha ha1 ha2 hthreshold (hminus.1.trans ha) hWminus
  have hPplus :=
    tendsto_platformResidualRefinement_exteriorPotentialXDerivative_moving
      C k a hk ha ha2 hthreshold hplus.1.ne' hplus.2.1 hWplus
  have hPminus :=
    tendsto_platformResidualRefinement_exteriorPotentialXDerivative_moving
      C k a hk ha ha2 hthreshold hminus.1.ne (hminus.1.trans ha) hWminus
  have hplusVelocity := hMplus.neg.mul (hPplus.inv₀ hplusDerivative)
  have hminusVelocity := hMminus.mul (hPminus.inv₀ hminusDerivative)
  have hwidthVelocity := hplusVelocity.add hminusVelocity
  unfold lagrangeInverseWidthRootVelocity
    platformReferenceCrossingWidthMaterialVelocity
  simpa only [Wplus, Wminus, platformResidualRefinementPositiveInverseValue,
    platformResidualRefinementNegativeInverseValue, div_eq_mul_inv] using!
      hwidthVelocity
theorem tendsto_inverseWidthSeriesDirectional_platformResidualRefinement_crossings
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {xMinus xPlus s : ℝ} (hxPlusS : xPlus < s)
    (hs : 0 < s) (hsa : s < a)
    (hbarrier : 0 < platformReferenceExteriorPotentialLimit C k a
      hk ha ha2 hthreshold s)
    (hminus : IsNegativeSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold) xMinus)
    (hplus : IsPositiveSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold) a xPlus)
    (hminusDerivative : platformReferenceExteriorPotentialXDerivativeLimit
      C k a hk ha ha2 hthreshold xMinus ≠ 0)
    (hplusDerivative : platformReferenceExteriorPotentialXDerivativeLimit
      C k a hk ha ha2 hthreshold xPlus ≠ 0) :
    Tendsto
      (fun n ↦ inverseWidthSeriesDirectional
        (platformResidualRefinementAlpha C k n)
        (platformResidualRefinementReference C k a
          hk ha ha2 hthreshold n)
        (platformResidualRefinementTarget C n))
      atTop
      (nhds (platformReferenceCrossingWidthMaterialVelocity C k a
        hk ha ha2 hthreshold xMinus xPlus)) := by
  let alpha : (n : ℕ) → (iota × Fin (n + 1)) → ℝ :=
    fun n ↦ platformResidualRefinementAlpha C k n
  let reference : (n : ℕ) → (iota × Fin (n + 1)) → ℝ :=
    fun n ↦ platformResidualRefinementReference C k a
      hk ha ha2 hthreshold n
  let target : (n : ℕ) → (iota × Fin (n + 1)) → ℝ :=
    fun n ↦ platformResidualRefinementTarget C n
  let Wplus : ℕ → ℝ := fun n ↦
    platformResidualRefinementPositiveInverseValue C k a
      hk ha ha2 hthreshold n
  let Wminus : ℕ → ℝ := fun n ↦
    platformResidualRefinementNegativeInverseValue C k a
      hk ha ha2 hthreshold n
  have hWplus : Tendsto Wplus atTop (nhds xPlus) := by
    simpa only [Wplus] using!
      tendsto_platformResidualRefinementPositiveInverseValue
        C k a hk ha ha1 ha2 hthreshold hxPlusS hs hsa hbarrier hplus
  have hWminus : Tendsto Wminus atTop (nhds xMinus) := by
    simpa only [Wminus] using!
      tendsto_platformResidualRefinementNegativeInverseValue
        C k a hk ha ha1 ha2 hthreshold hs hsa hbarrier hminus
  have hPplus :=
    tendsto_platformResidualRefinement_exteriorPotentialXDerivative_moving
      C k a hk ha ha2 hthreshold hplus.1.ne' hplus.2.1 hWplus
  have hPminus :=
    tendsto_platformResidualRefinement_exteriorPotentialXDerivative_moving
      C k a hk ha ha2 hthreshold hminus.1.ne (hminus.1.trans ha) hWminus
  have hPplusNe := hPplus.eventually_ne hplusDerivative
  have hPminusNe := hPminus.eventually_ne hminusDerivative
  have hpotentialEvent :=
    (tendsto_platformResidualRefinement_exteriorPotential
      C k a hk ha ha2 hthreshold hsa).eventually
        (Ioi_mem_nhds hbarrier)
  have hexact : ∀ᶠ n in atTop,
      inverseWidthSeriesDirectional (alpha n) (reference n) (target n) =
        lagrangeInverseWidthRootVelocity (alpha n) (reference n) (target n) := by
    filter_upwards [hPplusNe, hPminusNe, hpotentialEvent] with
      n hnPlus hnMinus hnPotential
    apply inverseWidthSeriesDirectional_eq_rootVelocity
      (alpha n) (reference n) (target n)
    · intro p
      exact refinedLagrangeWeight_pos (Nat.succ_pos n)
        (residualLagrangeAlpha_pos C (zero_lt_one.trans_le hk)) p
    · exact platformResidualRefinementReference_mem_positiveCoordinates
        C k a hk ha ha2 hthreshold n
    · exact hs
    · intro p
      exact hsa.trans_le
        (platformResidualRefinementReference_mem_Icc
          C k a hk ha ha2 hthreshold n p).1
    · simpa only [alpha, reference,
        platformResidualRefinementExteriorPotential, abs_of_pos hs] using!
          hnPotential
    · simpa only [alpha, reference, Wplus,
        platformResidualRefinementPositiveInverseValue] using! hnPlus
    · simpa only [alpha, reference, Wminus,
        platformResidualRefinementNegativeInverseValue] using! hnMinus
  have hrootVelocity :=
    tendsto_lagrangeInverseWidthRootVelocity_platformResidualRefinement
      C k a hk ha ha1 ha2 hthreshold hxPlusS hs hsa hbarrier
        hminus hplus hminusDerivative hplusDerivative
  apply hrootVelocity.congr'
  filter_upwards [hexact] with n hn
  simpa only [alpha, reference, target] using! hn.symm
theorem two_mul_tsum_platformReferenceScaledLagrangeCoefficientDirectionalLimit_eq_crossingVelocity
    (C : ResidualConfiguration iota)
    (k a : ℝ) (hk : 1 ≤ k) (ha : 0 < a) (ha1 : 1 ≤ a) (ha2 : a < 2)
    (hthreshold : platformThreshold k ≤ a)
    {xMinus xPlus s : ℝ} (hxPlusS : xPlus < s)
    (hs : 0 < s) (hsa : s < a)
    (hbarrier : 0 < platformReferenceExteriorPotentialLimit C k a
      hk ha ha2 hthreshold s)
    (hminus : IsNegativeSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold) xMinus)
    (hplus : IsPositiveSlopeExteriorCrossing
      (platformReferenceExteriorPotentialLimit C k a
        hk ha ha2 hthreshold) a xPlus)
    (hminusDerivative : platformReferenceExteriorPotentialXDerivativeLimit
      C k a hk ha ha2 hthreshold xMinus ≠ 0)
    (hplusDerivative : platformReferenceExteriorPotentialXDerivativeLimit
      C k a hk ha ha2 hthreshold xPlus ≠ 0) :
    2 * ∑' j,
        platformReferenceScaledLagrangeCoefficientDirectionalLimit
          C k a hk ha ha2 hthreshold (2 * j + 1) =
      platformReferenceCrossingWidthMaterialVelocity C k a
        hk ha ha2 hthreshold xMinus xPlus := by
  have hlogBarrier : 0 < platformReferenceExteriorLogPotentialLimit
      C k a hk ha ha2 hthreshold s := by
    rw [← platformReferenceExteriorPotentialLimit_eq_logPotentialLimit
      C k a hk ha ha2 hthreshold hs]
    exact hbarrier
  have hcoefficient :=
    tendsto_inverseWidthSeriesDirectional_platformResidualRefinement
      C k a hk ha ha2 hthreshold hs hsa hlogBarrier
  have hcrossings :=
    tendsto_inverseWidthSeriesDirectional_platformResidualRefinement_crossings
      C k a hk ha ha1 ha2 hthreshold hxPlusS hs hsa hbarrier
        hminus hplus hminusDerivative hplusDerivative
  exact tendsto_nhds_unique hcoefficient hcrossings
end
end Erdos1038
end
