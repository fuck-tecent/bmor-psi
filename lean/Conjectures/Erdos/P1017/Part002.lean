import Conjectures.Erdos.P1017.Graph5
import Conjectures.Erdos.P1017.Part001
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Instances.Real.Lemmas

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- Benchmark contact cases
section
noncomputable section
open Set Filter
namespace Erdos1017.Benchmark
theorem family_contact_caseSplits {e : ℝ} (he : e ∈ Ioo epsilonStar (1 / 4)) :
    (e ∈ Ioo epsilonStar epsilonD ∧ twoHeadCurve e < mixedCurve e) ∨
    (e ∈ Ioo epsilonC (1 / 4) ∧ mixedCurve e < twoHeadCurve e) ∨
    (e ∈ Ioo epsilonC epsilonD ∧ twoHeadCurve e = mixedCurve e) := by
  have he0 : 0 < e := epsilonStar_pos.trans he.1
  by_cases hC : e ≤ epsilonC
  · left
    have hD : e < epsilonD := by
      linarith [epsilonC_lt_nine_eightieths, eighth_lt_epsilonD]
    refine ⟨⟨he.1, hD⟩, ?_⟩
    rw [show twoHeadCurve e = splitValue (Real.sqrt (2 * e)) by
      simp only [twoHeadCurve, ne_of_gt he0, ite_false, hC, ite_true]]
    apply split_lt_mixedCurve ⟨he.1, hD.le⟩
    have hs := Real.sq_sqrt (show 0 ≤ 2 * e by positivity)
    have hn := Real.sqrt_nonneg (2 * e)
    constructor <;>
      nlinarith [he.1, two_twenty_fifths_lt_epsilonStar, epsilonC_lt_nine_eightieths]
  · have hC : epsilonC < e := lt_of_not_ge hC
    by_cases hD : e < epsilonD
    · rcases lt_trichotomy (twoHeadCurve e) (mixedCurve e) with hlt | heq | hgt
      · exact Or.inl ⟨⟨he.1, hD⟩, hlt⟩
      · exact Or.inr (Or.inr ⟨⟨hC, hD⟩, heq⟩)
      · exact Or.inr (Or.inl ⟨⟨hC, he.2⟩, hgt⟩)
    · right
      left
      refine ⟨⟨hC, he.2⟩, ?_⟩
      have hm : mixedCurve e = e := by
        rcases eq_or_lt_of_le (le_of_not_gt hD) with heq | hgt
        · rw [← heq, mixedCurve_epsilonD]
        · simp only [mixedCurve, not_le.mpr he.1, ite_false, not_le.mpr hgt]
      obtain ⟨hz, hdensity⟩ := twoHeadInverse_spec ⟨hC.le, he.2.le⟩
      have hzlo : 2 / 3 < twoHeadInverse e := by
        by_contra h
        have hzq : twoHeadInverse e = 2 / 3 := le_antisymm (le_of_not_gt h) hz.1
        rw [hzq, twoHeadDensity_two_thirds] at hdensity
        linarith [he.2]
      have hzhi : twoHeadInverse e < 1 := by linarith [hz.2, zC_lt_four_fifths]
      have hp : 0 < (3 * twoHeadInverse e - 2) ^ 2 * (1 - twoHeadInverse e) *
          (3 * twoHeadInverse e - 1) / (24 * twoHeadDenominator (twoHeadInverse e) ^ 2) := by
        apply div_pos
        · exact mul_pos (mul_pos (sq_pos_of_pos (by linarith)) (by linarith))
            (by linarith)
        · exact mul_pos (by norm_num) (sq_pos_of_pos (twoHeadDenominator_pos hz.1))
      rw [hm]
      simp only [twoHeadCurve, ne_of_gt he0, ite_false, not_le.mpr hC]
      unfold twoHeadValue
      linarith
theorem strict_twoHead_benchmark_hasDerivAt {d : ℝ}
    (hd : d ∈ Ioo (1 / 4) (1 / 2)) (he : epsilonC < 1 / 2 - d)
    (hactive : mixedCurve (1 / 2 - d) < twoHeadCurve (1 / 2 - d)) :
    HasDerivAt benchmark
      (-((4 - 3 * twoHeadInverse (1 / 2 - d)) / (3 * twoHeadInverse (1 / 2 - d)))) d := by
  have he0 : 0 < 1 / 2 - d := by linarith [hd.2]
  have hehi : 1 / 2 - d < 1 / 4 := by linarith [hd.1]
  have hm := (mixedCurve_continuousOn (1 / 2 - d) ⟨he0.le, hehi.le⟩).continuousAt
    (Icc_mem_nhds he0 hehi)
  have ht := (twoHeadCurve_continuousOn (1 / 2 - d) ⟨he0.le, hehi.le⟩).continuousAt
    (Icc_mem_nhds he0 hehi)
  have hmc : ContinuousAt (fun x : ℝ => mixedCurve (1 / 2 - x)) d :=
    hm.comp (by fun_prop)
  have htc : ContinuousAt (fun x : ℝ => twoHeadCurve (1 / 2 - x)) d :=
    ht.comp (by fun_prop)
  have hder : HasDerivAt (fun x : ℝ => twoHeadCurve (1 / 2 - x))
      (-((4 - 3 * twoHeadInverse (1 / 2 - d)) / (3 * twoHeadInverse (1 / 2 - d)))) d := by
    convert (twoHeadCurve_hasDerivAt ⟨he, hehi⟩).comp d
      ((hasDerivAt_const d (1 / 2 : ℝ)).sub (hasDerivAt_id d)) using 1
    · rfl
    · ring
  apply hder.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hd.1 hd.2, hmc.eventually_lt htc hactive] with x hx hact
  simp only [benchmark, not_le.mpr hx.1, ite_false, hx.2, ite_true, max_eq_right hact.le]
theorem strict_twoHead_contact_parameters {d : ℝ}
    (hd : d ∈ Ioo (1 / 4) (1 / 2)) (he : epsilonC < 1 / 2 - d)
    (hactive : mixedCurve (1 / 2 - d) < twoHeadCurve (1 / 2 - d)) :
    ∃ q ∈ Ioo (0 : ℝ) (213 / 1000),
      d = (1 - LowerE2Scalar.missingMass q) / 2 ∧
      benchmark d = twoHeadValue ((q + 2) / 3) ∧
      HasDerivAt benchmark (-LowerE2Scalar.multiplier q) d := by
  let z := twoHeadInverse (1 / 2 - d)
  have hi := twoHeadInverse_spec ⟨he.le, show 1 / 2 - d ≤ 1 / 4 by linarith [hd.1]⟩
  have hzlo : 2 / 3 < z := by
    by_contra h
    have hzq : z = 2 / 3 := le_antisymm (le_of_not_gt h) hi.1.1
    have hden := hi.2
    change twoHeadDensity z = 1 / 2 - d at hden
    rw [hzq, twoHeadDensity_two_thirds] at hden
    linarith [hd.1]
  have hq : 0 < 3 * z - 2 := by linarith
  refine ⟨3 * z - 2, ⟨hq, active_twoHead_parameter_lt_cutoff
    ⟨he.le, by linarith [hd.1]⟩ hactive.le⟩, ?_, ?_, ?_⟩
  · have hmass := LowerE2Scalar.missingMass_eq_twoHeadDensity hq.le
    rw [show (3 * z - 2 + 2) / 3 = z by ring] at hmass
    have hden : twoHeadDensity z = 1 / 2 - d := hi.2
    linarith
  · rw [show (3 * z - 2 + 2) / 3 = z by ring]
    have he0 : 1 / 2 - d ≠ 0 := by linarith [hd.2]
    simp only [benchmark, not_le.mpr hd.1, ite_false, hd.2, ite_true]
    rw [max_eq_right hactive.le]
    simp only [twoHeadCurve, he0, ite_false, not_le.mpr he]
    rfl
  · convert strict_twoHead_benchmark_hasDerivAt hd he hactive using 1
    unfold LowerE2Scalar.multiplier
    change -((2 - (3 * z - 2)) / (2 + (3 * z - 2))) = -((4 - 3 * z) / (3 * z))
    congr 1
    ring
end Erdos1017.Benchmark
end
end
-- BenchmarkSplitCurvature
section
noncomputable section
open Filter Set
open scoped Topology
namespace Erdos1017.Benchmark
theorem benchmark_split_eventually {d : ℝ}
    (hband : d ∈ Ioo (1 / 2 - epsilonStar) (1 / 2)) :
    benchmark =ᶠ[nhds d] (fun x : ℝ => splitValue (Real.sqrt (1 - 2 * x))) := by
  have hnear : ∀ᶠ x in nhds d, x ∈ Ioo (1 / 2 - epsilonStar) (1 / 2) :=
    Ioo_mem_nhds hband.1 hband.2
  filter_upwards [hnear] with x hx
  have hxq : ¬x ≤ 1 / 4 := by linarith [hx.1, epsilonStar_lt_tenth]
  have hxS : 1 / 2 - x ≤ epsilonStar := by linarith [hx.1]
  have hxC : 1 / 2 - x ≤ epsilonC :=
    hxS.trans (epsilonStar_lt_tenth.trans tenth_lt_epsilonC).le
  have hx0 : 1 / 2 - x ≠ 0 := by linarith [hx.2]
  simp only [benchmark, hxq, ite_false, hx.2, ite_true, mixedCurve, hxS,
    twoHeadCurve, hx0, hxC, max_self]
  congr 2
  ring
private theorem split_cell_eventually (n : ℕ) {d : ℝ}
    (hcell : Real.sqrt (1 - 2 * d) ∈
      Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) :
    (fun x : ℝ => splitValue (Real.sqrt (1 - 2 * x))) =ᶠ[nhds d]
      (fun x : ℝ => splitPolynomial (n + 1) (Real.sqrt (1 - 2 * x))) := by
  have hc : ContinuousAt (fun x : ℝ => Real.sqrt (1 - 2 * x)) d := by fun_prop
  have hnear := hc.eventually (isOpen_Ioo.mem_nhds hcell)
  filter_upwards [hnear] with x hx
  exact splitValue_on_cell n ⟨hx.1.le, hx.2.le⟩
private theorem splitPolynomial_density_contDiffAt (j : ℕ) {d : ℝ}
    (hd : d < 1 / 2) :
    ContDiffAt ℝ 2 (fun x : ℝ => splitPolynomial j (Real.sqrt (1 - 2 * x))) d := by
  have hinner : ContDiffAt ℝ 2 (fun x : ℝ => 1 - 2 * x) d := by fun_prop
  have hs := hinner.sqrt (show 1 - 2 * d ≠ 0 by linarith)
  unfold splitPolynomial
  exact (((contDiffAt_const.mul (hs.pow 2)).add
    (contDiffAt_const.mul hs)).sub contDiffAt_const).div_const _
theorem benchmark_contDiffAt_split_cell (n : ℕ) {d : ℝ}
    (hband : d ∈ Ioo (1 / 2 - epsilonStar) (1 / 2))
    (hcell : Real.sqrt (1 - 2 * d) ∈
      Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) :
    ContDiffAt ℝ 2 benchmark d := by
  exact (splitPolynomial_density_contDiffAt (n + 1) hband.2).congr_of_eventuallyEq
    ((benchmark_split_eventually hband).trans (split_cell_eventually n hcell))
theorem benchmark_hasDerivAt_split_cell (n : ℕ) {d : ℝ}
    (hband : d ∈ Ioo (1 / 2 - epsilonStar) (1 / 2))
    (hcell : Real.sqrt (1 - 2 * d) ∈
      Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) :
    HasDerivAt benchmark
      (2 * (2 * ((n + 1 : ℕ) : ℝ) + 1) /
        (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) -
          2 / (((n + 1 : ℕ) : ℝ) * Real.sqrt (1 - 2 * d))) d := by
  exact (splitValue_density_hasDerivAt n hcell).congr_of_eventuallyEq
    (benchmark_split_eventually hband)
theorem benchmark_second_deriv_split_cell (n : ℕ) {d : ℝ}
    (hband : d ∈ Ioo (1 / 2 - epsilonStar) (1 / 2))
    (hcell : Real.sqrt (1 - 2 * d) ∈
      Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) :
    deriv (deriv benchmark) d =
      -2 / (((n + 1 : ℕ) : ℝ) * Real.sqrt (1 - 2 * d) ^ 3) := by
  rw [((benchmark_split_eventually hband).deriv).deriv_eq]
  exact (splitValue_density_deriv_hasDerivAt n hcell).deriv
theorem benchmark_second_deriv_neg_split_cell (n : ℕ) {d : ℝ}
    (hband : d ∈ Ioo (1 / 2 - epsilonStar) (1 / 2))
    (hcell : Real.sqrt (1 - 2 * d) ∈
      Ioo (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1))) :
    deriv (deriv benchmark) d < 0 := by
  rw [benchmark_second_deriv_split_cell n hband hcell]
  exact splitPolynomial_density_curvature_neg (n + 1) (by omega) hband.2
end Erdos1017.Benchmark
end
end
-- BenchmarkSplitSideExtensions
section
noncomputable section
open Filter Set
open scoped Topology
namespace Erdos1017.Benchmark
def splitDensityExtension (j : ℕ) (d : ℝ) : ℝ :=
  splitPolynomial j (Real.sqrt (1 - 2 * d))
private theorem split_cusp_sqrt (m : ℕ) (hm : 0 < m) :
    Real.sqrt (1 - 2 * ((1 - 1 / (m : ℝ) ^ 2) / 2)) = 1 / (m : ℝ) := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have heq : 1 - 2 * ((1 - 1 / (m : ℝ) ^ 2) / 2) = (1 / (m : ℝ)) ^ 2 := by ring
  rw [heq, Real.sqrt_sq (by positivity)]
theorem split_cusp_mem_band (m : ℕ) (hm : 3 ≤ m) :
    (1 - 1 / (m : ℝ) ^ 2) / 2 ∈ Ioo (1 / 2 - epsilonStar) (1 / 2) := by
  have hmreal : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hsqrt : Real.sqrt (21 : ℝ) < 5 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21), Real.sqrt_nonneg (21 : ℝ)]
  have hstar : (1 / 18 : ℝ) < epsilonStar := by
    unfold epsilonStar
    linarith
  have hsq : (9 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hrecip : 1 / (m : ℝ) ^ 2 ≤ (1 / 9 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hsq
  constructor
  · linarith
  · have : 0 < 1 / (m : ℝ) ^ 2 := by positivity
    linarith
theorem splitDensityExtension_contDiffAt (j : ℕ) {d : ℝ} (hd : d < 1 / 2) :
    ContDiffAt ℝ 2 (splitDensityExtension j) d := by
  have hinner : ContDiffAt ℝ 2 (fun x : ℝ => 1 - 2 * x) d := by fun_prop
  have hs := hinner.sqrt (show 1 - 2 * d ≠ 0 by linarith)
  unfold splitDensityExtension splitPolynomial
  exact (((contDiffAt_const.mul (hs.pow 2)).add
    (contDiffAt_const.mul hs)).sub contDiffAt_const).div_const _
theorem splitDensityExtension_second_deriv (j : ℕ) (hj : 0 < j)
    {d : ℝ} (hd : d < 1 / 2) :
    deriv (deriv (splitDensityExtension j)) d =
      -2 / ((j : ℝ) * Real.sqrt (1 - 2 * d) ^ 3) := by
  have hnear : ∀ᶠ x in nhds d, x < 1 / 2 := Iio_mem_nhds hd
  have heq : deriv (splitDensityExtension j) =ᶠ[nhds d]
      (fun x : ℝ => 2 * (2 * (j : ℝ) + 1) / ((j : ℝ) * ((j : ℝ) + 1)) -
        2 / ((j : ℝ) * Real.sqrt (1 - 2 * x))) := by
    filter_upwards [hnear] with x hx
    exact (splitPolynomial_density_hasDerivAt j hj hx).deriv
  rw [heq.deriv_eq]
  exact (splitPolynomial_density_slope_hasDerivAt j hj hd).deriv
theorem splitDensityExtension_second_deriv_neg (j : ℕ) (hj : 0 < j)
    {d : ℝ} (hd : d < 1 / 2) :
    deriv (deriv (splitDensityExtension j)) d < 0 := by
  rw [splitDensityExtension_second_deriv j hj hd]
  exact splitPolynomial_density_curvature_neg j hj hd
theorem benchmark_split_cusp_left_eventually (m : ℕ) (hm : 3 ≤ m) :
    benchmark =ᶠ[nhdsWithin ((1 - 1 / (m : ℝ) ^ 2) / 2)
      (Iic ((1 - 1 / (m : ℝ) ^ 2) / 2))] splitDensityExtension (m - 1) := by
  let d : ℝ := (1 - 1 / (m : ℝ) ^ 2) / 2
  have hr : Real.sqrt (1 - 2 * d) = 1 / (m : ℝ) := split_cusp_sqrt m (by omega)
  have hmleft : (0 : ℝ) < (m - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hmorder : ((m - 1 : ℕ) : ℝ) < m := by exact_mod_cast (show m - 1 < m by omega)
  have hupper : Real.sqrt (1 - 2 * d) < 1 / ((m - 1 : ℕ) : ℝ) := by
    rw [hr]
    exact one_div_lt_one_div_of_lt hmleft hmorder
  have hc : ContinuousAt (fun x : ℝ => Real.sqrt (1 - 2 * x)) d := by fun_prop
  have hnear := hc.eventually (isOpen_Iio.mem_nhds hupper)
  have hband := benchmark_split_eventually (split_cusp_mem_band m hm)
  filter_upwards [hband.filter_mono nhdsWithin_le_nhds,
    hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hxB hxupper hxside
  have hxle : x ≤ d := hxside
  have hxlower : 1 / (m : ℝ) ≤ Real.sqrt (1 - 2 * x) := by
    rw [← hr]
    exact Real.sqrt_le_sqrt (by linarith)
  have hcast2 : ((m - 2 : ℕ) : ℝ) + 2 = m := by exact_mod_cast (show m - 2 + 2 = m by omega)
  have hcast1 : ((m - 2 : ℕ) : ℝ) + 1 = ((m - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show m - 2 + 1 = m - 1 by omega)
  have hcell : Real.sqrt (1 - 2 * x) ∈
      Icc (1 / (((m - 2 : ℕ) : ℝ) + 2)) (1 / (((m - 2 : ℕ) : ℝ) + 1)) := by
    rw [hcast2, hcast1]
    exact ⟨hxlower, hxupper.le⟩
  rw [hxB]
  simpa only [show m - 2 + 1 = m - 1 by omega, splitDensityExtension] using
    splitValue_on_cell (m - 2) hcell
theorem benchmark_split_cusp_right_eventually (m : ℕ) (hm : 3 ≤ m) :
    benchmark =ᶠ[nhdsWithin ((1 - 1 / (m : ℝ) ^ 2) / 2)
      (Ici ((1 - 1 / (m : ℝ) ^ 2) / 2))] splitDensityExtension m := by
  let d : ℝ := (1 - 1 / (m : ℝ) ^ 2) / 2
  have hr : Real.sqrt (1 - 2 * d) = 1 / (m : ℝ) := split_cusp_sqrt m (by omega)
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hlower : 1 / ((m : ℝ) + 1) < Real.sqrt (1 - 2 * d) := by
    rw [hr]
    exact one_div_lt_one_div_of_lt hm0 (by linarith)
  have hc : ContinuousAt (fun x : ℝ => Real.sqrt (1 - 2 * x)) d := by fun_prop
  have hnear : ∀ᶠ x in 𝓝 d, 1 / ((m:ℝ)+1) < Real.sqrt (1-2*x) := hc.eventually (lt_mem_nhds hlower)
  have hband := benchmark_split_eventually (split_cusp_mem_band m hm)
  filter_upwards [hband.filter_mono nhdsWithin_le_nhds,
    hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hxB hxlower hxside
  have hxle : d ≤ x := hxside
  have hxupper : Real.sqrt (1 - 2 * x) ≤ 1 / (m : ℝ) := by
    rw [← hr]
    exact Real.sqrt_le_sqrt (by linarith)
  have hcast1 : ((m - 1 : ℕ) : ℝ) + 1 = m := by exact_mod_cast (show m - 1 + 1 = m by omega)
  have hcast2 : ((m - 1 : ℕ) : ℝ) + 2 = (m : ℝ) + 1 := by
    exact_mod_cast (show m - 1 + 2 = m + 1 by omega)
  have hcell : Real.sqrt (1 - 2 * x) ∈
      Icc (1 / (((m - 1 : ℕ) : ℝ) + 2)) (1 / (((m - 1 : ℕ) : ℝ) + 1)) := by
    rw [hcast2, hcast1]
    exact ⟨hxlower.le, hxupper⟩
  rw [hxB]
  simpa only [show m - 1 + 1 = m by omega, splitDensityExtension] using
    splitValue_on_cell (m - 1) hcell
theorem split_cusp_left_hasDerivAt (m : ℕ) (hm : 3 ≤ m) :
    HasDerivAt (splitDensityExtension (m - 1)) (-(2 - 2 / (m : ℝ)))
      ((1 - 1 / (m : ℝ) ^ 2) / 2) := by
  have h := splitPolynomial_density_hasDerivAt (m - 1) (by omega)
    (split_cusp_mem_band m hm).2
  rw [split_cusp_sqrt m (by omega)] at h
  change HasDerivAt (fun x : ℝ => splitPolynomial (m - 1) (Real.sqrt (1 - 2 * x))) _ _
  convert h using 1
  have hs := split_cusp_left_own_slope m (by omega)
  linarith
theorem split_cusp_right_hasDerivAt (m : ℕ) (hm : 3 ≤ m) :
    HasDerivAt (splitDensityExtension m)
      (-(2 - 2 / (m : ℝ) - 2 / ((m : ℝ) + 1)))
      ((1 - 1 / (m : ℝ) ^ 2) / 2) := by
  have h := splitPolynomial_density_hasDerivAt m (by omega)
    (split_cusp_mem_band m hm).2
  rw [split_cusp_sqrt m (by omega)] at h
  change HasDerivAt (fun x : ℝ => splitPolynomial m (Real.sqrt (1 - 2 * x))) _ _
  convert h using 1
  have hs := split_cusp_right_own_slope m (by omega)
  linarith
end Erdos1017.Benchmark
end
end
-- BenchmarkMixedSplitJunction
section
noncomputable section
open Filter Set
open scoped Topology
namespace Erdos1017.Benchmark
private theorem junction_sqrt_mem :
    Real.sqrt (2 * epsilonStar) ∈ Ioo (1 / 3 : ℝ) (1 / 2) := by
  rw [sqrt_two_epsilonStar]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
  have hn := Real.sqrt_nonneg (21 : ℝ)
  constructor <;> nlinarith
private theorem junction_eventually :
    ∀ᶠ d : ℝ in nhds (1 / 2 - epsilonStar),
      d ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧
        1 / 2 - d < epsilonC ∧ 1 / 2 - d < epsilonD ∧
        Real.sqrt (2 * (1 / 2 - d)) ∈ Ioo (1 / 3 : ℝ) (1 / 2) := by
  have hd : (1 / 2 - epsilonStar : ℝ) ∈ Ioo (1 / 4 : ℝ) (1 / 2) := by
    constructor <;> linarith [epsilonStar_pos, epsilonStar_lt_tenth]
  have hc : ContinuousAt (fun d : ℝ => 1 / 2 - d) (1 / 2 - epsilonStar) := by
    fun_prop
  have heC : 1 / 2 - (1 / 2 - epsilonStar) < epsilonC := by
    linarith [epsilonStar_lt_tenth, tenth_lt_epsilonC]
  have heD : 1 / 2 - (1 / 2 - epsilonStar) < epsilonD := by
    linarith [epsilonStar_lt_epsilonD]
  have hr : ContinuousAt (fun d : ℝ => Real.sqrt (2 * (1 / 2 - d)))
      (1 / 2 - epsilonStar) := by fun_prop
  have hr0 : Real.sqrt (2 * (1 / 2 - (1 / 2 - epsilonStar))) ∈
      Ioo (1 / 3 : ℝ) (1 / 2) := by
    simpa only [sub_sub_cancel] using junction_sqrt_mem
  filter_upwards [Ioo_mem_nhds hd.1 hd.2,
    hc.eventually (eventually_lt_nhds heC), hc.eventually (eventually_lt_nhds heD),
    hr.eventually (Ioo_mem_nhds hr0.1 hr0.2)] with d hd heC heD hr
  exact ⟨hd, heC, heD, hr⟩
private theorem mixedStationary_junction_hasDerivWithinAt :
    HasDerivWithinAt (fun e => mixedValue (mixedInverse e))
      ((sigmaZero + 1) / (3 * sigmaZero)) (Ici epsilonStar) epsilonStar := by
  let D := -sigmaZero *
    (2 + 24 * sigmaZero + 93 * sigmaZero ^ 2 + 120 * sigmaZero ^ 3) /
    mixedDenominator sigmaZero ^ 3
  have hs0 : 0 < sigmaZero := by linarith [sigmaZero_bounds.1]
  have hD : D < 0 := by
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_neg_of_pos (neg_neg_of_pos hs0) (by positivity)
    · exact pow_pos (mixedDenominator_pos hs0.le) 3
  have hf : HasDerivAt mixedDensity D (mixedInverse epsilonStar) := by
    rw [mixedInverse_epsilonStar]
    exact mixedDensity_hasDerivAt hs0.le
  have hc : ContinuousWithinAt mixedInverse (Icc epsilonStar epsilonD) epsilonStar :=
    mixedInverse_continuousOn epsilonStar ⟨le_rfl, epsilonStar_lt_epsilonD.le⟩
  have hfg : ∀ᶠ e in nhdsWithin epsilonStar (Icc epsilonStar epsilonD),
      mixedDensity (mixedInverse e) = e := by
    filter_upwards [self_mem_nhdsWithin] with e he
    exact (mixedInverse_spec he).2
  have hinv : HasDerivWithinAt mixedInverse D⁻¹ (Icc epsilonStar epsilonD) epsilonStar :=
    HasFDerivWithinAt.of_local_left_inverse (t := univ)
      (by simpa only [nhdsWithin_univ] using hc.tendsto)
      (hf.hasFDerivAt_equiv hD.ne).hasFDerivWithinAt
      ⟨le_rfl, epsilonStar_lt_epsilonD.le⟩ hfg
  have hvalue : HasDerivAt mixedValue
      (((sigmaZero + 1) / (3 * sigmaZero)) * D) (mixedInverse epsilonStar) := by
    rw [mixedInverse_epsilonStar]
    exact mixedValue_hasDerivAt hs0
  have hcomp := hvalue.comp_hasDerivWithinAt epsilonStar hinv
  have hcomp' : HasDerivWithinAt (fun e => mixedValue (mixedInverse e))
      ((sigmaZero + 1) / (3 * sigmaZero)) (Icc epsilonStar epsilonD) epsilonStar := by
    convert hcomp using 1
    · rfl
    · rw [mul_assoc, mul_inv_cancel₀ hD.ne, mul_one]
  exact hcomp'.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE epsilonStar_lt_epsilonD)
private theorem benchmark_mixed_junction_left_eventually :
    benchmark =ᶠ[nhdsWithin (1 / 2 - epsilonStar) (Iic (1 / 2 - epsilonStar))]
      (fun d => mixedValue (mixedInverse (1 / 2 - d))) := by
  filter_upwards [junction_eventually.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with d hd hside
  have he : epsilonStar ≤ 1 / 2 - d := by
    change d ≤ 1 / 2 - epsilonStar at hside
    linarith
  have he0 : 1 / 2 - d ≠ 0 := by linarith [hd.1.2]
  have ht : twoHeadCurve (1 / 2 - d) = splitValue (Real.sqrt (2 * (1 / 2 - d))) := by
    simp only [twoHeadCurve, he0, ite_false, hd.2.1.le, ite_true]
  have hm : mixedCurve (1 / 2 - d) = mixedValue (mixedInverse (1 / 2 - d)) := by
    rcases eq_or_lt_of_le he with heq | hlt
    · rw [← heq, mixedInverse_epsilonStar]
      simp only [mixedCurve, le_refl, ite_true]
      exact mixedValue_sigmaZero.symm
    · simp only [mixedCurve, not_le.mpr hlt, ite_false, hd.2.2.1.le, ite_true]
  have hle : splitValue (Real.sqrt (2 * (1 / 2 - d))) ≤ mixedCurve (1 / 2 - d) := by
    rcases eq_or_lt_of_le he with heq | hlt
    · rw [← heq]
      simp only [mixedCurve, le_refl, ite_true]
    · exact (split_lt_mixedCurve ⟨hlt, hd.2.2.1.le⟩
        ⟨hd.2.2.2.1.le, hd.2.2.2.2.le⟩).le
  simp only [benchmark, not_le.mpr hd.1.1, ite_false, hd.1.2, ite_true, ht]
  rw [max_eq_left hle, hm]
theorem benchmark_mixed_split_left_hasDerivWithinAt :
    HasDerivWithinAt benchmark (-(Real.sqrt 21 - 1) / 6)
      (Iic (1 / 2 - epsilonStar)) (1 / 2 - epsilonStar) := by
  have hmaps : MapsTo (fun d : ℝ => 1 / 2 - d)
      (Iic (1 / 2 - epsilonStar)) (Ici epsilonStar) := by
    intro d hd
    change d ≤ 1 / 2 - epsilonStar at hd
    change epsilonStar ≤ 1 / 2 - d
    linarith
  have h := mixedStationary_junction_hasDerivWithinAt.comp_of_eq
    (1 / 2 - epsilonStar)
    (((hasDerivAt_const (1 / 2 - epsilonStar) (1 / 2 : ℝ)).sub
      (hasDerivAt_id (1 / 2 - epsilonStar))).hasDerivWithinAt)
    hmaps (by dsimp; ring)
  have h' : HasDerivWithinAt (fun d => mixedValue (mixedInverse (1 / 2 - d)))
      (-(Real.sqrt 21 - 1) / 6)
      (Iic (1 / 2 - epsilonStar)) (1 / 2 - epsilonStar) := by
    convert h using 1
    · rfl
    · rw [mixed_own_slope_sigmaZero]
      ring
  exact h'.congr_of_eventuallyEq benchmark_mixed_junction_left_eventually
    (benchmark_mixed_junction_left_eventually.self_of_nhdsWithin (by simp))
theorem benchmark_mixed_split_right_eventually :
    benchmark =ᶠ[nhdsWithin (1 / 2 - epsilonStar) (Ici (1 / 2 - epsilonStar))]
      splitDensityExtension 2 := by
  filter_upwards [junction_eventually.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with d hd hside
  have he : 1 / 2 - d ≤ epsilonStar := by
    change 1 / 2 - epsilonStar ≤ d at hside
    linarith
  have he0 : 1 / 2 - d ≠ 0 := by linarith [hd.1.2]
  have ht : twoHeadCurve (1 / 2 - d) = splitValue (Real.sqrt (2 * (1 / 2 - d))) := by
    simp only [twoHeadCurve, he0, ite_false, hd.2.1.le, ite_true]
  have hm : mixedCurve (1 / 2 - d) = splitValue (Real.sqrt (2 * (1 / 2 - d))) := by
    simp only [mixedCurve, he, ite_true]
  simp only [benchmark, not_le.mpr hd.1.1, ite_false, hd.1.2, ite_true, hm, ht, max_self]
  rw [splitValue_index_two hd.2.2.2.1.le hd.2.2.2.2]
  rw [show 2 * (1 / 2 - d) = 1 - 2 * d by ring]
  norm_num [splitDensityExtension, splitPolynomial]
theorem splitDensityExtension_two_junction_hasDerivAt :
    HasDerivAt (splitDensityExtension 2) (-(Real.sqrt 21 - 1) / 6)
      (1 / 2 - epsilonStar) := by
  have hd : (1 / 2 - epsilonStar : ℝ) < 1 / 2 := by linarith [epsilonStar_pos]
  have h := splitPolynomial_density_hasDerivAt 2 (by norm_num) hd
  change HasDerivAt (splitDensityExtension 2) _ _ at h
  convert h using 1
  rw [show 1 - 2 * (1 / 2 - epsilonStar) = 2 * epsilonStar by ring]
  have hs := split_own_slope_epsilonStar
  linarith
theorem benchmark_mixed_split_right_hasDerivWithinAt :
    HasDerivWithinAt benchmark (-(Real.sqrt 21 - 1) / 6)
      (Ici (1 / 2 - epsilonStar)) (1 / 2 - epsilonStar) := by
  exact splitDensityExtension_two_junction_hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
    benchmark_mixed_split_right_eventually
    (benchmark_mixed_split_right_eventually.self_of_nhdsWithin (by simp))
end Erdos1017.Benchmark
end
end
-- QuadraticSmoothContact
section
noncomputable section
open Set Filter
open scoped Topology
namespace Erdos1017.SmoothContact
theorem second_deriv_nonpos_of_local_max {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hmax : IsLocalMax f 0) : deriv (deriv f) 0 ≤ 0 := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn le_rfl (by norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  let I : Set ℝ := Ioo (-ε) ε
  have hI : I ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have hsub : I ⊆ s := by
    intro x hx
    apply hball
    simpa only [I, mem_Ioo, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] using hx
  have hcont : ContDiffOn ℝ 2 f I := hfs.mono hsub
  have hzero : deriv f 0 = 0 := hmax.deriv_eq_zero
  have hiter (k : ℕ) (hk : k ≤ 2) :
      iteratedDerivWithin k f I 0 = iteratedDeriv k f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo _ _) (hf.of_le (by exact_mod_cast hk))
      (mem_of_mem_nhds hI)
  have hpoly (x : ℝ) : taylorWithinEval f 2 I 0 x = f 0 + deriv (deriv f) 0 * x ^ 2 / 2 := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hiter 0 (by omega), hiter 1 (by omega), hiter 2 (by omega)]
    simp [iteratedDeriv_succ, hzero]
    ring
  dsimp only [I] at hpoly
  have ht := Real.taylor_tendsto (f := f) (n := 2) (convex_Ioo _ _) (mem_of_mem_nhds hI) hcont
  rw [nhdsWithin_eq_nhds.mpr hI] at ht
  simp only [hpoly, sub_zero] at ht
  have ht' := ht.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hle : 0 ≤ -deriv (deriv f) 0 / 2 := by
    apply le_of_tendsto ht'
    filter_upwards [hmax.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hx0
    have hx : f x ≤ f 0 := hx
    have hx0 : 0 < x := hx0
    apply (div_le_iff₀ (sq_pos_of_pos hx0)).mpr
    nlinarith
  linarith
private theorem quadratic_hasDerivAt (c a q t : ℝ) :
    HasDerivAt (fun t : ℝ => c + t * a + t ^ 2 * q / 2) (a + t * q) t := by
  convert ((hasDerivAt_const t c).add ((hasDerivAt_id t).mul_const a)).add
    ((((hasDerivAt_id t).pow 2).mul_const q).div_const 2) using 1
  · funext x
    simp only [Pi.add_apply, Pi.pow_apply, id_eq]
  · simp only [id_eq]
    ring
theorem quadratic_first_variation {B : ℝ → ℝ} {d c a y qA qY β : ℝ}
    (hB : HasDerivAt B β d)
    (hmax : IsLocalMax
      (fun t : ℝ => c + t * y + t ^ 2 * qY / 2 - B (d + t * a + t ^ 2 * qA / 2)) 0) :
    y = β * a := by
  have hcomp := hB.comp_of_eq 0 (quadratic_hasDerivAt d a qA 0) (by simp)
  have h := hmax.hasDerivAt_eq_zero ((quadratic_hasDerivAt c y qY 0).sub hcomp)
  simp only [zero_mul, add_zero] at h
  linarith
theorem quadratic_curvature {B : ℝ → ℝ} {d c a y qA qY : ℝ}
    (hB : ContDiffAt ℝ 2 B d)
    (hmax : IsLocalMax
      (fun t : ℝ => c + t * y + t ^ 2 * qY / 2 - B (d + t * a + t ^ 2 * qA / 2)) 0) :
    qY - deriv B d * qA ≤ deriv (deriv B) d * a ^ 2 := by
  let D := fun t : ℝ => d + t * a + t ^ 2 * qA / 2
  let H := fun t : ℝ => c + t * y + t ^ 2 * qY / 2 - B (D t)
  have hD0 : D 0 = d := by simp [D]
  have hD : ContDiffAt ℝ 2 D 0 := by fun_prop
  have hBc : ContDiffAt ℝ 2 B (D 0) := hD0.symm ▸ hB
  have hH : ContDiffAt ℝ 2 H 0 := (by fun_prop :
    ContDiffAt ℝ 2 (fun t : ℝ => c + t * y + t ^ 2 * qY / 2) 0).sub (hBc.comp 0 hD)
  have hderiv : deriv H =ᶠ[nhds 0]
      (fun t : ℝ => y + t * qY - deriv B (D t) * (a + t * qA)) := by
    have hDt : Tendsto D (nhds 0) (nhds d) := by simpa only [hD0] using hD.continuousAt.tendsto
    have hnear : ∀ᶠ t : ℝ in nhds 0, ContDiffAt ℝ 2 B (D t) :=
      hDt.eventually (hB.eventually (by norm_num))
    filter_upwards [hnear] with t ht
    have hcomp := (ht.differentiableAt (by norm_num)).hasDerivAt.comp t
      (quadratic_hasDerivAt d a qA t)
    exact ((quadratic_hasDerivAt c y qY t).sub hcomp).deriv
  have hB' : HasDerivAt (deriv B) (deriv (deriv B) d) d :=
    (hB.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have hcomp := hB'.comp_of_eq 0 (quadratic_hasDerivAt d a qA 0) (by simp)
  have hformula := ((hasDerivAt_const (0 : ℝ) y).add
    ((hasDerivAt_id 0).mul_const qY)).sub
    (hcomp.mul ((hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id 0).mul_const qA)))
  have hsecond := hformula.congr_of_eventuallyEq hderiv
  have heq := hsecond.deriv
  simp only [Pi.add_apply, Function.comp_apply, id_eq, zero_mul, add_zero, one_mul,
    zero_add, zero_pow (by omega : 2 ≠ 0), zero_div] at heq
  have hnonpos := second_deriv_nonpos_of_local_max hH hmax
  rw [heq] at hnonpos
  nlinarith
end Erdos1017.SmoothContact
end
end
-- QuadraticOneSidedContact
section
noncomputable section
open Set Filter
open scoped Topology
namespace Erdos1017.SmoothContact
private theorem second_deriv_nonpos_of_right_local_max {f : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hzero : deriv f 0 = 0)
    (hmax : IsLocalMaxOn f (Ici 0) 0) : deriv (deriv f) 0 ≤ 0 := by
  obtain ⟨s, hs, hfs⟩ := hf.contDiffOn le_rfl (by norm_num)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  let I : Set ℝ := Ioo (-ε) ε
  have hI : I ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by linarith) hε
  have hsub : I ⊆ s := by
    intro x hx
    apply hball
    simpa only [I, mem_Ioo, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] using hx
  have hcont : ContDiffOn ℝ 2 f I := hfs.mono hsub
  have hiter (k : ℕ) (hk : k ≤ 2) :
      iteratedDerivWithin k f I 0 = iteratedDeriv k f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ioo _ _) (hf.of_le (by exact_mod_cast hk))
      (mem_of_mem_nhds hI)
  have hpoly (x : ℝ) : taylorWithinEval f 2 I 0 x = f 0 + deriv (deriv f) 0 * x ^ 2 / 2 := by
    rw [taylor_within_apply]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hiter 0 (by omega), hiter 1 (by omega), hiter 2 (by omega)]
    simp [iteratedDeriv_succ, hzero]
    ring
  dsimp only [I] at hpoly
  have ht := Real.taylor_tendsto (f := f) (n := 2) (convex_Ioo _ _) (mem_of_mem_nhds hI) hcont
  rw [nhdsWithin_eq_nhds.mpr hI] at ht
  simp only [hpoly, sub_zero] at ht
  have ht' := ht.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hmax' : ∀ᶠ x in nhdsWithin (0 : ℝ) (Ioi 0), f x ≤ f 0 :=
    hmax.filter_mono (nhdsWithin_mono 0 (Set.Ioi_subset_Ici_self))
  have hle : 0 ≤ -deriv (deriv f) 0 / 2 := by
    apply le_of_tendsto ht'
    filter_upwards [hmax', self_mem_nhdsWithin] with x hx hx0
    have hx0 : 0 < x := hx0
    apply (div_le_iff₀ (sq_pos_of_pos hx0)).mpr
    nlinarith
  linarith
theorem quadratic_right_curvature {B : ℝ → ℝ} {d c a y qA qY : ℝ}
    (hB : ContDiffAt ℝ 2 B d) (hfirst : y = deriv B d * a)
    (hmax : IsLocalMaxOn
      (fun t : ℝ => c + t * y + t ^ 2 * qY / 2 - B (d + t * a + t ^ 2 * qA / 2))
      (Ici 0) 0) :
    qY - deriv B d * qA ≤ deriv (deriv B) d * a ^ 2 := by
  let D := fun t : ℝ => d + t * a + t ^ 2 * qA / 2
  let H := fun t : ℝ => c + t * y + t ^ 2 * qY / 2 - B (D t)
  have hD0 : D 0 = d := by simp [D]
  have hD : ContDiffAt ℝ 2 D 0 := by fun_prop
  have hBc : ContDiffAt ℝ 2 B (D 0) := hD0.symm ▸ hB
  have hH : ContDiffAt ℝ 2 H 0 := (by fun_prop :
    ContDiffAt ℝ 2 (fun t : ℝ => c + t * y + t ^ 2 * qY / 2) 0).sub (hBc.comp 0 hD)
  have hDfirst : HasDerivAt D a 0 := by
    simpa only [zero_mul, add_zero] using quadratic_hasDerivAt d a qA 0
  have hYfirst : HasDerivAt (fun t : ℝ => c + t * y + t ^ 2 * qY / 2) y 0 := by
    simpa only [zero_mul, add_zero] using quadratic_hasDerivAt c y qY 0
  have hHfirst : HasDerivAt H (y - deriv B d * a) 0 :=
    hYfirst.sub ((hB.differentiableAt (by norm_num)).hasDerivAt.comp_of_eq 0 hDfirst hD0.symm)
  have hzero : deriv H 0 = 0 := by
    rw [hHfirst.deriv, hfirst, sub_self]
  have hderiv : deriv H =ᶠ[nhds 0]
      (fun t : ℝ => y + t * qY - deriv B (D t) * (a + t * qA)) := by
    have hDt : Tendsto D (nhds 0) (nhds d) := by simpa only [hD0] using hD.continuousAt.tendsto
    have hnear : ∀ᶠ t : ℝ in nhds 0, ContDiffAt ℝ 2 B (D t) :=
      hDt.eventually (hB.eventually (by norm_num))
    filter_upwards [hnear] with t ht
    have hcomp := (ht.differentiableAt (by norm_num)).hasDerivAt.comp t
      (quadratic_hasDerivAt d a qA t)
    exact ((quadratic_hasDerivAt c y qY t).sub hcomp).deriv
  have hB' : HasDerivAt (deriv B) (deriv (deriv B) d) d :=
    (hB.derivWithin (m := 1) (by norm_num)).differentiableAt_one.hasDerivAt
  have hcomp := hB'.comp_of_eq 0 (quadratic_hasDerivAt d a qA 0) (by simp)
  have hformula := ((hasDerivAt_const (0 : ℝ) y).add
    ((hasDerivAt_id 0).mul_const qY)).sub
    (hcomp.mul ((hasDerivAt_const (0 : ℝ) a).add ((hasDerivAt_id 0).mul_const qA)))
  have hsecond := hformula.congr_of_eventuallyEq hderiv
  have heq := hsecond.deriv
  simp only [Pi.add_apply, Function.comp_apply, id_eq, zero_mul, add_zero, one_mul,
    zero_add, zero_pow (by omega : 2 ≠ 0), zero_div] at heq
  have hnonpos := second_deriv_nonpos_of_right_local_max hH hzero hmax
  rw [heq] at hnonpos
  nlinarith
end Erdos1017.SmoothContact
end
end
-- DecoratedKernel
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Erdos1017
structure DecoratedKernel (Ω C : Type*) [MeasurableSpace Ω] [MeasurableSpace C]
    (μ : Measure Ω) where
  kernel : Kernel (Ω × Ω) C
  markov : IsMarkovKernel kernel
  symm : ∀ᵐ p ∂μ.prod μ, kernel p.swap = kernel p
namespace DecoratedKernel
variable {Ω C : Type*} [MeasurableSpace Ω] [MeasurableSpace C]
  {μ ν : Measure Ω}
instance (W : DecoratedKernel Ω C μ) : IsMarkovKernel W.kernel := W.markov
def law (W : DecoratedKernel Ω C μ) (p : Ω × Ω) : ProbabilityMeasure C :=
  ⟨W.kernel p, inferInstance⟩
def moment (W : DecoratedKernel Ω C μ) (f : C → ℝ) (p : Ω × Ω) : ℝ :=
  ∫ c, f c ∂W.kernel p
theorem stronglyMeasurable_moment (W : DecoratedKernel Ω C μ)
    {f : C → ℝ} (hf : StronglyMeasurable f) : StronglyMeasurable (W.moment f) :=
  hf.integral_kernel
theorem moment_symm (W : DecoratedKernel Ω C μ) (f : C → ℝ) :
    ∀ᵐ p ∂μ.prod μ, W.moment f p.swap = W.moment f p := by
  filter_upwards [W.symm] with p hp
  simp only [moment, hp]
theorem moment_mem_Icc (W : DecoratedKernel Ω C μ) {f : C → ℝ}
    (hf : StronglyMeasurable f) (hbound : ∀ c, f c ∈ Icc 0 1) (p : Ω × Ω) :
    W.moment f p ∈ Icc 0 1 := by
  have hint : Integrable f (W.kernel p) :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun c => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbound c).1]
      exact (hbound c).2)
  exact ⟨integral_nonneg (fun c => (hbound c).1),
    (integral_mono hint (integrable_const 1) (fun c => (hbound c).2)).trans_eq (by simp)⟩
def momentGraphon [SFinite μ] (W : DecoratedKernel Ω C μ) (f : C → ℝ)
    (hf : StronglyMeasurable f) (hbound : ∀ c, f c ∈ Icc 0 1) : Graphon Ω μ where
  toAEEqFun := AEEqFun.mk (W.moment f) (W.stronglyMeasurable_moment hf).aestronglyMeasurable
  symm' := by
    have h := AEEqFun.coeFn_mk (μ := μ.prod μ) (W.moment f)
      (W.stronglyMeasurable_moment hf).aestronglyMeasurable
    filter_upwards [h, ae_prod_swap h, W.moment_symm f] with p hp hps hsymm
    rw [hp, hps, hsymm]
  ae_mem_Icc := by
    filter_upwards [AEEqFun.coeFn_mk (W.moment f)
      (W.stronglyMeasurable_moment hf).aestronglyMeasurable] with p hp
    rw [hp]
    exact W.moment_mem_Icc hf hbound p
def changeMeasure [SFinite μ] [SFinite ν] (W : DecoratedKernel Ω C μ) (hν : ν ≪ μ) :
    DecoratedKernel Ω C ν where
  kernel := W.kernel
  markov := W.markov
  symm := (hν.prod hν).ae_le W.symm
def sampleLaw {ι : Type*} [Fintype ι] (W : DecoratedKernel Ω C μ)
    (pairs : ι → Ω × Ω) : Measure (ι → C) :=
  Measure.pi (fun i => W.kernel (pairs i))
instance {ι : Type*} [Fintype ι] (W : DecoratedKernel Ω C μ)
    (pairs : ι → Ω × Ω) : IsProbabilityMeasure (W.sampleLaw pairs) := by
  unfold sampleLaw
  infer_instance
theorem sampleLaw_rectangle {ι : Type*} [Fintype ι] (W : DecoratedKernel Ω C μ)
    (pairs : ι → Ω × Ω) (s : ι → Set C) :
    W.sampleLaw pairs (Set.univ.pi s) = ∏ i, W.kernel (pairs i) (s i) :=
  Measure.pi_pi _ _
def sampleKernel {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (W : DecoratedKernel Ω C μ) (pairs : X → ι → Ω × Ω)
    (hpairs : ∀ i, Measurable (fun x => pairs x i)) : Kernel X (ι → C) where
  toFun x := W.sampleLaw (pairs x)
  measurable' := by
    apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      generateFrom_pi.symm isPiSystem_pi
    rintro s ⟨t, ht, rfl⟩
    simp only [sampleLaw_rectangle]
    exact Finset.measurable_prod _ (fun i _ =>
      (W.kernel.measurable_coe (ht i (Set.mem_univ i))).comp (hpairs i))
instance {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (W : DecoratedKernel Ω C μ) (pairs : X → ι → Ω × Ω)
    (hpairs : ∀ i, Measurable (fun x => pairs x i)) :
    IsMarkovKernel (W.sampleKernel pairs hpairs) := by
  constructor
  intro x
  change IsProbabilityMeasure (W.sampleLaw (pairs x))
  infer_instance
def map {D : Type*} [MeasurableSpace D] (W : DecoratedKernel Ω C μ)
    (f : C → D) (hf : Measurable f) : DecoratedKernel Ω D μ where
  kernel := W.kernel.map f
  markov := Kernel.IsMarkovKernel.map W.kernel hf
  symm := by
    filter_upwards [W.symm] with p hp
    simp only [Kernel.map_apply _ hf, hp]
theorem sampleLaw_map {ι D : Type*} [Fintype ι] [MeasurableSpace D]
    (W : DecoratedKernel Ω C μ) (pairs : ι → Ω × Ω)
    (f : C → D) (hf : Measurable f) :
    (W.map f hf).sampleLaw pairs =
      (W.sampleLaw pairs).map (fun c i => f (c i)) := by
  unfold sampleLaw
  simp only [map, Kernel.map_apply _ hf]
  exact (Measure.pi_map_pi (fun _ => hf.aemeasurable)).symm
theorem pi_absolutelyContinuous [SigmaFinite μ] [SigmaFinite ν] (hν : ν ≪ μ) (n : ℕ) :
    Measure.pi (fun _ : Fin n => ν) ≪ Measure.pi (fun _ : Fin n => μ) := by
  induction n with
  | zero =>
    rw [Measure.pi_of_empty _ (fun i : Fin 0 => Fin.elim0 i),
      Measure.pi_of_empty _ (fun i : Fin 0 => Fin.elim0 i)]
  | succ n ih =>
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Ω) 0).symm
    have h := e.measurableEmbedding.absolutelyContinuous_map (hν.prod ih)
    have hμ := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    have hν' := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) 0).symm
    rw [← hμ.map_eq, ← hν'.map_eq]
    exact h
end DecoratedKernel
end Erdos1017
end
end
-- CappedModel
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
namespace Erdos1017
def cappedColors : Set (ℝ × ℝ) :=
  ({0} ×ˢ {0}) ∪ ({1} ×ˢ Icc (-3) 1)
abbrev CappedColor := cappedColors
instance : CompactSpace CappedColor :=
  isCompact_iff_compactSpace.mp
    ((isCompact_singleton.prod isCompact_singleton).union
      (isCompact_singleton.prod isCompact_Icc))
namespace CappedColor
def adjacency (c : CappedColor) : ℝ := c.val.1
def charge (c : CappedColor) : ℝ := c.val.2
def absent : CappedColor := ⟨(0, 0), Or.inl ⟨rfl, rfl⟩⟩
def present (y : ℝ) (hy : y ∈ Icc (-3) 1) : CappedColor :=
  ⟨(1, y), Or.inr ⟨rfl, hy⟩⟩
theorem continuous_adjacency : Continuous adjacency :=
  continuous_fst.comp continuous_subtype_val
theorem continuous_charge : Continuous charge :=
  continuous_snd.comp continuous_subtype_val
theorem adjacency_mem (c : CappedColor) : adjacency c ∈ Icc 0 1 := by
  rcases c.property with h | h
  · simp only [Set.mem_prod, Set.mem_singleton_iff] at h
    simp [adjacency, h.1]
  · simp only [Set.mem_prod, Set.mem_singleton_iff] at h
    simp [adjacency, h.1]
theorem charge_mem (c : CappedColor) : charge c ∈ Icc (-3) 1 := by
  rcases c.property with h | h
  · simp only [Set.mem_prod, Set.mem_singleton_iff] at h
    simp [charge, h.2]
  · exact h.2
theorem adjacency_eq_zero_or_one (c : CappedColor) : adjacency c = 0 ∨ adjacency c = 1 := by
  rcases c.property with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1
@[simp] theorem adjacency_absent : adjacency absent = 0 := rfl
@[simp] theorem charge_absent : charge absent = 0 := rfl
end CappedColor
abbrev CliquePair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
namespace CappedModel
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
abbrev Model (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) :=
  DecoratedKernel Ω CappedColor μ
def cliqueLaw (W : Model Ω μ) {n : ℕ} (x : Fin n → Ω) : Measure (CliquePair n → CappedColor) :=
  W.sampleLaw (fun e => (x e.val.1, x e.val.2))
instance (W : Model Ω μ) {n : ℕ} (x : Fin n → Ω) :
    IsProbabilityMeasure (cliqueLaw W x) := by
  unfold cliqueLaw
  infer_instance
def cliqueKernel (W : Model Ω μ) (n : ℕ) : Kernel (Fin n → Ω) (CliquePair n → CappedColor) :=
  W.sampleKernel (fun x e => (x e.val.1, x e.val.2))
    (fun e => (measurable_pi_apply e.val.1).prodMk (measurable_pi_apply e.val.2))
instance (W : Model Ω μ) (n : ℕ) : IsMarkovKernel (cliqueKernel W n) := by
  unfold cliqueKernel
  infer_instance
def violation {n : ℕ} (c : CliquePair n → CappedColor) : ℝ :=
  max ((∑ e, CappedColor.charge (c e)) - 1) 0 * ∏ e, CappedColor.adjacency (c e)
theorem continuous_violation (n : ℕ) :
    Continuous (violation : (CliquePair n → CappedColor) → ℝ) := by
  unfold violation CappedColor.adjacency CappedColor.charge
  fun_prop
theorem violation_nonneg {n : ℕ} (c : CliquePair n → CappedColor) : 0 ≤ violation c := by
  apply mul_nonneg (le_max_right _ _)
  exact Finset.prod_nonneg (fun e _ => (CappedColor.adjacency_mem (c e)).1)
def testIntegral (W : Model Ω μ) (n : ℕ) : ℝ≥0∞ :=
  ∫⁻ x : Fin n → Ω, ∫⁻ c, ENNReal.ofReal (violation c) ∂cliqueLaw W x
    ∂Measure.pi (fun _ : Fin n => μ)
theorem testIntegral_eq_zero_iff (W : Model Ω μ) (n : ℕ) :
    testIntegral W n = 0 ↔ ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ),
      ∀ᵐ c ∂cliqueLaw W x, violation c = 0 := by
  have hm : Measurable (fun c : CliquePair n → CappedColor => ENNReal.ofReal (violation c)) :=
    (continuous_violation n).measurable.ennreal_ofReal
  have hinner : Measurable (fun x : Fin n → Ω =>
      ∫⁻ c, ENNReal.ofReal (violation c) ∂cliqueLaw W x) :=
    hm.lintegral_kernel (κ := cliqueKernel W n)
  rw [testIntegral, lintegral_eq_zero_iff hinner]
  apply Filter.eventually_congr
  filter_upwards with x
  simp only [Pi.zero_apply]
  rw [lintegral_eq_zero_iff hm]
  apply Filter.eventually_congr
  filter_upwards with c
  simp only [Pi.zero_apply]
  rw [ENNReal.ofReal_eq_zero]
  exact ⟨fun h => le_antisymm h (violation_nonneg c), fun h => h.le⟩
def Feasible (r : ℕ) (W : Model Ω μ) : Prop :=
  ∀ n, 2 ≤ n → n ≤ r → ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ),
    ∀ᵐ c ∂cliqueLaw W x, violation c = 0
theorem feasible_iff_testIntegral (W : Model Ω μ) (r : ℕ) :
    Feasible r W ↔ ∀ n, 2 ≤ n → n ≤ r → testIntegral W n = 0 := by
  simp only [Feasible, testIntegral_eq_zero_iff]
def density (W : Model Ω μ) : ℝ :=
  (∫ p, W.moment CappedColor.adjacency p ∂μ.prod μ) / 2
def objective (W : Model Ω μ) : ℝ :=
  (∫ p, W.moment CappedColor.charge p ∂μ.prod μ) / 2
def IsFixedMeasureMaximizer (r : ℕ) (W : Model Ω μ) : Prop :=
  Feasible r W ∧ ∀ V : Model Ω μ, Feasible r V → density V = density W →
    objective V ≤ objective W
def IsMaximizer (r : ℕ) (W : Model Ω μ) : Prop :=
  Feasible r W ∧ ∀ (ν : Measure Ω) [IsProbabilityMeasure ν], ν ≪ μ →
    ∀ V : Model Ω ν, Feasible r V → density V = density W → objective V ≤ objective W
theorem feasible_changeMeasure [SigmaFinite μ] [SigmaFinite ν]
    (W : Model Ω μ) (hν : ν ≪ μ) {r : ℕ} (hW : Feasible r W) :
    Feasible r (W.changeMeasure hν) := by
  intro n hn hnr
  exact (DecoratedKernel.pi_absolutelyContinuous hν n).ae_le (hW n hn hnr)
theorem violation_map_deletion {n : ℕ} (f : CappedColor → CappedColor)
    (hf : ∀ c, f c = CappedColor.absent ∨ f c = c)
    (c : CliquePair n → CappedColor) (hc : violation c = 0) :
    violation (fun e => f (c e)) = 0 := by
  classical
  by_cases h : ∃ e, f (c e) = CappedColor.absent
  · obtain ⟨e, he⟩ := h
    have hprod : (∏ i, CappedColor.adjacency (f (c i))) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ e) (by rw [he]; rfl)
    simp only [violation, hprod, mul_zero]
  · have heq : ∀ e, f (c e) = c e := by
      intro e
      exact (hf (c e)).resolve_left (fun he => h ⟨e, he⟩)
    simpa only [heq] using hc
theorem feasible_map_deletion (W : Model Ω μ) {r : ℕ} (hW : Feasible r W)
    (f : CappedColor → CappedColor) (hf : Measurable f)
    (hdelete : ∀ c, f c = CappedColor.absent ∨ f c = c) :
    Feasible r (W.map f hf) := by
  intro n hn hnr
  filter_upwards [hW n hn hnr] with x hx
  unfold cliqueLaw
  rw [DecoratedKernel.sampleLaw_map]
  have hm : Measurable (fun c : CliquePair n → CappedColor => fun e => f (c e)) :=
    measurable_pi_iff.mpr (fun e => hf.comp (measurable_pi_apply e))
  apply (ae_map_iff hm.aemeasurable
    (measurableSet_eq_fun (continuous_violation n).measurable measurable_const)).2
  exact hx.mono (fun c hc => violation_map_deletion f hdelete c hc)
open scoped Classical in
def deleteColors (W : Model Ω μ) (s : Set CappedColor) (hs : MeasurableSet s) : Model Ω μ :=
  W.map (s.piecewise (fun _ => CappedColor.absent) id)
    (measurable_const.piecewise hs measurable_id)
theorem feasible_deleteColors (W : Model Ω μ) {r : ℕ} (hW : Feasible r W)
    (s : Set CappedColor) (hs : MeasurableSet s) : Feasible r (deleteColors W s hs) := by
  classical
  apply feasible_map_deletion W hW
  intro c
  by_cases hc : c ∈ s
  · exact Or.inl (Set.piecewise_eq_of_mem s _ _ hc)
  · exact Or.inr (Set.piecewise_eq_of_notMem s _ _ hc)
end CappedModel
end Erdos1017
end
end
-- FiniteSubsetSampling
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.FiniteArity
variable {α : Type*} [DecidableEq α]
theorem sum_subset_sample (U : Finset α) (r k : ℕ) (hrk : r ≤ k)
    (f : Finset α → ℝ) :
    (∑ S ∈ U.powersetCard k, ∑ t ∈ S.powersetCard r, f t) =
      ((U.card - r).choose (k - r) : ℝ) * ∑ t ∈ U.powersetCard r, f t := by
  have hinner (S : Finset α) (hS : S ∈ U.powersetCard k) :
      (∑ t ∈ S.powersetCard r, f t) =
        ∑ t ∈ U.powersetCard r, if t ⊆ S then f t else 0 := by
    rw [← Finset.sum_filter]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨htS, hcard⟩
      exact ⟨⟨htS.trans (Finset.mem_powersetCard.mp hS).1, hcard⟩, htS⟩
    · rintro ⟨⟨_, hcard⟩, htS⟩
      exact ⟨htS, hcard⟩
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard := Finset.card_filter_powersetCard_subset t U k
    (Finset.mem_powersetCard.mp ht).1
    (by simpa [(Finset.mem_powersetCard.mp ht).2] using hrk)
  rw [hcard, (Finset.mem_powersetCard.mp ht).2]
def subsetAverage (U : Finset α) (r : ℕ) (f : Finset α → ℝ) : ℝ :=
  (∑ t ∈ U.powersetCard r, f t) / (U.card.choose r : ℝ)
theorem subset_sample_average (U : Finset α) (r k : ℕ) (hrk : r ≤ k)
    (hkU : k ≤ U.card) (f : Finset α → ℝ) :
    (∑ S ∈ U.powersetCard k, ∑ t ∈ S.powersetCard r, f t) / (U.card.choose k : ℝ) =
      (k.choose r : ℝ) * subsetAverage U r f := by
  have hk : (U.card.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkU).ne'
  have hr : (U.card.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (hrk.trans hkU)).ne'
  have hcoeff : ((U.card - r).choose (k - r) : ℝ) / (U.card.choose k : ℝ) =
      (k.choose r : ℝ) / (U.card.choose r : ℝ) := by
    apply (div_eq_div_iff hk hr).mpr
    exact_mod_cast (by simpa [mul_comm] using (Nat.choose_mul (n := U.card) hrk).symm)
  rw [sum_subset_sample U r k hrk f]
  unfold subsetAverage
  calc
    _ = (((U.card - r).choose (k - r) : ℝ) / (U.card.choose k : ℝ)) *
        ∑ t ∈ U.powersetCard r, f t := by ring
    _ = _ := by rw [hcoeff]; ring
theorem subset_sample_average_all (U : Finset α) (r k : ℕ) (hkU : k ≤ U.card)
    (f : Finset α → ℝ) :
    (∑ S ∈ U.powersetCard k, ∑ t ∈ S.powersetCard r, f t) / (U.card.choose k : ℝ) =
      (k.choose r : ℝ) * subsetAverage U r f := by
  by_cases hrk : r ≤ k
  · exact subset_sample_average U r k hrk hkU f
  · have hkr : k < r := Nat.lt_of_not_ge hrk
    have hzero : (∑ S ∈ U.powersetCard k, ∑ t ∈ S.powersetCard r, f t) = 0 := by
      apply Finset.sum_eq_zero
      intro S hS
      have hempty : S.powersetCard r = ∅ := Finset.powersetCard_eq_empty.mpr
        (by simpa [(Finset.mem_powersetCard.mp hS).2] using hkr)
      rw [hempty, Finset.sum_empty]
    rw [hzero, zero_div, Nat.choose_eq_zero_of_lt hkr, Nat.cast_zero, zero_mul]
theorem averaged_hub_test (U : Finset α) (k : ℕ) (hk : 2 ≤ k) (hkU : k ≤ U.card)
    (first pair : Finset α → ℝ)
    (htest : ∀ S ∈ U.powersetCard k,
      (∑ t ∈ S.powersetCard 1, first t) + (∑ t ∈ S.powersetCard 2, pair t) ≤ 1) :
    (k : ℝ) * subsetAverage U 1 first + (k.choose 2 : ℝ) * subsetAverage U 2 pair ≤ 1 := by
  have hsum := Finset.sum_le_sum htest
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_powersetCard,
    nsmul_eq_mul, mul_one] at hsum
  have hc : (0 : ℝ) < U.card.choose k := by exact_mod_cast Nat.choose_pos hkU
  have havg : ((∑ S ∈ U.powersetCard k, ∑ t ∈ S.powersetCard 1, first t) +
      (∑ S ∈ U.powersetCard k, ∑ t ∈ S.powersetCard 2, pair t)) /
      (U.card.choose k : ℝ) ≤ 1 := (div_le_iff₀ hc).mpr (by simpa using hsum)
  rw [add_div, subset_sample_average U 1 k (by omega) hkU first,
    subset_sample_average U 2 k hk hkU pair, Nat.choose_one_right] at havg
  simpa using havg
theorem hub_bin_penalty (h k : ℕ) (hh : 0 < h) (hk : 2 ≤ k)
    (s : Fin h → ℝ) (sees : Fin h → Bool) (p γ : ℝ) (hγ : 0 < γ)
    (hmean : γ ≤ (h : ℝ)⁻¹ * ∑ i, s i)
    (hmissing : ∀ i, sees i = false → s i = 0)
    (htest : ∀ i, sees i = true → (k : ℝ) * s i - (k.choose 2 : ℝ) * p ≤ 1) :
    2 * (γ - 1 / k) / (k - 1) ≤ p := by
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  have hk' : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
  have hk0 : (0 : ℝ) < k := by linarith
  let r : ℝ := 1 / k + (k - 1) * p / 2
  have hr : (k : ℝ) * r = 1 + (k.choose 2 : ℝ) * p := by
    dsimp [r]
    rw [Nat.cast_choose_two]
    field_simp
  have hsees (i : Fin h) (hi : sees i = true) : s i ≤ r := by
    have htesti := htest i hi
    nlinarith
  have hr0 : 0 ≤ r := by
    by_contra hn
    have hrneg : r < 0 := lt_of_not_ge hn
    have hs0 : ∀ i, s i ≤ 0 := by
      intro i
      cases hi : sees i
      · rw [hmissing i hi]
      · exact (hsees i hi).trans hrneg.le
    have hsum : (∑ i, s i) ≤ 0 := Finset.sum_nonpos (fun i _ => hs0 i)
    have havg := mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hh').le hsum
    linarith
  have hsum : (∑ i, s i) ≤ h * r := by
    calc
      (∑ i, s i) ≤ ∑ _ : Fin h, r := by
        apply Finset.sum_le_sum
        intro i _
        cases hi : sees i
        · rw [hmissing i hi]
          exact hr0
        · exact hsees i hi
      _ = h * r := by simp
  have havg := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hh').le
  have hcancel : (h : ℝ)⁻¹ * ((h : ℝ) * r) = r := by
    rw [← mul_assoc, inv_mul_cancel₀ hh'.ne', one_mul]
  rw [hcancel] at havg
  have hgr : γ ≤ r := hmean.trans havg
  apply (div_le_iff₀ (show (0 : ℝ) < k - 1 by linarith)).mpr
  dsimp [r] at hgr
  linarith
end Erdos1017.FiniteArity
end
end
-- Selector
section
noncomputable section
namespace Erdos1017.Selector
open scoped BigOperators
abbrev Selection (m : ℕ) := Fin m → Bool
def bit (b : Bool) : ℝ := if b then 1 else 0
def bernoulliWeight {m : ℕ} (p : Fin m → ℝ) (X : Selection m) : ℝ :=
  ∏ i, if X i then p i else 1 - p i
theorem bernoulli_product_expectation {m : ℕ} (p : Fin m → ℝ)
    (h : Fin m → Bool → ℝ) :
    (∑ X : Selection m, bernoulliWeight p X * ∏ i, h i (X i)) =
      ∏ i, ((1 - p i) * h i false + p i * h i true) := by
  simp only [bernoulliWeight, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) => (if b then p i else 1 - p i) * h i b)]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  apply Finset.prod_congr rfl
  intro i _
  ring
theorem bernoulli_moment {m : ℕ} (p : Fin m → ℝ) (S : Finset (Fin m)) :
    (∑ X : Selection m, bernoulliWeight p X * ∏ i ∈ S, bit (X i)) = ∏ i ∈ S, p i := by
  have h := bernoulli_product_expectation p (fun i b => if i ∈ S then bit b else 1)
  have hfactor : ∀ i : Fin m,
      (1 - p i) * (if i ∈ S then bit false else 1) +
        p i * (if i ∈ S then bit true else 1) = if i ∈ S then p i else 1 := by
    intro i
    by_cases hi : i ∈ S <;> simp [hi, bit]
  simp only [hfactor] at h
  simpa only [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_const_one, mul_one] using h
theorem bernoulli_total {m : ℕ} (p : Fin m → ℝ) :
    ∑ X : Selection m, bernoulliWeight p X = 1 := by
  simpa using bernoulli_moment p ∅
theorem bernoulli_first_moment {m : ℕ} (p : Fin m → ℝ) (i : Fin m) :
    (∑ X : Selection m, bernoulliWeight p X * bit (X i)) = p i := by
  simpa using bernoulli_moment p {i}
theorem bernoulli_pair_moment {m : ℕ} (p : Fin m → ℝ) (i j : Fin m) (hij : i ≠ j) :
    (∑ X : Selection m, bernoulliWeight p X * (bit (X i) * bit (X j))) = p i * p j := by
  simpa [hij] using bernoulli_moment p {i, j}
theorem bernoulliWeight_nonneg {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (X : Selection m) : 0 ≤ bernoulliWeight p X := by
  apply Finset.prod_nonneg
  intro i _
  split_ifs
  · exact (hp i).1
  · exact sub_nonneg.mpr (hp i).2
def selectorWeight {m : ℕ} (p : Fin m → ℝ) (X : Selection m) : ℝ :=
  if X = (fun _ => false) then 0 else bernoulliWeight p X
theorem selector_first_moment {m : ℕ} (p : Fin m → ℝ) (i : Fin m) :
    (∑ X : Selection m, selectorWeight p X * bit (X i)) = p i := by
  rw [← bernoulli_first_moment p i]
  apply Finset.sum_congr rfl
  intro X _
  by_cases hX : X = (fun _ => false)
  · simp [selectorWeight, hX, bit]
  · simp [selectorWeight, hX]
theorem selector_pair_moment {m : ℕ} (p : Fin m → ℝ) (i j : Fin m) (hij : i ≠ j) :
    (∑ X : Selection m, selectorWeight p X * (bit (X i) * bit (X j))) = p i * p j := by
  rw [← bernoulli_pair_moment p i j hij]
  apply Finset.sum_congr rfl
  intro X _
  by_cases hX : X = (fun _ => false)
  · simp [selectorWeight, hX, bit]
  · simp [selectorWeight, hX]
def PrimalFeasible {m : ℕ} (p : Fin m → ℝ) (w : Selection m → ℝ) : Prop :=
  (∀ X, 0 ≤ w X) ∧ w (fun _ => false) = 0 ∧
    (∀ i, ∑ X, w X * bit (X i) = p i) ∧
    ∀ i j, i ≠ j → ∑ X, w X * (bit (X i) * bit (X j)) = p i * p j
def cost {m : ℕ} (w : Selection m → ℝ) : ℝ := ∑ X, w X
theorem bernoulli_selector_feasible {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) : PrimalFeasible p (selectorWeight p) := by
  refine ⟨?_, by simp [selectorWeight], selector_first_moment p, selector_pair_moment p⟩
  intro X
  unfold selectorWeight
  split_ifs
  · exact le_rfl
  · exact bernoulliWeight_nonneg p hp X
theorem bernoulli_selector_cost_le_one {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) : cost (selectorWeight p) ≤ 1 := by
  rw [cost, ← bernoulli_total p]
  apply Finset.sum_le_sum
  intro X _
  unfold selectorWeight
  split_ifs
  · exact bernoulliWeight_nonneg p hp X
  · exact le_rfl
structure Dual (m : ℕ) where
  alpha : Fin m → ℝ
  beta : Fin m → Fin m → ℝ
  beta_symm : ∀ i j, beta i j = beta j i
  beta_diag : ∀ i, beta i i = 0
def objective {m : ℕ} (p : Fin m → ℝ) (D : Dual m) : ℝ :=
  (∑ i, D.alpha i * p i) + (∑ i, ∑ j, D.beta i j * (p i * p j)) / 2
def quadratic {m : ℕ} (D : Dual m) (X : Selection m) : ℝ :=
  objective (fun i => bit (X i)) D
def DualFeasible {m : ℕ} (D : Dual m) : Prop :=
  ∀ X : Selection m, quadratic D X ≤ 1
def DualOptimal {m : ℕ} (p : Fin m → ℝ) (D : Dual m) : Prop :=
  DualFeasible D ∧ ∀ D' : Dual m, DualFeasible D' → objective p D' ≤ objective p D
theorem quadratic_empty {m : ℕ} (D : Dual m) : quadratic D (fun _ => false) = 0 := by
  simp [quadratic, objective, bit]
theorem primal_dual_identity {m : ℕ} (p : Fin m → ℝ) (w : Selection m → ℝ)
    (hw : PrimalFeasible p w) (D : Dual m) :
    (∑ X, w X * quadratic D X) = objective p D := by
  have hfirst : ∀ i, (∑ X, w X * (D.alpha i * bit (X i))) = D.alpha i * p i := by
    intro i
    simp_rw [mul_left_comm (w _) (D.alpha i), ← Finset.mul_sum]
    rw [hw.2.2.1 i]
  have hpair : ∀ i j,
      (∑ X, w X * (D.beta i j * (bit (X i) * bit (X j)))) = D.beta i j * (p i * p j) := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp [D.beta_diag]
    · simp_rw [mul_left_comm (w _) (D.beta i j), ← Finset.mul_sum]
      rw [hw.2.2.2 i j hij]
  unfold quadratic objective
  simp only [mul_add, mul_div, Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  · exact Finset.sum_congr rfl (fun i _ => hfirst i)
  · rw [Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => hpair i j)
theorem weak_duality {m : ℕ} (p : Fin m → ℝ) (w : Selection m → ℝ) (D : Dual m)
    (hw : PrimalFeasible p w) (hD : DualFeasible D) : objective p D ≤ cost w := by
  rw [← primal_dual_identity p w hw D]
  apply Finset.sum_le_sum
  intro X _
  simpa using mul_le_mul_of_nonneg_left (hD X) (hw.1 X)
theorem objective_le_one {m : ℕ} (p : Fin m → ℝ) (D : Dual m)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (hD : DualFeasible D) : objective p D ≤ 1 :=
  (weak_duality p (selectorWeight p) D (bernoulli_selector_feasible p hp) hD).trans
    (bernoulli_selector_cost_le_one p hp)
theorem selectorWeight_pos {m : ℕ} (p : Fin m → ℝ)
    (hp : ∀ i, 0 < p i ∧ p i < 1) (X : Selection m) (hX : X ≠ (fun _ => false)) :
    0 < selectorWeight p X := by
  simp only [selectorWeight, hX, ↓reduceIte]
  apply Finset.prod_pos
  intro i _
  split_ifs
  · exact (hp i).1
  · exact sub_pos.mpr (hp i).2
end Erdos1017.Selector
end
end
-- FiniteArityRounding
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.FiniteArity
open Selector
variable {m : ℕ}
def rounded (a : Fin m → ℝ) (X : Selection m) (i : Fin m) : ℝ := a i + bit (X i)
theorem rounded_first (a p : Fin m → ℝ) (i : Fin m) :
    (∑ X, bernoulliWeight p X * rounded a X i) = a i + p i := by
  simp only [rounded, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    bernoulli_total, one_mul, bernoulli_first_moment]
theorem rounded_second (a p : Fin m → ℝ) (i j : Fin m) :
    (∑ X, bernoulliWeight p X * (rounded a X i * rounded a X j)) =
      (a i + p i) * (a j + p j) + if i = j then p i * (1 - p i) else 0 := by
  by_cases hij : i = j
  · subst j
    have hpoint (X : Selection m) :
        rounded a X i * rounded a X i = a i ^ 2 + (2 * a i + 1) * bit (X i) := by
      unfold rounded
      cases X i <;> simp [bit] <;> ring
    simp_rw [hpoint, mul_add, Finset.sum_add_distrib, ← mul_assoc,
      ← Finset.sum_mul]
    simp only [bernoulli_total, one_mul, ite_true]
    have hmoment := bernoulli_first_moment p i
    have hswap : (∑ X, bernoulliWeight p X * (2 * a i + 1) * bit (X i)) =
        (2 * a i + 1) * p i := by
      rw [← hmoment, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro X _
      ring
    rw [hswap]
    ring
  · have hpoint (X : Selection m) :
        bernoulliWeight p X * (rounded a X i * rounded a X j) =
          bernoulliWeight p X * (a i * a j) +
          a i * (bernoulliWeight p X * bit (X j)) +
          a j * (bernoulliWeight p X * bit (X i)) +
          bernoulliWeight p X * (bit (X i) * bit (X j)) := by
      unfold rounded
      ring
    simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [bernoulli_total, bernoulli_first_moment, bernoulli_first_moment,
      bernoulli_pair_moment p i j hij, ite_eq_right hij]
    ring
theorem rounded_quadratic (a p : Fin m → ℝ) (P : Fin m → Fin m → ℝ) :
    (∑ X, bernoulliWeight p X * (∑ i, ∑ j, P i j * rounded a X i * rounded a X j)) =
      (∑ i, ∑ j, P i j * (a i + p i) * (a j + p j)) +
      ∑ i, P i i * (p i * (1 - p i)) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner (i : Fin m) :
      (∑ X, ∑ j, bernoulliWeight p X * (P i j * rounded a X i * rounded a X j)) =
        (∑ j, P i j * (a i + p i) * (a j + p j)) + P i i * (p i * (1 - p i)) := by
    rw [Finset.sum_comm]
    have heq (j : Fin m) :
        (∑ X, bernoulliWeight p X * (P i j * rounded a X i * rounded a X j)) =
          P i j * ((a i + p i) * (a j + p j) + if i = j then p i * (1 - p i) else 0) := by
      rw [← rounded_second a p i j, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro X _
      ring
    simp_rw [heq, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
    simp [mul_add, add_mul, mul_assoc]
  simp_rw [hinner, Finset.sum_add_distrib]
def roundingProbability (x : Fin m → ℝ) (i : Fin m) : ℝ := x i - (⌊x i⌋₊ : ℝ)
def roundedCount (x : Fin m → ℝ) (X : Selection m) (i : Fin m) : ℕ :=
  ⌊x i⌋₊ + if X i then 1 else 0
theorem roundingProbability_mem (x : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i) (i : Fin m) :
    0 ≤ roundingProbability x i ∧ roundingProbability x i < 1 := by
  constructor
  · exact sub_nonneg.mpr (Nat.floor_le (hx i))
  · exact sub_lt_iff_lt_add.mpr (by simpa [add_comm] using Nat.lt_floor_add_one (x i))
theorem roundedCount_cast (x : Fin m → ℝ) (X : Selection m) (i : Fin m) :
    (roundedCount x X i : ℝ) = rounded (fun j => (⌊x j⌋₊ : ℝ)) X i := by
  unfold roundedCount rounded bit
  cases X i <;> simp
theorem roundedCount_le (x : Fin m → ℝ) (T : ℕ) (hx0 : ∀ i, 0 ≤ x i)
    (hx : ∀ i, x i ≤ T) (X : Selection m)
    (hX : bernoulliWeight (roundingProbability x) X ≠ 0) (i : Fin m) :
    roundedCount x X i ≤ T := by
  have hf : ⌊x i⌋₊ ≤ T := Nat.floor_le_of_le (hx i)
  by_cases h : X i = true
  · have hlt : ⌊x i⌋₊ < T := by
      by_contra hlt
      have heq : ⌊x i⌋₊ = T := Nat.le_antisymm hf (Nat.le_of_not_gt hlt)
      have hxi : x i = T := le_antisymm (hx i) (by simpa [heq] using Nat.floor_le (hx0 i))
      apply hX
      unfold bernoulliWeight
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h, roundingProbability, hxi])
    simpa [roundedCount, h] using Nat.succ_le_of_lt hlt
  · simpa [roundedCount, h] using hf
theorem roundedCount_sum_le (x : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i)
    (X : Selection m) :
    (∑ i, (roundedCount x X i : ℝ)) ≤ (∑ i, x i) + m := by
  calc
    (∑ i, (roundedCount x X i : ℝ)) ≤ ∑ i, (x i + 1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [roundedCount_cast, rounded]
      have hb : bit (X i) ≤ 1 := by cases X i <;> simp [bit]
      exact add_le_add (Nat.floor_le (hx i)) hb
    _ = (∑ i, x i) + m := by simp [Finset.sum_add_distrib]
def countCharge (P : Fin m → Fin m → ℝ) (v : Fin m → ℝ) : ℝ :=
  ((∑ i, P i i * v i) - ∑ i, ∑ j, P i j * v i * v j) / 2
theorem rounded_charge (a p : Fin m → ℝ) (P : Fin m → Fin m → ℝ) :
    (∑ X, bernoulliWeight p X * countCharge P (rounded a X)) =
      countCharge P (fun i => a i + p i) -
        (∑ i, P i i * (p i * (1 - p i))) / 2 := by
  have hlin : (∑ X, bernoulliWeight p X * ∑ i, P i i * rounded a X i) =
      ∑ i, P i i * (a i + p i) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← rounded_first a p i, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro X _
    ring
  unfold countCharge
  simp only [mul_div, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [hlin, rounded_quadratic]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring
theorem quadratic_lower_bound_of_rounding (a p : Fin m → ℝ)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (P : Fin m → Fin m → ℝ)
    (htest : ∀ X, bernoulliWeight p X ≠ 0 → countCharge P (rounded a X) ≤ 1) :
    (∑ i, P i i * (a i + p i)) - (∑ i, P i i * (p i * (1 - p i))) - 2 ≤
      ∑ i, ∑ j, P i j * (a i + p i) * (a j + p j) := by
  have hmean : (∑ X, bernoulliWeight p X * countCharge P (rounded a X)) ≤ 1 := by
    rw [← bernoulli_total p]
    apply Finset.sum_le_sum
    intro X _
    by_cases hX : bernoulliWeight p X = 0
    · simp [hX]
    · exact mul_le_of_le_one_right (bernoulliWeight_nonneg p hp X) (htest X hX)
  rw [rounded_charge] at hmean
  unfold countCharge at hmean
  linarith
theorem coercive_of_bounded_rounding (x : Fin m → ℝ) (hx : ∀ i, 0 ≤ x i)
    (P : Fin m → Fin m → ℝ) (p₀ T : ℝ) (hp₀ : 0 ≤ p₀)
    (hdiag : ∀ i, p₀ ≤ P i i ∧ P i i ≤ 3) (hsum : ∑ i, x i = T)
    (htest : ∀ X, bernoulliWeight (roundingProbability x) X ≠ 0 →
      countCharge P (fun i => (roundedCount x X i : ℝ)) ≤ 1)
    (hsize : 3 * (m : ℝ) / 2 + 4 ≤ T * p₀) :
    T * p₀ / 2 ≤ ∑ i, ∑ j, P i j * x i * x j := by
  let a : Fin m → ℝ := fun i => (⌊x i⌋₊ : ℝ)
  let p := roundingProbability x
  have hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1 := fun i =>
    ⟨(roundingProbability_mem x hx i).1, (roundingProbability_mem x hx i).2.le⟩
  have hmean : ∀ i, a i + p i = x i := by
    intro i
    dsimp [a, p, roundingProbability]
    ring
  have hbound := quadratic_lower_bound_of_rounding a p hp P (by
    intro X hX
    simpa only [roundedCount_cast] using htest X hX)
  simp only [hmean] at hbound
  have hlinear : T * p₀ ≤ ∑ i, P i i * x i := by
    calc
      T * p₀ = ∑ i, p₀ * x i := by rw [← Finset.mul_sum, hsum, mul_comm]
      _ ≤ ∑ i, P i i * x i := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_right (hdiag i).1 (hx i))
  have hvariance : (∑ i, P i i * (p i * (1 - p i))) ≤ 3 * (m : ℝ) / 4 := by
    calc
      (∑ i, P i i * (p i * (1 - p i))) ≤ ∑ _ : Fin m, (3 / 4 : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have hv : p i * (1 - p i) ≤ (1 / 4 : ℝ) := by
          nlinarith [sq_nonneg (p i - 1 / 2)]
        have hd : 0 ≤ P i i := hp₀.trans (hdiag i).1
        have hmul := mul_le_mul_of_nonneg_left hv hd
        nlinarith [(hdiag i).2]
      _ = 3 * (m : ℝ) / 4 := by simp; ring
  linarith
theorem probability_coercive (θ : Fin m → ℝ) (hθ : ∀ i, 0 ≤ θ i)
    (hθsum : ∑ i, θ i = 1) (P : Fin m → Fin m → ℝ) (p₀ T : ℝ)
    (hp₀ : 0 ≤ p₀) (hT : 0 < T) (hdiag : ∀ i, p₀ ≤ P i i ∧ P i i ≤ 3)
    (htest : ∀ X, bernoulliWeight (roundingProbability (fun i => T * θ i)) X ≠ 0 →
      countCharge P (fun i => (roundedCount (fun i => T * θ i) X i : ℝ)) ≤ 1)
    (hsize : 3 * (m : ℝ) / 2 + 4 ≤ T * p₀) :
    p₀ / (2 * T) ≤ ∑ i, ∑ j, P i j * θ i * θ j := by
  have h := coercive_of_bounded_rounding (fun i => T * θ i)
    (fun i => mul_nonneg hT.le (hθ i)) P p₀ T hp₀ hdiag
    (by rw [← Finset.mul_sum, hθsum, mul_one]) htest hsize
  have heq : (∑ i, ∑ j, P i j * (T * θ i) * (T * θ j)) =
      T ^ 2 * (∑ i, ∑ j, P i j * θ i * θ j) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq] at h
  apply (div_le_iff₀ (mul_pos (by norm_num) hT)).mpr
  nlinarith
theorem probability_coercive_of_count_tests (θ : Fin m → ℝ) (hθ : ∀ i, 0 ≤ θ i)
    (hθsum : ∑ i, θ i = 1) (P : Fin m → Fin m → ℝ) (p₀ : ℝ) (T : ℕ)
    (hp₀ : 0 ≤ p₀) (hT : 0 < T) (hdiag : ∀ i, p₀ ≤ P i i ∧ P i i ≤ 3)
    (htest : ∀ n : Fin m → ℕ, (∀ i, n i ≤ T) → (∑ i, n i) ≤ T + m →
      countCharge P (fun i => (n i : ℝ)) ≤ 1)
    (hsize : 3 * (m : ℝ) / 2 + 4 ≤ T * p₀) :
    p₀ / (2 * T) ≤ ∑ i, ∑ j, P i j * θ i * θ j := by
  have hx : ∀ i, 0 ≤ (T : ℝ) * θ i := fun i => mul_nonneg (Nat.cast_nonneg T) (hθ i)
  apply probability_coercive θ hθ hθsum P p₀ T hp₀ (by exact_mod_cast hT) hdiag _ hsize
  intro X hX
  apply htest
  · apply roundedCount_le _ T hx _ X hX
    intro i
    have hi : θ i ≤ 1 := by
      rw [← hθsum]
      exact Finset.single_le_sum (fun j _ => hθ j) (Finset.mem_univ i)
    simpa using mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg T)
  · have htotal := roundedCount_sum_le (fun i => (T : ℝ) * θ i) hx X
    rw [← Finset.mul_sum, hθsum, mul_one] at htotal
    exact_mod_cast htotal
theorem countCharge_le_of_coercive (P : Fin m → Fin m → ℝ) (δ : ℝ)
    (hdiag : ∀ i, P i i ≤ 3)
    (hcoercive : ∀ θ : Fin m → ℝ, (∀ i, 0 ≤ θ i) → (∑ i, θ i) = 1 →
      δ ≤ ∑ i, ∑ j, P i j * θ i * θ j)
    (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) (n : ℝ) (hsum : ∑ i, v i = n)
    (hn : 0 < n) : countCharge P v ≤ 3 * n / 2 - δ * n ^ 2 / 2 := by
  let θ : Fin m → ℝ := fun i => v i / n
  have hθsum : ∑ i, θ i = 1 := by
    dsimp [θ]
    rw [← Finset.sum_div, hsum, div_self hn.ne']
  have hq := hcoercive θ (fun i => div_nonneg (hv i) hn.le) hθsum
  have heq : n ^ 2 * (∑ i, ∑ j, P i j * θ i * θ j) =
      ∑ i, ∑ j, P i j * v i * v j := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [θ]
    field_simp
  have hl : (∑ i, P i i * v i) ≤ 3 * n := by
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hdiag i) (hv i))
  have hq' := mul_le_mul_of_nonneg_left hq (sq_nonneg n)
  rw [heq] at hq'
  unfold countCharge
  nlinarith
theorem omitted_charge_negative (L δ n y : ℝ) (hL : 0 ≤ L) (hn : 2 < n)
    (hcutoff : 4 * (L + 4) ≤ δ * n)
    (hy : y ≤ 1 + (L + 3 / 2) * n - δ * n ^ 2 / 2) : y < 0 := by
  have hn0 : 0 ≤ n := by linarith
  have hquad := mul_le_mul_of_nonneg_right hcutoff hn0
  have hLn : 0 ≤ L * n := mul_nonneg hL hn0
  nlinarith
end Erdos1017.FiniteArity
end
end
-- FiniteProductSampling
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.FiniteArity
variable {m : ℕ} {Ω : Type*} [Fintype Ω]
def productWeight (q : Fin m → Ω → ℝ) (v : Fin m → Ω) : ℝ := ∏ i, q i (v i)
theorem product_expectation (q h : Fin m → Ω → ℝ) :
    (∑ v, productWeight q v * ∏ i, h i (v i)) = ∏ i, ∑ x, q i x * h i x := by
  simp only [productWeight, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => q i x * h i x)).symm
theorem product_moment (q h : Fin m → Ω → ℝ) (hq : ∀ i, ∑ x, q i x = 1)
    (S : Finset (Fin m)) :
    (∑ v, productWeight q v * ∏ i ∈ S, h i (v i)) = ∏ i ∈ S, ∑ x, q i x * h i x := by
  have hm := product_expectation q (fun i x => if i ∈ S then h i x else 1)
  have hfactor (i : Fin m) :
      (∑ x, q i x * (if i ∈ S then h i x else 1)) =
        if i ∈ S then ∑ x, q i x * h i x else 1 := by
    by_cases hi : i ∈ S <;> simp [hi, hq]
  simp only [hfactor] at hm
  simpa only [Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_const_one, mul_one] using hm
theorem productWeight_total (q : Fin m → Ω → ℝ) (hq : ∀ i, ∑ x, q i x = 1) :
    ∑ v, productWeight q v = 1 := by
  simpa using product_moment q (fun _ _ => 1) hq ∅
theorem product_first (q : Fin m → Ω → ℝ) (hq : ∀ i, ∑ x, q i x = 1)
    (f : Ω → ℝ) (i : Fin m) :
    (∑ v, productWeight q v * f (v i)) = ∑ x, q i x * f x := by
  simpa using product_moment q (fun _ x => f x) hq {i}
theorem product_pair (q : Fin m → Ω → ℝ) (hq : ∀ i, ∑ x, q i x = 1)
    (f g : Ω → ℝ) (i j : Fin m) (hij : i ≠ j) :
    (∑ v, productWeight q v * (f (v i) * g (v j))) =
      (∑ x, q i x * f x) * (∑ x, q j x * g x) := by
  simpa [hij, hij.symm] using
    product_moment q (fun t x => if t = i then f x else g x) hq {i, j}
variable {α : Type*} [Fintype α] [DecidableEq α]
def subsetWeight (U : Finset α) (k : ℕ) (S : Finset α) : ℝ :=
  if S ∈ U.powersetCard k then (U.card.choose k : ℝ)⁻¹ else 0
theorem subset_expectation (U : Finset α) (k : ℕ) (f : Finset α → ℝ) :
    (∑ S, subsetWeight U k S * f S) =
      (∑ S ∈ U.powersetCard k, f S) / (U.card.choose k : ℝ) := by
  simp only [subsetWeight, ite_mul, zero_mul, ← Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun S : Finset α => S ∈ U.powersetCard k) = U.powersetCard k := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hfilter, ← Finset.mul_sum, div_eq_inv_mul]
theorem subsetWeight_total (U : Finset α) (k : ℕ) (hk : k ≤ U.card) :
    ∑ S, subsetWeight U k S = 1 := by
  have h := subset_expectation U k (fun _ => 1)
  have hc : (U.card.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  simpa [Finset.card_powersetCard, hc] using h
def subsetBit (S : Finset α) (a : α) : ℝ := if a ∈ S then 1 else 0
omit [Fintype α] in
private theorem singleton_indicator_sum (S : Finset α) (a : α) :
    (∑ t ∈ S.powersetCard 1, if t = {a} then (1 : ℝ) else 0) = subsetBit S a := by
  simp [subsetBit, Finset.singleton_subset_iff]
theorem subset_first_moment (U : Finset α) (k : ℕ) (hk : k ≤ U.card) (a : α) :
    (∑ S, subsetWeight U k S * subsetBit S a) =
      (k : ℝ) / U.card * subsetBit U a := by
  rw [subset_expectation]
  by_cases hk0 : k = 0
  · subst k
    simp [subsetBit]
  · have h1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hm := subset_sample_average U 1 k h1 hk (fun t => if t = {a} then (1 : ℝ) else 0)
    simp only [singleton_indicator_sum, Nat.choose_one_right] at hm
    rw [hm]
    unfold subsetAverage
    rw [singleton_indicator_sum, Nat.choose_one_right]
    ring
omit [Fintype α] in
private theorem pair_indicator_sum (S : Finset α) (a b : α) (hab : a ≠ b) :
    (∑ t ∈ S.powersetCard 2, if t = {a, b} then (1 : ℝ) else 0) =
      subsetBit S a * subsetBit S b := by
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp [subsetBit, ha, hb, hab, Finset.insert_subset_iff, Finset.singleton_subset_iff]
theorem subset_pair_moment (U : Finset α) (k : ℕ) (hk : k ≤ U.card)
    (a b : α) (hab : a ≠ b) :
    (∑ S, subsetWeight U k S * (subsetBit S a * subsetBit S b)) =
      ((k.choose 2 : ℝ) / U.card.choose 2) * (subsetBit U a * subsetBit U b) := by
  rw [subset_expectation]
  have hm := subset_sample_average_all U 2 k hk
    (fun t => if t = {a, b} then (1 : ℝ) else 0)
  simp only [pair_indicator_sum _ _ _ hab] at hm
  rw [hm]
  unfold subsetAverage
  rw [pair_indicator_sum _ _ _ hab]
  ring
theorem subset_within_moment (U : Finset α) (k : ℕ) (hk : k ≤ U.card)
    (f : Finset α → ℝ) :
    (∑ S, subsetWeight U k S * ∑ t ∈ S.powersetCard 2, f t) =
      (k.choose 2 : ℝ) * subsetAverage U 2 f := by
  rw [subset_expectation]
  exact subset_sample_average_all U 2 k hk f
def crossSum (S T : Finset α) (y : α → α → ℝ) : ℝ := ∑ a ∈ S, ∑ b ∈ T, y a b
def crossAverage (S T : Finset α) (y : α → α → ℝ) : ℝ :=
  crossSum S T y / ((S.card : ℝ) * T.card)
theorem crossSum_bit (S T : Finset α) (y : α → α → ℝ) :
    crossSum S T y = ∑ a, ∑ b, y a b * subsetBit S a * subsetBit T b := by
  simp [crossSum, subsetBit, mul_ite, Finset.sum_ite_mem]
theorem subset_cross_moment (U : Fin m → Finset α) (n : Fin m → ℕ)
    (hn : ∀ i, n i ≤ (U i).card) (y : α → α → ℝ) (i j : Fin m) (hij : i ≠ j) :
    (∑ v, productWeight (fun t => subsetWeight (U t) (n t)) v * crossSum (v i) (v j) y) =
      ((n i : ℝ) / (U i).card) * ((n j : ℝ) / (U j).card) * crossSum (U i) (U j) y := by
  simp only [crossSum_bit, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  have hp := product_pair (fun t => subsetWeight (U t) (n t))
    (fun t => subsetWeight_total (U t) (n t) (hn t))
    (fun S => subsetBit S a) (fun S => subsetBit S b) i j hij
  rw [subset_first_moment _ _ (hn i), subset_first_moment _ _ (hn j)] at hp
  calc
    _ = y a b * (∑ v, productWeight (fun t => subsetWeight (U t) (n t)) v *
        (subsetBit (v i) a * subsetBit (v j) b)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      ring
    _ = _ := by rw [hp]; ring
theorem subset_cross_expectation (U : Fin m → Finset α) (n : Fin m → ℕ)
    (hn : ∀ i, n i ≤ (U i).card) (y : α → α → ℝ) (i j : Fin m) (hij : i ≠ j) :
    (∑ v, productWeight (fun t => subsetWeight (U t) (n t)) v * crossSum (v i) (v j) y) =
      (n i : ℝ) * n j * crossAverage (U i) (U j) y := by
  rw [subset_cross_moment U n hn y i j hij]
  unfold crossAverage
  ring
def binMatrix (a : Fin m → ℝ) (b : Fin m → Fin m → ℝ) (i j : Fin m) : ℝ :=
  if i = j then -a i else -b i j
theorem countCharge_binMatrix (a : Fin m → ℝ) (b : Fin m → Fin m → ℝ)
    (n : Fin m → ℕ) :
    countCharge (binMatrix a b) (fun i => (n i : ℝ)) =
      (∑ i, (n i).choose 2 * a i) +
      (∑ i, ∑ j, if i = j then 0 else (n i : ℝ) * n j * b i j) / 2 := by
  have hlinear : (∑ i, binMatrix a b i i * (n i : ℝ)) = -∑ i, a i * n i := by
    simp [binMatrix, Finset.sum_neg_distrib]
  have hpoint (i j : Fin m) : binMatrix a b i j * (n i : ℝ) * n j =
      (if i = j then -(a i * (n i : ℝ) ^ 2) else 0) -
      (if i = j then 0 else (n i : ℝ) * n j * b i j) := by
    by_cases hij : i = j
    · subst j
      simp [binMatrix]
      ring
    · simp [binMatrix, hij]
      ring
  have hquadratic : (∑ i, ∑ j, binMatrix a b i j * (n i : ℝ) * n j) =
      -(∑ i, a i * (n i : ℝ) ^ 2) -
        (∑ i, ∑ j, if i = j then 0 else (n i : ℝ) * n j * b i j) := by
    simp_rw [hpoint, Finset.sum_sub_distrib]
    simp [Finset.sum_neg_distrib]
  unfold countCharge
  rw [hlinear, hquadratic]
  have hwithin : (∑ i, (n i).choose 2 * a i) =
      ((∑ i, a i * (n i : ℝ) ^ 2) - ∑ i, a i * n i) / 2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_choose_two]
    ring
  rw [hwithin]
  ring
def binCharge (within : Fin m → Finset α → ℝ)
    (cross : Fin m → Fin m → α → α → ℝ) (v : Fin m → Finset α) : ℝ :=
  (∑ i, ∑ t ∈ (v i).powersetCard 2, within i t) +
    (∑ i, ∑ j, if i = j then 0 else crossSum (v i) (v j) (cross i j)) / 2
theorem binCharge_expectation (U : Fin m → Finset α) (n : Fin m → ℕ)
    (hn : ∀ i, n i ≤ (U i).card) (within : Fin m → Finset α → ℝ)
    (cross : Fin m → Fin m → α → α → ℝ) :
    (∑ v, productWeight (fun t => subsetWeight (U t) (n t)) v * binCharge within cross v) =
      countCharge (binMatrix (fun i => subsetAverage (U i) 2 (within i))
        (fun i j => crossAverage (U i) (U j) (cross i j))) (fun i => (n i : ℝ)) := by
  have htotal : ∀ i, ∑ S, subsetWeight (U i) (n i) S = 1 :=
    fun i => subsetWeight_total (U i) (n i) (hn i)
  have hwithin :
      (∑ v, productWeight (fun t => subsetWeight (U t) (n t)) v *
        ∑ i, ∑ t ∈ (v i).powersetCard 2, within i t) =
      ∑ i, (n i).choose 2 * subsetAverage (U i) 2 (within i) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [← Finset.mul_sum]
    rw [product_first _ htotal (fun S => ∑ t ∈ S.powersetCard 2, within i t) i]
    exact subset_within_moment (U i) (n i) (hn i) (within i)
  have hcross :
      (∑ v, productWeight (fun t => subsetWeight (U t) (n t)) v *
        ∑ i, ∑ j, if i = j then 0 else crossSum (v i) (v j) (cross i j)) =
      ∑ i, ∑ j, if i = j then 0 else
        (n i : ℝ) * n j * crossAverage (U i) (U j) (cross i j) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ite_false]
      exact subset_cross_expectation U n hn (cross i j) i j hij
  unfold binCharge
  simp only [mul_add, mul_div, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [hwithin, hcross, countCharge_binMatrix]
theorem countCharge_le_of_bin_tests (U : Fin m → Finset α) (n : Fin m → ℕ)
    (hn : ∀ i, n i ≤ (U i).card) (within : Fin m → Finset α → ℝ)
    (cross : Fin m → Fin m → α → α → ℝ)
    (htest : ∀ v : Fin m → Finset α, (∀ i, v i ∈ (U i).powersetCard (n i)) →
      binCharge within cross v ≤ 1) :
    countCharge (binMatrix (fun i => subsetAverage (U i) 2 (within i))
      (fun i j => crossAverage (U i) (U j) (cross i j))) (fun i => (n i : ℝ)) ≤ 1 := by
  rw [← binCharge_expectation U n hn within cross,
    ← productWeight_total _ (fun i => subsetWeight_total (U i) (n i) (hn i))]
  apply Finset.sum_le_sum
  intro v _
  have hnonneg : 0 ≤ productWeight (fun t => subsetWeight (U t) (n t)) v := by
    apply Finset.prod_nonneg
    intro i _
    dsimp only [subsetWeight]
    split_ifs <;> positivity
  by_cases hz : productWeight (fun t => subsetWeight (U t) (n t)) v = 0
  · simp [hz]
  · apply mul_le_of_le_one_right hnonneg
    apply htest
    intro i
    by_contra hi
    apply hz
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [subsetWeight, hi])
theorem binMatrix_coercive (U : Fin m → Finset α) (T : ℕ) (hT : 0 < T)
    (hcapacity : ∀ i, T ≤ (U i).card) (within : Fin m → Finset α → ℝ)
    (cross : Fin m → Fin m → α → α → ℝ) (p₀ : ℝ) (hp₀ : 0 ≤ p₀)
    (hdiag : ∀ i, p₀ ≤ -subsetAverage (U i) 2 (within i) ∧
      -subsetAverage (U i) 2 (within i) ≤ 3)
    (htest : ∀ v : Fin m → Finset α, (∀ i, v i ⊆ U i) →
      (∀ i, (v i).card ≤ T) → (∑ i, (v i).card) ≤ T + m → binCharge within cross v ≤ 1)
    (hsize : 3 * (m : ℝ) / 2 + 4 ≤ T * p₀)
    (θ : Fin m → ℝ) (hθ : ∀ i, 0 ≤ θ i) (hθsum : ∑ i, θ i = 1) :
    p₀ / (2 * T) ≤ ∑ i, ∑ j,
      binMatrix (fun i => subsetAverage (U i) 2 (within i))
        (fun i j => crossAverage (U i) (U j) (cross i j)) i j * θ i * θ j := by
  apply probability_coercive_of_count_tests θ hθ hθsum _ p₀ T hp₀ hT
    (fun i => by simpa [binMatrix] using hdiag i) _ hsize
  intro n hn hsum
  apply countCharge_le_of_bin_tests U n (fun i => (hn i).trans (hcapacity i)) within cross
  intro v hv
  apply htest v (fun i => (Finset.mem_powersetCard.mp (hv i)).1)
  · intro i
    rw [(Finset.mem_powersetCard.mp (hv i)).2]
    exact hn i
  · simpa only [(fun i => (Finset.mem_powersetCard.mp (hv i)).2)] using hsum
omit [Fintype α] in
private theorem productWeight_full (U v : Fin m → Finset α) :
    productWeight (fun i => subsetWeight (U i) (U i).card) v = if v = U then 1 else 0 := by
  by_cases hv : v = U
  · subst v
    simp [productWeight, subsetWeight]
  · rw [ite_eq_right hv]
    have hi : ∃ i, v i ≠ U i := by
      by_contra h
      push Not at h
      exact hv (funext h)
    obtain ⟨i, hi⟩ := hi
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [subsetWeight, hi])
theorem binCharge_full_eq (U : Fin m → Finset α) (within : Fin m → Finset α → ℝ)
    (cross : Fin m → Fin m → α → α → ℝ) :
    binCharge within cross U =
      countCharge (binMatrix (fun i => subsetAverage (U i) 2 (within i))
        (fun i j => crossAverage (U i) (U j) (cross i j)))
        (fun i => ((U i).card : ℝ)) := by
  have h := binCharge_expectation U (fun i => (U i).card) (fun _ => le_rfl) within cross
  simpa [productWeight_full, ite_mul] using h
theorem binCharge_bound_of_small_tests (U : Fin m → Finset α) (T : ℕ) (hT : 0 < T)
    (hcapacity : ∀ i, T ≤ (U i).card) (within : Fin m → Finset α → ℝ)
    (cross : Fin m → Fin m → α → α → ℝ) (p₀ : ℝ) (hp₀ : 0 ≤ p₀)
    (hdiag : ∀ i, p₀ ≤ -subsetAverage (U i) 2 (within i) ∧
      -subsetAverage (U i) 2 (within i) ≤ 3)
    (htest : ∀ v : Fin m → Finset α, (∀ i, v i ⊆ U i) →
      (∀ i, (v i).card ≤ T) → (∑ i, (v i).card) ≤ T + m → binCharge within cross v ≤ 1)
    (hsize : 3 * (m : ℝ) / 2 + 4 ≤ T * p₀)
    (n : ℝ) (hsum : ∑ i, ((U i).card : ℝ) = n) (hn : 0 < n) :
    binCharge within cross U ≤ 3 * n / 2 - (p₀ / (2 * T)) * n ^ 2 / 2 := by
  rw [binCharge_full_eq]
  apply countCharge_le_of_coercive _ (p₀ / (2 * T))
    (fun i => by simpa [binMatrix] using (hdiag i).2) _
    (fun i => ((U i).card : ℝ)) (fun i => Nat.cast_nonneg _) n hsum hn
  intro θ hθ hθsum
  exact binMatrix_coercive U T hT hcapacity within cross p₀ hp₀ hdiag htest hsize θ hθ hθsum
end Erdos1017.FiniteArity
end
end
-- FiniteChargePartition
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.FiniteArity
variable {α : Type*} [Fintype α] [DecidableEq α]
def pairCharge (U : Finset α) (y : α → α → ℝ) : ℝ := crossSum U U y / 2
theorem subset_pairCharge_moment (U : Finset α) (k : ℕ) (hk : k ≤ U.card)
    (y : α → α → ℝ) (hy : ∀ a, y a a = 0) :
    (∑ S, subsetWeight U k S * pairCharge S y) =
      ((k.choose 2 : ℝ) / U.card.choose 2) * pairCharge U y := by
  unfold pairCharge
  simp only [mul_div, ← Finset.sum_div]
  congr 1
  simp only [crossSum_bit, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : a = b
  · subst b
    simp [hy]
  · have hm := subset_pair_moment U k hk a b hab
    calc
      _ = y a b * (∑ S, subsetWeight U k S * (subsetBit S a * subsetBit S b)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        ring
      _ = _ := by rw [hm]; ring
theorem subset_average_pairCharge (U : Finset α) (hU : 2 ≤ U.card)
    (y : α → α → ℝ) (hy : ∀ a, y a a = 0) :
    subsetAverage U 2 (fun S => pairCharge S y) = pairCharge U y / U.card.choose 2 := by
  have hm := subset_pairCharge_moment U 2 hU y hy
  rw [subset_expectation] at hm
  simpa [subsetAverage, div_eq_inv_mul] using hm
theorem pairCharge_eq_sum_pairs (U : Finset α) (y : α → α → ℝ) (hy : ∀ a, y a a = 0) :
    pairCharge U y = ∑ t ∈ U.powersetCard 2, pairCharge t y := by
  by_cases hU : 2 ≤ U.card
  · have hm := subset_average_pairCharge U hU y hy
    have hc : (U.card.choose 2 : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hU).ne'
    unfold subsetAverage at hm
    field_simp at hm
    exact hm.symm
  · have hcard : U.card ≤ 1 := by omega
    have hempty : U.powersetCard 2 = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
    rw [hempty, Finset.sum_empty]
    unfold pairCharge crossSum
    have hzero : (∑ a ∈ U, ∑ b ∈ U, y a b) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      apply Finset.sum_eq_zero
      intro b hb
      rw [(Finset.card_le_one.mp hcard) a ha b hb, hy]
    rw [hzero, zero_div]
theorem binCharge_eq_union {m : ℕ} (U : Fin m → Finset α)
    (hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) U)
    (y : α → α → ℝ) (hy : ∀ a, y a a = 0) :
    binCharge (fun _ S => pairCharge S y) (fun _ _ => y) U =
      pairCharge (Finset.univ.biUnion U) y := by
  have hfull : crossSum (Finset.univ.biUnion U) (Finset.univ.biUnion U) y =
      ∑ i, ∑ j, crossSum (U i) (U j) y := by
    unfold crossSum
    rw [Finset.sum_biUnion hdisj]
    apply Finset.sum_congr rfl
    intro i _
    simp_rw [Finset.sum_biUnion hdisj]
    rw [Finset.sum_comm]
  have hsplit : (∑ i, ∑ j, crossSum (U i) (U j) y) =
      (∑ i, crossSum (U i) (U i) y) +
      ∑ i, ∑ j, if i = j then 0 else crossSum (U i) (U j) y := by
    have hpoint (i j : Fin m) : crossSum (U i) (U j) y =
        (if i = j then crossSum (U i) (U i) y else 0) +
        (if i = j then 0 else crossSum (U i) (U j) y) := by
      by_cases hij : i = j <;> simp [hij]
    calc
      _ = ∑ i, ∑ j, ((if i = j then crossSum (U i) (U i) y else 0) +
          (if i = j then 0 else crossSum (U i) (U j) y)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact hpoint i j
      _ = _ := by simp [Finset.sum_add_distrib]
  unfold binCharge
  simp_rw [← pairCharge_eq_sum_pairs _ y hy]
  simp only [pairCharge, ← Finset.sum_div]
  rw [hfull, hsplit, add_div]
omit [Fintype α] in
theorem pairCharge_union (S T : Finset α) (hdisj : Disjoint S T) (y : α → α → ℝ) :
    pairCharge (S ∪ T) y = pairCharge S y + pairCharge T y +
      (crossSum S T y + crossSum T S y) / 2 := by
  unfold pairCharge crossSum
  simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
  ring
omit [Fintype α] [DecidableEq α] in
theorem crossSum_le_card (S T : Finset α) (y : α → α → ℝ)
    (hy : ∀ a ∈ S, ∀ b ∈ T, y a b ≤ 1) :
    crossSum S T y ≤ (S.card : ℝ) * T.card := by
  unfold crossSum
  calc
    (∑ a ∈ S, ∑ b ∈ T, y a b) ≤ ∑ _ ∈ S, ∑ _ ∈ T, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      exact Finset.sum_le_sum (fun b hb => hy a ha b hb)
    _ = (S.card : ℝ) * T.card := by simp
omit [Fintype α] in
theorem discarded_charge_bound (D R : Finset α) (hdisj : Disjoint D R)
    (y : α → α → ℝ) (hy : ∀ a b, y a b ≤ 1) (L n δ : ℝ)
    (hD : (D.card : ℝ) ≤ L) (hR : (R.card : ℝ) = n)
    (hsmall : pairCharge D y ≤ 1)
    (hretained : pairCharge R y ≤ 3 * n / 2 - δ * n ^ 2 / 2) :
    pairCharge (D ∪ R) y ≤ 1 + (L + 3 / 2) * n - δ * n ^ 2 / 2 := by
  have hcross := crossSum_le_card D R y (fun a _ b _ => hy a b)
  have hcross' := crossSum_le_card R D y (fun a _ b _ => hy a b)
  have hn : 0 ≤ n := hR ▸ Nat.cast_nonneg R.card
  have hsize := mul_le_mul_of_nonneg_right hD hn
  rw [hR] at hcross hcross'
  rw [pairCharge_union D R hdisj]
  nlinarith
omit [Fintype α] in
theorem pairCharge_pair (a b : α) (hab : a ≠ b) (y : α → α → ℝ)
    (hy : ∀ x, y x x = 0) : pairCharge {a, b} y = (y a b + y b a) / 2 := by
  simp [pairCharge, crossSum, hab, hy]
omit [Fintype α] in
theorem subsetAverage_pairCharge_lower (U : Finset α) (hU : 2 ≤ U.card)
    (y : α → α → ℝ) (hy : ∀ a, y a a = 0) (c : ℝ)
    (hlower : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → c ≤ y a b) :
    c ≤ subsetAverage U 2 (fun S => pairCharge S y) := by
  have hc : (0 : ℝ) < U.card.choose 2 := by exact_mod_cast Nat.choose_pos hU
  unfold subsetAverage
  apply (le_div_iff₀ hc).mpr
  calc
    c * (U.card.choose 2 : ℝ) = ∑ _ ∈ U.powersetCard 2, c := by simp [mul_comm]
    _ ≤ ∑ S ∈ U.powersetCard 2, pairCharge S y := by
      apply Finset.sum_le_sum
      intro S hS
      obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
      subst S
      have ha : a ∈ U := (Finset.mem_powersetCard.mp hS).1 (by simp)
      have hb : b ∈ U := (Finset.mem_powersetCard.mp hS).1 (by simp)
      rw [pairCharge_pair a b hab y hy]
      have h1 := hlower a ha b hb hab
      have h2 := hlower b hb a ha hab.symm
      linarith
omit [Fintype α] [DecidableEq α] in
theorem subsetAverage_singleton_sum (U : Finset α) (f : α → ℝ) :
    subsetAverage U 1 (fun S => ∑ a ∈ S, f a) = (∑ a ∈ U, f a) / U.card := by
  simp [subsetAverage, Finset.powersetCard_one]
omit [Fintype α] [DecidableEq α] in
theorem pairCharge_map {β : Type*} [DecidableEq β] (U : Finset α) (e : α ↪ β)
    (y : β → β → ℝ) :
    pairCharge (U.map e) y = pairCharge U (fun a b => y (e a) (e b)) := by
  simp [pairCharge, crossSum, Finset.sum_map]
end Erdos1017.FiniteArity
end
end
-- FiniteSignatureBins
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.FiniteArity
variable {α σ : Type*} [Fintype σ] [DecidableEq σ]
def signatureBin (U : Finset α) (signature : α → σ) (s : σ) : Finset α :=
  U.filter (fun a => signature a = s)
def discarded (U : Finset α) (signature : α → σ) (B : ℕ) : Finset α :=
  U.filter (fun a => (signatureBin U signature (signature a)).card < B)
omit [Fintype σ] in
theorem signatureBin_disjoint (U : Finset α) (signature : α → σ) {s t : σ} (hst : s ≠ t) :
    Disjoint (signatureBin U signature s) (signatureBin U signature t) := by
  apply Finset.disjoint_left.mpr
  intro a ha ht
  exact hst ((Finset.mem_filter.mp ha).2.symm.trans (Finset.mem_filter.mp ht).2)
theorem discarded_card_le (U : Finset α) (signature : α → σ) (B : ℕ) :
    (discarded U signature B).card ≤ Fintype.card σ * (B - 1) := by
  have hcard := Finset.card_eq_sum_card_fiberwise
    (s := discarded U signature B) (t := Finset.univ) (f := signature)
    (fun a _ => Finset.mem_univ (signature a))
  rw [hcard]
  calc
    _ ≤ ∑ _ : σ, (B - 1) := by
      apply Finset.sum_le_sum
      intro s _
      by_cases hs : (signatureBin U signature s).card < B
      · have hsub : (discarded U signature B).filter (fun a => signature a = s) ⊆
            signatureBin U signature s := by
          intro a ha
          rcases Finset.mem_filter.mp ha with ⟨ha, has⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, has⟩
        have hh := Finset.card_le_card hsub
        omega
      · have he : (discarded U signature B).filter (fun a => signature a = s) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro a ha
          rcases Finset.mem_filter.mp ha with ⟨ha, has⟩
          have hsmall := (Finset.mem_filter.mp ha).2
          rw [has] at hsmall
          exact hs hsmall
        rw [he, Finset.card_empty]
        exact Nat.zero_le _
    _ = Fintype.card σ * (B - 1) := by simp
def RetainedIndex (U : Finset α) (signature : α → σ) (B : ℕ) :=
  {s : σ // B ≤ (signatureBin U signature s).card}
instance (U : Finset α) (signature : α → σ) (B : ℕ) : Fintype (RetainedIndex U signature B) :=
  inferInstanceAs (Fintype {s : σ // B ≤ (signatureBin U signature s).card})
def retainedBins (U : Finset α) (signature : α → σ) (B : ℕ)
    (i : Fin (Fintype.card (RetainedIndex U signature B))) : Finset α :=
  signatureBin U signature ((Fintype.equivFin (RetainedIndex U signature B)).symm i).val
theorem retainedBins_capacity (U : Finset α) (signature : α → σ) (B : ℕ)
    (i : Fin (Fintype.card (RetainedIndex U signature B))) :
    B ≤ (retainedBins U signature B i).card :=
  ((Fintype.equivFin (RetainedIndex U signature B)).symm i).property
theorem retainedIndex_card_le (U : Finset α) (signature : α → σ) (B : ℕ) :
    Fintype.card (RetainedIndex U signature B) ≤ Fintype.card σ :=
  Fintype.card_subtype_le _
theorem retainedBins_disjoint (U : Finset α) (signature : α → σ) (B : ℕ) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (Fintype.card (RetainedIndex U signature B)))))
      (retainedBins U signature B) := by
  intro i _ j _ hij
  apply signatureBin_disjoint
  intro hv
  have heq := Subtype.ext hv
  exact hij ((Fintype.equivFin (RetainedIndex U signature B)).symm.injective heq)
variable [DecidableEq α]
theorem retainedBins_union (U : Finset α) (signature : α → σ) (B : ℕ) :
    Finset.univ.biUnion (retainedBins U signature B) = U \ discarded U signature B := by
  ext a
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
  constructor
  · rintro ⟨i, hi⟩
    have hh := Finset.mem_filter.mp hi
    refine ⟨hh.1, ?_⟩
    intro hd
    have hsmall := (Finset.mem_filter.mp hd).2
    rw [hh.2] at hsmall
    exact (Nat.not_lt_of_ge (retainedBins_capacity U signature B i)) hsmall
  · rintro ⟨ha, hd⟩
    have hlarge : B ≤ (signatureBin U signature (signature a)).card := by
      apply Nat.le_of_not_gt
      intro hsmall
      exact hd (Finset.mem_filter.mpr ⟨ha, hsmall⟩)
    let s : RetainedIndex U signature B := ⟨signature a, hlarge⟩
    refine ⟨Fintype.equivFin (RetainedIndex U signature B) s, ?_⟩
    change a ∈ signatureBin U signature
      ((Fintype.equivFin (RetainedIndex U signature B)).symm
        (Fintype.equivFin (RetainedIndex U signature B) s)).val
    rw [Equiv.symm_apply_apply]
    exact Finset.mem_filter.mpr ⟨ha, rfl⟩
theorem discarded_retained_disjoint (U : Finset α) (signature : α → σ) (B : ℕ) :
    Disjoint (discarded U signature B) (Finset.univ.biUnion (retainedBins U signature B)) := by
  rw [retainedBins_union]
  exact Finset.disjoint_left.mpr (fun a ha hb => (Finset.mem_sdiff.mp hb).2 ha)
theorem discarded_union_retained (U : Finset α) (signature : α → σ) (B : ℕ) :
    discarded U signature B ∪ Finset.univ.biUnion (retainedBins U signature B) = U := by
  rw [retainedBins_union]
  exact Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
end Erdos1017.FiniteArity
end
end
-- FiniteHubCertificate
section
noncomputable section
open scoped BigOperators
namespace Erdos1017.FiniteArity
variable {α : Type*} [Fintype α] [DecidableEq α]
theorem actual_bin_penalty (W : Finset α) (h k : ℕ) (hh : 0 < h) (hk : 2 ≤ k)
    (hkW : k ≤ W.card) (H : Fin h → α → ℝ) (sees : Fin h → Bool)
    (y : α → α → ℝ) (hy : ∀ a, y a a = 0) (γ : ℝ) (hγ : 0 < γ)
    (hcover : ∀ a ∈ W, γ ≤ (h : ℝ)⁻¹ * ∑ i, H i a)
    (hmissing : ∀ i, sees i = false → ∀ a ∈ W, H i a = 0)
    (htest : ∀ i, sees i = true → ∀ S ∈ W.powersetCard k,
      (∑ a ∈ S, H i a) + pairCharge S y ≤ 1) :
    2 * (γ - 1 / k) / (k - 1) ≤ -subsetAverage W 2 (fun S => pairCharge S y) := by
  have hW : (0 : ℝ) < W.card := by exact_mod_cast (show 0 < W.card by omega)
  apply hub_bin_penalty h k hh hk (fun i => (∑ a ∈ W, H i a) / W.card) sees
    (-subsetAverage W 2 (fun S => pairCharge S y)) γ hγ
  · have hsum := Finset.sum_le_sum hcover
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
    rw [Finset.sum_comm] at hsum
    rw [← Finset.sum_div, mul_div]
    apply (le_div_iff₀ hW).mpr
    simpa [mul_comm] using hsum
  · intro i hi
    have hz : (∑ a ∈ W, H i a) = 0 := Finset.sum_eq_zero (fun a ha => hmissing i hi a ha)
    rw [hz, zero_div]
  · intro i hi
    have havg := averaged_hub_test W k hk hkW
      (fun S => ∑ a ∈ S, H i a) (fun S => pairCharge S y) (by
        intro S hS
        have hs := htest i hi S hS
        simpa [Finset.powersetCard_one, ← pairCharge_eq_sum_pairs _ y hy] using hs)
    rw [subsetAverage_singleton_sum] at havg
    simpa only [mul_neg, sub_neg_eq_add] using havg
theorem retained_charge_bound (U : Finset α) (h k B T N : ℕ)
    (hh : 0 < h) (hk : 2 ≤ k) (hkB : k ≤ B) (hTB : T ≤ B) (hT : 0 < T)
    (hN : T + 2 ^ h ≤ N) (signature : α → (Fin h → Bool)) (H : Fin h → α → ℝ)
    (y : α → α → ℝ) (hy : ∀ a, y a a = 0)
    (hlower : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → -3 ≤ y a b)
    (γ p₀ : ℝ) (hγ : 0 < γ) (hp₀ : 0 ≤ p₀)
    (hp₀eq : p₀ = 2 * (γ - 1 / k) / (k - 1))
    (hsize : 3 * (2 ^ h : ℕ) / 2 + 4 ≤ (T : ℝ) * p₀)
    (hcover : ∀ a ∈ U, γ ≤ (h : ℝ)⁻¹ * ∑ i, H i a)
    (hmissing : ∀ a ∈ U, ∀ i, signature a i = false → H i a = 0)
    (hhub : ∀ i (S : Finset α), S ⊆ U → S.card = k →
      (∀ a ∈ S, signature a i = true) → (∑ a ∈ S, H i a) + pairCharge S y ≤ 1)
    (hsmall : ∀ S : Finset α, S ⊆ U → S.card ≤ N → pairCharge S y ≤ 1)
    (hn : 0 < (Finset.univ.biUnion (retainedBins U signature B)).card) :
    pairCharge (Finset.univ.biUnion (retainedBins U signature B)) y ≤
      3 * ((Finset.univ.biUnion (retainedBins U signature B)).card : ℝ) / 2 -
        (p₀ / (2 * T)) * ((Finset.univ.biUnion (retainedBins U signature B)).card : ℝ) ^ 2 / 2 := by
  let W := retainedBins U signature B
  let m := Fintype.card (RetainedIndex U signature B)
  have hm : m ≤ 2 ^ h := by
    simpa [m] using retainedIndex_card_le U signature B
  have hsub (i : Fin m) : W i ⊆ U := Finset.filter_subset _ _
  have hcap (i : Fin m) : B ≤ (W i).card := retainedBins_capacity U signature B i
  have hdisj := retainedBins_disjoint U signature B
  have hdiag (i : Fin m) : p₀ ≤ -subsetAverage (W i) 2 (fun S => pairCharge S y) ∧
      -subsetAverage (W i) 2 (fun S => pairCharge S y) ≤ 3 := by
    let s := ((Fintype.equivFin (RetainedIndex U signature B)).symm i).val
    have hsig (a : α) (ha : a ∈ W i) : signature a = s := (Finset.mem_filter.mp ha).2
    constructor
    · rw [hp₀eq]
      apply actual_bin_penalty (W i) h k hh hk (hkB.trans (hcap i)) H s y hy γ hγ
        (fun a ha => hcover a (hsub i ha))
      · intro j hj a ha
        exact hmissing a (hsub i ha) j (by rw [hsig a ha]; exact hj)
      · intro j hj S hS
        have hSW := (Finset.mem_powersetCard.mp hS).1
        apply hhub j S (hSW.trans (hsub i)) (Finset.mem_powersetCard.mp hS).2
        intro a ha
        rw [hsig a (hSW ha)]
        exact hj
    · have hl := subsetAverage_pairCharge_lower (W i) (hk.trans (hkB.trans (hcap i))) y hy (-3)
        (fun a ha b hb hab => hlower a (hsub i ha) b (hsub i hb) hab)
      linarith
  have htests (v : Fin m → Finset α) (hv : ∀ i, v i ⊆ W i)
      (_hcards : ∀ i, (v i).card ≤ T) (hcards : (∑ i, (v i).card) ≤ T + m) :
      binCharge (fun _ S => pairCharge S y) (fun _ _ => y) v ≤ 1 := by
    have hvdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) v := by
      intro i hi j hj hij
      exact (hdisj hi hj hij).mono (hv i) (hv j)
    rw [binCharge_eq_union v hvdisj y hy]
    apply hsmall
    · intro a ha
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
      exact hsub i (hv i hi)
    · rw [Finset.card_biUnion hvdisj]
      exact hcards.trans ((Nat.add_le_add_left hm T).trans hN)
  have hsize' : 3 * (m : ℝ) / 2 + 4 ≤ (T : ℝ) * p₀ := by
    have hm' : (m : ℝ) ≤ (2 ^ h : ℕ) := by exact_mod_cast hm
    linarith
  have hsum : (∑ i, ((W i).card : ℝ)) = (Finset.univ.biUnion W).card := by
    rw [Finset.card_biUnion hdisj]
    norm_cast
  have hb := binCharge_bound_of_small_tests W T hT (fun i => hTB.trans (hcap i))
    (fun _ S => pairCharge S y) (fun _ _ => y) p₀ hp₀ hdiag htests hsize'
    (Finset.univ.biUnion W).card hsum (by exact_mod_cast hn)
  rwa [binCharge_eq_union W hdisj y hy] at hb
theorem omitted_clique_negative (U : Finset α) (h k B T C N : ℕ)
    (hh : 0 < h) (hk : 2 ≤ k) (hkB : k ≤ B) (hTB : T ≤ B) (hT : 0 < T)
    (hC : 2 ≤ C) (hN : T + 2 ^ h ≤ N) (hNC : 2 ^ h * (B - 1) + C ≤ N)
    (signature : α → (Fin h → Bool)) (H : Fin h → α → ℝ)
    (y : α → α → ℝ) (hy : ∀ a, y a a = 0) (hupper : ∀ a b, y a b ≤ 1)
    (hlower : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → -3 ≤ y a b)
    (γ p₀ : ℝ) (hγ : 0 < γ) (hp₀ : 0 < p₀)
    (hp₀eq : p₀ = 2 * (γ - 1 / k) / (k - 1))
    (hsize : 3 * (2 ^ h : ℕ) / 2 + 4 ≤ (T : ℝ) * p₀)
    (hcutoff : 4 * ((2 ^ h * (B - 1) : ℕ) + 4 : ℝ) ≤ (p₀ / (2 * T)) * C)
    (hcover : ∀ a ∈ U, γ ≤ (h : ℝ)⁻¹ * ∑ i, H i a)
    (hmissing : ∀ a ∈ U, ∀ i, signature a i = false → H i a = 0)
    (hhub : ∀ i (S : Finset α), S ⊆ U → S.card = k →
      (∀ a ∈ S, signature a i = true) → (∑ a ∈ S, H i a) + pairCharge S y ≤ 1)
    (hsmall : ∀ S : Finset α, S ⊆ U → S.card ≤ N → pairCharge S y ≤ 1)
    (hlarge : N < U.card) : pairCharge U y < 0 := by
  let D := discarded U signature B
  let R := Finset.univ.biUnion (retainedBins U signature B)
  let L := 2 ^ h * (B - 1)
  let δ : ℝ := p₀ / (2 * T)
  have hD : D.card ≤ L := by simpa [D, L] using discarded_card_le U signature B
  have hdisj : Disjoint D R := discarded_retained_disjoint U signature B
  have hcoverU : D ∪ R = U := discarded_union_retained U signature B
  have hcard : D.card + R.card = U.card := by rw [← Finset.card_union_of_disjoint hdisj, hcoverU]
  have hCR : C < R.card := by dsimp [L] at hD; omega
  have hRpos : 0 < R.card := by omega
  have hretained := retained_charge_bound U h k B T N hh hk hkB hTB hT hN signature H y hy
    hlower γ p₀ hγ hp₀.le hp₀eq hsize hcover hmissing hhub hsmall hRpos
  have hsmallD : pairCharge D y ≤ 1 := by
    apply hsmall D (Finset.filter_subset _ _)
    dsimp [L] at hD
    omega
  have hD' : (D.card : ℝ) ≤ L := by exact_mod_cast hD
  have hfull := discarded_charge_bound D R hdisj y hupper L R.card δ hD' rfl hsmallD hretained
  rw [hcoverU] at hfull
  have hδ : 0 < δ := div_pos hp₀ (mul_pos (by norm_num) (by exact_mod_cast hT))
  have hCR' : (C : ℝ) < R.card := by exact_mod_cast hCR
  have hthreshold : 4 * ((L : ℝ) + 4) ≤ δ * R.card :=
    hcutoff.trans (mul_le_mul_of_nonneg_left hCR'.le hδ.le)
  exact omitted_charge_negative L δ R.card (pairCharge U y) (Nat.cast_nonneg _)
    (by exact_mod_cast (show 2 < R.card by omega)) hthreshold hfull
end Erdos1017.FiniteArity
end
end
-- HubSampling
section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators RealInnerProductSpace
namespace Erdos1017.FiniteArity
variable {Ω E ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [Fintype ι]
set_option maxHeartbeats 1600000 in
omit [IsProbabilityMeasure μ] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
private theorem integrable_inner_memLp {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => ⟪f x, g x⟫) μ := by
  apply (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
  exact Filter.Eventually.of_forall (fun x => norm_inner_le_norm (f x) (g x))
theorem independent_centered_second_moment (X : ι → Ω → E)
    (hind : iIndepFun X μ) (hX : ∀ i, MemLp (X i) 2 μ)
    (hzero : ∀ i, ∫ ω, X i ω ∂μ = 0) :
    (∫ ω, ‖∑ i, X i ω‖ ^ 2 ∂μ) = ∑ i, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  classical
  have hint (i j : ι) : Integrable (fun ω => ⟪X i ω, X j ω⟫) μ :=
    integrable_inner_memLp (hX i) (hX j)
  have hoff (i j : ι) (hij : i ≠ j) : (∫ ω, ⟪X i ω, X j ω⟫ ∂μ) = 0 := by
    have h := (hind.indepFun hij).integral_bilin
      ((hX i).integrable (by norm_num)) ((hX j).integrable (by norm_num)) (innerSL ℝ)
    rw [hzero, hzero] at h
    convert h using 1 <;> first | rfl | simp
  simp_rw [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  exact Finset.sum_eq_single i (fun j _ hij => hoff i j hij.symm) (by simp)
omit [MeasurableSpace E] [BorelSpace E] in
theorem integral_centered_norm_sq (f : Ω → E) (hf : MemLp f 2 μ) (v : E)
    (hmean : ∫ ω, f ω ∂μ = v) :
    (∫ ω, ‖f ω - v‖ ^ 2 ∂μ) = (∫ ω, ‖f ω‖ ^ 2 ∂μ) - ‖v‖ ^ 2 := by
  have hfi := hf.integrable (by norm_num : (1 : ENNReal) ≤ 2)
  have hsq := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hi := hfi.inner_const (𝕜 := ℝ) v
  have hi2 : Integrable (fun ω => 2 * ⟪f ω, v⟫) μ := hi.const_mul 2
  have hsub : Integrable (fun ω => ‖f ω‖ ^ 2 - 2 * ⟪f ω, v⟫) μ := hsq.sub hi2
  simp_rw [norm_sub_sq_real]
  rw [integral_add hsub (integrable_const _),
    integral_sub hsq hi2, integral_const_mul, integral_const]
  have heq : (∫ ω, ⟪f ω, v⟫ ∂μ) = ‖v‖ ^ 2 := by
    simp_rw [real_inner_comm v (f _)]
    rw [integral_inner hfi, hmean, real_inner_self_eq_norm_sq]
  rw [heq]
  simp
  ring
theorem independent_centered_sum_bound (X : ι → Ω → E)
    (hind : iIndepFun X μ) (hX : ∀ i, MemLp (X i) 2 μ) (v : E)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = v) (R : ℝ)
    (hsecond : ∀ i, (∫ ω, ‖X i ω‖ ^ 2 ∂μ) ≤ R ^ 2) :
    (∫ ω, ‖∑ i, (X i ω - v)‖ ^ 2 ∂μ) ≤ Fintype.card ι * R ^ 2 := by
  have hind' : iIndepFun (fun i ω => X i ω - v) μ :=
    hind.comp (fun _ x => x - v) (fun _ => (continuous_id.sub continuous_const).measurable)
  have hX' : ∀ i, MemLp (fun ω => X i ω - v) 2 μ := fun i => (hX i).sub (memLp_const v)
  have hzero : ∀ i, (∫ ω, X i ω - v ∂μ) = 0 := by
    intro i
    rw [integral_sub ((hX i).integrable (by norm_num)) (integrable_const v),
      hmean, integral_const]
    simp
  rw [independent_centered_second_moment _ hind' hX' hzero]
  calc
    (∑ i, ∫ ω, ‖X i ω - v‖ ^ 2 ∂μ) ≤ ∑ _ : ι, R ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_centered_norm_sq _ (hX i) v (hmean i)]
      exact (sub_le_self _ (sq_nonneg _)).trans (hsecond i)
    _ = Fintype.card ι * R ^ 2 := by simp
theorem iid_centered_sum_bound (f : Ω → E) (hf : MemLp f 2 μ) (R : ℝ)
    (hsecond : (∫ ω, ‖f ω‖ ^ 2 ∂μ) ≤ R ^ 2) :
    (∫ ω : ι → Ω, ‖∑ i, (f (ω i) - ∫ x, f x ∂μ)‖ ^ 2
      ∂Measure.pi (fun _ : ι => μ)) ≤ Fintype.card ι * R ^ 2 := by
  refine independent_centered_sum_bound (μ := Measure.pi (fun _ : ι => μ))
    (fun (i : ι) (ω : ι → Ω) => f (ω i))
    (iIndepFun_pi (fun _ => hf.aestronglyMeasurable.aemeasurable))
    (fun i => hf.comp_measurePreserving (measurePreserving_eval (fun _ : ι => μ) i))
    (∫ x, f x ∂μ) ?_ R ?_
  · intro i
    exact integral_comp_eval (μ := fun _ : ι => μ) (i := i) hf.aestronglyMeasurable
  · intro i
    rw [integral_comp_eval (μ := fun _ : ι => μ) (i := i)
      (f := fun ω => ‖f ω‖ ^ 2) (hf.aestronglyMeasurable.norm.pow 2)]
    exact hsecond
theorem exists_good_sample (f : Ω → E) (hf : MemLp f 2 μ) (R q : ℝ)
    (hsecond : (∫ ω, ‖f ω‖ ^ 2 ∂μ) ≤ R ^ 2)
    (hq : Fintype.card ι * R ^ 2 < q) (Good : (ι → Ω) → Prop)
    (hGood : ∀ᵐ ω ∂Measure.pi (fun _ : ι => μ), Good ω) :
    ∃ ω : ι → Ω, Good ω ∧ ‖∑ i, (f (ω i) - ∫ x, f x ∂μ)‖ ^ 2 < q := by
  by_contra hno
  push Not at hno
  have hbound : ∀ᵐ ω ∂Measure.pi (fun _ : ι => μ),
      q ≤ ‖∑ i, (f (ω i) - ∫ x, f x ∂μ)‖ ^ 2 := by
    filter_upwards [hGood] with ω hω
    exact hno ω hω
  have hsum : MemLp (fun ω : ι → Ω => ∑ i, (f (ω i) - ∫ x, f x ∂μ)) 2
      (Measure.pi (fun _ : ι => μ)) := by
    apply memLp_finsetSum
    intro i _
    exact (hf.comp_measurePreserving (measurePreserving_eval (fun _ : ι => μ) i)).sub
      (memLp_const _)
  have hint := (memLp_two_iff_integrable_sq_norm hsum.aestronglyMeasurable).mp hsum
  have hlow := integral_mono_ae (integrable_const q) hint hbound
  simp only [integral_const, probReal_univ, one_smul] at hlow
  have hupp := iid_centered_sum_bound (ι := ι) f hf R hsecond
  exact hq.not_ge (hlow.trans hupp)
omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
theorem centered_average_eq (k : ℕ) (hk : 0 < k) (h : Fin k → E) (v : E) :
    (k : ℝ)⁻¹ • ∑ i, (h i - v) = (k : ℝ)⁻¹ • ∑ i, h i - v := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hk', one_smul]
theorem exists_good_empirical_sample (k : ℕ) (hk : 0 < k) (f : Ω → E)
    (hf : AEStronglyMeasurable f μ) (R ε : ℝ) (hε : 0 < ε)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ R) (hsize : R ^ 2 < k * ε ^ 2)
    (Good : (Fin k → Ω) → Prop)
    (hGood : ∀ᵐ ω ∂Measure.pi (fun _ : Fin k => μ), Good ω) :
    ∃ ω : Fin k → Ω, Good ω ∧
      ‖(k : ℝ)⁻¹ • ∑ i, f (ω i) - ∫ x, f x ∂μ‖ < ε := by
  have hLp : MemLp f 2 μ := MemLp.of_bound hf R hbound
  have hsecond : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ R ^ 2 := by
    have hsq := (memLp_two_iff_integrable_sq_norm hf).mp hLp
    have h := integral_mono_ae hsq (integrable_const (R ^ 2))
      (hbound.mono (fun x hx => pow_le_pow_left₀ (norm_nonneg _) hx 2))
    simpa using h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨ω, hω, herr⟩ := exists_good_sample (ι := Fin k) f hLp R
    ((k : ℝ) ^ 2 * ε ^ 2) hsecond (by
      simp only [Fintype.card_fin]
      nlinarith [mul_lt_mul_of_pos_left hsize hk']) Good hGood
  refine ⟨ω, hω, ?_⟩
  rw [← centered_average_eq k hk, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk'), ← div_eq_inv_mul,
    div_lt_iff₀ hk']
  have hpos : 0 < ε * (k : ℝ) := mul_pos hε hk'
  nlinarith [norm_nonneg (∑ i, (f (ω i) - ∫ x, f x ∂μ))]
omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
theorem inner_lower_of_feature_error (J : E →ₗᵢ[ℝ] E) (u v z : E) (ε R : ℝ)
    (hu : ‖u - v‖ ≤ ε) (hz : ‖z‖ ≤ R) :
    ⟪J v, z⟫ - ε * R ≤ ⟪J u, z⟫ := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hu
  have hnorm : ‖J u - J v‖ = ‖u - v‖ := by rw [← J.map_sub, J.norm_map]
  have h : |⟪J u - J v, z⟫| ≤ ε * R := by
    calc
      _ ≤ ‖J u - J v‖ * ‖z‖ := abs_real_inner_le_norm _ _
      _ ≤ ε * R := by rw [hnorm]; exact mul_le_mul hu hz (norm_nonneg _) hε
  rw [inner_sub_left] at h
  have hlo := (abs_le.mp h).1
  linarith
omit [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] in
theorem hub_charge_lower (k : ℕ) (hk : 0 < k) (J : E →ₗᵢ[ℝ] E)
    (h : Fin k → E) (v z : E) (Y : Fin k → ℝ) (ν ℓ ε R : ℝ)
    (herr : ‖(k : ℝ)⁻¹ • ∑ i, h i - v‖ ≤ ε) (hz : ‖z‖ ≤ R)
    (hrow : ⟪J v, z⟫ = ν) (hY : ∀ i, ⟪J (h i), z⟫ - ℓ ≤ Y i) :
    ν - ℓ - ε * R ≤ (k : ℝ)⁻¹ * ∑ i, Y i := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hfeature := inner_lower_of_feature_error J ((k : ℝ)⁻¹ • ∑ i, h i) v z ε R herr hz
  rw [hrow] at hfeature
  have hinner : ⟪J ((k : ℝ)⁻¹ • ∑ i, h i), z⟫ =
      (k : ℝ)⁻¹ * ∑ i, ⟪J (h i), z⟫ := by
    rw [J.map_smul, map_sum J, real_inner_smul_left, sum_inner]
  rw [hinner] at hfeature
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hY i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hsum
  have havg := mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hk').le
  have hcancel : (k : ℝ)⁻¹ * ((k : ℝ) * ℓ) = ℓ := by
    rw [← mul_assoc, inv_mul_cancel₀ hk'.ne', one_mul]
  rw [mul_sub, hcancel] at havg
  linarith
theorem exists_hub_cover (k : ℕ) (hk : 0 < k) (f : Ω → E)
    (hf : AEStronglyMeasurable f μ) (J : E →ₗᵢ[ℝ] E) (Y : Ω → Ω → ℝ)
    (ν ℓ R ε : ℝ) (hε : 0 < ε) (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ R)
    (hsize : R ^ 2 < k * ε ^ 2)
    (hrow : ∀ᵐ x ∂μ, ⟪J (∫ y, f y ∂μ), f x⟫ = ν)
    (hpair : ∀ᵐ h ∂μ, ∀ᵐ x ∂μ, ⟪J (f h), f x⟫ - ℓ ≤ Y h x)
    (Good : (Fin k → Ω) → Prop)
    (hGood : ∀ᵐ ω ∂Measure.pi (fun _ : Fin k => μ), Good ω) :
    ∃ ω : Fin k → Ω, Good ω ∧
      ∀ᵐ x ∂μ, ν - ℓ - ε * R ≤ (k : ℝ)⁻¹ * ∑ i, Y (ω i) x := by
  have hsections : ∀ᵐ ω ∂Measure.pi (fun _ : Fin k => μ),
      ∀ i, ∀ᵐ x ∂μ, ⟪J (f (ω i)), f x⟫ - ℓ ≤ Y (ω i) x := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : Fin k => μ) i).quasiMeasurePreserving.ae hpair
  obtain ⟨ω, hω, herr⟩ := exists_good_empirical_sample k hk f hf R ε hε hbound hsize
    (fun ω => Good ω ∧ ∀ i, ∀ᵐ x ∂μ, ⟪J (f (ω i)), f x⟫ - ℓ ≤ Y (ω i) x)
    (hGood.and hsections)
  refine ⟨ω, hω.1, ?_⟩
  filter_upwards [hbound, hrow, ae_all_iff.mpr hω.2] with x hx hrowx hpairx
  exact hub_charge_lower k hk J (fun i => f (ω i)) (∫ y, f y ∂μ) (f x)
    (fun i => Y (ω i) x) ν ℓ ε R herr.le hx hrowx hpairx
end Erdos1017.FiniteArity
end
end
-- FiniteArityParameters
section
noncomputable section
namespace Erdos1017.FiniteArity.Certificate
def hubCount (R g : ℝ) : ℕ := ⌈8 * R ^ 4 / g ^ 2⌉₊
def binCount (R g : ℝ) : ℕ := 2 ^ hubCount R g
def hubGap (g : ℝ) : ℝ := g / 2
def testOrder (g : ℝ) : ℕ := max 2 ⌈2 / hubGap g⌉₊
def penalty (g : ℝ) : ℝ := 2 * (hubGap g - 1 / testOrder g) / (testOrder g - 1)
def roundingCount (R g : ℝ) : ℕ := ⌈((2 * binCount R g + 4 : ℕ) : ℝ) / penalty g⌉₊
def binCutoff (R g : ℝ) : ℕ := max (testOrder g + 1) (roundingCount R g)
def coercivity (R g : ℝ) : ℝ := penalty g / (2 * roundingCount R g)
def discardedBound (R g : ℝ) : ℕ := binCount R g * (binCutoff R g - 1)
def largeCutoff (R g : ℝ) : ℕ := max 2 ⌈4 * ((discardedBound R g : ℝ) + 4) / coercivity R g⌉₊
def testBudget (R g : ℝ) : ℕ :=
  max (testOrder g + 1) (max (roundingCount R g + binCount R g)
    (discardedBound R g + largeCutoff R g))
theorem hubCount_pos (R g : ℝ) (hR : 0 < R) (hg : 0 < g) : 0 < hubCount R g := by
  apply Nat.lt_of_lt_of_le (by decide : 0 < 1)
  apply Nat.one_le_ceil_iff.mpr
  positivity
theorem testOrder_ge_two (g : ℝ) : 2 ≤ testOrder g := le_max_left _ _
theorem hubGap_pos (g : ℝ) (hg : 0 < g) : 0 < hubGap g := div_pos hg (by norm_num)
theorem inverse_testOrder_le (g : ℝ) (hg : 0 < g) : 1 / (testOrder g : ℝ) ≤ hubGap g / 2 := by
  have hgap := hubGap_pos g hg
  have hk : (0 : ℝ) < testOrder g := by exact_mod_cast (show 0 < testOrder g by
    have := testOrder_ge_two g
    omega)
  have hceil : 2 / hubGap g ≤ (testOrder g : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 ⌈2 / hubGap g⌉₊))
  have hprod := (div_le_iff₀ hgap).mp hceil
  apply (div_le_iff₀ hk).mpr
  nlinarith
theorem penalty_pos (g : ℝ) (hg : 0 < g) : 0 < penalty g := by
  have hgap := hubGap_pos g hg
  have hinv := inverse_testOrder_le g hg
  have hk : (1 : ℝ) < testOrder g := by exact_mod_cast (show 1 < testOrder g by
    have := testOrder_ge_two g
    omega)
  unfold penalty
  apply div_pos
  · nlinarith
  · linarith
theorem roundingCount_pos (R g : ℝ) (hg : 0 < g) : 0 < roundingCount R g := by
  apply Nat.lt_of_lt_of_le (by decide : 0 < 1)
  apply Nat.one_le_ceil_iff.mpr
  have hp := penalty_pos g hg
  positivity
theorem rounding_size (R g : ℝ) (hg : 0 < g) :
    3 * (binCount R g : ℝ) / 2 + 4 ≤ (roundingCount R g : ℝ) * penalty g := by
  have hp := penalty_pos g hg
  have hceil := Nat.le_ceil (((2 * binCount R g + 4 : ℕ) : ℝ) / penalty g)
  have hprod := (div_le_iff₀ hp).mp hceil
  change (((2 * binCount R g + 4 : ℕ) : ℝ)) ≤ (roundingCount R g : ℝ) * penalty g at hprod
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hprod
  nlinarith [show (0 : ℝ) ≤ binCount R g from Nat.cast_nonneg _]
theorem coercivity_pos (R g : ℝ) (hg : 0 < g) : 0 < coercivity R g := by
  apply div_pos (penalty_pos g hg)
  exact mul_pos (by norm_num) (by exact_mod_cast roundingCount_pos R g hg)
theorem large_cutoff_bound (R g : ℝ) (hg : 0 < g) :
    4 * ((discardedBound R g : ℝ) + 4) ≤ coercivity R g * largeCutoff R g := by
  have hδ := coercivity_pos R g hg
  have hceil : 4 * ((discardedBound R g : ℝ) + 4) / coercivity R g ≤ largeCutoff R g :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (show
      ⌈4 * ((discardedBound R g : ℝ) + 4) / coercivity R g⌉₊ ≤ largeCutoff R g from le_max_right _ _))
  have h := (div_le_iff₀ hδ).mp hceil
  simpa [mul_comm] using h
theorem hub_sample_size (R g : ℝ) (hR : 0 < R) (hg : 0 < g) :
    R ^ 2 < (hubCount R g : ℝ) * (g / (2 * R)) ^ 2 := by
  have hceil := Nat.le_ceil (8 * R ^ 4 / g ^ 2)
  have hprod : 8 * R ^ 4 ≤ (hubCount R g : ℝ) * g ^ 2 :=
    (div_le_iff₀ (sq_pos_of_pos hg)).mp hceil
  have heq : (hubCount R g : ℝ) * (g / (2 * R)) ^ 2 =
      ((hubCount R g : ℝ) * g ^ 2) / (4 * R ^ 2) := by ring
  rw [heq]
  apply (lt_div_iff₀ (mul_pos (by norm_num) (sq_pos_of_pos hR))).mpr
  nlinarith [pow_pos hR 4]
open MeasureTheory
open scoped BigOperators RealInnerProductSpace
theorem exists_hub_cover_at_gap {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (f : Ω → E) (hf : AEStronglyMeasurable f μ) (J : E →ₗᵢ[ℝ] E) (Y : Ω → Ω → ℝ)
    (R g ν ℓ : ℝ) (hR : 0 < R) (hg : 0 < g) (hgap : g ≤ ν - ℓ)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ R)
    (hrow : ∀ᵐ x ∂μ, ⟪J (∫ y, f y ∂μ), f x⟫ = ν)
    (hpair : ∀ᵐ h ∂μ, ∀ᵐ x ∂μ, ⟪J (f h), f x⟫ - ℓ ≤ Y h x)
    (Good : (Fin (hubCount R g) → Ω) → Prop)
    (hGood : ∀ᵐ ω ∂Measure.pi (fun _ : Fin (hubCount R g) => μ), Good ω) :
    ∃ ω : Fin (hubCount R g) → Ω, Good ω ∧
      ∀ᵐ x ∂μ, hubGap g ≤ (hubCount R g : ℝ)⁻¹ * ∑ i, Y (ω i) x := by
  obtain ⟨ω, hω, hc⟩ := exists_hub_cover (μ := μ) (hubCount R g) (hubCount_pos R g hR hg)
    f hf J Y ν ℓ R (g / (2 * R)) (div_pos hg (mul_pos (by norm_num) hR))
    hbound (hub_sample_size R g hR hg) hrow hpair Good hGood
  refine ⟨ω, hω, hc.mono ?_⟩
  intro x hx
  have heq : g / (2 * R) * R = g / 2 := by field_simp
  rw [heq] at hx
  dsimp [hubGap]
  linarith
theorem finite_omitted_negative {α : Type*} [Fintype α] [DecidableEq α]
    (R g : ℝ) (hR : 0 < R) (hg : 0 < g) (U : Finset α)
    (signature : α → (Fin (hubCount R g) → Bool)) (H : Fin (hubCount R g) → α → ℝ)
    (y : α → α → ℝ) (hy : ∀ a, y a a = 0) (hupper : ∀ a b, y a b ≤ 1)
    (hlower : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → -3 ≤ y a b)
    (hcover : ∀ a ∈ U, hubGap g ≤ (hubCount R g : ℝ)⁻¹ * ∑ i, H i a)
    (hmissing : ∀ a ∈ U, ∀ i, signature a i = false → H i a = 0)
    (hhub : ∀ i (S : Finset α), S ⊆ U → S.card = testOrder g →
      (∀ a ∈ S, signature a i = true) → (∑ a ∈ S, H i a) + pairCharge S y ≤ 1)
    (hsmall : ∀ S : Finset α, S ⊆ U → S.card ≤ testBudget R g → pairCharge S y ≤ 1)
    (hlarge : testBudget R g < U.card) : pairCharge U y < 0 := by
  apply omitted_clique_negative U (hubCount R g) (testOrder g) (binCutoff R g)
    (roundingCount R g) (largeCutoff R g) (testBudget R g)
    (hubCount_pos R g hR hg) (testOrder_ge_two g)
    ((Nat.le_succ _).trans (le_max_left _ _)) (le_max_right _ _) (roundingCount_pos R g hg)
    (le_max_left _ _) _ _ signature H y hy hupper hlower (hubGap g) (penalty g)
    (hubGap_pos g hg) (penalty_pos g hg) rfl (rounding_size R g hg)
    (large_cutoff_bound R g hg) hcover hmissing hhub hsmall hlarge
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)
end Erdos1017.FiniteArity.Certificate
end
end
