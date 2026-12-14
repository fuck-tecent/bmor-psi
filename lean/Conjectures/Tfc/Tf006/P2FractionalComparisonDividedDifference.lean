import Conjectures.Tfc.Tf006.P2FractionalDensityC1
import Conjectures.Tfc.Tf006.P2FractionalComparisonBoundary
import Conjectures.Tfc.Tf006.P2MassPotentialOrder
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# The actual plasma comparison secant coefficient

F044 / TF006, original consumer Section6. The continuous coefficient is
an actual finite average of the already proved positive-part derivative.
Its strict active-region decrease uses kappa>1 and the frozen arbitrary-
alpha original potential strict order, including N1. No comparison order,
coefficient monotonicity or uniqueness is supplied as an original input.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

def plasmaSlope (kappa t : ℝ) : ℝ := kappa * max t 0 ^ (kappa - 1)

def plasmaDividedDifference (kappa a b : ℝ) : ℝ :=
  ∫ t : ℝ in (0 : ℝ)..1, plasmaSlope kappa (t * a + (1 - t) * b)

/-- The genuine positive-part derivative is continuous for the original strict exponent. -/
theorem plasmaSlope_continuous {kappa : ℝ} (hk : 1 < kappa) :
    Continuous (plasmaSlope kappa) := by
  exact continuous_const.mul ((continuous_id.max continuous_const).rpow_const
    (fun _ => Or.inr (by linarith : 0 ≤ kappa - 1)))

/-- Its sign follows from the actual positive-part real power. -/
theorem plasmaSlope_nonneg {kappa : ℝ} (hk : 1 < kappa) (t : ℝ) :
    0 ≤ plasmaSlope kappa t :=
  mul_nonneg (by linarith) (Real.rpow_nonneg (le_max_right t 0) _)

/-- The actual derivative is monotone on the complete real line. -/
theorem plasmaSlope_monotone {kappa : ℝ} (hk : 1 < kappa) :
    Monotone (plasmaSlope kappa) := by
  intro a b hab
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_max_right a 0) (max_le_max hab le_rfl) (by linarith))
    (by linarith)

/-- It is strictly increasing between positive arguments, precisely using kappa>1. -/
theorem plasmaSlope_lt {kappa a b : ℝ} (hk : 1 < kappa) (ha : 0 < a) (hab : a < b) :
    plasmaSlope kappa a < plasmaSlope kappa b := by
  have hb : 0 < b := ha.trans hab
  unfold plasmaSlope
  rw [max_eq_left ha.le, max_eq_left hb.le]
  exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ha.le hab (by linarith)) (by linarith)

/-- Every averaged derivative is a genuine finite interval integral. -/
theorem plasmaDividedDifference_intervalIntegrable {kappa : ℝ} (hk : 1 < kappa)
    (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => plasmaSlope kappa (t * a + (1 - t) * b)) volume 0 1 := by
  have hc : Continuous (fun t : ℝ => plasmaSlope kappa (t * a + (1 - t) * b)) :=
    (plasmaSlope_continuous hk).comp (by fun_prop)
  exact hc.intervalIntegrable 0 1

/-- Genuine compact parametric integration makes the diagonal coefficient continuous too. -/
theorem plasmaDividedDifference_continuous {kappa : ℝ} (hk : 1 < kappa) :
    Continuous (fun p : ℝ × ℝ => plasmaDividedDifference kappa p.1 p.2) := by
  have hf : Continuous
      ((fun p : ℝ × ℝ => fun t : ℝ => plasmaSlope kappa (t * p.1 + (1 - t) * p.2)).uncurry) :=
    (plasmaSlope_continuous hk).comp (by fun_prop)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf 0 1

/-- The actual finite average is nonnegative. -/
theorem plasmaDividedDifference_nonneg {kappa : ℝ} (hk : 1 < kappa) (a b : ℝ) :
    0 ≤ plasmaDividedDifference kappa a b := by
  have hfinite := plasmaDividedDifference_intervalIntegrable hk a b
  apply intervalIntegral.integral_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
  intro t ht
  exact plasmaSlope_nonneg hk _

/-- The continuous diagonal is the actual nonlinear derivative. -/
theorem plasmaDividedDifference_diagonal (kappa a : ℝ) :
    plasmaDividedDifference kappa a a = plasmaSlope kappa a := by
  have hf : (fun t : ℝ => plasmaSlope kappa (t * a + (1 - t) * a)) =
      (fun _ : ℝ => plasmaSlope kappa a) := by
    funext t
    congr 1
    ring
  unfold plasmaDividedDifference
  rw [hf]
  simp

set_option maxHeartbeats 1000000 in
/-- A true finite FTC proves the secant identity, including equal and nonpositive arguments. -/
theorem plasmaDividedDifference_mul_sub {kappa : ℝ} (hk : 1 < kappa) (a b : ℝ) :
    plasmaDividedDifference kappa a b * (a - b) =
      plasmaNonlinearity kappa a - plasmaNonlinearity kappa b := by
  let F : ℝ → ℝ := fun t => plasmaNonlinearity kappa (t * a + (1 - t) * b)
  let G : ℝ → ℝ := fun t => plasmaSlope kappa (t * a + (1 - t) * b) * (a - b)
  have hd : ∀ t : ℝ, HasDerivAt F (G t) t := by
    intro t
    have haff : HasDerivAt (fun z : ℝ => z * a + (1 - z) * b) (a - b) t := by
      have hraw := ((hasDerivAt_id t).mul_const a).add
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const b)
      exact hraw.congr_deriv (by ring)
    have hraw := (plasmaNonlinearity_hasDerivAt hk (t * a + (1 - t) * b)).comp t haff
    simpa only [F, G, plasmaSlope, Function.comp_def] using hraw
  have hG : IntervalIntegrable G volume 0 1 := by
    have hc : Continuous (fun t : ℝ => plasmaSlope kappa (t * a + (1 - t) * b)) :=
      (plasmaSlope_continuous hk).comp (by fun_prop)
    exact (hc.mul continuous_const).intervalIntegrable 0 1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (f := F) (f' := G) (fun t _ => hd t) hG
  calc
    _ = ∫ t : ℝ in (0 : ℝ)..1,
        plasmaSlope kappa (t * a + (1 - t) * b) * (a - b) := by
      rw [plasmaDividedDifference, intervalIntegral.integral_mul_const]
    _ = _ := by
      simpa only [G, F, one_mul, sub_self, zero_mul, add_zero, sub_zero, zero_add] using hFTC

/-- Away from equality this is the literal source quotient, with its denominator discharged. -/
theorem plasmaDividedDifference_eq_quotient {kappa a b : ℝ} (hk : 1 < kappa) (hab : a ≠ b) :
    plasmaDividedDifference kappa a b =
      (plasmaNonlinearity kappa a - plasmaNonlinearity kappa b) / (a - b) :=
  (eq_div_iff (sub_ne_zero.mpr hab)).2 (plasmaDividedDifference_mul_sub hk a b)

/-- Both arguments may increase weakly, with true integrability paid before integral comparison. -/
theorem plasmaDividedDifference_mono {kappa a0 a1 b0 b1 : ℝ} (hk : 1 < kappa)
    (ha : a0 ≤ a1) (hb : b0 ≤ b1) :
    plasmaDividedDifference kappa a0 b0 ≤ plasmaDividedDifference kappa a1 b1 := by
  apply intervalIntegral.integral_mono_on (show (0 : ℝ) ≤ 1 by norm_num)
    (plasmaDividedDifference_intervalIntegrable hk a0 b0)
    (plasmaDividedDifference_intervalIntegrable hk a1 b1)
  intro t ht
  apply plasmaSlope_monotone hk
  exact add_le_add (mul_le_mul_of_nonneg_left ha ht.1)
    (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr ht.2))

/-- Strict active-region increase is proved from a genuine strict interval integral. -/
theorem plasmaDividedDifference_lt_active {kappa a0 a1 b0 b1 : ℝ} (hk : 1 < kappa)
    (ha : a0 < a1) (hb : b0 < b1) (hactive : 0 < a0 ∨ 0 < b0) :
    plasmaDividedDifference kappa a0 b0 < plasmaDividedDifference kappa a1 b1 := by
  have hc (a b : ℝ) : Continuous (fun t : ℝ => plasmaSlope kappa (t * a + (1 - t) * b)) :=
    (plasmaSlope_continuous hk).comp (by fun_prop)
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (show (0 : ℝ) < 1 by norm_num) (hc a0 b0).continuousOn (hc a1 b1).continuousOn
  · intro t ht
    apply plasmaSlope_monotone hk
    exact add_le_add (mul_le_mul_of_nonneg_left ha.le ht.1.le)
      (mul_le_mul_of_nonneg_left hb.le (sub_nonneg.mpr ht.2))
  · rcases hactive with hapos | hbpos
    · refine ⟨1, by constructor <;> norm_num, ?_⟩
      simpa only [one_mul, sub_self, zero_mul, add_zero] using plasmaSlope_lt hk hapos ha
    · refine ⟨0, by constructor <;> norm_num, ?_⟩
      simpa only [zero_mul, sub_zero, one_mul, zero_add] using plasmaSlope_lt hk hbpos hb

/-- Past both actual positivity thresholds the continuous coefficient is zero. -/
theorem plasmaDividedDifference_eq_zero_of_nonpos {kappa a b : ℝ}
    (hk : 1 < kappa) (ha : a ≤ 0) (hb : b ≤ 0) :
    plasmaDividedDifference kappa a b = 0 := by
  have hz : plasmaDividedDifference kappa 0 0 = 0 := by
    rw [plasmaDividedDifference_diagonal]
    simp only [plasmaSlope, max_self,
      Real.zero_rpow (by linarith : kappa - 1 ≠ 0), mul_zero]
  have hle := plasmaDividedDifference_mono hk ha hb
  rw [hz] at hle
  exact le_antisymm hle (plasmaDividedDifference_nonneg hk a b)

def plasmaComparisonCoefficient (params : Parameters) (u v : Profile params.N)
    (x : Space params.N) : ℝ :=
  plasmaDividedDifference (plasmaExponent params.q)
    (centerMatchingAmplitude params u v *
      (potential params u (centerMatchingDilation params u v • x) - 1))
    (potential params v x - 1)

/-- The actual original nonlinear source is the continuous coefficient times its trace difference. -/
theorem plasmaComparisonCoefficient_mul_trace {params : Parameters}
    (hp : OriginalSlice params) (u v : Profile params.N) (x : Space params.N) :
    plasmaComparisonCoefficient params u v x * plasmaComparisonTrace params u v x =
      plasmaComparisonSource params u v x := by
  simpa only [plasmaComparisonCoefficient, plasmaComparisonTrace, plasmaComparisonSource,
    plasmaNonlinearity] using plasmaDividedDifference_mul_sub hp.exponent_gt_one
      (centerMatchingAmplitude params u v *
        (potential params u (centerMatchingDilation params u v • x) - 1))
      (potential params v x - 1)

/-- Every original coefficient is nonnegative, with the strict exponent derived from the original slice. -/
theorem plasmaComparisonCoefficient_nonneg {params : Parameters}
    (hp : OriginalSlice params) (u v : Profile params.N) (x : Space params.N) :
    0 ≤ plasmaComparisonCoefficient params u v x :=
  plasmaDividedDifference_nonneg hp.exponent_gt_one _ _

set_option maxHeartbeats 6000000 in
/-- Actual original C1 potentials give the global continuous coefficient, including equal values. -/
theorem ground_plasmaComparisonCoefficient_continuous {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v) :
    Continuous (plasmaComparisonCoefficient params u v) := by
  have hU := (ground_potential_contDiff_one hp w hu).continuous
  have hV := (ground_potential_contDiff_one hp z hv).continuous
  have hA : Continuous (fun x : Space params.N => centerMatchingAmplitude params u v *
      (potential params u (centerMatchingDilation params u v • x) - 1)) :=
    continuous_const.mul ((hU.comp (continuous_const_smul
      (centerMatchingDilation params u v))).sub continuous_const)
  have hB : Continuous (fun x : Space params.N => potential params v x - 1) :=
    hV.sub continuous_const
  have hcomp := (plasmaDividedDifference_continuous (kappa := plasmaExponent params.q)
    hp.exponent_gt_one).comp (hA.prodMk hB)
  exact hcomp.congr fun x => by
    simp only [plasmaComparisonCoefficient, Function.comp_def]

private theorem original_comparison_trace_levels_strictAnti {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    StrictAntiOn (fun r : ℝ => centerMatchingAmplitude params u v *
      (potential params u (centerMatchingDilation params u v • (r • theta)) - 1)) (Ici 0) ∧
    StrictAntiOn (fun r : ℝ => potential params v (r • theta) - 1) (Ici 0) := by
  have hl := centerMatchingAmplitude_pos hp w z hu hv
  have hm := centerMatchingDilation_pos hp w z hu hv
  have hU := TfcTf000.P2Mass.ground_potential_strictAntiOn_general hu w htheta
  have hV := TfcTf000.P2Mass.ground_potential_strictAntiOn_general hv z htheta
  constructor
  · intro a ha b hb hab
    have ha0 : 0 ≤ a := mem_Ici.mp ha
    have hb0 : 0 ≤ b := mem_Ici.mp hb
    have horder := hU (mul_nonneg hm.le ha0) (mul_nonneg hm.le hb0)
      (mul_lt_mul_of_pos_left hab hm)
    simpa only [smul_smul] using mul_lt_mul_of_pos_left (sub_lt_sub_right horder 1) hl
  · intro a ha b hb hab
    exact sub_lt_sub_right (hV ha hb hab) 1

/-- All original centered ground inputs derive radial coefficient monotonicity; no order is assumed. -/
theorem ground_plasmaComparisonCoefficient_antitoneOn {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) :
    AntitoneOn (fun r : ℝ => plasmaComparisonCoefficient params u v (r • theta)) (Ici 0) := by
  obtain ⟨hA, hB⟩ := original_comparison_trace_levels_strictAnti hp w z hu hv htheta
  intro a ha b hb hab
  rcases lt_or_eq_of_le hab with hlt | rfl
  · exact plasmaDividedDifference_mono hp.exponent_gt_one (hA ha hb hlt).le (hB ha hb hlt).le
  · exact le_rfl

/-- Strict radial decrease on the actual active part pays the coefficient ingredient used for N1. -/
theorem ground_plasmaComparisonCoefficient_lt_of_active {params : Parameters}
    (hp : OriginalSlice params) {u v : Profile params.N}
    (w : WeakRadialWitness u) (z : WeakRadialWitness v)
    (hu : IsGroundState params u) (hv : IsGroundState params v)
    {theta : Space params.N} (htheta : ‖theta‖ = 1) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a < b)
    (hactive : 0 < centerMatchingAmplitude params u v *
        (potential params u (centerMatchingDilation params u v • (b • theta)) - 1) ∨
      0 < potential params v (b • theta) - 1) :
    plasmaComparisonCoefficient params u v (b • theta) <
      plasmaComparisonCoefficient params u v (a • theta) := by
  obtain ⟨hA, hB⟩ := original_comparison_trace_levels_strictAnti hp w z hu hv htheta
  exact plasmaDividedDifference_lt_active hp.exponent_gt_one (hA ha hb hab) (hB ha hb hab) hactive

end TfcTf000.P2Fractional
