import Conjectures.Tfc.Tf028.CriticalLogHolderPotential
import Mathlib.Algebra.Order.Group.MinMax
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

/-!
# Actual density Holder regularity for every original beta>1

F045 / TF028, original Section 4 after (4.4). At k<=1 the genuine
concave-power difference law is used, including the zero boundary.
At k>=1 an actual bounded-range derivative proves a Lipschitz law.
The source positive-part formula and derived range then give exponent
min(1,k)/2 strictly below min(1,k). No density C1 assertion is made at
the support edge; potential C1 and its N=1 cancellation remain separate.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalLog

/-- Both original power ranges are paid, including zero bases and M=0.
The target modulus is a conclusion of concavity or the actual derivative. -/
theorem bounded_nonnegative_power_modulus {k M : ℝ} (hk : 0 < k) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ,
      0 ≤ a → a ≤ M → 0 ≤ b → b ≤ M →
        |a ^ k - b ^ k| ≤ C * |a - b| ^ (min 1 k) := by
  by_cases hk1 : k ≤ 1
  · refine ⟨1, by norm_num, ?_⟩
    intro a b ha _haM hb _hbM
    rw [min_eq_right hk1, one_mul]
    exact nonnegative_rpow_difference_le hk.le hk1 ha hb
  · have h1k : 1 ≤ k := (lt_of_not_ge hk1).le
    let C : ℝ := k * M ^ (k - 1)
    have hC : 0 ≤ C := mul_nonneg hk.le (Real.rpow_nonneg hM _)
    have hderivative : ∀ x ∈ Icc (0 : ℝ) M,
        HasDerivWithinAt (fun z : ℝ => z ^ k) (k * x ^ (k - 1)) (Icc 0 M) x := by
      intro x _hx
      exact (Real.hasDerivAt_rpow_const (Or.inr h1k)).hasDerivWithinAt
    have hderivativeBound : ∀ x ∈ Icc (0 : ℝ) M, ‖k * x ^ (k - 1)‖ ≤ C := by
      intro x hx
      have hp : 0 ≤ x ^ (k - 1) := Real.rpow_nonneg hx.1 _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hk.le hp)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hx.1 hx.2 (sub_nonneg.mpr h1k)) hk.le
    refine ⟨C, hC, ?_⟩
    intro a b ha haM hb hbM
    have h := (convex_Icc (0 : ℝ) M).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderivative hderivativeBound (show b ∈ Icc (0 : ℝ) M from ⟨hb, hbM⟩)
      (show a ∈ Icc (0 : ℝ) M from ⟨ha, haM⟩)
    simpa only [Real.norm_eq_abs, min_eq_left h1k, Real.rpow_one] using h

/-- The complete literal let-conclusion is frozen with the source. The
positive part and its bounded range are derived internally from maximality. -/
theorem IsGlobalMaximizer.logContinuousRepresentative_holder
    {N : ℕ} (hN : 1 ≤ N) {beta : ℝ} (hb : 1 < beta) {rho : Profile N}
    (hmax : IsGlobalMaximizer N beta rho) :
    let eta := logContinuousRepresentative N beta rho
    ∃ gamma : ℝ, 0 < gamma ∧ gamma < min 1 (1 / (beta - 1)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Space N, |eta x - eta y| ≤ C * ‖x - y‖ ^ gamma := by
  let eta : Profile N := logContinuousRepresentative N beta rho
  let k : ℝ := 1 / (beta - 1)
  let theta : ℝ := min 1 k
  let c : ℝ := logMu N beta * beta
  let Q : Profile N := fun x => max 0
    ((2 * logPotential eta x - logEulerLambda N beta eta) / c)
  let B : ℝ := max 1 (max 0
    ((2 * kernelRowConstant beta (nearLogKernel N) - logEulerLambda N beta eta) / c))
  have hk : 0 < k := one_div_pos.mpr (sub_pos.mpr hb)
  have htheta : 0 < theta := lt_min (by norm_num) hk
  have hc : 0 < c := mul_pos (logMu_pos hN hb) (zero_lt_one.trans hb)
  have hB : 0 ≤ B := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hdata := hmax.logContinuousRepresentative_data hN hb
  have hmeta : IsGlobalMaximizer N beta eta := hdata.2.1
  have hformula (x : Space N) : eta x = Q x ^ k := hdata.2.2.2.2.2 x
  have hQnonnegative (x : Space N) : 0 ≤ Q x := le_max_left _ _
  have hQbound (x : Space N) : Q x ≤ B := by
    have hT : logPotential eta x ≤ kernelRowConstant beta (nearLogKernel N) :=
      (hmeta.1.logPotential_data hN hb hmeta.2.1).2.2.2 x
    have hquotient : (2 * logPotential eta x - logEulerLambda N beta eta) / c ≤
        (2 * kernelRowConstant beta (nearLogKernel N) - logEulerLambda N beta eta) / c := by
      apply (div_le_div_iff_of_pos_right hc).mpr
      linarith only [hT]
    exact (max_le_max le_rfl hquotient).trans (le_max_right _ _)
  obtain ⟨CP, hCP, hpotential⟩ := hmax.logContinuousRepresentative_potential_holder hN hb
  obtain ⟨CQ, hCQ, hpower⟩ := bounded_nonnegative_power_modulus hk hB
  let A : ℝ := (2 / c) * CP
  have hA : 0 ≤ A := mul_nonneg (div_nonneg (by norm_num) hc.le) hCP
  have hQdifference (x y : Space N) : |Q x - Q y| ≤ A * ‖x - y‖ ^ (1 / 2 : ℝ) := by
    let qx : ℝ := (2 * logPotential eta x - logEulerLambda N beta eta) / c
    let qy : ℝ := (2 * logPotential eta y - logEulerLambda N beta eta) / c
    have hscalar : qx - qy = (2 / c) * (logPotential eta x - logPotential eta y) := by
      dsimp only [qx, qy]
      field_simp [hc.ne'] <;> ring
    have hfactor : 0 ≤ 2 / c := div_nonneg (by norm_num) hc.le
    calc
      |Q x - Q y| = |max qx 0 - max qy 0| := by
        change |max 0 qx - max 0 qy| = _
        rw [max_comm 0 qx, max_comm 0 qy]
      _ ≤ |qx - qy| := abs_max_sub_max_le_abs qx qy 0
      _ = (2 / c) * |logPotential eta x - logPotential eta y| := by
        rw [hscalar, abs_mul, abs_of_nonneg hfactor]
      _ ≤ (2 / c) * (CP * ‖x - y‖ ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hpotential x y) hfactor
      _ = A * ‖x - y‖ ^ (1 / 2 : ℝ) := by dsimp only [A]; ring
  let gamma : ℝ := (1 / 2 : ℝ) * theta
  let C : ℝ := CQ * A ^ theta
  have hgamma : 0 < gamma := mul_pos (by norm_num) htheta
  have hgammaTheta : gamma < theta := by dsimp only [gamma]; linarith only [htheta]
  have hC : 0 ≤ C := mul_nonneg hCQ (Real.rpow_nonneg hA _)
  refine ⟨gamma, hgamma, hgammaTheta, C, hC, ?_⟩
  intro x y
  have hconcave : |eta x - eta y| ≤ CQ * |Q x - Q y| ^ theta := by
    rw [hformula x, hformula y]
    exact hpower (Q x) (Q y) (hQnonnegative x) (hQbound x) (hQnonnegative y) (hQbound y)
  calc
    |eta x - eta y| ≤ CQ * |Q x - Q y| ^ theta := hconcave
    _ ≤ CQ * (A * ‖x - y‖ ^ (1 / 2 : ℝ)) ^ theta :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) (hQdifference x y) htheta.le) hCQ
    _ = C * ‖x - y‖ ^ gamma := by
      rw [Real.mul_rpow hA (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg (x - y))]
      dsimp only [C, gamma]
      ring

end TfcTf000.CriticalLog
