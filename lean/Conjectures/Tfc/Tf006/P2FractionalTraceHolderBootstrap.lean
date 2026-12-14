import Conjectures.Tfc.Tf006.P2FractionalTraceIncrementConsumer
import Conjectures.Tfc.Tf006.P2FractionalTraceWeightedIncrement
import Conjectures.Tfc.Tf006.P2FractionalTraceNonlinearity
import Mathlib.Data.Nat.Order.Lemmas
import Mathlib.Tactic

-- Ported from the official TFC Apache-2.0 4.32.1 reference archive
-- (commit 243c7a8980cd5688cb28803d8a461ec88d290945) to the 4.36.0 toolchain.

/-!
# A genuine original-ground nonlinear Holder bootstrap in the singular branch

F044 / TF006, the consumed CHMV/CGHMV trace-regularity route. Bounded
original density starts the iteration. A true finite cancelled Riesz
increment supplies each gain, and the actual nonlinear equation preserves
it. Finite threshold crossing is proved, not assumed of an original ground.
The output is a density exponent strictly above 1-alpha and below 1.
Actual trace C1/beta, averaging and Hamiltonian remain separate consumers.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

/-- A literal uniform real-power modulus; exponent zero records a bounded difference. -/
def HasUniformPowerModulus {N : ℕ} (f : Profile N) (beta : ℝ) : Prop :=
  ∃ H : ℝ, 0 ≤ H ∧ ∀ x y : Space N, ‖f x - f y‖ ≤ H * ‖x - y‖ ^ beta

private theorem uniformPowerModulus_zero_of_bounded {N : ℕ} {f : Profile N} {K : ℝ}
    (hK : 0 ≤ K) (hbound : ∀ x, ‖f x‖ ≤ K) : HasUniformPowerModulus f 0 := by
  refine ⟨2 * K, by linarith, fun x y => ?_⟩
  simp only [Real.rpow_zero, mul_one]
  exact (norm_sub_le (f x) (f y)).trans (by linarith [hbound x, hbound y])

private theorem uniformPowerModulus_downgrade {N : ℕ} {f : Profile N}
    {beta gamma K : ℝ} (hf : HasUniformPowerModulus f gamma) (hK : 0 ≤ K)
    (hbound : ∀ x, ‖f x‖ ≤ K) (hb : 0 ≤ beta) (hbg : beta ≤ gamma) :
    HasUniformPowerModulus f beta := by
  obtain ⟨H, hH, hh⟩ := hf
  refine ⟨H + 2 * K, by linarith, fun x y => ?_⟩
  by_cases hr : ‖x - y‖ ≤ 1
  · calc
      _ ≤ H * ‖x - y‖ ^ gamma := hh x y
      _ ≤ H * ‖x - y‖ ^ beta := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hr hb hbg) hH
      _ ≤ (H + 2 * K) * ‖x - y‖ ^ beta := mul_le_mul_of_nonneg_right
        (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)
  · have hr1 : 1 ≤ ‖x - y‖ := (lt_of_not_ge hr).le
    calc
      _ ≤ 2 * K := (norm_sub_le (f x) (f y)).trans (by linarith [hbound x, hbound y])
      _ ≤ (2 * K) * ‖x - y‖ ^ beta := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.one_le_rpow hr1 hb) (by linarith : 0 ≤ 2 * K)
      _ ≤ (H + 2 * K) * ‖x - y‖ ^ beta := mul_le_mul_of_nonneg_right
        (by linarith) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Conditional gain helper: the original consumer below produces its density input. -/
theorem ground_potential_holder_gain {params : Parameters} {u : Profile params.N}
    (w : WeakRadialWitness u) (hu : IsGroundState params u) (hp2 : params.p = 2)
    {beta : ℝ} (hb : 0 ≤ beta) (hab : params.alpha + beta < 1)
    (hdensity : HasUniformPowerModulus (plasmaDensity (params := params) w) beta) :
    HasUniformPowerModulus (potential params u) (params.alpha + beta) := by
  obtain ⟨H, hH, hmod⟩ := hdensity
  have ha1 : params.alpha < 1 := by linarith
  have hweighted := weightedRieszKernelIncrement_finite_bound
    (Nat.succ_le_iff.mpr hu.isAdmissible.N_pos) hu.isAdmissible.alpha_pos
    hu.isAdmissible.alpha_lt_N hb hab
  let C : ℝ := traceWeightedIncrementCoefficient params.N params.alpha beta
  refine ⟨H * C, mul_nonneg hH hweighted.1.le, fun x y => ?_⟩
  have hc := ground_potential_increment_finite_identity w hu hp2 ha1 y (x - y)
  have hw := hweighted.2 (x - y)
  let F : Space params.N → ℝ := fun z => rieszKernelIncrement params.N params.alpha (x - y) z *
    (plasmaDensity (params := params) w (y - z) - plasmaDensity (params := params) w y)
  have hF : Integrable F (lebesgue params.N) := hc.1
  have hval : potential params u x - potential params u y =
      ∫ z, F z ∂lebesgue params.N := by
    have hv := hc.2
    rw [show y + (x - y) = x by abel] at hv
    exact hv
  have hbound : ∀ z, ‖F z‖ ≤ H * weightedRieszKernelIncrement params.N params.alpha beta (x - y) z := by
    intro z
    have hm := hmod (y - z) y
    rw [show (y - z) - y = -z by abel, norm_neg] at hm
    change ‖rieszKernelIncrement params.N params.alpha (x - y) z *
      (plasmaDensity (params := params) w (y - z) - plasmaDensity (params := params) w y)‖ ≤ _
    rw [norm_mul]
    calc
      _ ≤ ‖rieszKernelIncrement params.N params.alpha (x - y) z‖ * (H * ‖z‖ ^ beta) :=
        mul_le_mul_of_nonneg_left hm (norm_nonneg _)
      _ = _ := by unfold weightedRieszKernelIncrement; ring
  have hG : Integrable (fun z => H * weightedRieszKernelIncrement params.N params.alpha beta (x - y) z)
      (lebesgue params.N) := hw.1.const_mul H
  calc
    _ = ‖∫ z, F z ∂lebesgue params.N‖ := by rw [hval]
    _ ≤ ∫ z, ‖F z‖ ∂lebesgue params.N := norm_integral_le_integral_norm F
    _ ≤ ∫ z, H * weightedRieszKernelIncrement params.N params.alpha beta (x - y) z
        ∂lebesgue params.N := integral_mono hF.norm hG hbound
    _ = H * (∫ z, weightedRieszKernelIncrement params.N params.alpha beta (x - y) z
        ∂lebesgue params.N) := integral_const_mul H _
    _ ≤ H * (C * ‖x - y‖ ^ (params.alpha + beta)) := mul_le_mul_of_nonneg_left hw.2 hH
    _ = _ := by ring

/-- The original nonlinear source preserves each genuinely attained potential modulus. -/
theorem ground_plasmaDensity_holder_of_potential_holder {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) {beta : ℝ}
    (hV : HasUniformPowerModulus (potential params u) beta) :
    HasUniformPowerModulus (plasmaDensity (params := params) w) beta := by
  obtain ⟨H, hH, hmod⟩ := hV
  obtain ⟨L, hL, hnonlin⟩ := ground_plasmaDensity_modulus_bound hp w hu
  refine ⟨L * H, mul_nonneg hL.le hH, fun x y => ?_⟩
  calc
    _ ≤ L * ‖potential params u x - potential params u y‖ := hnonlin x y
    _ ≤ L * (H * ‖x - y‖ ^ beta) := mul_le_mul_of_nonneg_left (hmod x y) hL.le
    _ = _ := by ring

/-- Every original singular-branch ground derives a source exponent beyond the derivative threshold. -/
theorem ground_plasmaDensity_holder_above_threshold {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) (ha1 : params.alpha < 1) :
    ∃ beta : ℝ, 1 - params.alpha < beta ∧ beta < 1 ∧
      HasUniformPowerModulus (plasmaDensity (params := params) w) beta := by
  have ha : 0 < params.alpha := hp.isAdmissible.alpha_pos
  let epsilon : ℝ := params.alpha / 2
  have hepsilon : 0 < epsilon := by dsimp [epsilon]; linarith
  obtain ⟨K, hK, hbound⟩ := plasmaDensity_pointwise_bound w hu hp.p_eq_two
  have hzero : HasUniformPowerModulus (plasmaDensity (params := params) w) 0 :=
    uniformPowerModulus_zero_of_bounded hK hbound
  have hiter : ∀ n : ℕ, (n : ℝ) * epsilon < 1 - params.alpha →
      HasUniformPowerModulus (plasmaDensity (params := params) w) ((n : ℝ) * epsilon) := by
    intro n
    induction n with
    | zero =>
      intro hn
      simpa only [Nat.cast_zero, zero_mul] using hzero
    | succ n ih =>
      intro hn
      have hnprev : (n : ℝ) * epsilon < 1 - params.alpha := by
        rw [Nat.cast_succ, add_mul, one_mul] at hn
        linarith
      have hn0 : 0 ≤ (n : ℝ) * epsilon := mul_nonneg (Nat.cast_nonneg _) hepsilon.le
      have hg := ground_potential_holder_gain w hu hp.p_eq_two hn0
        (by linarith : params.alpha + (n : ℝ) * epsilon < 1) (ih hnprev)
      have hd := ground_plasmaDensity_holder_of_potential_holder hp w hu hg
      apply uniformPowerModulus_downgrade hd hK hbound
        (mul_nonneg (Nat.cast_nonneg _) hepsilon.le)
      rw [Nat.cast_succ, add_mul, one_mul]
      have he : epsilon = params.alpha / 2 := rfl
      linarith
  have hcover : ∃ n : ℕ, 1 - params.alpha ≤ (n : ℝ) * epsilon := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 - params.alpha) / epsilon)
    exact ⟨n, ((div_lt_iff₀ hepsilon).mp hn).le⟩
  have hnotzero : ¬(1 - params.alpha ≤ ((0 : ℕ) : ℝ) * epsilon) := by
    simpa only [Nat.cast_zero, zero_mul] using not_le.mpr (sub_pos.mpr ha1)
  obtain ⟨n, hn, hnstep⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hnotzero hcover
  have hnlt : (n : ℝ) * epsilon < 1 - params.alpha := lt_of_not_ge hn
  have hn0 : 0 ≤ (n : ℝ) * epsilon := mul_nonneg (Nat.cast_nonneg _) hepsilon.le
  have hg := ground_potential_holder_gain w hu hp.p_eq_two hn0
    (by linarith : params.alpha + (n : ℝ) * epsilon < 1) (hiter n hnlt)
  have hd := ground_plasmaDensity_holder_of_potential_holder hp w hu hg
  refine ⟨(n : ℝ) * epsilon + params.alpha, ?_, by linarith, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hnstep
    have he : epsilon = params.alpha / 2 := rfl
    linarith
  · rw [add_comm params.alpha ((n : ℝ) * epsilon)] at hd
    exact hd

end TfcTf000.P2Fractional
