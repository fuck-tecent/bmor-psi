import Conjectures.Tfc.Tf010.P2FractionalDensity
import Conjectures.Tfc.Tf010.P2FractionalTraceKernelIncrement
import Conjectures.Tfc.Tf010.P2FractionalTraceWeightedIncrement
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Order.Lemmas
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# The actual finite original potential increment with density cancellation

F044 / TF006, the source nonlinear trace bootstrap. Genuine original row
L1 and Haar change of variables precede the increment identity. The actual
bounded density and finite full-kernel cancellation pay the subtracted
point value. This is not a Holder conclusion or a trace regularity premise.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace TfcTf000.P2Fractional

open RadialBoundary

private theorem ground_translated_riesz_row_integrable {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp2 : params.p = 2) (x h : Space params.N) :
    Integrable (fun z => rieszKernel params.N params.alpha (z + h) *
      plasmaDensity (params := params) w (x - z)) (lebesgue params.N) := by
  letI : (lebesgue params.N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  refine ((ground_potential_row_plasmaDensity w hu hp2 (x + h)).comp_sub_left x).congr ?_
  apply Eventually.of_forall
  intro z
  dsimp only
  rw [show x + h - (x - z) = z + h by abel]

private theorem ground_potential_eq_translated_row {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp2 : params.p = 2) (x h : Space params.N) :
    potential params u (x + h) =
      ∫ z, rieszKernel params.N params.alpha (z + h) *
        plasmaDensity (params := params) w (x - z) ∂lebesgue params.N := by
  letI : (lebesgue params.N).IsAddHaarMeasure := by unfold lebesgue; infer_instance
  rw [ground_potential_eq_plasmaDensity_convolution w hu hp2 (x + h)]
  calc
    _ = ∫ z, rieszKernel params.N params.alpha (x + h - (x - z)) *
        plasmaDensity (params := params) w (x - z) ∂lebesgue params.N :=
      (integral_sub_left_eq_self (fun z => rieszKernel params.N params.alpha (x + h - z) *
        plasmaDensity (params := params) w z) (lebesgue params.N) x).symm
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      dsimp only
      rw [show x + h - (x - z) = z + h by abel]

/-- Every original ground has the true finite cancelled increment in the singular branch. -/
theorem ground_potential_increment_finite_identity {params : Parameters}
    {u : Profile params.N} (w : WeakRadialWitness u) (hu : IsGroundState params u)
    (hp2 : params.p = 2) (ha1 : params.alpha < 1) (x h : Space params.N) :
    Integrable (fun z => rieszKernelIncrement params.N params.alpha h z *
      (plasmaDensity (params := params) w (x - z) - plasmaDensity (params := params) w x))
        (lebesgue params.N) ∧
      potential params u (x + h) - potential params u x =
        ∫ z, rieszKernelIncrement params.N params.alpha h z *
          (plasmaDensity (params := params) w (x - z) - plasmaDensity (params := params) w x)
            ∂lebesgue params.N := by
  let rho := plasmaDensity (params := params) w
  let D := rieszKernelIncrement params.N params.alpha h
  have hc := rieszKernelIncrement_finite_cancellation
    (Nat.succ_le_iff.mpr hu.isAdmissible.N_pos) hu.isAdmissible.alpha_pos
    hu.isAdmissible.alpha_lt_N ha1 h
  have hD : Integrable D (lebesgue params.N) := hc.1
  obtain ⟨K, hK, hbound⟩ := plasmaDensity_pointwise_bound w hu hp2
  have hrhom : AEStronglyMeasurable (fun z : Space params.N => rho (x - z))
      (lebesgue params.N) :=
    ((plasmaDensity_continuous w hu hp2).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hI : Integrable (fun z => D z * rho (x - z)) (lebesgue params.N) := by
    apply (hD.norm.const_mul K).mono' (hD.aestronglyMeasurable.mul hrhom)
    apply Eventually.of_forall
    intro z
    change ‖D z * rho (x - z)‖ ≤ K * ‖D z‖
    rw [norm_mul]
    calc
      _ ≤ ‖D z‖ * K := mul_le_mul_of_nonneg_left (hbound (x - z)) (norm_nonneg _)
      _ = K * ‖D z‖ := mul_comm _ _
  have hC : Integrable (fun z => D z * rho x) (lebesgue params.N) := hD.mul_const (rho x)
  have hfinite : Integrable (fun z => D z * (rho (x - z) - rho x)) (lebesgue params.N) := by
    apply (hI.sub hC).congr
    apply Eventually.of_forall
    intro z
    change D z * rho (x - z) - D z * rho x = D z * (rho (x - z) - rho x)
    ring
  refine ⟨hfinite, ?_⟩
  have hrow1 := ground_translated_riesz_row_integrable w hu hp2 x h
  have hrow0 : Integrable (fun z => rieszKernel params.N params.alpha z * rho (x - z))
      (lebesgue params.N) := by
    simpa only [add_zero] using ground_translated_riesz_row_integrable w hu hp2 x 0
  have hpot0 : potential params u x =
      ∫ z, rieszKernel params.N params.alpha z * rho (x - z) ∂lebesgue params.N := by
    simpa only [add_zero] using ground_potential_eq_translated_row w hu hp2 x 0
  calc
    _ = ∫ z, D z * rho (x - z) ∂lebesgue params.N := by
      rw [ground_potential_eq_translated_row w hu hp2 x h, hpot0, ← integral_sub hrow1 hrow0]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      dsimp only [D, rieszKernelIncrement, rho]
      ring
    _ = ∫ z, (D z * rho (x - z) - D z * rho x) ∂lebesgue params.N := by
      rw [integral_sub hI hC, integral_mul_const, hc.2, zero_mul, sub_zero]
    _ = _ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro z
      dsimp only
      ring

end TfcTf000.P2Fractional
end
end


section

/-!
# The original bounded nonlinear trace equation preserves a Holder modulus

F044 / TF006. The original potential bound and kappa>1 are proved inputs.
The literal positive-part source is Lipschitz on the actual attained range.
No potential Holder condition or stronger boundary smoothness is assumed.
-/

noncomputable section
open Set

namespace TfcTf000.P2Fractional

open RadialBoundary

private theorem nonnegative_rpow_modulus {B p a b : ℝ} (hp : 1 ≤ p)
    (ha : a ∈ Icc 0 B) (hb : b ∈ Icc 0 B) :
    ‖b ^ p - a ^ p‖ ≤ (p * B ^ (p - 1)) * ‖b - a‖ := by
  have hd : ∀ t ∈ Icc 0 B, HasDerivWithinAt (fun r : ℝ => r ^ p)
      (p * t ^ (p - 1)) (Icc 0 B) t := by
    intro t ht
    exact (Real.hasDerivAt_rpow_const (Or.inr hp)).hasDerivWithinAt
  have hbound : ∀ t ∈ Icc 0 B, ‖p * t ^ (p - 1)‖ ≤ p * B ^ (p - 1) := by
    intro t ht
    rw [norm_mul, Real.norm_of_nonneg (by linarith : 0 ≤ p),
      Real.norm_of_nonneg (Real.rpow_nonneg ht.1 _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1 ht.2 (by linarith))
      (by linarith)
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound
    (convex_Icc 0 B) ha hb

/-- Every original strict q<4 ground pays the actual nonlinear modulus transfer. -/
theorem ground_plasmaDensity_modulus_bound {params : Parameters}
    (hp : OriginalSlice params) {u : Profile params.N} (w : WeakRadialWitness u)
    (hu : IsGroundState params u) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y : Space params.N,
      ‖plasmaDensity (params := params) w x - plasmaDensity (params := params) w y‖ ≤
        L * ‖potential params u x - potential params u y‖ := by
  let p : ℝ := plasmaExponent params.q
  let B : ℝ := potential params u 0 + 1
  have hp1 : 1 < p := hp.exponent_gt_one
  have hV0 : 0 < potential params u 0 := hu.isSolution.potential_pos hp.isAdmissible 0
  have hB : 0 < B := by dsimp [B]; linarith
  let L : ℝ := p * B ^ (p - 1)
  have hL : 0 < L := mul_pos (by linarith) (Real.rpow_pos_of_pos hB _)
  refine ⟨L, hL, fun x y => ?_⟩
  have hVx : potential params u x ≤ potential params u 0 :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
      ground_potential_bound_by_center w hu x)
  have hVy : potential params u y ≤ potential params u 0 :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using
      ground_potential_bound_by_center w hu y)
  have hx : max (potential params u x - 1) 0 ∈ Icc (0 : ℝ) B :=
    ⟨le_max_right _ _, max_le (by dsimp [B]; linarith) hB.le⟩
  have hy : max (potential params u y - 1) 0 ∈ Icc (0 : ℝ) B :=
    ⟨le_max_right _ _, max_le (by dsimp [B]; linarith) hB.le⟩
  have hmax : ‖max (potential params u x - 1) 0 - max (potential params u y - 1) 0‖ ≤
      ‖potential params u x - potential params u y‖ := by
    have h := abs_max_sub_max_le_abs (potential params u x - 1) (potential params u y - 1) 0
    rw [show (potential params u x - 1) - (potential params u y - 1) =
      potential params u x - potential params u y by ring] at h
    simpa only [Real.norm_eq_abs] using h
  rw [plasmaDensity_eq_positivePart w hu hp.p_eq_two x,
    plasmaDensity_eq_positivePart w hu hp.p_eq_two y]
  exact (nonnegative_rpow_modulus hp1.le hy hx).trans
    (mul_le_mul_of_nonneg_left hmax hL.le)

end TfcTf000.P2Fractional
end
end


section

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
end
end
