import Conjectures.Tfc.Tf010.AlphaZeroCorrelation
import Conjectures.Tfc.Tf010.AlphaZeroCriticalCorrelation
import Conjectures.Tfc.Tf010.AlphaZeroCriticalFarConvergence
import Conjectures.Tfc.Tf010.CriticalProfileFar
import Conjectures.Tfc.Tf010.CriticalProfileFiniteAlpha
import Conjectures.Tfc.Tf010.CriticalProfileRadialCompactness
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LiminfLimsup

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual small-core mass and weak L2 pairing

F042 / TF029, Sections 3 and 4. Absolute continuity of a fixed L2 test's
mass on shrinking balls is proved by actual dominated convergence, with
the origin null for every N >= 1. Cauchy--Schwarz and the actual core /
exterior decomposition then prove weak pairing convergence from the paid
exterior error limits and the common original L2 bound. Weak convergence
is a CONCLUSION, not a supplied compactness or concentration premise.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

def coreL2Mass {N : ℕ} (delta : ℝ) (f : Profile N) : ℝ :=
  massL2 ((Metric.closedBall (0 : Space N) delta).indicator f)

def exteriorL2Mass {N : ℕ} (delta : ℝ) (f : Profile N) : ℝ :=
  massL2 ((exteriorSet N delta).indicator f)

def l2Pairing {N : ℕ} (f g : Profile N) : ℝ := ∫ x, f x * g x ∂lebesgue N

/-- Actual restriction can only decrease the nonnegative L2 integral. -/
theorem massL2_indicator_le {N : ℕ} {f : Profile N} (hf : MemLp f 2 (lebesgue N))
    {S : Set (Space N)} (hS : MeasurableSet S) : massL2 (S.indicator f) ≤ massL2 f := by
  have hi : Integrable (fun x => |f x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using hf.integrable_norm_pow (p := 2) (by decide)
  have hj : Integrable (fun x => |S.indicator f x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using
      (hf.indicator hS.nullMeasurableSet).integrable_norm_pow (p := 2) (by decide)
  apply integral_mono_ae hj hi
  filter_upwards with x
  by_cases hx : x ∈ S
  · simp only [indicator_of_mem hx, le_refl]
  · simp only [indicator_of_notMem hx, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sq_nonneg _

/-- The common L2 bound for an error is paid from both actual integrals. -/
theorem massL2_sub_le_twice {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) :
    massL2 (f - g) ≤ 2 * massL2 f + 2 * massL2 g := by
  have hi : Integrable (fun x => |f x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using hf.integrable_norm_pow (p := 2) (by decide)
  have hj : Integrable (fun x => |g x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using hg.integrable_norm_pow (p := 2) (by decide)
  have hd : Integrable (fun x => |f x - g x| ^ 2) (lebesgue N) := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using
      (hf.sub hg).integrable_norm_pow (p := 2) (by decide)
  calc
    _ ≤ ∫ x, 2 * |f x| ^ 2 + 2 * |g x| ^ 2 ∂lebesgue N := by
      apply integral_mono_ae hd ((hi.const_mul 2).add (hj.const_mul 2))
      filter_upwards with x
      change |f x - g x| ^ 2 ≤ 2 * |f x| ^ 2 + 2 * |g x| ^ 2
      simp only [sq_abs]
      nlinarith [sq_nonneg (f x + g x)]
    _ = _ := by
      rw [integral_add (hi.const_mul 2) (hj.const_mul 2), integral_const_mul, integral_const_mul]
      rfl

/-- Actual absolute continuity at the null origin, for EVERY fixed L2 test. -/
theorem coreL2Mass_tendsto_zero {N : ℕ} (hN : 1 ≤ N) {g : Profile N}
    (hg : MemLp g 2 (lebesgue N)) :
    Tendsto (fun delta : ℝ => coreL2Mass delta g) (𝓝[>] 0) (𝓝 0) := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  let F : ℝ → Profile N := fun delta =>
    (Metric.closedBall (0 : Space N) delta).indicator (fun x => |g x| ^ 2)
  have hpow : AEStronglyMeasurable (fun x => |g x| ^ 2) (lebesgue N) := by
    apply (hg.aestronglyMeasurable.norm.pow 2).congr
    filter_upwards with x
    change ‖g x‖ ^ (2 : ℕ) = |g x| ^ (2 : ℕ)
    rw [Real.norm_eq_abs]
  have hF : ∀ᶠ delta : ℝ in 𝓝[>] 0, AEStronglyMeasurable (F delta) (lebesgue N) :=
    Eventually.of_forall fun delta => hpow.indicator measurableSet_closedBall
  have hi : Integrable (fun x => |g x| ^ 2) (lebesgue N) := by
    simpa only [Real.norm_eq_abs] using hg.integrable_norm_pow (p := 2) (by decide)
  have hbound : ∀ᶠ delta : ℝ in 𝓝[>] 0, ∀ᵐ x ∂lebesgue N, ‖F delta x‖ ≤ |g x| ^ 2 := by
    refine Eventually.of_forall fun delta => Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Metric.closedBall (0 : Space N) delta
    · simp only [F, indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (|g x| : ℝ)), le_refl]
    · simp only [F, indicator_of_notMem hx, norm_zero]
      exact sq_nonneg _
  have hne : ∀ᵐ x ∂lebesgue N, x ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  have hpoint : ∀ᵐ x ∂lebesgue N,
      Tendsto (fun delta : ℝ => F delta x) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    filter_upwards [hne] with x hxne
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hxne
    apply (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0)).congr'
    filter_upwards [(gt_mem_nhds hxpos).filter_mono nhdsWithin_le_nhds] with delta hdelta
    have hx : x ∉ Metric.closedBall (0 : Space N) delta := by
      simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hdelta
    simp only [F, indicator_of_notMem hx]
  have hlim := tendsto_integral_filter_of_dominated_convergence (fun x => |g x| ^ 2)
    hF hbound hi hpoint
  have heq (delta : ℝ) : coreL2Mass delta g = ∫ x, F delta x ∂lebesgue N := by
    unfold coreL2Mass massL2
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Metric.closedBall (0 : Space N) delta
    · simp only [F, indicator_of_mem hx]
    · simp only [F, indicator_of_notMem hx, abs_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  simpa only [← heq, integral_zero] using hlim

/-- Cauchy--Schwarz after the literal core/exterior split. The test is fixed;
only its small-core mass must vanish, not the sequence's core mass. -/
theorem pairing_core_exterior_bound {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (delta : ℝ) :
    |l2Pairing f g| ≤ massL2 f ^ ((1 : ℝ) / 2) * coreL2Mass delta g ^ ((1 : ℝ) / 2) +
      exteriorL2Mass delta f ^ ((1 : ℝ) / 2) * massL2 g ^ ((1 : ℝ) / 2) := by
  classical
  let S := Metric.closedBall (0 : Space N) delta
  let fc : Profile N := S.indicator f
  let gc : Profile N := S.indicator g
  let fe : Profile N := (exteriorSet N delta).indicator f
  have hS : MeasurableSet S := measurableSet_closedBall
  have hfc : MemLp fc 2 (lebesgue N) := hf.indicator hS.nullMeasurableSet
  have hgc : MemLp gc 2 (lebesgue N) := hg.indicator hS.nullMeasurableSet
  have hfe : MemLp fe 2 (lebesgue N) := hf.indicator (exteriorSet_measurable N delta).nullMeasurableSet
  have hi1 := AlphaZero.crossCorrelation_integrable hfc hgc (0 : Space N)
  have hi2 := AlphaZero.crossCorrelation_integrable hfe hg (0 : Space N)
  have hsplit : l2Pairing f g = AlphaZero.crossCorrelation fc gc 0 +
      AlphaZero.crossCorrelation fe g 0 := by
    unfold l2Pairing AlphaZero.crossCorrelation
    rw [← integral_add hi1 hi2]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.add_apply, sub_zero]
    by_cases hx : x ∈ S
    · have hext : x ∉ exteriorSet N delta := by
        simpa only [S, Metric.mem_closedBall, dist_zero_right, exteriorSet, mem_setOf_eq, not_lt] using hx
      simp only [fc, gc, fe, indicator_of_mem hx, indicator_of_notMem hext, zero_mul, add_zero]
    · have hext : x ∈ exteriorSet N delta := by
        simpa only [S, Metric.mem_closedBall, dist_zero_right, exteriorSet, mem_setOf_eq, not_le] using hx
      simp only [fc, gc, fe, indicator_of_notMem hx, indicator_of_mem hext, zero_mul, zero_add]
  have hcore : massL2 fc ≤ massL2 f := massL2_indicator_le hf hS
  have hroot := Real.rpow_le_rpow (massL2_nonneg fc) hcore (by norm_num : (0 : ℝ) ≤ 1 / 2)
  calc
    _ = |AlphaZero.crossCorrelation fc gc 0 + AlphaZero.crossCorrelation fe g 0| := by rw [hsplit]
    _ ≤ |AlphaZero.crossCorrelation fc gc 0| + |AlphaZero.crossCorrelation fe g 0| := abs_add_le _ _
    _ ≤ massL2 fc ^ ((1 : ℝ) / 2) * massL2 gc ^ ((1 : ℝ) / 2) +
        massL2 fe ^ ((1 : ℝ) / 2) * massL2 g ^ ((1 : ℝ) / 2) := by
      exact add_le_add (AlphaZero.crossCorrelation_abs_le hfc hgc 0) (AlphaZero.crossCorrelation_abs_le hfe hg 0)
    _ ≤ massL2 f ^ ((1 : ℝ) / 2) * massL2 gc ^ ((1 : ℝ) / 2) +
        massL2 fe ^ ((1 : ℝ) / 2) * massL2 g ^ ((1 : ℝ) / 2) := by
      exact add_le_add (mul_le_mul_of_nonneg_right hroot
        (Real.rpow_nonneg (massL2_nonneg gc) ((1 : ℝ) / 2))) (le_refl _)
    _ = _ := rfl

/-- Actual weak pairing convergence, derived without weak compactness. -/
theorem l2Pairing_tendsto_zero_of_exterior {N : ℕ} (hN : 1 ≤ N)
    {f : ℕ → Profile N} {g : Profile N} {B : ℝ}
    (hf : ∀ n, MemLp (f n) 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N))
    (hB : ∀ n, massL2 (f n) ≤ B)
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Mass delta (f n)) atTop (𝓝 0)) :
    Tendsto (fun n => l2Pairing (f n) g) atTop (𝓝 0) := by
  have hBnonneg : 0 ≤ B := (massL2_nonneg (f 0)).trans (hB 0)
  have hcore : Tendsto (fun delta : ℝ => B ^ ((1 : ℝ) / 2) *
      coreL2Mass delta g ^ ((1 : ℝ) / 2)) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      ((coreL2Mass_tendsto_zero hN hg).rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        (B ^ ((1 : ℝ) / 2))
  apply Metric.tendsto_nhds.2
  intro epsilon hepsilon
  have hsmall : ∀ᶠ delta : ℝ in 𝓝[>] 0,
      0 < delta ∧ B ^ ((1 : ℝ) / 2) * coreL2Mass delta g ^ ((1 : ℝ) / 2) < epsilon / 2 := by
    filter_upwards [self_mem_nhdsWithin, hcore.eventually (gt_mem_nhds (half_pos hepsilon))] with delta hd hs
    exact ⟨hd, hs⟩
  obtain ⟨delta, hdelta, hcoreSmall⟩ := hsmall.exists
  have htail : Tendsto (fun n => exteriorL2Mass delta (f n) ^ ((1 : ℝ) / 2) *
      massL2 g ^ ((1 : ℝ) / 2)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using
      ((hexterior delta hdelta).rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 2)).mul_const
        (massL2 g ^ ((1 : ℝ) / 2))
  filter_upwards [htail.eventually (gt_mem_nhds (half_pos hepsilon))] with n hn
  have hbroot := Real.rpow_le_rpow (massL2_nonneg (f n)) (hB n) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hcoreBound : massL2 (f n) ^ ((1 : ℝ) / 2) * coreL2Mass delta g ^ ((1 : ℝ) / 2) ≤
      B ^ ((1 : ℝ) / 2) * coreL2Mass delta g ^ ((1 : ℝ) / 2) :=
    mul_le_mul_of_nonneg_right hbroot
      (Real.rpow_nonneg (massL2_nonneg ((Metric.closedBall (0 : Space N) delta).indicator g))
        ((1 : ℝ) / 2))
  have hbound := (pairing_core_exterior_bound (hf n) hg delta).trans
    (add_le_add hcoreBound (le_refl
      (exteriorL2Mass delta (f n) ^ ((1 : ℝ) / 2) * massL2 g ^ ((1 : ℝ) / 2))))
  rw [Real.dist_eq, sub_zero]
  linarith

/-- The original normalized sequence pays the uniform error bound four;
this is weak convergence of its ACTUAL density error against any L2 test. -/
theorem density_error_pairing_tendsto_zero {N : ℕ} (hN : 1 ≤ N)
    {f : ℕ → Profile N} {rho g : Profile N}
    (hf : ∀ n, MemLp (f n) 2 (lebesgue N)) (hMf : ∀ n, massL2 (f n) = 1)
    (hrho : MemLp rho 2 (lebesgue N)) (hMrho : massL2 rho ≤ 1)
    (hg : MemLp g 2 (lebesgue N))
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Error delta (f n) rho) atTop (𝓝 0)) :
    Tendsto (fun n => l2Pairing (f n - rho) g) atTop (𝓝 0) := by
  apply l2Pairing_tendsto_zero_of_exterior hN (fun n => (hf n).sub hrho) hg
    (B := 4) _ _
  · intro n
    have hb := massL2_sub_le_twice (hf n) hrho
    rw [hMf n] at hb
    linarith
  · intro delta hdelta
    have heq : (fun n => exteriorL2Mass delta (f n - rho)) =
        (fun n => exteriorL2Error delta (f n) rho) := by
      funext n
      exact congrArg (fun h : Profile N => massL2 ((exteriorSet N delta).indicator h))
        (show (f n - rho : Profile N) = (fun x => f n x - rho x) from by funext x; rfl)
    rw [heq]
    exact hexterior delta hdelta

end TfcTf000.CriticalProfile
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual fixed nonzero translations of a possibly concentrating error

F042 / TF029, original (4.1). The bounded L2 error is split on a literal
closed core ball and its exterior. Its core and translated core have
DISJOINT supports for 2 delta < norm(z), proved in the actual Euclidean
space. Every exterior cross term is controlled by the frozen integral
Cauchy--Schwarz. Mixed terms use the derived small-core weak pairings and
an actual Haar translation identity. No recovered limit norm, assumed
correlation limit or no-concentration premise appears.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

/-- Actual Haar transport for the mixed integral, including signed profiles. -/
theorem crossCorrelation_swap {N : ℕ} (f g : Profile N) (z : Space N) :
    AlphaZero.crossCorrelation f g z = AlphaZero.crossCorrelation g f (-z) := by
  unfold AlphaZero.crossCorrelation
  calc
    _ = ∫ x, (fun y => g y * f (y + z)) (x - z) ∂lebesgue N := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [sub_add_cancel]
      exact mul_comm _ _
    _ = ∫ y, g y * f (y + z) ∂lebesgue N :=
      integral_sub_right_eq_self (fun y => g y * f (y + z)) z
    _ = _ := by simp only [sub_neg_eq_add]

/-- The core correlation is identically zero by the literal disjoint supports. -/
theorem correlation_core_eq_zero {N : ℕ} (f : Profile N) {delta : ℝ} {z : Space N}
    (hsep : 2 * delta < ‖z‖) :
    AlphaZero.correlation ((Metric.closedBall (0 : Space N) delta).indicator f) z = 0 := by
  classical
  unfold AlphaZero.correlation
  apply integral_eq_zero_of_ae
  filter_upwards with x
  by_cases hx : x ∈ Metric.closedBall (0 : Space N) delta
  · by_cases hxz : x - z ∈ Metric.closedBall (0 : Space N) delta
    · have hxnorm : ‖x‖ ≤ delta := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hx
      have hxznorm : ‖x - z‖ ≤ delta := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hxz
      have hzle : ‖z‖ ≤ 2 * delta := by
        calc
          _ = ‖x - (x - z)‖ := by congr 1; abel
          _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
          _ ≤ _ := by linarith
      exact False.elim (hsep.not_ge hzle)
    · simp only [indicator_of_notMem hxz, mul_zero, Pi.zero_apply]
  · simp only [indicator_of_notMem hx, zero_mul, Pi.zero_apply]

/-- Exact complement decomposition; no annulus boundary measure is required. -/
theorem sub_core_eq_exterior {N : ℕ} (f : Profile N) (delta : ℝ) :
    f - (Metric.closedBall (0 : Space N) delta).indicator f =
      (exteriorSet N delta).indicator f := by
  classical
  funext x
  by_cases hx : x ∈ Metric.closedBall (0 : Space N) delta
  · have hext : x ∉ exteriorSet N delta := by
      simpa only [Metric.mem_closedBall, dist_zero_right, exteriorSet, mem_setOf_eq, not_lt] using hx
    simp only [Pi.sub_apply, indicator_of_mem hx, indicator_of_notMem hext, sub_self]
  · have hext : x ∈ exteriorSet N delta := by
      simpa only [Metric.mem_closedBall, dist_zero_right, exteriorSet, mem_setOf_eq, not_le] using hx
    simp only [Pi.sub_apply, indicator_of_notMem hx, indicator_of_mem hext, sub_zero]

/-- Every term containing the actual exterior error has a Cauchy--Schwarz bound. -/
theorem correlation_exterior_bound {N : ℕ} {f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) {delta : ℝ} {z : Space N}
    (hsep : 2 * delta < ‖z‖) :
    |AlphaZero.correlation f z| ≤ 2 * massL2 f ^ ((1 : ℝ) / 2) *
      exteriorL2Mass delta f ^ ((1 : ℝ) / 2) := by
  let fc : Profile N := (Metric.closedBall (0 : Space N) delta).indicator f
  let fe : Profile N := (exteriorSet N delta).indicator f
  have hfc : MemLp fc 2 (lebesgue N) := hf.indicator measurableSet_closedBall.nullMeasurableSet
  have hfe : MemLp fe 2 (lebesgue N) := hf.indicator (exteriorSet_measurable N delta).nullMeasurableSet
  have hz : AlphaZero.correlation fc z = 0 := correlation_core_eq_zero f hsep
  have heq : f - fc = fe := sub_core_eq_exterior f delta
  have hexp := AlphaZero.correlation_sub_cross hf hfc z
  rw [hz, sub_zero, heq] at hexp
  have hc : massL2 fc ≤ massL2 f := massL2_indicator_le hf
    (show MeasurableSet (Metric.closedBall (0 : Space N) delta) from measurableSet_closedBall)
  have hr := Real.rpow_le_rpow (massL2_nonneg fc) hc (by norm_num : (0 : ℝ) ≤ 1 / 2)
  calc
    _ = |AlphaZero.crossCorrelation fe f z + AlphaZero.crossCorrelation fc fe z| := by rw [hexp]
    _ ≤ |AlphaZero.crossCorrelation fe f z| + |AlphaZero.crossCorrelation fc fe z| := abs_add_le _ _
    _ ≤ massL2 fe ^ ((1 : ℝ) / 2) * massL2 f ^ ((1 : ℝ) / 2) +
        massL2 fc ^ ((1 : ℝ) / 2) * massL2 fe ^ ((1 : ℝ) / 2) := by
      exact add_le_add (AlphaZero.crossCorrelation_abs_le hfe hf z)
        (AlphaZero.crossCorrelation_abs_le hfc hfe z)
    _ ≤ massL2 fe ^ ((1 : ℝ) / 2) * massL2 f ^ ((1 : ℝ) / 2) +
        massL2 f ^ ((1 : ℝ) / 2) * massL2 fe ^ ((1 : ℝ) / 2) := by
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hr
        (Real.rpow_nonneg (massL2_nonneg fe) ((1 : ℝ) / 2)))
    _ = _ := by change _ = 2 * massL2 f ^ ((1 : ℝ) / 2) * massL2 fe ^ ((1 : ℝ) / 2); ring

/-- A fixed NONZERO displacement kills the error correlation, even before
its full L2 mass has been recovered. -/
theorem correlation_tendsto_zero_of_exterior {N : ℕ} {f : ℕ → Profile N} {B : ℝ}
    (hf : ∀ n, MemLp (f n) 2 (lebesgue N)) (hB : ∀ n, massL2 (f n) ≤ B)
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Mass delta (f n)) atTop (𝓝 0))
    {z : Space N} (hz : z ≠ 0) :
    Tendsto (fun n => AlphaZero.correlation (f n) z) atTop (𝓝 0) := by
  let delta : ℝ := ‖z‖ / 4
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hdelta : 0 < delta := div_pos hzpos (by norm_num)
  have hsep : 2 * delta < ‖z‖ := by dsimp [delta]; linarith
  have hmodulus : Tendsto (fun n => 2 * B ^ ((1 : ℝ) / 2) *
      exteriorL2Mass delta (f n) ^ ((1 : ℝ) / 2)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      ((hexterior delta hdelta).rpow_const_nhds_zero (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
        (2 * B ^ ((1 : ℝ) / 2))
  have hbound : ∀ᶠ n in atTop, |AlphaZero.correlation (f n) z| ≤
      2 * B ^ ((1 : ℝ) / 2) * exteriorL2Mass delta (f n) ^ ((1 : ℝ) / 2) := by
    filter_upwards with n
    have hr := Real.rpow_le_rpow (massL2_nonneg (f n)) (hB n) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact (correlation_exterior_bound (hf n) hsep).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num))
        (Real.rpow_nonneg (massL2_nonneg ((exteriorSet N delta).indicator (f n)))
          ((1 : ℝ) / 2)))
  have habs := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmodulus
    (Eventually.of_forall fun _ => abs_nonneg _) hbound
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs, sub_zero] using habs

/-- The literal bilinear expansion, paid by actual finite product integrals. -/
theorem correlation_error_expansion {N : ℕ} {f g : Profile N}
    (hf : MemLp f 2 (lebesgue N)) (hg : MemLp g 2 (lebesgue N)) (z : Space N) :
    AlphaZero.correlation f z - AlphaZero.correlation g z =
      AlphaZero.correlation (f - g) z + AlphaZero.crossCorrelation (f - g) g z +
        AlphaZero.crossCorrelation g (f - g) z := by
  have hd := hf.sub hg
  have hi1 := AlphaZero.correlation_integrable hd z
  have hi2 := AlphaZero.crossCorrelation_integrable hd hg z
  have hfirst : AlphaZero.crossCorrelation (f - g) f z =
      AlphaZero.correlation (f - g) z + AlphaZero.crossCorrelation (f - g) g z := by
    unfold AlphaZero.crossCorrelation AlphaZero.correlation
    rw [← integral_add hi1 hi2]
    apply integral_congr_ae
    filter_upwards with x
    change (f x - g x) * f (x - z) =
      (f x - g x) * (f (x - z) - g (x - z)) + (f x - g x) * g (x - z)
    ring
  rw [AlphaZero.correlation_sub_cross hf hg z, hfirst]

/-- Actual correlation and translation-error limits follow from the source's
unit sequence mass, Fatou limit mass AT MOST one, and every exterior error.
The desired limits are CONCLUSIONS, not hypotheses. -/
theorem unit_density_fixed_translation_limits {N : ℕ} (hN : 1 ≤ N)
    {f : ℕ → Profile N} {rho : Profile N}
    (hf : ∀ n, MemLp (f n) 2 (lebesgue N)) (hMf : ∀ n, massL2 (f n) = 1)
    (hrho : MemLp rho 2 (lebesgue N)) (hMrho : massL2 rho ≤ 1)
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Error delta (f n) rho) atTop (𝓝 0))
    {z : Space N} (hz : z ≠ 0) :
    Tendsto (fun n => AlphaZero.correlation (f n) z) atTop (𝓝 (AlphaZero.correlation rho z)) ∧
    Tendsto (fun n => AlphaZero.translationError (f n) z) atTop
      (𝓝 (2 - 2 * AlphaZero.correlation rho z)) := by
  have hd (n : ℕ) : MemLp (f n - rho) 2 (lebesgue N) := (hf n).sub hrho
  have hD (n : ℕ) : massL2 (f n - rho) ≤ 4 := by
    have h := massL2_sub_le_twice (hf n) hrho
    rw [hMf n] at h
    linarith
  have hext : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Mass delta (f n - rho)) atTop (𝓝 0) := by
    intro delta hdelta
    have heq : (fun n => exteriorL2Mass delta (f n - rho)) =
        (fun n => exteriorL2Error delta (f n) rho) := by
      funext n
      exact congrArg (fun h : Profile N => massL2 ((exteriorSet N delta).indicator h))
        (show (f n - rho : Profile N) = (fun x => f n x - rho x) from by funext x; rfl)
    rw [heq]
    exact hexterior delta hdelta
  have hcorrError := correlation_tendsto_zero_of_exterior hd hD hext hz
  have hmix1 : Tendsto (fun n => AlphaZero.crossCorrelation (f n - rho) rho z) atTop (𝓝 0) := by
    simpa only [l2Pairing, AlphaZero.crossCorrelation, translate] using
      density_error_pairing_tendsto_zero hN hf hMf hrho hMrho (memLp_translate hrho z) hexterior
  have hmix2 : Tendsto (fun n => AlphaZero.crossCorrelation rho (f n - rho) z) atTop (𝓝 0) := by
    have hweak : Tendsto (fun n => AlphaZero.crossCorrelation (f n - rho) rho (-z)) atTop (𝓝 0) := by
      simpa only [l2Pairing, AlphaZero.crossCorrelation, translate] using
        density_error_pairing_tendsto_zero hN hf hMf hrho hMrho (memLp_translate hrho (-z)) hexterior
    exact hweak.congr (fun n => (crossCorrelation_swap rho (f n - rho) z).symm)
  have hdiff : Tendsto (fun n => AlphaZero.correlation (f n) z - AlphaZero.correlation rho z)
      atTop (𝓝 0) := by
    have hsum := (hcorrError.add hmix1).add hmix2
    have hsum0 : Tendsto (fun n => AlphaZero.correlation (f n - rho) z +
        AlphaZero.crossCorrelation (f n - rho) rho z + AlphaZero.crossCorrelation rho (f n - rho) z)
        atTop (𝓝 0) := by simpa only [add_zero] using hsum
    exact hsum0.congr (fun n => (correlation_error_expansion (hf n) hrho z).symm)
  have hcorr : Tendsto (fun n => AlphaZero.correlation (f n) z) atTop
      (𝓝 (AlphaZero.correlation rho z)) := by
    simpa only [sub_add_cancel, zero_add] using hdiff.add_const (AlphaZero.correlation rho z)
  refine ⟨hcorr, ?_⟩
  have hlim : Tendsto (fun n => 2 - 2 * AlphaZero.correlation (f n) z) atTop
      (𝓝 (2 - 2 * AlphaZero.correlation rho z)) :=
    tendsto_const_nhds.sub (hcorr.const_mul 2)
  apply hlim.congr
  intro n
  rw [AlphaZero.translationError_eq (hf n) z, hMf n]
  norm_num

end TfcTf000.CriticalProfile
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Genuine L2 translation and correlation continuity

F042 / TF029, original proof Section 4. The functions here are the literal
Euclidean translation error and autocorrelation. Continuity is derived from
Mathlib's continuous measure-preserving Lp composition and actual AE transports;
it is not a supplied compactness, regularity or correlation-limit premise.
This supports, but does not assert, the original origin-concentration exclusion.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- The real integral defining mass is the squared Hilbert norm of its
actual L2 representative, including all AE identifications. -/
theorem lp_massL2 {N : ℕ} (F : Lp ℝ 2 (lebesgue N)) :
    massL2 (fun x => F x) = ‖F‖ ^ 2 := by
  calc
    massL2 (fun x => F x) = ∫ x, inner ℝ (F x) (F x) ∂lebesgue N := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [massL2, real_inner_self_eq_norm_sq, Real.norm_eq_abs]
    _ = inner ℝ F F := (L2.inner_def F F).symm
    _ = ‖F‖ ^ 2 := real_inner_self_eq_norm_sq F

/-- Genuine continuity for every L2 function; no radiality, boundedness,
compact support or differentiability is assumed. -/
theorem continuous_translationError {N : ℕ} {f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) :
    Continuous (AlphaZero.translationError f) := by
  letI : (lebesgue N).InnerRegularCompactLTTop := by
    unfold lebesgue
    infer_instance
  letI : IsLocallyFiniteMeasure (lebesgue N) := by
    unfold lebesgue
    infer_instance
  let F : Lp ℝ 2 (lebesgue N) := hf.toLp f
  let g : C(Space N, C(Space N, Space N)) :=
    (⟨(fun zx : Space N × Space N => zx.2 - zx.1),
      continuous_snd.sub continuous_fst⟩ : C(Space N × Space N, Space N)).curry
  have hgm (z : Space N) :
      MeasurePreserving (g z) (lebesgue N) (lebesgue N) := by
    change MeasurePreserving (fun x : Space N => x - z) (lebesgue N) (lebesgue N)
    exact measurePreserving_translate z
  let S : Space N → Lp ℝ 2 (lebesgue N) :=
    fun z => Lp.compMeasurePreserving (g z) (hgm z) F
  have hS : Continuous S :=
    (continuous_const : Continuous (fun _ : Space N => F)).compMeasurePreservingLp
      g.continuous hgm (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
  have hF : (fun x => F x) =ᵐ[lebesgue N] f := hf.coeFn_toLp
  have hSae (z : Space N) : (fun x => S z x) =ᵐ[lebesgue N] translate z f := by
    calc
      (fun x => S z x) =ᵐ[lebesgue N] translate z (fun x => F x) :=
        Lp.coeFn_compMeasurePreserving F (hgm z)
      _ =ᵐ[lebesgue N] translate z f := translate_ae_eq z hF
  have heq (z : Space N) : AlphaZero.translationError f z = ‖F - S z‖ ^ 2 := by
    calc
      AlphaZero.translationError f z = massL2 (fun x => (F - S z) x) := by
        apply massL2_congr_ae
        filter_upwards [hF, hSae z, Lp.coeFn_sub F (S z)] with x hx hxz hsub
        change f x - translate z f x = (F - S z) x
        rw [hsub, Pi.sub_apply, hx, hxz]
      _ = ‖F - S z‖ ^ 2 := lp_massL2 (F - S z)
  have hc : Continuous (fun z : Space N => ‖F - S z‖ ^ 2) :=
    (continuous_const.sub hS).norm.pow 2
  exact hc.congr (fun z => (heq z).symm)

/-- The actual error tends to zero as the displacement tends to zero. -/
theorem tendsto_translationError_zero {N : ℕ} {f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) :
    Tendsto (AlphaZero.translationError f) (𝓝 0) (𝓝 0) := by
  have hz : AlphaZero.translationError f 0 = 0 := by
    rw [AlphaZero.translationError_eq hf, AlphaZero.correlation_zero]
    ring
  simpa only [hz] using (continuous_translationError hf).tendsto (0 : Space N)

/-- Actual correlation is continuous for every L2 density or signed function. -/
theorem continuous_correlation {N : ℕ} {f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) :
    Continuous (AlphaZero.correlation f) := by
  have hc : Continuous (fun z : Space N =>
      massL2 f - AlphaZero.translationError f z / 2) :=
    continuous_const.sub ((continuous_translationError hf).div_const 2)
  exact hc.congr (fun z => (AlphaZero.correlation_eq_error hf z).symm)

/-- This is the literal limit used after extraction in source Section 4. -/
theorem tendsto_correlation_zero {N : ℕ} {f : Profile N}
    (hf : MemLp f 2 (lebesgue N)) :
    Tendsto (AlphaZero.correlation f) (𝓝 0) (𝓝 (massL2 f)) := by
  simpa only [AlphaZero.correlation_zero] using
    (continuous_correlation hf).tendsto (0 : Space N)

end TfcTf000.CriticalProfile
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual whole far convergence before recovery of the Lm moment

F042 / TF029, original Section 4 before (4.2). A limit with recovered
unit L2 but only Lm moment <= 1 is NOT passed to the full unit class API.
Nonnegative Fatou transfers the ACTUAL common fixed-kernel far-tail bound
from the original full-class sequence to that actual strong-L2 limit.
The genuine moving-alpha cap DCT and the same tail radius then prove
whole far convergence. No limiting Lm equality or far-limit oracle is used.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- This actual correlation limit is paid by the frozen displacement-uniform
L2 error estimate, including the displacement zero. -/
theorem unit_correlation_tendsto {N : ℕ} {f : ℕ → Profile N} {rho : Profile N}
    (hf : ∀ n, MemLp (f n) 2 (lebesgue N) ∧ massL2 (f n) = 1)
    (hrho : MemLp rho 2 (lebesgue N)) (hM : massL2 rho = 1)
    (hstrong : Tendsto (fun n => massL2 (f n - rho)) atTop (𝓝 0)) (z : Space N) :
    Tendsto (fun n => AlphaZero.correlation (f n) z) atTop
      (𝓝 (AlphaZero.correlation rho z)) := by
  have h := AlphaZero.uniform_correlation_of_unit_density_limit
    (Eventually.of_forall hf) hrho hM hstrong
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  filter_upwards [h epsilon hepsilon] with n hn
  simpa only [Real.dist_eq] using hn z

/-- The SAME uniform actual tails are transferred by Fatou to the actual
limit, without asserting its Lm moment is one. All p>1 sectors are reused. -/
theorem actual_limit_far_tail_bound {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p)
    {f : ℕ → Profile N} {rho : Profile N}
    (hclass : ∀ n, DensityClass N (2 / p) (f n))
    (hrho : MemLp rho 2 (lebesgue N)) (hM : massL2 rho = 1) (hnonnegative : NonnegativeAE rho)
    (hstrong : Tendsto (fun n => massL2 (f n - rho)) atTop (𝓝 0))
    {a alpha R : ℝ} (ha : 0 < a) (haN : a < (N : ℝ))
    (hac : a < (N : ℝ) * (p - 1)) (halpha : alpha ≤ a) (hR : 1 ≤ R) :
    Integrable (fun z => AlphaZero.criticalTailKernel N alpha R z *
      AlphaZero.correlation rho z) (lebesgue N) ∧
    |∫ z, AlphaZero.criticalTailKernel N alpha R z * AlphaZero.correlation rho z
      ∂lebesgue N| ≤ AlphaZero.criticalTailCost N p a R := by
  let F : ℕ → Space N → ℝ := fun n z => AlphaZero.criticalTailKernel N alpha R z *
    AlphaZero.correlation (f n) z
  let H : Profile N := fun z => AlphaZero.criticalTailKernel N alpha R z *
    AlphaZero.correlation rho z
  let B : ℝ := AlphaZero.criticalTailCost N p a R
  have hdata (n : ℕ) := full_class_far_tail_bound hN hp (hclass n) ha haN hac halpha hR
  have hFI (n : ℕ) : Integrable (F n) (lebesgue N) := (hdata n).1
  have hFn (n : ℕ) (z : Space N) : 0 ≤ F n z :=
    mul_nonneg (AlphaZero.criticalTailKernel_nonneg N alpha R z)
      (AlphaZero.correlation_nonneg (hclass n).nonnegative z)
  have hF : ∀ n, AEMeasurable (fun z => ENNReal.ofReal (F n z)) (lebesgue N) := fun n =>
    (hFI n).aemeasurable.ennreal_ofReal
  have hFB (n : ℕ) : (∫⁻ z, ENNReal.ofReal (F n z) ∂lebesgue N) ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hFI n) (Eventually.of_forall (hFn n))]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hdata n).2)
  have hpoint (z : Space N) : Tendsto (fun n => ENNReal.ofReal (F n z)) atTop
      (𝓝 (ENNReal.ofReal (H z))) := by
    have hc := unit_correlation_tendsto
      (fun n => ⟨(hclass n).memLp_two, (hclass n).moment_two⟩) hrho hM hstrong z
    exact ENNReal.tendsto_ofReal (hc.const_mul (AlphaZero.criticalTailKernel N alpha R z))
  have heq : (∫⁻ z, ENNReal.ofReal (H z) ∂lebesgue N) =
      ∫⁻ z, liminf (fun n => ENNReal.ofReal (F n z)) atTop ∂lebesgue N := by
    apply lintegral_congr_ae
    exact Eventually.of_forall fun z => (hpoint z).liminf_eq.symm
  have hfatou : (∫⁻ z, ENNReal.ofReal (H z) ∂lebesgue N) ≤ ENNReal.ofReal B := by
    rw [heq]
    refine (lintegral_liminf_le' (u := atTop) hF).trans ?_
    have hliminf : liminf (fun n => ∫⁻ z, ENNReal.ofReal (F n z) ∂lebesgue N) atTop ≤
        liminf (fun _ : ℕ => ENNReal.ofReal B) atTop :=
      liminf_le_liminf (f := (atTop : Filter ℕ)) (Eventually.of_forall hFB)
    simpa only [liminf_const] using hliminf
  have hHmeas : Measurable H :=
    (AlphaZero.criticalTailKernel_measurable N alpha R).mul (continuous_correlation hrho).measurable
  have hHnonneg (z : Space N) : 0 ≤ H z :=
    mul_nonneg (AlphaZero.criticalTailKernel_nonneg N alpha R z)
      (AlphaZero.correlation_nonneg hnonnegative z)
  have hHI : Integrable H (lebesgue N) :=
    ⟨hHmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hHnonneg)).2 (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
  have hBnonneg : 0 ≤ B := (abs_nonneg _).trans (hdata 0).2
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
  rw [ENNReal.toReal_ofReal hBnonneg] at hreal
  refine ⟨hHI, ?_⟩
  change |∫ z, H z ∂lebesgue N| ≤ B
  rw [abs_of_nonneg (integral_nonneg hHnonneg),
    integral_eq_lintegral_of_nonneg_ae (f := H) (Eventually.of_forall hHnonneg) hHmeas.aestronglyMeasurable]
  exact hreal

/-- Genuine finite-ball cap DCT for an arbitrary actual unit-L2 limit,
with domination required only eventually in alpha. No ball-limit premise. -/
theorem unit_far_cap_tendsto {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℕ → ℝ} {f : ℕ → Profile N} {rho : Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hf : ∀ n, MemLp (f n) 2 (lebesgue N) ∧ massL2 (f n) = 1)
    (hrho : MemLp rho 2 (lebesgue N)) (hM : massL2 rho = 1)
    (hstrong : Tendsto (fun n => massL2 (f n - rho)) atTop (𝓝 0)) (R : ℝ) :
    Tendsto (fun n => ∫ z, AlphaZero.cappedFarIntegrand (alpha n) R (f n) z ∂lebesgue N) atTop
      (𝓝 (∫ z, AlphaZero.cappedFarIntegrand 0 R rho z ∂lebesgue N)) := by
  have hF (n : ℕ) : AEStronglyMeasurable (AlphaZero.cappedFarIntegrand (alpha n) R (f n))
      (lebesgue N) :=
    ((AlphaZero.criticalFarKernel_measurable N (alpha n)).mul
      (continuous_correlation (hf n).1).measurable).aestronglyMeasurable.indicator measurableSet_ball
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
  have hbound : ∀ᶠ n in atTop, ∀ᵐ z ∂lebesgue N,
      ‖AlphaZero.cappedFarIntegrand (alpha n) R (f n) z‖ ≤ TfcTf000.ballIndicator N R z := by
    filter_upwards [ha.eventually (gt_mem_nhds hNr)] with n hn
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · have hK := AlphaZero.criticalFarKernel_abs_le_one hn.le z
      have hC := AlphaZero.correlation_abs_le (hf n).1 z
      rw [(hf n).2] at hC
      simp only [AlphaZero.cappedFarIntegrand, TfcTf000.ballIndicator, indicator_of_mem hz,
        Real.norm_eq_abs, abs_mul]
      simpa only [one_mul] using mul_le_mul hK hC (abs_nonneg _) zero_le_one
    · simp only [AlphaZero.cappedFarIntegrand, TfcTf000.ballIndicator, indicator_of_notMem hz, norm_zero, le_refl]
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun n => AlphaZero.cappedFarIntegrand (alpha n) R (f n) z) atTop
      (𝓝 (AlphaZero.cappedFarIntegrand 0 R rho z)) := by
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · simpa only [AlphaZero.cappedFarIntegrand, indicator_of_mem hz] using
        (AlphaZero.criticalFarKernel_tendsto ha z).mul (unit_correlation_tendsto hf hrho hM hstrong z)
    · simp only [AlphaZero.cappedFarIntegrand, indicator_of_notMem hz]
      exact tendsto_const_nhds
  exact tendsto_integral_filter_of_dominated_convergence (TfcTf000.ballIndicator N R)
    (Eventually.of_forall hF) hbound
    (memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 R)) hpoint

/-- The actual full far integral converges with a radius selected before n.
The limit before mass recovery is NEVER mislabeled as a full unit-Lm DensityClass. -/
theorem actual_unit_class_far_tendsto {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p)
    {alpha : ℕ → ℝ} {f : ℕ → Profile N} {rho : Profile N}
    (ha : Tendsto alpha atTop (𝓝 (0 : ℝ)))
    (hclass : ∀ n, DensityClass N (2 / p) (f n))
    (hrho : MemLp rho 2 (lebesgue N)) (hM : massL2 rho = 1) (hnonnegative : NonnegativeAE rho)
    (hstrong : Tendsto (fun n => massL2 (f n - rho)) atTop (𝓝 0)) :
    Tendsto (fun n => AlphaZero.farCorrelationIntegral (alpha n) (f n)) atTop
      (𝓝 (AlphaZero.farCorrelationIntegral 0 rho)) := by
  let a := AlphaZero.alphaZeroWindow N p
  have ha0 : 0 < a := AlphaZero.alphaZeroWindow_pos hN hp
  have haN : a < (N : ℝ) := AlphaZero.alphaZeroWindow_lt_N hN hp
  have hac : a < (N : ℝ) * (p - 1) := AlphaZero.alphaZeroWindow_lt_critical hN hp
  have hsmallAlpha : ∀ᶠ n in atTop, alpha n ≤ a :=
    (ha.eventually (gt_mem_nhds ha0)).mono (fun _ hn => hn.le)
  have htailLimit (R : ℝ) (hR : 1 ≤ R) := actual_limit_far_tail_bound hN hp hclass
    hrho hM hnonnegative hstrong ha0 haN hac ha0.le hR
  have hfarLimit : Integrable (fun z => AlphaZero.criticalFarKernel N 0 z *
      AlphaZero.correlation rho z) (lebesgue N) := by
    simpa only [criticalTailKernel_one] using (htailLimit 1 le_rfl).1
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  have hquarter : 0 < epsilon / 4 := div_pos hepsilon (by norm_num)
  have hcost := AlphaZero.criticalTailCost_tendsto hN hp ha0 haN hac
  obtain ⟨R, hR, hcostR⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hcost.eventually (gt_mem_nhds hquarter))).exists
  have hcap := unit_far_cap_tendsto hN ha
    (fun n => ⟨(hclass n).memLp_two, (hclass n).moment_two⟩) hrho hM hstrong R
  have hcapSmall : ∀ᶠ n in atTop,
      |(∫ z, AlphaZero.cappedFarIntegrand (alpha n) R (f n) z ∂lebesgue N) -
        (∫ z, AlphaZero.cappedFarIntegrand 0 R rho z ∂lebesgue N)| < epsilon / 2 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hcap) (epsilon / 2) (half_pos hepsilon)
  have htailRho : |∫ z, AlphaZero.criticalTailKernel N 0 R z * AlphaZero.correlation rho z
      ∂lebesgue N| < epsilon / 4 := (htailLimit R hR).2.trans_lt hcostR
  filter_upwards [hsmallAlpha, hcapSmall] with n hn hcn
  have htailN := full_class_far_tail_bound hN hp (hclass n) ha0 haN hac hn hR
  have hfarN : Integrable (fun z => AlphaZero.criticalFarKernel N (alpha n) z *
      AlphaZero.correlation (f n) z) (lebesgue N) := by
    simpa only [criticalTailKernel_one] using
      (full_class_far_tail_bound hN hp (hclass n) ha0 haN hac hn (le_rfl : (1 : ℝ) ≤ 1)).1
  have htailNsmall : |∫ z, AlphaZero.criticalTailKernel N (alpha n) R z *
      AlphaZero.correlation (f n) z ∂lebesgue N| < epsilon / 4 := htailN.2.trans_lt hcostR
  let cn : ℝ := ∫ z, AlphaZero.cappedFarIntegrand (alpha n) R (f n) z ∂lebesgue N
  let c0 : ℝ := ∫ z, AlphaZero.cappedFarIntegrand 0 R rho z ∂lebesgue N
  let tn : ℝ := ∫ z, AlphaZero.criticalTailKernel N (alpha n) R z * AlphaZero.correlation (f n) z ∂lebesgue N
  let t0 : ℝ := ∫ z, AlphaZero.criticalTailKernel N 0 R z * AlphaZero.correlation rho z ∂lebesgue N
  have htriangle : |(cn + tn) - (c0 + t0)| ≤ |cn - c0| + |tn| + |t0| := by
    calc
      _ = |((cn - c0) + tn) + (-t0)| := by congr 1; ring
      _ ≤ |(cn - c0) + tn| + |-t0| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_neg]
        exact add_le_add (abs_add_le (cn - c0) tn) (le_refl (|t0|))
  rw [Real.dist_eq, AlphaZero.farCorrelationIntegral_eq_cap_add_tail hfarN,
    AlphaZero.farCorrelationIntegral_eq_cap_add_tail hfarLimit]
  change |(cn + tn) - (c0 + t0)| < epsilon
  have hsum : |cn - c0| + |tn| + |t0| < epsilon := by
    change |cn - c0| < epsilon / 2 at hcn
    change |tn| < epsilon / 4 at htailNsmall
    change |t0| < epsilon / 4 at htailRho
    linarith
  exact htriangle.trans_lt hsum

end TfcTf000.CriticalProfile
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual fixed-positive-alpha continuity before either moment is recovered

F042 / TF029, the analytic direct-method consumer in original Section 1.
The actual exterior convergence pays correlation convergence at every
nonzero displacement. The positive-alpha near kernel is genuinely L1.
Finite-ball far DCT and nonnegative Fatou transfer the common original
tails to the possibly deficient limit. This proves actual Gamma-Riesz
energy convergence before unit L2 or Lm recovery; neither is assumed.
The full nonradial fixed-alpha class and all p>1, including m<1, remain.
No unused sharp HLS constant or generic rearrangement inequality is claimed.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- The origin is a null set in every original positive dimension. The
actual exterior-error hypothesis pays the remaining correlation limits. -/
theorem preloss_correlation_ae_tendsto {N : ℕ} (hN : 1 ≤ N)
    {f : ℕ → Profile N} {rho : Profile N}
    (hf : ∀ n, MemLp (f n) 2 (lebesgue N)) (hMf : ∀ n, massL2 (f n) = 1)
    (hrho : MemLp rho 2 (lebesgue N)) (hMrho : massL2 rho ≤ 1)
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Error delta (f n) rho) atTop (𝓝 0)) :
    ∀ᵐ z ∂lebesgue N, Tendsto (fun n => AlphaZero.correlation (f n) z) atTop
      (𝓝 (AlphaZero.correlation rho z)) := by
  letI : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hne : ∀ᵐ z ∂lebesgue N, z ≠ (0 : Space N) := by
    simpa only [lebesgue] using (volume : Measure (Space N)).ae_ne (0 : Space N)
  filter_upwards [hne] with z hz
  exact (unit_density_fixed_translation_limits hN hf hMf hrho hMrho hexterior hz).1

/-- At FIXED positive alpha the actual near kernel is L1; its DCT does
not require a unit limiting mass or assumed whole-space strong L2 limit. -/
theorem preloss_fixed_alpha_near_tendsto {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    {f : ℕ → Profile N} {rho : Profile N}
    (hf : ∀ n, MemLp (f n) 2 (lebesgue N)) (hMf : ∀ n, massL2 (f n) = 1)
    (hrho : MemLp rho 2 (lebesgue N)) (hMrho : massL2 rho ≤ 1)
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Error delta (f n) rho) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, rieszNearKernel N alpha z * AlphaZero.correlation (f n) z
      ∂lebesgue N) atTop
      (𝓝 (∫ z, rieszNearKernel N alpha z * AlphaZero.correlation rho z ∂lebesgue N)) := by
  have hKI := (AlphaZero.rieszNear_integrable hN ha haN).norm
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun z => rieszNearKernel N alpha z * AlphaZero.correlation (f n) z) (lebesgue N) :=
    ((rieszNearKernel_measurable N alpha).mul (continuous_correlation (hf n)).measurable).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ z ∂lebesgue N,
      ‖rieszNearKernel N alpha z * AlphaZero.correlation (f n) z‖ ≤ ‖rieszNearKernel N alpha z‖ := by
    apply Eventually.of_forall
    intro z
    have hc := AlphaZero.correlation_abs_le (hf n) z
    rw [hMf n] at hc
    simpa only [norm_mul, Real.norm_eq_abs, mul_one] using
      mul_le_mul_of_nonneg_left hc (norm_nonneg (rieszNearKernel N alpha z))
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun n => rieszNearKernel N alpha z * AlphaZero.correlation (f n) z) atTop
      (𝓝 (rieszNearKernel N alpha z * AlphaZero.correlation rho z)) := by
    filter_upwards [preloss_correlation_ae_tendsto hN hf hMf hrho hMrho hexterior] with z hz
    exact hz.const_mul _
  exact tendsto_integral_of_dominated_convergence (fun z => ‖rieszNearKernel N alpha z‖)
    hmeas hKI hbound hpoint

/-- Nonnegative Fatou transfers the source's ACTUAL common fixed-alpha
tail bound while the limiting L2 and Lm integrals may still be deficient. -/
theorem preloss_fixed_alpha_tail_bound {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1))
    {f : ℕ → Profile N} {rho : Profile N}
    (hclass : ∀ n, DensityClass N (2 / p) (f n))
    (hrho : MemLp rho 2 (lebesgue N)) (hMrho : massL2 rho ≤ 1)
    (hnonnegative : NonnegativeAE rho)
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Error delta (f n) rho) atTop (𝓝 0))
    {R : ℝ} (hR : 1 ≤ R) :
    Integrable (fun z => AlphaZero.criticalTailKernel N alpha R z *
      AlphaZero.correlation rho z) (lebesgue N) ∧
    |∫ z, AlphaZero.criticalTailKernel N alpha R z * AlphaZero.correlation rho z
      ∂lebesgue N| ≤ AlphaZero.criticalTailCost N p alpha R := by
  let F : ℕ → Profile N := fun n z => AlphaZero.criticalTailKernel N alpha R z *
    AlphaZero.correlation (f n) z
  let H : Profile N := fun z => AlphaZero.criticalTailKernel N alpha R z *
    AlphaZero.correlation rho z
  let B : ℝ := AlphaZero.criticalTailCost N p alpha R
  have hdata (n : ℕ) := full_class_far_tail_bound hN hp (hclass n) ha haN hac le_rfl hR
  have hFI (n : ℕ) : Integrable (F n) (lebesgue N) := (hdata n).1
  have hFn (n : ℕ) (z : Space N) : 0 ≤ F n z :=
    mul_nonneg (AlphaZero.criticalTailKernel_nonneg N alpha R z)
      (AlphaZero.correlation_nonneg (hclass n).nonnegative z)
  have hF : ∀ n, AEMeasurable (fun z => ENNReal.ofReal (F n z)) (lebesgue N) := fun n =>
    (hFI n).aemeasurable.ennreal_ofReal
  have hFB (n : ℕ) : (∫⁻ z, ENNReal.ofReal (F n z) ∂lebesgue N) ≤ ENNReal.ofReal B := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hFI n) (Eventually.of_forall (hFn n))]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hdata n).2)
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto (fun n => ENNReal.ofReal (F n z)) atTop
      (𝓝 (ENNReal.ofReal (H z))) := by
    filter_upwards [preloss_correlation_ae_tendsto hN
      (fun n => (hclass n).memLp_two) (fun n => (hclass n).moment_two)
      hrho hMrho hexterior] with z hz
    exact ENNReal.tendsto_ofReal (hz.const_mul (AlphaZero.criticalTailKernel N alpha R z))
  have heq : (∫⁻ z, ENNReal.ofReal (H z) ∂lebesgue N) =
      ∫⁻ z, liminf (fun n => ENNReal.ofReal (F n z)) atTop ∂lebesgue N := by
    apply lintegral_congr_ae
    filter_upwards [hpoint] with z hz
    exact hz.liminf_eq.symm
  have hfatou : (∫⁻ z, ENNReal.ofReal (H z) ∂lebesgue N) ≤ ENNReal.ofReal B := by
    rw [heq]
    refine (lintegral_liminf_le' (u := atTop) hF).trans ?_
    have hliminf : liminf (fun n => ∫⁻ z, ENNReal.ofReal (F n z) ∂lebesgue N) atTop ≤
        liminf (fun _ : ℕ => ENNReal.ofReal B) atTop :=
      liminf_le_liminf (f := (atTop : Filter ℕ)) (Eventually.of_forall hFB)
    simpa only [liminf_const] using hliminf
  have hHmeas : Measurable H :=
    (AlphaZero.criticalTailKernel_measurable N alpha R).mul (continuous_correlation hrho).measurable
  have hHnonneg (z : Space N) : 0 ≤ H z :=
    mul_nonneg (AlphaZero.criticalTailKernel_nonneg N alpha R z)
      (AlphaZero.correlation_nonneg hnonnegative z)
  have hHI : Integrable H (lebesgue N) :=
    ⟨hHmeas.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hHnonneg)).2 (hfatou.trans_lt ENNReal.ofReal_lt_top)⟩
  have hBnonneg : 0 ≤ B := (abs_nonneg _).trans (hdata 0).2
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfatou
  rw [ENNReal.toReal_ofReal hBnonneg] at hreal
  refine ⟨hHI, ?_⟩
  change |∫ z, H z ∂lebesgue N| ≤ B
  rw [abs_of_nonneg (integral_nonneg hHnonneg),
    integral_eq_lintegral_of_nonneg_ae (f := H) (Eventually.of_forall hHnonneg) hHmeas.aestronglyMeasurable]
  exact hreal

/-- The finite-ball actual far integral has the fixed-kernel DCT limit
even when the limit has only mass AT MOST one. -/
theorem preloss_fixed_alpha_cap_tendsto {N : ℕ} (hN : 1 ≤ N)
    {alpha : ℝ} (haN : alpha < (N : ℝ))
    {f : ℕ → Profile N} {rho : Profile N}
    (hf : ∀ n, MemLp (f n) 2 (lebesgue N)) (hMf : ∀ n, massL2 (f n) = 1)
    (hrho : MemLp rho 2 (lebesgue N)) (hMrho : massL2 rho ≤ 1)
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Error delta (f n) rho) atTop (𝓝 0)) (R : ℝ) :
    Tendsto (fun n => ∫ z, AlphaZero.cappedFarIntegrand alpha R (f n) z ∂lebesgue N) atTop
      (𝓝 (∫ z, AlphaZero.cappedFarIntegrand alpha R rho z ∂lebesgue N)) := by
  have hF (n : ℕ) : AEStronglyMeasurable (AlphaZero.cappedFarIntegrand alpha R (f n))
      (lebesgue N) :=
    ((AlphaZero.criticalFarKernel_measurable N alpha).mul
      (continuous_correlation (hf n)).measurable).aestronglyMeasurable.indicator measurableSet_ball
  have hbound (n : ℕ) : ∀ᵐ z ∂lebesgue N,
      ‖AlphaZero.cappedFarIntegrand alpha R (f n) z‖ ≤ TfcTf000.ballIndicator N R z := by
    apply Eventually.of_forall
    intro z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · have hK := AlphaZero.criticalFarKernel_abs_le_one haN.le z
      have hC := AlphaZero.correlation_abs_le (hf n) z
      rw [hMf n] at hC
      simp only [AlphaZero.cappedFarIntegrand, TfcTf000.ballIndicator, indicator_of_mem hz,
        Real.norm_eq_abs, abs_mul]
      simpa only [one_mul] using mul_le_mul hK hC (abs_nonneg _) zero_le_one
    · simp only [AlphaZero.cappedFarIntegrand, TfcTf000.ballIndicator, indicator_of_notMem hz, norm_zero, le_refl]
  have hpoint : ∀ᵐ z ∂lebesgue N, Tendsto
      (fun n => AlphaZero.cappedFarIntegrand alpha R (f n) z) atTop
      (𝓝 (AlphaZero.cappedFarIntegrand alpha R rho z)) := by
    filter_upwards [preloss_correlation_ae_tendsto hN hf hMf hrho hMrho hexterior] with z hc
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · simpa only [AlphaZero.cappedFarIntegrand, indicator_of_mem hz] using
        hc.const_mul (AlphaZero.criticalFarKernel N alpha z)
    · simp only [AlphaZero.cappedFarIntegrand, indicator_of_notMem hz]
      exact tendsto_const_nhds
  exact tendsto_integral_of_dominated_convergence (TfcTf000.ballIndicator N R) hF
    (memLp_one_iff_integrable.mp (TfcTf000.ballIndicator_memLp N 1 R)) hbound hpoint

/-- The same radius controls EVERY sequence member AND the deficient
limit. Whole far convergence is a conclusion, with no unit-limit premise. -/
theorem preloss_fixed_alpha_far_tendsto {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1))
    {f : ℕ → Profile N} {rho : Profile N}
    (hclass : ∀ n, DensityClass N (2 / p) (f n))
    (hrho : MemLp rho 2 (lebesgue N)) (hMrho : massL2 rho ≤ 1)
    (hnonnegative : NonnegativeAE rho)
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Error delta (f n) rho) atTop (𝓝 0)) :
    Tendsto (fun n => AlphaZero.farCorrelationIntegral alpha (f n)) atTop
      (𝓝 (AlphaZero.farCorrelationIntegral alpha rho)) := by
  have htailLimit (R : ℝ) (hR : 1 ≤ R) := preloss_fixed_alpha_tail_bound hN hp ha haN hac
    hclass hrho hMrho hnonnegative hexterior hR
  have hfarLimit : Integrable (fun z => AlphaZero.criticalFarKernel N alpha z *
      AlphaZero.correlation rho z) (lebesgue N) := by
    simpa only [criticalTailKernel_one] using (htailLimit 1 le_rfl).1
  apply Metric.tendsto_nhds.mpr
  intro epsilon hepsilon
  have hquarter : 0 < epsilon / 4 := div_pos hepsilon (by norm_num)
  have hcost := AlphaZero.criticalTailCost_tendsto hN hp ha haN hac
  obtain ⟨R, hR, hcostR⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (hcost.eventually (gt_mem_nhds hquarter))).exists
  have hcap := preloss_fixed_alpha_cap_tendsto hN haN
    (fun n => (hclass n).memLp_two) (fun n => (hclass n).moment_two) hrho hMrho hexterior R
  have hcapSmall : ∀ᶠ n in atTop,
      |(∫ z, AlphaZero.cappedFarIntegrand alpha R (f n) z ∂lebesgue N) -
        (∫ z, AlphaZero.cappedFarIntegrand alpha R rho z ∂lebesgue N)| < epsilon / 2 := by
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp hcap) (epsilon / 2) (half_pos hepsilon)
  have htailRho : |∫ z, AlphaZero.criticalTailKernel N alpha R z * AlphaZero.correlation rho z
      ∂lebesgue N| < epsilon / 4 := (htailLimit R hR).2.trans_lt hcostR
  filter_upwards [hcapSmall] with n hcn
  have htailN := full_class_far_tail_bound hN hp (hclass n) ha haN hac le_rfl hR
  have hfarN : Integrable (fun z => AlphaZero.criticalFarKernel N alpha z *
      AlphaZero.correlation (f n) z) (lebesgue N) := by
    simpa only [criticalTailKernel_one] using
      (full_class_far_tail_bound hN hp (hclass n) ha haN hac le_rfl (le_rfl : (1 : ℝ) ≤ 1)).1
  have htailNsmall : |∫ z, AlphaZero.criticalTailKernel N alpha R z *
      AlphaZero.correlation (f n) z ∂lebesgue N| < epsilon / 4 := htailN.2.trans_lt hcostR
  let cn : ℝ := ∫ z, AlphaZero.cappedFarIntegrand alpha R (f n) z ∂lebesgue N
  let c0 : ℝ := ∫ z, AlphaZero.cappedFarIntegrand alpha R rho z ∂lebesgue N
  let tn : ℝ := ∫ z, AlphaZero.criticalTailKernel N alpha R z * AlphaZero.correlation (f n) z ∂lebesgue N
  let t0 : ℝ := ∫ z, AlphaZero.criticalTailKernel N alpha R z * AlphaZero.correlation rho z ∂lebesgue N
  have htriangle : |(cn + tn) - (c0 + t0)| ≤ |cn - c0| + |tn| + |t0| := by
    calc
      _ = |((cn - c0) + tn) + (-t0)| := by congr 1; ring
      _ ≤ |(cn - c0) + tn| + |-t0| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_neg]
        exact add_le_add (abs_add_le (cn - c0) tn) (le_refl (|t0|))
  rw [Real.dist_eq, AlphaZero.farCorrelationIntegral_eq_cap_add_tail hfarN,
    AlphaZero.farCorrelationIntegral_eq_cap_add_tail hfarLimit]
  change |(cn + tn) - (c0 + t0)| < epsilon
  have hsum : |cn - c0| + |tn| + |t0| < epsilon := by
    change |cn - c0| < epsilon / 2 at hcn
    change |tn| < epsilon / 4 at htailNsmall
    change |t0| < epsilon / 4 at htailRho
    linarith
  exact htriangle.trans_lt hsum

/-- Actual full-domain Fubini and the paid near/far kernel identity give
this literal fixed-alpha energy splitting for densities before mass recovery as well. -/
theorem partial_rieszDensityEnergy_eq_near_far {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hnonnegative : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) :
    rieszDensityEnergy N alpha rho =
      (∫ z, rieszNearKernel N alpha z * AlphaZero.correlation rho z ∂lebesgue N) +
        rieszConstant N alpha * AlphaZero.farCorrelationIntegral alpha rho := by
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  have hint := partial_density_riesz_pair_integrable hparams hnonnegative hm h2
  have hnear := AlphaZero.weighted_correlation_integrable
    (AlphaZero.pairIntegrable_L2_L1 h2 (AlphaZero.rieszNear_integrable hN ha haN))
  have hrawfar := (AlphaZero.pairEnergy_first_order_identity hN ha haN h2 hint).1
  have hfar := hrawfar.const_mul (rieszConstant N alpha)
  change AlphaZero.pairEnergy (rieszKernel N alpha) rho rho = _
  rw [AlphaZero.pairEnergy_eq_correlation hint, AlphaZero.farCorrelationIntegral,
    ← integral_const_mul, ← integral_add hnear hfar]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change rieszKernel N alpha z * AlphaZero.correlation rho z =
      rieszNearKernel N alpha z * AlphaZero.correlation rho z +
        rieszConstant N alpha * (AlphaZero.criticalFarKernel N alpha z * AlphaZero.correlation rho z)
    rw [congrFun (rieszKernel_eq_near_add_far N alpha) z,
      congrFun (AlphaZero.rieszFar_eq_coefficient_raw haN) z]
    ring

/-- The actual analytic direct-method consumer. The only sequence inputs
are the original unit class and genuine exterior L2 errors. The limit
has finite powers and mass AT MOST one, with no recovered moment supplied.
Actual Gamma-Riesz interaction continuity is the conclusion. -/
theorem full_class_fixed_alpha_energy_tendsto_of_exterior {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1))
    {f : ℕ → Profile N} {rho : Profile N}
    (hclass : ∀ n, DensityClass N (2 / p) (f n))
    (hnonnegative : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (hMrho : massL2 rho ≤ 1)
    (hexterior : ∀ delta : ℝ, 0 < delta →
      Tendsto (fun n => exteriorL2Error delta (f n) rho) atTop (𝓝 0)) :
    Tendsto (fun n => rieszDensityEnergy N alpha (f n)) atTop
      (𝓝 (rieszDensityEnergy N alpha rho)) := by
  have hnear := preloss_fixed_alpha_near_tendsto hN ha haN
    (fun n => (hclass n).memLp_two) (fun n => (hclass n).moment_two) h2 hMrho hexterior
  have hfar := preloss_fixed_alpha_far_tendsto hN hp ha haN hac hclass h2 hMrho hnonnegative hexterior
  have hsum := hnear.add (hfar.const_mul (rieszConstant N alpha))
  rw [← partial_rieszDensityEnergy_eq_near_far hN hp ha haN hac hnonnegative hm h2] at hsum
  exact hsum.congr (fun n => (partial_rieszDensityEnergy_eq_near_far hN hp ha haN hac
    (hclass n).nonnegative (hclass n).memLp_m (hclass n).memLp_two).symm)

end TfcTf000.CriticalProfile
end
end


section

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual fixed-alpha recovery of BOTH moments on the extracted subsequence

F042 / TF029, original Section 1. The actual positive full-class supremum,
root legality and frozen two-moment gauge rule out either lost moment.
The centered maximizing sequence is an INTERNAL source input which the
remaining generic non-strict Riesz comparison must produce. Neither it
nor this supporting consumer is substituted for the final existence claim.
No maximizing limit, endpoint moment or ground is supplied as a premise.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace TfcTf000.CriticalProfile

/-- A positive ACTUAL interaction excludes a zero root, and the frozen
original gauge supplies a legal full-class trial with the exact denominator.
Both positive moments are derived from actual nonzero original-domain roots. -/
theorem partial_density_normalizing_trial {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hnonnegative : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N))
    (h2 : MemLp rho 2 (lebesgue N)) (hD : 0 < rieszDensityEnergy N alpha rho) :
    0 < localLq (2 / p) rho ∧ 0 < massL2 rho ∧
      ∃ tau : Profile N, DensityClass N (2 / p) tau ∧
        rieszDensityEnergy N alpha tau = rieszDensityEnergy N alpha rho /
          AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) alpha := by
  let params : Parameters := AlphaZero.zeroParameters N p (2 * p) alpha
  have hparams : params.IsAdmissible := criticalParameters_isAdmissible hN hp ha haN hac
  have hp0 : 0 < p := zero_lt_one.trans hp
  let v : Profile N := densityRoot p rho
  have hv : AdmissibleFunction params v := partial_root_admissible hp0 hm h2 alpha
  have hDroot : interaction params v = rieszDensityEnergy N alpha rho :=
    partial_root_interaction_eq_pair hparams hnonnegative hm h2
  have hvz : NonzeroAE v := by
    intro hz
    have hzero : interaction params v = 0 := P2Mass.interaction_eq_zero_of_ae_zero hparams.p_pos hz
    exact hD.ne' (hDroot.symm.trans hzero)
  have hA : 0 < localLq (2 / p) rho := by
    rw [← partial_root_massL2 hp0 hnonnegative]
    exact hv.massL2_pos hvz
  have hB : 0 < massL2 rho := by
    rw [← partial_root_localLq hp0 hnonnegative]
    exact P2Mass.localLq_pos (params := params) (u := v) hv hparams.q_pos hvz
  let w : Profile N := AlphaZero.normalizedProfile params v
  let tau : Profile N := absPow (N := N) p w
  have hw : AdmissibleFunction params w := AlphaZero.normalizedProfile_admissible hparams hv hvz
  have hclass : DensityClass N (2 / p) tau :=
    Eq.mp (by rfl) (normalized_critical_density_class hparams hv hvz (by rfl))
  have hpair : interaction params w = rieszDensityEnergy N alpha tau :=
    Eq.mp (by rfl) (AlphaZero.interaction_eq_pairEnergy hparams hw)
  have hQ : interaction params w = rieszDensityEnergy N alpha rho /
      AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) alpha := by
    calc
      _ = AlphaZero.quotient params v := AlphaZero.normalizedProfile_interaction_eq_quotient hparams hv hvz
      _ = _ := by
        change interaction params (densityRoot p rho) /
          (massL2 (densityRoot p rho) ^ AlphaZero.massExponent params *
            localLq (2 * p) (densityRoot p rho) ^ AlphaZero.localExponent params) = _
        rw [partial_root_interaction_eq_pair hparams hnonnegative hm h2,
          partial_root_massL2 hp0 hnonnegative, partial_root_localLq hp0 hnonnegative,
          AlphaZero.critical_massExponent hN hp alpha, AlphaZero.critical_localExponent hN hp alpha]
        rfl
  exact ⟨hA, hB, tau, hclass, hpair.symm.trans hQ⟩

/-- Literal no-loss argument at a FIXED positive alpha. Both strictly
positive original exponents are retained, including all m<1 sectors. -/
theorem fixed_alpha_moments_eq_one_of_energy_eq_supremum {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1)) {rho : Profile N}
    (hnonnegative : NonnegativeAE rho)
    (hm : MemLp rho (ENNReal.ofReal (2 / p)) (lebesgue N)) (hA : localLq (2 / p) rho ≤ 1)
    (h2 : MemLp rho 2 (lebesgue N)) (hB : massL2 rho ≤ 1)
    (henergy : rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha) :
    localLq (2 / p) rho = 1 ∧ massL2 rho = 1 := by
  have hS : 0 < unitDensitySupremum N p alpha := (unitDensitySupremum_bounds hN hp ha haN hac).1
  have hD : 0 < rieszDensityEnergy N alpha rho := by rw [henergy]; exact hS
  obtain ⟨hApos, hBpos, tau, htau, hrestored⟩ :=
    partial_density_normalizing_trial hN hp ha haN hac hnonnegative hm h2 hD
  have hbound := htau.rieszDensityEnergy_le_supremum hN hp ha haN hac
  rw [hrestored, henergy] at hbound
  have hdenpos := AlphaZero.criticalTrialDenominator_pos N p hApos hBpos alpha
  have hdenge : 1 ≤ AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) alpha := by
    have hmul := (div_le_iff₀ hdenpos).mp hbound
    nlinarith
  have hparams := criticalParameters_isAdmissible hN hp ha haN hac
  have heA : 0 < p * alpha / ((N : ℝ) * (p - 1)) := by
    rw [← AlphaZero.critical_massExponent hN hp alpha]
    exact AlphaZero.massExponent_pos hparams
  have heB : 0 < 1 - alpha / ((N : ℝ) * (p - 1)) := by
    rw [← AlphaZero.critical_localExponent hN hp alpha]
    exact AlphaZero.localExponent_pos hparams
  have hAle := Real.rpow_le_one hApos.le hA heA.le
  have hBle := Real.rpow_le_one hBpos.le hB heB.le
  constructor
  · apply le_antisymm hA
    by_contra hnot
    have hAlt : localLq (2 / p) rho < 1 := lt_of_not_ge hnot
    have hpowlt := Real.rpow_lt_one hApos.le hAlt heA
    have hdenlt : AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) alpha < 1 := by
      calc
        _ ≤ localLq (2 / p) rho ^ (p * alpha / ((N : ℝ) * (p - 1))) * 1 :=
          mul_le_mul_of_nonneg_left hBle (Real.rpow_nonneg hApos.le _)
        _ < 1 := by simpa only [mul_one] using hpowlt
    exact hdenlt.not_ge hdenge
  · apply le_antisymm hB
    by_contra hnot
    have hBlt : massL2 rho < 1 := lt_of_not_ge hnot
    have hpowlt := Real.rpow_lt_one hBpos.le hBlt heB
    have hdenlt : AlphaZero.criticalTrialDenominator N p (localLq (2 / p) rho) (massL2 rho) alpha < 1 := by
      calc
        _ ≤ 1 * massL2 rho ^ (1 - alpha / ((N : ℝ) * (p - 1))) :=
          mul_le_mul_of_nonneg_right hAle (Real.rpow_nonneg hBpos.le _)
        _ < 1 := by simpa only [one_mul] using hpowlt
    exact hdenlt.not_ge hdenge

/-- The original direct-method internal consumer: ACTUAL centered unit
maximizing sequence, ACTUAL extracted deficient limit, then BOTH recovered
moments and a maximizer against EVERY full nonradial class member.
The generic Riesz rearrangement producer remains a separate unpaid input
to the final existence theorem; it is not postulated by this declaration. -/
theorem centered_maximizing_sequence_attains_supremum {N : ℕ} (hN : 1 ≤ N)
    {p alpha : ℝ} (hp : 1 < p) (ha : 0 < alpha) (haN : alpha < (N : ℝ))
    (hac : alpha < (N : ℝ) * (p - 1))
    {f : ℕ → Profile N} (hclass : ∀ n, DensityClass N (2 / p) (f n))
    (hradial : ∀ n, CenteredRadial (f n))
    (hmax : Tendsto (fun n => rieszDensityEnergy N alpha (f n)) atTop
      (𝓝 (unitDensitySupremum N p alpha))) :
    ∃ rho : Profile N, CenteredRadial rho ∧ DensityClass N (2 / p) rho ∧
      rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha ∧
      ∀ tau : Profile N, DensityClass N (2 / p) tau →
        rieszDensityEnergy N alpha tau ≤ rieszDensityEnergy N alpha rho := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hm0 : 0 < 2 / p := div_pos two_pos hp0
  have hm2 : 2 / p < (2 : ℝ) := (div_lt_iff₀ hp0).2 (by linarith)
  obtain ⟨sigma, hsigma, rho, hradialRho, hnn, hmeas, hpoint, hm, hAm, h2, hM2, hExt⟩ :=
    centered_density_sequence_exterior_subsequence hN hm0 hm2 hclass hradial
  have hD := full_class_fixed_alpha_energy_tendsto_of_exterior hN hp ha haN hac
    (fun n => hclass (sigma n)) hnn hm h2 hM2 hExt
  have hmaxSigma : Tendsto (fun n => rieszDensityEnergy N alpha (f (sigma n))) atTop
      (𝓝 (unitDensitySupremum N p alpha)) := hmax.comp hsigma.tendsto_atTop
  have henergy : rieszDensityEnergy N alpha rho = unitDensitySupremum N p alpha :=
    (tendsto_nhds_unique hmaxSigma hD).symm
  obtain ⟨hAmOne, hM2One⟩ := fixed_alpha_moments_eq_one_of_energy_eq_supremum
    hN hp ha haN hac hnn hm hAm h2 hM2 henergy
  refine ⟨rho, hradialRho, ⟨hnn, hm, h2, hAmOne, hM2One⟩, henergy, ?_⟩
  intro tau htau
  rw [henergy]
  exact htau.rieszDensityEnergy_le_supremum hN hp ha haN hac

end TfcTf000.CriticalProfile
end
end
