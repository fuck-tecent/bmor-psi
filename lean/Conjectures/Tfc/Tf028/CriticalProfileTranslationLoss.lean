import Conjectures.Tfc.Tf028.AlphaZeroCriticalCorrelation
import Conjectures.Tfc.Tf028.CriticalProfileRadialCompactness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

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
