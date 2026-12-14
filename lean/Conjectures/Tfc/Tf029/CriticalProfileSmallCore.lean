import Conjectures.Tfc.Tf029.CriticalProfileExterior
import Conjectures.Tfc.Tf029.AlphaZeroCriticalCorrelation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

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
