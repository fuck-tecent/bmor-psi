import Conjectures.Tfc.Tf004.LargeQKernel
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Topology.Separation.Hausdorff

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt module paths and proofs to the 4.36.0 checker.

/-!
# K2: strict positive-kernel averaging and logarithmic oscillation

Strictness follows from a nonempty open subset of the actual inner ball.
Continuity on its closure pays that subset even when an extremum is on the
sphere. Its positive Lebesgue measure and the strictly positive Riesz kernel
off the null diagonal rule out equality in the finite integral comparison.
There is no uniform contraction factor over states or over alpha.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TfcTf000.LargeQ
open Endpoint SmallSetInteraction

def profileLogRatio {N : ℕ} (v1 v2 : Profile N) : Profile N :=
  fun x => Real.log (v1 x) - Real.log (v2 x)

def kernelLogRatio (N : ℕ) (alpha p : ℝ) (v1 v2 : Profile N) : Profile N :=
  fun x => Real.log (profileKernel N alpha p v1 x) -
    Real.log (profileKernel N alpha p v2 x)

theorem profileLogRatio_continuousOn {N : ℕ} {v1 v2 : Profile N}
    (h1C : ContinuousOn v1 (closedUnitBall N)) (h2C : ContinuousOn v2 (closedUnitBall N))
    (h1 : ∀ x ∈ closedUnitBall N, 1 ≤ v1 x) (h2 : ∀ x ∈ closedUnitBall N, 1 ≤ v2 x) :
    ContinuousOn (profileLogRatio v1 v2) (closedUnitBall N) :=
  (h1C.log (fun x hx => (zero_lt_one.trans_le (h1 x hx)).ne')).sub
    (h2C.log (fun x hx => (zero_lt_one.trans_le (h2 x hx)).ne'))

theorem profileDensity_ratio {N : ℕ} {p : ℝ} {v1 v2 : Profile N}
    (h1 : ∀ x ∈ closedUnitBall N, 1 ≤ v1 x) (h2 : ∀ x ∈ closedUnitBall N, 1 ≤ v2 x)
    {y : Space N} (hy : y ∈ unitBall N) :
    profileDensity p v1 y = Real.exp (p * profileLogRatio v1 v2 y) * profileDensity p v2 y := by
  have h1p := zero_lt_one.trans_le (h1 y (Metric.ball_subset_closedBall hy))
  have h2p := zero_lt_one.trans_le (h2 y (Metric.ball_subset_closedBall hy))
  simp only [profileDensity, indicator_of_mem hy, absPow, abs_of_pos h1p, abs_of_pos h2p]
  rw [Real.rpow_def_of_pos h1p, Real.rpow_def_of_pos h2p, ← Real.exp_add]
  congr 1
  unfold profileLogRatio
  ring

/-- A strict closed-ball value yields a strict INNER open set; boundary
extrema are not silently treated as positive-measure points. -/
theorem exists_inner_gt_of_closed_lower {N : ℕ} {f : Profile N} {A : ℝ}
    (hf : ContinuousOn f (closedUnitBall N))
    (hlower : ∀ x ∈ closedUnitBall N, A ≤ f x)
    (hstrict : ∃ x ∈ closedUnitBall N, A < f x) :
    ∃ y ∈ unitBall N, A < f y := by
  classical
  by_contra! hno
  have heq : EqOn f (fun _ => A) (unitBall N) := fun x hx =>
    le_antisymm (hno x hx) (hlower x (Metric.ball_subset_closedBall hx))
  have hclosure : closedUnitBall N ⊆ closure (unitBall N) := by
    rw [unitBall, closure_ball (0 : Space N) one_ne_zero]
    exact Subset.rfl
  have heqClosed := heq.of_subset_closure hf continuousOn_const
    Metric.ball_subset_closedBall hclosure
  obtain ⟨x, hx, hlt⟩ := hstrict
  exact (ne_of_gt hlt) (heqClosed hx)

/-- The fundamental K2 strict comparison is an actual finite integral fact. -/
theorem profileKernel_strict_lower_of_log_bound {N : ℕ} (hN : 1 ≤ N) {alpha p A : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp : 0 < p) {v1 v2 : Profile N}
    (h1C : ContinuousOn v1 (closedUnitBall N)) (h2C : ContinuousOn v2 (closedUnitBall N))
    (h1 : ∀ x ∈ closedUnitBall N, 1 ≤ v1 x) (h2 : ∀ x ∈ closedUnitBall N, 1 ≤ v2 x)
    (hlower : ∀ x ∈ closedUnitBall N, A ≤ profileLogRatio v1 v2 x)
    (hstrict : ∃ x ∈ closedUnitBall N, A < profileLogRatio v1 v2 x)
    (x : Space N) :
    Real.exp (p * A) * profileKernel N alpha p v2 x < profileKernel N alpha p v1 x := by
  classical
  letI : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hN⟩⟩
  letI : (lebesgue N).IsOpenPosMeasure := by unfold lebesgue; infer_instance
  let c := Real.exp (p * A)
  let f : Profile N := fun y => c * (rieszKernel N alpha (x - y) * profileDensity p v2 y)
  let g : Profile N := fun y => rieszKernel N alpha (x - y) * profileDensity p v1 y
  have hf : Integrable f (lebesgue N) :=
    ((profileKernel_row_and_continuous hN ha haN hp.le h2C).1 x).const_mul c
  have hg : Integrable g (lebesgue N) :=
    (profileKernel_row_and_continuous hN ha haN hp.le h1C).1 x
  have hle : f ≤ᵐ[lebesgue N] g := by
    filter_upwards [] with y
    by_cases hy : y ∈ unitBall N
    · have hrho : c * profileDensity p v2 y ≤ profileDensity p v1 y := by
        rw [profileDensity_ratio h1 h2 hy]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (hlower y (Metric.ball_subset_closedBall hy)) hp.le))
          (zero_le_one.trans (profileDensity_one_le hp.le h2 hy))
      calc
        f y = rieszKernel N alpha (x - y) * (c * profileDensity p v2 y) := by dsimp [f]; ring
        _ ≤ g y := mul_le_mul_of_nonneg_left hrho (rieszKernel_nonneg ha haN (x - y))
    · simp only [f, g, profileDensity, indicator_of_notMem hy, mul_zero, le_refl]
  let S : Set (Space N) := unitBall N ∩ (profileLogRatio v1 v2) ⁻¹' Ioi A
  have hS : IsOpen S :=
    ((profileLogRatio_continuousOn h1C h2C h1 h2).mono Metric.ball_subset_closedBall).isOpen_inter_preimage
      Metric.isOpen_ball isOpen_Ioi
  have hSne : S.Nonempty := by
    obtain ⟨y, hy, hlt⟩ := exists_inner_gt_of_closed_lower
      (profileLogRatio_continuousOn h1C h2C h1 h2) hlower hstrict
    exact ⟨y, hy, hlt⟩
  have hSmeasure : lebesgue N S ≠ 0 := hS.measure_ne_zero (lebesgue N) hSne
  have hne : ∀ᵐ y ∂lebesgue N, y ≠ x := by
    simpa [lebesgue] using (volume : Measure (Space N)).ae_ne x
  have hneIntegral : (∫ y, f y ∂lebesgue N) ≠ ∫ y, g y ∂lebesgue N := by
    intro heq
    have hae := (integral_eq_iff_of_ae_le hf hg hle).mp heq
    obtain ⟨y, hy, hyeq, hyne⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hSmeasure
      (ae_restrict_of_ae (hae.and hne))
    have hxy : x - y ≠ 0 := fun h => hyne (sub_eq_zero.mp h).symm
    have hk : 0 < rieszKernel N alpha (x - y) := rieszKernel_pos_of_ne_zero ha haN hxy
    have hrho : c * profileDensity p v2 y < profileDensity p v1 y := by
      rw [profileDensity_ratio h1 h2 hy.1]
      exact mul_lt_mul_of_pos_right
        (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hy.2 hp))
        (zero_lt_one.trans_le (profileDensity_one_le hp.le h2 hy.1))
    have hlt : f y < g y := by
      calc
        f y = rieszKernel N alpha (x - y) * (c * profileDensity p v2 y) := by dsimp [f]; ring
        _ < g y := mul_lt_mul_of_pos_left hrho hk
    exact (ne_of_lt hlt) hyeq
  have hi : (∫ y, f y ∂lebesgue N) < ∫ y, g y ∂lebesgue N :=
    lt_of_le_of_ne (integral_mono_ae hf hg hle) (by simpa only [ne_eq, eq_comm] using hneIntegral)
  simpa only [f, g, profileKernel, densityPotential, integral_const_mul] using hi

theorem profileKernel_ratio_strict_bounds {N : ℕ} (hN : 1 ≤ N) {alpha p A B : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp : 0 < p) {v1 v2 : Profile N}
    (h1C : ContinuousOn v1 (closedUnitBall N)) (h2C : ContinuousOn v2 (closedUnitBall N))
    (h1 : ∀ x ∈ closedUnitBall N, 1 ≤ v1 x) (h2 : ∀ x ∈ closedUnitBall N, 1 ≤ v2 x)
    (hlower : ∀ x ∈ closedUnitBall N, A ≤ profileLogRatio v1 v2 x)
    (hupper : ∀ x ∈ closedUnitBall N, profileLogRatio v1 v2 x ≤ B)
    (hA : ∃ x ∈ closedUnitBall N, profileLogRatio v1 v2 x = A)
    (hB : ∃ x ∈ closedUnitBall N, profileLogRatio v1 v2 x = B) (hAB : A < B)
    {x : Space N} (hx : x ∈ closedUnitBall N) :
    Real.exp (p * A) < profileKernel N alpha p v1 x / profileKernel N alpha p v2 x ∧
      profileKernel N alpha p v1 x / profileKernel N alpha p v2 x < Real.exp (p * B) := by
  have hl := profileKernel_strict_lower_of_log_bound hN ha haN hp h1C h2C h1 h2 hlower
    (by obtain ⟨y, hy, heq⟩ := hB; refine ⟨y, hy, ?_⟩; rw [heq]; exact hAB) x
  have hu := profileKernel_strict_lower_of_log_bound hN ha haN hp h2C h1C h2 h1
    (A := -B) (fun y hy => by
      have h := hupper y hy
      dsimp [profileLogRatio] at h ⊢
      linarith)
    (by
      obtain ⟨y, hy, heq⟩ := hA
      refine ⟨y, hy, ?_⟩
      dsimp [profileLogRatio] at heq ⊢
      linarith) x
  have hK2 := profileKernel_pos hN ha haN hp.le h2C h2 hx
  constructor
  · exact (lt_div_iff₀ hK2).mpr hl
  · have he : Real.exp (p * B) * Real.exp (p * (-B)) = 1 := by
      rw [← Real.exp_add]
      convert Real.exp_zero using 1 <;> ring
    have hupperK : profileKernel N alpha p v1 x < Real.exp (p * B) * profileKernel N alpha p v2 x := by
      calc
        profileKernel N alpha p v1 x =
            Real.exp (p * B) * (Real.exp (p * (-B)) * profileKernel N alpha p v1 x) := by
              rw [← mul_assoc, he, one_mul]
        _ < _ := mul_lt_mul_of_pos_left hu (Real.exp_pos _)
    exact (div_lt_iff₀ hK2).mpr hupperK

theorem kernelLogRatio_continuousOn {N : ℕ} (hN : 1 ≤ N) {alpha p : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp : 0 ≤ p) {v1 v2 : Profile N}
    (h1C : ContinuousOn v1 (closedUnitBall N)) (h2C : ContinuousOn v2 (closedUnitBall N))
    (h1 : ∀ x ∈ closedUnitBall N, 1 ≤ v1 x) (h2 : ∀ x ∈ closedUnitBall N, 1 ≤ v2 x) :
    ContinuousOn (kernelLogRatio N alpha p v1 v2) (closedUnitBall N) :=
  (((profileKernel_row_and_continuous hN ha haN hp h1C).2.continuousOn).log
      (fun x hx => (profileKernel_pos hN ha haN hp h1C h1 hx).ne')).sub
    (((profileKernel_row_and_continuous hN ha haN hp h2C).2.continuousOn).log
      (fun x hx => (profileKernel_pos hN ha haN hp h2C h2 hx).ne'))

/-- Literal strict K2 oscillation: the logarithmic kernel-ratio difference
between ANY two closed-ball points is less than p times the profile range. -/
theorem kernelLogRatio_strict_oscillation {N : ℕ} (hN : 1 ≤ N) {alpha p A B : ℝ}
    (ha : 0 < alpha) (haN : alpha < (N : ℝ)) (hp : 0 < p) {v1 v2 : Profile N}
    (h1C : ContinuousOn v1 (closedUnitBall N)) (h2C : ContinuousOn v2 (closedUnitBall N))
    (h1 : ∀ x ∈ closedUnitBall N, 1 ≤ v1 x) (h2 : ∀ x ∈ closedUnitBall N, 1 ≤ v2 x)
    (hlower : ∀ x ∈ closedUnitBall N, A ≤ profileLogRatio v1 v2 x)
    (hupper : ∀ x ∈ closedUnitBall N, profileLogRatio v1 v2 x ≤ B)
    (hA : ∃ x ∈ closedUnitBall N, profileLogRatio v1 v2 x = A)
    (hB : ∃ x ∈ closedUnitBall N, profileLogRatio v1 v2 x = B) (hAB : A < B)
    {x y : Space N} (hx : x ∈ closedUnitBall N) (hy : y ∈ closedUnitBall N) :
    kernelLogRatio N alpha p v1 v2 x - kernelLogRatio N alpha p v1 v2 y < p * (B - A) := by
  have hbx := profileKernel_ratio_strict_bounds hN ha haN hp h1C h2C h1 h2
    hlower hupper hA hB hAB hx
  have hby := profileKernel_ratio_strict_bounds hN ha haN hp h1C h2C h1 h2
    hlower hupper hA hB hAB hy
  have hK1x := profileKernel_pos hN ha haN hp.le h1C h1 hx
  have hK2x := profileKernel_pos hN ha haN hp.le h2C h2 hx
  have hK1y := profileKernel_pos hN ha haN hp.le h1C h1 hy
  have hK2y := profileKernel_pos hN ha haN hp.le h2C h2 hy
  have hxlog := Real.log_lt_log (div_pos hK1x hK2x) hbx.2
  have hylog := Real.log_lt_log (Real.exp_pos (p * A)) hby.1
  rw [Real.log_exp, Real.log_div hK1x.ne' hK2x.ne'] at hxlog
  rw [Real.log_exp, Real.log_div hK1y.ne' hK2y.ne'] at hylog
  dsimp [kernelLogRatio]
  linarith

end TfcTf000.LargeQ
