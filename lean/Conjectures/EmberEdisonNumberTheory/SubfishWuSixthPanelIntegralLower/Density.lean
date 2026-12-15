import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthPanelIntegralLower.ArchivedBase
import Conjectures.EmberEdisonNumberTheory.SubfishWuSixthPanelIntegralLower.ContinuousProfile

/-
SPDX-License-Identifier: Apache-2.0
Upstream subfish-zhou/goldbach-lean, 591d56c105533ea4416870944e63dbdb6edc124e.
Adapted for Goldbach Proofs.
Sources: research/wu2008/src/WSrcSixthGainReduction.lean:11-13,
research/wu2008/src/WSrcSixthGainWeights.lean:12-15,52-57,
research/wu2008/src/WR2XiSixthContinuousGeometry.lean:10,23-38,
research/wu2008/src/WR2XiSixthContinuousReduction.lean:9, and
research/wu2008/src/WR2XiSixthContinuousDensity.lean:24-51.
-/

noncomputable section
namespace WuSource.SrcSixthGain
open Real Set MeasureTheory QuarterTrim
open scoped Classical

def endpoint : ℝ := (1/2-alpha-beta)/alpha
def upperX (z : ℝ) : ℝ := min beta (z-beta)

theorem scalar_bounds {s : ℝ} (hs : s ∈ Icc 2 endpoint) :
    1/2-alpha*s ∈ Icc (alpha+beta) (1/2-2*alpha) := by
  have he := (le_div_iff₀ alpha_pos).mp hs.2
  exact ⟨by linarith,by nlinarith [hs.1,alpha_pos]⟩

theorem scalar_interval : (2 : ℝ) ≤ endpoint := by
  norm_num [endpoint,alpha,beta]

end WuSource.SrcSixthGain

namespace WuPaper.R2Xi.SixthContinuous
open Real Set MeasureTheory QuarterTrim NodeExtension
open WuSource.SrcSixthGain WuTarget.W01Continuous
open scoped Classical Interval

def lowerX (z : ℝ) : ℝ := max alpha (z-1/4)

theorem slice_bounds {z : ℝ} (hz : z ∈ Icc (alpha+beta) (1/2-2*alpha)) :
    0 < lowerX z ∧ lowerX z ≤ upperX z ∧ 0 < z-upperX z ∧
      0 < z ∧ 0 < 1/2-z := by
  have hb : 0 < beta := StaircaseShrink.fixed_bounds.1
  have hab : alpha ≤ beta := StaircaseShrink.fixed_bounds.2.1.le
  have hbq : beta ≤ (1/4:ℝ) := by norm_num [beta]
  have hzq : z-1/4 ≤ beta := by
    have hnum : (1/2:ℝ)-2*alpha-1/4 ≤ beta := by norm_num [alpha,beta]
    linarith [hz.2]
  have hlow : lowerX z ≤ upperX z := by
    unfold lowerX upperX
    exact max_le (le_min hab (by linarith [hz.1]))
      (le_min hzq (by linarith))
  have hu : upperX z ≤ z-beta := min_le_right _ _
  exact ⟨alpha_pos.trans_le (le_max_left _ _),hlow,by linarith,
    by linarith [hz.1,alpha_pos],by linarith [hz.2,alpha_pos]⟩

def density (s : ℝ) : ℝ :=
  let z := 1/2-alpha*s
  log (upperX z*(z-lowerX z)/(lowerX z*(z-upperX z)))/(s*(1-2*alpha*s))

theorem density_continuous : ContinuousOn density (Icc 2 endpoint) := by
  have hU : Continuous (fun s : ℝ => upperX (1/2-alpha*s)) := by
    unfold upperX
    fun_prop
  have hL : Continuous (fun s : ℝ => lowerX (1/2-alpha*s)) := by
    unfold lowerX
    fun_prop
  apply ContinuousOn.div
  · apply ContinuousOn.log
    · exact (hU.continuousOn.mul
        ((by fun_prop : ContinuousOn (fun s : ℝ => 1/2-alpha*s) _).sub
          hL.continuousOn)).div
        (hL.continuousOn.mul
          ((by fun_prop : ContinuousOn (fun s : ℝ => 1/2-alpha*s) _).sub
            hU.continuousOn))
        (fun s hs => (mul_pos (slice_bounds (scalar_bounds hs)).1
          (slice_bounds (scalar_bounds hs)).2.2.1).ne')
    · intro s hs
      have hg := slice_bounds (scalar_bounds hs)
      exact (div_pos (mul_pos (hg.1.trans_le hg.2.1)
        (by linarith [hg.1,hg.2.1]))
        (mul_pos hg.1 hg.2.2.1)).ne'
  · exact continuousOn_id.mul
      (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
  · intro s hs
    have hg := slice_bounds (scalar_bounds hs)
    have h1 : 0 < s := by linarith [hs.1]
    have h2 : 0 < 1/2-alpha*s := hg.2.2.2.1
    have h3 : 0 < 1-2*alpha*s := by linarith [h2]
    exact (mul_pos h1 h3).ne'

theorem density_integrable : IntervalIntegrable density volume 2 endpoint := by
  apply ContinuousOn.intervalIntegrable
  simpa only [uIcc_of_le scalar_interval] using density_continuous

theorem gain_integrand_integrable (x : Fin 9 → ℝ) :
    IntervalIntegrable (fun s => density s*hContinuous x s) volume 2 endpoint :=
  density_integrable.mul_continuousOn (hContinuous_continuous x).continuousOn

end WuPaper.R2Xi.SixthContinuous
