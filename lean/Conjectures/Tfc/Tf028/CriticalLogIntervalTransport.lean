import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

noncomputable section

open Set MeasureTheory
open scoped Topology

namespace TfcTf000.CriticalLog

/-- The actual primitive used in the full dimension-one transport comparison. -/
def intervalLogJacobianPrimitive (dtau : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s : ℝ in (0 : ℝ)..x, Real.log (dtau s)

/-- Native finite-interval Jensen, with a closed positive image range. -/
theorem log_interval_jensen {a b c : ℝ} (hab : a < b) (hc : 0 < c)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b))
    (hlower : ∀ s ∈ Icc a b, c ≤ f s) :
    (1 / (b - a)) * (∫ s : ℝ in a..b, Real.log (f s)) ≤
      Real.log ((1 / (b - a)) * (∫ s : ℝ in a..b, f s)) := by
  have hpositive : ∀ s ∈ Icc a b, 0 < f s :=
    fun s hs => hc.trans_le (hlower s hs)
  have hlog : ContinuousOn (fun s : ℝ => Real.log (f s)) (Icc a b) :=
    hf.log (fun s hs => (hpositive s hs).ne')
  have hfi : IntegrableOn f (Ioc a b) volume :=
    (hf.intervalIntegrable_of_Icc hab.le).1
  have hgi : IntegrableOn (Real.log ∘ f) (Ioc a b) volume :=
    (hlog.intervalIntegrable_of_Icc hab.le).1
  have hfs : ∀ᵐ s : ℝ ∂volume.restrict (Ioc a b), f s ∈ Ici c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hlower s ⟨hs.1.le, hs.2⟩
  have hsubset : Ici c ⊆ Ioi (0 : ℝ) :=
    fun s hs => hc.trans_le hs
  have hconcave : ConcaveOn ℝ (Ici c) Real.log :=
    ConcaveOn.subset (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi)
      hsubset (convex_Ici c)
  have hcontinuous : ContinuousOn Real.log (Ici c) :=
    Real.continuousOn_log.mono (fun s hs => (hc.trans_le hs).ne')
  have hmass : volume (Ioc a b) ≠ 0 := by
    rw [Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hfinite : volume (Ioc a b) ≠ ⊤ := by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  have hj : (⨍ s in Ioc a b, Real.log (f s)) ≤
      Real.log (⨍ s in Ioc a b, f s) :=
    hconcave.le_map_set_average hcontinuous isClosed_Ici hmass hfinite hfs hfi hgi
  simpa only [setAverage_eq, Real.volume_real_Ioc_of_le hab.le, smul_eq_mul,
    one_div, intervalIntegral.integral_of_le hab.le] using hj

/-- The interval comparison includes every endpoint pair and both sides of zero.
The actual source cumulative-mass transport must separately supply these jets. -/
theorem interval_transport_log_tangent {R c : ℝ} (hR : 0 < R) (hc : 0 < c)
    {tau dtau : ℝ → ℝ}
    (hd : ContinuousOn dtau (Icc (-R) R))
    (hjet : ∀ s ∈ Icc (-R) R, HasDerivAt tau (dtau s) s)
    (hlower : ∀ s ∈ Icc (-R) R, c ≤ dtau s)
    {x y : ℝ} (hx : x ∈ Icc (-R) R) (hy : y ∈ Icc (-R) R) (hxy : x < y) :
    (intervalLogJacobianPrimitive dtau y - intervalLogJacobianPrimitive dtau x) /
        (y - x) ≤ Real.log (|tau y - tau x| / |y - x|) := by
  have hsubset : Icc x y ⊆ Icc (-R) R :=
    fun s hs => ⟨hx.1.trans hs.1, hs.2.trans hy.2⟩
  have hdxy : ContinuousOn dtau (Icc x y) := hd.mono hsubset
  have hlog : ContinuousOn (fun s : ℝ => Real.log (dtau s)) (Icc (-R) R) :=
    hd.log (fun s hs => (hc.trans_le (hlower s hs)).ne')
  have h0x : uIcc (0 : ℝ) x ⊆ Icc (-R) R := by
    change Icc (min (0 : ℝ) x) (max (0 : ℝ) x) ⊆ Icc (-R) R
    exact Icc_subset_Icc (le_min (neg_nonpos.mpr hR.le) hx.1)
      (max_le hR.le hx.2)
  have hlog0x : IntervalIntegrable (fun s : ℝ => Real.log (dtau s)) volume 0 x :=
    (hlog.mono h0x).intervalIntegrable
  have hlogxy : IntervalIntegrable (fun s : ℝ => Real.log (dtau s)) volume x y :=
    (hlog.mono hsubset).intervalIntegrable_of_Icc hxy.le
  have hprimitive : intervalLogJacobianPrimitive dtau y -
      intervalLogJacobianPrimitive dtau x = ∫ s : ℝ in x..y, Real.log (dtau s) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hlog0x hlogxy
    unfold intervalLogJacobianPrimitive
    linarith
  have hdtau : IntervalIntegrable dtau volume x y :=
    hdxy.intervalIntegrable_of_Icc hxy.le
  have hjetxy : ∀ s ∈ uIcc x y, HasDerivAt tau (dtau s) s := by
    intro s hs
    rw [uIcc_of_le hxy.le] at hs
    exact hjet s (hsubset hs)
  have hFTC : (∫ s : ℝ in x..y, dtau s) = tau y - tau x :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hjetxy hdtau
  have hIpos : 0 < ∫ s : ℝ in x..y, dtau s := by
    apply intervalIntegral.integral_pos hxy hdxy
    · intro s hs
      exact (hc.trans_le (hlower s (hsubset ⟨hs.1.le, hs.2⟩))).le
    · exact ⟨x, ⟨le_rfl, hxy.le⟩, hc.trans_le (hlower x hx)⟩
  have htaupos : 0 < tau y - tau x := hFTC ▸ hIpos
  have hj := log_interval_jensen hxy hc hdxy
    (fun s hs => hlower s (hsubset hs))
  rw [hFTC] at hj
  calc
    (intervalLogJacobianPrimitive dtau y - intervalLogJacobianPrimitive dtau x) /
        (y - x) = (1 / (y - x)) *
          (∫ s : ℝ in x..y, Real.log (dtau s)) := by rw [hprimitive]; ring
    _ ≤ Real.log ((1 / (y - x)) * (tau y - tau x)) := hj
    _ = Real.log (|tau y - tau x| / |y - x|) := by
      rw [abs_of_pos htaupos, abs_of_pos (sub_pos.mpr hxy)]
      congr 1
      ring

end TfcTf000.CriticalLog
