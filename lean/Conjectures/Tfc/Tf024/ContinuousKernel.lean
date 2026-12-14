import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Conjectures.Tfc.Tf000.Definitions
open MeasureTheory TfcTf000
open scoped ENNReal Topology
namespace HardCap
theorem continuous_kernel_row {N : ℕ} {s t : ℝ≥0∞} [Fact (1≤s)] [Fact (1≤t)]
    [ENNReal.HolderConjugate s t] (hs : s≠∞) {K f : Profile N}
    (hK : MemLp K s volume) (hf : MemLp f t volume) :
    Continuous (fun x : Space N => ∫ y, K (x-y)*f y) := by
  let g (x : Space N) : C(Space N,Space N) := ⟨fun y => x-y,continuous_const.sub continuous_id⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g (continuous_fst.sub continuous_snd)
  have hmp (x : Space N) : MeasurePreserving (g x) volume volume := Measure.measurePreserving_sub_left _ _
  let k (x : Space N) := Lp.compMeasurePreserving (g x) (hmp x) (hK.toLp K)
  have hk : Continuous k := continuous_const.compMeasurePreservingLp hg hmp hs
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure (Space N)) s t
  have hc : Continuous (fun x => P (k x) (hf.toLp f)) := (P.flip (hf.toLp f)).continuous.comp hk
  apply hc.congr
  intro x
  change (ContinuousLinearMap.mul ℝ ℝ).lpPairing _ _ _ _ _ = _
  rw [ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  have hrow := (hmp x).quasiMeasurePreserving.ae hK.coeFn_toLp
  filter_upwards [Lp.coeFn_compMeasurePreserving (hK.toLp K) (hmp x),hrow,hf.coeFn_toLp] with y h1 h2 h3
  change (k x y)*(hf.toLp f y)=_
  change k x y = hK.toLp K (x-y) at h1
  change hK.toLp K (x-y)=K (x-y) at h2
  rw [h1,h2,h3]
end HardCap
