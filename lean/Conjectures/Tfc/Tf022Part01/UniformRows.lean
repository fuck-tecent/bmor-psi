import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Conjectures.Tfc.Tf000.Definitions
open MeasureTheory TfcTf000
open scoped ENNReal Topology
namespace HardCap
theorem uniform_kernel_rows {ι : Type*} {N : ℕ} {s t : ℝ≥0∞} [Fact (1≤s)] [Fact (1≤t)]
    [ENNReal.HolderConjugate s t] (hs : s≠∞) {K : Profile N} (f : ι → Profile N)
    (hK : MemLp K s volume) (hf : ∀ i, MemLp (f i) t volume)
    {B : ℝ} (hB : ∀ i, ‖(hf i).toLp (f i)‖≤B) (x₀ : Space N) {ε : ℝ} (he : 0<ε) :
    ∃ δ>0, ∀ x, dist x x₀<δ → ∀ i, dist (∫ y, K (x-y)*f i y) (∫ y, K (x₀-y)*f i y)<ε := by
  let g (x : Space N) : C(Space N,Space N) := ⟨fun y => x-y,continuous_const.sub continuous_id⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g (continuous_fst.sub continuous_snd)
  have hmp (x : Space N) : MeasurePreserving (g x) volume volume := Measure.measurePreserving_sub_left _ _
  let k (x : Space N) := Lp.compMeasurePreserving (g x) (hmp x) (hK.toLp K)
  have hk : Continuous k := continuous_const.compMeasurePreservingLp hg hmp hs
  let P := (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure (Space N)) s t
  have eqrow (i : ι) (x : Space N) : P (k x) ((hf i).toLp (f i)) = ∫ y, K (x-y)*f i y := by
    change (ContinuousLinearMap.mul ℝ ℝ).lpPairing _ _ _ _ _ = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    have hrow := (hmp x).quasiMeasurePreserving.ae hK.coeFn_toLp
    filter_upwards [Lp.coeFn_compMeasurePreserving (hK.toLp K) (hmp x),hrow,(hf i).coeFn_toLp] with y h1 h2 h3
    change (k x y)*((hf i).toLp (f i) y)=_
    change k x y = hK.toLp K (x-y) at h1
    change hK.toLp K (x-y)=K (x-y) at h2
    rw [h1,h2,h3]
  let C := ‖P‖*(|B|+1)+1
  have hc : 0<C := by dsimp [C]; positivity
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hk.continuousAt (x:=x₀)) (ε/C) (div_pos he hc)
  refine ⟨δ,hδ,?_⟩
  intro x hx i
  rw [←eqrow i x,←eqrow i x₀,dist_eq_norm,←ContinuousLinearMap.sub_apply,←map_sub]
  have h1 := (P (k x-k x₀)).le_opNorm ((hf i).toLp (f i))
  have h2 := P.le_opNorm (k x-k x₀)
  have h3 := hd hx
  rw [dist_eq_norm] at h3
  have hb : ‖(hf i).toLp (f i)‖ ≤ |B|+1 := by linarith [hB i,le_abs_self B]
  calc
    _ ≤ (‖P‖*‖k x-k x₀‖)*(|B|+1) := h1.trans (mul_le_mul h2 hb (norm_nonneg _) (by positivity))
    _ ≤ ‖k x-k x₀‖*C := by dsimp [C]; nlinarith [norm_nonneg (k x-k x₀)]
    _ < ε := (lt_div_iff₀ hc).1 h3
end HardCap
