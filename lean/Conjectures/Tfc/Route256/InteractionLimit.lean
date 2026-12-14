import Conjectures.Tfc.Route256.ExistenceBounds
namespace GroundTilt
open MeasureTheory TfcRoute251 RedRadius Filter
open scoped Topology
theorem interaction_limit {v : ℕ → X3 → ℝ} {u : X3 → ℝ} (hu : MemLp (density u) tHLS μ)
    (hv : ∀ j, MemLp (density (v j)) tHLS μ) {B : ℝ} (hb : ∀ j, normT (density (v j)) ≤ B)
    (hl : Tendsto (fun j => normT (fun x => density (v j) x-density u x)) atTop (𝓝 0)) :
    Tendsto (fun j => TfcRoute251.DFun (v j)) atTop (𝓝 (TfcRoute251.DFun u)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have he (j : ℕ) := (hls_spec (hv j) hu).2.2
  have hm (j : ℕ) : dist (TfcRoute251.DFun (v j)) (TfcRoute251.DFun u) ≤
      CHLS * normT (fun x => density (v j) x - density u x) * (B + normT (density u)) := by
    rw [Real.dist_eq,density_pair,density_pair]
    exact (he j).trans (mul_le_mul_of_nonneg_left (add_le_add (hb j) (le_refl _)) (mul_nonneg CHLS_pos.le ENNReal.toReal_nonneg))
  exact squeeze_zero (fun _ => dist_nonneg) hm (by simpa using (hl.const_mul CHLS).mul_const (B + normT (density u)))
end GroundTilt
