import Conjectures.Tfc.Tf024.PatchScaling
import Conjectures.Tfc.Tf024.InsertionLimits
import Conjectures.Tfc.Tf001.BoundaryVariation
namespace HardCap
open TfcTf000 MeasureTheory Filter OuterShell SmallSetInteraction
open scoped Topology ENNReal
theorem zero_patch_integral {a : Parameters} {u : Profile a.N} (h : IsGroundState a u) (hp : a.p<2)
    {S : Set (Space a.N)} (hS : MeasurableSet S) (hfin : lebesgue a.N S ≠ ∞)
    (hz : ∀ᵐ x ∂lebesgue a.N, x∈S → u x=0) : (∫ x in S, potential a u x ∂lebesgue a.N) ≤ 0 := by
  have sol := h.isSolution
  have data (t : ℝ) (ht : 0<t) := insert_data sol.1 h.isAdmissible sol.2.1 sol.2.2.1 ht hS hfin hz
  let w := fun t : ℝ => insert u t S
  let I := ∫ x in S, potential a u x ∂lebesgue a.N
  let D := densitySelfInteraction a.N a.alpha (constantPatch a.N 1 S)
  have hw : ∀ᶠ t in 𝓝[>] (0:ℝ), AdmissibleFunction a (w t) ∧ NonzeroAE (w t) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
    exact ⟨(data t ht).1,(data t ht).2.2.1⟩
  have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t^a.p := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t) using Real.rpow_pos_of_pos ht _
  have hc := (insertion_cost_limit (A := (lebesgue a.N).real S) hp h.isAdmissible.q_gt_p).congr'
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), _ = (localEnergy a (w t)-localEnergy a u)/t^a.p from by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
      rw [(data t ht).2.2.2.1])
  have hd := (insertion_interaction_limit (I := I) (D := D) h.isAdmissible.p_pos).congr'
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), _ = (interaction a (w t)-interaction a u)/t^a.p from by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0<t)
      rw [(data t ht).2.2.2.2,patch_scaling])
  have H := h.normalized_first_variation_nonnegative hw hm (small_positive_power h.isAdmissible.p_pos) hc hd
  have hh : 2*I/(2*a.p) ≤ 0 := by linarith
  exact le_of_not_gt fun hI => (not_lt_of_ge hh) (div_pos (mul_pos two_pos hI) (mul_pos two_pos h.isAdmissible.p_pos))
end HardCap
