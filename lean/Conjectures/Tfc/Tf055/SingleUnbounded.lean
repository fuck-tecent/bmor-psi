import Conjectures.Tfc.Tf055.PackForceEq

-- Conjectures.Tfc.Tf055.Unbounded
section UnitConjecturesTfcTf055Unbounded
open Filter Topology
namespace TF55
variable {ι : Type} [TopologicalSpace ι]

theorem unboundedSeq {U : Submodule ℝ (Bundle ι)} {Y : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : Bundle ι →ₗ[ℝ] Y)
    (h : ¬ ∃ C : ℝ, ∀ w ∈ U, ‖w.1‖ ≤ C*‖L w‖) :
    ∃ w : ℕ → Bundle ι, (∀ i, w i ∈ U) ∧ (∀ i, ‖(w i).1‖ = 1) ∧
      Tendsto (fun i => L (w i)) atTop (𝓝 0) := by
  push Not at h
  have pick (i : ℕ) : ∃ w ∈ U, ‖w.1‖ = 1 ∧ ‖L w‖ ≤ 1/((i:ℝ)+1) := by
    obtain ⟨v,hv,hl⟩ := h ((i:ℝ)+1)
    have hp : 0 < ‖v.1‖ := lt_of_le_of_lt (by positivity) hl
    refine ⟨‖v.1‖⁻¹ • v,U.smul_mem _ hv,?_,?_⟩
    · rw [Prod.smul_fst,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖v.1‖⁻¹),
        inv_mul_cancel₀ hp.ne']
    · rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖v.1‖⁻¹),
        ←div_eq_inv_mul]
      exact (div_le_div_iff₀ hp (by positivity : 0 < (i:ℝ)+1)).mpr (by linarith only [hl])
  choose w hu hw he using pick
  refine ⟨w,hu,hw,tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun i => norm_nonneg (L (w i))) he tendsto_one_div_add_atTop_nhds_zero_nat

end TF55
end UnitConjecturesTfcTf055Unbounded
