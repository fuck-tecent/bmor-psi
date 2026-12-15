import Conjectures.Goldbach.Ogp01Maass.PhaseModel
import Conjectures.Goldbach.Ogp01Maass.PhaseScales
import Conjectures.Goldbach.Ogp01Maass.SieveConclusion
import Conjectures.Goldbach.Ogp01Maass.InteriorEstimate
noncomputable section
namespace MaassReduction.Harcos
open Finset DeltaShift Filter
open scoped ComplexConjugate

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}

set_option maxHeartbeats 800000 in
theorem ap_normalized (H : Form χ f a) (hn : Normalized f a) : SmoothAP N a := by
  obtain ⟨J₀,hJ⟩ := MaassMode.globalBound H.level H.smooth.continuousOn H.modular
  let J := max 1 J₀
  have hj : 1 ≤ J := le_max_left _ _
  have hf (z : ℂ) (hz : 0 < z.im) : ‖f z‖ ≤ J := (hJ z hz).trans (le_max_right _ _)
  obtain ⟨D,ht⟩ := phase_test
  have hs := MaassMode.second H.level H.nonzero H.smooth.continuousOn H.modular H.eigen
  obtain ⟨k,L,hk⟩ := construct_all H hn hs D J 1 (zero_lt_one.trans_le hj) one_pos
  obtain ⟨L',hg⟩ := model_to_grid H (cusp_lipschitz H (interior_estimate H))
  have hlim : Tendsto (fun x : ℝ => 2*x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [hlim.eventually (grid_scale (2+L+L')),
    hlim.eventually_ge_atTop (2^k),eventually_gt_atTop 0] with X hX hXk hx
  obtain ⟨R,hR,hlo,hhi⟩ := hX
  have hr : 2 ≤ (R:ℝ) := by exact_mod_cast (show 2 ≤ R by omega)
  obtain ⟨hT,hsize,hprice⟩ := phase_scales hr hlo hhi
  obtain ⟨hw,hend⟩ := ht X hx
  have hm := model_of_kernel H hn one_pos (hk R (by omega) (2*X) 2 hlo hhi
    (by norm_num) hXk ⌊2*X⌋₊ 1 one_pos (by norm_num) (by
      rw [Nat.cast_one,one_mul]; exact Nat.floor_le (by positivity)) _ hw hend).2
  refine ⟨packetWeight a (right 1 X),fun n => by unfold packetWeight; positivity,?_,?_,?_⟩
  · intro n hn'
    have he := right_eval one_pos hx n
    rw [one_mul, Real.smoothTransition.one_of_one_le (by
      linarith [(div_le_one hx).mpr ((Nat.cast_le.mpr (mem_Icc.mp hn').2).trans (Nat.floor_le hx.le))])] at he
    simp [packetWeight,he]
  · intro n
    have he := right_eval one_pos hx n
    rw [one_mul] at he
    rw [packetWeight,he]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀
      (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _))
  intro d hd hc hd' u v
  refine classes_of_fourier _ _ hd hc ?_ u v
  intro r hr' hc' hr'' b c hb hc''
  exact (hg R (by omega) J hj hf _ hT _ hm r hr' hc'
    (hr''.trans (Nat.cast_le.mp (hd'.trans hsize))) b c hb hc'').trans hprice

open MaassMode in
theorem ap_form (H : Form χ f a) : SmoothAP N a := by
  by_cases h : ∃ z, 0 < z.im ∧ mode (horizontal f z) 1 ≠ 0
  · exact ap_normalized H (coefficients H h)
  have hn : Normalized (fun z => conj (f z)) (fun n => conj (a n)) := by
    apply coefficients (dual H)
    push Not at h
    by_contra! hw
    exact first H.level H.modular H.nonzero H.smooth.continuousOn H.eigen h hw
  simpa only [SmoothAP,Complex.norm_conj] using ap_normalized (dual H) hn

end MaassReduction.Harcos
end
