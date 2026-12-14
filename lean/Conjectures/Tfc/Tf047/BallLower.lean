import Conjectures.Tfc.Tf047.BallPoint

namespace TF47.State
open MeasureTheory Filter Metric Set Topology TfcTf000 TfcTf000.AlphaZero
noncomputable section
variable {N : ℕ} {p q₀ : ℝ} {s : Family N p q₀} {C : ℕ → ℝ} (a : State s C)

theorem innerLower (x : Space N) (hx : ‖x‖ < unitRadius N) (z : ℝ) (hz : z < 1) :
    ∀ᶠ i in atTop, z < g (2/p) (s.n i) (s.θ i) (a.ρ i x) := by
  let : Nonempty (Fin N) := ⟨⟨0,by have := s.hN; omega⟩⟩
  obtain ⟨r,hxr,hr⟩ := exists_between hx
  have hr0 := (norm_nonneg x).trans_lt hxr
  obtain ⟨y,hy⟩ := exists_norm_eq (Space N) hr0.le
  have hρ := a.innerLimit y (by rwa [hy]) (by rwa [hy])
  let R := r - ‖x‖
  have hR : 0 < R := sub_pos.mpr hxr
  have ht : Tendsto s.α atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨s.ta,.of_forall s.ha⟩
  have hK := (cutoffKernel_integral_tendsto (N:=N) (by have := s.hN; omega) hR).comp ht
  have ht' := (a.sharpLimit.mul_const z).eventually_lt (hK.mul hρ) (by simpa using hz)
  filter_upwards [ht',a.sharpLimit.eventually (lt_mem_nhds zero_lt_one)] with i hi hC
  apply lt_of_mul_lt_mul_left _ hC.le
  rw [← a.eq]
  refine hi.trans_le ?_
  change (∫ v, cutoffKernel N (s.α i) R v ∂volume) * a.ρ i y ≤ _
  rw [← integral_sub_left_eq_self _ volume x,← integral_mul_const]
  have han : s.α i < (N:ℝ) := (s.adm i).alpha_lt_N
  refine integral_mono_of_nonneg (.of_forall fun v =>
    mul_nonneg (cutoffKernel_nonneg (s.ha i) han _) (a.pos i y).le)
    (a.row i x) (.of_forall fun v => ?_)
  dsimp only
  by_cases hv : x-v ∈ ball (0 : Space N) R
  · rw [cutoffKernel,indicator_of_mem hv]
    apply mul_le_mul_of_nonneg_left _ (rieszKernel_nonneg (s.ha i) han _)
    apply a.anti
    rw [hy]
    have h1 : ‖x-v‖ < r - ‖x‖ := mem_ball_zero_iff.mp hv
    linarith [norm_sub_norm_le v x,norm_sub_rev v x]
  rw [cutoffKernel,indicator_of_notMem hv,zero_mul]
  exact mul_nonneg (rieszKernel_nonneg (s.ha i) han _) (a.pos _ _).le

end
end TF47.State
