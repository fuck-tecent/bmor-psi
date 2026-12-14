import Conjectures.Tfc.Tf024.UniformTail
open TfcTf000 MeasureTheory Filter Set
namespace HardCap
theorem integrable_envelope {N : ℕ} {α p : ℝ} (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (hp : 1+α/N < p) (hp2 : p < 2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {u : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (u j))
    (hw : ∀ j, Nonempty (RadialBoundary.WeakRadialWitness (u j))) :
    ∃ G : Profile N, Integrable G (lebesgue N) ∧
      ∀ᶠ j in atTop, ∀ᵐ x ∂lebesgue N, |u j x|^p ≤ G x ∧ |u j x|^2 ≤ G x := by
  obtain ⟨b,hpb,C,hC,hbound⟩ := ground_power_envelope hn ha han hp hp2 hq hg hw
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp0 : 0<p := by linarith [div_pos ha hn0]
  have hb : 0<b := pos_of_mul_pos_right (hn0.trans hpb) hp0.le
  let L := max ((2:ℝ)^p) 4
  let D := max (C^p) (C^2)
  let I := (Metric.ball (0:Space N) 1).indicator (fun _ : Space N => L)
  let G := fun x : Space N => I x+D*outerWeight (p*b) x
  have hI : Integrable I (lebesgue N) := by
    change Integrable I volume
    exact (integrableOn_const measure_ball_lt_top.ne).integrable_indicator measurableSet_ball
  refine ⟨G,hI.add ((outer_weight_integrable hn hpb).const_mul D),?_⟩
  have hD : 0 ≤ D := (sq_nonneg _).trans (le_max_right _ _)
  filter_upwards [hbound,eventual_cap hn ha han hp hp2 hq hg 1 zero_lt_one] with j hbnd hcap
  filter_upwards [hbnd,hcap,(hg j).isSolution.2.1] with x htail hsmall hnn
  have hx2 : u j x ≤ 2 := by linarith
  rw [abs_of_nonneg hnn]
  by_cases hx : x ∈ Metric.ball (0:Space N) 1
  · have hix : I x=L := indicator_of_mem hx _
    have hg' : L ≤ G x := by
      dsimp only [G]; rw [hix]; exact le_add_of_nonneg_right (mul_nonneg hD (outer_nonneg _ _))
    exact ⟨(Real.rpow_le_rpow hnn hx2 hp0.le).trans ((le_max_left _ _).trans hg'),
      (by have := sq_nonneg (2-u j x); nlinarith [mul_nonneg (sub_nonneg.mpr hx2) (by linarith : 0 ≤ 2+u j x),
        (le_max_right ((2:ℝ)^p) 4 : 4≤L)])⟩
  · have hr : 1≤‖x‖ := by simpa using hx
    have hr0 : 0<‖x‖ := by linarith
    have hu := htail (norm_pos_iff.mp hr0)
    have eqn : G x = D*‖x‖^(-(p*b)) := by
      dsimp only [G,I,outerWeight]; rw [indicator_of_notMem hx,indicator_of_mem (show ‖x‖ ∈ Ici (1:ℝ) from hr),zero_add]
    rw [eqn]
    have hh (s : ℝ) (hs : 0 < s) (hps : p ≤ s) (hCs : C^s≤D) :
        (u j x)^s ≤ D*‖x‖^(-(p*b)) := by
      have hv := Real.rpow_le_rpow hnn hu hs.le
      rw [Real.mul_rpow hC (Real.rpow_nonneg (norm_nonneg _) _),←Real.rpow_mul (norm_nonneg _)] at hv
      exact hv.trans (mul_le_mul hCs (Real.rpow_le_rpow_of_exponent_le hr (by nlinarith [mul_nonneg (sub_nonneg.mpr hps) hb.le]))
        (Real.rpow_nonneg (norm_nonneg _) _) hD)
    have hCs : C^(2:ℝ) ≤ D := by simpa only [Real.rpow_two] using (le_max_right (C^p) (C^2))
    exact ⟨hh p hp0 le_rfl (le_max_left _ _),by simpa only [Real.rpow_two] using (hh 2 two_pos hp2.le hCs)⟩
end HardCap
