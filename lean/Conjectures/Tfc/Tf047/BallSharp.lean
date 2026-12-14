import Conjectures.Tfc.Tf039.AlphaZeroBallDifference
import Conjectures.Tfc.Tf047.Data

/- Adapted from Tf039.AlphaZeroPhaseCapture to allow varying q.
The comparison trial and both sides of its envelope are independent of q. -/
open MeasureTheory Filter Set Topology TfcTf000 TfcTf000.AlphaZero
namespace TF47

theorem movingSharp {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p : ℝ} {q : ι → ℝ} (hp : 1 < p) (hq : ∀ i, 2 * p ≤ q i)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p (q i) (alpha i)) (u i)) :
    Tendsto (fun i => interaction (zeroParameters N p (q i) (alpha i))
      (normalizedProfile (zeroParameters N p (q i) (alpha i)) (u i))) l (𝓝 (1 : ℝ)) := by
  have hright : Tendsto alpha l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, hpos⟩
  have hsmall : ∀ᶠ i in l, alpha i ≤ alphaZeroWindow N p :=
    (ha.eventually (eventually_lt_nhds (alphaZeroWindow_pos hN hp))).mono fun _ h => h.le
  have hball : Tendsto (fun i => interaction (zeroParameters N p (q i) (alpha i)) (ballTrial N))
      l (𝓝 (1 : ℝ)) := by
    exact ((ballTrial_interaction_tendsto hN hp (le_refl (2*p))).comp hright).congr (fun _ => rfl)
  have hupper : Tendsto (fun i => kernelMassFactor N (alpha i) +
      rieszConstant N (alpha i) * farCost N p (alphaZeroWindow N p)) l (𝓝 (1 : ℝ)) := by
    simpa only [Function.comp_def] using (alphaZero_upperEnvelope_tendsto hN p).comp hright
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hball hupper ?_ ?_
  · filter_upwards [hu] with i hui
    exact ground_normalized_ball_comparison hui
  · filter_upwards [hu, hsmall] with i hui hs
    have hD := ground_normalized_interaction_upper hui (hq i) hs
    have hM := (ground_normalized_density_data hui (hq i)).2.2
    have hai : 0 < alpha i := hui.isAdmissible.alpha_pos
    have haNi : alpha i < (N : ℝ) := hui.isAdmissible.alpha_lt_N
    have hcoeff : 0 ≤ kernelMassFactor N (alpha i) := by
      rw [kernelMassFactor_eq_rieszConstant hN hai]
      exact (div_pos (mul_pos (rieszConstant_pos hai haNi) (sphereCoefficient_pos hN)) hai).le
    change massL2 (absPow p (normalizedProfile (zeroParameters N p (q i) (alpha i)) (u i))) ≤ 1 at hM
    change interaction (zeroParameters N p (q i) (alpha i))
        (normalizedProfile (zeroParameters N p (q i) (alpha i)) (u i)) ≤
      kernelMassFactor N (alpha i) * massL2 (absPow p
        (normalizedProfile (zeroParameters N p (q i) (alpha i)) (u i))) +
      rieszConstant N (alpha i) * farCost N p (alphaZeroWindow N p) at hD
    have hproduct := mul_le_mul_of_nonneg_left hM hcoeff
    rw [mul_one] at hproduct
    exact hD.trans (add_le_add hproduct (le_refl _))


theorem movingDensity {ι : Type*} {l : Filter ι}
    {N : ℕ} (hN : 1 ≤ N) {p : ℝ} {q : ι → ℝ} (hp : 1 < p) (hq : ∀ i, 2 * p ≤ q i)
    {alpha : ι → ℝ} {u : ι → Profile N}
    (ha : Tendsto alpha l (𝓝 (0 : ℝ))) (hpos : ∀ᶠ i in l, 0 < alpha i)
    (hu : ∀ᶠ i in l, IsGroundState (zeroParameters N p (q i) (alpha i)) (u i)) :
    Tendsto (fun i => massL2 (absPow p
      (normalizedProfile (zeroParameters N p (q i) (alpha i)) (u i)))) l (𝓝 (1 : ℝ)) := by
  have hright : Tendsto alpha l (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, hpos⟩
  have hD := movingSharp hN hp hq ha hpos hu
  have hF : Tendsto (fun i => kernelMassFactor N (alpha i)) l (𝓝 (1 : ℝ)) := by
    exact (kernelMassFactor_tendsto_zero hN).comp ha
  have hE : Tendsto (fun i => rieszConstant N (alpha i) *
      farCost N p (alphaZeroWindow N p)) l (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul, Function.comp_def] using
      ((rieszConstant_tendsto_zero hN).mul_const (farCost N p (alphaZeroWindow N p))).comp hright
  have hlower : Tendsto (fun i => (interaction (zeroParameters N p (q i) (alpha i))
        (normalizedProfile (zeroParameters N p (q i) (alpha i)) (u i)) -
      rieszConstant N (alpha i) * farCost N p (alphaZeroWindow N p)) /
        kernelMassFactor N (alpha i)) l (𝓝 (1 : ℝ)) := by
    simpa only [Pi.div_def, Pi.sub_apply, sub_zero, div_one] using (hD.sub hE).div hF one_ne_zero
  have hsmall : ∀ᶠ i in l, alpha i ≤ alphaZeroWindow N p :=
    (ha.eventually (eventually_lt_nhds (alphaZeroWindow_pos hN hp))).mono fun _ h => h.le
  have hFpos : ∀ᶠ i in l, 0 < kernelMassFactor N (alpha i) :=
    hF.eventually (eventually_gt_nhds zero_lt_one)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_const_nhds ?_ ?_
  · filter_upwards [hu, hsmall, hFpos] with i hui hs hFi
    rw [div_le_iff₀ hFi]
    have hbound := ground_normalized_interaction_upper hui (hq i) hs
    change interaction (zeroParameters N p (q i) (alpha i))
      (normalizedProfile (zeroParameters N p (q i) (alpha i)) (u i)) ≤
      kernelMassFactor N (alpha i) * massL2 (absPow p
        (normalizedProfile (zeroParameters N p (q i) (alpha i)) (u i))) +
        rieszConstant N (alpha i) * farCost N p (alphaZeroWindow N p) at hbound
    nlinarith
  · filter_upwards [hu] with i hui
    exact (ground_normalized_density_data hui (hq i)).2.2

variable {N : ℕ} {p q₀ : ℝ} {s : Family N p q₀} {C : ℕ → ℝ}

theorem State.sharpLimit (a : State s C) : Tendsto C atTop (𝓝 1) :=
  (movingSharp (u:=a.v) (q:=s.q) (N:=N) (by have := s.hN; omega)
    s.hp (fun i => s.hq.le.trans (s.hq' i)) s.ta (.of_forall s.ha)
    (.of_forall a.ground)).congr (fun i => (a.sharp i).symm)

theorem State.powerLimit (a : State s C) :
    Tendsto (fun i => localLq (2*p) (normalizedProfile (s.par i) (a.v i))) atTop (𝓝 1) := by
  have h := movingDensity (u:=a.v) (q:=s.q) (N:=N) (by have := s.hN; omega)
    s.hp (fun i => s.hq.le.trans (s.hq' i)) s.ta (.of_forall s.ha) (.of_forall a.ground)
  exact h.congr (fun _ => density_massL2 _ _)

end TF47
