import Conjectures.Tfc.Tf024.InitialDecay
import Conjectures.Tfc.Tf024.DecayIteration
import Conjectures.Tfc.Tf024.DecayStep
import Conjectures.Tfc.Tf024.PointwiseCap
open TfcTf000 MeasureTheory Filter RadialBoundary Set
namespace HardCap
def powerEnvelope {N : ℕ} (u : ℕ → Profile N) (b : ℝ) := ∃ C : ℝ, 0 ≤ C ∧
  ∀ᶠ j in atTop, ∀ᵐ x ∂lebesgue N, x≠0 → u j x ≤ C*‖x‖^(-b)
set_option maxHeartbeats 1000000 in
theorem ground_power_envelope {N : ℕ} {α p : ℝ} (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (hp : 1+α/N < p) (hp2 : p < 2) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {u : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (u j))
    (hw : ∀ j, Nonempty (WeakRadialWitness (u j))) :
    ∃ b : ℝ, (N:ℝ) < p*b ∧ powerEnvelope u b := by
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp1 : 1 < p := by linarith [div_pos ha hn0]
  have hp0 : 0 < p := by linarith
  letI : Nonempty (Fin N) := ⟨⟨0,by omega⟩⟩
  have hnz : ∀ᵐ x ∂lebesgue N, x≠(0:Space N) := volume.ae_ne _
  apply reach_integrable hn0 ha han hp hp2 (powerEnvelope u)
  · refine ⟨1+|momentBound N α p/AlphaZero.unitVolume N|,by positivity,?_⟩
    filter_upwards [hq.eventually_ge_atTop 2] with j hqj
    exact starting_decay (a := ⟨N,α,p,q j⟩) (u := u j) (hg j) hp1 hqj (hw j).some
  · intro b d hb hd hdN hpb
    obtain ⟨C,hC,hbnd⟩ := hb
    let D := max ((2:ℝ)^p) (C^p)
    let B := max 1 (rieszConstant N α*D*massMajorant N ((N:ℝ)-α) d)
    have hD : 0 ≤ D := (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) p).trans (le_max_left _ _)
    have hB : 0 ≤ B := zero_le_one.trans (le_max_left _ _)
    refine ⟨B^(1/(2-p)),Real.rpow_nonneg hB _,?_⟩
    filter_upwards [hbnd,eventual_cap hn ha han hp hp2 hq hg 1 zero_lt_one] with j hbndj hj
    have hden : ∀ᵐ y ∂lebesgue N, absPow p (u j) y ≤ D*‖y‖^(-d) := by
      filter_upwards [hbndj,hj,(hg j).isSolution.2.1,hnz] with y hbndy hcap hnn hy
      exact density_power_bound hnn (by linarith : u j y ≤ 2) hC (norm_pos_iff.mpr hy)
        hp0 (ha.trans hd) hpb (hbndy hy)
    have hh := pointwise_decay_gain (a := ⟨N,α,p,q j⟩) (u := u j) (hg j) hp2 hd hdN hD hden
    have he : -((d-α)/(2-p))=(α-d)/(2-p) := by ring
    simpa only [he] using hh
end HardCap
