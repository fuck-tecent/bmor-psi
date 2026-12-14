import Conjectures.Tfc.Tf024.UniformMoments
import Conjectures.Tfc.Tf039.CriticalProfileRadialEnvelope
open TfcTf000 MeasureTheory Filter Set RadialBoundary
namespace HardCap
theorem starting_decay {a : Parameters} {u : Profile a.N} (h : IsGroundState a u)
    (hp : 1<a.p) (hq : 2 ≤ a.q) (w : WeakRadialWitness u) :
    let C := 1+|momentBound a.N a.alpha a.p / AlphaZero.unitVolume a.N|
    ∀ᵐ x ∂lebesgue a.N, x≠0 → u x ≤ C*‖x‖^(-((a.N:ℝ)/2)) := by
  intro C
  have hN := h.isAdmissible.1
  have hB := ground_uniform_moments h hp hq
  have hmass : massL2 u ≤ momentBound a.N a.alpha a.p :=
    (le_add_of_nonneg_right (integral_nonneg (fun x => Real.rpow_nonneg (abs_nonneg (u x)) a.q))).trans hB
  have hm : MemLp u (ENNReal.ofReal 2) (lebesgue a.N) := by simpa using h.isSolution.1.1
  filter_upwards [w.ae_eq] with x hx hne
  let R := ‖x‖
  have hR : 0<R := norm_pos_iff.mpr hne
  have hrad := CriticalProfile.radial_power_integral_bound hN (by norm_num : (0:ℝ)<2) hR hm
    w.antitone w.nonnegative (OriginalRearrangement.weakRadialWitness_ae_radialRepresentative hN w)
  rw [CriticalProfile.ball_real_eq hR,Real.rpow_two] at hrad
  have hq2 : localLq 2 u=massL2 u := by simp [localLq,massL2,absPow,Real.rpow_two]
  rw [hq2] at hrad
  let t := R^((a.N:ℝ)/2)
  have ht : 0<t := Real.rpow_pos_of_pos hR _
  have he : t^2=R^a.N := by
    dsimp [t]; rw [← Real.rpow_two,←Real.rpow_mul hR.le,div_mul_cancel₀ _ (by norm_num : (2:ℝ)≠0),Real.rpow_natCast]
  have hh : (w.radial R*t)^2 ≤ momentBound a.N a.alpha a.p/AlphaZero.unitVolume a.N := by
    apply (le_div_iff₀ (AlphaZero.unitVolume_pos a.N)).2
    rw [mul_pow,he,mul_assoc]; exact hrad.trans hmass
  have hmul : w.radial R*t ≤ C := by
    dsimp [C]
    nlinarith [sq_nonneg (w.radial R*t-1),le_abs_self (momentBound a.N a.alpha a.p/AlphaZero.unitVolume a.N),
      abs_nonneg (momentBound a.N a.alpha a.p/AlphaZero.unitVolume a.N)]
  rw [hx,Real.rpow_neg (norm_nonneg _),← div_eq_mul_inv]
  exact (le_div_iff₀ ht).2 hmul
end HardCap
