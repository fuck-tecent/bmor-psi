import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeoProfileDefs
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APGeoSmoothBounds

/-! Fourth order bounds for the two oscillatory factors on the geometric box.
The possible poles of the phases lie in an open set where the amplitude vanishes. -/
noncomputable section
open Set Filter Dwork.Tau.Mean.Geom
open scoped Topology
namespace TDAP.Geo

namespace Smooth

private def freq : ℂ := 2 * Real.pi * Complex.I

private def osc (a t : ℝ) : ℂ := expo (a * t)

private theorem osc_eq (a : ℝ) :
    osc a = fun t : ℝ => Complex.exp ((freq * a) * (t : ℂ)) := by
  funext t
  simp only [osc, expo, freq, Complex.ofReal_mul, mul_assoc]

private theorem osc_smooth (a : ℝ) : ContDiff ℝ 4 (osc a) := by
  rw [osc_eq]
  exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

private theorem osc_iter (a : ℝ) (n : ℕ) :
    iteratedDeriv n (osc a) = fun t => (freq * a)^n * osc a t := by
  induction n with
  | zero => simp only [iteratedDeriv_zero, pow_zero, one_mul]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, osc_eq]
    funext t
    have h : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := by
      simpa using! (Complex.ofRealCLM.hasDerivAt (x := t))
    rw [((h.const_mul (freq * a)).cexp.const_mul ((freq * a)^n)).deriv]
    ring

private def oscBound : ℝ := (max 1 ‖freq‖)^4

private theorem osc_deriv {a Λ : ℝ} (ha : |a| ≤ Λ)
    (t : ℝ) (n : ℕ) (hn : n ≤ 4) :
    ‖iteratedDeriv n (osc a) t‖ ≤ oscBound * Λ^n := by
  rw [osc_iter, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    show ‖osc a t‖ = 1 from norm_expo _, mul_one, mul_pow]
  have hfreq : ‖freq‖ ^ n ≤ oscBound :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 ‖freq‖) n).trans
      (pow_le_pow_right₀ (le_max_left _ _) hn)
  exact mul_le_mul hfreq (pow_le_pow_left₀ (abs_nonneg _) ha n)
    (by positivity) ((pow_nonneg (norm_nonneg _) n).trans hfreq)

private def z (x : Quad) : ℝ := x 0 * x 2 * (x 1 - x 3)
private def rat (i j : Fin 4) (x : Quad) : ℝ := x i / (z x * x j)
private def domain : Set Quad := {x | z x ≠ 0}
private def piece : Set Quad := region ∩ z ⁻¹' Icc (1/2 : ℝ) 3

private theorem eval_smooth (i : Fin 4) : ContDiff ℝ 4 (fun x : Quad => x i) :=
  contDiff_apply ℝ (fun _ : Fin 4 => ℝ) i

private theorem z_smooth : ContDiff ℝ 4 z :=
  ((eval_smooth 0).mul (eval_smooth 2)).mul ((eval_smooth 1).sub (eval_smooth 3))

private theorem rat_smooth (i j : Fin 4) (hj : j = 0 ∨ j = 2) :
    ContDiffOn ℝ 4 (rat i j) domain := by
  apply (eval_smooth i).contDiffOn.div (z_smooth.mul (eval_smooth j)).contDiffOn
  intro x hx
  have hn : z x ≠ 0 := hx
  refine mul_ne_zero hn ?_
  intro h
  apply hn
  rcases hj with rfl | rfl <;> simp [z, h]

private theorem domain_open : IsOpen domain := isOpen_ne_fun z_smooth.continuous continuous_const

private theorem piece_sub : piece ⊆ domain := by
  intro x hx
  have hl : (1/2:ℝ) ≤ z x := hx.2.1
  exact (show 0 < z x by linarith).ne'

private theorem piece_compact : IsCompact piece := by
  have hr : region = Metric.closedBall (0 : Quad) 10 := by
    ext x
    simp only [region, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 10), Real.norm_eq_abs]
  unfold piece
  rw [hr]
  exact (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage z_smooth.continuous)

private theorem cancel_eq (B : ℝ → ℂ) (a b : ℝ) :
    cancel B a b = fun x => (B ∘ z) x * ((osc a ∘ rat 2 0) x * (osc b ∘ rat 0 2) x) := by
  funext x
  simp only [cancel, Function.comp_apply, osc, rat, z, expo_add, mul_div_assoc]

private theorem cancel_off {B : ℝ → ℂ} (a b : ℝ)
    (hs : Function.support B ⊆ Icc (1/2 : ℝ) 3)
    {x : Quad} (hx : z x ∉ Icc (1/2 : ℝ) 3) :
    cancel B a b =ᶠ[𝓝 x] 0 := by
  have he : ∀ᶠ y in 𝓝 x, z y ∉ Icc (1/2 : ℝ) 3 :=
    z_smooth.continuous.continuousAt (isClosed_Icc.isOpen_compl.mem_nhds hx)
  filter_upwards [he] with y hy
  have hz : B (z y) = 0 := Function.notMem_support.mp (fun h => hy (hs h))
  unfold z at hz
  simp only [cancel, hz, zero_mul, Pi.zero_apply]

end Smooth

open Smooth

theorem geo_smooth : ∃ C : ℝ, 0 < C ∧ ∀ {E Λ a b : ℝ} {B : ℝ → ℂ},
    0 ≤ E → 1 ≤ Λ → |a| ≤ Λ → |b| ≤ Λ →
    Function.support B ⊆ Icc (1/2 : ℝ) 3 → ContDiff ℝ 4 B →
    (∀ z j, j ≤ 4 → ‖iteratedDeriv j B z‖ ≤ E * Λ^j) →
    ∀ x ∈ region, ContDiffAt ℝ 4 (cancel B a b) x ∧
      ∀ i ≤ 4, ‖iteratedFDeriv ℝ i (cancel B a b) x‖ ≤ C * E * Λ^4 := by
  obtain ⟨Cz, hz, hZ⟩ := Smooth.comp domain_open piece_sub piece_compact z_smooth.contDiffOn
  obtain ⟨Cv, hv, hV⟩ := Smooth.comp domain_open piece_sub piece_compact
    (rat_smooth 2 0 (.inl rfl))
  obtain ⟨Cw, hw, hW⟩ := Smooth.comp domain_open piece_sub piece_compact
    (rat_smooth 0 2 (.inr rfl))
  have hp : 0 < oscBound := by unfold oscBound; positivity
  let C := 16 * Cz * (16 * (Cv * oscBound) * (Cw * oscBound))
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro E Λ a b B hE hΛ ha hb hs hB hd x hx
  by_cases hm : z x ∈ Icc (1/2 : ℝ) 3
  · have h0 := hZ hE hΛ hB hd
    have h1 := hV hp.le hΛ (osc_smooth a) (osc_deriv ha)
    have h2 := hW hp.le hΛ (osc_smooth b) (osc_deriv hb)
    have hh : Bound domain piece (cancel B a b) (C*E) Λ := by
      rw [cancel_eq, show C * E =
        16 * (Cz * E) * (16 * (Cv * oscBound) * (Cw * oscBound)) by unfold C; ring]
      exact h0.mul (h1.mul h2 domain_open piece_sub hΛ) domain_open piece_sub hΛ
    have hx' : x ∈ piece := ⟨hx, hm⟩
    refine ⟨hh.smooth.contDiffAt (domain_open.mem_nhds (piece_sub hx')), ?_⟩
    intro i hi
    have h := hh.deriv x hx' i hi
    rw [iteratedFDerivWithin_of_isOpen i domain_open (piece_sub hx')] at h
    exact h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hΛ hi) hh.nonneg)
  · have he := cancel_off a b hs hm
    refine ⟨contDiffAt_const.congr_of_eventuallyEq he, ?_⟩
    intro i _
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    positivity

end TDAP.Geo
end
