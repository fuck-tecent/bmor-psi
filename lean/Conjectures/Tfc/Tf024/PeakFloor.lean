import Conjectures.Tfc.Tf024.GroundBalance
import Conjectures.Tfc.Tf024.PeakMoment
import Conjectures.Tfc.Tf000.LocalIntegrability
open TfcTf000 MeasureTheory Filter
open scoped Topology
namespace HardCap
theorem eventual_peak_above {N : ℕ} {α p b : ℝ} (hn : 1≤N) (ha : 0<α)
    (hp : 1+α/N<p) (hb0 : 0<b) (hb1 : b<1) {q : ℕ → ℝ} (hq : Tendsto q atTop atTop)
    {u : ℕ → Profile N} (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (u j)) :
    ∀ᶠ j in atTop, ¬ (∀ᵐ x ∂lebesgue N, u j x≤b) := by
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp1 : 1<p := by linarith [div_pos ha hn0]
  let H := (N:ℝ)*(p-1)-α
  have hH : 0<H := by
    have hh := (div_lt_iff₀ hn0).1 (show α/N<p-1 by linarith)
    dsimp [H]; nlinarith
  have hnα : 0<(N:ℝ)+α := by positivity
  have hpow := (tendsto_rpow_atTop_of_base_lt_one b (by linarith) hb1).comp
    (show Tendsto (fun j => q j-2) atTop atTop from tendsto_atTop.2 fun z =>
      (hq.eventually_ge_atTop (z+2)).mono fun j hj => by linarith)
  filter_upwards [hpow.eventually_lt_const (div_pos hH hnα),hq.eventually_gt_atTop 2] with j hj hqj
  intro bound
  have sol := (hg j).isSolution
  have hq0 : 0<q j := by linarith
  have hi := sol.1.2.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top
  have hA := sol.1.massL2_pos sol.2.2.1
  have hb := peak_dominates_moment (u := u j) (M := b) hqj (bound.and sol.2.1 |>.mono fun x h => by
      simpa [abs_of_nonneg h.2] using h.1)
    (by simpa only [Real.norm_eq_abs] using sol.1.1.integrable_norm_pow (by norm_num : (2:ℕ)≠0))
    (by simpa [Real.norm_eq_abs,ENNReal.toReal_ofReal hq0.le] using hi)
  change localLq (q j) (u j) ≤ b^(q j-2)*massL2 (u j) at hb
  rw [ground_moment_ratio (hg j) hp1 (by linarith)] at hb
  have hden : 0<(N:ℝ)+α-2*N*p/q j := by
    have h := (div_lt_iff₀ hnα).1 (hg j).1.2.2.2.2
    exact sub_pos.mpr ((div_lt_iff₀ hq0).2 (by linarith))
  have hlow : H/((N:ℝ)+α) ≤ H/((N:ℝ)+α-2*N*p/q j) :=
    div_le_div_of_nonneg_left hH.le hden (sub_le_self _ (by positivity))
  exact (not_lt_of_ge (hlow.trans (le_of_mul_le_mul_right hb hA))) hj
end HardCap
