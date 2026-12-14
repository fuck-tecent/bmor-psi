import Conjectures.Tfc.Tf022Part01.CriticalScale
import Conjectures.Tfc.Tf022Part01.GroundBalance
import Conjectures.Tfc.Tf022Part01.PeakMoment
import Conjectures.Tfc.Tf022Part01.FrozenGround
import Conjectures.Tfc.Tf004.SolutionRegularity
open TfcTf000 MeasureTheory Filter
open scoped Topology
namespace CriticalScale

theorem ground_peak_bound {a : Parameters} {u : Profile a.N} (h : IsGroundState a u)
    (hp : 2<a.p) :
    (a.N*(a.p-1)-a.alpha)/(a.N+a.alpha-2*a.N*a.p/a.q) ≤
      (essSup u (lebesgue a.N))^(a.q-2) ∧ 0≤essSup u (lebesgue a.N) := by
  have htop := h.isSolution.memLp_top h.isAdmissible
  have hh : IsBoundedUnder (· ≤ ·) (ae (lebesgue a.N)) u := by
    obtain ⟨C,hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp (show eLpNormEssSup u (lebesgue a.N)<⊤ by simpa only [MemLp,eLpNorm_exponent_top h.isSolution.1.1.aestronglyMeasurable] using htop)
    refine ⟨(C:ℝ),eventually_map.mpr ?_⟩
    filter_upwards [eventually_map.mp hC] with x hx
    exact (le_abs_self _).trans (show ‖u x‖≤(C:ℝ) from hx)
  have hmax := ae_le_essSup hh
  have qgt := h.isAdmissible.q_gt_p
  have hq : 2<a.q := hp.trans qgt
  have hq0 := h.isAdmissible.q_pos
  have hnn := h.isSolution.2.1
  have hh' := HardCap.peak_dominates_moment (u:=u) hq (hmax.and hnn |>.mono fun x hx =>
    by simpa only [abs_of_nonneg hx.2] using hx.1)
    (by simpa only [Real.norm_eq_abs] using h.isSolution.1.1.integrable_norm_pow (by norm_num : (2:ℕ)≠0))
    (by simpa [ENNReal.toReal_ofReal hq0.le,Real.norm_eq_abs] using h.isSolution.1.2.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top)
  change localLq a.q u ≤ _ * massL2 u at hh'
  rw [HardCap.ground_moment_ratio h (by linarith) (by linarith)] at hh'
  refine ⟨le_of_mul_le_mul_right hh' (h.isSolution.1.massL2_pos h.isSolution.2.2.1),?_⟩
  have he : ∀ᵐ x ∂(volume : Measure (Space a.N)), 0≤essSup u (lebesgue a.N) := hnn.and hmax |>.mono fun _ hx => hx.1.trans hx.2
  exact eventually_const.mp he

theorem critical_three_limits {N : ℕ} {α p r : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 2<p) (hr : r=2*N*p/((N:ℝ)+α)) {q : ℕ → ℝ} {u : ℕ → Profile N}
    (hq : Tendsto q atTop (𝓝 r)) (hqr : ∀ j, r<q j)
    (hg : ∀ j, IsGroundState ⟨N,α,p,q j⟩ (u j)) :
    let M := fun j => essSup (u j) (lebesgue N)
    Tendsto M atTop atTop ∧ Tendsto (fun j => (M j)^((q j-2*p)/α)) atTop (𝓝 0) ∧
    Tendsto (fun j => (M j)^(2-q j)) atTop (𝓝 0) := by
  intro M
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hb j := ground_peak_bound (a:=⟨N,α,p,q j⟩) (hg j) hp
  have hM := peak_diverges hn0 ha han hp hr hq hqr (M:=M) (fun j => (hb j).2) (fun j => (hb j).1)
  have hs := add_pos hn0 ha
  have hpr : p<r := by rw [hr,lt_div_iff₀ hs]; nlinarith [mul_pos (by linarith : 0<p) (sub_pos.mpr han)]
  have hrp : r<2*p := by rw [hr,div_lt_iff₀ hs]; nlinarith [mul_pos ha (by linarith : 0<p)]
  exact ⟨hM,shrinking_power hM ((hq.sub_const _).div_const _) (div_neg_of_neg_of_pos (sub_neg.mpr hrp) ha),
    shrinking_power hM (hq.const_sub _) (by linarith)⟩
end CriticalScale
