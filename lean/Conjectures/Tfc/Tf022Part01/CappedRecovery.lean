import Conjectures.Tfc.Tf022Part01.GroundBalance
import Conjectures.Tfc.Tf000.RestorationConsumer
import Conjectures.Tfc.Tf000.LocalIntegrability
open MeasureTheory Filter TfcTf000
open scoped Topology
namespace HardCap
theorem capped_power {N : ℕ} {w : Profile N} (hw : MemLp w 2 (lebesgue N))
    (hc : ∀ᵐ x ∂lebesgue N, |w x|≤1) {q : ℝ} (hq : 2≤q) :
    MemLp w (ENNReal.ofReal q) (lebesgue N) ∧ localLq q w ≤ massL2 w := by
  have hq0 : 0<q := by linarith
  have hi := hw.integrable_norm_pow (by norm_num : (2:ℕ) ≠ 0)
  have hb : ∀ᵐ x ∂lebesgue N, ‖w x‖^q≤‖w x‖^2 := hc.mono fun x hx => by
    simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg (w x)) hx (by norm_num : (0:ℝ)≤2) hq
  have hI : Integrable (fun x => ‖w x‖^q) (lebesgue N) :=
    hi.mono' ((hw.aestronglyMeasurable.aemeasurable.norm.pow_const q).aestronglyMeasurable)
      (hb.mono fun x hx => by simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (w x)) q)] using hx)
  refine ⟨(integrable_norm_rpow_iff hw.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top).1
    (by simpa [ENNReal.toReal_ofReal hq0.le] using hI),integral_mono_ae hI hi hb⟩

theorem restored_limit {n α p A D : ℝ} (hn : 0<n) (ha : 0<α) (hp : 0<p) (hA : 0<A)
    (hb : n*A/2-(n+α)*D/(2*p)=0) {C : ℕ → ℝ} (hC : Tendsto C atTop (𝓝 (A/2))) :
    Tendsto (fun j => Restoration.restoredEnergy n α p (C j) D) atTop (𝓝 (A/2-D/(2*p))) := by
  have hs := add_pos hn ha
  have hp' : 2*p≠0 := by positivity
  have he : n*A/2*(2*p)=(n+α)*D := (eq_div_iff hp').mp (sub_eq_zero.mp hb)
  have hD : 0<D := pos_of_mul_pos_right (he ▸ (mul_pos (div_pos (mul_pos hn hA) two_pos) (mul_pos two_pos hp))) hs.le
  have hratio : Restoration.restoringRatio n α p (A/2) D=1 := by
    apply (div_eq_one_iff_eq (mul_pos hs hD).ne').2
    linarith only [he]
  have hl : Tendsto (fun j => Restoration.restoringRatio n α p (C j) D) atTop (𝓝 1) := by
    rw [←hratio]
    exact (hC.const_mul _).div_const _
  have hh := ((hC.const_mul (α/(n+α))).mul (hl.rpow_const (p:=n/α) (Or.inl one_ne_zero)))
  have hlast : α/(n+α)*(A/2)=A/2-D/(2*p) := by
    field_simp [hs.ne',hp.ne']; nlinarith only [he]
  simpa only [Restoration.restoredEnergy,Real.one_rpow,mul_one,hlast] using hh
end HardCap
