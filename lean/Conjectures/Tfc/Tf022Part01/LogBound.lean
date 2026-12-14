import Conjectures.Tfc.Tf022Part01.CriticalMass
import Conjectures.Tfc.Tf022Part01.DensityNormFloor
import Conjectures.Tfc.Tf022Part01.ScaledDensity
import Conjectures.Tfc.Tf022Part01.FieldPeak
open MeasureTheory TfcTf000 SmallSetInteraction Filter HardCap
namespace CriticalScale
theorem log_bound {N : ℕ} {α p r : ℝ} (hn : 1≤N) (ha : 0<α) (han : α<N)
    (hp : 2<p) (hr : r=2*N*p/((N:ℝ)+α)) :
    ∃ C : ℝ, ∀ {q : ℝ} {v : Profile N}, r<q → IsGroundState ⟨N,α,p,q⟩ v →
    (∃ R : ℝ, 0<R ∧ ∀ x, R≤‖x‖ → v x=0) →
    let M := essSup v (lebesgue N)
    1≤M → (q-r)*Real.log M≤C := by
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hs := add_pos hn0 ha
  have hm := sub_pos.mpr han
  have hp0 : 0<p := by linarith
  let t := 2*(N:ℝ)/((N:ℝ)+α)
  let s := 2*(N:ℝ)/((N:ℝ)-α)
  have ht1 : 1<t := by dsimp [t]; rw [lt_div_iff₀ hs]; linarith
  have hs1 : 1<s := by dsimp [s]; rw [lt_div_iff₀ hm]; linarith
  have ht0 := zero_lt_one.trans ht1
  have hs0 := zero_lt_one.trans hs1
  have hconj : s.HolderConjugate t := Real.holderConjugate_iff.mpr ⟨hs1,by dsimp [s,t]; field_simp [hn0.ne',hs.ne',hm.ne']; ring⟩
  have hfar : (N:ℝ)<((N:ℝ)-α)*s := by dsimp [s]; rw [mul_comm, div_mul_cancel₀ _ hm.ne']; linarith
  obtain ⟨c,hc,hfloor⟩ := density_norm_floor hn ha han hs0 hfar hconj
  let B := momentBound N α p
  let D := (|B|+1)/(c^t)
  have hD : 0<D := div_pos (by positivity) (Real.rpow_pos_of_pos hc _)
  refine ⟨Real.log D/((N:ℝ)/α),?_⟩
  intro q v hqr hg hsupport M hM
  obtain ⟨R,hR,htail⟩ := hsupport
  let l := M^((q-2*p)/α)
  let w := fun x => v (l • x)/M
  let ρ := absPow p w
  have hMp := zero_lt_one.trans_le hM
  have hl : 0<l := Real.rpow_pos_of_pos hMp _
  obtain ⟨hI,hb,_⟩ := density_inputs (a:=⟨N,α,p,q⟩) hg hR htail hl (peak_ae_bound hg).1 hMp
  have hI' : Integrable ρ (lebesgue N) := hI
  have hLp : MemLp ρ (ENNReal.ofReal t) (lebesgue N) := by
    apply (integrable_norm_rpow_iff hI'.aestronglyMeasurable (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top).1
    rw [ENNReal.toReal_ofReal ht0.le]
    apply hI'.mono' (hI'.aestronglyMeasurable.norm.aemeasurable.pow_const t).aestronglyMeasurable
    filter_upwards [hb] with x hx
    change ‖‖ρ x‖^t‖≤ρ x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),Real.norm_of_nonneg hx.1]
    simpa using Real.rpow_le_rpow_of_exponent_ge' hx.1 hx.2 zero_le_one ht1.le
  have hpeak := peak_field_floor (a:=⟨N,α,p,q⟩) hg
  have hf := hfloor ρ hI' hLp hb hpeak
  have hpt : p*t=r := by dsimp [t]; rw [hr]; ring
  have he x : (ρ x)^t=|w x|^r := by
    change (|w x|^p)^t=|w x|^r
    rw [←Real.rpow_mul (abs_nonneg _),hpt]
  simp_rw [he] at hf
  change c≤(localLq r w)^(1/t) at hf
  have hh := Real.rpow_le_rpow hc.le hf ht0.le
  rw [←Real.rpow_mul (localLq_nonneg r w),one_div_mul_cancel ht0.ne',Real.rpow_one] at hh
  have hpr : p<r := by rw [hr,lt_div_iff₀ hs]; nlinarith [mul_pos hp0 hm]
  have hmoment : localLq r v≤B := by
    simpa only [Real.one_rpow,one_smul,div_one] using (critical_moment_bound hn ha hr (hp.trans hpr) hqr hp hg (M:=1) le_rfl)
  have hscale := critical_moment_identity (q:=q) ha hn0 hr hMp v
  change localLq r w=_ at hscale
  rw [hscale] at hh
  have hx : M^(((N:ℝ)/α)*(q-r))≤D := by
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hc t)).2
    rw [neg_mul,Real.rpow_neg hMp.le,inv_mul_eq_div] at hh
    have H := (le_div_iff₀ (Real.rpow_pos_of_pos hMp _)).1 hh
    nlinarith only [H,hmoment,le_abs_self B]
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hMp _) hx
  rw [Real.log_rpow hMp] at hlog
  exact (le_div_iff₀ (div_pos hn0 ha)).2 (by linarith only [hlog])
end CriticalScale
