import Conjectures.Tfc.Tf051.Variational
import Conjectures.Tfc.Tf039.CriticalProfileExterior

noncomputable section
open MeasureTheory Filter Topology TfcTf000 TfcTf000.CriticalProfile Tf051Proof
namespace TF52

private theorem powerLower (N : ℕ) {m : ℝ} (hm : 0 < m) (hu : m < 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℝ, 0 < r →
      c*(1+r)^((N:ℝ)*(2-m)/m)-C ≤ (radialEnvelope N m r)^(m-2) := by
  let k := (2-m)/m
  let d := (N:ℝ)*(2-m)/m
  let b := AlphaZero.unitVolume N
  have hb : 0 < b := AlphaZero.unitVolume_pos N
  have hd : 0 ≤ d := div_nonneg (mul_nonneg (by positivity) (sub_pos.mpr hu).le) hm.le
  let c := b^k/(2:ℝ)^d
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,c*2^d,hc,by positivity,?_⟩
  intro r hr
  have hvol : 0 < r^N*b := by positivity
  have he : (radialEnvelope N m r)^(m-2) = b^k*r^d := by
    change ((1/(r^N*b))^(1/m))^(m-2) = _
    rw [←Real.rpow_mul (by positivity), show 1/m*(m-2) = -k by unfold k; ring,
      one_div,Real.rpow_neg (by positivity),Real.inv_rpow hvol.le, inv_inv,
      Real.mul_rpow (by positivity) hb.le,mul_comm,
      show d = (N:ℝ)*k by unfold d k; ring,Real.rpow_mul hr.le,Real.rpow_natCast]
  rw [he]
  rcases le_total r 1 with h|h
  · exact le_trans (sub_nonpos.mpr (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith : 1+r≤2) hd) hc.le)) (by positivity)
  refine le_trans (sub_le_self _ (by positivity)) ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (by linarith : 1+r≤2*r) hd) hc.le) ?_
  unfold c
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hr.le, ←mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem radius {N : ℕ} {p : ℝ} {t : ℕ → ℝ} {f g : ℕ → Profile N} {u : Profile N}
    (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2)
    (hf : ∀ i, Champion p (t i) (f i)) (hg : ∀ i, Champion p (t i) (g i))
    (h : ∀ᵐ x ∂volume, 0 < u x ∧ Tendsto (fun i => f i x) atTop (𝓝 (u x)) ∧
      Tendsto (fun i => g i x) atTop (𝓝 (u x))) :
    ∃ (R : ℕ → Profile N) (c C : ℝ), 0<c ∧ 0<C ∧
      (∀ i, AEMeasurable (R i) volume ∧ ∀ᵐ x ∂volume, 0<R i x ∧ f i x ≤ R i x ∧ g i x ≤ R i x ∧
        c*(1+‖x‖)^((N:ℝ)*(2-2/p)/(2/p))-C ≤ (R i x)^(2/p-2)) ∧
      (∀ᵐ x ∂volume, Tendsto (fun i => R i x) atTop (𝓝 (u x))) := by
  let _ : NeZero N := ⟨by omega⟩
  have hN : 1 ≤ N := by omega
  have h0 := zero_lt_one.trans hp
  have hm : 0 < 2/p := zero_lt_one.trans ((one_lt_div h0).mpr hu)
  have hm' : 2/p < 2 := (div_lt_iff₀ h0).mpr (by linarith)
  obtain ⟨c,C,hc,hC,hl⟩ := powerLower N hm hm'
  let B (x : Space N) := radialEnvelope N (2/p) ‖x‖
  let e (i : ℕ) := 1/((i:ℝ)+1)
  let R (i : ℕ) (x : Space N) := max (max (f i x) (g i x)) (B x*e i)
  have hbound {j : ℝ} {v : Profile N} (hv : Champion p j v) :
      ∀ᵐ x ∂volume, x ≠ 0 → ‖v x‖ ≤ B x :=
    centered_radial_ae_envelope hN hm hv.lm hv.mass.le (centered_to_radial hN hv.center hv.nn)
  refine ⟨R,c,C,hc,hC,?_,?_⟩
  · intro i
    constructor
    · have hb : Measurable B := by unfold B radialEnvelope; fun_prop
      exact (((hf i).l2.aemeasurable.max (hg i).l2.aemeasurable).max
        (hb.aemeasurable.mul_const _))
    filter_upwards [volume.ae_ne (0 : Space N), hbound (hf i), hbound (hg i)] with x hx fx gx
    have hr := norm_pos_iff.mpr hx
    have hb : 0 < B x := by
      have hv := AlphaZero.unitVolume_pos N
      unfold B radialEnvelope
      positivity
    have he : e i ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    have hr' : 0 < R i x := lt_of_lt_of_le (mul_pos hb (by unfold e; positivity)) (le_max_right _ _)
    have hR : R i x ≤ B x := max_le (max_le ((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using fx hx)) ((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using gx hx))) (mul_le_of_le_one_right hb.le he)
    exact ⟨hr',(le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _),
      (hl _ hr).trans (Real.rpow_le_rpow_of_nonpos hr' hR (sub_nonpos.mpr hm'.le))⟩
  filter_upwards [h] with x hx
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [R,max_self,mul_zero,max_eq_left hx.1.le] using
    ((hx.2.1.max hx.2.2).max (he.const_mul (B x)))
end TF52
