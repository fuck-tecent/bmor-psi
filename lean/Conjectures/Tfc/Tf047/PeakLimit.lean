import Conjectures.Tfc.Tf047.Weights
import Conjectures.Tfc.Tf047.BallLower
import Conjectures.Tfc.Tf047.PeakUpper
open TfcTf000 TfcTf000.AlphaZero MeasureTheory Filter Topology Set
noncomputable section
namespace TF47
variable {N : ℕ} {p q₀ : ℝ} {s : Family N p q₀} {C : ℕ → ℝ}

private theorem peak_coef {m n θ t d : ℝ} (ht : 1 ≤ t) (hθ : 0 ≤ θ) (hb : 0 ≤ 1-θ)
    (hd : d ≤ θ*(m-2)+(1-θ)*(n-2)) :
    t^d*t ≤ g m n θ t := by
  have hp := zero_lt_one.trans_le ht
  have h := Real.geom_mean_le_arith_mean2_weighted hθ hb
    (Real.rpow_pos_of_pos hp (m-2)).le (Real.rpow_pos_of_pos hp (n-2)).le
    (by ring : θ+(1-θ)=1)
  rw [← Real.rpow_mul hp.le,← Real.rpow_mul hp.le,← Real.rpow_add hp,
    mul_comm (m-2),mul_comm (n-2)] at h
  refine (mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le ht hd).trans h) hp.le).trans_eq ?_
  unfold g
  rw [add_mul,mul_assoc,mul_assoc (1-θ),← Real.rpow_add_one hp.ne',
    ← Real.rpow_add_one hp.ne',show m-2+1=m-1 by ring,show n-2+1=n-1 by ring]

theorem State.peakLimit (a : State s C) : Tendsto (fun i => a.ρ i 0) atTop (𝓝 1) := by
  have hn : 1 ≤ N := by have := s.hN; omega
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  have hr := unitRadius_pos N
  obtain ⟨x,hx⟩ := exists_norm_eq (Space N) (half_pos hr).le
  have tl := a.innerLimit x (hx.symm ▸ half_pos hr) (hx.symm ▸ half_lt_self hr)
  obtain ⟨B,hB,hu⟩ := a.peakUpper
  obtain ⟨d,hd,hw⟩ := s.weights
  have tr : Tendsto s.α atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨s.ta,Eventually.of_forall s.ha⟩
  have tm := (cutoffKernel_integral_tendsto hn zero_lt_one).comp tr
  have tc := ((rieszConstant_tendsto_zero hn).comp tr).mul_const B
  rw [zero_mul] at tc
  apply tendsto_order.2
  constructor
  · intro z hz
    filter_upwards [tl.eventually (lt_mem_nhds hz)] with i hi
    exact hi.trans_le (a.anti i 0 x (by simp))
  intro z hz
  have hz' := Real.one_lt_rpow hz hd
  have hv := a.sharpLimit.mul_const (z^d)
  rw [one_mul] at hv
  have hl := tm.add tc
  rw [add_zero] at hl
  filter_upwards [hu,hw,hl.eventually_lt hv hz',a.sharpLimit.eventually
    (lt_mem_nhds zero_lt_one)] with i hi hw' hlt hci
  by_contra! h
  have h1 := hz.le.trans h
  have hk := (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (zero_lt_one.trans hz).le h hd.le)
      (a.pos i 0).le).trans (peak_coef h1 (hd.le.trans hw'.1) (hd.le.trans hw'.2.1)
        hw'.2.2)) hci.le).trans (hi 0)
  rw [← mul_assoc] at hk
  have hc := rieszConstant_pos (s.ha i) (s.adm i).alpha_lt_N
  have hbad := (mul_lt_mul_of_pos_right hlt (a.pos i 0))
  rw [add_mul] at hbad
  exact (not_lt_of_ge hk) ((add_le_add le_rfl
    (le_mul_of_one_le_right (mul_pos hc hB).le h1)).trans_lt hbad)

theorem State.gLimit (a : State s C) (x : Space N) (hx : ‖x‖ < unitRadius N) :
    Tendsto (fun i => g (2/p) (s.n i) (s.θ i) (a.ρ i x)) atTop (𝓝 1) := by
  have hn : 1 ≤ N := by have := s.hN; omega
  obtain ⟨B,_,hu⟩ := a.peakUpper
  have tr : Tendsto s.α atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨s.ta,Eventually.of_forall s.ha⟩
  have tm := (cutoffKernel_integral_tendsto hn zero_lt_one).comp tr
  have tc := ((rieszConstant_tendsto_zero hn).comp tr).mul_const B
  have tl := (((tm.mul a.peakLimit).add tc).div a.sharpLimit one_ne_zero)
  rw [one_mul,zero_mul,add_zero,div_one] at tl
  refine tendsto_order.2 ⟨a.innerLower x hx,fun z hz => ?_⟩
  filter_upwards [hu,tl.eventually (gt_mem_nhds hz),a.sharpLimit.eventually
    (lt_mem_nhds zero_lt_one)] with i hi hlt hc
  exact lt_of_le_of_lt ((le_div_iff₀ hc).mpr (by rw [mul_comm]; exact hi x)) hlt
end TF47
