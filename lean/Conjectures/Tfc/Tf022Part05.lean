import Mathlib
import Conjectures.Tfc.Tf022Part05.ProfileDecay

/-!
# TF-022-05. Critical logarithmic growth

The profile and radius arguments use TF-022-02 by lmhy006 (7181827ae),
including the TF-022-01 estimates by team109 (f3a5992f2).

When the critical exponent is four, the square of the normalized profile
has a logarithmic tail. Compare it on the support ball with the radial
model in both directions. The additive error is bounded by a constant
times the inverse square of the peak. Its integral stays bounded because
the volume of the support ball grows like the square of the peak.
-/

open TF022EPrior
open TfcTf000 SmallSetInteraction CriticalScale HardCap MeasureTheory Filter Set TF022EDecay
open scoped Topology ENNReal
noncomputable section
namespace TF022E


private theorem slope_squeeze {f g e : ℕ → ℝ} {C : ℝ}
    (hg : Tendsto g atTop (𝓝 C)) (he : Tendsto e atTop (𝓝 0))
    (h : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ j in atTop,
        f j ≤ (1+ε)*g j ∧ g j ≤ (1+ε)*f j + K*e j) :
    Tendsto f atTop (𝓝 C) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hh : Tendsto (fun x : ℝ => (1+x)*b) (𝓝[>] 0) (𝓝 b) := by
      have ht : Tendsto (fun x : ℝ => (1+x)*b) (𝓝 0) (𝓝 ((1+0)*b)) := (tendsto_const_nhds.add tendsto_id).mul_const _
      simpa using ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨ε,hε,hεb⟩ := (Filter.Eventually.and (show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin)
      (hh.eventually (gt_mem_nhds hb))).exists
    change 0 < ε at hε
    obtain ⟨K,hK⟩ := h ε hε
    have ht := hg.sub (he.const_mul K)
    rw [mul_zero,sub_zero] at ht
    filter_upwards [hK,ht.eventually (lt_mem_nhds hεb)] with j hj hlt
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ 1+ε by positivity)
    exact hlt.trans_le (sub_le_iff_le_add.mpr hj.2)
  · intro b hb
    have hh : Tendsto (fun x : ℝ => (1+x)*C) (𝓝[>] 0) (𝓝 C) := by
      have ht : Tendsto (fun x : ℝ => (1+x)*C) (𝓝 0) (𝓝 ((1+0)*C)) := (tendsto_const_nhds.add tendsto_id).mul_const _
      simpa using ht.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    obtain ⟨ε,hε,hεb⟩ := (Filter.Eventually.and (show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin)
      (hh.eventually (gt_mem_nhds hb))).exists
    obtain ⟨K,hK⟩ := h ε hε
    filter_upwards [hK,(hg.const_mul (1+ε)).eventually (gt_mem_nhds hεb)] with j hj hlt
    exact hj.1.trans_lt hlt

private theorem relative_decay {A m η : ℝ} (hA : 0 < A) (hm : 0 < m) (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ ∀ t V : ℝ,
      (1+t^2)^(m/2) * |V-(1+t^2/A^2)^(-m/2)| < e →
      |V-(1+t^2/A^2)^(-m/2)| ≤ η*(1+t^2/A^2)^(-m/2) := by
  let D := 1+1/A^2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨η/D^(m/2),by positivity,?_⟩
  intro t V ht
  have hle : 1+t^2/A^2 ≤ (1+t^2)*D := by
    dsimp [D]
    field_simp
    nlinarith [sq_nonneg (t*A)]
  let y := |V-(1+t^2/A^2)^(-m/2)|
  change y ≤ _
  rw [neg_div, Real.rpow_neg (by positivity), ←div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have ht' := (lt_div_iff₀ (by positivity : 0 < D^(m/2))).mp ht
  calc
    _ ≤ y*((1+t^2)*D)^(m/2) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hle (by positivity)) (abs_nonneg _)
    _ = (1+t^2)^(m/2)*y*D^(m/2) := by
      rw [Real.mul_rpow (by positivity) hD.le]
      ring
    _ ≤ _ := ht'.le

private theorem support_asymptotic {N : ℕ} {q M T : ℕ → ℝ} {c : ℝ}
    (hn : 0 < (N:ℝ)) (hm : ∀ j, 0 < M j) (hM : Tendsto M atTop atTop)
    (hq : Tendsto q atTop (𝓝 4)) (hT : ∀ j, 0 < T j) (hc : 0 < c)
    (hs : Tendsto (fun j => T j / M j^(2/(N:ℝ))) atTop (𝓝 c)) :
    Tendsto T atTop atTop ∧
    Tendsto (fun j => Real.log (1/M j^(2-q j))) atTop atTop ∧
    Tendsto (fun j => Real.log (T j)/Real.log (1/M j^(2-q j))) atTop (𝓝 (1/(N:ℝ))) ∧
    Tendsto (fun j => (T j)^N/(M j)^2) atTop (𝓝 (c^N)) := by
  have hlog := Real.tendsto_log_atTop.comp hM
  have heq (j : ℕ) : Real.log (1/M j^(2-q j)) = (q j-2)*Real.log (M j) := by
    rw [one_div, Real.log_inv, Real.log_rpow (hm j)]
    ring
  refine ⟨?_,?_,?_,?_⟩
  · apply (hs.pos_mul_atTop hc ((tendsto_rpow_atTop (by positivity : 0 < 2/(N:ℝ))).comp hM)).congr'
    exact Eventually.of_forall fun j => div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hm j) _).ne'
  · simp_rw [heq]
    exact (hq.sub_const 2).pos_mul_atTop (by norm_num) hlog
  · have hr := (hs.log hc.ne').div_atTop hlog
    have ht := (hr.add_const (2/(N:ℝ))).div (hq.sub_const 2) (by norm_num)
    rw [show (0 + 2/(N:ℝ))/(4-2)=1/(N:ℝ) by ring] at ht
    apply ht.congr'
    filter_upwards [hlog.eventually_gt_atTop 0] with j hj
    change 0 < Real.log (M j) at hj
    change (Real.log (T j / M j^(2/(N:ℝ))) / Real.log (M j)+2/(N:ℝ))/(q j-2) = _
    rw [heq, Real.log_div (hT j).ne' (Real.rpow_pos_of_pos (hm j) _).ne', Real.log_rpow (hm j),
      sub_div, mul_div_cancel_right₀ _ hj.ne', sub_add_cancel]
    simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
  · apply (hs.pow N).congr'
    refine Eventually.of_forall fun j => ?_
    change (T j / M j^(2/(N:ℝ)))^N = _
    rw [div_pow, ← Real.rpow_natCast (M j^(2/(N:ℝ))), ←Real.rpow_mul (hm j).le,
      div_mul_cancel₀ _ hn.ne', Real.rpow_two]


private theorem polar_power_half {N : ℕ} {x : ℝ} (hx : 0 < x) :
    (x^2)^((N : ℝ)/2) = x^N := by
  rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le, Nat.cast_ofNat,
    show 2*((N:ℝ)/2) = N by ring, Real.rpow_natCast]

private theorem polar_tail {N : ℕ} {A : ℝ} (hn : 1 ≤ N) (hA : 0 < A) :
    Tendsto (fun x : ℝ => x^(N-1)*(1+x^2/A^2)^(-((N:ℝ)/2))*x) atTop (𝓝 (A^(N:ℝ))) := by
  have hlim : Tendsto (fun x : ℝ => 1/x^2+1/A^2) atTop (𝓝 (1/A^2)) := by
    simpa only [zero_add] using (((tendsto_const_nhds (x:=(1:ℝ))).div_atTop
      (tendsto_pow_atTop (show (2:ℕ) ≠ 0 by decide))).add_const (1/A^2))
  have hpow := hlim.rpow_const (p:= -((N:ℝ)/2)) (.inl (by positivity))
  rw [one_div (A^2), Real.inv_rpow (sq_nonneg _), Real.rpow_neg (sq_nonneg _), inv_inv,
    polar_power_half hA, ←Real.rpow_natCast A N] at hpow
  refine hpow.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [←one_div (A^2), show 1/x^2+1/A^2 = (1+x^2/A^2)/x^2 by field_simp,
    Real.div_rpow (by positivity) (sq_nonneg _),
    Real.rpow_neg (sq_nonneg x), div_inv_eq_mul, polar_power_half hx]
  rw [mul_right_comm (x^(N-1)), ← pow_succ, Nat.sub_add_cancel hn, mul_comm]

private theorem polar_lower {f : ℝ → ℝ} {b c : ℝ} (h : b < c) (hf : Continuous f)
    (ht : Tendsto (fun x => f x*x) atTop (𝓝 c)) :
    ∀ᶠ T : ℝ in atTop, b < (∫ x in (0:ℝ)..T, f x) / Real.log T := by
  obtain ⟨d,hbd,hdc⟩ := exists_between h
  obtain ⟨R,hR⟩ := eventually_atTop.1
    ((ht.eventually (lt_mem_nhds hdc)).and (eventually_gt_atTop (0:ℝ)))
  have hR0 : 0 < R := (hR R le_rfl).2
  let C := (∫ x in (0:ℝ)..R, f x) - d*Real.log R
  have hC : Tendsto (fun T => C/Real.log T + d) atTop (𝓝 d) := by
    simpa using ((tendsto_const_nhds (x:=C)).div_atTop Real.tendsto_log_atTop).add_const d
  filter_upwards [hC.eventually (lt_mem_nhds hbd), eventually_ge_atTop R,
    eventually_gt_atTop (1:ℝ)] with T hb hRT hT
  have hT0 := zero_lt_one.trans hT
  have hlog := Real.log_pos hT
  have hi : (0:ℝ) ∉ uIcc R T := by
    rw [uIcc_of_le hRT]
    exact fun hx => hR0.not_ge hx.1
  have hb' : b * Real.log T < C + d*Real.log T := by
    exact (lt_div_iff₀ hlog).mp (show b < (C+d*Real.log T)/Real.log T by
      rw [add_div, mul_div_cancel_right₀ _ hlog.ne']
      exact hb)
  have ht' : (∫ x in R..T, d*x⁻¹) ≤ ∫ x in R..T, f x := by
    refine intervalIntegral.integral_mono_on hRT ?_ (hf.intervalIntegrable R T) ?_
    · have hcont : ContinuousOn (fun x : ℝ => d*x⁻¹) (uIcc R T) :=
        continuousOn_const.mul (continuousOn_id.inv₀ (fun x hx h => hi (h ▸ hx)))
      exact hcont.intervalIntegrable
    · intro x hx
      rw [← div_eq_mul_inv]
      exact (div_le_iff₀ (hR x hx.1).2).mpr (le_of_lt (hR x hx.1).1)
  rw [intervalIntegral.integral_const_mul, integral_inv hi, Real.log_div hT0.ne' hR0.ne'] at ht'
  rw [lt_div_iff₀ hlog, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 R) (hf.intervalIntegrable R T)]
  dsimp only [C] at hb'
  linarith

private theorem polar_primitive {f : ℝ → ℝ} {c : ℝ} (hf : Continuous f)
    (ht : Tendsto (fun x => f x*x) atTop (𝓝 c)) :
    Tendsto (fun T => (∫ x in (0:ℝ)..T, f x) / Real.log T) atTop (𝓝 c) := by
  refine tendsto_order.2 ⟨fun _ h => polar_lower h hf ht, ?_⟩
  intro b h
  have ht' : Tendsto (fun x => (-f x)*x) atTop (𝓝 (-c)) := by
    simpa only [neg_mul] using ht.neg
  filter_upwards [polar_lower (neg_lt_neg h) hf.neg ht'] with T hT
  simpa only [Pi.neg_apply, intervalIntegral.integral_neg, neg_div, neg_lt_neg_iff] using hT

-- Polar normalization as in TF-022-01 (team109, f3a5992f2), also contained in
-- TF-022-02 (lmhy006, 7181827ae). Here the radial integral is truncated.
private theorem polar_ball_eval {N : ℕ} {T : ℝ} (hn : 1 ≤ N) (hT : 0 < T) (g : ℝ → ℝ) :
    (∫ x in Metric.ball (0 : Space N) T, g ‖x‖) =
      (N:ℝ)*(Real.pi^((N:ℝ)/2) / Real.Gamma ((N:ℝ)/2+1)) *
        ∫ x in (0:ℝ)..T, x^(N-1)*g x := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hv := integral_fun_norm_addHaar (volume : Measure (Space N)) ((Iio T).indicator g)
  rw [show Module.finrank ℝ (Space N) = N by simp [Space],
    nsmul_eq_mul, smul_eq_mul, unit_volume_real hn] at hv
  have hi : (fun x : Space N => (Iio T).indicator g ‖x‖) =
      (Metric.ball (0 : Space N) T).indicator (fun x => g ‖x‖) := by
    funext x
    simp [indicator, Metric.mem_ball, dist_zero_right]
  have hj : (fun x : ℝ => x^(N-1) • (Iio T).indicator g x) =
      (Iio T).indicator (fun x => x^(N-1)*g x) := by
    funext x
    by_cases hx : x < T <;> simp [indicator, hx]
  rw [hi, integral_indicator measurableSet_ball, hj, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio] at hv
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  simpa only [mul_assoc] using hv

theorem critical_ball {N : ℕ} {A : ℝ} (hn : 1 ≤ N) (hA : 0 < A) :
    Tendsto (fun T : ℝ => (∫ x in Metric.ball (0 : Space N) T,
      (1+‖x‖^2/A^2)^(-((N:ℝ)/2))) / Real.log T)
      atTop (𝓝 ((N:ℝ)*(Real.pi^((N:ℝ)/2) / Real.Gamma ((N:ℝ)/2+1))*A^(N:ℝ))) := by
  let g := fun x : ℝ => (1+x^2/A^2)^(-((N:ℝ)/2))
  have hg : Continuous g := by
    exact (continuous_const.add ((continuous_id.pow 2).div_const (A^2))).rpow_const
      (fun x => .inl (by change (1:ℝ)+x^2/A^2 ≠ 0; positivity))
  have hf : Continuous fun x => x^(N-1)*g x := (continuous_id.pow (N-1)).mul hg
  have h := polar_primitive hf (polar_tail hn hA)
  refine (h.const_mul ((N:ℝ)*(Real.pi^((N:ℝ)/2) / Real.Gamma ((N:ℝ)/2+1)))).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  rw [← mul_div_assoc, ← polar_ball_eval hn hT g]

-- The split at M*w = 1 follows the argument of lmhy006 in
-- TF-022-02 (7181827ae), here retaining the full scale factor.
private theorem critical_control {p L M q w V : ℝ}
    (hp : 2 < p) (hL : 0 < L) (hM : 1 ≤ M) (hq : 4 < q) (hw : 0 < w)
    (hw1 : w ≤ 1) (hf : L ≤ M*w)
    (he : M^(2-q)*w + w^(q-1) = V*w^(p-1)) :
    w^(4-p) ≤ M^(q-4)*V ∧ V ≤ w^(4-p) + L^(2-p)/M^(4-p) := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hv : V = (M*w)^(2-p)*M^(p-q) + w^(q-p) := by
    apply mul_right_cancel₀ (Real.rpow_pos_of_pos hw (p-1)).ne'
    rw [←he, add_mul, Real.mul_rpow hM0.le hw.le, mul_right_comm (M^(2-p)),
      mul_assoc (M^(2-p)*M^(p-q)), ← Real.rpow_add hM0, ← Real.rpow_add hw,
      ← Real.rpow_add hw, show 2-p+(p-q)=2-q by ring, show 2-p+(p-1)=1 by ring,
      Real.rpow_one, show q-p+(p-1)=q-1 by ring]
  rw [hv]
  constructor
  · rw [mul_add, mul_left_comm (M^(q-4)), ← Real.rpow_add hM0, show q-4+(p-q)=p-4 by ring]
    rcases le_total (M*w) 1 with h|h
    · apply le_add_of_le_of_nonneg _ (by positivity)
      have ht := Real.rpow_le_one (mul_pos hM0 hw).le h (by norm_num : (0:ℝ) ≤ 2)
      calc
        _ = (M*w)^(2:ℝ) * ((M*w)^(2-p)*M^(p-4)) := by
          rw [←mul_assoc, ←Real.rpow_add (mul_pos hM0 hw), show 2+(2-p)=4-p by ring,
            Real.mul_rpow hM0.le hw.le, mul_right_comm, ← Real.rpow_add hM0,
            show 4-p+(p-4)=0 by ring, Real.rpow_zero, one_mul]
        _ ≤ _ := mul_le_of_le_one_left (by positivity) ht
    · apply le_add_of_nonneg_of_le (by positivity)
      calc
        _ ≤ (M*w)^(q-4)*w^(4-p) := le_mul_of_one_le_left (by positivity)
          (Real.one_le_rpow h (sub_nonneg.mpr hq.le))
        _ = _ := by
          rw [Real.mul_rpow hM0.le hw.le, mul_assoc, ← Real.rpow_add hw,
            show q-4+(4-p)=q-p by ring]
  · rw [add_comm, div_eq_mul_inv, ← Real.rpow_neg hM0.le]
    exact add_le_add (Real.rpow_le_rpow_of_exponent_ge hw hw1 (by linarith))
      (mul_le_mul (Real.rpow_le_rpow_of_nonpos hL hf (by linarith))
        (Real.rpow_le_rpow_of_exponent_le hM (by linarith)) (by positivity) (by positivity))

private theorem critical_factor {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η < 1/2 ∧ (1+4*η)^a ≤ 1+ε := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := ((hi.const_mul 4).const_add 1).rpow_const (p:=a) (.inr ha.le)
  simp only [mul_zero, add_zero, Real.one_rpow] at h
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨η,hη,hη1,hη2⟩ := (hpos.and ((hi.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ)<1/2))).and (h.eventually (gt_mem_nhds
      (show 1 < 1+ε by linarith))))).exists
  exact ⟨η,hη,hη1,le_of_lt hη2⟩

private theorem critical_split {V W η X Y : ℝ} (hη : 0 < η) (hη1 : η < 1/2)
    (hW : 0 < W) (hX : 0 < X) (hY : 0 < Y)
    (hclose : |V-W| ≤ η*W) (hx : X ≤ (1+η)*V) (hy : V ≤ X+Y) :
    X ≤ (1+4*η)*W ∧ (W ≤ (1+4*η)*X ∨ W ≤ ((1+4*η)/η)*Y) := by
  obtain ⟨hu, hv⟩ := abs_le.mp hclose
  have hη2 : η*η ≤ η/2 := by nlinarith
  have ha : (1+η) ≤ (1-η)*(1+4*η) := by nlinarith
  have hb : (1-η)*W ≤ X+Y := by linarith
  have hc : 0 < 1-η := by linarith
  constructor
  · calc
      _ ≤ (1+η)*((1+η)*W) := hx.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      _ ≤ _ := by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (by nlinarith) hW.le
  · rcases le_total Y (η*X) with h | h
    · left
      apply le_of_mul_le_mul_left _ hc
      rw [←mul_assoc]
      exact le_trans (by linarith : (1-η)*W ≤ (1+η)*X) (mul_le_mul_of_nonneg_right ha hX.le)
    · right
      apply le_of_mul_le_mul_left _ hc
      rw [←mul_assoc, ←mul_div_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha hη.le) hY.le)
      rw [div_mul_eq_mul_div, le_div_iff₀ hη]
      nlinarith [mul_le_mul_of_nonneg_right hb hη.le]

theorem compare_critical {p L ε : ℝ} (hp : 2 < p) (hp4 : p < 4)
    (hL : 0 < L) (hε : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ M q w V W : ℝ,
    1 ≤ M → 4 < q → M^(q-4) ≤ 1+η → 0 < w → w ≤ 1 → L ≤ M*w →
    M^(2-q)*w + w^(q-1) = V*w^(p-1) → 0 < W → |V-W| ≤ η*W →
      w^2 ≤ (1+ε)*W^(2/(4-p)) ∧ W^(2/(4-p)) ≤ (1+ε)*w^2 + K/M^2 := by
  let a := 2/(4-p)
  have hpp : 0 < 4-p := sub_pos.mpr hp4
  have ha : 0 < a := div_pos (by norm_num) hpp
  obtain ⟨η,hη,hη1,hηa⟩ := critical_factor ha hε
  refine ⟨η,(((1+4*η)/η)*L^(2-p))^a, hη, by positivity, ?_⟩
  intro M q w V W hM hq hscale hw hw1 hf he hW hclose
  have hM0 : 0 < M := by linarith
  have hV : 0 < V := by
    have hu := (abs_le.mp hclose).1
    nlinarith
  obtain ⟨hx,hy⟩ := critical_control hp hL hM hq hw hw1 hf he
  obtain ⟨hu,hv⟩ := critical_split hη hη1 hW (by positivity : 0 < w^(4-p))
    (by positivity : 0 < L^(2-p)/M^(4-p)) hclose
    (hx.trans (mul_le_mul_of_nonneg_right hscale hV.le)) hy
  have hs (t : ℝ) (ht : 0 ≤ t) : (t^(4-p))^a = t^2 := by
    rw [←Real.rpow_mul ht, show (4-p)*a = 2 by dsimp [a]; field_simp, Real.rpow_two]
  constructor
  · calc
      w^2 = (w^(4-p))^a := (hs w hw.le).symm
      _ ≤ ((1+4*η)*W)^a := Real.rpow_le_rpow (by positivity) hu ha.le
      _ ≤ (1+ε)*W^a := by
        rw [Real.mul_rpow (by positivity) hW.le]
        exact mul_le_mul_of_nonneg_right hηa (by positivity)
  · rcases hv with hv | hv
    · apply le_add_of_le_of_nonneg _ (by positivity)
      calc
        W^a ≤ ((1+4*η)*w^(4-p))^a := Real.rpow_le_rpow hW.le hv ha.le
        _ ≤ (1+ε)*w^2 := by
          rw [Real.mul_rpow (by positivity) (by positivity), hs w hw.le]
          exact mul_le_mul_of_nonneg_right hηa (sq_nonneg _)
    · apply le_add_of_nonneg_of_le (by positivity)
      have hm := Real.rpow_le_rpow hW.le hv ha.le
      rw [←mul_div_assoc, Real.div_rpow (by positivity) (by positivity), hs M hM0.le] at hm
      exact hm

theorem ball_inequalities {N : ℕ} {A T M ε K : ℝ} {w : Space N → ℝ}
    (hn : 1 ≤ N) (hA : 0 < A) (hT : 0 < T)
    (hw : AEStronglyMeasurable w volume)
    (hcap : ∀ x, 0 ≤ w x ∧ w x ≤ 1)
    (hz : ∀ x, T ≤ ‖x‖ → w x = 0)
    (h : ∀ᵐ x ∂volume, ‖x‖ < T →
      w x^2 ≤ (1+ε)*(1+‖x‖^2/A^2)^(-((N:ℝ)/2)) ∧
      (1+‖x‖^2/A^2)^(-((N:ℝ)/2)) ≤ (1+ε)*w x^2 + K/M^2) :
    let I := ∫ x in Metric.ball (0 : Space N) T, (1+‖x‖^2/A^2)^(-((N:ℝ)/2))
    localLq 2 w ≤ (1+ε)*I ∧ I ≤ (1+ε)*localLq 2 w +
      K*((Real.pi^((N:ℝ)/2) / Real.Gamma ((N:ℝ)/2+1))*(T^N/M^2)) := by
  intro I
  let B := Metric.ball (0 : Space N) T
  let f := fun x : Space N => (1+‖x‖^2/A^2)^(-((N:ℝ)/2))
  let g := fun x : Space N => w x ^ 2
  have hcont : Continuous f := by
    exact (continuous_const.add ((continuous_norm.pow 2).div_const (A^2))).rpow_const
      (fun x => .inl (by change (1:ℝ)+‖x‖^2/A^2 ≠ 0; positivity))
  have hf : Integrable f (volume.restrict B) :=
    (hcont.continuousOn.integrableOn_compact (μ := volume)
      (isCompact_closedBall (0 : Space N) T)).mono_set Metric.ball_subset_closedBall
  have hconst (c : ℝ) : Integrable (fun _ : Space N => c) (volume.restrict B) :=
    integrableOn_const measure_ball_lt_top.ne
  have hg : Integrable g (volume.restrict B) := by
    apply (hconst 1).mono'
    · exact (hw.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable.restrict
    · refine ae_of_all _ fun x => ?_
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ (hcap x).1 (hcap x).2
  have ha : ∀ᵐ x ∂volume.restrict B,
      g x ≤ (1+ε)*f x ∧ f x ≤ (1+ε)*g x + K/M^2 := by
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem (μ:=volume)
      (show MeasurableSet B from measurableSet_ball)] with x hx hxB
    exact hx (by simpa [B, Metric.mem_ball] using hxB)
  have hgw : localLq 2 w = ∫ x in B, g x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · unfold localLq lebesgue
      exact integral_congr_ae (ae_of_all _ fun x => by simp [absPow, g])
    · intro x hx
      have hx' : T ≤ ‖x‖ := by simpa [B, Metric.mem_ball] using hx
      simp [g,hz x hx']
  have hvol : volume.real B = T^N*(Real.pi^((N:ℝ)/2) / Real.Gamma ((N:ℝ)/2+1)) := by
    let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    rw [← unit_volume_real hn, Measure.real_def, Measure.real_def, Measure.addHaar_ball volume _ hT.le,
      show Module.finrank ℝ (Space N) = N by simp [Space], ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hhi := integral_mono_ae hg (hf.const_mul (1+ε)) (ha.mono fun _ hx => hx.1)
  have hlo := integral_mono_ae hf ((hg.const_mul (1+ε)).add (hconst (K/M^2)))
    (ha.mono fun _ hx => hx.2)
  rw [integral_const_mul] at hhi
  rw [integral_add' (hg.const_mul (1+ε)) (hconst (K/M^2)), integral_const_mul, setIntegral_const,
    smul_eq_mul, hvol] at hlo
  rw [hgw]
  refine ⟨hhi,hlo.trans_eq ?_⟩
  exact congrArg (fun y => (1+ε)*(∫ x in B, g x) + y) (by ring)

set_option maxHeartbeats 1600000 in
theorem critical_mass {N : ℕ} {α p A : ℝ} {M q T : ℕ → ℝ} {w V : ℕ → Space N → ℝ}
    (hn : 1 ≤ N) (_ha : 0 < α) (han : α < (N:ℝ)) (hp : 2 < p)
    (hpcrit : p = 2*((N:ℝ)+α)/(N:ℝ)) (hA : 0 < A)
    (hm : ∀ j, 0 < M j) (hM : Tendsto M atTop atTop)
    (hq : Tendsto q atTop (𝓝 4)) (h4 : ∀ j, 4 < q j)
    (hd : Tendsto (fun j => (q j-4)*Real.log (M j)) atTop (𝓝 0))
    (hT : ∀ j, 0 < T j) (hs : ∃ c : ℝ, 0 < c ∧ Tendsto (fun j => T j / M j^(2/(N:ℝ))) atTop (𝓝 c))
    (hw : ∀ j, AEStronglyMeasurable (w j) volume)
    (hcap : ∀ j x, 0 ≤ w j x ∧ w j x ≤ 1)
    (hz : ∀ j x, T j ≤ ‖x‖ → w j x = 0)
    (hfloor : ∃ L : ℝ, 0 < L ∧ ∀ᶠ j in atTop, ∀ x : Space N, ‖x‖ < T j → L ≤ M j*w j x)
    (he : ∀ j, ∀ᵐ x ∂volume, M j^(2-q j)*w j x + w j x^(q j-1) = V j x*w j x^(p-1))
    (hv : ∀ e : ℝ, 0 < e → ∀ᶠ j in atTop, ∀ x : Space N,
      (1+‖x‖^2)^(((N:ℝ)-α)/2)*|V j x-(1+‖x‖^2/A^2)^(-((N:ℝ)-α)/2)| < e) :
    Tendsto (fun j => localLq 2 (w j) / Real.log (1/M j^(2-q j))) atTop
      (𝓝 ((Real.pi^((N:ℝ)/2) / Real.Gamma ((N:ℝ)/2+1))*A^(N:ℝ))) := by
  obtain ⟨c,hc,hscale⟩ := hs
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp4 : p < 4 := by rw [hpcrit,div_lt_iff₀ hn']; linarith
  have hratio : (-((N:ℝ)-α)/2)*(2/(4-p)) = -((N:ℝ)/2) := by
    have hlt := sub_pos.mpr hp4
    field_simp
    rw [hpcrit]
    field_simp
    ring
  obtain ⟨ht,hu,hlog,hvol⟩ := support_asymptotic hn' hm hM hq hT hc hscale
  let B := Real.pi^((N:ℝ)/2) / Real.Gamma ((N:ℝ)/2+1)
  let u := fun j => Real.log (1/M j^(2-q j))
  let I := fun j => ∫ x in Metric.ball (0 : Space N) (T j),
      (1+‖x‖^2/A^2)^(-((N:ℝ)/2))
  have hl : Tendsto (fun j => I j / u j) atTop (𝓝 (B*A^(N:ℝ))) := by
    have ht' := ((critical_ball hn hA).comp ht).mul hlog
    change Tendsto (fun j => I j / Real.log (T j) * (Real.log (T j) / u j)) atTop
      (𝓝 ((N:ℝ)*B*A^(N:ℝ)*(1/(N:ℝ)))) at ht'
    rw [show (N:ℝ)*B*A^(N:ℝ)*(1/(N:ℝ)) = B*A^(N:ℝ) by field_simp] at ht'
    apply ht'.congr'
    filter_upwards [ht.eventually_gt_atTop 1] with j hj
    rw [←mul_div_assoc,div_mul_cancel₀ _ (Real.log_pos hj).ne']
  have hsmall : Tendsto (fun j => B*(T j^N/M j^2) / u j) atTop (𝓝 0) :=
    (hvol.const_mul B).div_atTop hu
  have hpow : Tendsto (fun j => M j^(q j-4)) atTop (𝓝 1) := by
    have hg := hd.rexp
    rw [Real.exp_zero] at hg
    refine hg.congr' (Eventually.of_forall fun j => ?_)
    dsimp only
    rw [Real.rpow_def_of_pos (hm j), mul_comm]
  obtain ⟨L,hL,hjump⟩ := hfloor
  apply slope_squeeze hl hsmall
  intro ε hε
  obtain ⟨η,K,hη,_,hcmp⟩ := compare_critical hp hp4 hL hε
  obtain ⟨e,hepos,hrel⟩ := relative_decay hA (sub_pos.mpr han) hη
  refine ⟨K,?_⟩
  filter_upwards [hu.eventually_gt_atTop 0,hM.eventually_ge_atTop 1,
    hpow.eventually (gt_mem_nhds (show 1 < 1+η by linarith)),hv e hepos,hjump]
    with j huj hMj hpowj hvj hjumpj
  have hpoint : ∀ᵐ x ∂volume, ‖x‖ < T j →
      w j x^2 ≤ (1+ε)*(1+‖x‖^2/A^2)^(-((N:ℝ)/2)) ∧
      (1+‖x‖^2/A^2)^(-((N:ℝ)/2)) ≤ (1+ε)*w j x^2 + K/M j^2 := by
    filter_upwards [he j] with x hx
    intro hxt
    have hj := hjumpj x hxt
    have hwj : 0 < w j x := pos_of_mul_pos_right (hL.trans_le hj) (hm j).le
    have hcx := hcmp (M j) (q j) (w j x) (V j x) _
      hMj (h4 j) (le_of_lt hpowj) hwj (hcap j x).2 hj hx
      (by positivity : 0 < (1+‖x‖^2/A^2)^(-((N:ℝ)-α)/2)) (hrel _ _ (hvj x))
    rw [←Real.rpow_mul (by positivity : 0 ≤ 1+‖x‖^2/A^2),hratio] at hcx
    exact hcx
  obtain ⟨hi,hi'⟩ := ball_inequalities hn hA (hT j) (hw j) (hcap j) (hz j) hpoint
  change 0 < u j at huj
  constructor
  · rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right hi huj.le
  · rw [←mul_div_assoc, ←mul_div_assoc, ←add_div]
    exact div_le_div_of_nonneg_right hi' huj.le

-- Polar integration with CriticalScale.radial_beta as in the verified
-- Tf022Part02.Tf022Part01Group3, now for an unweighted power of the profile.
private theorem bubble_integral {N : ℕ} {A d : ℝ} (hn : 1 ≤ N) (hA : 0 < A)
    (hd : (N:ℝ)/2 < d) :
    (∫ x : Space N, (1+‖x‖^2/A^2)^(-d)) =
      A^(N:ℝ) * Real.pi^((N:ℝ)/2) * Real.Gamma (d-(N:ℝ)/2) / Real.Gamma d := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let g := fun x : ℝ => (1+x^2/A^2)^(-d)
  have hv := integral_fun_norm_addHaar (volume : Measure (Space N)) g
  rw [show Module.finrank ℝ (Space N) = N by simp [Space],
    nsmul_eq_mul, smul_eq_mul, unit_volume_real hn] at hv
  have hb := radial_beta hn' (show 0 < 2*d-(N:ℝ) by linarith) hA
  rw [show (2*d-(N:ℝ)+N)/2 = d by ring, show (2*d-(N:ℝ))/2 = d-N/2 by ring] at hb
  have hi : (∫ x in Ioi (0:ℝ), x^(N-1) • g x) =
      A^(N:ℝ) * (ProbabilityTheory.beta ((N:ℝ)/2) (d-N/2)/2) := by
    rw [← hb]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    change x^(N-1)*(1+x^2/A^2)^(-d) = _
    rw [← Real.rpow_natCast x (N-1), Nat.cast_sub hn, Nat.cast_one]
  rw [hi, ProbabilityTheory.beta, show (N:ℝ)/2+(d-N/2)=d by ring,
    Real.Gamma_add_one (by positivity : 0 < (N:ℝ)/2).ne'] at hv
  refine hv.trans ?_
  have hG := (Real.Gamma_pos_of_pos (by positivity : 0 < (N:ℝ)/2)).ne'
  field_simp

theorem critical_high {N : ℕ} {α p A β D : ℝ} {q : ℕ → ℝ}
    {w : ℕ → Space N → ℝ} {b : Space N → ℝ}
    (hn : 1 ≤ N) (ha : 0 < α) (han : α < (N:ℝ)) (hp : 2 < p)
    (hpcrit : p = 2*((N:ℝ)+α)/(N:ℝ)) (hA : 0 < A)
    (hq : Tendsto q atTop (𝓝 4)) (h4 : ∀ j, 4 < q j) (hs : (N:ℝ) < β) (hD : 0 < D)
    (hw : ∀ j, AEStronglyMeasurable (w j) volume)
    (hcap : ∀ j x, 0 ≤ w j x ∧ w j x ≤ 1)
    (hlim : ∀ x, Tendsto (fun j => w j x) atTop (𝓝 (b x)))
    (hb : ∀ x, b x = (1+‖x‖^2/A^2)^(-((N : ℝ)+α)/(2*p)))
    (hdom : ∀ᶠ j in atTop, ∀ x, w j x^p ≤ D*(1+‖x‖)^(-β)) :
    Tendsto (fun j => localLq (q j) (w j)) atTop
      (𝓝 (A^(N:ℝ) * Real.pi^((N:ℝ)/2) * Real.Gamma ((N:ℝ)/2) / Real.Gamma (N:ℝ))) := by
  have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp0 : 0 < p := by linarith
  have hp4 : p < 4 := by
    rw [hpcrit, div_lt_iff₀ hn']
    linarith
  have he : -((N:ℝ)+α)/(2*p)*4 = -(N:ℝ) := by
    rw [hpcrit]
    field_simp
    norm_num
  have hcrit : localLq 4 b =
      A^(N:ℝ) * Real.pi^((N:ℝ)/2) * Real.Gamma ((N:ℝ)/2) / Real.Gamma (N:ℝ) := by
    have hv := bubble_integral hn hA (show (N:ℝ)/2 < (N:ℝ) by linarith)
    rw [show (N:ℝ)-N/2 = N/2 by ring] at hv
    rw [← hv]
    unfold localLq lebesgue
    apply integral_congr_ae
    apply ae_of_all
    intro x
    unfold absPow
    have hx : 0 ≤ 1+‖x‖^2/A^2 := by positivity
    rw [hb, abs_of_nonneg (Real.rpow_nonneg hx _), ← Real.rpow_mul hx, he]
  -- The density bound used in TF-022-02 by lmhy006 also controls the higher powers.
  let G := fun x : Space N => D*(1+‖x‖)^(-β)
  have hG : Integrable G volume := (integrable_one_add_norm (μ := volume)
    (by simpa [Space] using hs : (Module.finrank ℝ (Space N) : ℝ) < β)).const_mul D
  rw [← hcrit]
  unfold localLq absPow
  apply tendsto_integral_filter_of_dominated_convergence G
  · exact Eventually.of_forall fun j =>
      ((hw j).aemeasurable.abs.pow_const (q j)).aestronglyMeasurable
  · filter_upwards [hdom] with j hj
    apply ae_of_all
    intro x
    obtain ⟨h0,h1⟩ := hcap j x
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    have hG0 : 0 ≤ G x := mul_nonneg hD.le (Real.rpow_nonneg (by positivity) _)
    exact abs_le.mpr ⟨(neg_nonpos.mpr hG0).trans (Real.rpow_nonneg h0 _),
      (Real.rpow_le_rpow_of_exponent_ge' h0 h1 hp0.le (hp4.trans (h4 j)).le).trans (hj x)⟩
  · exact hG
  · exact ae_of_all _ fun x => (hlim x).abs.rpow hq (Or.inr (by norm_num))

theorem first_coefficient {N : ℕ} {α p A : ℝ} {M q B D : ℕ → ℝ}
    (hn : 0 < (N:ℝ)) (ha : 0 < α) (hp : p = 2*((N:ℝ)+α)/(N:ℝ)) (hA : 0 < A)
    (hm : ∀ j, 0 < M j) (hM : Tendsto M atTop atTop)
    (hq : Tendsto q atTop (𝓝 4)) (h4 : ∀ j, 4 < q j)
    (hB : Tendsto (fun j => B j / Real.log (1/M j^(2-q j))) atTop
      (𝓝 ((Real.pi^((N:ℝ)/2) / Real.Gamma ((N:ℝ)/2+1))*A^(N:ℝ))))
    (hD : Tendsto D atTop (𝓝 (A^(N:ℝ) * Real.pi^((N:ℝ)/2) *
      Real.Gamma ((N:ℝ)/2) / Real.Gamma (N:ℝ))))
    (hbal : ∀ j, M j^(2-q j)/(q j-4) = ((N:ℝ)+α)/(q j*((N:ℝ)*(p-1)-α)) * (D j / B j)) :
    Tendsto (fun j => M j^(2-q j)*Real.log (1/M j^(2-q j))/(q j-4))
      atTop (𝓝 ((N : ℝ)*Real.Gamma ((N : ℝ)/2)^2/(8*Real.Gamma (N : ℝ)))) := by
  have hden : (N:ℝ)*(p-1)-α = (N:ℝ)+α := by
    rw [hp]
    field_simp
    ring
  have hG := Real.Gamma_pos_of_pos (show 0 < (N:ℝ)/2 by positivity)
  have hGN := Real.Gamma_pos_of_pos hn
  have hG' := Real.Gamma_pos_of_pos (show 0 < (N:ℝ)/2+1 by positivity)
  have ht := (hD.div hB (by positivity)).div hq (by norm_num)
  have hC :
      (A^(N:ℝ) * Real.pi^((N:ℝ)/2) * Real.Gamma ((N:ℝ)/2) / Real.Gamma (N:ℝ)) /
      ((Real.pi^((N:ℝ)/2) / Real.Gamma ((N:ℝ)/2+1))*A^(N:ℝ)) / 4 =
      (N : ℝ)*Real.Gamma ((N : ℝ)/2)^2/(8*Real.Gamma (N : ℝ)) := by
    rw [Real.Gamma_add_one (by positivity : (N:ℝ)/2 ≠ 0)]
    field_simp
    norm_num
  rw [hC] at ht
  refine ht.congr' ?_
  filter_upwards [hM.eventually_gt_atTop 1] with j hj
  have hl : 0 < Real.log (1/M j^(2-q j)) := by
    apply Real.log_pos
    rw [one_div, ← Real.rpow_neg (hm j).le]
    exact Real.one_lt_rpow hj (by linarith [h4 j])
  have hna : 0 < (N:ℝ)+α := by positivity
  have hq0 : 0 < q j := by linarith [h4 j]
  change D j / (B j / Real.log (1/M j^(2-q j))) / q j = _
  rw [mul_div_right_comm, hbal, hden, div_div_eq_mul_div]
  field_simp

private theorem moment_cancel {n α p q r a b c d : ℝ}
    (hn : 0 < n + α) (hp : 0 < n*(p-1)-α) (hq : 0 < q) (hqr : 0 < q-r)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (a/b)/(q-r) = (n+α)/(q*(n*(p-1)-α)) *
      (a*c*((n*(p-1)-α)/((n+α)*(q-r)/q)*d)/(b*c*d)) := by
  field_simp

set_option maxHeartbeats 900000 in
theorem scaled_ratio {N : ℕ} {α p q r l M : ℝ} {u : Space N → ℝ}
    (hn : 0 < (N:ℝ)) (ha : 0 < α) (haN : α < N) (hp : 2 < p)
    (hr : r = 2 * (N : ℝ) * p / ((N : ℝ) + α)) (hq : r < q)
    (hM : 0 < M) (hl : 0 < l) (hg : IsGroundState ⟨N,α,p,q⟩ u)
    (w : Space N → ℝ) (hw : ∀ x, w x = u (l • x)/M) :
    M^(2-q)/(q-r) = ((N:ℝ)+α)/(q*((N:ℝ)*(p-1)-α)) *
      (localLq q w / localLq 2 w) := by
  have hNα := add_pos hn ha
  have hpos : 0 < (N:ℝ)*(p-1)-α := by nlinarith
  have hr2 : 2 < r := by
    rw [hr, lt_div_iff₀ hNα]
    linarith
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hu : 0 < massL2 u := hg.isSolution.1.massL2_pos hg.isSolution.2.2.1
  have hu2 : localLq 2 u = massL2 u := by
    simp only [localLq, absPow, Real.rpow_two, massL2]
  have hden : (N:ℝ)+α-2*N*p/q = ((N:ℝ)+α)*(q-r)/q := by
    rw [hr]
    field_simp
  have hgu : localLq q u =
      ((N:ℝ)*(p-1)-α) / ((N:ℝ)+α-2*N*p/q) * massL2 u :=
    ground_moment_ratio (a := ⟨N,α,p,q⟩) (u := u) hg (lt_trans one_lt_two hp) hq1
  have hpow : M^(2-q) = M^(-q) / M^(-(2:ℝ)) := by
    rw [← Real.rpow_sub hM]
    congr 1
    ring
  rw [funext hw, scaled_moment u q hM hl, scaled_moment u 2 hM hl, hu2, hgu, hden, hpow]
  have hqr : 0 < q-r := sub_pos.mpr hq
  exact moment_cancel hNα hpos hq0 hqr (Real.rpow_pos_of_pos hM _)
    (Real.rpow_pos_of_pos hl _) hu

private theorem log_scale_limit {a d : ℕ → ℝ} {C : ℝ}
    (hc : 0 < C) (ha : ∀ i, 0 < a i) (hd : ∀ i, 0 < d i)
    (hL : Tendsto (fun i => Real.log (1/a i)) atTop atTop)
    (hX : Tendsto (fun i => a i * Real.log (1/a i) / d i) atTop (𝓝 C)) :
    Tendsto (fun i => a i / (C*d i/|Real.log (d i)|)) atTop (𝓝 1) := by
  let L (i : ℕ) := Real.log (1/a i)
  let X (i : ℕ) := a i * L i / d i
  have hl : Tendsto (fun i => Real.log (L i) / L i) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hL
  have hx : Tendsto (fun i => Real.log (X i) / L i) atTop (𝓝 0) :=
    (hX.log hc.ne').div_atTop hL
  have hr : Tendsto (fun i => Real.log (d i) / L i) atTop (𝓝 (-1)) := by
    have H := ((hl.sub hx).sub_const 1)
    rw [sub_zero,zero_sub] at H
    refine H.congr' ?_
    filter_upwards [hL.eventually_gt_atTop 0] with i hi
    have hli : 0 < L i := hi
    have hlog : Real.log (a i) = - L i := by
      dsimp only [L]
      rw [one_div, Real.log_inv, neg_neg]
    change Real.log (L i) / L i - Real.log (X i) / L i - 1 = _
    rw [show X i = a i * L i / d i from rfl,
      Real.log_div (mul_pos (ha i) hli).ne' (hd i).ne',
      Real.log_mul (ha i).ne' hli.ne', hlog]
    field_simp
    ring
  have H := (hX.div_const C).mul hr.abs
  rw [div_self hc.ne', abs_neg, abs_one, one_mul] at H
  refine H.congr' ?_
  filter_upwards [hL.eventually_gt_atTop 0] with i hi
  have hli : 0 < L i := hi
  change (a i * L i / d i / C) * |Real.log (d i) / L i| = _
  rw [abs_div, abs_of_pos hli, div_div_eq_mul_div (a i) (C*d i)]
  have hi0 := hd i
  field_simp

theorem log_inverse {M q : ℕ → ℝ} {C : ℝ}
    (hc : 0 < C) (hm : ∀ j, 0 < M j) (hM : Tendsto M atTop atTop)
    (hq : Tendsto q atTop (𝓝 4)) (h4 : ∀ j, 4 < q j)
    (hd : Tendsto (fun j => (q j-4)*Real.log (M j)) atTop (𝓝 0))
    (hfirst : Tendsto (fun j => M j^(2-q j)*Real.log (1/M j^(2-q j))/(q j-4))
      atTop (𝓝 C)) :
    Tendsto (fun j => M j^(2-q j) / (C*(q j-4)/|Real.log (q j-4)|)) atTop (𝓝 1) ∧
    Tendsto (fun j => (M j)^2 / (|Real.log (q j-4)|/(C*(q j-4)))) atTop (𝓝 1) := by
  have hL : Tendsto (fun j => Real.log (1/M j^(2-q j))) atTop atTop := by
    have hl := Tendsto.pos_mul_atTop (by norm_num : (0:ℝ) < 4-2)
      (hq.sub_const 2) (Real.tendsto_log_atTop.comp hM)
    refine hl.congr' (Eventually.of_forall fun j => ?_)
    dsimp only [Function.comp_apply]
    rw [one_div, Real.log_inv, Real.log_rpow (hm j)]
    ring
  have hμ (j : ℕ) : 0 < M j^(2-q j) := Real.rpow_pos_of_pos (hm j) _
  have hsecond := log_scale_limit (a := fun j => M j^(2-q j)) (d := fun j => q j-4)
    hc hμ (fun j => sub_pos.mpr (h4 j)) hL hfirst
  refine ⟨hsecond,?_⟩
  have hprod : Tendsto (fun j => (M j)^2 * M j^(2-q j)) atTop (𝓝 1) := by
    have hexp := hd.neg.rexp
    rw [neg_zero,Real.exp_zero] at hexp
    refine hexp.congr' (Eventually.of_forall fun j => ?_)
    dsimp only
    rw [← Real.rpow_two, ← Real.rpow_add (hm j), Real.rpow_def_of_pos (hm j)]
    congr 1
    ring
  have H := hprod.div hsecond one_ne_zero
  rw [div_one] at H
  refine H.congr' (Eventually.of_forall fun j => ?_)
  dsimp only [Pi.div_apply]
  rw [div_div_eq_mul_div, div_div_eq_mul_div ((M j)^2), mul_right_comm,
    mul_div_cancel_right₀ _ (hμ j).ne', ←mul_div_assoc]

private theorem radius_scale {n α p c : ℝ} {M R q : ℕ → ℝ}
    (hn : 0 < n) (ha : 0 < α) (hp : p = 2*(n+α)/n) (_hc : 0 < c)
    (hm : ∀ j, 0 < M j)
    (hd : Tendsto (fun j => (q j-4)*Real.log (M j)) atTop (𝓝 0))
    (hs : Tendsto (fun j => R j*M j^(p/(n+α))) atTop (𝓝 c)) :
    Tendsto (fun j => R j/M j^((q j-2*p)/α)/M j^(2/n)) atTop (𝓝 c) := by
  have he := (hd.const_mul (-1/α)).rexp
  rw [mul_zero, Real.exp_zero] at he
  have ht := hs.mul he
  rw [mul_one] at ht
  apply ht.congr'
  refine Eventually.of_forall fun j => ?_
  have h (y : ℝ) : p/(n+α) + (-1/α)*(y-4) = -((y-2*p)/α) + -(2/n) := by
    rw [hp]
    field_simp
    ring
  change R j*M j^(p/(n+α))*Real.exp (-1/α*((q j-4)*Real.log (M j))) = _
  rw [show -1/α*((q j-4)*Real.log (M j)) = Real.log (M j)*((-1/α)*(q j-4)) by ring,
    ← Real.rpow_def_of_pos (hm j), mul_assoc, ← Real.rpow_add (hm j), h,
    Real.rpow_add (hm j), Real.rpow_neg (hm j).le, Real.rpow_neg (hm j).le]
  simp only [div_eq_mul_inv, mul_assoc]

private theorem uniform_jump {p : ℝ} {q : ℕ → ℝ}
    (hp : 2 < p) (h4 : p < 4) (hq : Tendsto q atTop (𝓝 4)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ j in atTop, L ≤ BoundaryScalar.jumpValue p (q j) := by
  have hp' : 0 < p-2 := by linarith
  have hr' : 0 < 4-p := by linarith
  have hL : Tendsto (fun j => BoundaryScalar.jumpValue p (q j)) atTop
      (𝓝 (BoundaryScalar.jumpValue p 4)) := by
    unfold BoundaryScalar.jumpValue
    apply Tendsto.rpow
    · exact (hq.mul_const (p-2)).div ((hq.sub_const p).const_mul 2) (by positivity)
    · exact tendsto_const_nhds.div (hq.sub_const 2) (by norm_num)
    · exact .inl (by positivity)
  have hpos : 0 < BoundaryScalar.jumpValue p 4 := by
    unfold BoundaryScalar.jumpValue
    positivity
  obtain ⟨L,hL0,hL1⟩ := exists_between hpos
  exact ⟨L,hL0,hL.eventually (le_mem_nhds hL1)⟩

end TF022E
end

open TF022E

set_option maxHeartbeats 3000000 in
theorem Conjectures.Tfc.Tf022Part05 : (by
    classical
    exact
    let target := fun (N : ℕ) (α p q : ℝ) =>
      let X := EuclideanSpace ℝ (Fin N);
      let K : X → ℝ := fun z => if z = 0 then 0 else
        Real.Gamma (((N : ℝ) - α) / 2) /
          (Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ)^α * Real.Gamma (α/2)) * ‖z‖^(α - (N : ℝ));
      let potential : (X → ℝ) → X → ℝ := fun u x =>
        ∫ y : X, K (x-y) * |u y|^p;
      let D : (X → ℝ) → ℝ := fun u => ∫ x : X, potential u x * |u x|^p;
      let C : (X → ℝ) → ℝ := fun u =>
        (∫ x : X, |u x|^(2 : ℕ))/2 + (∫ x : X, |u x|^q)/q;
      let E : (X → ℝ) → ℝ := fun u => C u - D u / (2*p);
      let P : (X → ℝ) → ℝ := fun u => (N : ℝ)*C u - ((N : ℝ)+α)*D u/(2*p);
      let admissible : (X → ℝ) → Prop := fun u =>
        MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ MeasureTheory.MemLp u (ENNReal.ofReal q) MeasureTheory.volume ∧
          ¬ (u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ P u = 0;
      let ground : (X → ℝ) → Prop := fun u =>
        admissible u ∧ (∀ᵐ x ∂MeasureTheory.volume, 0 ≤ u x) ∧
        (∀ᵐ x ∂MeasureTheory.volume, u x + (u x)^(q-1) = potential u x * (u x)^(p-1)) ∧
        (∀ w, admissible w → E u ≤ E w);
      ground;
    ∀ (N : ℕ) (α p : ℝ), 1 ≤ N → 0 < α → α < min 2 (N : ℝ) → 2 < p → p = 2*((N : ℝ)+α)/(N : ℝ) → let X := EuclideanSpace ℝ (Fin N);
    let r := (2 * (N : ℝ) * p / ((N : ℝ) + α));
    let m := (N : ℝ)-α;
    let t := 2*(N : ℝ)/((N : ℝ)+α);
    let c := Real.Gamma (m/2)/(Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2));
    let c₀ := Real.Gamma (m/2)/((2 : ℝ)^α*Real.Gamma (((N : ℝ)+α)/2));
    let a₀ := c₀^(-1/α);
    let w₀ : X → ℝ := fun x => (1+‖x‖^2/a₀^2)^(-((N : ℝ)+α)/(2*p));
    let v₀ : X → ℝ := fun x => (1+‖x‖^2/a₀^2)^(-m/2);
    let ker : X → ℝ := fun z => if z=0 then 0 else c*‖z‖^(-m);
    let L := (r*(p-2)/(2*(r-p)))^(1/(r-2));
    let Vb := L^(2-p)+L^(r-p);
    let CR := a₀*Vb^(-1/m);
    let tend := fun (v : ℕ → ℝ) (b : ℝ) => Filter.Tendsto v Filter.atTop (nhds b);
    let strong := fun (k : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) =>
      Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun x => v j x - b x) (ENNReal.ofReal k) MeasureTheory.volume) Filter.atTop (nhds 0);
    ∀ (q : ℕ → ℝ) (u : ℕ → X → ℝ), Antitone q → (∀ j, r < q j) → tend q r →
    (∀ j, target N α p (q j) (u j)) →
    let M := fun j => essSup (u j) MeasureTheory.volume;
    let μ := fun j => (M j)^(2-q j);
    let ℓ := fun j => (M j)^((q j-2*p)/α);
    let δ := fun j => q j-r;
    let C := (N : ℝ)*Real.Gamma ((N : ℝ)/2)^2/(8*Real.Gamma (N : ℝ));
    tend (fun j => μ j * Real.log (1/μ j) / δ j) C ∧
    tend (fun j => μ j / (C*δ j/|Real.log (δ j)|)) 1 ∧
    tend (fun j => (M j)^2 / (|Real.log (δ j)|/(C*δ j))) 1) := by
  classical
  intro target N α p hn ha han hp hpcrit X r m t c c₀ a₀ w₀ v₀ ker L Vb CR tend strong q u _ hqr hq hg M μ l δ Cfinal
  have hq' : Tendsto q atTop (𝓝 r) := hq
  have hg' (j) : frozenGround N α p (q j) (u j) := hg j
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have haN := han.trans_le (min_le_right _ _)
  have hratio := (div_lt_one hn').mpr haN
  have hgs j := from_frozen_one hn ha han (by linarith : 1+α/N<p) (hqr j) (hg' j)
  choose z v R hW using fun j => exists_centeredWitness (hgs j) hp
  obtain ⟨hv,hMt,hlt,hμ,hR,_⟩ := fixed_profile_compact hn ha han hp hq' hqr hg' z v R hW
  let w := fun (j : ℕ) (x : X) => v j (l j • x) / M j
  let ρ := fun (j : ℕ) (x : X) => (w j x)^p
  let V := fun (j : ℕ) (x : X) => ∫ y : X, ker (x-y) * ρ j y
  have hnw j x : 0≤w j x := by
    have hvp : 0≤v j (l j • x) := by
      by_cases h : ‖l j • x‖ < R j
      · exact ((hv j).2.2.2.2.1 _ h).le
      · rw [(hv j).2.2.2.2.2 _ (le_of_not_gt h)]
    exact div_nonneg hvp (peak_ae_bound (hgs j)).2.le
  have hker : ker=rieszKernel N α := by
    funext x
    dsimp [ker,m,c,rieszKernel,rieszKernelWithOrigin,rieszConstant]
    rw [neg_sub]
  have hpot (j) : V j=densityPotential N α (absPow p (w j)) := by
    funext x
    change (∫ y, ker (x-y)*(w j y)^p) = ∫ y, rieszKernel N α (x-y)*|w j y|^p
    rw [hker]
    simp only [abs_of_nonneg (hnw j _)] ; rfl
  have extract (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) :
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        TendstoLocallyUniformly (fun n => w (σ (φ n))) w₀ atTop ∧
        TendstoLocallyUniformly (fun n => V (σ (φ n))) v₀ atTop ∧
        Tendsto (fun n => eLpNorm (fun x => (w (σ (φ n)) x)^p-(w₀ x)^p) (ENNReal.ofReal t) volume) atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun x => w (σ (φ n)) x-w₀ x) (ENNReal.ofReal r) volume) atTop (𝓝 0) := by
    obtain ⟨φ,hφ,hw,hV,hρ,hstrong⟩ := fixed_explicit_subsequence hn ha han hp (hq'.comp hσ)
      (fun n => hqr (σ n)) (fun n => hg' (σ n)) (z ∘ σ) (v ∘ σ) (R ∘ σ) (fun n => hW (σ n))
    exact ⟨φ,hφ,hw,by simp only [hpot]; exact hV,hρ,hstrong⟩
  have hwloc : TendstoLocallyUniformly w w₀ atTop := by
    apply locallyUniform_of_subsequences
    intro σ hσ
    obtain ⟨φ,_,hw,_⟩ := extract σ hσ.tendsto_atTop
    exact ⟨φ,hw⟩
  have hvloc : TendstoLocallyUniformly V v₀ atTop := by
    apply locallyUniform_of_subsequences
    intro σ hσ
    obtain ⟨φ,_,_,hV,_⟩ := extract σ hσ.tendsto_atTop
    exact ⟨φ,hV⟩
  have hwstrong : Tendsto (fun j => eLpNorm (fun x => w j x-w₀ x)
      (ENNReal.ofReal r) volume) atTop (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro σ hσ
    obtain ⟨φ,_,_,_,_,hw⟩ := extract σ hσ
    exact ⟨φ,hw⟩
  have hlog : Tendsto (fun j => (q j-r)*Real.log (M j)) atTop (𝓝 0) :=
    frozen_log_limit hn ha han hp hq' hqr hg'
  have hM (j) : 0 < M j := (peak_ae_bound (hgs j)).2
  have hl (j) : 0 < l j := Real.rpow_pos_of_pos (hM j) _
  have hp0 : 0 < p := by linarith
  have hVmono (j) (x y : X) (h : ‖x‖ ≤ ‖y‖) : v j y ≤ v j x := by
    obtain ⟨f,hf,he⟩ := (hv j).2.1
    rw [he,he]
    exact hf (norm_nonneg _) (norm_nonneg _) h
  have hmono (j) (x y : X) (h : ‖x‖ ≤ ‖y‖) : w j y ≤ w j x := by
    apply div_le_div_of_nonneg_right _ (hM j).le
    apply hVmono
    rw [norm_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
  have hcap j x : 0 ≤ w j x ∧ w j x ≤ 1 := by
    refine ⟨hnw j x,(div_le_one (hM j)).mpr ?_⟩
    exact (hVmono j 0 (l j • x) (by simp)).trans_eq (hv j).2.2.1
  have hs (j) : ∃ B : ℝ, ∀ x : X, B ≤ ‖x‖ → w j x = 0 := by
    refine ⟨R j/l j,fun x hx => ?_⟩
    have hy : R j ≤ ‖l j • x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hl j),mul_comm]
      exact (div_le_iff₀ (hl j)).mp hx
    exact div_eq_zero_iff.mpr (Or.inl ((hv j).2.2.2.2.2 _ hy))
  have hgV j : IsGroundState ⟨N,α,p,q j⟩ (v j) := (hW j).2.2.2.2.2.2.1
  have hpm (j) : V j = potential ⟨N,α,p,q j⟩ (w j) := hpot j
  have hconv j x : V j x = ∫ y, rieszKernel N α (x-y)*(w j y)^p ∂lebesgue N := by
    rw [hpm]
    change (∫ y, rieszKernel N α (x-y)*|w j y|^p ∂lebesgue N) = _
    simp only [abs_of_nonneg (hnw j _)]
  have he j : ∀ᵐ x ∂lebesgue N,
      M j^(2-q j)*w j x+(w j x)^(q j-1)=V j x*(w j x)^(p-1) := by
    rw [hpm]
    exact peak_scale_equation (hgV j) (hM j)
  have hmeas (j) : AEStronglyMeasurable (ρ j) volume := by
    have hsm := Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) (hl j).ne'
    exact ((((hgV j).isSolution.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      hsm).aemeasurable.div_const (M j)).pow_const p).aestronglyMeasurable
  have hρnn j x : 0 ≤ ρ j x := Real.rpow_nonneg (hnw j x) _
  obtain ⟨β,C,hβ,hC,hdom⟩ := profile_envelope hn ha haN hp (r:=r) rfl hq' hqr hM
    hlog hcap hmono hs hwstrong hconv he
  have hm : 0 < m := sub_pos.mpr haN
  have hmN : m < (N:ℝ) := sub_lt_self _ ha
  have hc : 0 < c := by
    unfold c
    exact div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))
  have hA : 0 < a₀ := by
    apply Real.rpow_pos_of_pos
    exact div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))
  have hfar : ∀ e : ℝ, 0 < e → ∃ T : ℝ, 0 < T ∧ ∀ᶠ j in atTop,
      ∀ x : X, T ≤ ‖x‖ → |‖x‖^m*V j x - c*(∫ y : X, ρ j y)| < e := by
    intro e he'
    obtain ⟨T,hT,hf⟩ := far_uniform hn hm hmN hβ hC.le c e he'
    exact ⟨T,hT,hdom.mono fun j hj => hf (ρ j) (hmeas j) (hρnn j) hj⟩
  let : NeZero N := ⟨by omega⟩
  obtain ⟨htrace,hglobal⟩ := weighted_and_trace hm hA hvloc
    ⟨fun j => c*(∫ y : X, ρ j y),hfar⟩
  have hedge (j) (x : X) (hx : ‖x‖=R j/l j) : V j x = M j^(p-q j)*edgeValue p (q j) := by
    have hb := (hW j).2.2.2.2.2.2.2.2.1 (l j • x) (by
      rw [norm_smul,hx,Real.norm_eq_abs,abs_of_pos (hl j),mul_div_cancel₀ _ (hl j).ne'])
    rw [hpm]
    exact (peak_scale_field ⟨N,α,p,q j⟩ (v j) (hM j) ha x).trans
      (congrArg (fun s => M j^(p-q j)*s) hb)
  obtain ⟨hscale,hzero⟩ := boundary_radius_limit ha haN hp (r:=r) rfl hA hq' hMt
    (fun j => (hv j).2.2.2.1) hlog (htrace _ _ hR hedge)
  have hp4 : p < 4 := by rw [hpcrit,div_lt_iff₀ hn']; linarith
  have hr4 : r = 4 := by
    dsimp [r]
    rw [hpcrit]
    field_simp
    ring
  have hq4 : Tendsto q atTop (𝓝 4) := hr4 ▸ hq'
  have h4 (j) : 4 < q j := hr4 ▸ hqr j
  have hd : Tendsto (fun j => (q j-4)*Real.log (M j)) atTop (𝓝 0) := hr4 ▸ hlog
  let T (j : ℕ) := R j / l j
  have hT j : 0 < T j := div_pos (hv j).2.2.2.1 (hl j)
  have hCR : 0 < a₀*edgeValue p r^(-1/((N:ℝ)-α)) :=
    mul_pos hA (Real.rpow_pos_of_pos (edgeValue_pos hp (hp4.trans_eq hr4.symm)) _)
  have ht := radius_scale hn' ha hpcrit hCR hM hd hscale
  have hwm (j) : AEStronglyMeasurable (w j) volume := by
    have hsm := Measure.quasiMeasurePreserving_smul (volume : Measure (Space N)) (hl j).ne'
    exact (((hgV j).isSolution.1.1.aestronglyMeasurable.comp_quasiMeasurePreserving
      hsm).aemeasurable.div_const (M j)).aestronglyMeasurable
  have hzeroT (j) (x : X) (hx : T j ≤ ‖x‖) : w j x = 0 := by
    have hy : R j ≤ ‖l j • x‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hl j),mul_comm]
      exact (div_le_iff₀ (hl j)).mp hx
    exact div_eq_zero_iff.mpr (Or.inl ((hv j).2.2.2.2.2 _ hy))
  have hfloor : ∃ d : ℝ, 0 < d ∧ ∀ᶠ j in atTop, ∀ x : Space N, ‖x‖ < T j → d ≤ M j*w j x := by
    obtain ⟨d,hd0,hdj⟩ := uniform_jump hp hp4 hq4
    refine ⟨d,hd0,?_⟩
    filter_upwards [hdj] with j hj
    intro x hx
    have hy : ‖l j • x‖ < R j := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (hl j),mul_comm]
      exact (lt_div_iff₀ (hl j)).mp hx
    change d ≤ M j * (v j (l j • x) / M j)
    rw [mul_div_cancel₀ _ (hM j).ne']
    exact hj.trans ((hW j).2.2.2.2.2.2.2.2.2 _ hy)
  -- The two moment limits use the same centered witnesses and the same dilation.
  have hB := critical_mass hn ha haN hp hpcrit hA hM hMt hq4 h4 hd hT
    ⟨_,hCR,ht⟩ hwm hcap hzeroT hfloor he hglobal
  have hlim (x : X) : Tendsto (fun j => w j x) atTop (𝓝 (w₀ x)) :=
    (tendstoLocallyUniformlyOn_univ.mpr hwloc).tendsto_at (Set.mem_univ x)
  have hD := critical_high hn ha haN hp hpcrit hA hq4 h4 hβ hC hwm hcap hlim
    (fun _ => rfl) hdom
  have hfirst := first_coefficient (B:=fun j => localLq 2 (w j))
    (D:=fun j => localLq (q j) (w j)) hn' ha hpcrit hA hM hMt hq4 h4 hB hD
    (fun j => scaled_ratio hn' ha haN hp hr4.symm (h4 j) (hM j) (hl j) (hgV j)
      (w j) (fun _ => rfl))
  have hcpos : 0 < Cfinal := by
    have hg1 := Real.Gamma_pos_of_pos (by positivity : 0 < (N:ℝ)/2)
    have hg2 := Real.Gamma_pos_of_pos hn'
    dsimp [Cfinal]
    positivity
  have hrest := log_inverse hcpos hM hMt hq4 h4 hd hfirst
  dsimp only [tend,μ,δ]
  rw [hr4]
  exact ⟨hfirst,hrest⟩
