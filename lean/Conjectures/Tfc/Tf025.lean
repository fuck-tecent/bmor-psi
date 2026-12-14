import Conjectures.Tfc.Tf025.NewtonBridge

/-!
# Newtonian hard cap

Write m = N - 2 and K = p/(2-p). On each exterior ray the two coordinates
of a difference w are x^m w + x^(m+1) w'/m and x^(m+1) w'/m. A weighted
sum of their squares propagates equality of the tails back to contact.
For two fields we first match their mass coefficients by scaling, then
strict flux forces the scales to coincide. For the linearized equation we
compare with the infinitesimal scaling mode. Finally, uniqueness identifies
all subsequential limits of the same centered sequence.

The Newton formulas use the TF-007 and TF-039 sources in Goldbach Proofs.
The compactness part uses the TF-024 proof at the admissible exponent α = 2.
-/


noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace T25

def field (N : ℕ) (p : ℝ) (V : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  let X := EuclideanSpace ℝ (Fin N)
  let α : ℝ := 2
  let k := fun z : X => if z=0 then 0 else Real.Gamma (((N : ℝ)-α)/2) /
    (Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2)) * ‖z‖^(α-(N : ℝ))
  let K := p/(2-p)
  let src := fun x => min ((V x)^K) 1
  Continuous V ∧ (∀ x y : X, ‖x‖=‖y‖ → V x=V y) ∧ (∀ x, 0 ≤ V x) ∧
    (∃ b : ℝ, ∀ x, V x ≤ b) ∧ (∃ x, V x≠0) ∧ Integrable src volume ∧
    ∀ x, V x=∫ y : X, k (x-y)*src y

end T25
end

open Set Filter
open scoped Topology
noncomputable section
namespace T25

/-- Exterior potential, derivative, contact radius, and coefficient at infinity. -/
structure Exterior (m K R b : ℝ) (u d : ℝ → ℝ) : Prop where
  radius : 0 < R
  mass : 0 < b
  cu : ContinuousAt u R
  cd : ContinuousAt d R
  value : u R = 1
  flux : d R = -R/(m+2)
  neg : ∀ r > R, d r < 0
  ode : ∀ r > R, 0 < u r ∧ HasDerivAt u (d r) r ∧
    HasDerivAt d (-(m+1)/r*d r - (u r)^K) r
  asymp : Tendsto (fun r => r^m*u r) atTop (𝓝 b)
  grad : Tendsto (fun r => r^(m+1)*d r) atTop (𝓝 (-m*b))

namespace Exterior
variable {m K R b : ℝ} {u d : ℝ → ℝ}

theorem cont (h : Exterior m K R b u d) : ContinuousOn u (Ici R) := by
  intro x hx
  rcases eq_or_lt_of_le (mem_Ici.mp hx) with e | e
  · rw [← e]; exact h.cu.continuousWithinAt
  exact (h.ode x e).2.1.continuousAt.continuousWithinAt

theorem strict_flux (h : Exterior m K R b u d) (hm : 0 < m) (hK : 1 < K)
    {r : ℝ} (hr : R < r) : d r + r*(u r)^K/(m+2) < 0 := by
  let F := fun x : ℝ => x^(m+1) * (d x + x*(u x)^K/(m+2))
  have hF : ContinuousOn F (Icc R r) := by
    intro x hx
    have hx' := h.radius.trans_le hx.1
    have hc : ContinuousAt d x := by
      rcases eq_or_lt_of_le hx.1 with e | e
      · rw [← e]; exact h.cd
      exact (h.ode x e).2.2.continuousAt
    have hv : ContinuousAt u x := by
      rcases eq_or_lt_of_le hx.1 with e | e
      · rw [← e]; exact h.cu
      exact (h.ode x e).2.1.continuousAt
    have hp : 0 < u x := by
      rcases eq_or_lt_of_le hx.1 with e | e
      · rw [← e,h.value]; norm_num
      exact (h.ode x e).1
    have hpow := hv.rpow_const (p := K) (Or.inl hp.ne')
    exact (((continuousAt_id.rpow_const (p := m+1) (Or.inl hx'.ne')).mul
      (hc.add ((continuousAt_id.mul hpow).div_const (m+2)))).continuousWithinAt)
  have hD (x : ℝ) (hx : x ∈ Ioo R r) :
      HasDerivAt F (x^(m+1)*x*K*(u x)^(K-1)*d x/(m+2)) x := by
    have hx' := h.radius.trans hx.1
    obtain ⟨hu,du,dd⟩ := h.ode x hx.1
    have df := ((hasDerivAt_id' x).rpow_const (p := m+1) (Or.inl hx'.ne')).mul
      (dd.add (((hasDerivAt_id' x).mul (du.rpow_const (p := K) (Or.inl hu.ne'))).div_const (m+2)))
    refine df.congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [show m+1-1=m by ring,Real.rpow_add_one hx'.ne']
    field_simp
    ring
  have hdiff : DifferentiableOn ℝ F (Ioo R r) :=
    fun x hx => (hD x hx).differentiableAt.differentiableWithinAt
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope F hr hF hdiff
  rw [(hD x hx).deriv] at he
  have hx' := h.radius.trans hx.1
  have hu := (h.ode x hx.1).1
  have hlt : (F r-F R)/(r-R) < 0 := by
    rw [← he]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (h.neg _ hx.1))
      (by positivity)
  have hz : F R = 0 := by
    unfold F
    rw [h.flux,h.value,Real.one_rpow]
    ring
  rw [hz,sub_zero] at hlt
  have hp := h.radius.trans hr
  have hneg : F r < 0 := by
    by_contra! hf
    exact (not_lt_of_ge (div_nonneg hf (sub_nonneg.mpr hr.le))) hlt
  exact neg_of_mul_neg_right (show r^(m+1) * (d r + r*(u r)^K/(m+2)) < 0 from hneg)
    (by positivity)

end Exterior
end T25
end

noncomputable section
open Set Filter
open scoped Topology
namespace T25


private def tB (m : ℝ) (d : ℝ → ℝ) (x : ℝ) := x^(m+1) * d x / m
private def tA (m : ℝ) (w d : ℝ → ℝ) (x : ℝ) := x^m * w x + tB m d x
private def tE (m C x : ℝ) := Real.exp (-C / (m * x^2))
private def tQ (m C : ℝ) (w d : ℝ → ℝ) (x : ℝ) :=
  tE m C x * (tA m w d x ^ 2 + tB m d x ^ 2)

private theorem der_B {m r a : ℝ} (hm : 0 < m) (hr : 0 < r) {w d : ℝ → ℝ}
    (hd : HasDerivAt d (-(m+1)/r*d r-a*w r) r) :
    HasDerivAt (tB m d) (-r*a/m*(tA m w d r-tB m d r)) r := by
  have hpow := Real.hasDerivAt_rpow_const (p:=m+1) (Or.inl hr.ne')
  convert ((hpow.fun_mul hd).div_const m) using 1 <;> try rfl
  unfold tA
  simp only [add_sub_cancel_right,Real.rpow_add_one hr.ne']
  field_simp
  ring

private theorem der_A {m r a : ℝ} (hm : 0 < m) (hr : 0 < r) {w d : ℝ → ℝ}
    (hw : HasDerivAt w (d r) r) (hd : HasDerivAt d (-(m+1)/r*d r-a*w r) r) :
    HasDerivAt (tA m w d)
      (m/r*tA m w d r + -r*a/m*(tA m w d r-tB m d r)) r := by
  have hpow := Real.hasDerivAt_rpow_const (p:=m) (Or.inl hr.ne')
  convert (hpow.fun_mul hw).fun_add (der_B hm hr hd) using 1 <;> try rfl
  unfold tA tB
  rw [Real.rpow_add_one hr.ne',Real.rpow_sub_one hr.ne']
  field_simp

private theorem der_E {m C r : ℝ} (hm : 0 < m) (hr : 0 < r) :
    HasDerivAt (tE m C) (tE m C r * (2*C/(m*r^3))) r := by
  have he := ((hasDerivAt_const r (-C)).div (((hasDerivAt_id' r).pow 2).const_mul m)
    (by positivity : m*r^2 ≠ 0)).exp
  convert he using 1 <;> try rfl
  unfold tE
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, Pi.pow_apply, Pi.div_apply]
  field_simp
  ring

set_option maxHeartbeats 800000 in
private theorem der_Q {m C r a : ℝ} (hm : 0 < m) (hr : 0 < r)
    (ha : 0 ≤ a) (hC : r^4*a ≤ C) {w d : ℝ → ℝ}
    (hw : HasDerivAt w (d r) r) (hd : HasDerivAt d (-(m+1)/r*d r-a*w r) r) :
    ∃ q : ℝ, HasDerivAt (tQ m C w d) q r ∧ 0 ≤ q := by
  let A := tA m w d r
  let B := tB m d r
  refine ⟨tE m C r * (2*(C-r^4*a)/(m*r^3)*A^2 + 2*C/(m*r^3)*B^2 +
    2*m/r*A^2 + 2*r*a/m*B^2), ?_, ?_⟩
  · have h := (der_E (C:=C) hm hr).fun_mul
      (((der_A hm hr hw hd).fun_pow 2).fun_add ((der_B hm hr hd).fun_pow 2))
    convert h using 1 <;> try rfl
    unfold A B
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  · have hc : 0 ≤ C := (by positivity : 0 ≤ r^4*a).trans hC
    have hc' := sub_nonneg.mpr hC
    have hx : 0 < tE m C r := Real.exp_pos _
    positivity

/-- Terminal-value uniqueness on a half-line. The potential may be
discontinuous. Its sign and quartic decay suffice. -/
theorem tail_zero {m R C : ℝ} (hm : 0 < m) (hR : 0 < R) {w d : ℝ → ℝ}
    (hw : ContinuousAt w R) (hd : ContinuousAt d R)
    (hode : ∀ r > R, HasDerivAt w (d r) r ∧
      ∃ a : ℝ, 0 ≤ a ∧ r^4*a ≤ C ∧ HasDerivAt d (-(m+1)/r*d r-a*w r) r)
    (ht : Tendsto (fun r => r^m*w r) atTop (𝓝 0))
    (hf : Tendsto (fun r => r^(m+1)*d r) atTop (𝓝 0)) :
    ∀ r ≥ R, w r=0 ∧ d r=0 := by
  have hdq (r) (hr : r ∈ interior (Ici R)) :
      ∃ q : ℝ, HasDerivAt (tQ m C w d) q r ∧ 0 ≤ q := by
    rw [interior_Ici, mem_Ioi] at hr
    obtain ⟨h, a,ha,hc,h'⟩ := hode _ hr
    exact der_Q hm (hR.trans hr) ha hc h h'
  have hcq : ContinuousOn (tQ m C w d) (Ici R) := by
    intro r hr
    apply ContinuousAt.continuousWithinAt
    rcases (mem_Ici.mp hr).eq_or_lt with hr|hr
    · subst r
      have hB : ContinuousAt (tB m d) R :=
        (((continuousAt_id.rpow_const (Or.inl hR.ne')).mul hd).div_const m)
      have hA : ContinuousAt (tA m w d) R :=
        ((continuousAt_id.rpow_const (Or.inl hR.ne')).mul hw).add hB
      exact (der_E hm hR).continuousAt.mul ((hA.pow 2).add (hB.pow 2))
    · obtain ⟨_,h,_⟩ := hdq r (by rw [interior_Ici]; exact hr)
      exact h.continuousAt
  have hmono : MonotoneOn (tQ m C w d) (Ici R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hcq
    · intro r hr
      obtain ⟨q,h,_⟩ := hdq r hr
      exact h.differentiableAt.differentiableWithinAt
    · intro r hr
      obtain ⟨q,h,hq⟩ := hdq r hr
      rwa [h.deriv]
  have hb : Tendsto (tB m d) atTop (𝓝 0) := by
    unfold tB
    simpa only [zero_div] using hf.div_const m
  have ha : Tendsto (tA m w d) atTop (𝓝 0) := by
    unfold tA
    simpa only [zero_add] using ht.add hb
  obtain ⟨_,_,ha₀,hC,_⟩ := hode (R+1) (by linarith)
  have hc : 0 ≤ C := le_trans (by positivity) hC
  intro r hr
  have hr' := hR.trans_le hr
  have hq : tQ m C w d r ≤ 0 := by
    have hsum : Tendsto (fun t => tA m w d t ^ 2 + tB m d t ^ 2) atTop (𝓝 0) := by
      simpa using (ha.pow 2).add (hb.pow 2)
    refine ge_of_tendsto hsum ?_
    filter_upwards [eventually_ge_atTop r] with t htr
    refine (hmono hr (hr.trans htr) htr).trans ?_
    have he : tE m C t ≤ 1 := Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (by positivity))
    exact mul_le_of_le_one_left (by positivity) he
  unfold tQ at hq
  have hq₀ := nonpos_of_mul_nonpos_right hq (show 0 < tE m C r from Real.exp_pos _)
  have hB : tB m d r = 0 := by nlinarith [sq_nonneg (tA m w d r)]
  have hA : tA m w d r = 0 := by nlinarith [sq_nonneg (tB m d r)]
  rw [tA,hB,add_zero] at hA
  rw [tB, div_eq_zero_iff] at hB
  exact ⟨(mul_eq_zero.mp hA).resolve_left (by positivity),
    (mul_eq_zero.mp (hB.resolve_right hm.ne')).resolve_left (by positivity)⟩

private theorem weighted_power_bound {m R K b : ℝ} (hR : 0 < R) (hK : 1 < K)
    (hKm : 4 < m * (K-1)) {V : ℝ → ℝ} (hV : ContinuousOn V (Ici R))
    (hpos : ∀ r > R, 0 < V r) (ht : Tendsto (fun r => r^m * V r) atTop (𝓝 b)) :
    ∃ C : ℝ, ∀ r > R, r^4 * (K * (V r)^(K-1)) ≤ C := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (lt_add_one b)))
  have hF : ContinuousOn (fun r => r^m * V r) (Icc R T) :=
    ((show ContinuousOn (fun r : ℝ => r) (Icc R T) from continuousOn_id).rpow_const (fun r hr => Or.inl (hR.trans_le hr.1).ne')).mul
      (hV.mono Icc_subset_Ici_self)
  obtain ⟨L,hL⟩ := isCompact_Icc.bddAbove_image hF
  let B := max L (b+1)
  have hB (r) (hr : R < r) : r^m * V r ≤ B := by
    rcases le_total r T with hrT | hrT
    · exact (hL (mem_image_of_mem _ (show r ∈ Icc R T from ⟨hr.le,hrT⟩))).trans
        (le_max_left _ _)
    · exact (hT r hrT).le.trans (le_max_right _ _)
  refine ⟨K * R^(4-m*(K-1)) * B^(K-1), ?_⟩
  intro r hr
  have hr' := hR.trans hr
  have hv := hpos r hr
  have hk : 0 < K := zero_lt_one.trans hK
  calc
    r^4 * (K * (V r)^(K-1)) = K * r^(4-m*(K-1)) * (r^m * V r)^(K-1) := by
      rw [Real.mul_rpow (by positivity) hv.le, ← Real.rpow_mul hr'.le]
      rw [mul_assoc K, ← mul_assoc (r^(4-m*(K-1))), ← Real.rpow_add hr',
        sub_add_cancel, show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hR hr.le (sub_nonpos.mpr hKm.le)) hk.le)
      (Real.rpow_le_rpow (by positivity) (hB r hr) (sub_nonneg.mpr hK.le))
      (by positivity) (by positivity)

private theorem power_slope_small {K u v : ℝ} (hK : 1 < K)
    (hu : 0 < u) (h : u ≤ v) :
    ∃ a : ℝ, 0 ≤ a ∧ a ≤ K*v^(K-1) ∧ u^K - v^K = a*(u-v) := by
  have hK' := zero_lt_one.trans hK
  have hv := hu.trans_le h
  rcases h.eq_or_lt with h|h
  · subst v; exact ⟨0,le_rfl,by positivity,by ring⟩
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope
    (fun t : ℝ => t^K) (fun t : ℝ => K*t^(K-1)) h
    (continuousOn_id.rpow_const (fun _ _ => Or.inr hK'.le))
    (fun t ht => Real.hasDerivAt_rpow_const (Or.inr hK.le))
  have ht := hu.trans hx.1
  refine ⟨K*x^(K-1),by positivity,mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow ht.le hx.2.le (sub_nonneg.mpr hK.le)) hK'.le,?_⟩
  have he := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp hx'
  linarith

private theorem power_slope {K u v : ℝ} (hK : 1 < K) (hu : 0 < u) (hv : 0 < v) :
    ∃ a : ℝ, 0 ≤ a ∧ (a ≤ K*u^(K-1) ∨ a ≤ K*v^(K-1)) ∧ u^K - v^K = a*(u-v) := by
  rcases le_total u v with h|h
  · obtain ⟨a,ha,hb,he⟩ := power_slope_small hK hu h
    exact ⟨a,ha,Or.inr hb,he⟩
  · obtain ⟨a,ha,hb,he⟩ := power_slope_small hK hv h
    exact ⟨a,ha,Or.inl hb,by linarith⟩

theorem power_tail_eq {m R K b : ℝ} (hm : 0 < m) (hR : 0 < R) (hK : 1 < K)
    (hKm : 4 < m*(K-1)) {u v d e : ℝ → ℝ}
    (hu : ContinuousAt u R) (hv : ContinuousAt v R) (hd : ContinuousAt d R)
    (he : ContinuousAt e R)
    (huo : ∀ r > R, 0 < u r ∧ HasDerivAt u (d r) r ∧
      HasDerivAt d (-(m+1)/r*d r-(u r)^K) r)
    (hvo : ∀ r > R, 0 < v r ∧ HasDerivAt v (e r) r ∧
      HasDerivAt e (-(m+1)/r*e r-(v r)^K) r)
    (htu : Tendsto (fun r => r^m*u r) atTop (𝓝 b))
    (htv : Tendsto (fun r => r^m*v r) atTop (𝓝 b))
    (htd : Tendsto (fun r => r^(m+1)*d r) atTop (𝓝 (-m*b)))
    (hte : Tendsto (fun r => r^(m+1)*e r) atTop (𝓝 (-m*b))) :
    ∀ r ≥ R, u r=v r ∧ d r=e r := by
  have hcu : ContinuousOn u (Ici R) := by
    intro r hr
    rcases (mem_Ici.mp hr).eq_or_lt with h|h
    · subst r; exact hu.continuousWithinAt
    exact (huo r h).2.1.continuousAt.continuousWithinAt
  have hcv : ContinuousOn v (Ici R) := by
    intro r hr
    rcases (mem_Ici.mp hr).eq_or_lt with h|h
    · subst r; exact hv.continuousWithinAt
    exact (hvo r h).2.1.continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := weighted_power_bound hR hK hKm hcu (fun r hr => (huo r hr).1) htu
  obtain ⟨D,hD⟩ := weighted_power_bound hR hK hKm hcv (fun r hr => (hvo r hr).1) htv
  intro r hr
  suffices (u-v) r = 0 ∧ (d-e) r = 0 by
    simpa only [Pi.sub_apply, sub_eq_zero] using this
  refine tail_zero (C:=max C D) hm hR (hu.sub hv) (hd.sub he) ?_ ?_ ?_ r hr
  · intro s hs
    obtain ⟨hu',hw,hg⟩ := huo s hs
    obtain ⟨hv',hx,hy⟩ := hvo s hs
    obtain ⟨a,ha,hb,hf⟩ := power_slope hK hu' hv'
    refine ⟨hw.sub hx,a,ha,?_,?_⟩
    · rcases hb with hb|hb
      · exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ s^4)).trans
          ((hC _ hs).trans (le_max_left _ _))
      · exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ s^4)).trans
          ((hD _ hs).trans (le_max_right _ _))
    · convert hg.sub hy using 1
      simp only [Pi.sub_apply,←hf]
      ring
  · simpa only [Pi.sub_apply,mul_sub,sub_self] using htu.sub htv
  · simpa only [Pi.sub_apply,mul_sub,sub_self] using htd.sub hte

theorem linear_tail_eq {m R K b : ℝ} (hm : 0 < m) (hR : 0 < R) (hK : 1 < K)
    (hKm : 4 < m*(K-1)) {u v d e V : ℝ → ℝ} {L : ℝ}
    (hV : ContinuousOn V (Ici R)) (hpos : ∀ r > R, 0 < V r)
    (htV : Tendsto (fun r => r^m*V r) atTop (𝓝 L))
    (hu : ContinuousAt u R) (hv : ContinuousAt v R) (hd : ContinuousAt d R)
    (he : ContinuousAt e R)
    (huo : ∀ r > R, HasDerivAt u (d r) r ∧
      HasDerivAt d (-(m+1)/r*d r-K*(V r)^(K-1)*u r) r)
    (hvo : ∀ r > R, HasDerivAt v (e r) r ∧
      HasDerivAt e (-(m+1)/r*e r-K*(V r)^(K-1)*v r) r)
    (htu : Tendsto (fun r => r^m*u r) atTop (𝓝 b))
    (htv : Tendsto (fun r => r^m*v r) atTop (𝓝 b))
    (htd : Tendsto (fun r => r^(m+1)*d r) atTop (𝓝 (-m*b)))
    (hte : Tendsto (fun r => r^(m+1)*e r) atTop (𝓝 (-m*b))) :
    ∀ r ≥ R, u r=v r ∧ d r=e r := by
  obtain ⟨C,hC⟩ := weighted_power_bound hR hK hKm hV hpos htV
  intro r hr
  suffices (u-v) r = 0 ∧ (d-e) r = 0 by
    simpa only [Pi.sub_apply, sub_eq_zero] using this
  refine tail_zero (C:=C) hm hR (hu.sub hv) (hd.sub he) ?_ ?_ ?_ r hr
  · intro s hs
    obtain ⟨hw,hg⟩ := huo s hs
    obtain ⟨hx,hy⟩ := hvo s hs
    have hL := hpos s hs
    have hK' := zero_lt_one.trans hK
    refine ⟨hw.sub hx,K*(V s)^(K-1),by positivity,hC s hs,?_⟩
    convert hg.sub hy using 1
    simp only [Pi.sub_apply]
    ring
  · simpa only [Pi.sub_apply,mul_sub,sub_self] using htu.sub htv
  · simpa only [Pi.sub_apply,mul_sub,sub_self] using htd.sub hte
end T25
end

open Filter Set
open scoped Topology
noncomputable section
namespace T25.Exterior

variable {m K R S b c : ℝ} {u d v e : ℝ → ℝ}

private theorem factors (hk : 1 < K) (hkm : 4 < m*(K-1))
    (hb : 0 < b) (hc : 0 < c) :
    ∃ a l : ℝ, 0 < a ∧ 0 < l ∧ a^K = a*l^2 ∧ a/l^m*c=b := by
  let g := 2 / (K-1)
  have hg : g < m := (div_lt_iff₀ (sub_pos.mpr hk)).mpr (by linarith)
  let l := (c/b)^((m-g)⁻¹)
  have hl : 0 < l := by unfold l; positivity
  have he : l^(m-g) = c/b := Real.rpow_inv_rpow (by positivity) (sub_ne_zero.mpr hg.ne')
  rw [Real.rpow_sub hl] at he
  refine ⟨l^g,l,by positivity,hl,?_,?_⟩
  · have h : g*K=g+2 := by unfold g; field_simp; ring
    rw [← Real.rpow_mul hl.le,h,Real.rpow_add hl,Real.rpow_two]
  · have hh := (div_eq_div_iff (by positivity : l^g ≠ 0) hb.ne').mp he
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity : l^m ≠ 0)]
    linarith

private theorem scale_limit {z b a l : ℝ} {w : ℝ → ℝ} (hl : 0 < l)
    (hw : Tendsto (fun r => r^z*w r) atTop (𝓝 b)) :
    Tendsto (fun r => r^z*(a*w (l*r))) atTop (𝓝 (a/l^z*b)) := by
  have ht : Tendsto (fun r : ℝ => l*r) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hl).mpr tendsto_id
  apply ((hw.comp ht).const_mul (a/l^z)).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  simp only [Function.comp_apply,Real.mul_rpow hl.le hr.le]
  field_simp

private theorem scale_eq (h : Exterior m K R b u d) (g : Exterior m K S c v e)
    (hm : 0 < m) (hk : 1 < K) (hkm : 4 < m*(K-1)) {a l : ℝ} (ha : 0 < a) (hl : 0 < l)
    (hpow : a^K=a*l^2) (hmatch : a/l^m*c=b) :
    ∀ r ≥ max R (S/l), u r = a*v (l*r) ∧ d r = a*l*e (l*r) := by
  let T := max R (S/l)
  have ht : R ≤ T := le_max_left _ _
  have hlT : S ≤ l*T := by rw [mul_comm]; exact (div_le_iff₀ hl).mp (le_max_right _ _)
  have hu : ContinuousAt u T ∧ ContinuousAt d T := by
    rcases ht.eq_or_lt with hw | hw
    · rw [←hw];exact ⟨h.cu,h.cd⟩
    exact ⟨(h.ode T hw).2.1.continuousAt,(h.ode T hw).2.2.continuousAt⟩
  have hv : ContinuousAt v (l*T) ∧ ContinuousAt e (l*T) := by
    rcases hlT.eq_or_lt with hw | hw
    · rw [←hw];exact ⟨g.cu,g.cd⟩
    exact ⟨(g.ode _ hw).2.1.continuousAt,(g.ode _ hw).2.2.continuousAt⟩
  have hlin : ContinuousAt (fun x => l*x) T := continuousAt_id.const_mul l
  refine power_tail_eq (R := T) (v := fun r => a*v (l*r)) (e := fun r => a*l*e (l*r))
    hm (h.radius.trans_le ht) hk hkm hu.1 ((hv.1.comp hlin).const_mul a)
    hu.2 ((hv.2.comp hlin).const_mul (a*l))
    (fun r hr => h.ode r (ht.trans_lt hr)) ?_ h.asymp ?_ h.grad ?_
  · intro r hr
    have hr0 := h.radius.trans (ht.trans_lt hr)
    obtain ⟨hpos,du,dd⟩ := g.ode (l*r) (hlT.trans_lt (mul_lt_mul_of_pos_left hr hl))
    have dm : HasDerivAt (fun t => l*t) l r := by
      simpa using (hasDerivAt_id' r).const_mul l
    refine ⟨mul_pos ha hpos,((du.comp r dm).const_mul a).congr_deriv (by ring),
      ((dd.comp r dm).const_mul (a*l)).congr_deriv ?_⟩
    rw [Real.mul_rpow ha.le hpos.le, hpow]
    field_simp
  · simpa only [hmatch] using scale_limit (a := a) hl g.asymp
  · have he : a*l/l^(m+1)*(-m*c) = -m*b := by
      rw [Real.rpow_add_one hl.ne',← hmatch]
      field_simp
    simpa only [he] using scale_limit (a := a*l) hl g.grad

/-- Match the leading terms at infinity. The strict flux inequality forces
both contact radii to agree after scaling. The contact value then fixes the scale. -/
theorem match_exterior (h : Exterior m K R b u d) (g : Exterior m K S c v e)
    (hm : 0 < m) (hk : 1 < K) (hkm : 4 < m*(K-1)) :
    R = S ∧ ∀ r ≥ R, u r = v r := by
  obtain ⟨a,l,ha,hl,hpow,hmatch⟩ := factors hk hkm h.mass g.mass
  have he := scale_eq h g hm hk hkm ha hl hpow hmatch
  have hflux (r : ℝ) (hr : max R (S/l) ≤ r) :
      d r + r*(u r)^K/(m+2) =
      a*l*(e (l*r)+(l*r)*(v (l*r))^K/(m+2)) := by
    have hv : 0 < v (l*r) := by
      have hh := (div_le_iff₀ hl).mp ((le_max_right R (S/l)).trans hr)
      rw [mul_comm] at hh
      rcases hh.eq_or_lt with h1|h1
      · rw [← h1,g.value]; norm_num
      exact (g.ode _ h1).1
    rw [(he r hr).1,(he r hr).2,Real.mul_rpow ha.le hv.le,hpow]
    ring
  have hz : d R + R*(u R)^K/(m+2) = 0 := by rw [h.flux,h.value,Real.one_rpow];ring
  have hy : e S + S*(v S)^K/(m+2) = 0 := by rw [g.flux,g.value,Real.one_rpow];ring
  have hls : l*(S/l)=S := mul_div_cancel₀ _ hl.ne'
  have hR : R = S/l := by
    rcases lt_trichotomy R (S/l) with hlt|hEq|hgt
    · have hn := h.strict_flux hm hk hlt
      rw [hflux _ (max_le hlt.le le_rfl),hls,hy,mul_zero] at hn
      exact (lt_irrefl _ hn).elim
    · exact hEq
    · have hlr := (div_lt_iff₀ hl).mp hgt
      rw [mul_comm] at hlr
      have hn := mul_neg_of_pos_of_neg (mul_pos ha hl) (g.strict_flux hm hk hlr)
      rw [← hflux _ (max_le le_rfl hgt.le),hz] at hn
      exact (lt_irrefl _ hn).elim
  have ha1 : a=1 := by
    have hx := (he R (max_le le_rfl hR.ge)).1
    rw [h.value,show l*R=S by rw [hR,hls],g.value,mul_one] at hx
    exact hx.symm
  have hl1 : l=1 := by
    rw [ha1,Real.one_rpow,one_mul] at hpow
    nlinarith
  rw [hl1,div_one] at hR
  refine ⟨hR,?_⟩
  intro r hr
  have ht : max R (S/l) ≤ r := by rw [hl1,div_one,←hR,max_self];exact hr
  simpa only [hl1,ha1,one_mul] using (he r ht).1

end T25.Exterior
end

noncomputable section
open Set Filter
open scoped Topology
namespace T25
namespace Exterior

variable {m K R b : ℝ} {u d : ℝ → ℝ}

private theorem source_vanish (h : Exterior m K R b u d)
    (hKm : 4 < m*(K-1)) :
    Tendsto (fun r => r^(m+1)*(r*(u r)^K)) atTop (𝓝 0) := by
  have hpow := tendsto_rpow_neg_atTop (show 0 < m*K-(m+2) by linarith)
  have ht := hpow.mul (h.asymp.rpow_const (p:=K) (Or.inl h.mass.ne'))
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop R] with r hr
  have hr' := h.radius.trans hr
  have hu := (h.ode _ hr).1
  simp only [Real.mul_rpow (by positivity : 0 ≤ r^m) hu.le, ←Real.rpow_mul hr'.le]
  rw [←mul_assoc,←Real.rpow_add hr',show -(m*K-(m+2))+m*K=m+1+1 by ring,
    Real.rpow_add_one hr'.ne' (m+1)]
  ring

/-- The scaling variation has the same exterior linear equation and a
nonzero derivative at the contact point. -/
theorem kernel_zero {c : ℝ} {w e : ℝ → ℝ} (h : Exterior m K R b u d)
    (hm : 0 < m) (hK : 1 < K) (hKm : 4 < m*(K-1))
    (hw : ContinuousAt w R) (he : ContinuousAt e R) (heR : e R = 0)
    (hwo : ∀ r > R, HasDerivAt w (e r) r ∧
      HasDerivAt e (-(m+1)/r*e r-K*(u r)^(K-1)*w r) r)
    (htw : Tendsto (fun r => r^m*w r) atTop (𝓝 c))
    (hte : Tendsto (fun r => r^(m+1)*e r) atTop (𝓝 (-m*c))) :
    ∀ r ≥ R, w r=0 ∧ e r=0 := by
  let g := 2/(K-1)
  have hk := sub_pos.mpr hK
  have hg : 0 < g := by unfold g; positivity
  have hgm : g < m := (div_lt_iff₀ hk).mpr (by linarith)
  let A := c / ((g-m)*b)
  have hA : A*((g-m)*b) = c :=
    div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr hgm.ne) h.mass.ne')
  let v := fun r => A*(g*u r + r*d r)
  let f := fun r => A*((g-m)*d r - r*(u r)^K)
  have hvc : ContinuousAt v R :=
    ((h.cu.const_mul g).add (continuousAt_id.mul h.cd)).const_mul A
  have hfc : ContinuousAt f R :=
    ((h.cd.const_mul (g-m)).sub
      (continuousAt_id.mul (h.cu.rpow_const (Or.inr (zero_lt_one.trans hK).le)))).const_mul A
  have hvo (r : ℝ) (hr : r > R) : HasDerivAt v (f r) r ∧
      HasDerivAt f (-(m+1)/r*f r-K*(u r)^(K-1)*v r) r := by
    obtain ⟨hu,du,dd⟩ := h.ode r hr
    have hr' := h.radius.trans hr
    constructor
    · refine (((du.const_mul g).add ((hasDerivAt_id' r).mul dd)).const_mul A).congr_deriv ?_
      unfold f
      field_simp
      ring
    · refine (((dd.const_mul (g-m)).sub
        ((hasDerivAt_id' r).mul (du.rpow_const (p:=K) (Or.inl hu.ne')))).const_mul A).congr_deriv ?_
      unfold v f g
      rw [Real.rpow_sub_one hu.ne']
      field_simp
      ring
  have htv : Tendsto (fun r => r^m*v r) atTop (𝓝 c) := by
    have ht := ((h.asymp.const_mul g).add h.grad).const_mul A
    rw [show A * (g * b + -m * b) = c by rw [←hA]; ring] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    unfold v
    rw [Real.rpow_add_one hr.ne']
    ring
  have htf : Tendsto (fun r => r^(m+1)*f r) atTop (𝓝 (-m*c)) := by
    have ht := ((h.grad.const_mul (g-m)).sub (h.source_vanish hKm)).const_mul A
    rw [show A*((g-m)*(-m*b)-0) = -m*c by rw [←hA]; ring] at ht
    refine ht.congr' ?_
    exact Eventually.of_forall fun r => by unfold f; ring
  have eq := linear_tail_eq hm h.radius hK hKm h.cont (fun r hr => (h.ode r hr).1)
    h.asymp hw hvc he hfc hwo hvo htw htv hte htf
  have hf0 : f R = 0 := (eq R le_rfl).2.symm.trans heR
  have hz : (g-m)*d R - R*(u R)^K ≠ 0 := by
    have hr := h.radius
    rw [h.flux,h.value,Real.one_rpow]
    rw [show (g-m)*(-R/(m+2)) - R*1 = -((g+2)*R/(m+2)) by field_simp; ring]
    exact neg_ne_zero.mpr (by positivity)
  have hAz := (mul_eq_zero.mp hf0).resolve_right hz
  intro r hr
  simpa only [v,f,hAz,zero_mul] using eq r hr

end Exterior
end T25
end

/- Uses the Newton formulas in Conjectures.Tfc.Tf007 (Goldbach Proofs, Apache 2.0).
   The inner mass formula uses the same power integral as NewtonCenterSecond. -/

noncomputable section

namespace T25

open Set Filter MeasureTheory
open scoped Topology
open TfcTf000.NewtonRadial TfcTf000.NewtonPohozaev
open TfcTf000.NewtonTail

structure Orbit (N : ℕ) (K : ℝ) (W : ℝ → ℝ) : Prop where
  cont : Continuous W
  pos : ∀ r, 0 < W r
  mass : IntegrableOn (fun s => s ^ ((N : ℝ)-1) * min ((W s)^K) 1) (Ioi (0 : ℝ))
  slope : ∀ r, 0 < r → HasDerivAt W (radialSlope N (fun s => min ((W s)^K) 1) r) r
  vanish : Tendsto W atTop (𝓝 0)
  scaled : Tendsto (fun r => r^((N:ℝ)-2)*W r) atTop
    (𝓝 ((∫ s in Ioi (0:ℝ), s^((N:ℝ)-1)*min ((W s)^K) 1)/((N:ℝ)-2)))
  decr : StrictAntiOn W (Ici (0:ℝ))
  slope_neg : ∀ r, 0 < r → radialSlope N (fun s => min ((W s)^K) 1) r < 0

namespace Orbit
variable {N : ℕ} {K : ℝ} {W : ℝ → ℝ}

theorem src_cont (h : Orbit N K W) : Continuous (fun s => min ((W s)^K) 1) :=
  (h.cont.rpow_const (fun s => Or.inl (h.pos s).ne')).min continuous_const

theorem slope_deriv (h : Orbit N K W) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (radialSlope N (fun s => min ((W s)^K) 1))
      (-((N : ℝ)-1) / r * radialSlope N (fun s => min ((W s)^K) 1) r -
        min ((W r)^K) 1) r :=
  radialSlope_hasDerivAt h.src_cont.measurable h.mass hr h.src_cont.continuousAt

theorem mass_inner (h : Orbit N K W) (hN : 3 ≤ N) (hK : 0 < K)
    {r : ℝ} (hr : 0 < r) (hwr : 1 ≤ W r) :
    radialMass N (fun s => min ((W s)^K) 1) r = r^N/(N:ℝ) := by
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hsucc : N - 1 + 1 = N := Nat.sub_add_cancel (by omega)
  have hden : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hsucc
  calc
    _ = ∫ s in (0:ℝ)..r, s^(N-1) := by
      rw [radialMass, intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      have hw : 1 ≤ W s := hwr.trans (h.decr.antitoneOn hs.1.le hr.le hs.2)
      dsimp only
      rw [min_eq_right (Real.one_le_rpow hw hK.le), mul_one, ← hcast, Real.rpow_natCast]
    _ = _ := by
      simpa only [hsucc, hden, zero_pow (by omega : N ≠ 0), sub_zero] using
        (integral_pow (a := (0 : ℝ)) (b := r) (N - 1))

theorem slope_inner (h : Orbit N K W) (hN : 3 ≤ N) (hK : 0 < K)
    {r : ℝ} (hr : 0 < r) (hwr : 1 ≤ W r) :
    radialSlope N (fun s => min ((W s)^K) 1) r = -r/(N:ℝ) := by
  rw [radialSlope, h.mass_inner hN hK hr hwr, ← Real.rpow_natCast]
  have he : r ^ (N : ℝ) * r ^ (1-(N:ℝ)) = r := by
    rw [← Real.rpow_add hr, show (N : ℝ) + (1-N) = 1 by ring, Real.rpow_one]
  rw [neg_mul, div_mul_eq_mul_div, he, neg_div]

theorem hasDerivAt_inner (h : Orbit N K W) (hN : 3 ≤ N) (hK : 0 < K)
    {r : ℝ} (hr : 0 < r) (hwr : 1 ≤ W r) : HasDerivAt W (-r/(N:ℝ)) r :=
  (h.slope r hr).congr_deriv (h.slope_inner hN hK hr hwr)

theorem flux (h : Orbit N K W) (hN : 3 ≤ N) :
    Tendsto (fun r => -(r^((N:ℝ)-1)) * radialSlope N (fun s => min ((W s)^K) 1) r)
      atTop (𝓝 (∫ s in Ioi (0:ℝ), s^((N:ℝ)-1)*min ((W s)^K) 1)) := by
  apply (radialPotential_flux_tendsto hN h.mass).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [(TfcTf000.NewtonDifferentiation.radialPotential_hasDerivAt_of_mass hN h.mass hr).deriv]

theorem total_pos (h : Orbit N K W) (_hN : 3 ≤ N) :
    0 < (∫ s in Ioi (0:ℝ), s^((N:ℝ)-1)*min ((W s)^K) 1) := by
  let rho := fun s => min ((W s)^K) 1
  have hm : 0 < radialMass N rho 1 := by
    have hn : radialSlope N rho 1 < 0 := h.slope_neg 1 one_pos
    rw [radialSlope, Real.one_rpow, mul_one] at hn
    exact neg_neg_iff_pos.mp hn
  rw [radialMass,intervalIntegral.integral_of_le zero_le_one] at hm
  refine hm.trans_le (setIntegral_mono_set h.mass ?_ Ioc_subset_Ioi_self.eventuallySubset)
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  exact Eventually.of_forall (fun t ht =>
    mul_nonneg (Real.rpow_nonneg ht.le _) (le_min (Real.rpow_nonneg (h.pos t).le _) zero_le_one))

private theorem pure_impossible (h : Orbit N K W) (hN : 3 ≤ N) (hK : 0 < K)
    (hsup : 1/(K+1) < ((N:ℝ)-2)/(2*N)) (hsmall : ∀ r : ℝ, 0 < r → W r ≤ 1) : False := by
  let n : ℝ := N
  have hn2 : 2 < n := by unfold n; exact_mod_cast (by omega : 2 < N)
  have hn : 0 < n := by linarith
  have hk : 0 < K+1 := by linarith
  let ρ := fun t => min ((W t)^K) 1
  let w := fun t => -radialSlope N ρ t
  let H := fun t : ℝ => t^(K+1)/(K+1)
  let L := fun t : ℝ => t/(K+1)
  let J := radialJ n W w H L
  have hsder (r : ℝ) (hr : 0 < r) : HasDerivAt J
      (n*r^(n-1)*(w r)^2*(1/(K+1) - (n-2)/(2*n))) r := by
    have he : min ((W r)^K) 1 = (W r)^K :=
      min_eq_left (Real.rpow_le_one (h.pos r).le (hsmall r hr) hK.le)
    refine radialJ_hasDerivAt (F := (W r)^K) hn.ne' hr ?_ ?_ ?_ ?_ ?_
    · simpa only [w,neg_neg] using h.slope r hr
    · apply (h.slope_deriv hr).neg.congr_deriv
      rw [he]
      unfold w ρ n
      ring
    · apply ((Real.hasDerivAt_rpow_const (x := W r) (p := K+1)
        (Or.inl (h.pos r).ne')).div_const (K+1)).congr_deriv
      rw [add_sub_cancel_right]
      field_simp [hk.ne']
    · exact (hasDerivAt_id' (W r)).div_const (K+1)
    · unfold H L
      rw [Real.rpow_add (h.pos r), Real.rpow_one, mul_div_assoc]
  have hdecr : StrictAntiOn J (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
      (fun r hr => (hsder r hr).continuousAt.continuousWithinAt)
    intro r hr
    have hr' : 0 < r := interior_subset hr
    have hw : 0 < w r := neg_pos.mpr (h.slope_neg r hr')
    rw [(hsder r hr').deriv]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hsup)
  have hw0 : Tendsto w (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
    refine squeeze_zero' ?_ ?_ hz
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (neg_pos.mpr (h.slope_neg r hr)).le
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hp := mem_Ioi.mp hr
    have hi : IntervalIntegrable (fun s => s^(n-1)*ρ s) volume 0 r :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hp.le).mpr
        (h.mass.mono_set Ioc_subset_Ioi_self)
    unfold w
    rw [radialSlope_eq_quotient hp,← neg_div,neg_neg]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hp _)).mpr
    calc
      radialMass N ρ r ≤ ∫ _s in (0:ℝ)..r, r^(n-1) := by
        apply intervalIntegral.integral_mono_on hp.le hi intervalIntegrable_const
        intro s hs
        exact (mul_le_of_le_one_right (Real.rpow_nonneg hs.1 _) (min_le_right _ _)).trans
          (Real.rpow_le_rpow hs.1 hs.2 (by linarith : 0 ≤ n-1))
      _ = _ := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  have hJ0 : Tendsto J (𝓝[>] 0) (𝓝 0) := by
    have hz : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := continuousWithinAt_id
    have hwz : Tendsto W (𝓝[>] 0) (𝓝 (W 0)) := h.cont.continuousAt.continuousWithinAt
    have hn1 : 0 < n-1 := by linarith
    have hH := (hwz.rpow_const (p := K+1) (Or.inl (h.pos 0).ne')).div_const (K+1)
    have hA := (hz.rpow_const (p := n) (Or.inr hn.le)).mul (((hw0.pow 2).div_const 2).add hH)
    have hB := (((hz.rpow_const (p := n-1) (Or.inr hn1.le)).const_mul n).mul hw0).mul
      (hwz.div_const (K+1))
    unfold J radialJ H L
    simpa only [Real.zero_rpow hn.ne', Real.zero_rpow hn1.ne', zero_mul, mul_zero,sub_zero]
      using hA.sub hB
  have hJ1 : J 1 ≤ 0 := by
    apply ge_of_tendsto hJ0
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds one_pos).filter_mono
      nhdsWithin_le_nhds] with x hx h1
    exact hdecr.antitoneOn hx (mem_Ioi.mpr one_pos) h1.le
  have hJ2 : 0 ≤ J 2 := by
    have hV : Tendsto (fun r => L (W r)) atTop (𝓝 0) := by
      simpa only [L,zero_div] using h.vanish.div_const (K+1)
    have hb : Tendsto (fun r => -n * (-(r^(n-1)) * radialSlope N ρ r) * L (W r))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ((h.flux hN).const_mul (-n)).mul hV
    apply le_of_tendsto hb
    filter_upwards [eventually_ge_atTop (2:ℝ)] with r hr
    have hpos : 0 < r := by linarith
    refine le_trans ?_ (hdecr.antitoneOn (by norm_num : (0:ℝ)<2) hpos hr)
    have hnn : 0 ≤ r^n*(w r^2/2+H (W r)) :=
      mul_nonneg (Real.rpow_nonneg hpos.le _) (add_nonneg (by positivity)
        (div_nonneg (Real.rpow_nonneg (h.pos r).le _) hk.le))
    unfold J radialJ w
    unfold w at hnn
    linarith only [hnn]
  have hlt : J 2 < J 1 := hdecr (by norm_num) (by norm_num) (by norm_num)
  linarith only [hJ1,hJ2,hlt]

theorem contact (h : Orbit N K W) (hN : 3 ≤ N) (hK : 0 < K)
    (hsup : 1/(K+1) < ((N:ℝ)-2)/(2*N)) :
    ∃ R : ℝ, 0 < R ∧ W R = 1 := by
  by_contra hno
  apply h.pure_impossible hN hK hsup
  intro r hr
  by_contra! hw
  obtain ⟨s,hs,hs'⟩ := ((eventually_ge_atTop r).and
    (h.vanish.eventually (Iio_mem_nhds one_pos))).exists
  obtain ⟨R,hR,hR'⟩ := intermediate_value_Icc' hs h.cont.continuousOn ⟨(mem_Iio.mp hs').le,hw.le⟩
  exact hno ⟨R, hr.trans_le hR.1,hR'⟩

theorem exterior (h : Orbit N K W) (hn : 3 ≤ N) (hK : 0 < K) {R : ℝ} (hr : 0 < R)
    (hw : W R = 1) :
    ∃ b, Exterior ((N:ℝ)-2) K R b W (radialSlope N (fun s => min ((W s)^K) 1)) := by
  let ρ := fun s => min ((W s)^K) 1
  let M := ∫ s in Ioi (0:ℝ), s^((N:ℝ)-1)*ρ s
  have hn' : 2 < (N:ℝ) := by exact_mod_cast (by omega : 2 < N)
  have hpos : 0 < (N:ℝ)-2 := sub_pos.mpr hn'
  refine ⟨M/((N:ℝ)-2),hr,div_pos (h.total_pos hn) hpos,h.cont.continuousAt,
    (h.slope_deriv hr).continuousAt,hw,?_,fun r hR => h.slope_neg r (hr.trans hR),?_,h.scaled,?_⟩
  · simpa only [sub_add_cancel] using h.slope_inner hn hK hr hw.ge
  · intro r hR
    have hr' := hr.trans hR
    have hle : W r ≤ 1 := (h.decr.antitoneOn hr.le hr'.le hR.le).trans hw.le
    refine ⟨h.pos r,h.slope r hr',?_⟩
    apply (h.slope_deriv hr').congr_deriv
    rw [show (N:ℝ)-2+1=(N:ℝ)-1 by ring,
      min_eq_left (Real.rpow_le_one (h.pos r).le hle hK.le)]
  · rw [show (N:ℝ)-2+1=(N:ℝ)-1 by ring, neg_mul,
      mul_div_cancel₀ M hpos.ne']
    simpa only [neg_mul,neg_neg] using (h.flux hn).neg

theorem eq_inner {U : ℝ → ℝ} (h : Orbit N K W) (h' : Orbit N K U) (hn : 3 ≤ N)
    (hK : 0 < K) {R : ℝ} (hr : 0 < R) (hw : W R = 1) (hu : U R = 1) :
    ∀ r ∈ Icc 0 R, W r = U r := by
  let D := fun r => W r - U r
  have hc : ContinuousOn D (Icc 0 R) := (h.cont.sub h'.cont).continuousOn
  have hd (x : ℝ) (hx : x ∈ interior (Icc 0 R)) : HasDerivAt D 0 x := by
    rw [interior_Icc] at hx
    have hxW : 1 ≤ W x := hw.ge.trans (h.decr.antitoneOn hx.1.le hr.le hx.2.le)
    have hxU : 1 ≤ U x := hu.ge.trans (h'.decr.antitoneOn hx.1.le hr.le hx.2.le)
    exact ((h.hasDerivAt_inner hn hK hx.1 hxW).sub
      (h'.hasDerivAt_inner hn hK hx.1 hxU)).congr_deriv (sub_self _)
  have hf : DifferentiableOn ℝ D (interior (Icc 0 R)) :=
    fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc hf (fun x hx => (hd x hx).deriv.ge)
  have ha := antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc hf (fun x hx => (hd x hx).deriv.le)
  intro r h
  have eR : D R = 0 := by simp only [D, hw, hu, sub_self]
  have endpt := right_mem_Icc.mpr hr.le
  exact sub_eq_zero.mp ((le_antisymm (hm h endpt h.2) (ha h endpt h.2)).trans eR)

end Orbit

open TfcTf000 TfcTf000.NewtonConvolution TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonRepresentation
open TfcTf000.SmallSetInteraction

private theorem radial_slope_neg_of_center {N : ℕ} (hN : 3 ≤ N) {ρ : ℝ → ℝ}
    (hc : Continuous ρ) (hnn : ∀ r, 0 ≤ ρ r) (hpos : 0 < ρ 0)
    {r : ℝ} (hr : 0 < r) : radialSlope N ρ r < 0 := by
  have hp : 0 ≤ (N:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ N))
  have hm : 0 < radialMass N ρ r := by
    unfold radialMass
    apply intervalIntegral.integral_pos hr
    · exact ((continuous_id.rpow_const (fun _ => Or.inr hp)).mul hc).continuousOn
    · intro x hx
      exact mul_nonneg (Real.rpow_nonneg hx.1.le _) (hnn x)
    have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < r ∧ 0 < ρ t := by
      have hgt : ∀ᶠ t : ℝ in 𝓝 (0:ℝ), 0 < ρ t := hc.continuousAt (Ioi_mem_nhds hpos)
      filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hr).filter_mono
        nhdsWithin_le_nhds, hgt.filter_mono nhdsWithin_le_nhds] with t ht htr ht'
      exact ⟨ht, htr, ht'⟩
    obtain ⟨t,ht,htr,ht'⟩ := hs.exists
    exact ⟨t, ⟨ht.le,htr.le⟩, mul_pos (Real.rpow_pos_of_pos ht _) ht'⟩
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hm) (Real.rpow_pos_of_pos hr _)

set_option maxHeartbeats 1000000 in
theorem orbit_of_field {N : ℕ} {p : ℝ} {V : Space N → ℝ} (hN : 3 ≤ N)
    (hp : 1+2/(N:ℝ)<p) (hp₂ : p<2) (hV : field N p V) (θ : UnitSphere N) :
    Orbit N (p/(2-p)) (fun r => V (r • θ.val)) := by
  let K := p/(2-p)
  let W : ℝ → ℝ := fun r => V (r • θ.val)
  let ρ : ℝ → ℝ := fun r => min ((W r)^K) 1
  have hK : 0 < K := div_pos (lt_trans (by positivity : (0:ℝ) < 1+2/(N:ℝ)) hp)
    (sub_pos.mpr hp₂)
  obtain ⟨hc,hrad,hnn,_,⟨x,hx⟩,hint,heq⟩ := hV
  have hθ : ‖θ.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  have ht (y : Space N) : W ‖y‖ = V y := by
    apply hrad
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hθ, mul_one]
  have hs : (fun y : Space N => ρ ‖y‖) = fun y => min ((V y)^K) 1 := by
    funext y
    simp only [ρ,ht]
  have hb : Integrable (fun y : Space N => ρ ‖y‖) (lebesgue N) := by
    rw [hs]
    exact hint
  have hw : Continuous W := hc.comp (show Continuous (fun r : ℝ => r • θ.val) by fun_prop)
  have hρ : Continuous ρ :=
    (hw.rpow_const (fun _ => Or.inr hK.le)).min continuous_const
  have hnnρ (s : ℝ) : 0 ≤ ρ s := le_min (Real.rpow_nonneg (hnn _) _) zero_le_one
  have hloc (z : Space N) : ∃ R > 0, ∃ B ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball z R → ‖ρ ‖y‖‖ ≤ B := by
    refine ⟨1,one_pos,1,zero_le_one,Eventually.of_forall ?_⟩
    intro y _
    rw [Real.norm_eq_abs, abs_of_nonneg (hnnρ _)]
    exact min_le_right _ _
  have hmass := radialDensity_mass_integrable hN hb
  have htail := firstMoment_integrable hN hb (hloc 0)
  have he (r : ℝ) (hr : 0 < r) : W r = radialPotential N ρ r := by
    have hnorm := norm_positive_smul_sphere θ hr
    have hz := norm_pos_iff.mp (show 0 < ‖r • θ.val‖ by rwa [hnorm])
    have hc' := densityPotential_eq_radialPotential hN hb hz (hloc _)
    rw [hnorm,hs] at hc'
    exact (heq _).trans hc'
  have hd (r : ℝ) (hr : 0 < r) : HasDerivAt W (radialSlope N ρ r) r := by
    apply (radialPotential_hasDerivAt_of_mass hN hmass hr).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with s hs'
    exact he s hs'
  have hmon : AntitoneOn W (Ici (0:ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici (0:ℝ)) hw.continuousOn
    · intro r hr
      exact (hd r (by simpa only [interior_Ici,mem_Ioi] using hr)).differentiableAt.differentiableWithinAt
    intro r hr
    have hr' : 0 < r := by simpa only [interior_Ici,mem_Ioi] using hr
    rw [(hd r hr').deriv,radialSlope]
    have hm : 0 ≤ radialMass N ρ r := by
      rw [radialMass,intervalIntegral.integral_of_le hr'.le]
      apply setIntegral_nonneg measurableSet_Ioc
      intro s hs'
      exact mul_nonneg (Real.rpow_nonneg hs'.1.le _) (hnnρ s)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm) (Real.rpow_nonneg hr'.le _)
  have h0 : 0 < W 0 :=
    ((lt_of_le_of_ne (hnn x) (Ne.symm hx)).trans_eq (ht x).symm).trans_le
      (hmon (mem_Ici.mpr le_rfl) (norm_nonneg x) (norm_nonneg x))
  have hpos : 0 < ρ 0 := lt_min (Real.rpow_pos_of_pos h0 _) one_pos
  have hdneg (r : ℝ) (hr : 0 < r) : radialSlope N ρ r < 0 :=
    radial_slope_neg_of_center hN hρ hnnρ hpos hr
  have hstrict : StrictAntiOn W (Ici (0:ℝ)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ici (0:ℝ)) hw.continuousOn
    intro r hr
    have hr' : 0 < r := by simpa only [interior_Ici,mem_Ioi] using hr
    rw [(hd r hr').deriv]
    exact hdneg r hr'
  have hpw (r : ℝ) : 0 < W r := by
    rw [show W r = W ‖r • θ.val‖ from (ht _).symm]
    let t := ‖r • θ.val‖
    have htn : 0 ≤ t := norm_nonneg _
    have ht' : t < t+1 := lt_add_one _
    exact lt_of_le_of_lt (hnn _) (hstrict htn (htn.trans ht'.le) ht')
  have hscaled : Tendsto (fun r => r^((N:ℝ)-2)*W r) atTop
      (𝓝 ((∫ s in Ioi (0:ℝ), s^((N:ℝ)-1)*ρ s)/((N:ℝ)-2))) := by
    apply (radialPotential_scaled_tendsto hN hmass htail (fun s _ => hnnρ s)).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [he r hr]
  refine ⟨hw,hpw,hmass,hd,?_,hscaled,hstrict,hdneg⟩
  have hNr : 2 < (N:ℝ) := by exact_mod_cast (by omega : 2 < N)
  apply (hscaled.div_atTop (tendsto_rpow_atTop (sub_pos.mpr hNr))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hr _).ne'


end T25
end

noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace T25

open TfcTf000 TfcTf000.NewtonRadial TfcTf000.NewtonDifferentiation
open TfcTf000.NewtonConvolution TfcTf000.NewtonRepresentation
open TfcTf000.NewtonTail
open TfcTf000.SmallSetInteraction

/- Adapted from Conjectures.Tfc.Tf007.NewtonKernelRepresentation (Goldbach Proofs,
   Apache 2.0), including the signed remainder and mass coefficient estimates. -/
/-- The signed remainder uses absolute moments; positivity of the density
is not an input. -/
private theorem signed_radialTail_scaled_tendsto_zero {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ))) :
    Tendsto (fun r => r ^ ((N : ℝ) - 2) * radialTail rho r) atTop (𝓝 0) := by
  have hmabs : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * |rho s|) (Ioi (0 : ℝ)) := by
    apply IntegrableOn.congr_fun hmass.norm _ measurableSet_Ioi
    intro s hs
    change ‖s ^ ((N : ℝ) - 1) * rho s‖ = s ^ ((N : ℝ) - 1) * |rho s|
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hs.le _),
      Real.norm_eq_abs]
  have htabs : IntegrableOn (fun s => s * |rho s|) (Ioi (0 : ℝ)) := by
    apply IntegrableOn.congr_fun htail.norm _ measurableSet_Ioi
    intro s hs
    change ‖s * rho s‖ = s * |rho s|
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos hs, Real.norm_eq_abs]
  have hlim := radialTail_scaled_tendsto_zero hN hmabs htabs (fun s _ => abs_nonneg (rho s))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun r => norm_nonneg
    (r ^ ((N : ℝ) - 2) * radialTail rho r))) _ hlim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hr.le _)]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hr.le _)
  calc
    ‖radialTail rho r‖ ≤ ∫ s in Ioi r, ‖s * rho s‖ := norm_integral_le_integral_norm _
    _ = radialTail (fun s => |rho s|) r := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro s hs
      change ‖s * rho s‖ = s * |rho s|
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (hr.trans hs), Real.norm_eq_abs]

private theorem scaled_radialPotential_eq {N : ℕ} {rho : ℝ → ℝ}
    {r : ℝ} (hr : 0 < r) :
    r ^ ((N : ℝ) - 2) * radialPotential N rho r =
      (radialMass N rho r + r ^ ((N : ℝ) - 2) * radialTail rho r) / ((N : ℝ) - 2) := by
  have hp : r ^ ((N : ℝ) - 2) * r ^ (2 - (N : ℝ)) = 1 := by
    rw [← Real.rpow_add hr, show ((N : ℝ) - 2) + (2 - (N : ℝ)) = 0 by ring,
      Real.rpow_zero]
  rw [radialPotential]
  calc
    _ = ((r ^ ((N : ℝ) - 2) * r ^ (2 - (N : ℝ))) * radialMass N rho r +
        r ^ ((N : ℝ) - 2) * radialTail rho r) / ((N : ℝ) - 2) := by ring
    _ = _ := by rw [hp, one_mul]

/-- The signed scalar Newton integral has its actual mass coefficient. -/
private theorem signed_radialPotential_scaled_tendsto {N : ℕ} (hN : 3 ≤ N) {rho : ℝ → ℝ}
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * rho s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * rho s) (Ioi (0 : ℝ))) :
    Tendsto (fun r => r ^ ((N : ℝ) - 2) * radialPotential N rho r) atTop
      (𝓝 ((∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s) / ((N : ℝ) - 2))) := by
  have hlim : Tendsto (fun r =>
      (radialMass N rho r + r ^ ((N : ℝ) - 2) * radialTail rho r) / ((N : ℝ) - 2))
      atTop (𝓝 ((∫ s in Ioi (0 : ℝ), s ^ ((N : ℝ) - 1) * rho s) / ((N : ℝ) - 2))) := by
    simpa only [add_zero] using
      ((radialMass_tendsto_total hmass).add
        (signed_radialTail_scaled_tendsto_zero hN hmass htail)).div_const ((N : ℝ) - 2)
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  exact (scaled_radialPotential_eq hr).symm

private theorem relative_decay {N : ℕ} {K : ℝ} {W h : ℝ → ℝ}
    (hu : Orbit N K W) (hn : 3 ≤ N) {B : ℝ}
    (hb : ∀ r : ℝ, 0 ≤ r → (1+r^2)^(((N:ℝ)-2)/2)*|h r| ≤ B) :
    ∃ C ≥ (0:ℝ), ∀ r : ℝ, 0 ≤ r → |h r| ≤ C * W r := by
  let m := (N:ℝ)-2
  have hm : 0 < m := sub_pos.mpr (by exact_mod_cast (by omega : 2<N))
  let b := (∫ s in Ioi (0:ℝ), s^((N:ℝ)-1)*min ((W s)^K) 1)/m
  have hb0 : 0 < b := div_pos (hu.total_pos hn) hm
  have hB : 0 ≤ B := le_trans (by positivity) (hb 0 le_rfl)
  obtain ⟨S,ht⟩ := eventually_atTop.mp ((eventually_ge_atTop (0:ℝ)).and
    (hu.scaled.eventually (Ioi_mem_nhds (show b/2 < b from half_lt_self hb0))))
  have hk : 0 < min (W S) (b/2) := lt_min (hu.pos S) (half_pos hb0)
  refine ⟨B/min (W S) (b/2), div_nonneg hB hk.le, ?_⟩
  intro r hr
  let wr := (1+r^2)^(m/2)
  have hw1 : 1 ≤ wr := Real.one_le_rpow (by linarith [sq_nonneg r]) (half_pos hm).le
  have hwr : 0 < wr := one_pos.trans_le hw1
  have hw : r^m ≤ wr := by
    calc
      r^m = (r^2:ℝ)^(m/2) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr]
        congr 1
        push_cast
        ring
      _ ≤ wr := Real.rpow_le_rpow (sq_nonneg _) (by linarith) (half_pos hm).le
  have hbound : min (W S) (b/2) ≤ wr * W r := by
    by_cases hsr : r ≤ S
    · exact (min_le_left _ _).trans ((hu.decr.antitoneOn hr (hr.trans hsr) hsr).trans
        (le_mul_of_one_le_left (hu.pos r).le hw1))
    exact (min_le_right _ _).trans ((mem_Ioi.mp ((ht r (le_of_not_ge hsr)).2)).le.trans
      (mul_le_mul_of_nonneg_right hw (hu.pos r).le))
  rw [div_mul_eq_mul_div]
  refine (le_div_iff₀ hk).mpr ?_
  calc
    _ ≤ |h r| * (wr * W r) := mul_le_mul_of_nonneg_left hbound (abs_nonneg _)
    _ = wr * |h r| * W r := by ring
    _ ≤ B * W r := mul_le_mul_of_nonneg_right (hb r hr) (hu.pos r).le

private theorem linear_weight_estimate {K v y C : ℝ}
    (hk : 1 < K) (hv : 0 < v) (hy : |y| ≤ C * v) (hC : 0 ≤ C) :
    ‖(if v < 1 then K * v^(K-1) else 0) * y‖ ≤ K*C * min (v^K) 1 := by
  have hK : 0 < K := one_pos.trans hk
  by_cases h : v < 1
  · rw [ite_eq_left h,min_eq_left (Real.rpow_le_one hv.le h.le hK.le),
      Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < K*v^(K-1) by positivity)]
    refine (mul_le_mul_of_nonneg_left hy (by positivity : 0≤K*v^(K-1))).trans_eq ?_
    have he : v^(K-1)*v = v^K := by rw [← Real.rpow_add_one hv.ne', sub_add_cancel]
    rw [← he]
    ring
  · rw [ite_eq_right h,zero_mul,norm_zero]
    exact mul_nonneg (mul_nonneg hK.le hC) (le_min (Real.rpow_nonneg hv.le _) zero_le_one)

private theorem linear_weight_zero {N : ℕ} {K R : ℝ} {W h : ℝ → ℝ}
    (hu : Orbit N K W) (hr : 0 < R) (hw : W R = 1) {t : ℝ} (ht : 0 < t) (he : t ≤ R) :
    radialSlope N (fun s => (if W s < 1 then K*(W s)^(K-1) else 0) * h s) t = 0 := by
  have hzero : radialMass N
      (fun s => (if W s < 1 then K*(W s)^(K-1) else 0) * h s) t = 0 := by
    rw [radialMass, intervalIntegral.integral_of_le ht.le]
    refine (setIntegral_congr_fun (g := fun _ : ℝ => (0:ℝ)) measurableSet_Ioc ?_).trans
      (by simp only [integral_zero])
    intro s hs
    have hws : 1 ≤ W s := hw.ge.trans (hu.decr.antitoneOn hs.1.le hr.le (hs.2.trans he))
    simp only [ite_eq_right (not_lt.mpr hws),zero_mul,mul_zero]
  rw [radialSlope,hzero,neg_zero,zero_mul]


set_option maxHeartbeats 1000000 in
private theorem Orbit.kernel_zero_ray {N : ℕ} {K R : ℝ} {W h : ℝ → ℝ}
    (hu : Orbit N K W) (hn : 3 ≤ N) (hK : 1 < K)
    (hKm : 4 < ((N:ℝ)-2)*(K-1)) (hr : 0 < R) (hw : W R = 1) (hc : Continuous h)
    (ρ : ℝ → ℝ) (hrho : ρ = fun s => (if W s < 1 then K*(W s)^(K-1) else 0) * h s)
    (hmass : IntegrableOn (fun s => s ^ ((N : ℝ) - 1) * ρ s) (Ioi (0 : ℝ)))
    (htail : IntegrableOn (fun s => s * ρ s) (Ioi (0 : ℝ)))
    (heq : ∀ r : ℝ, 0 < r → h r = radialPotential N ρ r) : ∀ r ≥ 0, h r = 0 := by
  let m := (N:ℝ)-2
  have hm : 0 < m := sub_pos.mpr (by exact_mod_cast (by omega : 2 < N))
  have hK0 := one_pos.trans hK
  obtain ⟨b,hE⟩ := hu.exterior hn hK0 hr hw
  let M := ∫ s in Ioi (0:ℝ), s^((N:ℝ)-1)*ρ s
  let e := radialSlope N ρ
  have hd (r : ℝ) (hpos : 0 < r) : HasDerivAt h (e r) r := by
    apply (radialPotential_hasDerivAt_of_mass hn hmass hpos).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hpos] with s hs
    exact heq s hs
  have hzero (t : ℝ) (ht : 0 < t) (he : t ≤ R) : e t = 0 := by
    unfold e
    rw [hrho]
    exact linear_weight_zero hu hr hw ht he
  have hd2 (r : ℝ) (hR : R < r) :
      HasDerivAt h (e r) r ∧ HasDerivAt e (-(m+1)/r*e r-K*(W r)^(K-1)*h r) r := by
    have hpos := hr.trans hR
    have hw' := (hu.decr hr.le hpos.le hR).trans_eq hw
    have hcr : ContinuousAt ρ r := by
      have hcont : ContinuousAt (fun t => K*(W t)^(K-1)*h t) r :=
        (continuousAt_const.mul (hu.cont.continuousAt.rpow_const
          (p := K-1) (Or.inl (hu.pos r).ne'))).mul hc.continuousAt
      apply hcont.congr_of_eventuallyEq
      filter_upwards [hu.cont.continuousAt (Iio_mem_nhds hw')] with t ht
      rw [hrho]
      simp only [ite_eq_left (show W t < 1 from ht)]
    refine ⟨hd r hpos,?_⟩
    have hmeas : Measurable ρ := by
      rw [hrho]
      exact (Measurable.ite (measurableSet_lt hu.cont.measurable measurable_const)
        (measurable_const.mul (hu.cont.measurable.pow_const _)) measurable_const).mul hc.measurable
    apply (radialSlope_hasDerivAt hmeas hmass hpos hcr).congr_deriv
    rw [show m+1=(N:ℝ)-1 by unfold m;ring, show ρ r = K*(W r)^(K-1)*h r by
      rw [hrho]; simp only [ite_eq_left hw']]
  have hv : Tendsto (fun r => r^m*h r) atTop (𝓝 (M/m)) := by
    apply (signed_radialPotential_scaled_tendsto hn hmass htail).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hpos
    rw [heq r hpos]
  have hg : Tendsto (fun r => r^(m+1)*e r) atTop (𝓝 (-m*(M/m))) := by
    rw [neg_mul,mul_div_cancel₀ M hm.ne']
    apply (radialPotential_flux_tendsto hn hmass).neg.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hpos
    simp only [show m+1=(N:ℝ)-1 by unfold m;ring,
      (radialPotential_hasDerivAt_of_mass hn hmass hpos).deriv, neg_mul, neg_neg, e]
  have hext := hE.kernel_zero hm hK hKm hc.continuousAt (radialSlope_continuousAt hmass hr)
    (hzero R hr le_rfl) hd2 hv hg
  intro r hr0
  by_cases hrR : R ≤ r
  · exact (hext r hrR).1
  have hder (x : ℝ) (hx : x ∈ interior (Icc 0 R)) : HasDerivAt h 0 x := by
    rw [interior_Icc] at hx
    exact (hd x hx.1).congr_deriv (hzero x hx.1 hx.2.le)
  have hf : DifferentiableOn ℝ h (interior (Icc 0 R)) :=
    fun x hx => (hder x hx).differentiableAt.differentiableWithinAt
  have hup := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc.continuousOn hf
    (fun x hx => (hder x hx).deriv.ge)
  have hlo := antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc.continuousOn hf
    (fun x hx => (hder x hx).deriv.le)
  have endpt := right_mem_Icc.mpr hr.le
  have hrr : r ∈ Icc 0 R := ⟨hr0,(lt_of_not_ge hrR).le⟩
  exact (le_antisymm (hup hrr endpt hrr.2) (hlo hrr endpt hrr.2)).trans (hext R le_rfl).1

set_option maxHeartbeats 1000000 in
theorem kernel_zero {N : ℕ} {p : ℝ} {V H : Space N → ℝ} (hN : 3 ≤ N)
    (hp : 1+2/(N:ℝ)<p) (hp₂ : p<2) (hV : field N p V) (θ : UnitSphere N)
    (hK : 1 < p/(2-p)) (hKm : 4 < ((N:ℝ)-2)*(p/(2-p)-1))
    (hsup : 1/(p/(2-p)+1) < ((N:ℝ)-2)/(2*N))
    (hc : Continuous H) (hR : ∀ x y : Space N, ‖x‖=‖y‖ → H x=H y)
    (hb : ∃ b : ℝ, ∀ x, (1+‖x‖^2)^(((N : ℝ)-2)/2)*|H x| ≤ b)
    (heq : ∀ x, H x=∫ y : Space N, rieszKernel N 2 (x-y)*
      (if V y<1 then (p/(2-p))*(V y)^(p/(2-p)-1) else 0)*H y) : H = 0 := by
  let W : ℝ → ℝ := fun r => V (r • θ.val)
  let h : ℝ → ℝ := fun r => H (r • θ.val)
  let K := p/(2-p)
  let ρ := fun t => (if W t < 1 then K*(W t)^(K-1) else 0)*h t
  have hu : Orbit N K W := orbit_of_field hN hp hp₂ hV θ
  obtain ⟨R,hr,hw⟩ := hu.contact hN (one_pos.trans hK) hsup
  obtain ⟨hcV,hradV,_,_,_,hint,_⟩ := hV
  have hθ : ‖θ.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using θ.2
  have htv (y : Space N) : W ‖y‖ = V y := by
    apply hradV
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hθ, mul_one]
  have hth (y : Space N) : h ‖y‖ = H y := by
    apply hR
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hθ, mul_one]
  obtain ⟨B,hB⟩ := hb
  obtain ⟨C,hC,hh⟩ := relative_decay (h:=h) hu hN (B:=B) (by
    intro r hr'
    have hx := hB (r • θ.val)
    simpa only [h,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr',hθ,mul_one] using hx)
  have hlin (s : ℝ) (hs : 0 ≤ s) : ‖ρ s‖ ≤ K*C* min ((W s)^K) 1 :=
    linear_weight_estimate hK (hu.pos s) (hh s hs) hC
  have hho (y : Space N) : ρ ‖y‖ = (if V y < 1 then K*(V y)^(K-1) else 0)*H y := by
    simp only [ρ,htv,hth]
  have hmeas : Measurable (fun y : Space N => ρ ‖y‖) := by
    simp_rw [hho]
    exact (Measurable.ite (measurableSet_lt hcV.measurable measurable_const)
      (measurable_const.mul (hcV.measurable.pow_const _)) measurable_const).mul hc.measurable
  have hi : Integrable (fun y : Space N => ρ ‖y‖) (lebesgue N) := by
    apply (hint.const_mul (K*C)).mono' hmeas.aestronglyMeasurable
    filter_upwards with y
    have hy := hlin ‖y‖ (norm_nonneg y)
    rw [htv] at hy
    exact hy
  have hloc (z : Space N) : ∃ R > 0, ∃ B ≥ 0,
      ∀ᵐ y ∂lebesgue N, y ∈ Metric.ball z R → ‖ρ ‖y‖‖ ≤ B := by
    have hp0 : 0<K := one_pos.trans hK
    refine ⟨1,one_pos,K*C,by positivity,Eventually.of_forall ?_⟩
    intro y _
    exact (hlin ‖y‖ (norm_nonneg y)).trans
      (mul_le_of_le_one_right (by positivity) (min_le_right _ _))
  have hm := radialDensity_mass_integrable hN hi
  have ht := firstMoment_integrable hN hi (hloc 0)
  have he (r : ℝ) (hr' : 0 < r) : h r = radialPotential N ρ r := by
    have hnorm := norm_positive_smul_sphere θ hr'
    have hz := norm_pos_iff.mp (show 0 < ‖r • θ.val‖ by rwa [hnorm])
    have hc' := densityPotential_eq_radialPotential hN hi hz (hloc _)
    rw [hnorm] at hc'
    refine (heq _).trans (Eq.trans ?_ hc')
    unfold densityPotential
    apply integral_congr_ae
    filter_upwards with y
    rw [hho, mul_assoc]
  have hhcont : Continuous h := hc.comp (show Continuous (fun r : ℝ => r • θ.val) by fun_prop)
  have zero := hu.kernel_zero_ray hN hK hKm hr hw hhcont ρ rfl hm ht he
  funext y
  exact (hth y).symm.trans (zero ‖y‖ (norm_nonneg y))

end T25
end

/- Adapted from HardCap.from_frozen, HardCap.frozen_compact and
   Conjectures.Tfc.Tf024 in Goldbach Proofs. At α = 2 use the condition α < N
   directly and keep a single choice of centers throughout. -/
noncomputable section
namespace T25
open MeasureTheory Filter Set
open scoped Topology

private theorem seq_uniform {X : Type*} {v : ℕ → X → ℝ} {u : X → ℝ}
    (h : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ ms : ℕ → ℕ, TendstoUniformly (fun j => v (ns (ms j))) u atTop) :
    TendstoUniformly v u atTop := by
  intro s hs
  by_contra hh
  obtain ⟨ns,hn,bad⟩ := exists_seq_forall_of_frequently <| (not_eventually.mp hh)
  obtain ⟨ms,hm⟩ := h ns hn
  obtain ⟨j,hj⟩ := (hm s hs).exists
  exact bad _ hj

private theorem seq_radial {N : ℕ} {V : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc : Continuous V)
    (hr : ∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ V =ᵐ[volume] fun x => f ‖x‖) :
    ∀ x y, ‖x‖ = ‖y‖ → V x = V y := by
  obtain ⟨f,_,he⟩ := hr
  apply (Function.isRadial_iff_comp_linearIsometryEquiv V).mpr
  intro g
  refine Measure.eq_of_ae_eq (μ:=volume) ?_ (hc.comp g.continuous) hc
  filter_upwards [he,g.measurePreserving.quasiMeasurePreserving.ae he] with x hx hx'
  change V (g x) = V x
  change V (g x) = f ‖g x‖ at hx'
  rw [g.norm_map] at hx'
  exact hx'.trans hx.symm

private theorem seq_field {N : ℕ} {p : ℝ} (hp : 0 < p)
    (u V : EuclideanSpace ℝ (Fin N) → ℝ)
    (hV : Continuous V) (hVr : ∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ V =ᵐ[volume] fun x => f ‖x‖)
    (hVp : ∀ x, 0<V x) (hB : ∃ b, ∀ x, V x ≤ b)
    (hu : ∀ x, u x=min ((V x)^(1/(2-p))) 1)
    (hi : Integrable (fun x => |u x|^p) volume)
    (he : ∀ x, V x = ∫ y : EuclideanSpace ℝ (Fin N),
      (if x-y=0 then 0 else Real.Gamma (((N : ℝ)-2)/2) /
        (Real.pi^((N : ℝ)/2)*(2 : ℝ)^(2:ℝ)*Real.Gamma ((2:ℝ)/2)) * ‖x-y‖^((2:ℝ)-(N:ℝ))) * |u y|^p) :
    field N p V := by
  have eq (x) : min ((V x)^(p/(2-p))) 1 = |u x|^p := by
    have h0 := Real.rpow_pos_of_pos (hVp x) (1/(2-p))
    have h1 : ((V x)^(1/(2-p)))^p = (V x)^(p/(2-p)) := by
      rw [←Real.rpow_mul (hVp x).le]; congr 1; ring
    rw [hu x,abs_of_pos (lt_min h0 zero_lt_one),←h1]
    rcases le_total ((V x)^(1/(2-p))) 1 with h|h
    · rw [min_eq_left h,min_eq_left (Real.rpow_le_one h0.le h hp.le)]
    · rw [min_eq_right h,min_eq_right (Real.one_le_rpow h hp.le),Real.one_rpow]
  refine ⟨hV,seq_radial hV hVr,fun x => (hVp x).le,hB,⟨0,(hVp 0).ne'⟩,?_,?_⟩
  · exact hi.congr (ae_of_all _ fun x => (eq x).symm)
  · intro x
    refine (he x).trans ?_
    apply integral_congr_ae
    exact ae_of_all _ fun y => congrArg (fun z : ℝ =>
      (if x-y=0 then 0 else Real.Gamma (((N : ℝ)-2)/2) /
        (Real.pi^((N : ℝ)/2)*(2 : ℝ)^(2:ℝ)*Real.Gamma ((2:ℝ)/2)) * ‖x-y‖^((2:ℝ)-(N:ℝ))) * z) (eq y).symm

open TfcTf000
open TfcTf000.RadialBoundary HardCap

private def seqInfo {N : ℕ} (p : ℝ) (u V : Profile N) : Prop :=
  let a : Parameters := ⟨N,2,p,0⟩
  let J := ∫ x, max (V x-1) 0 ∂lebesgue N
  let feasible := fun (w : Profile N) => MemLp w 2 (lebesgue N) ∧
    (∀ᵐ x ∂lebesgue N, |w x| ≤ 1) ∧ NonzeroAE w ∧
    (N:ℝ)*massL2 w/2-((N:ℝ)+2)*interaction a w/(2*p)=0
  Continuous u ∧ Continuous V ∧ centerData u ∧ centerData V ∧
    Tendsto u (cocompact (Space N)) (𝓝 0) ∧ Tendsto V (cocompact (Space N)) (𝓝 0) ∧
    u 0 = 1 ∧ (∀ x, 0 < u x ∧ u x ≤ 1 ∧ 0 < V x ∧ u x=min ((V x)^(1/(2-p))) 1 ∧
      V x=potential a u x) ∧
    0 < J ∧ J=((N:ℝ)*(p-1)-2)/((N:ℝ)+2)*massL2 u ∧
    interaction a u=(N:ℝ)*p/((N:ℝ)+2)*massL2 u ∧
    (feasible u ∧ ∀ w, feasible w →
      massL2 u/2-interaction a u/(2*p) ≤ massL2 w/2-interaction a w/(2*p)) ∧ field N p V

private def seqConvs {N : ℕ} (p : ℝ) (q : ℕ → ℝ) (v : ℕ → Profile N)
    (u V : Profile N) : Prop :=
  let a : Parameters := ⟨N,2,p,0⟩
  Tendsto (fun j => eLpNorm (fun x => v j x-u x) (ENNReal.ofReal 2) (lebesgue N)) atTop (𝓝 0) ∧
    Tendsto (fun j => eLpNorm (fun x => (v j x)^p-(u x)^p) (ENNReal.ofReal 1) (lebesgue N)) atTop (𝓝 0) ∧
    TendstoUniformly v u atTop ∧
    TendstoUniformly (fun j x => (v j x)^p) (fun x => (u x)^p) atTop ∧
    TendstoUniformly (fun j => potential a (v j)) V atTop ∧
    Tendsto (fun j => localLq (q j) (v j)) atTop (𝓝 (∫ x, max (V x-1) 0 ∂lebesgue N)) ∧
    Tendsto (fun j => interaction a (v j)) atTop (𝓝 (interaction a u))

private theorem seq_whole {N : ℕ} {p : ℝ} {v : ℕ → Profile N} {q : ℕ → ℝ}
    {u V : Profile N}
    (h : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop →
      ∃ ms : ℕ → ℕ, seqConvs p ((q ∘ ns) ∘ ms) ((v ∘ ns) ∘ ms) u V) :
    seqConvs p q v u V := by
  refine ⟨tendsto_of_subseq_tendsto ?_,tendsto_of_subseq_tendsto ?_,seq_uniform ?_,
    seq_uniform ?_,seq_uniform ?_,tendsto_of_subseq_tendsto ?_,tendsto_of_subseq_tendsto ?_⟩
  all_goals
    intro ns hn
    obtain ⟨ms,h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := h ns hn
    refine ⟨ms,?_⟩
    assumption

private theorem seq_ground {N : ℕ} {p q : ℝ} (hn : 1≤N) (haN : (2:ℝ)<N)
    (hp : 1+2/(N:ℝ)<p) (hq : 2*N*p/((N:ℝ)+2)<q) {g : Profile N}
    (h : frozenGround N 2 p q g) : IsGroundState ⟨N,2,p,q⟩ g := by
  let a : Parameters := ⟨N,2,p,q⟩
  have hn0 : 0<(N:ℝ) := zero_lt_two.trans haN
  have har : a.IsAdmissible := ⟨hn,zero_lt_two,haN,
    by change ((N:ℝ)+2)/N<p; simpa [add_div,hn0.ne'] using hp,hq⟩
  obtain ⟨⟨h2,hq',hnz,hP⟩,hnn,he,hmin⟩ := h
  refine ⟨har,⟨⟨h2,hq'⟩,hnn,hnz,he⟩,⟨⟨h2,hq'⟩,hnz,?_⟩,?_⟩
  · rw [pohozaev_eq_localEnergy]; exact hP
  · intro w hw
    apply hmin w
    exact ⟨hw.1.1,hw.1.2,hw.2.1,(pohozaev_eq_localEnergy a w).symm.trans hw.2.2⟩

/- At the Newton exponent the compactness argument only needs α < N.
Use the centered representatives already chosen for the whole sequence. -/
set_option maxHeartbeats 1000000 in
private theorem seq_extract {N : ℕ} {p : ℝ} (hn : 1 ≤ N) (haN : (2:ℝ)<N)
    (hp : 1+2/(N:ℝ)<p) (hp2 : p<2) {q : ℕ → ℝ} {v : ℕ → Profile N}
    (hq : Tendsto q atTop atTop) (hg : ∀ j, IsGroundState ⟨N,2,p,q j⟩ (v j))
    (hc : ∀ j, Continuous (v j)) (hr : ∀ j, centerData (v j))
    (hpos : ∀ j x, 0<v j x) (hpeak : Tendsto (fun j => v j 0) atTop (𝓝 1)) :
    ∃ (s : ℕ → ℕ) (u V : Profile N), seqInfo p u V ∧ seqConvs p (q ∘ s) (v ∘ s) u V := by
  have ha : (0:ℝ)<2 := zero_lt_two
  have hp0 : 0 < p := by
    have hn0 : (0:ℝ)<N := ha.trans haN
    linarith [div_pos ha hn0]
  have hw j := centered_witness (hg j).isSolution.2.1 (hr j)
  have hb := eventual_cap hn ha haN hp hp2 hq hg 1 zero_lt_one
  have hb2 : ∀ᶠ j in atTop, ∀ᵐ x ∂lebesgue N, v j x≤2 := by simpa only [one_add_one_eq_two] using hb
  obtain ⟨s,F,hs,_,_,ht⟩ := radial_ae_subsequence hn hw (fun j => (hg j).isSolution.2.1) hb2
  obtain ⟨G,hG,hbG⟩ := integrable_envelope hn ha haN hp hp2 hq hg hw
  let vs := v ∘ s
  let qs := q ∘ s
  have hqs := hq.comp hs.tendsto_atTop
  have hgs (j : ℕ) : IsGroundState ⟨N,2,p,qs j⟩ (vs j) := hg (s j)
  have hcs (j : ℕ) : Continuous (vs j) := hc (s j)
  have hrs (j : ℕ) : centerData (vs j) := hr (s j)
  have hps (j : ℕ) (x : Space N) : 0<vs j x := hpos _ _
  have hM : 0 ≤ (2:ℝ)^p := by positivity
  obtain ⟨hs2,hs1,hf⟩ := norm_and_field hn ha haN hp0 (v:=vs) (u:=fun x => F ‖x‖) hG
    (fun j => (hcs j).aestronglyMeasurable) ht (hs.tendsto_atTop.eventually hbG) hM (by
      filter_upwards [hs.tendsto_atTop.eventually hb2] with j hj
      filter_upwards [hj] with x hx
      rw [abs_of_pos (hps j x)]
      exact Real.rpow_le_rpow (hps j x).le hx hp0.le)
  obtain ⟨u,V,he,hV,hu,hu0,hl,hul,hrl,hfl⟩ :=
    identify_profile hn ha haN hp hp2 (q:=qs) (v:=vs) (u₀:=fun x => F ‖x‖)
      hqs hgs hcs hps ht (hpeak.comp hs.tendsto_atTop) hf
  obtain ⟨hcent,hcV,hudec,hdec,hnnu,hcap,hVp⟩ :=
    limit_geometry hn ha haN hp hp2 hqs hgs hcs hps hrs hu hu0 hl hul hfl
  have hws j := centered_witness (hgs j).isSolution.2.1 (hrs j)
  have hnnV x := (hVp x).le
  have hca x : |u x|≤1 := by rw [abs_of_nonneg (hnnu x)]; exact hcap x
  obtain ⟨hJ,hJp,hJr,hD,hDr,hL2,hnz,hbal,hmin⟩ :=
    limit_energy hn ha haN hp hp2 hqs hgs hws hcs hu hV hu0 hul hfl hnnV hl
  obtain ⟨hi,_⟩ := limit_density_tail hn ha haN hp hp2 hqs hgs hws hu hnnu hul
  obtain ⟨Q,C,hB⟩ := field_uniform hn ha haN hp hp2
  have hVB x : V x ≤ C := le_of_tendsto (hfl.tendsto_at x)
    ((hqs.eventually_ge_atTop Q).mono fun j hj => (le_abs_self _).trans (hB _ hj _ (hgs j) x))
  have hfV := seq_field hp0 u V hV hcV hVp ⟨C,hVB⟩ (fun x => (hl x).1) hi (fun x => (hl x).2)
  refine ⟨s,u,V,⟨hu,hV,hcent,hcV,hudec,hdec,hu0,
      fun x => ⟨?_,hcap x,hVp x,(hl x).1,(hl x).2⟩,
      hJp,hJr,hDr,⟨⟨hL2,ae_of_all _ hca,hnz,hbal⟩,?_⟩,hfV⟩,?_,?_,hul,hrl,hfl,hJ,hD⟩
  · rw [(hl x).1]; exact lt_min (Real.rpow_pos_of_pos (hVp x) _) zero_lt_one
  · intro w hw'
    exact hmin w hw'.1 hw'.2.1 hw'.2.2.1 hw'.2.2.2
  · apply hs2.congr'
    exact Eventually.of_forall fun j => eLpNorm_congr_ae (he.mono fun x hx => by simp only [hx, vs])
  · apply hs1.congr'
    refine Eventually.of_forall fun j => eLpNorm_congr_ae ?_
    filter_upwards [he] with x hx
    change |vs j x|^p-|F ‖x‖|^p=(vs j x)^p-(u x)^p
    rw [←hx,abs_of_pos (hps j x),abs_of_nonneg (hnnu x)]

set_option maxHeartbeats 1500000 in
theorem seq_limit {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (hp : 1+2/(N:ℝ)<p) (hp2 : p<2)
    (huniq : ∀ V W, field N p V → field N p W → V=W) :
    let α : ℝ := 2; let X := EuclideanSpace ℝ (Fin N);
    let k := fun z : X => if z=0 then 0 else Real.Gamma (((N : ℝ)-α)/2) /
      (Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2)) * ‖z‖^(α-(N : ℝ));
    let pot := fun (u : X → ℝ) (x : X) => ∫ y : X, k (x-y)*|u y|^p;
    let A := fun (u : X → ℝ) => ∫ x : X, |u x|^2;
    let D := fun (u : X → ℝ) => ∫ x : X, pot u x*|u x|^p;
    let feasible := fun (u : X → ℝ) => MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ (∀ᵐ x ∂MeasureTheory.volume, |u x| ≤ 1) ∧
      ¬(u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ (N : ℝ)*A u/2-((N : ℝ)+α)*D u/(2*p)=0;
    let capMin := fun (u : X → ℝ) => feasible u ∧ ∀ w, feasible w →
      A u/2-D u/(2*p) ≤ A w/2-D w/(2*p);
    let centered := fun (u : X → ℝ) => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x=f ‖x‖);
    let tend := fun (v : ℕ → ℝ) (a : ℝ) => Filter.Tendsto v Filter.atTop (nhds a);
    let strong := fun (s : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) =>
      Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun x => v j x-b x) (ENNReal.ofReal s) MeasureTheory.volume) Filter.atTop (nhds 0);
    ∀ (q : ℕ → ℝ) (g : ℕ → X → ℝ), Filter.Tendsto q Filter.atTop Filter.atTop →
    (∀ j, 2*(N : ℝ)*p/((N : ℝ)+α) < q j ∧ frozenGround N α p (q j) (g j)) →
    ∃ (z : ℕ → X) (v : ℕ → X → ℝ), (∀ j, (∀ᵐ x ∂MeasureTheory.volume, v j x=g j (x+z j)) ∧
      Continuous (v j) ∧ centered (v j)) ∧
    let s : ℕ → ℕ := id; ∃ (u V : X → ℝ), let g' := fun j => v (s j);
    let ρ := fun (x : X) => (u x)^p;
    let ρj := fun (j : ℕ) (x : X) => (g' j x)^p;
    let J := ∫ x : X, max (V x-1) 0;
    let H := (N : ℝ)*(p-1)-α;
    Continuous u ∧ Continuous V ∧ centered u ∧ centered V ∧
    Filter.Tendsto u (Filter.cocompact X) (nhds 0) ∧ Filter.Tendsto V (Filter.cocompact X) (nhds 0) ∧
    u 0=1 ∧ (∀ x, 0 < u x ∧ u x ≤ 1 ∧ 0 < V x ∧ u x=min ((V x)^(1/(2-p))) 1 ∧ V x=pot u x) ∧
    strong 2 g' u ∧ strong 1 ρj ρ ∧ TendstoUniformly g' u Filter.atTop ∧
    TendstoUniformly ρj ρ Filter.atTop ∧ TendstoUniformly (fun j => pot (g' j)) V Filter.atTop ∧
    tend (fun j => ∫ x : X, |g' j x|^(q (s j))) J ∧ 0 < J ∧ J=H/((N : ℝ)+α)*A u ∧
    tend (fun j => D (g' j)) (D u) ∧ D u=(N : ℝ)*p/((N : ℝ)+α)*A u ∧ capMin u ∧ field N p V := by
  classical
  intro α X k pot A D feasible capMin centered tend strong q g hq hg
  have hn : 1≤N := by omega
  have haN : (2:ℝ)<N := by exact_mod_cast (show 2<N by omega)
  choose z v shift hc rad ground pos peak using fun j =>
    centered_ground (seq_ground hn haN hp (hg j).1 (hg j).2) hp2
  have hpeak := centered_peak_converges hn zero_lt_two haN hp hp2 hq ground hc peak
  refine ⟨z,v,fun j => ⟨shift j,hc j,rad j⟩,?_⟩
  obtain ⟨_,u,V,hinfo,_⟩ := seq_extract hn haN hp hp2 hq ground hc rad pos hpeak
  obtain ⟨hu,hV,hcu,hcV,hdu,hdV,hu0,huV,hJp,hJr,hDr,hmin,hf⟩ := hinfo
  have hconv : seqConvs p q v u V := by
    apply seq_whole
    intro ns hns
    obtain ⟨ms,t,W,hinfo',hc'⟩ := seq_extract hn haN hp hp2 (q:=q ∘ ns) (v:=v ∘ ns)
      (hq.comp hns) (fun j => ground (ns j)) (fun j => hc (ns j)) (fun j => rad (ns j))
      (fun j => pos (ns j)) (hpeak.comp hns)
    obtain ⟨_,_,_,_,_,_,_,htW,_,_,_,_,hf'⟩ := hinfo'
    have e : W=V := huniq W V hf' hf
    have et : t=u := by
      funext x
      rw [(htW x).2.2.2.1, (huV x).2.2.2.1,e]
    subst W
    subst t
    exact ⟨ms,hc'⟩
  obtain ⟨h2,h1,hul,hrl,hfl,hJ,hD⟩ := hconv
  exact ⟨u,V,hu,hV,hcu,hcV,hdu,hdV,hu0,huV,h2,h1,hul,hrl,hfl,hJ,hJp,hJr,hD,hDr,hmin,hf⟩

end T25
end

open TfcTf000.NewtonRepresentation
open Set
noncomputable section
open TfcTf000
namespace T25

theorem powers {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (hp : 1+2/(N:ℝ) < p) (hp2 : p < 2) :
    0 < (N:ℝ)-2 ∧ 1 < p/(2-p) ∧ 4 < ((N:ℝ)-2)*(p/(2-p)-1) ∧
      1/(p/(2-p)+1) < ((N:ℝ)-2)/(2*N) := by
  have hn : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hn' : 0 < (N:ℝ) := by linarith
  have hden := sub_pos.mpr hp2
  have hnp := (div_lt_iff₀ hn').mp (show 2/(N:ℝ) < p-1 by linarith)
  have hp1 : 1 < p := by linarith [show 0 < 2/(N:ℝ) by positivity]
  refine ⟨by linarith, (lt_div_iff₀ hden).mpr (by linarith), ?_, ?_⟩
  · field_simp
    nlinarith
  · rw [show p/(2-p)+1=2/(2-p) by field_simp;ring]
    field_simp
    nlinarith

theorem ray_unique {N : ℕ} {K : ℝ} (hN : 3 ≤ N) (hM : 0 < (N:ℝ)-2)
    (hk : 1 < K) (hkm : 4 < ((N:ℝ)-2)*(K-1))
    (hsup : 1/(K+1) < ((N:ℝ)-2)/(2*N)) {U V : ℝ → ℝ}
    (hu : Orbit N K U) (hv : Orbit N K V) : ∀ r, 0 ≤ r → U r=V r := by
  have hk' := zero_lt_one.trans hk
  obtain ⟨R,hR,hru⟩ := hu.contact hN hk' hsup
  obtain ⟨S,hS,hsv⟩ := hv.contact hN hk' hsup
  obtain ⟨b,hb⟩ := hu.exterior hN hk' hR hru
  obtain ⟨c,hc⟩ := hv.exterior hN hk' hS hsv
  obtain ⟨rfl,hext⟩ := hb.match_exterior hc hM hk hkm
  intro r hr
  rcases le_total r R with hi | ho
  · exact hu.eq_inner hv hN hk' hR hru hsv r ⟨hr,hi⟩
  exact hext r ho

theorem ray_value {N : ℕ} {p : ℝ} {V : Profile N} (hV : field N p V)
    (θ : UnitSphere N) (x : Space N) : V x = V (‖x‖ • θ.val) := by
  apply hV.2.1
  have hu : ‖θ.val‖ = 1 := by simp
  rw [norm_smul,hu,mul_one,Real.norm_of_nonneg (norm_nonneg _)]

theorem unique_field {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (hp : 1+2/(N:ℝ)<p) (hp2 : p<2)
    (θ : UnitSphere N) : ∀ U V, field N p U → field N p V → U=V := by
  intro U V hu hv
  obtain ⟨hm,hk,hkm,hs⟩ := powers hN hp hp2
  have he := ray_unique hN hm hk hkm hs (orbit_of_field hN hp hp2 hu θ)
    (orbit_of_field hN hp hp2 hv θ)
  funext x
  rw [ray_value hu θ x,ray_value hv θ x]
  exact he _ (norm_nonneg _)

theorem contact_sphere {N : ℕ} {p : ℝ} (hN : 3 ≤ N) (hp : 1+2/(N:ℝ)<p) (hp2 : p<2)
    (θ : UnitSphere N) {V : Profile N} (hV : field N p V) :
    ∃ R : ℝ, 0 < R ∧ ∀ x : Space N,
      (‖x‖=R ↔ V x=1) ∧ (‖x‖<R ↔ 1<V x) ∧ (R<‖x‖ ↔ V x<1) := by
  obtain ⟨-,hk,-,hs⟩ := powers hN hp hp2
  have ho := orbit_of_field hN hp hp2 hV θ
  obtain ⟨R,hr,he⟩ := ho.contact hN (zero_lt_one.trans hk) hs
  refine ⟨R,hr,fun x => ?_⟩
  rw [ray_value hV θ x,← he]
  exact ⟨(ho.decr.injOn.eq_iff (norm_nonneg x) hr.le).symm,
    (ho.decr.lt_iff_gt hr.le (norm_nonneg x)).symm,
    (ho.decr.lt_iff_gt (norm_nonneg x) hr.le).symm⟩

end T25
end
open MeasureTheory in
set_option maxHeartbeats 1500000 in
theorem Conjectures.Tfc.Tf025 : (by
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
    ∀ (N : ℕ) (p : ℝ), 3 ≤ N → 1+2/(N : ℝ) < p → p < 2 → let α : ℝ := 2; let X := EuclideanSpace ℝ (Fin N);
    let k := fun z : X => if z=0 then 0 else Real.Gamma (((N : ℝ)-α)/2) /
      (Real.pi^((N : ℝ)/2)*(2 : ℝ)^α*Real.Gamma (α/2)) * ‖z‖^(α-(N : ℝ));
    let pot := fun (u : X → ℝ) (x : X) => ∫ y : X, k (x-y)*|u y|^p;
    let A := fun (u : X → ℝ) => ∫ x : X, |u x|^2;
    let D := fun (u : X → ℝ) => ∫ x : X, pot u x*|u x|^p;
    let feasible := fun (u : X → ℝ) => MeasureTheory.MemLp u 2 MeasureTheory.volume ∧ (∀ᵐ x ∂MeasureTheory.volume, |u x| ≤ 1) ∧
      ¬(u =ᵐ[MeasureTheory.volume] (fun _ => 0)) ∧ (N : ℝ)*A u/2-((N : ℝ)+α)*D u/(2*p)=0;
    let capMin := fun (u : X → ℝ) => feasible u ∧ ∀ w, feasible w →
      A u/2-D u/(2*p) ≤ A w/2-D w/(2*p);
    let centered := fun (u : X → ℝ) => ∃ f : ℝ → ℝ, AntitoneOn f (Set.Ici 0) ∧ (∀ᵐ x ∂MeasureTheory.volume, u x=f ‖x‖);
    let tend := fun (v : ℕ → ℝ) (a : ℝ) => Filter.Tendsto v Filter.atTop (nhds a);
    let strong := fun (s : ℝ) (v : ℕ → X → ℝ) (b : X → ℝ) =>
      Filter.Tendsto (fun j => MeasureTheory.eLpNorm (fun x => v j x-b x) (ENNReal.ofReal s) MeasureTheory.volume) Filter.atTop (nhds 0);
    let radial := fun (V : X → ℝ) => ∀ x y : X, ‖x‖=‖y‖ → V x=V y;
    let K := p/(2-p);
    let src := fun (V : X → ℝ) (x : X) => min ((V x)^K) 1;
    let field := fun (V : X → ℝ) => Continuous V ∧ radial V ∧ (∀ x, 0 ≤ V x) ∧
      (∃ b : ℝ, ∀ x, V x ≤ b) ∧ (∃ x, V x≠0) ∧ MeasureTheory.Integrable (src V) MeasureTheory.volume ∧
      (∀ x, V x=∫ y : X, k (x-y)*src V y);
    (∀ V W, field V → field W → V=W) ∧
    (∀ V, field V → (∃ R : ℝ, 0 < R ∧ ∀ x : X, (‖x‖=R ↔ V x=1) ∧ (‖x‖<R ↔ 1<V x) ∧ (R<‖x‖ ↔ V x<1)) ∧
      ∀ h : X → ℝ, Continuous h → radial h →
      (∃ b : ℝ, ∀ x, (1+‖x‖^2)^(((N : ℝ)-2)/2)*|h x| ≤ b) →
      (∀ x, h x=∫ y : X, k (x-y)*(if V y<1 then K*(V y)^(K-1) else 0)*h y) → h=0) ∧
    ∀ (q : ℕ → ℝ) (g : ℕ → X → ℝ), Filter.Tendsto q Filter.atTop Filter.atTop →
    (∀ j, 2*(N : ℝ)*p/((N : ℝ)+α) < q j ∧ target N α p (q j) (g j)) →
    ∃ (z : ℕ → X) (v : ℕ → X → ℝ), (∀ j, (∀ᵐ x ∂MeasureTheory.volume, v j x=g j (x+z j)) ∧
      Continuous (v j) ∧ centered (v j)) ∧
    let s : ℕ → ℕ := id; ∃ (u V : X → ℝ), let g' := fun j => v (s j);
    let ρ := fun (x : X) => (u x)^p;
    let ρj := fun (j : ℕ) (x : X) => (g' j x)^p;
    let J := ∫ x : X, max (V x-1) 0;
    let H := (N : ℝ)*(p-1)-α;
    Continuous u ∧ Continuous V ∧ centered u ∧ centered V ∧
    Filter.Tendsto u (Filter.cocompact X) (nhds 0) ∧ Filter.Tendsto V (Filter.cocompact X) (nhds 0) ∧
    u 0=1 ∧ (∀ x, 0 < u x ∧ u x ≤ 1 ∧ 0 < V x ∧ u x=min ((V x)^(1/(2-p))) 1 ∧ V x=pot u x) ∧
    strong 2 g' u ∧ strong 1 ρj ρ ∧ TendstoUniformly g' u Filter.atTop ∧
    TendstoUniformly ρj ρ Filter.atTop ∧ TendstoUniformly (fun j => pot (g' j)) V Filter.atTop ∧
    tend (fun j => ∫ x : X, |g' j x|^(q (s j))) J ∧ 0 < J ∧ J=H/((N : ℝ)+α)*A u ∧
    tend (fun j => D (g' j)) (D u) ∧ D u=(N : ℝ)*p/((N : ℝ)+α)*A u ∧ capMin u ∧ field V) := by
  intro target N p hN hp hp2
  let θ : TfcTf000.NewtonRepresentation.UnitSphere N :=
    ⟨EuclideanSpace.single (⟨0,by omega⟩ : Fin N) (1:ℝ),by simp⟩
  have hu := T25.unique_field hN hp hp2 θ
  refine ⟨hu,?_,T25.seq_limit hN hp hp2 hu⟩
  intro V hv
  refine ⟨T25.contact_sphere hN hp hp2 θ hv,?_⟩
  obtain ⟨-,hk,hkm,hs⟩ := T25.powers hN hp hp2
  intro H hc hr hb he
  exact T25.kernel_zero hN hp hp2 (V := V) hv θ hk hkm hs hc hr hb he
