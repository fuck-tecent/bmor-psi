import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Orbit
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.PhaseShift
import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.LowZeta

open Filter Set MeasureTheory Complex
open scoped Topology

noncomputable section
namespace Shift18

private theorem e_add (x y : ℝ) : e (x+y) = e x*e y := by
  unfold e
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem e_mul_inverse (x : ℝ) : e (-x)*e x = 1 := by
  rw [← e_add, neg_add_cancel]
  simp [e]

private theorem phase_lip {x y : ℝ} (h : |x-y| ≤ 1) : ‖e x-e y‖ ≤ 2*|x-y| := by
  have hq : ‖(Complex.I*((x-y:ℝ):ℂ))‖ = |x-y| := by
    rw [norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
  have he : e x-e y = (e (x-y)-1)*e y := by
    rw [sub_mul, one_mul, ← e_add, sub_add_cancel]
  rw [he, norm_mul, e_norm, mul_one]
  exact (Complex.norm_exp_sub_one_le (x := Complex.I*((x-y:ℝ):ℂ)) (by rwa [hq])).trans_eq (by rw [hq])

private theorem reflected_real {G : ℂ → ℂ} (hG : SM23.IsLogGamma G) {x : ℝ} (hx : 0 < x) :
    star (Z (x:ℂ)) = e (2*(SM23.th G (x:ℂ)).re) * Z (x:ℂ) := by
  have h := zeta_reflect hG (z := (x:ℂ)) (by simpa) (by norm_num)
  have hth : (((SM23.th G (x:ℂ)).re:ℝ):ℂ) = SM23.th G (x:ℂ) := by
    apply Complex.ext <;> simp [SM23.th_ofReal_im G hG]
  change star (Z (x:ℂ)) = _ at *
  rw [h, e, Complex.ofReal_mul, Complex.ofReal_ofNat, hth]
  ring_nf

private theorem square_error {G : ℂ → ℂ} (hG : SM23.IsLogGamma G) {x p B H : ℝ}
    {K : ℕ} (hx : 0<x) (hZ : ‖F K (x:ℂ)-Z (x:ℂ)‖ ≤ B)
    (hP : |p-(SM23.th G (x:ℂ)).re| ≤ H) (hH : 2*H ≤ 1) :
    ‖F K (x:ℂ)^2-e (-2*p)*(rho K x:ℂ)‖ ≤
      2*B*‖F K (x:ℂ)‖ + 4*H*rho K x := by
  let f := F K (x:ℂ)
  let w := Z (x:ℂ)
  let t := (SM23.th G (x:ℂ)).re
  have hz : star w = e (2*t)*w := reflected_real hG hx
  have hpabs : |2*t-2*p| ≤ 2*H := by
    rw [show 2*t-2*p = 2*(t-p) by ring, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hP (by norm_num)
  have hs := phase_lip (hpabs.trans hH)
  have hq : ‖e (2*t)*f-star f‖ ≤ 2*B := by
    have he : e (2*t)*f-star f = e (2*t)*(f-w)+star (w-f) := by
      rw [star_sub, hz]; ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, e_norm, one_mul, norm_star, norm_sub_rev w f]
    linarith
  have ht : ‖e (2*p)*f-star f‖ ≤ 2*B+4*H*‖f‖ := by
    rw [show e (2*p)*f-star f = (e (2*p)-e (2*t))*f+(e (2*t)*f-star f) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_sub_rev (e (2*p)) (e (2*t))]
    have h := mul_le_mul_of_nonneg_right (hs.trans (by linarith : 2*|2*t-2*p|≤4*H)) (norm_nonneg f)
    linarith
  have hc : f*star f = (rho K x:ℂ) := by
    unfold rho
    rw [Complex.ofReal_pow, mul_comm]
    exact Complex.conj_mul' f
  have hr : f^2-e (-2*p)*(rho K x:ℂ) = e (-2*p)*f*(e (2*p)*f-star f) := by
    rw [← hc, mul_sub]
    have hh : e (-2*p)*e (2*p) = 1 := by
      simpa only [neg_mul] using e_mul_inverse (2*p)
    rw [show e (-2*p)*f*(e (2*p)*f) = (e (-2*p)*e (2*p))*f^2 by ring, hh, one_mul]
    ring
  change ‖f^2-e (-2*p)*(rho K x:ℂ)‖ ≤ 2*B*‖f‖+4*H*rho K x
  rw [hr, norm_mul, norm_mul, e_norm, one_mul]
  exact (mul_le_mul_of_nonneg_left ht (norm_nonneg f)).trans_eq (by unfold rho f; ring)

private theorem window_support {s y x : ℝ} (hs : |s-y|≤1) (hx : x ∉ Icc (y-7) (y+7)) :
    g (x-s) = 0 := by
  apply g_zero
  have h := abs_sub_le x s y
  by_contra! hbad
  have h' : |x-y| ≤ 7 := by linarith [a_bounds.2]
  exact hx ⟨by linarith [(abs_le.mp h').1], by linarith [(abs_le.mp h').2]⟩

private theorem raw_as_integral (K : ℕ) (s v : ℝ) :
    raw K s v = ∫ x, (g (x-s):ℂ)*e (2*v*x)*F K (x:ℂ)^2 := by
  unfold raw
  apply integral_congr_ae
  filter_upwards with x
  rw [mul_pow, pow_two (e (v*x)), ← e_add]
  have he : v*x+v*x = 2*v*x := by ring
  rw [he]
  ring

private theorem wave_as_integral (K : ℕ) (s ω q : ℝ) :
    e (q+ω*s)*wave (rho K) s ω = ∫ x,
      (g (x-s):ℂ)*e (q+ω*x)*(rho K x:ℂ) := by
  unfold wave
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  push_cast
  rw [show e (q+ω*x) = e (q+ω*s)*e (ω*(x-s)) by rw [←e_add]; congr 1; ring]
  ring

private theorem integral_window {f : ℝ → ℂ} {s y : ℝ} (hs : |s-y|≤1) :
    (∫ x, (g (x-s):ℂ)*f x) = ∫ x in Icc (y-7) (y+7), (g (x-s):ℂ)*f x := by
  rw [← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Icc (y-7) (y+7)
  · rw [indicator_of_mem hx]
  · rw [indicator_of_notMem hx, window_support hs hx, Complex.ofReal_zero, zero_mul]

private theorem rho_continuous (K : ℕ) : Continuous (rho K) :=
  ((F_cont K).comp Complex.continuous_ofReal).norm.pow 2

set_option maxHeartbeats 500000 in
private theorem raw_difference {K : ℕ} {s y v p B H : ℝ} (hs : |s-y|≤1)
    (hB : 0≤B) (hH : 0≤H) (hP : (∫ x in Icc (y-7) (y+7), rho K x) ≤ (Real.log K)^2)
    (hf : ∀ x ∈ Icc (y-7) (y+7),
      ‖F K (x:ℂ)^2-e (p-2*b y*x)*(rho K x:ℂ)‖ ≤ 2*B*‖F K (x:ℂ)‖+4*H*rho K x) :
    |‖raw K s v‖-‖wave (rho K) s (2*v-2*b y)‖| ≤ 14*B+(B+4*H)*(Real.log K)^2 := by
  let U := Icc (y-7) (y+7)
  let ω := 2*v-2*b y
  let α : ℝ → ℂ := fun x => (g (x-s):ℂ)*e (2*v*x)*F K (x:ℂ)^2
  let β : ℝ → ℂ := fun x => (g (x-s):ℂ)*e (p+ω*x)*(rho K x:ℂ)
  have hcon (s₁ : ℝ) : Continuous (fun x : ℝ => e (s₁*x)) := e_cont.comp (continuous_const.mul continuous_id)
  have hwin : Continuous (fun x : ℝ => (g (x-s):ℂ)) :=
    Complex.continuous_ofReal.comp (g_cont.comp (continuous_id.sub continuous_const))
  have hF : Continuous (fun x : ℝ => F K (x:ℂ)) := (F_cont K).comp Complex.continuous_ofReal
  have hα : Continuous α := (hwin.mul (hcon _)).mul (hF.pow 2)
  have hβ : Continuous β := (hwin.mul (e_cont.comp (continuous_const.add (continuous_const.mul
    continuous_id)))).mul (Complex.continuous_ofReal.comp (rho_continuous K))
  have ha : IntegrableOn α U := hα.continuousOn.integrableOn_compact isCompact_Icc
  have hb : IntegrableOn β U := hβ.continuousOn.integrableOn_compact isCompact_Icc
  have heA : raw K s v = ∫ x in U, α x := by
    calc
      _ = (∫ x, α x) := raw_as_integral K s v
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero (f := α)
        (fun x hx => by dsimp only [α]; rw [window_support hs hx, Complex.ofReal_zero, zero_mul, zero_mul])).symm
  have heB : e (p+ω*s)*wave (rho K) s ω = ∫ x in U, β x := by
    calc
      _ = (∫ x, β x) := wave_as_integral K s ω p
      _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero (f := β)
        (fun x hx => by dsimp only [β]; rw [window_support hs hx, Complex.ofReal_zero, zero_mul, zero_mul])).symm
  have heb : ‖wave (rho K) s ω‖ = ‖∫ x in U, β x‖ := by rw [← heB, norm_mul, e_norm, one_mul]
  rw [heA, heb]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← integral_sub ha hb]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hq : IntegrableOn (fun x => rho K x) U := (rho_continuous K).continuousOn.integrableOn_compact isCompact_Icc
  have hconst : IntegrableOn (fun _ : ℝ => B) U := continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  have hsum : IntegrableOn (fun x => B+(B+4*H)*rho K x) U := hconst.add (hq.const_mul _)
  refine (integral_mono_ae (ha.sub hb).norm hsum ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet U from measurableSet_Icc)] with x hx
    have hf' := hf x hx
    have hρ : 0≤rho K x := sq_nonneg _
    have hg : ‖(g (x-s):ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (g_range _).1]
      exact (g_range _).2
    have hph : e (p+ω*x) = e (2*v*x)*e (p-2*b y*x) := by
      rw [← e_add]; congr 1; dsimp [ω]; ring
    have hdiff : α x-β x = (g (x-s):ℂ)*e (2*v*x)*(F K (x:ℂ)^2-e (p-2*b y*x)*(rho K x:ℂ)) := by
      dsimp [α, β]
      rw [hph]; ring
    change ‖α x-β x‖ ≤ _
    rw [hdiff, norm_mul, norm_mul, e_norm, mul_one]
    apply ((mul_le_of_le_one_left (norm_nonneg _) hg).trans hf').trans
    have ht : 2*‖F K (x:ℂ)‖ ≤ 1+rho K x := by unfold rho; nlinarith [sq_nonneg (‖F K (x:ℂ)‖-1)]
    nlinarith [mul_le_mul_of_nonneg_left ht hB]
  · rw [integral_add hconst (hq.const_mul _), integral_const, integral_const_mul]
    have hU : (volume.restrict U).real univ = 14 := by
      simp only [Measure.real, Measure.restrict_apply_univ]
      change volume.real U = 14
      dsimp only [U]
      rw [Real.volume_real_Icc, show y+7-(y-7) = 14 by ring]
      norm_num
    rw [hU, smul_eq_mul]
    have h := mul_le_mul_of_nonneg_left hP (show 0≤B+4*H by linarith)
    linarith

private theorem log_room (C : ℝ) (hC : 0 < C) : ∀ᶠ K : ℕ in atTop,
    C*(K:ℝ)^(-(3:ℝ)/8)*(Real.log K)^3 ≤ 1 := by
  have h := (isLittleO_log_rpow_rpow_atTop (s := (3:ℝ)/8) 3 (by norm_num)).bound
    (show 0 < 1/C by positivity)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually h, ht.eventually (eventually_ge_atTop (1:ℝ)),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (1:ℝ))] with K hk hK hL
  change 1 ≤ Real.log (K:ℝ) at hL
  have hK0 : 0<(K:ℝ) := by linarith
  change ‖Real.log (K:ℝ) ^ (3:ℝ)‖ ≤ (1/C)*‖(K:ℝ)^((3:ℝ)/8)‖ at hk
  rw [Real.rpow_ofNat, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)] at hk
  rw [show (-(3:ℝ)/8) = -(3/8) by ring, Real.rpow_neg hK0.le]
  have h := mul_le_mul_of_nonneg_left hk (show 0 ≤ C*((K:ℝ)^(3/8:ℝ))⁻¹ by positivity)
  refine h.trans_eq ?_
  rw [one_div]
  field_simp [hC.ne', (Real.rpow_pos_of_pos hK0 ((3:ℝ)/8)).ne']

set_option maxHeartbeats 500000 in
/-- The raw near-real test agrees with a Fourier coefficient of the low-height energy. -/
theorem raw_wave (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (d : ℝ) (hd : 0<d) :
    ∀ᶠ K : ℕ in atTop, ∀ c y : ℝ, d*K ≤ y → y ≤ K →
    (∫ x in Icc (y-7) (y+7), rho K x) ≤ (Real.log K)^2 →
    ∀ m ∈ Finset.Icc (2:ℕ) 4, ∀ s : ℝ, |s-y| ≤ 1 →
    |‖raw K s (V G c-l G K/(2*m))‖-‖wave (rho K) s (code G K c y m)‖| ≤ 1/Real.log K := by
  obtain ⟨C,hC,hD⟩ := theta_deriv hG
  obtain ⟨B,hB,hZ⟩ := zeta_approx (d/2) (by positivity)
  let Q : ℝ := 100*(C+25)/d
  have hQ : 0<Q := by dsimp [Q]; positivity
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [log_room (15*B+4*Q) (by positivity),
    ht.eventually (eventually_ge_atTop (100/d)), ht.eventually (eventually_ge_atTop (4*Q)),
    ht.eventually (eventually_ge_atTop (100:ℝ)),
    (Real.tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (1:ℝ))]
    with K hroom hk hQK hK hlog
  change 1 ≤ Real.log (K:ℝ) at hlog
  intro c y hy hy' hmass m _ s hs
  let v := V G c-l G K/(2*(m:ℝ))
  let p := -2*((SM23.th G (y:ℂ)).re-b y*y)
  let B' := B*(K:ℝ)^(-(3:ℝ)/8)
  let H := Q/K
  have hK0 : 0<(K:ℝ) := by linarith
  have hK' : 1 ≤ K := by exact_mod_cast (show (1:ℝ)≤K by linarith)
  have hlog0 : 0 < Real.log K := by linarith
  have hB' : 0≤B' := by dsimp [B']; positivity
  have hH : 0≤H := by dsimp [H]; positivity
  have h100 : 100 ≤ d*(K:ℝ) := by simpa [mul_comm] using (div_le_iff₀ hd).mp hk
  have hy60 : 60 ≤ y := by linarith
  have hh : 2*H ≤ 1 := by
    have h := (div_le_iff₀ hK0).2 (show Q ≤ (1/2)*(K:ℝ) by linarith)
    change 2*(Q/(K:ℝ)) ≤ 1
    linarith
  have hP : ∀ x ∈ Icc (y-7) (y+7),
      ‖F K (x:ℂ)^2-e (p-2*b y*x)*(rho K x:ℂ)‖ ≤
        2*B'*‖F K (x:ℂ)‖+4*H*rho K x := by
    intro x hx
    have hx' : |x-y| ≤ 7 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hW : ‖((x-y:ℝ):ℂ)‖ ≤ 50 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith
    have hZ' : ‖F K (x:ℂ)-Z (x:ℂ)‖ ≤ B' := hZ K (x:ℂ) hK'
      (by simp; linarith [hx.1]) (by simp; linarith [hx.1])
      (by simp; linarith [hx.2]) (by norm_num)
    have hT := increment_bound hG hD hC.le hy60 hW (by norm_num)
    have hT' := (Complex.abs_re_le_norm _).trans hT
    have hp : |((SM23.th G (y:ℂ)).re+b y*(x-y))-(SM23.th G (x:ℂ)).re| ≤ H := by
      rw [show (y:ℂ)+((x-y:ℝ):ℂ) = (x:ℂ) by push_cast; ring] at hT'
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero] at hT'
      rw [abs_sub_comm]
      refine hT'.trans ?_
      have h := div_le_div_of_nonneg_left (show 0 ≤ 50*(C+25) by positivity)
        (show 0 < d*(K:ℝ)/2 by positivity) (show d*(K:ℝ)/2 ≤ y-50 by linarith)
      refine h.trans_eq ?_
      dsimp [H,Q]
      ring
    have hb' := square_error hG (show 0<x by linarith [hx.1]) hZ' hp hh
    rw [show -2*((SM23.th G (y:ℂ)).re+b y*(x-y)) = p-2*b y*x by dsimp [p]; ring] at hb'
    exact hb'
  have heq : code G K c y m = 2*v-2*b y := by unfold code; dsimp [v]; ring
  rw [heq]
  refine (raw_difference hs hB' hH hmass hP).trans ?_
  have hBnd : 14*B'+(B'+4*H)*(Real.log K)^2 ≤ (15*B+4*Q)*(K:ℝ)^(-(3:ℝ)/8)*(Real.log K)^2 := by
    have hH' : H ≤ Q*(K:ℝ)^(-(3:ℝ)/8) := by
      dsimp [H]
      rw [div_eq_mul_inv, ← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) hQ.le
    have hs : 1 ≤ (Real.log K)^2 := by nlinarith
    have h₁ := mul_le_mul_of_nonneg_left hs (show 0≤14*B' by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hH' (sq_nonneg (Real.log K))
    dsimp only [B'] at h₁ ⊢
    nlinarith only [h₁,h₂]
  refine hBnd.trans ?_
  apply (le_div_iff₀ hlog0).2
  rwa [mul_assoc, ← pow_succ]

end Shift18
