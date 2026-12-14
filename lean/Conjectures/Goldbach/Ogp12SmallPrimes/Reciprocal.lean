import Conjectures.Goldbach.Ogp12SmallPrimes.Pair

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform

open NumberField Complex Metric Set Filter Topology Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
open CMGold MaynardIdealAnalytic MaynardRiesz MaynardHeckeBoundary MaynardFiniteRay
open OAI.LargePrimeGaps
open scoped Classical nonZeroDivisors
noncomputable section

private theorem exists_normalizedLog_on_ball {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) R))
    (hg0 : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0) :
    ∃ J : ℂ → ℂ, J 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) R, HasDerivAt J (logDeriv g z) z) ∧
      (∀ z ∈ ball (0 : ℂ) R, (J z).re = Real.log ‖g z‖ - Real.log ‖g 0‖) := by
  let U : Set ℂ := ball 0 R
  have hLog : DifferentiableOn ℂ (logDeriv g) U := by
    intro z hz
    change DifferentiableWithinAt ℂ (fun w => deriv g w / g w) U z
    exact ((hg z hz).deriv.differentiableAt.div (hg z hz).differentiableAt
      (hg0 z hz)).differentiableWithinAt
  obtain ⟨J, hJ0, hJ⟩ := hLog.isExactOn_ball.with_val_at 0 0
  refine ⟨J, hJ0, hJ, ?_⟩
  let k : ℂ → ℂ := fun z => exp (-J z) * g z
  have hk (z : ℂ) (hz : z ∈ U) : HasDerivAt k 0 z := by
    have hD := (hJ z hz).neg.cexp.mul (hg z hz).differentiableAt.hasDerivAt
    convert! hD using 1
    simp only [logDeriv_apply]
    field_simp [hg0 z hz]
    norm_num
  have hc : (0 : ℂ) ∈ U := mem_ball_self hR
  have hConst : EqOn k (fun _ => g 0) U := by
    refine isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
      (fun z hz => (hk z hz).differentiableAt.differentiableWithinAt) (differentiableOn_const (g 0))
      ?_ hc (by simp [k, hJ0])
    intro z hz
    rw [(hk z hz).deriv, deriv_const]
  intro z hz
  have hAt := hConst hz
  change exp (-J z) * g z = g 0 at hAt
  have hExp : exp (J z) * g 0 = g z := by
    rw [← hAt, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have hNorm := congrArg norm hExp
  rw [norm_mul, norm_exp] at hNorm
  have hLn := congrArg Real.log hNorm
  rw [Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr (hg0 0 hc)), Real.log_exp] at hLn
  linarith

private theorem harnack {F : ℂ → ℂ} {r A D T : ℝ} {c w : ℂ}
    (hr : 0 < r) (ha : 1 ≤ A) (hd : 1 ≤ D) (ht : 1 ≤ T)
    (hf : ∀ z ∈ ball c (100*r), AnalyticAt ℂ F z ∧ F z ≠ 0 ∧ ‖F z‖ ≤ D * T ^ 4)
    (hc : ‖F c‖⁻¹ ≤ A) (hw : dist w c ≤ 2*r) :
    ‖F w‖⁻¹ ≤ 2*A^2*D*T^(1/2 : ℝ) := by
  let f := fun z : ℂ => F (c+z)
  have hr' : 0 < 100*r := by positivity
  have hb (z : ℂ) (hz : z ∈ ball 0 (100*r)) : c+z ∈ ball c (100*r) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left]; exact mem_ball_zero_iff.mp hz
  have han : AnalyticOnNhd ℂ f (ball 0 (100*r)) := fun z hz => (hf _ (hb z hz)).1.comp
    (analyticAt_const.add analyticAt_id)
  have hn (z : ℂ) (hz : z ∈ ball 0 (100*r)) : f z ≠ 0 := (hf _ (hb z hz)).2.1
  obtain ⟨J,hJ,hdiff,hlog⟩ := exists_normalizedLog_on_ball hr' han hn
  have h0 : 0 < ‖f 0‖ := norm_pos_iff.mpr (hn _ (mem_ball_self hr'))
  have hc' : ‖f 0‖⁻¹ ≤ A := by simpa [f] using hc
  have ha0 := zero_lt_one.trans_le ha
  have hd0 := zero_lt_one.trans_le hd
  have ht0 := zero_lt_one.trans_le ht
  let B := 2 * A * D
  have hB : 1 < B := one_lt_mul_of_lt_of_le (by linarith) hd
  have hB0 := zero_lt_one.trans hB
  let L := Real.log (B*T^4)
  have hL : 0 < L := Real.log_pos (one_lt_mul_of_lt_of_le hB (one_le_pow₀ ht))
  have hmap : MapsTo J (ball 0 (100*r)) {z | z.re ≤ L} := by
    intro z hz
    change (J z).re ≤ L
    rw [hlog z hz, ← Real.log_div (norm_ne_zero_iff.mpr (hn z hz)) h0.ne']
    apply Real.log_le_log (div_pos (norm_pos_iff.mpr (hn z hz)) h0)
    rw [div_eq_mul_inv]
    exact (mul_le_mul (hf _ (hb z hz)).2.2 hc' (by positivity) (by positivity)).trans
      (by unfold B; nlinarith only [show 0 ≤ A * D * T^4 by positivity])
  let z := w-c
  have hzn : ‖z‖ ≤ 2*r := by rwa [dist_eq_norm] at hw
  have hz : z ∈ ball 0 (100*r) := mem_ball_zero_iff.mpr (by linarith)
  have hj := borelCaratheodory_zero hL (fun u hu => (hdiff u hu).differentiableAt.differentiableWithinAt)
    hmap hr' hz hJ
  have hj' : ‖J z‖ ≤ (1/8)*L := by
    apply hj.trans
    rw [div_le_iff₀ (by linarith : 0 < 100*r - ‖z‖)]
    nlinarith only [mul_le_mul_of_nonneg_left hzn hL.le, mul_pos hr hL]
  have hlow := (Complex.abs_re_le_norm (J z)).trans hj'
  rw [hlog z hz] at hlow
  have hlog' : Real.log ‖f z‖⁻¹ ≤ Real.log ‖f 0‖⁻¹ + Real.log B + (1/2) * Real.log T := by
    unfold L at hlow
    rw [Real.log_mul hB0.ne' (by positivity),Real.log_pow] at hlow
    rw [Real.log_inv,Real.log_inv]
    norm_num at hlow
    linarith [(abs_le.mp hlow).1,Real.log_nonneg hB.le]
  have he := Real.exp_le_exp.mpr hlog'
  rw [Real.exp_log (inv_pos.mpr (norm_pos_iff.mpr (hn _ hz))),Real.exp_add,Real.exp_add,
    Real.exp_log (inv_pos.mpr h0),Real.exp_log hB0, mul_comm (1/2 : ℝ), ← Real.rpow_def_of_pos ht0] at he
  rw [show f z = F w by simp [f,z]] at he
  exact he.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hB0.le)
    (by positivity : 0 ≤ T^(1/2 : ℝ))).trans_eq (by unfold B; ring))

variable {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ}

theorem abs_inverse {u : ℝ} (hu : 1 < u) : ∃ A : ℝ, 1 ≤ A ∧
    ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) → ∀ s : ℂ, u ≤ s.re →
      ‖qLFunction ξ s‖⁻¹ ≤ A := by
  let A := ∑' n : ℕ, tau n ^ 2 / (n : ℝ) ^ u
  refine ⟨max 1 A,le_max_left ..,?_⟩
  intro K _ _ hk ξ hξ s hs
  have hs' := hu.trans_le hs
  rw [← norm_inv,← LSeries_qMuCoeff_eq_inv hξ hs']
  have hsum := (LSeriesSummable_qMuCoeff hξ hs').norm
  refine (norm_tsum_le_tsum_norm hsum).trans ((hsum.tsum_le_tsum ?_
    (tau_rpow_summable hu 2)).trans (le_max_right _ A))
  intro n
  by_cases hn : n = 0
  · simp [hn,LSeries.term,tau]
  have hn1 : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
  have hn0 := zero_lt_one.trans_le hn1
  rw [LSeries.term_of_ne_zero hn,norm_div,← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hn0]
  exact div_le_div₀ (sq_nonneg _) (norm_Mu_layer K hk hξ n) (by positivity)
    (Real.rpow_le_rpow_of_exponent_le hn1 hs)

def Envelope (ξ : Ideal (𝓞 K) →*₀ ℂ) (δ D : ℝ) : Prop := ∃ F W : ℂ → ℂ,
    (∀ s : ℂ, 1 < s.re → F s = W s * qLFunction ξ s ∧ W s ≠ 0 ∧
      ‖W s‖⁻¹ ≤ 1 + 2 / (s.re - 1)) ∧
    (∀ s : ℂ, 1 - δ < s.re → AnalyticAt ℂ F s ∧ F s ≠ 0 ∧ AnalyticAt ℂ W s ∧ ‖W s‖ ≤ 1) ∧
    (∀ s : ℂ, 1 - δ < s.re → s.re ≤ 3 → ‖F s‖ ≤ D * (‖s‖ + 2) ^ 4)

theorem envelope_control {δ : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1/2) :
    ∃ C : ℕ → ℝ, (∀ n, 0 < C n) ∧ ∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K = 2 → ∀ ξ : Ideal (𝓞 K) →*₀ ℂ, (∀ I, ‖ξ I‖ ≤ 1) →
        ∀ D : ℝ, 1 ≤ D → Envelope ξ δ D → InverseControl ξ C D := by
  let r := δ / 200
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1/4 := by unfold r; linarith
  obtain ⟨B,hB,hcoe⟩ := abs_inverse (show 1 < 1+r by linarith)
  let A := (1+2/r)*B
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (by positivity)) hB
  have hA0 := zero_lt_one.trans_le hA
  let R := 2 * A^2 * 4^4 * 16
  have hR : 0 < R := by unfold R; positivity
  refine ⟨fun n => (n.factorial : ℝ) * R / r^n,fun n => by positivity,?_⟩
  rintro K _ _ hk ξ hξ D hd ⟨F,W,he,hf,hg⟩
  have hd0 := zero_lt_one.trans_le hd
  let G := fun z : ℂ => W z / F z / (z*(z+1))
  have hana (z : ℂ) (hz : 1 - δ < z.re) : AnalyticAt ℂ G z := by
    obtain ⟨h₁,h₂,h₃,_⟩ := hf z hz
    have hz0 := Complex.ne_zero_of_re_pos (by linarith : 0 < z.re)
    have hz1 := Complex.ne_zero_of_re_pos (show 0 < (z+1).re by rw [add_re,one_re]; linarith)
    exact ((h₃.div h₁ h₂).div (analyticAt_id.mul (analyticAt_id.add analyticAt_const))
      (mul_ne_zero hz0 hz1))
  refine ⟨G,?_,fun z hz => hana z (by linarith),?_⟩
  · intro s hs
    unfold G invRiesz
    rw [(he s hs).1,← div_div (W s) (W s) (qLFunction ξ s),div_self (he s hs).2.1,one_div]
  intro n σ t hσ hσ'
  let z := (σ : ℂ) + I*t
  let c := z + (r : ℂ)
  let T := |t| + 2
  have hT : 1 ≤ T := by unfold T; linarith [abs_nonneg t]
  have ht0 := zero_lt_one.trans_le hT
  have hz : z.re = σ := by simp [z]
  have hzi : z.im = t := by simp [z]
  have hc : c.re = σ + r := by simp [c,hz]
  have hci : c.im = t := by simp [c,hzi]
  have hcr : 1+r ≤ c.re := by linarith
  have hc1 : 1 < c.re := by linarith
  have hcenter : ‖F c‖⁻¹ ≤ A := by
    rw [(he c hc1).1,norm_mul,mul_inv]
    exact mul_le_mul ((he c hc1).2.2.trans (by gcongr; linarith)) (hcoe K hk ξ hξ c hcr)
      (by positivity) (by positivity)
  have hball (w : ℂ) (hw : w ∈ ball c (100*r)) : AnalyticAt ℂ F w ∧ F w ≠ 0 ∧
      ‖F w‖ ≤ (D * 4^4) * T ^ 4 := by
    rw [mem_ball,dist_eq_norm] at hw
    have hwr := (abs_re_le_norm (w-c)).trans hw.le
    rw [sub_re,hc] at hwr
    have hw1 : 1 - δ < w.re := by unfold r at hwr; linarith [(abs_le.mp hwr).1]
    have hw2 : w.re ≤ 3 := by unfold r at hwr; linarith [(abs_le.mp hwr).2]
    refine ⟨(hf w hw1).1,(hf w hw1).2.1,(hg w hw1 hw2).trans ?_⟩
    have hn := norm_le_abs_re_add_abs_im c
    rw [hci,abs_of_pos (zero_lt_one.trans hc1),hc] at hn
    have hwc : ‖w‖ ≤ ‖w-c‖ + ‖c‖ := by simpa using norm_add_le (w-c) c
    have hwT : ‖w‖ + 2 ≤ 4*T := by unfold T; unfold r at *; linarith [abs_nonneg t]
    rw [mul_assoc,← mul_pow]; gcongr
  have hnear (w : ℂ) (hw : w ∈ closedBall z r) : 1 - δ < w.re := by
    rw [mem_closedBall,dist_eq_norm] at hw
    have hw' := (abs_re_le_norm (w-z)).trans hw
    rw [sub_re,hz] at hw'
    unfold r at hw';linarith [(abs_le.mp hw').1]
  have hdiff : DiffContOnCl ℂ G (ball z r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact fun w hw => (hana w (hnear w hw)).differentiableWithinAt
  have hbound (w : ℂ) (hw : w ∈ sphere z r) : ‖G w‖ ≤ R * D * T^(-(3/2 : ℝ)) := by
    have hw' := sphere_subset_closedBall hw
    have hwc : dist w c ≤ 2*r := by
      have hzc : dist z c = r := by simp [c,dist_eq_norm,abs_of_pos hr]
      exact (dist_triangle w z c).trans (by rw [mem_sphere.mp hw,hzc];linarith)
    have hlo := harnack hr hA (one_le_mul_of_one_le_of_one_le hd (by norm_num : (1:ℝ) ≤ 4^4))
      hT hball hcenter hwc
    obtain ⟨hw0,hw1,hden⟩ := near_line_denominator (show 1 ≤ z.re by rwa [hz]) hr1 hw'
    rw [hzi] at hden
    have hnorm := mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
    have hden' : 1 / (‖w‖ * ‖w+1‖) ≤ 16 / T^2 := by
      apply (div_le_div_iff₀ hnorm (by positivity)).mpr
      unfold T; nlinarith
    unfold G
    rw [norm_div,norm_div,norm_mul,div_eq_mul_inv,← one_div,div_eq_mul_inv]
    calc
      _ ≤ (1 * (2 * A^2 * (D * 4^4) * T^(1/2 : ℝ))) * (16 / T^2) := by
        have hwW := (hf w (hnear w hw')).2.2.2
        gcongr
      _ = R * D * T^(-(3/2 : ℝ)) := by
        rw [show -(3/2 : ℝ) = 1/2 - (2 : ℕ) by norm_num,Real.rpow_sub ht0,Real.rpow_natCast]
        unfold R; ring
  exact (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hdiff hbound).trans_eq
    (by dsimp only [T];ring)

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Uniform
