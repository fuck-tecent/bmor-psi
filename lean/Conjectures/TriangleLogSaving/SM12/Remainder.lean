import Conjectures.TriangleLogSaving.SM23

open Complex Filter Set
open scoped Topology

noncomputable section

namespace Mesh12

-- This right-half-plane argument is the branch analyticity proof of SM23, p2x_analytic_th.
theorem theta_analytic (G : ℂ → ℂ) (hG : SM23.IsLogGamma G) (z : ℂ)
    (him : |z.im| < 1/2) : AnalyticAt ℂ (SM23.th G) z := by
  have hG' {w : ℂ} (hw : 0 < w.re) : AnalyticAt ℂ G w := by
    have hd : DifferentiableOn ℂ G {v : ℂ | 0 < v.re} :=
      fun v hv => (hG.2 v hv).1.differentiableWithinAt
    exact hd.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw)
  obtain ⟨h₁, h₂⟩ := abs_lt.mp him
  have hp : AnalyticAt ℂ (fun v => G (1/4+Complex.I*v/2)) z := by
    have h : AnalyticAt ℂ G (1/4+Complex.I*z/2) := hG' (by simp; linarith)
    have hh : AnalyticAt ℂ (fun v : ℂ => 1/4+Complex.I*v/2) z := by fun_prop
    exact AnalyticAt.comp (f := fun v : ℂ => 1/4+Complex.I*v/2) (g := G) (x := z) h hh
  have hm : AnalyticAt ℂ (fun v => G (1/4-Complex.I*v/2)) z := by
    have h : AnalyticAt ℂ G (1/4-Complex.I*z/2) := hG' (by simp; linarith)
    have hh : AnalyticAt ℂ (fun v : ℂ => 1/4-Complex.I*v/2) z := by fun_prop
    exact AnalyticAt.comp (f := fun v : ℂ => 1/4-Complex.I*v/2) (g := G) (x := z) h hh
  unfold SM23.th
  exact ((hp.sub hm).div_const).sub ((analyticAt_id.mul analyticAt_const).div_const)

private def scale (z : ℂ) : ℂ := z / (2*(Real.pi:ℂ))
private def offset (K : ℕ) (z : ℂ) : ℂ := (scale z)^(1/2:ℂ) - (K:ℂ)
private def cosNum (p : ℂ) : ℂ := Complex.cos (2*(Real.pi:ℂ)*(p^2-p-1/16))
private def cosDen (p : ℂ) : ℂ := Complex.cos (2*(Real.pi:ℂ)*p)

/-- Multiply out the remainder denominator before continuing the function toward the origin. -/
private def cleared (K : ℕ) (E : ℂ → ℂ) (z : ℂ) : ℂ :=
  (-1:ℂ)^(K-1) * cosNum (offset K z) +
    (scale z)^(1/4:ℂ) * cosDen (offset K z) * E z

private theorem scale_re {z : ℂ} (hz : 0 < z.re) : 0 < (scale z).re := by
  have e : scale z = z * ((((2*Real.pi)⁻¹ : ℝ)):ℂ) := by
    unfold scale
    push_cast
    rw [div_eq_mul_inv]
  rw [e, Complex.re_mul_ofReal]
  exact mul_pos hz (by positivity)

private theorem offset_analytic (K : ℕ) {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (offset K) z :=
  ((analyticAt_id.div_const.cpow analyticAt_const (Or.inl (scale_re hz))).sub analyticAt_const)

private theorem cleared_analytic (K : ℕ) {E : ℂ → ℂ} {z : ℂ} (hz : 0 < z.re)
    (hE : AnalyticAt ℂ E z) : AnalyticAt ℂ (cleared K E) z := by
  have hp := offset_analytic K hz
  have hc : AnalyticAt ℂ (fun z => cosNum (offset K z)) z := by
    unfold cosNum
    apply (Complex.differentiable_cos.analyticAt _).comp
    exact analyticAt_const.mul (((hp.pow 2).sub hp).sub analyticAt_const)
  have hd : AnalyticAt ℂ (fun z => cosDen (offset K z)) z := by
    unfold cosDen
    apply (Complex.differentiable_cos.analyticAt _).comp
    exact analyticAt_const.mul hp
  exact (analyticAt_const.mul hc).add
    (((analyticAt_id.div_const.cpow analyticAt_const (Or.inl (scale_re hz))).mul hd).mul hE)

-- The two possible zeros in the correction strip are SM23.p2x_zero.
private theorem denominator_zero {p : ℂ} (h₁ : -1/4 < p.re) (h₂ : p.re < 5/4)
    (h : cosDen p = 0) : p = 1/4 ∨ p = 3/4 := by
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.1 h
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp : p = (((2*(k:ℝ)+1)/4 : ℝ) : ℂ) := by
    push_cast
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hπ)
    rw [hk]
    ring
  rw [hp, Complex.ofReal_re] at h₁ h₂
  have hk₁ : (-1:ℝ) < (k:ℝ) := by linarith
  have hk₂ : (k:ℝ) < (2:ℝ) := by linarith
  have hk₁' : -1 < k := by exact_mod_cast hk₁
  have hk₂' : k < 2 := by exact_mod_cast hk₂
  have hk' : k = 0 ∨ k = 1 := by omega
  rcases hk' with rfl | rfl
  · left; rw [hp]; push_cast; norm_num
  · right; rw [hp]; push_cast; norm_num

private theorem numerator_zero {p : ℂ} (h : p = 1/4 ∨ p = 3/4) : cosNum p = 0 := by
  rcases h with rfl | rfl <;>
    rw [cosNum, show 2*(Real.pi:ℂ)*((_:ℂ)^2-_-1/16) = -(Real.pi:ℂ)/2 by ring,
      show -(Real.pi:ℂ)/2 = -((Real.pi:ℂ)/2) by ring, Complex.cos_neg, Complex.cos_pi_div_two]

set_option maxHeartbeats 800000 in
private theorem cleared_eq (K : ℕ) (hK : 1000 ≤ K) (E : ℂ → ℂ) {z : ℂ}
    (hz : z ∈ SM23.Dom K) :
    cleared K E z = (scale z)^(1/4:ℂ) * cosDen (offset K z) * (SM23.Rr K z + E z) := by
  have hKr : (1000:ℝ) ≤ K := by exact_mod_cast hK
  have hzre : 0 < z.re := by
    have h := hz.1
    have hk2 : (1000:ℝ)^2 ≤ (K:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hKr 2
    have hmul := mul_le_mul_of_nonneg_right (show (6:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three])
      (sq_nonneg (K:ℝ))
    linarith
  have hnz : scale z ≠ 0 := fun h => by have x := scale_re hzre; rw [h] at x; simp at x
  have hp := SM23.p_mem_strip K hK z hz
  change -1/8 < (offset K z).re ∧ (offset K z).re < 9/8 ∧ _ at hp
  have hl : -1/4 < (offset K z).re := by linarith [hp.1]
  have hh : (offset K z).re < 5/4 := by linarith [hp.2.1]
  let y := scale z
  let p := offset K z
  have hm : y^(1/4:ℂ) * y^(-1/4:ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ hnz, show (1/4:ℂ)+(-1/4:ℂ) = 0 by ring, Complex.cpow_zero]
  have hr : SM23.Rr K z = (-1:ℂ)^(K-1) * y^(-1/4:ℂ) * SM23.Psi p := SM23.Rr_eq K z
  have hc : cosDen p * SM23.Psi p = cosNum p := by
    by_cases h : cosDen p = 0
    · rw [h, zero_mul, numerator_zero (denominator_zero hl hh h)]
    · have hp' : ¬ (p = 1/4 ∨ p = 3/4) := by
        intro he
        apply h
        rcases he with he | he
        · rw [he, cosDen, show 2*(Real.pi:ℂ)*(1/4:ℂ) = (Real.pi:ℂ)/2 by ring,
            Complex.cos_pi_div_two]
        · rw [he, cosDen, show 2*(Real.pi:ℂ)*(3/4:ℂ) = (Real.pi:ℂ)/2+(Real.pi:ℂ) by ring,
            Complex.cos_add_pi, Complex.cos_pi_div_two, neg_zero]
      rw [SM23.Psi, ite_eq_right hp']
      change cosDen p * (cosNum p / cosDen p) = cosNum p
      field_simp
  rw [hr]
  change (-1:ℂ)^(K-1) * cosNum p + y^(1/4:ℂ)*cosDen p*E z =
    y^(1/4:ℂ)*cosDen p*((-1:ℂ)^(K-1)*y^(-1/4:ℂ)*SM23.Psi p+E z)
  calc
    _ = (-1:ℂ)^(K-1) * ((y^(1/4:ℂ)*y^(-1/4:ℂ))*(cosDen p*SM23.Psi p)) +
        y^(1/4:ℂ)*cosDen p*E z := by rw [hm, hc, one_mul]
    _ = _ := by ring

private theorem cleared_zero_ne (K : ℕ) (E : ℂ → ℂ) : cleared K E 0 ≠ 0 := by
  have h₁ : (1/2:ℂ) ≠ 0 := by norm_num
  have h₂ : (1/4:ℂ) ≠ 0 := by norm_num
  have hcos : cosNum (-(K:ℂ)) ≠ 0 := by
    unfold cosNum
    have harg : 2*(Real.pi:ℂ)*((-(K:ℂ))^2-(-(K:ℂ))-1/16) =
        -((Real.pi:ℂ)/8) + (((K:ℤ)^2+(K:ℤ):ℤ):ℂ)*(2*(Real.pi:ℂ)) := by push_cast; ring
    rw [harg, Complex.cos_add_int_mul_two_pi, Complex.cos_neg]
    have hp := Real.cos_pos_of_mem_Ioo (show Real.pi/8 ∈ Ioo (-(Real.pi/2)) (Real.pi/2) from
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
    exact_mod_cast hp.ne'
  simpa [cleared, offset, scale, Complex.zero_cpow h₁, Complex.zero_cpow h₂] using hcos

private theorem cleared_continuous_zero (K : ℕ) {E : ℂ → ℂ} (hE : ContinuousAt E 0) :
    ContinuousAt (cleared K E) 0 := by
  have hy : ContinuousAt scale 0 := continuousAt_id.div_const _
  have hz : scale 0 = 0 := by simp [scale]
  have hp (a : ℂ) (ha : 0 < a.re) : ContinuousAt (fun z => scale z ^ a) 0 :=
    (Complex.continuousAt_cpow_const_of_re_pos (Or.inl (by rw [hz]; simp)) ha).comp hy
  have ho : ContinuousAt (offset K) 0 := (hp _ (by norm_num)).sub continuousAt_const
  have hN : ContinuousAt cosNum (offset K 0) := by unfold cosNum; fun_prop
  have hD : ContinuousAt cosDen (offset K 0) := by unfold cosDen; fun_prop
  exact (continuousAt_const.mul (hN.comp ho)).add (((hp _ (by norm_num)).mul (hD.comp ho)).mul hE)

private def strip : Set ℂ := {z | 0 < z.re} ∩ {z | |z.im| < 1/2}

private theorem strip_convex : Convex ℝ strip := by
  intro x hx y hy a b ha hb hab
  change 0 < x.re ∧ |x.im| < 1/2 at hx
  change 0 < y.re ∧ |y.im| < 1/2 at hy
  change 0 < (a • x+b • y).re ∧ |(a • x+b • y).im| < 1/2
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  obtain ⟨hx₁, hx₂⟩ := abs_lt.mp hx.2
  obtain ⟨hy₁, hy₂⟩ := abs_lt.mp hy.2
  rcases eq_or_lt_of_le ha with rfl | ha
  · have hb' : b = 1 := by linarith
    simpa [hb'] using hy
  rcases eq_or_lt_of_le hb with rfl | hb
  · have ha' : a = 1 := by linarith
    simpa [ha'] using hx
  refine ⟨add_pos (mul_pos ha hx.1) (mul_pos hb hy.1), abs_lt.mpr ⟨?_, ?_⟩⟩
  · nlinarith only [hab, mul_lt_mul_of_pos_left hx₁ ha, mul_lt_mul_of_pos_left hy₁ hb]
  · nlinarith only [hab, mul_lt_mul_of_pos_left hx₂ ha, mul_lt_mul_of_pos_left hy₂ hb]

theorem remainder_order_ne_top (K : ℕ) (hK : 1000 ≤ K) {E : ℂ → ℂ}
    (hE : ∀ z : ℂ, |z.im| < 1/2 → AnalyticAt ℂ E z) {z : ℂ} (hz : z ∈ SM23.Dom K) :
    analyticOrderAt (fun z => SM23.Rr K z + E z) z ≠ ⊤ := by
  intro htop
  have hKr : (1000:ℝ) ≤ K := by exact_mod_cast hK
  have hk2 : (1000:ℝ)^2 ≤ (K:ℝ)^2 := pow_le_pow_left₀ (by norm_num) hKr 2
  have hπ := mul_le_mul_of_nonneg_right (show (6:ℝ) ≤ 2*Real.pi by linarith [Real.pi_gt_three])
    (sq_nonneg (K:ℝ))
  have hz0 := hz.1
  have hz1 := hz.2.2
  change 2*Real.pi*(K:ℝ)^2 - 3 < z.re at hz0
  change |z.im| < 1/3 at hz1
  have hre : 0 < z.re := by linarith
  have him : |z.im| < (1/2:ℝ) := hz1.trans (by norm_num)
  have hzS : z ∈ strip := ⟨hre, him⟩
  have hd : IsOpen (SM23.Dom K) :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        (isOpen_lt Complex.continuous_im.abs continuous_const)))
  have hEq : cleared K E =ᶠ[𝓝 z] (0 : ℂ → ℂ) := by
    have he := (analyticOrderAt_eq_top.mp htop)
    filter_upwards [hd.mem_nhds hz, he] with w hw hzero
    rw [cleared_eq K hK E hw, hzero, mul_zero]
    rfl
  have hA : AnalyticOnNhd ℂ (cleared K E) strip :=
    fun w hw => cleared_analytic K hw.1 (hE w hw.2)
  have h0 := hA.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    strip_convex.isPreconnected hzS hEq
  have hne := cleared_zero_ne K E
  have hcont := cleared_continuous_zero K (hE 0 (by norm_num)).continuousAt
  have hrc : ContinuousAt (fun x : ℝ => (x:ℂ)) (0:ℝ) := Complex.continuous_ofReal.continuousAt
  have hcont' : ContinuousAt (cleared K E) ((0:ℝ):ℂ) := by simpa only [Complex.ofReal_zero] using hcont
  have hc : ContinuousAt (fun x : ℝ => cleared K E (x:ℂ)) (0:ℝ) := hcont'.comp hrc
  have hnon : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), cleared K E (x:ℂ) ≠ 0 :=
    (hc.eventually_ne (by simpa using hne)).filter_mono nhdsWithin_le_nhds
  have he : ∀ᶠ x : ℝ in 𝓝[>] (0:ℝ), cleared K E (x:ℂ) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact h0 (show (x:ℂ) ∈ strip from ⟨by simpa using hx, by norm_num⟩)
  exact ((hnon.and he).exists.elim fun _ h => h.1 h.2)

end Mesh12
