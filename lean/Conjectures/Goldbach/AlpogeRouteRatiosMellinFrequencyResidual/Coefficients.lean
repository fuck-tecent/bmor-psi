import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Residual

-- 复用题库已核验版本 65404998 的 Estimates 和频率系数证明。
-- 此处使用残差模块已有的 Gamma 与 Mellin 定义，以保证两项界针对同一个核。
open Complex Set
open scoped Topology

namespace ResidualFrequencyCoefficients
noncomputable section

def height (z : ℂ) : ℝ := 1 + |z.im|

def weight (z : ℂ) : ℝ :=
  Real.exp (-(Real.pi / 2) * |z.im|) * (height z) ^ (z.re - 1 / 2)

theorem height_one (z : ℂ) : 1 ≤ height z := by
  unfold height
  linarith [abs_nonneg z.im]

theorem height_pos (z : ℂ) : 0 < height z := zero_lt_one.trans_le (height_one z)

theorem weight_pos (z : ℂ) : 0 < weight z := by
  unfold weight
  exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (height_pos z) _)

theorem weight_cont : Continuous weight := by
  have h (z : ℂ) : weight z =
      Real.exp (-(Real.pi / 2) * |z.im| + Real.log (height z) * (z.re - 1/2)) := by
    rw [weight, Real.rpow_def_of_pos (height_pos z), ← Real.exp_add]
  have hl : Continuous (fun z : ℂ => Real.log (height z)) :=
    (show Continuous height by unfold height; fun_prop).log (fun z => (height_pos z).ne')
  change Continuous (fun z : ℂ => weight z)
  simp_rw [h]
  fun_prop

def Γbound (C : ℝ) : Prop :=
  ∀ z : ℂ, 1 / 2 ≤ z.re → z.re ≤ 3 / 4 →
    ‖Complex.Gamma z‖ ≤ C * weight z ∧ weight z ≤ C * ‖Complex.Gamma z‖

private theorem gamma_cont_at {z : ℂ} (hz : 0 < z.re) : ContinuousAt Complex.Gamma z := by
  apply DifferentiableAt.continuousAt (𝕜 := ℂ)
  apply Complex.differentiableAt_Gamma
  intro n h
  have hh := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.natCast_re] at hh
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem gamma_pos {z : ℂ} (hz : 0 < z.re) : 0 < ‖Complex.Gamma z‖ :=
  norm_pos_iff.mpr (Complex.Gamma_ne_zero_of_re_pos hz)

private theorem gamma_compact : ∃ U V : ℝ, ∀ z : ℂ,
    1 / 2 ≤ z.re → z.re ≤ 3 / 4 → |z.im| ≤ 1 →
    ‖Complex.Gamma z‖ ≤ |U| * weight z ∧ weight z ≤ |V| * ‖Complex.Gamma z‖ := by
  let S : Set ℂ := Icc (1/2:ℝ) (3/4) ×ℂ Icc (-1:ℝ) 1
  have hS : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hnum : ContinuousOn (fun z : ℂ => ‖Complex.Gamma z‖) S := by
    intro z hz
    exact (gamma_cont_at (by linarith [hz.1.1])).norm.continuousWithinAt
  have hden : ContinuousOn weight S := weight_cont.continuousOn
  obtain ⟨U, hU⟩ := hS.exists_bound_of_continuousOn
    (hnum.div hden (fun z _ => (weight_pos z).ne'))
  obtain ⟨V, hV⟩ := hS.exists_bound_of_continuousOn
    (hden.div hnum (fun z hz => (gamma_pos (by linarith [hz.1.1])).ne'))
  refine ⟨U,V,?_⟩
  intro z h₀ h₁ hz
  have hz' : z ∈ S := ⟨⟨h₀,h₁⟩,abs_le.mp hz⟩
  have hu := (hU z hz').trans (le_abs_self U)
  have hv := (hV z hz').trans (le_abs_self V)
  change ‖‖Complex.Gamma z‖ / weight z‖ ≤ |U| at hu
  change ‖weight z / ‖Complex.Gamma z‖‖ ≤ |V| at hv
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (weight_pos z).le)] at hu
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (weight_pos z).le (norm_nonneg _))] at hv
  exact ⟨(div_le_iff₀ (weight_pos z)).mp hu, (div_le_iff₀ (gamma_pos (by linarith))).mp hv⟩

theorem gamma_envelope : ∃ C : ℝ, 0 < C ∧ Γbound C := by
  obtain ⟨c, C, hc, hcC, hLarge⟩ :=
    AnalyticNumberTheory.AnalyticTools.Gamma.norm_complex_gamma_strip_bounds (1/2) (3/4)
  obtain ⟨U,V,hSmall⟩ := gamma_compact
  have hC : 0 < C := hc.trans_le hcC
  let K := C + 2/c + |U| + |V| + 1
  have hk : 0 < K := by dsimp [K]; positivity
  have hcK : C ≤ K := by dsimp [K]; linarith [show 0 ≤ 2/c by positivity,abs_nonneg U,abs_nonneg V]
  have hiK : 2/c ≤ K := by dsimp [K]; linarith [abs_nonneg U,abs_nonneg V]
  have huK : |U| ≤ K := by dsimp [K]; linarith [show 0 ≤ 2/c by positivity,abs_nonneg V]
  have hvK : |V| ≤ K := by dsimp [K]; linarith [show 0 ≤ 2/c by positivity,abs_nonneg U]
  refine ⟨K,hk,?_⟩
  intro z h₀ h₁
  by_cases hz : 1 ≤ |z.im|
  · have h := hLarge ⟨h₀,h₁⟩ hz
    rw [Complex.re_add_im] at h
    have hy : 0 ≤ z.re - 1/2 := by linarith
    have hp : |z.im| ^ (z.re-1/2) ≤ height z ^ (z.re-1/2) := by
      apply Real.rpow_le_rpow (abs_nonneg _)
      · unfold height; linarith
      · exact hy
    have hp' : height z ^ (z.re-1/2) ≤ 2 * |z.im| ^ (z.re-1/2) := by
      calc
        _ ≤ (2 * |z.im|) ^ (z.re-1/2) := by
          apply Real.rpow_le_rpow (height_pos z).le _ hy
          unfold height; linarith
        _ = 2 ^ (z.re-1/2) * |z.im| ^ (z.re-1/2) := by
          rw [Real.mul_rpow (by norm_num) (abs_nonneg _)]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (abs_nonneg _) _)
          calc
            (2:ℝ) ^ (z.re-1/2) ≤ 2 ^ (1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = _ := Real.rpow_one _
    constructor
    · calc
        _ ≤ C * Real.exp (-(Real.pi/2) * |z.im|) * |z.im| ^ (z.re-1/2) := h.2
        _ ≤ C * weight z := by
          unfold weight
          exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by ring)
        _ ≤ K * weight z := mul_le_mul_of_nonneg_right hcK (weight_pos z).le
    · calc
        _ ≤ Real.exp (-(Real.pi/2)*|z.im|) * (2 * |z.im| ^ (z.re-1/2)) := by
          exact mul_le_mul_of_nonneg_left hp' (by positivity)
        _ = (2/c) * (c * Real.exp (-(Real.pi/2)*|z.im|) * |z.im| ^ (z.re-1/2)) := by
          field_simp [hc.ne']
        _ ≤ (2/c)*‖Complex.Gamma z‖ := mul_le_mul_of_nonneg_left h.1 (by positivity)
        _ ≤ K*‖Complex.Gamma z‖ := mul_le_mul_of_nonneg_right hiK (norm_nonneg _)
  · obtain ⟨hU,hV⟩ := hSmall z h₀ h₁ (le_of_lt (not_le.mp hz))
    exact ⟨hU.trans (mul_le_mul_of_nonneg_right huK (weight_pos z).le),
      hV.trans (mul_le_mul_of_nonneg_right hvK (norm_nonneg _))⟩

private theorem near_exp_power {s a : ℂ} {ρ : ℝ}
    (ha₀ : 1/2 ≤ a.re) (ha₁ : a.re ≤ 3/4)
    (hr : ρ ≤ 1) (hx : s.re-a.re ≤ ρ) (hy : |s.im-a.im| ≤ ρ) :
    weight s / weight a ≤ (2 * Real.exp (Real.pi/2)) * height s ^ ρ := by
  have hh : height s ≤ 2*height a := by
    have hj := abs_add_le a.im (s.im-a.im)
    rw [show a.im+(s.im-a.im)=s.im by ring] at hj
    unfold height
    linarith [abs_nonneg a.im]
  have hh' : |a.im| - |s.im| ≤ 1 := by
    have hj := abs_add_le s.im (a.im-s.im)
    rw [show s.im+(a.im-s.im)=a.im by ring,abs_sub_comm a.im s.im] at hj
    linarith
  have h_exp : Real.exp (-(Real.pi/2)*|s.im|) / Real.exp (-(Real.pi/2)*|a.im|) ≤
      Real.exp (Real.pi/2) := by
    rw [← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ Real.pi/2 by positivity) (show 0 ≤ 1-(|a.im|-|s.im|) by linarith)]
  have h_pow : height s ^ (s.re-1/2) / height a ^ (a.re-1/2) ≤ 2*height s ^ ρ := by
    have h_e : height s ^ (s.re-1/2) / height a ^ (a.re-1/2) =
        height s ^ (s.re-a.re) * (height s / height a) ^ (a.re-1/2) := by
      rw [Real.div_rpow (height_pos s).le (height_pos a).le, ← mul_div_assoc,
        ← Real.rpow_add (height_pos s)]
      congr 1
      congr 1
      ring
    have h_p : (height s / height a) ^ (a.re-1/2) ≤ 2 := by
      calc
        _ ≤ (2:ℝ) ^ (a.re-1/2) := Real.rpow_le_rpow (div_nonneg (height_pos s).le (height_pos a).le)
          ((div_le_iff₀ (height_pos a)).mpr hh) (by linarith)
        _ ≤ (2:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = _ := Real.rpow_one _
    rw [h_e]
    calc
      _ ≤ height s ^ ρ * 2 := mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le (height_one s) hx) h_p
        (Real.rpow_nonneg (div_nonneg (height_pos s).le (height_pos a).le) _)
        (Real.rpow_nonneg (height_pos s).le _)
      _ = _ := mul_comm _ _
  unfold weight
  rw [mul_div_mul_comm]
  exact (mul_le_mul h_exp h_pow (div_nonneg (Real.rpow_nonneg (height_pos s).le _)
    (Real.rpow_nonneg (height_pos a).le _)) (Real.exp_pos _).le).trans_eq (by ring)

theorem gamma_near {C ρ : ℝ} (hC : 0 < C) (hG : Γbound C) {s a : ℂ}
    (hs₀ : 1/2 ≤ s.re) (hs₁ : s.re ≤ 3/4)
    (ha₀ : 1/2 ≤ a.re) (ha₁ : a.re ≤ 3/4)
    (hr : ρ ≤ 1) (hx : s.re-a.re ≤ ρ) (hy : |s.im-a.im| ≤ ρ) :
    ‖Complex.Gamma s / Complex.Gamma a‖ ≤
      (C^2 * (2 * Real.exp (Real.pi/2))) * height s ^ ρ := by
  rw [norm_div]
  calc
    _ ≤ C^2 * weight s / weight a := by
      apply (div_le_div_iff₀ (gamma_pos (by linarith)) (weight_pos a)).mpr
      exact (mul_le_mul (hG s hs₀ hs₁).1 (hG a ha₀ ha₁).2 (weight_pos a).le (mul_nonneg hC.le (weight_pos s).le)).trans_eq (by ring)
    _ ≤ _ := by
      rw [mul_div_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (near_exp_power ha₀ ha₁ hr hx hy) (by positivity)

def cosAt (z : ℂ) : ℂ := (Complex.cos ((Real.pi:ℂ) * z / 2))

theorem cos_at_upper (z : ℂ) : ‖cosAt z‖ ≤ Real.exp (Real.pi/2 * |z.im|) := by
  have h := GouCosineBounds.cos_norm_upper ((Real.pi:ℂ)*z/2)
  have hh : |((Real.pi:ℂ)*z/2).im| = Real.pi/2 * |z.im| := by
    simp [Complex.mul_im, Complex.div_ofNat_im, abs_div, abs_mul, abs_of_pos Real.pi_pos]
    ring
  simpa only [cosAt, hh] using h

private theorem real_cos_low {u η : ℝ} (hη : 0 < η) (h₀ : 1 + η ≤ u) (h₁ : u ≤ 2) :
    η ≤ |Real.cos (Real.pi * u / 2)| := by
  have hp : 0 < Real.pi := Real.pi_pos
  have hx : 0 ≤ Real.pi/2*(u-1) := mul_nonneg (by positivity) (by linarith)
  have hy : Real.pi/2*(u-1) ≤ Real.pi/2 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (show u-1 ≤ 1 by linarith) (show 0 ≤ Real.pi/2 by positivity)
  have hs := Real.mul_le_sin hx hy
  have he : 2/Real.pi * (Real.pi/2*(u-1)) = u-1 := by field_simp [hp.ne']
  rw [he] at hs
  have hcos : Real.cos (Real.pi*u/2) = - Real.sin (Real.pi/2*(u-1)) := by
    rw [show Real.pi*u/2 = Real.pi/2*(u-1)+Real.pi/2 by ring, Real.cos_add_pi_div_two]
  rw [hcos, abs_neg, abs_of_nonneg (by linarith : 0 ≤ Real.sin (Real.pi/2*(u-1)))]
  linarith

theorem cos_at_inv_bound {η : ℝ} (hη : 0 < η) {z : ℂ} (h₀ : 1+η ≤ z.re) (h₁ : z.re ≤ 2) :
    ‖(cosAt z)⁻¹‖ ≤ 2/η * Real.exp (-(Real.pi/2)*|z.im|) := by
  let v : ℂ := (Real.pi:ℂ)*z/2
  have vre : v.re=Real.pi*z.re/2 := by simp [v,Complex.mul_re]
  have vim : |v.im|=Real.pi/2*|z.im| := by
    simp [v,Complex.mul_im,Complex.div_ofNat_im,abs_div,abs_mul,abs_of_pos Real.pi_pos]
    ring
  have hlo := GouCosineBounds.cos_norm_lower v
  rw [vre, vim] at hlo
  have hlow : η * Real.exp (Real.pi/2*|z.im|) / 2 ≤ ‖cosAt z‖ :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (real_cos_low hη h₀ h₁) (by positivity)) (by norm_num)).trans hlo
  rw [norm_inv]
  calc
    _ ≤ (η * Real.exp (Real.pi/2*|z.im|) / 2)⁻¹ :=
      (inv_le_inv₀ (lt_of_lt_of_le (by positivity) hlow) (by positivity)).mpr hlow
    _ = _ := by
      rw [neg_mul, Real.exp_neg]
      field_simp [hη.ne', (Real.exp_pos (Real.pi / 2 * |z.im|)).ne']
      <;> ring

end
end ResidualFrequencyCoefficients

open Complex MeasureTheory GouMellinSelector GouMellinUniform GouParityRecovery
open scoped Classical

namespace ResidualFrequencyCoefficients
noncomputable section

def sinc (x : ℝ) : ℝ :=
  if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))

def damp (x : ℝ) : ℂ := ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)

def mellinW (s t : ℂ) : ℂ :=
  Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s+t) * mellin damp (s+t)

private theorem exact_selector :
    (fun x : ℝ => (GouExactSelector.select x : ℂ)) = damp := by
  funext x
  have hs : Real.sinc (Real.pi*(x-1)) = sinc x := by
    by_cases hx : x = 1
    · simp [sinc,hx]
    · rw [sinc, ite_eq_right hx,
        Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]
  simp only [GouExactSelector.select,damp,hs]

private theorem real_mellin {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    mellinW s t = Complex.Gamma s * Complex.Gamma t * mixing (s+t) := by
  have hst : 0 < (s+t).re := by rw [Complex.add_re]; linarith
  have hG := Complex.Gamma_ne_zero_of_re_pos hst
  rw [mellinW, ← exact_selector, mellin_selector hst, integral_mul_const, mixing]
  let J : ℂ := ∫ p, Complex.exp (-(freq p:ℂ)*Complex.I)*
    (GouLaplaceDecay.rate (freq p))^(-(s+t)) ∂box
  change Complex.Gamma s*Complex.Gamma t/Complex.Gamma (s+t) *
    (Complex.exp 20/4 * (J * Complex.Gamma (s+t))) =
      Complex.Gamma s*Complex.Gamma t*(Complex.exp 20/4*J)
  field_simp [hG]

private def arch (q : ℕ) (a b : ℂ) :=
  (2*Real.pi:ℂ)^(a+b)/(4*(q:ℂ)^(a+b-1))

private theorem inverse_eq {q : ℕ} [NeZero q] {a b s t : ℂ}
    (ha : 0 < a.re) (hb : 0 < b.re) (hs : 0 < s.re) (ht : 0 < t.re) :
    mellinW s t / (h q 0 a b-h q 1 a b)=
      (Complex.Gamma s/Complex.Gamma a)*(Complex.Gamma t/Complex.Gamma b)*
      arch q a b*mixing (s+t)/cosAt (a+b) := by
  rw [real_mellin hs ht,parity_denominator a b ha hb,Complex.Gammaℂ_def,Complex.Gammaℂ_def]
  have hp : (2*Real.pi:ℂ)≠0 := by exact_mod_cast (ne_of_gt (mul_pos (by norm_num) Real.pi_pos))
  have hga := Complex.Gamma_ne_zero_of_re_pos ha
  have hgb := Complex.Gamma_ne_zero_of_re_pos hb
  have hpow : (2*Real.pi:ℂ)^(-a)*(2*Real.pi:ℂ)^(-b)=(2*Real.pi:ℂ)^(-(a+b)) := by
    rw [← Complex.cpow_add _ _ hp]
    congr 1
    ring
  have hid : (q:ℂ)^(a+b-1)*(2*(2*Real.pi:ℂ)^(-a)*Complex.Gamma a)*
      (2*(2*Real.pi:ℂ)^(-b)*Complex.Gamma b)=
      4*(q:ℂ)^(a+b-1)*(2*Real.pi:ℂ)^(-(a+b))*Complex.Gamma a*Complex.Gamma b := by
    calc
      _ = 4*(q:ℂ)^(a+b-1)*((2*Real.pi:ℂ)^(-a)*(2*Real.pi:ℂ)^(-b))*Complex.Gamma a*Complex.Gamma b := by ring
      _ = _ := by rw [hpow]
  rw [hid,Complex.cpow_neg]
  unfold arch cosAt
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp

private theorem arch_bound (q : ℕ) (hq : 3 ≤ q) (a b : ℂ) (η : ℝ)
    (hlo : 1+(3/2)*η ≤ a.re+b.re) (hhi : a.re+b.re ≤ 2) :
    ‖arch q a b‖ ≤ (2*Real.pi)^2 * (q:ℝ)^(-(3/2)*η) := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0:ℝ) < q := zero_lt_one.trans_le hq1
  have h2π : 0 < 2*Real.pi := by positivity
  have h2π1 : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  unfold arch
  rw [norm_div,norm_mul]
  simp only [show ‖(4:ℂ)‖=(4:ℝ) by norm_num]
  rw [show (2*Real.pi:ℂ)=((2*Real.pi:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_cpow_eq_rpow_re_of_pos h2π, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hq0, Complex.add_re, Complex.sub_re, Complex.one_re, Complex.add_re]
  have hb : ((2*Real.pi) ^ (a.re+b.re)) / 4 ≤ (2*Real.pi)^2 := by
    refine (div_le_self (Real.rpow_nonneg h2π.le _) (by norm_num)).trans ?_
    exact (Real.rpow_le_rpow_of_exponent_le h2π1 hhi).trans_eq (Real.rpow_two _)
  calc
    _ = ((2*Real.pi) ^ (a.re+b.re) / 4) * (q:ℝ)^(-(a.re+b.re-1)) := by
      rw [Real.rpow_neg hq0.le]
      ring
    _ ≤ _ := mul_le_mul hb (Real.rpow_le_rpow_of_exponent_le hq1 (by linarith))
      (Real.rpow_nonneg hq0.le _) (by positivity)

private def Lconst : ℝ := 2*Real.exp (20+Real.pi)

private theorem mixed_height {η : ℝ} {w z : ℂ} (hη : 0 < η) (hw : 0 ≤ w.re)
    (hlo : 1+η ≤ z.re) (hhi : z.re ≤ 2) (hh : |w.im| ≤ |z.im|+2) :
    ‖mixing w‖ * ‖(cosAt z)⁻¹‖ ≤
      Lconst/η * Real.exp (-(Real.pi/3)*|w.im|) := by
  have hM := mixing_bound hw
  have hC := cos_at_inv_bound hη hlo hhi
  have he : Real.exp (Real.pi/6*|w.im|) * Real.exp (-(Real.pi/2)*|z.im|) ≤
      Real.exp (Real.pi) * Real.exp (-(Real.pi/3)*|w.im|) := by
    rw [← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ Real.pi/2 by positivity) (show 0 ≤ |z.im|+2-|w.im| by linarith)]
  calc
    _ ≤ (Real.exp 20*Real.exp (Real.pi/6*|w.im|))*(2/η*Real.exp (-(Real.pi/2)*|z.im|)) :=
      mul_le_mul hM hC (norm_nonneg _) (by positivity)
    _ = (Real.exp 20 * (2/η)) *
        (Real.exp (Real.pi/6*|w.im|) * Real.exp (-(Real.pi/2)*|z.im|)) := by ring
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq
      unfold Lconst
      rw [Real.exp_add]
      ring

private theorem gamma_cos_bound {C η : ℝ} (hC : 0 < C) (hΓ : Γbound C) {s t a b : ℂ}
    (hη : 0 < η) (hη₁ : η ≤ 1/16) (hs : s.re = 1/2+η) (ht : t.re = 1/2+η)
    (hδ : |(a-b).im| ≤ |s.im|+|t.im|+2) :
    ‖Complex.Gamma s‖ * ‖Complex.Gamma t‖ * ‖cosAt (a-b)‖ ≤
      (C^2*Real.exp Real.pi) * height s ^ η * height t ^ η := by
  have h₁ := (hΓ s (by linarith) (by linarith)).1
  have h₂ := (hΓ t (by linarith) (by linarith)).1
  have h₃ := cos_at_upper (a-b)
  have he : Real.exp (-(Real.pi/2)*|s.im|) * Real.exp (-(Real.pi/2)*|t.im|) *
      Real.exp (Real.pi/2*|(a-b).im|) ≤ Real.exp Real.pi := by
    rw [← Real.exp_add,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (show 0 ≤ Real.pi/2 by positivity) (show 0 ≤ |s.im|+|t.im|+2-|(a-b).im| by linarith)]
  calc
    _ ≤ (C*weight s)*(C*weight t)*Real.exp (Real.pi/2*|(a-b).im|) :=
      mul_le_mul
        (mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg hC.le (weight_pos s).le))
        h₃ (norm_nonneg _) (mul_nonneg (mul_nonneg hC.le (weight_pos s).le) (mul_nonneg hC.le (weight_pos t).le))
    _ = (C^2 * height s ^ η * height t ^ η) *
      (Real.exp (-(Real.pi/2)*|s.im|) * Real.exp (-(Real.pi/2)*|t.im|) *
        Real.exp (Real.pi/2*|(a-b).im|)) := by
      unfold weight
      rw [show s.re - 1/2 = η by linarith, show t.re - 1/2 = η by linarith]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left he (mul_nonneg
      (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (height_pos s).le _))
      (Real.rpow_nonneg (height_pos t).le _))).trans_eq (by ring)

private theorem mixed_geometry {s t u v : ℂ} {ρ : ℝ} (hρ : ρ ≤ 1)
    (hu : ‖u‖ ≤ ρ) (hv : ‖v‖ ≤ ρ) :
    |(s+t).im| ≤ |(s+u+(t+v)).im|+2 ∧
      |(s+u-(t+v)).im| ≤ |s.im|+|t.im|+2 := by
  have huI := (Complex.abs_im_le_norm u).trans hu
  have hvI := (Complex.abs_im_le_norm v).trans hv
  constructor
  · have hj := abs_add_le (s+u+(t+v)).im (-(u.im + v.im))
    rw [show (s+u+(t+v)).im + -(u.im+v.im) = (s+t).im by simp [Complex.add_im]; ring,
      abs_neg] at hj
    linarith [abs_add_le u.im v.im]
  · have h₁ := abs_add_le s.im u.im
    have h₂ := abs_add_le t.im v.im
    rw [Complex.sub_im, Complex.add_im, Complex.add_im]
    linarith [abs_sub (s.im+u.im) (t.im+v.im)]

theorem both_coefficients :
    ∃ K : ℝ, 0 < K ∧ ∀ (η ρ : ℝ), 0 < η → η ≤ 1/16 → 0 ≤ ρ → ρ ≤ η/4 →
      ∀ (q : ℕ), 3 ≤ q → ∀ (s t u v : ℂ), s.re = 1/2+η → t.re = 1/2+η →
        ‖u‖ ≤ ρ → ‖v‖ ≤ ρ →
        let a := s+u
        let b := t+v
        let D := h q 0 a b-h q 1 a b
        let J := Real.exp (-(Real.pi/3)*|(s+t).im|)
        D ≠ 0 ∧
        ‖mellinW s t / D‖ ≤ (K/η) * (q : ℝ)^(-(3/2)*η) *
          (height s)^ρ * (height t)^ρ * J ∧
        ‖mellinW s t * (h q 0 a b+h q 1 a b) / D‖ ≤
          (K/η) * (height s)^η * (height t)^η * J := by
  obtain ⟨C,hC,hΓ⟩ := gamma_envelope
  let R := C^2 * (2 * Real.exp (Real.pi/2))
  let A := (2*Real.pi)^2
  let K₁ := R^2*A*Lconst
  let K₂ := C^2*Real.exp Real.pi*Lconst
  have hR : 0 < R := by dsimp [R]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hL : 0 < Lconst := by unfold Lconst; positivity
  have hK₁ : 0 < K₁ := by dsimp [K₁]; positivity
  have hK₂ : 0 < K₂ := by dsimp [K₂]; positivity
  refine ⟨K₁+K₂,by positivity,?_⟩
  intro η ρ hη hη₁ _hρ₀ hρ q hq s t u v hs ht hu hv
  dsimp only
  let a := s+u
  let b := t+v
  let D := h q 0 a b-h q 1 a b
  let J := Real.exp (-(Real.pi/3)*|(s+t).im|)
  have huR := abs_le.mp ((Complex.abs_re_le_norm u).trans hu)
  have hvR := abs_le.mp ((Complex.abs_re_le_norm v).trans hv)
  have huI := (Complex.abs_im_le_norm u).trans hu
  have hvI := (Complex.abs_im_le_norm v).trans hv
  have ha : a.re=s.re+u.re := rfl
  have hb : b.re=t.re+v.re := rfl
  have ha₀ : 1/2 ≤ a.re := by linarith [huR.1]
  have ha₁ : a.re ≤ 3/4 := by linarith [huR.2]
  have hb₀ : 1/2 ≤ b.re := by linarith [hvR.1]
  have hb₁ : b.re ≤ 3/4 := by linarith [hvR.2]
  have hlo : 1+(3/2)*η ≤ a.re+b.re := by linarith [huR.1,hvR.1]
  have hhi : a.re+b.re < 2 := by linarith [ha₁,hb₁]
  have hρ₁ : ρ ≤ 1 := by linarith
  have has : |s.im-a.im| ≤ ρ := by
    simpa [a, Complex.add_im, show s.im-(s.im+u.im) = -u.im by ring] using huI
  have hbt : |t.im-b.im| ≤ ρ := by
    simpa [b, Complex.add_im, show t.im-(t.im+v.im) = -v.im by ring] using hvI
  have hg := mixed_geometry (s:=s) (t:=t) hρ₁ hu hv
  have hInv := mixed_height hη (w:=s+t) (z:=a+b)
    (by rw [Complex.add_re]; linarith) (by rw [Complex.add_re]; linarith) (by rw [Complex.add_re]; linarith) hg.1
  have hs' : 0 < s.re := by linarith
  have ht' : 0 < t.re := by linarith
  have ha' : 0 < a.re := by linarith
  have hb' : 0 < b.re := by linarith
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hJ : 0 < J := Real.exp_pos _
  have hpow (x : ℂ) (e : ℝ) : 0 ≤ height x ^ e := Real.rpow_nonneg (height_pos x).le _
  let : NeZero q := ⟨by omega⟩
  refine ⟨parity_denominator_ne ha' hb' (by linarith) hhi, ?_, ?_⟩
  · change ‖mellinW s t / D‖ ≤ ((K₁+K₂)/η) * (q:ℝ)^(-(3/2)*η)*height s^ρ*height t^ρ*J
    have hRs : ‖Complex.Gamma s / Complex.Gamma a‖ ≤ R * height s^ρ :=
      gamma_near hC hΓ (by linarith) (by linarith) ha₀ ha₁ hρ₁ (by linarith [huR.1]) has
    have hRt : ‖Complex.Gamma t / Complex.Gamma b‖ ≤ R * height t^ρ :=
      gamma_near hC hΓ (by linarith) (by linarith) hb₀ hb₁ hρ₁ (by linarith [hvR.1]) hbt
    calc
      _ = ‖Complex.Gamma s/Complex.Gamma a‖ * ‖Complex.Gamma t/Complex.Gamma b‖ *
        ‖arch q a b‖ * (‖mixing (s+t)‖ * ‖(cosAt (a+b))⁻¹‖) := by
        dsimp only [D]
        rw [inverse_eq ha' hb' hs' ht', div_eq_mul_inv]
        simp only [norm_mul]
        ring
      _ ≤ (R*height s^ρ)*(R*height t^ρ)*(A*(q:ℝ)^(-(3/2)*η))*(Lconst/η*J) := by
        refine mul_le_mul (mul_le_mul (mul_le_mul hRs hRt (norm_nonneg _) ?_)
            (arch_bound q hq a b η hlo hhi.le) (norm_nonneg _) ?_) hInv (by positivity) ?_
        · exact mul_nonneg hR.le (hpow s ρ)
        · exact mul_nonneg (mul_nonneg hR.le (hpow s ρ)) (mul_nonneg hR.le (hpow t ρ))
        · exact mul_nonneg (mul_nonneg (mul_nonneg hR.le (hpow s ρ)) (mul_nonneg hR.le (hpow t ρ)))
            (mul_nonneg hA.le (Real.rpow_nonneg hq'.le _))
      _ = K₁/η * (q:ℝ)^(-(3/2)*η)*height s^ρ*height t^ρ*J := by
        unfold K₁
        ring
      _ ≤ _ := by
        have h := div_le_div_of_nonneg_right (le_add_of_nonneg_right hK₂.le : K₁ ≤ K₁+K₂) hη.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hq'.le _)) (hpow s ρ)) (hpow t ρ)) hJ.le
  · change ‖mellinW s t * (h q 0 a b+h q 1 a b)/D‖ ≤ ((K₁+K₂)/η)*height s^η*height t^η*J
    have hΓcos := gamma_cos_bound hC hΓ hη hη₁ hs ht hg.2
    calc
      _ = ‖Complex.Gamma s‖*‖Complex.Gamma t‖*‖cosAt (a-b)‖*
          (‖mixing (s+t)‖ * ‖(cosAt (a+b))⁻¹‖) := by
        dsimp only [D]
        rw [mul_div_assoc,parity_quotient (q:=q) ha' hb',real_mellin hs' ht',div_eq_mul_inv]
        simp only [norm_mul,cosAt]
        ring
      _ ≤ ((C^2*Real.exp Real.pi)*height s^η*height t^η)*(Lconst/η*J) :=
        mul_le_mul hΓcos hInv (by positivity)
          (mul_nonneg (mul_nonneg (by positivity) (hpow s η)) (hpow t η))
      _ = K₂/η*height s^η*height t^η*J := by
        unfold K₂
        ring
      _ ≤ _ := by
        have h := div_le_div_of_nonneg_right (le_add_of_nonneg_left hK₁.le : K₂ ≤ K₁+K₂) hη.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h (hpow s η)) (hpow t η)) hJ.le

end
end ResidualFrequencyCoefficients
