import Conjectures.Goldbach.GouRatiosPointwiseContinuation.Parity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope

namespace SqParityExplicit
noncomputable section

open GouParityRecovery

def shape (x : ℝ) := Real.sqrt (1+x^2) * Real.sqrt (1+2*Real.pi*x)

theorem shapeProd {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : y ≤ x+1/64) :
    shape x * Real.sqrt (1+2*Real.pi*y) ≤ 9 * (1+x)^2 := by
  have hx' : Real.sqrt (1+x^2) ≤ 1+x := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have aux (z : ℝ) (hz : 0 ≤ z) (h : z ≤ x+1/64) :
      Real.sqrt (1+2*Real.pi*z) ≤ 3 * Real.sqrt (1+x) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le hz]
  unfold shape
  refine (mul_le_mul (mul_le_mul hx' (aux x hx (by linarith)) (by positivity) (by positivity))
    (aux y hy hd) (by positivity) (by positivity)).trans_eq ?_
  nlinarith only [congrArg (fun z : ℝ => 9*(1+x)*z) (Real.sq_sqrt (show 0 ≤ 1+x by positivity))]

theorem shapeSmall {x : ℝ} (hx : 0 ≤ x) : shape x ≤ 3 * (1+x)^2 := by
  have h₁ : Real.sqrt (1+x^2) ≤ 1+x := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have h₂ : Real.sqrt (1+2*Real.pi*x) ≤ 3*(1+x) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right Real.pi_lt_four.le hx]
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)

def decay (s t : ℂ) : ℝ :=
  -(Real.pi/2)*(|s.im|+|t.im|)+Real.arctan (Real.pi/10)*|(s+t).im|

theorem expo (s t a b : ℂ)
    (hu : |(a-s).im| ≤ 1/64) (hv : |(b-t).im| ≤ 1/64) :
    20 + decay s t + Real.pi/2 * (|a.im|+|b.im|) + -(Real.pi/2 * |(a+b).im|) ≤
      21 + -(5/4)*|(s+t).im| := by
  have hp := Real.pi_pos
  have h₁ : |a.im| + |b.im| ≤ |s.im| + |t.im| + 1/32 := by
    rw [Complex.sub_im] at hu hv
    linarith [abs_sub_abs_le_abs_sub a.im s.im,abs_sub_abs_le_abs_sub b.im t.im]
  have h₂ : |(s+t).im| ≤ |(a+b).im| + 1/32 := by
    have e : (s+t).im = (a+b).im - ((a-s).im+(b-t).im) := by
      simp only [Complex.add_im,Complex.sub_im]; ring
    rw [e]
    linarith [abs_sub (a+b).im ((a-s).im+(b-t).im), abs_add_le (a-s).im (b-t).im]
  have h₃ : Real.arctan (Real.pi/10) + 5/4 ≤ Real.pi/2 := by
    linarith [Real.arctan_le_self (show 0 ≤ Real.pi/10 by positivity), Real.pi_gt_d2]
  unfold decay
  linarith only [mul_le_mul_of_nonneg_left h₁ hp.le, mul_le_mul_of_nonneg_left h₂ hp.le,
    mul_le_mul_of_nonneg_right h₃ (abs_nonneg (s+t).im), Real.pi_lt_four]

set_option maxHeartbeats 600000 in
theorem combine (s t a b : ℂ) (η W R I K : ℝ)
    (hη : 0 < η) (hR0 : 0 ≤ R) (hI0 : 0 ≤ I) (hK : 0 ≤ K)
    (hW : W ≤ Real.exp 20 * (1/400) * shape |s.im| * shape |t.im| * Real.exp (decay s t))
    (hR : shape |s.im| * shape |t.im| * R ≤
      K * (1+|s.im|)^2 * (1+|t.im|)^2 * Real.exp (Real.pi/2*(|a.im|+|b.im|)))
    (hI : I ≤ 2/η * Real.exp (-(Real.pi/2*|(a+b).im|)))
    (hu : |(a-s).im| ≤ 1/64) (hv : |(b-t).im| ≤ 1/64) :
    W * R * I ≤ K * Real.exp 21 / (200*η) *
      (1+|s.im|)^2 * (1+|t.im|)^2 * Real.exp (-(5/4)*|(s+t).im|) := by
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hW hR0) hI0
    _ = Real.exp 20 * (1/400) * Real.exp (decay s t) *
        (shape |s.im| * shape |t.im| * R) * I := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hR (by positivity)) hI hI0 (by positivity)
    _ = K / (200*η) * (1+|s.im|)^2 * (1+|t.im|)^2 *
        Real.exp (20 + decay s t + Real.pi/2*(|a.im|+|b.im|) + -(Real.pi/2*|(a+b).im|)) := by
      simp only [Real.exp_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (expo s t a b hu hv)) (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

theorem cosLower (a b : ℂ) (η : ℝ) (hη : 0 < η) (hlo : 1 + 3/2*η ≤ a.re+b.re) (hhi : a.re+b.re ≤ 2) : η / 2 * Real.exp (Real.pi/2 * |(a+b).im|) ≤ ‖Complex.cos (Real.pi*(a+b)/2)‖ := by
  let z : ℂ := Real.pi*(a+b)/2
  have hre : z.re = Real.pi / 2 * (a.re + b.re) := by simp [z, Complex.div_ofNat_re]; ring
  have him : |z.im| = Real.pi / 2 * |(a+b).im| := by
    simp [z, Complex.div_ofNat_im, abs_mul, abs_div, abs_of_nonneg Real.pi_pos.le]
    ring
  have hs : η ≤ |Real.cos z.re| := by
    have hs := Real.le_sin_mul (x := a.re+b.re-1) (by linarith) (by linarith)
    have he : Real.sin (Real.pi / 2 * (a.re+b.re-1)) = -Real.cos z.re := by
      rw [hre]
      rw [show Real.pi / 2 * (a.re+b.re-1) = Real.pi / 2 * (a.re+b.re) - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
    rw [he] at hs
    have := neg_le_abs (Real.cos z.re)
    linarith
  have hc : Real.exp |z.im| / 2 ≤ Real.cosh z.im := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_pos (-|z.im|)]
  have hn := Complex.abs_re_le_norm (Complex.cos z)
  have hr : (Complex.cos z).re = Real.cos z.re * Real.cosh z.im := by
    rw [Complex.cos_eq]
    simp [Complex.cos_ofReal_re]
  rw [hr, abs_mul, abs_of_pos (Real.cosh_pos _)] at hn
  have hh : η / 2 * Real.exp |z.im| ≤ |Real.cos z.re| * Real.cosh z.im := by
    nlinarith [Real.cosh_pos z.im, Real.exp_pos |z.im|]
  rw [him] at hh
  exact hh.trans hn

theorem cosUpper (a b : ℂ) : ‖Complex.cos (Real.pi*(a-b)/2)‖ ≤ Real.exp (Real.pi/2 * |(a-b).im|) := by
  let z : ℂ := Real.pi*(a-b)/2
  have him : |z.im| = Real.pi / 2 * |(a-b).im| := by
    simp [z, Complex.div_ofNat_im, abs_mul, abs_div, abs_of_nonneg Real.pi_pos.le]
    ring
  have h : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
    rw [Complex.cos, norm_div]
    have ht := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-(z * Complex.I)))
    simp only [Complex.norm_exp, Complex.mul_I_re, Complex.neg_re] at ht
    have h1 := Real.exp_le_exp.mpr (neg_le_abs z.im)
    have h2 := Real.exp_le_exp.mpr (le_abs_self z.im)
    simp only [neg_neg] at ht
    norm_num at ⊢
    linarith
  simpa only [him] using h

theorem archInv (q : ℕ) [NeZero q] (a b : ℂ) (η : ℝ) (ha : 0 < a.re) (hb : 0 < b.re) (hlo : 1 + 3/2*η ≤ a.re+b.re) (hhi : a.re+b.re ≤ 2) : ‖(GouParityRecovery.h q 0 a b - GouParityRecovery.h q 1 a b)⁻¹‖ ≤ 16 * (q : ℝ)^(-(3/2)*η) * ‖(Complex.Gamma a)⁻¹‖ * ‖(Complex.Gamma b)⁻¹‖ * ‖(Complex.cos (Real.pi*(a+b)/2))⁻¹‖ := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hp : 0 < 2*Real.pi := by positivity
  have hp0 : (2*Real.pi:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hp
  rw [GouParityRecovery.parity_denominator a b ha hb, Complex.Gammaℂ_def, Complex.Gammaℂ_def]
  have hid : (q:ℂ)^(a+b-1)*(2*(2*Real.pi:ℂ)^(-a)*Complex.Gamma a)*(2*(2*Real.pi:ℂ)^(-b)*Complex.Gamma b) = 4*(q:ℂ)^(a+b-1)*(2*Real.pi:ℂ)^(-(a+b))*Complex.Gamma a*Complex.Gamma b := by
    rw [show -(a+b) = -a + -b by ring, Complex.cpow_add _ _ hp0]
    ring
  rw [hid, Complex.cpow_neg]
  simp only [mul_inv_rev, inv_inv, norm_mul, norm_inv]
  have hP : ‖(2*Real.pi:ℂ)^(a+b)‖ ≤ 64 := by
    rw [show (2*Real.pi:ℂ) = ((2*Real.pi:ℝ):ℂ) by push_cast; rfl, Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.add_re]
    calc
      _ ≤ (2*Real.pi)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hhi
      _ = (2*Real.pi)^2 := Real.rpow_two _
      _ ≤ 64 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have hQ : ‖(q:ℂ)^(a+b-1)‖⁻¹ ≤ (q:ℝ)^(-(3/2)*η) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), ← Real.rpow_neg (by positivity : 0 ≤ (q:ℝ))]
    apply Real.rpow_le_rpow_of_exponent_le hq
    simp only [Complex.sub_re, Complex.add_re, Complex.one_re]
    linarith
  norm_num only [Complex.norm_ofNat]
  calc
    _ ≤ ‖Complex.cos (Real.pi*(a+b)/2)‖⁻¹ * (‖Complex.Gamma b‖⁻¹ * (‖Complex.Gamma a‖⁻¹ * (64 * ((q:ℝ)^(-(3/2)*η) * (4:ℝ)⁻¹)))) := by gcongr <;> norm_num
    _ = _ := by ring

open Set Filter Complex
open scoped Topology BigOperators
namespace GammaProof22
noncomputable section
/- Adapted from DoubleMellinGamma in AlpogeRouteRatiosExplicitDoubleMellinDecay. -/
private def factor (x y : ℝ) : ℝ := x / Real.sqrt (x^2+y^2)

private theorem factor_nonneg {x : ℝ} (hx : 0≤x) (y : ℝ) : 0≤factor x y :=
  div_nonneg hx (Real.sqrt_nonneg _)

private theorem factor_mono {x u : ℝ} (hx : 0<x) (hxu : x≤u) (y : ℝ) :
    factor x y ≤ factor u y := by
  have hu := hx.trans_le hxu
  have hnx : 0<x^2+y^2 := by nlinarith [sq_pos_of_pos hx,sq_nonneg y]
  have hnu : 0<u^2+y^2 := by nlinarith [sq_pos_of_pos hu,sq_nonneg y]
  unfold factor
  apply (div_le_div_iff₀ (Real.sqrt_pos_of_pos hnx) (Real.sqrt_pos_of_pos hnu)).2
  apply (sq_le_sq₀ (by positivity) (by positivity)).1
  rw [mul_pow,mul_pow,Real.sq_sqrt hnx.le,Real.sq_sqrt hnu.le]
  have hs := pow_le_pow_left₀ hx.le hxu 2
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg y)]

private theorem norm_gammaSeq (x y : ℝ) (hx : 0<x) (n : ℕ) (hn : 0<n) :
    ‖Complex.GammaSeq ((x:ℂ)+(y:ℂ)*Complex.I) n‖ =
      ‖Complex.GammaSeq (x:ℂ) n‖ * ∏ j ∈ Finset.range (n+1), factor (x+j) y := by
  have hreal (j : ℕ) : ‖(x:ℂ)+(j:ℂ)‖ = x+j := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hcplx (j : ℕ) : ‖(x:ℂ)+(y:ℂ)*Complex.I+(j:ℂ)‖ =
      Real.sqrt ((x+j)^2+y^2) := by
    simp [Complex.norm_eq_sqrt_sq_add_sq,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  have hcast : ‖(n:ℂ)^((x:ℂ)+(y:ℂ)*Complex.I)‖=‖(n:ℂ)^(x:ℂ)‖ := by
    simp [Complex.norm_natCast_cpow_of_pos hn,Complex.add_re,Complex.mul_re]
  have hh : (∏ j ∈ Finset.range (n+1), (x+(j:ℝ))) ≠ 0 := by
    exact (Finset.prod_pos (fun _ _=>by positivity)).ne'
  have hh' : (∏ j ∈ Finset.range (n+1), Real.sqrt ((x+j)^2+y^2)) ≠ 0 := by
    refine (Finset.prod_pos fun j _=>Real.sqrt_pos_of_pos ?_).ne'
    have hj : 0<x+(j:ℝ) := by positivity
    nlinarith [sq_pos_of_pos hj,sq_nonneg y]
  simp only [Complex.GammaSeq,norm_div,norm_mul,norm_prod,hreal,hcplx,hcast,factor]
  rw [Finset.prod_div_distrib]
  field_simp [hh,hh']

private theorem limit_ratio (x y : ℝ) (hx : 0<x) (hx1 : x≤1) :
    ‖Complex.Gamma ((x:ℂ)+(y:ℂ)*Complex.I)‖ ≤
      Real.Gamma x * ‖Complex.Gamma (1+(y:ℂ)*Complex.I)‖ := by
  have ht (s : ℂ) := (Complex.GammaSeq_tendsto_Gamma s).norm
  have h := le_of_tendsto_of_tendsto
    ((ht ((x:ℂ)+(y:ℂ)*Complex.I)).mul (ht 1))
    ((ht (1+(y:ℂ)*Complex.I)).mul (ht (x:ℂ)))
    (by
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      change ‖Complex.GammaSeq ((x:ℂ)+(y:ℂ)*Complex.I) n‖ * ‖Complex.GammaSeq 1 n‖ ≤
        ‖Complex.GammaSeq (1+(y:ℂ)*Complex.I) n‖ * ‖Complex.GammaSeq (x:ℂ) n‖
      rw [norm_gammaSeq x y hx n hn,
        show ‖Complex.GammaSeq (1+(y:ℂ)*Complex.I) n‖ =
          ‖Complex.GammaSeq 1 n‖ * ∏ j ∈ Finset.range (n+1), factor (1+j) y from
            by simpa using norm_gammaSeq 1 y zero_lt_one n hn]
      have hp :
          (∏ j ∈ Finset.range (n+1), factor (x+j) y) ≤
            ∏ j ∈ Finset.range (n+1), factor (1+j) y := by
        apply Finset.prod_le_prod₀
        · intro j _
          exact factor_nonneg (by positivity) _
        · intro j _
          exact factor_mono (by positivity) (by linarith) _
      have hm := mul_le_mul_of_nonneg_left hp
        (mul_nonneg (norm_nonneg (Complex.GammaSeq (x:ℂ) n))
          (norm_nonneg (Complex.GammaSeq 1 n)))
      simpa only [mul_comm,mul_left_comm,mul_assoc] using hm)
  rw [Complex.Gamma_one,norm_one,mul_one,Complex.Gamma_ofReal,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (Real.Gamma_pos_of_pos hx)] at h
  exact h.trans_eq (mul_comm _ _)


private theorem real_bound (x : ℝ) (hx : 2/5 ≤ x) (hx1 : x ≤ 1/2) : Real.Gamma x ≤ 5/2 := by
  have hp : 0 < x := by linarith
  have hc := Real.convexOn_Gamma.2 (by norm_num : (1:ℝ) ∈ Ioi 0) (by norm_num : (2:ℝ) ∈ Ioi 0)
    (show 0 ≤ 1-x by linarith) hp.le (by ring : (1-x)+x=1)
  simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at hc
  have he : (1-x)*1+x*2=x+1 := by ring
  rw [he, Real.Gamma_add_one hp.ne'] at hc
  nlinarith

private theorem sin_bound22 (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  rw [Complex.sin]
  calc
    _ = ‖Complex.exp (w*I)-Complex.exp (-(w*I))‖ / 2 := by simp [norm_div, norm_mul, norm_sub_rev, neg_mul]
    _ ≤ (‖Complex.exp (w*I)‖+‖Complex.exp (-(w*I))‖)/2 := div_le_div_of_nonneg_right (norm_sub_le _ _) (by norm_num)
    _ ≤ (Real.exp |w.im|+Real.exp |w.im|)/2 := by
      simp only [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub, Complex.neg_re, neg_neg]
      gcongr <;> first | exact neg_le_abs _ | exact le_abs_self _
    _ = _ := by ring

theorem invGamma (z : ℂ) (h0 : 1/2 ≤ z.re) (h1 : z.re ≤ 3/5) : ‖(Complex.Gamma z)⁻¹‖ ≤ 1 * Real.sqrt (1 + 2 * Real.pi * |z.im|) * Real.exp (Real.pi/2 * |z.im|) := by
  have hp : 0 < z.re := by linarith
  have hn := Complex.Gamma_ne_zero_of_re_pos hp
  have hr := Complex.Gamma_mul_Gamma_one_sub z
  have he : (Complex.Gamma z)⁻¹ = Complex.Gamma (1-z)*Complex.sin ((Real.pi:ℂ)*z)/(Real.pi:ℂ) := by
    have hsin : Complex.sin ((Real.pi:ℂ)*z) ≠ 0 := by
      intro hz
      rw [hz, div_zero] at hr
      exact (mul_ne_zero hn (Complex.Gamma_ne_zero_of_re_pos (by simp; linarith))).elim hr
    have hh : Complex.Gamma z * Complex.Gamma (1-z) * Complex.sin ((Real.pi:ℂ)*z) = (Real.pi:ℂ) := by
      rw [hr]
      exact div_mul_cancel₀ _ hsin
    apply (mul_left_cancel₀ hn)
    field_simp [hn, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    simpa [mul_comm] using hh.symm
  have hg := limit_ratio (1-z.re) (-z.im) (by linarith) (by linarith)
  have hz : ((1-z.re:ℝ):ℂ)+((-z.im:ℝ):ℂ)*I=1-z := by apply Complex.ext <;> simp
  rw [hz] at hg
  have hg2 := mul_le_mul (real_bound (1-z.re) (by linarith) (by linarith)) (DoubleMellinBoundary.line_bound (-z.im)) (norm_nonneg _) (by norm_num : (0:ℝ)≤5/2)
  have hg3 := hg.trans hg2
  simp only [abs_neg] at hg3
  rw [he, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hs := sin_bound22 ((Real.pi:ℂ)*z)
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul, abs_of_pos Real.pi_pos] at hs
  have hm := mul_le_mul hg3 hs (norm_nonneg _) (by positivity)
  apply (div_le_iff₀ Real.pi_pos).2
  apply hm.trans
  have hex : Real.exp (-(Real.pi*|z.im|)/2)*Real.exp (Real.pi*|z.im|) = Real.exp (Real.pi/2*|z.im|) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpi : (5:ℝ)/2 ≤ Real.pi := by linarith [Real.pi_gt_three]
  calc
    _ = (5/2)*(Real.sqrt (1+2*Real.pi*|z.im|)*Real.exp (Real.pi/2*|z.im|)) := by calc
      _ = (5/2)*(Real.sqrt (1+2*Real.pi*|z.im|)*(Real.exp (-(Real.pi*|z.im|)/2)*Real.exp (Real.pi*|z.im|))) := by ring
      _ = _ := by rw [hex]
    _ ≤ _ := by nlinarith [mul_nonneg (Real.sqrt_nonneg (1+2*Real.pi*|z.im|)) (Real.exp_pos (Real.pi/2*|z.im|)).le]
end
end GammaProof22
open GammaProof22


theorem gammaPiece (s a : ℂ) (ha : 1/2 ≤ a.re) (ha' : a.re ≤ 3/5)
    (hu : |(a-s).im| ≤ 1/64) :
    shape |s.im| * ‖(Complex.Gamma a)⁻¹‖ ≤
      9 * (1+|s.im|)^2 * Real.exp (Real.pi/2 * |a.im|) := by
  have hh := invGamma a ha ha'
  rw [one_mul] at hh
  have hsh : 0 ≤ shape |s.im| := by unfold shape; positivity
  have hd : |a.im| ≤ |s.im| + 1/64 := by
    rw [Complex.sub_im] at hu
    linarith [abs_sub_abs_le_abs_sub a.im s.im]
  refine (mul_le_mul_of_nonneg_left hh hsh).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (shapeProd (abs_nonneg _) (abs_nonneg _) hd) (by positivity)

theorem shift (η ρ : ℝ) (s u : ℂ) (hη : 0 < η) (hη' : η ≤ 1/16)
    (hρ : ρ ≤ η/4) (hs : s.re = 1/2+η) (hu : ‖u‖ ≤ ρ) :
    1/2+3/4*η ≤ (s+u).re ∧ (s+u).re ≤ 3/5 ∧ |(s+u-s).im| ≤ 1/64 := by
  have h := abs_le.mp ((Complex.abs_re_le_norm u).trans hu)
  rw [Complex.add_re, hs, add_sub_cancel_left]
  exact ⟨by linarith [h.1], by linarith [h.2], by linarith [Complex.abs_im_le_norm u]⟩

end
end SqParityExplicit
open SqParityExplicit GouParityRecovery

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinExplicitParity : (by
  classical
  exact
    let h := fun (q e : ℕ) (a b : ℂ) =>
      (q : ℂ)^(a+b-1) * Complex.Gammaℝ (a+(e : ℂ)) * Complex.Gammaℝ (b+(e : ℂ)) /
        (Complex.Gammaℝ (1-a+(e : ℂ)) * Complex.Gammaℝ (1-b+(e : ℂ)))
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    ∀ (η ρ : ℝ), 0 < η → η ≤ 1/16 → 0 ≤ ρ → ρ ≤ η/4 →
      ∀ (q : ℕ), 3 ≤ q → ∀ (s t u v : ℂ), s.re = 1/2+η → t.re = 1/2+η →
        ‖u‖ ≤ ρ → ‖v‖ ≤ ρ →
        let a := s+u
        let b := t+v
        let D := h q 0 a b-h q 1 a b
        let J := Real.exp (-(5/4)*|(s+t).im|)
        D ≠ 0 ∧
        ‖W s t / D‖ ≤ (32*Real.exp 21/η) * (q : ℝ)^(-(3/2)*η) *
          (1+|s.im|)^2 * (1+|t.im|)^2 * J ∧
        ‖W s t * (h q 0 a b+h q 1 a b) / D‖ ≤
          (Real.exp 21/(8*η)) * (1+|s.im|)^2 * (1+|t.im|)^2 * J) := by
  classical
  intro hh sinc w W η ρ hη hη' _hρ hρ' q hq s t u v hs ht hu hv a b D J
  let _ : NeZero q := ⟨by omega⟩
  obtain ⟨ha, ha', hau⟩ := shift η ρ s u hη hη' hρ' hs hu
  obtain ⟨hb, hb', hbv⟩ := shift η ρ t v hη hη' hρ' ht hv
  have hA : 1/2 ≤ a.re := by dsimp only [a]; linarith
  have hB : 1/2 ≤ b.re := by dsimp only [b]; linarith
  have ha0 : 0 < a.re := by linarith
  have hb0 : 0 < b.re := by linarith
  have hlo : 1 + 3/2*η ≤ a.re+b.re := by dsimp only [a,b]; linarith
  have hhi : a.re+b.re < 2 := by dsimp only [a,b]; linarith
  refine ⟨parity_denominator_ne ha0 hb0 (by linarith) hhi, ?_, ?_⟩
  all_goals
    have hW : ‖W s t‖ ≤ Real.exp 20 * (1/400) * shape |s.im| * shape |t.im| *
        Real.exp (decay s t) := by
      have hw := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope s t
        (by linarith) (by linarith) (by linarith) (by linarith)
      have hpow : (20 : ℝ)^(-((s+t).re+1)) ≤ 1/400 := by
        calc
          _ ≤ (20 : ℝ)^(-(2:ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (by rw [Complex.add_re]; linarith)
          _ = _ := by rw [Real.rpow_neg (by norm_num)]; norm_num
      refine hw.trans ?_
      unfold shape decay
      gcongr
    have hI : ‖(Complex.cos (Real.pi*(a+b)/2))⁻¹‖ ≤
        2/η * Real.exp (-(Real.pi/2*|(a+b).im|)) := by
      rw [norm_inv, Real.exp_neg, show 2/η = (η/2)⁻¹ by ring, ← mul_inv]
      exact inv_anti₀ (by positivity) (cosLower a b η hη hlo hhi.le)
  · have hR : shape |s.im| * shape |t.im| *
        (‖(Complex.Gamma a)⁻¹‖ * ‖(Complex.Gamma b)⁻¹‖) ≤
        81 * (1+|s.im|)^2 * (1+|t.im|)^2 * Real.exp (Real.pi/2*(|a.im|+|b.im|)) := by
      rw [mul_mul_mul_comm (shape _) (shape _) _ _, mul_add (Real.pi/2), Real.exp_add]
      refine (mul_le_mul (gammaPiece s a hA ha' hau) (gammaPiece t b hB hb' hbv)
        (by unfold shape; positivity) (by positivity)).trans_eq (by ring)
    have h := combine s t a b η _ _ _ 81 hη (by positivity) (by positivity) (by norm_num)
      hW hR hI hau hbv
    have hq0 : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hz : 0 ≤ (q:ℝ)^(-(3/2)*η) := by positivity
    have hD : ‖D⁻¹‖ ≤ _ := archInv q a b η ha0 hb0 hlo hhi.le
    rw [div_eq_mul_inv,norm_mul]
    refine (mul_le_mul_of_nonneg_left hD (norm_nonneg _)).trans ?_
    have hnum : 16 * (81 : ℝ) / 200 ≤ 32 := by norm_num
    calc
      _ = 16 * (q:ℝ)^(-(3/2)*η) * (‖W s t‖ *
          (‖(Complex.Gamma a)⁻¹‖ * ‖(Complex.Gamma b)⁻¹‖) *
          ‖(Complex.cos (Real.pi*(a+b)/2))⁻¹‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
      _ = (16*81/200) * (Real.exp 21/η * (q:ℝ)^(-(3/2)*η) *
          (1+|s.im|)^2 * (1+|t.im|)^2 * J) := by unfold J; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hnum (by unfold J; positivity)).trans_eq (by ring)
  · have hR : shape |s.im| * shape |t.im| * ‖Complex.cos (Real.pi*(a-b)/2)‖ ≤
        9 * (1+|s.im|)^2 * (1+|t.im|)^2 * Real.exp (Real.pi/2*(|a.im|+|b.im|)) := by
      have hc := (cosUpper a b).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (show |(a-b).im| ≤ |a.im|+|b.im| by
          rw [Complex.sub_im]; exact abs_sub _ _) (by positivity)))
      exact (mul_le_mul (mul_le_mul (shapeSmall (abs_nonneg s.im)) (shapeSmall (abs_nonneg t.im))
        (by unfold shape; positivity) (by positivity)) hc (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h := combine s t a b η _ _ _ 9 hη (norm_nonneg _) (norm_nonneg _) (by norm_num)
      hW hR hI hau hbv
    change ‖W s t * (GouParityRecovery.h q 0 a b + GouParityRecovery.h q 1 a b) /
      (GouParityRecovery.h q 0 a b - GouParityRecovery.h q 1 a b)‖ ≤ _
    rw [mul_div_assoc, parity_quotient ha0 hb0, div_eq_mul_inv, norm_mul, norm_mul (Complex.cos _) _, ← mul_assoc]
    refine h.trans ?_
    have hnum : (9:ℝ)/200 ≤ 1/8 := by norm_num
    have hmul := mul_le_mul_of_nonneg_right hnum (show 0 ≤ Real.exp 21/η *
      (1+|s.im|)^2 * (1+|t.im|)^2 * J by unfold J; positivity)
    change _ ≤ Real.exp 21 / (8*η) * (1+|s.im|)^2 * (1+|t.im|)^2 * J
    convert hmul using 1 <;> ring
