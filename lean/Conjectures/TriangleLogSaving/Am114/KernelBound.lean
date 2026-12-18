import Conjectures.TriangleLogSaving.Am114.Explicit
namespace MEdge
open MeasureTheory Set AM110Seed AnalyticNumberTheory.RiemannZeta
noncomputable section

def core (L s y : ℝ) : ℂ :=
  ((2/(1+(y-s)^2):ℝ):ℂ)*jet (cz (y-s)) L

def tiny (L : ℝ) := (2+2*L)*Real.exp (-L)

theorem tiny_nn {L : ℝ} (hl : 0 ≤ L) : 0 ≤ tiny L := by unfold tiny; positivity

theorem critical_bound {L : ℝ} (hl : 0 ≤ L) (s y : ℝ) :
    ‖plot L (-s) (critPt y) - core L s y‖ ≤ 4*tiny L*(1/(4+(y-s)^2)) := by
  let d := y-s
  have hc : critPt y-1/2+cz (-s) = cz d := by
    unfold critPt cz d; push_cast; ring
  have hc2 : 1-(cz d)^2 = ((1+d^2:ℝ):ℂ) := by
    unfold cz; rw [mul_pow,Complex.I_sq]; push_cast; ring
  have hd : 0 < 1+d^2 := by positivity
  have hm : ((1+d^2:ℝ):ℂ) * (plot L (-s) (critPt y) - core L s y) =
      -((Real.exp (-L):ℂ)*(1+jet (cz d) (2*L)+cap L (cz d))) := by
    rw [mul_sub,plot,hc,←hc2,shape_id hl,hc2]
    unfold core
    change 2 * jet (cz d) L - _ - ((1+d^2:ℝ):ℂ) *
      (((2/(1+d^2):ℝ):ℂ)*jet (cz d) L) = _
    rw [←mul_assoc, ←Complex.ofReal_mul, mul_div_cancel₀ _ hd.ne',Complex.ofReal_ofNat]
    ring
  have hb : (1+d^2) * ‖plot L (-s) (critPt y) - core L s y‖ ≤ tiny L := by
    have hh := congrArg norm hm
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,norm_neg,norm_mul,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at hh
    rw [hh,tiny,mul_comm _ (Real.exp (-L))]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · simpa [jet_norm,cz_re,one_add_one_eq_two] using norm_add_le (1:ℂ) (jet (cz d) (2*L))
    · simpa [cz_re] using cap_norm hl (cz d)
  rw [←mul_div_assoc,mul_one]
  apply (le_div_iff₀ (by positivity : 0 < 4+(y-s)^2)).mpr
  calc
    _ ≤ ‖plot L (-s) (critPt y) - core L s y‖ * (4*(1+d^2)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      change 4 + d^2 ≤ _
      nlinarith [sq_nonneg d]
    _ = 4*((1+d^2)*‖plot L (-s) (critPt y) - core L s y‖) := by ring
    _ ≤ _ := by gcongr

theorem core_bound (L s y : ℝ) :
    ‖core L s y‖ ≤ 2*(4/(4+(y-s)^2)) := by
  rw [core,norm_mul,jet_norm,cz_re,zero_mul,Real.exp_zero,mul_one,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2/(1+(y-s)^2))]
  field_simp
  nlinarith [sq_nonneg (y-s)]

theorem root_power {x : ℝ} (hx : 1 ≤ x) :
    Real.exp ((1/2)*Real.log x) = Real.sqrt x ∧
    1+Real.log x ≤ 3*Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hh : Real.exp ((1/2)*Real.log x) = Real.sqrt x := by
    rw [mul_comm,←Real.rpow_def_of_pos hx0, Real.sqrt_eq_rpow]
  refine ⟨hh,?_⟩
  have h := Real.add_one_le_exp ((1/2)*Real.log x)
  rw [hh] at h
  linarith [Real.sqrt_nonneg x]

theorem pole_size {x : ℝ} (hx : 1 ≤ x) (s : ℝ) :
    ‖plot (Real.log x) (-s) 1‖ ≤ 90*Real.sqrt x / (1+|s|) := by
  let z : ℂ := 1-1/2+cz (-s)
  let L := Real.log x
  have hz : z.re = 1/2 := by norm_num [z,cz,Complex.mul_re]
  have hi : |z.im| = |s| := by norm_num [z,cz,Complex.mul_im]
  have hl := Real.log_nonneg hx
  have hx0 : 0 < x := by linarith
  obtain ⟨he,hs⟩ := root_power hx
  have hn := shape_num hl z
  rw [hz,bound,max_eq_right (by norm_num : (0:ℝ) ≤ 1/2),he,
    show 1/2*(2*Real.log x) = Real.log x by ring,Real.exp_log hx0,Real.exp_neg,
    Real.exp_log hx0] at hn
  have hr : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have ht : x⁻¹*(1+x+2*Real.log x*x) ≤ 2+2*Real.log x := by
    rw [←div_eq_inv_mul]
    apply (div_le_iff₀ hx0).mpr
    linarith
  have hd := denom_min z (by rw [hz]; norm_num) (by rw [hz];norm_num)
  rw [hi] at hd
  apply (le_div_iff₀ (by positivity : 0 < 1+|s|)).mpr
  calc
    _ ≤ ‖shape L z‖ * (9*‖1-z^2‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      nlinarith [abs_nonneg s,sq_nonneg |s|]
    _ = 9*(‖1-z^2‖*‖shape (Real.log x) z‖) := by unfold L; ring
    _ ≤ _ := by linarith

theorem trivial_size {L : ℝ} (hl : 0 ≤ L) (s : ℝ) (n : ℕ) :
    ‖plot L (-s) (trivialZetaZero n)‖ ≤ 2*tiny L * (1/((n:ℝ)+1)^2) := by
  let z := trivialZetaZero n-1/2+cz (-s)
  have hz : z.re = -2*((n:ℝ)+1)-1/2 := by norm_num [z,trivialZetaZero,cz,Complex.mul_re]
  have hn : (0:ℝ) ≤ n := by positivity
  have hr : z.re ≤ -1 := by rw [hz]; linarith
  have h1 : (n:ℝ)+1 ≤ ‖1-z‖ := by
    apply le_trans _ (Complex.abs_re_le_norm _)
    rw [Complex.sub_re,Complex.one_re,hz]
    apply le_trans _ (le_abs_self _)
    linarith
  have h2 : (n:ℝ)+1 ≤ ‖1+z‖ := by
    apply le_trans _ (Complex.abs_re_le_norm _)
    rw [Complex.add_re,Complex.one_re,hz]
    apply le_trans _ (neg_le_abs _)
    linarith
  have hd : ((n:ℝ)+1)^2 ≤ ‖1-z^2‖ := by
    rw [show (1:ℂ)-z^2 = (1-z)*(1+z) by ring, norm_mul,sq]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  rw [←mul_div_assoc,mul_one]
  apply (le_div_iff₀ (by positivity : 0 < ((n:ℝ)+1)^2)).mpr
  refine (mul_le_mul_of_nonneg_left hd (norm_nonneg _)).trans ?_
  rw [mul_comm]
  apply (shape_num hl z).trans
  have hq : Real.exp (z.re*L) ≤ Real.exp (-L) := by
    exact Real.exp_le_exp.mpr (by nlinarith)
  have ht : Real.exp (z.re*(2*L)) ≤ 1 := by
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  unfold bound tiny
  rw [max_eq_left (show z.re ≤ 0 by linarith),zero_mul,Real.exp_zero]
  nlinarith [mul_le_mul_of_nonneg_left ht (Real.exp_pos (-L)).le,
    mul_nonneg hl (Real.exp_pos (-L)).le]

end
end MEdge
