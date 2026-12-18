import Conjectures.Goldbach.ZetaZeroCountExplicit
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open Finset ArithmeticFunction
noncomputable section
open Filter MeasureTheory

private def rrE (x : ℝ) := Complex.exp (Complex.I*(x:ℂ))
private lemma rrN (x : ℝ) : ‖rrE x‖ = 1 := by simp [rrE,Complex.norm_exp]
private lemma rrAdd (x y : ℝ) : rrE (x+y) = rrE x*rrE y := by
  rw [rrE,rrE,rrE,← Complex.exp_add,Complex.ofReal_add,mul_add]
private lemma rrZero : rrE 0 = 1 := by simp [rrE]
private lemma rrInv (x : ℝ) : rrE x*rrE (-x) = 1 := by rw [← rrAdd,add_neg_cancel,rrZero]
private lemma rrConj (x : ℝ) : star (rrE x) = rrE (-x) := by
  simp [rrE,← Complex.exp_conj]
private lemma rrSin (x : ℝ) :
    Complex.I*(Real.sin x:ℂ) = (rrE x-rrE (-x))/2 := by
  rw [Complex.ofReal_sin,Complex.sin,rrE,rrE,Complex.ofReal_neg,mul_neg,mul_comm Complex.I (x:ℂ)]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring
private def rrφ (u : ℝ) (j : ℕ) := u+2*Real.pi*(j:ℝ)/5
private def rrF (u : ℝ) (f : ℝ → ℂ) :=
  ∑ j ∈ range 5, rrE (-2*rrφ u j)*f (rrφ u j)
private lemma rrGeo (u k : ℝ) (hk : k ∈ Set.Ioo (0:ℝ) 5) (hi : ∃ n : ℕ, k = n) :
    (∑ j ∈ range 5, rrE (-k*rrφ u j)) = 0 := by
  let r := rrE (-k*2*Real.pi/5)
  have hr : r^5 = 1 := by
    obtain ⟨n,rfl⟩ := hi
    unfold r rrE
    rw [← Complex.exp_nat_mul]
    convert Complex.exp_int_mul_two_pi_mul_I (-(n:ℤ)) using 2
    push_cast;ring
  have hne : r ≠ 1 := by
    intro he
    obtain ⟨m,hm⟩ := Complex.exp_eq_one_iff.mp he
    have h1 := congrArg Complex.im hm
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.intCast_re,Complex.intCast_im,Complex.re_ofNat,Complex.im_ofNat] at h1
    have he' : -k/5 = m := by
      apply mul_right_cancel₀ (by positivity : (2:ℝ)*Real.pi ≠ 0)
      linarith
    obtain ⟨h2,h3⟩ := hk
    have h4 : (-1:ℤ) < m := by exact_mod_cast (show (-1:ℝ) < m by linarith)
    have h5 : m < 0 := by exact_mod_cast (show (m:ℝ) < 0 by linarith)
    omega
  have hsum : (∑ j ∈ range 5, r^j) = 0 := by
    rw [geom_sum_eq hne,hr,sub_self,zero_div]
  have heq (j : ℕ) : rrE (-k*rrφ u j) = rrE (-k*u)*r^j := by
    unfold rrφ r rrE
    rw [← Complex.exp_nat_mul,← Complex.exp_add]
    push_cast;congr 1;ring
  simp_rw [heq]
  rw [← mul_sum,hsum,mul_zero]

private def rrU (x φ : ℝ) := Complex.I*(Real.sin (x-φ):ℂ)
private lemma rrUnit (x φ : ℝ) : ‖rrU x φ‖ ≤ 1 := by
  rw [rrU,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact Real.abs_sin_le_one _
private lemma rrWeight (φ : ℝ) : rrE (-2*φ) = rrE (-φ)^2 := by
  rw [sq,← rrAdd];congr 1;ring
private lemma rrW (x φ : ℝ) :
    rrE (-φ)*rrU x φ = (rrE x*rrE (-φ)^2-rrE (-x))/2 := by
  rw [rrU,rrSin,sub_eq_add_neg x φ,rrAdd,neg_add,neg_neg,rrAdd]
  linear_combination -rrE (-x)/2*rrInv φ
private lemma rrMom (u : ℝ) (k : ℕ) (h : 0 < k) (h' : k < 5) :
    (∑ j ∈ range 5, rrE (-rrφ u j)^k) = 0 := by
  refine Eq.trans (sum_congr rfl (fun j _ => ?_)) (rrGeo u k
    ⟨by exact_mod_cast h,by exact_mod_cast h'⟩ ⟨k,rfl⟩)
  unfold rrE
  rw [← Complex.exp_nat_mul];push_cast;congr 1;ring
private lemma rrFc (u : ℝ) (c : ℂ) : rrF u (fun _ => c) = 0 := by
  unfold rrF
  rw [← sum_mul,rrGeo u 2 (by constructor <;> norm_num) ⟨2,by norm_num⟩,zero_mul]
private lemma rrFu (u x : ℝ) : rrF u (rrU x) = 0 := by
  have h (φ : ℝ) : rrE (-2*φ)*rrU x φ =
      rrE x/2*rrE (-φ)^3-rrE (-x)/2*rrE (-φ)^1 := by
    rw [rrWeight,sq,mul_assoc,rrW];ring
  unfold rrF
  simp_rw [h]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,rrMom u 3 (by decide) (by decide),
    rrMom u 1 (by decide) (by decide)]
  ring
private lemma rrFu2 (u x y : ℝ) :
    rrF u (fun φ => (rrU x φ+rrU y φ)^2) = 5*(rrE (-x)+rrE (-y))^2/4 := by
  let a := rrE x+rrE y
  let b := rrE (-x)+rrE (-y)
  have h (φ : ℝ) : rrE (-2*φ)*(rrU x φ+rrU y φ)^2 =
      a^2/4*rrE (-φ)^4-a*b/2*rrE (-φ)^2+b^2/4 := by
    rw [rrWeight,← mul_pow,mul_add,rrW,rrW];unfold a b;ring
  unfold rrF
  simp_rw [h]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,
    rrMom u 4 (by decide) (by decide),rrMom u 2 (by decide) (by decide),
    sum_const,card_range,nsmul_eq_mul]
  unfold b;norm_num;ring
private lemma rrFa (u : ℝ) (f g : ℝ → ℂ) :
    rrF u (fun φ => f φ+g φ) = rrF u f+rrF u g := by
  simp only [rrF,mul_add,sum_add_distrib]
private lemma rrFm (u : ℝ) (c : ℂ) (f : ℝ → ℂ) :
    rrF u (fun φ => c*f φ) = c*rrF u f := by
  unfold rrF
  rw [mul_sum];exact sum_congr rfl fun _ _ => by ring

private def rrG (x : ℝ) := if |x| ≤ 1 then Real.cos (Real.pi*x/2)^2 else 0
private def rrD (x : ℝ) := -Real.pi*max 0 (Real.cos (Real.pi*x/2))*Real.sin (Real.pi*x/2)
private lemma rrG0 (x : ℝ) : 0 ≤ rrG x := by unfold rrG;split <;> positivity
private lemma rrG1 (x : ℝ) : rrG x ≤ 1 := by
  unfold rrG;split
  · exact Real.cos_sq_le_one _
  norm_num
private lemma rrGhalf {x : ℝ} (hx : |x| ≤ 1/2) : 1/2 ≤ rrG x := by
  rw [rrG,if_pos (by linarith),Real.cos_sq,show 2*(Real.pi*x/2) = Real.pi*x by ring]
  have hh := mul_le_mul_of_nonneg_left hx Real.pi_pos.le
  have ht := Real.cos_nonneg_of_mem_Icc (x:=Real.pi*x)
    (by rw [Set.mem_Icc,← abs_le,abs_mul,abs_of_pos Real.pi_pos];linarith)
  linarith
private lemma rrGform {x : ℝ} (hx : |x| ≤ 3) :
    rrG x = (max 0 (Real.cos (Real.pi*x/2)))^2 := by
  have he : Real.cos (Real.pi*x/2) = Real.cos (Real.pi*|x|/2) := by
    rw [← Real.cos_abs (Real.pi*x/2),abs_div,abs_mul,abs_of_pos Real.pi_pos,
      abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold rrG
  rw [he]
  split
  next h =>
    rw [max_eq_right (Real.cos_nonneg_of_mem_Icc (by
      rw [Set.mem_Icc];constructor
      · nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le (abs_nonneg x)]
      · nlinarith [Real.pi_pos]))]
  next h =>
    have h1 : Real.cos (Real.pi*|x|/2) ≤ 0 := by
      rw [show Real.pi*|x|/2 = (Real.pi*|x|/2-Real.pi)+Real.pi by ring,Real.cos_add_pi]
      exact neg_nonpos.mpr (Real.cos_nonneg_of_mem_Icc (by
        rw [Set.mem_Icc];constructor <;> nlinarith [Real.pi_pos]))
    rw [max_eq_left h1];norm_num
private lemma rrClip (v w : ℝ) :
    |(max 0 v)^2-(max 0 w)^2-2*max 0 w*(v-w)| ≤ (v-w)^2 := by
  rcases le_total v 0 with hv|hv <;> rcases le_total w 0 with hw|hw
  · rw [max_eq_left hv,max_eq_left hw];simp;positivity
  · rw [max_eq_left hv,max_eq_right hw,abs_le];constructor <;> nlinarith
  · rw [max_eq_right hv,max_eq_left hw,abs_le];constructor <;> nlinarith
  · rw [max_eq_right hv,max_eq_right hw,abs_le];constructor <;> nlinarith [sq_nonneg (v-w)]
private lemma rrCos {x h : ℝ} (hh : |h| ≤ 1) :
    |Real.cos (x+h)-Real.cos x+Real.sin x*h| ≤ h^2 := by
  have ht := Complex.norm_exp_sub_one_sub_id_le
    (x:= (h:ℂ)*Complex.I) (by simpa [Complex.norm_real] using hh)
  have he : (Complex.exp ((x:ℂ)*Complex.I)*
      (Complex.exp ((h:ℂ)*Complex.I)-1-(h:ℂ)*Complex.I)).re =
      Real.cos (x+h)-Real.cos x+Real.sin x*h := by
    rw [mul_sub,mul_sub,mul_one,← Complex.exp_add,← add_mul,← Complex.ofReal_add,
      Complex.sub_re,Complex.sub_re,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_re,
      Complex.mul_re,Complex.exp_ofReal_mul_I_im]
    simp
  rw [← he]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  simpa [Complex.norm_real] using ht

private lemma rrDbd (x : ℝ) : |rrD x| ≤ 4 := by
  rw [rrD,abs_mul,abs_mul,abs_neg,abs_of_pos Real.pi_pos,abs_of_nonneg (le_max_left _ _)]
  exact (mul_le_mul (mul_le_mul Real.pi_le_four (max_le zero_le_one (Real.cos_le_one _))
    (le_max_left _ _) (by norm_num)) (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)).trans_eq
    (by ring)

set_option maxHeartbeats 900000 in
private lemma rrTaylor {x h : ℝ} (hx : |x| ≤ 2) (hh : |h| ≤ 1/10) :
    |rrG (x+h)-rrG x-rrD x*h| ≤ 12*h^2 := by
  have hx' : |x+h| ≤ 3 := (abs_add_le _ _).trans (by linarith)
  rw [rrGform hx',rrGform (by linarith : |x| ≤ 3),rrD,
    show Real.pi*(x+h)/2 = Real.pi*x/2 + Real.pi*h/2 by ring]
  let a := Real.pi*x/2
  let b := Real.pi*h/2
  let w := max 0 (Real.cos a)
  have hw : 0 ≤ w := le_max_left _ _
  have hw' : w ≤ 1 := max_le zero_le_one (Real.cos_le_one _)
  have hb : |b| ≤ 2*|h| := by
    unfold b
    rw [abs_div,abs_mul,abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [Real.pi_le_four,abs_nonneg h]
  have h1 := rrClip (Real.cos (a+b)) (Real.cos a)
  have h2 := Real.abs_cos_sub_cos_le (a+b) a
  rw [add_sub_cancel_left] at h2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs,sq_abs] at h3
  have h4 := rrCos (x:=a) (h:=b) (by linarith)
  have h5 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,mul_pow,sq_abs] at h5
  have he : (max 0 (Real.cos (a+b)))^2-w^2- -Real.pi*w*Real.sin a*h =
      ((max 0 (Real.cos (a+b)))^2-w^2-2*w*(Real.cos (a+b)-Real.cos a))+
      2*w*(Real.cos (a+b)-Real.cos a+Real.sin a*b) := by unfold b;ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*w)]
  exact (add_le_add (h1.trans h3) (mul_le_mul (by linarith : 2*w ≤ 2) h4 (abs_nonneg _)
    (by norm_num))).trans (by linarith)

private lemma rrVariation {x h δ : ℝ} (hx : |x| ≤ 2) (hh : |h| ≤ δ) (hd : δ ≤ 1/10) :
    |rrG (x+h)-rrG x| ≤ 6*δ := by
  have h1 := rrTaylor hx (hh.trans hd)
  have h2 := mul_le_mul (rrDbd x) hh (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at h2
  have h3 := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at h3
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [(abs_nonneg h).trans hh]

private lemma rrProd {x y h k δ : ℝ} (hx : |x| ≤ 2) (hy : |y| ≤ 2)
    (hh : |h| ≤ δ) (hk : |k| ≤ δ) (hd : δ ≤ 1/10) :
    |rrG (x+h)*rrG (y+k)-rrG x*rrG y-(rrD x*h*rrG y+rrG x*rrD y*k)| ≤ 60*δ^2 ∧
    |rrG (x+h)*rrG (y+k)-rrG x*rrG y| ≤ 12*δ := by
  have h0 := (abs_nonneg h).trans hh
  have hd1 := rrVariation hx hh hd
  have hd2 := rrVariation hy hk hd
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hh 2
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs] at h1 h2
  have h3 := mul_le_mul hd1 hd2 (abs_nonneg _) (by positivity)
  have h4 := mul_le_mul (rrTaylor hx (hh.trans hd)) (rrG1 y) (rrG0 y) (by positivity)
  have h5 := mul_le_mul (rrTaylor hy (hk.trans hd)) (rrG1 x) (rrG0 x) (by positivity)
  have h6 := mul_le_mul hd1 (rrG1 (y+k)) (rrG0 _) (by positivity)
  have h7 := mul_le_mul hd2 (rrG1 x) (rrG0 _) (by positivity)
  rw [← abs_mul] at h3
  rw [← abs_of_nonneg (rrG0 y),← abs_mul] at h4
  rw [← abs_of_nonneg (rrG0 x),← abs_mul] at h5 h7
  rw [← abs_of_nonneg (rrG0 (y+k)),← abs_mul] at h6
  rw [abs_le] at h3 h4 h5 h6 h7
  constructor <;> rw [abs_le] <;> constructor <;> linarith

private lemma rrExp {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/10) {z : ℂ} (hz : ‖z‖ ≤ 2*ε) :
    ‖Complex.exp z-(1+z+z^2/2)‖ ≤ 1/5*ε^2 ∧ ‖Complex.exp z-1‖ ≤ 4*ε := by
  have h1 := Complex.exp_bound (show ‖z‖ ≤ 1 by linarith) (n:=3) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h1
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hz 3
  have h3 := mul_le_mul_of_nonneg_right he' (sq_nonneg ε)
  refine ⟨?_,(Complex.norm_exp_sub_one_le (by linarith)).trans (by linarith)⟩
  linarith [sq_nonneg ε]

private def rrShift (L ε x φ : ℝ) := ε*Real.sin (x-φ)/L
private def rrLin (L ε p q x y φ : ℝ) :=
  rrD p*rrShift L ε x φ*rrG q+rrG p*rrD q*rrShift L ε y φ
private def rrZ (ε x y φ : ℝ) := (ε:ℂ)*(rrU x φ+rrU y φ)
private def rrPoly (L ε p q x y φ : ℝ) :=
  rrE x*rrE y*(((rrG p*rrG q:ℝ):ℂ)*(1+rrZ ε x y φ+(rrZ ε x y φ)^2/2)+
    (rrLin L ε p q x y φ:ℂ))
private def rrAtom (L ε p x φ : ℝ) :=
    (rrG (p+rrShift L ε x φ):ℂ)*rrE (x+ε*Real.sin (x-φ))
private lemma rrFshift (u L ε x : ℝ) :
    rrF u (fun φ => (rrShift L ε x φ:ℂ)) = 0 := by
  have he : (fun φ => (rrShift L ε x φ:ℂ)) =
      fun φ => ((ε:ℂ)/L*(-Complex.I))*rrU x φ := by
    funext φ
    unfold rrShift rrU;push_cast
    rw [mul_assoc,← mul_assoc (-Complex.I),neg_mul,Complex.I_mul_I];ring
  rw [he,rrFm,rrFu,mul_zero]
private lemma rrFlin (u L ε p q x y : ℝ) :
    rrF u (fun φ => (rrLin L ε p q x y φ:ℂ)) = 0 := by
  have he : (fun φ => (rrLin L ε p q x y φ:ℂ)) =
      fun φ => (rrD p:ℂ)*rrG q*(rrShift L ε x φ:ℂ) +
        (rrG p:ℂ)*rrD q*(rrShift L ε y φ:ℂ) := by
    funext φ;unfold rrLin;push_cast;ring
  rw [he,rrFa,rrFm,rrFm,rrFshift,rrFshift];ring
private lemma rrFpoly (u L ε p q x y : ℝ) :
    rrF u (rrPoly L ε p q x y) =
      5/8*(ε:ℂ)^2*(rrG p:ℂ)*rrG q*(2+rrE x*rrE (-y)+rrE y*rrE (-x)) := by
  have h1 : rrF u (rrZ ε x y) = 0 := by
    unfold rrZ;rw [rrFm,rrFa,rrFu,rrFu];ring
  have h2 : rrF u (fun φ => rrZ ε x y φ ^ 2/2) =
      ((ε:ℂ)^2/2)*(5*(rrE (-x)+rrE (-y))^2/4) := by
    simp only [rrZ,mul_pow,div_eq_mul_inv]
    conv_lhs =>
      arg 2
      ext φ
      rw [mul_right_comm]
    rw [rrFm,rrFu2];ring
  have he : rrE x*rrE y*(rrE (-x)+rrE (-y))^2 =
      2+rrE x*rrE (-y)+rrE y*rrE (-x) := by
    linear_combination (rrE y*rrE (-x)+2*rrE y*rrE (-y))*rrInv x +
      (rrE x*rrE (-y)+2)*rrInv y
  unfold rrPoly
  rw [rrFm,rrFa,rrFm,rrFa,rrFa,rrFc,h1,h2,rrFlin,← he]
  push_cast;ring
private lemma rrShiftBd {L ε : ℝ} (hl : 1 ≤ L) (he : 0 < ε) (x φ : ℝ) :
    |rrShift L ε x φ| ≤ ε/L := by
  have hl0 : 0 < L := by linarith
  rw [rrShift,abs_div,abs_mul,abs_of_pos he,abs_of_pos hl0]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_right he.le (Real.abs_sin_le_one _)) hl0.le

set_option maxHeartbeats 1500000 in
private lemma rrError {L ε p q : ℝ} (hl : 1 ≤ L) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hp : |p| ≤ 2) (hq : |q| ≤ 2) (x y φ : ℝ) :
    ‖rrAtom L ε p x φ*rrAtom L ε q y φ-rrPoly L ε p q x y φ‖ ≤
      rrG p*rrG q*(1/5*ε^2)+108*ε^2/L := by
  have hl0 : 0 < L := by linarith
  let a := rrG p*rrG q
  let b := rrG (p+rrShift L ε x φ)*rrG (q+rrShift L ε y φ)
  let d := rrLin L ε p q x y φ
  let z := rrZ ε x y φ
  have ha : 0 ≤ a := mul_nonneg (rrG0 _) (rrG0 _)
  have hz : ‖z‖ ≤ 2*ε := by
    unfold z rrZ
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (rrUnit x φ) (rrUnit y φ))) he.le).trans_eq (by ring)
  have hz' : Complex.exp z = rrE (ε*Real.sin (x-φ))*rrE (ε*Real.sin (y-φ)) := by
    unfold z rrZ rrU rrE
    rw [← Complex.exp_add];push_cast;congr 1;ring
  have hab : |b-a-d| ≤ 60*(ε/L)^2 ∧ |b-a| ≤ 12*(ε/L) :=
    rrProd hp hq (rrShiftBd hl he x φ) (rrShiftBd hl he y φ) ((div_le_self he.le hl).trans he')
  have hh : rrAtom L ε p x φ*rrAtom L ε q y φ-rrPoly L ε p q x y φ =
      rrE x*rrE y*((a:ℂ)*(Complex.exp z-(1+z+z^2/2))+
        (((b-a:ℝ):ℂ)*(Complex.exp z-1)+((b-a-d:ℝ):ℂ))) := by
    rw [rrAtom,rrAtom,rrAdd,rrAdd,rrPoly,hz']
    unfold b a d z;push_cast;ring
  rw [hh,norm_mul,norm_mul,rrN,rrN,one_mul,one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans ?_))
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (rrExp he he' hz).1 ha
  rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  refine (add_le_add (mul_le_mul hab.2 (rrExp he he' hz).2 (norm_nonneg _) (by positivity))
    hab.1).trans ?_
  have h1 := mul_le_mul_of_nonneg_left (div_le_self he.le hl) (by positivity : 0 ≤ ε/L)
  rw [sq]
  refine (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 60))).trans_eq ?_
  ring

private lemma rrLower (u : ℝ) (f g : ℝ → ℂ) {D : ℝ} (h : ∀ φ, ‖f φ-g φ‖ ≤ D) :
    (rrF u g).re - 5*D ≤ (rrF u f).re := by
  have h1 : ‖rrF u g-rrF u f‖ ≤ 5*D := by
    unfold rrF
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun _ => D) ?_).trans_eq (by simp))
    intro j _
    rw [← mul_sub,norm_mul,rrN,one_mul,norm_sub_rev]
    exact h _
  have h2 := (Complex.re_le_norm _).trans h1
  rw [Complex.sub_re] at h2
  linarith

private lemma rrPair {L ε p q : ℝ} (hl : 1 ≤ L) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hp : |p| ≤ 2) (hq : |q| ≤ 2) (x y u : ℝ) :
    ε^2/4*(rrG p*rrG q)+5*ε^2/4*((rrG p*(rrE x).re)*(rrG q*(rrE y).re))+
    5*ε^2/4*((rrG p*(rrE x).im)*(rrG q*(rrE y).im))-540*ε^2/L ≤
      (rrF u (fun φ => rrAtom L ε p x φ*rrAtom L ε q y φ)).re := by
  have h := rrLower u (fun φ => rrAtom L ε p x φ*rrAtom L ε q y φ)
    (rrPoly L ε p q x y) (rrError hl he he' hp hq x y)
  rw [rrFpoly,← rrConj,← rrConj] at h
  refine le_trans (le_of_eq ?_) h
  simp [Complex.mul_re,Complex.mul_im,Complex.div_ofNat_re,Complex.div_ofNat_im,
    Complex.add_re,Complex.add_im,pow_two]
  ring
private lemma rrSwap {ι : Type} (S : Finset ι) (u : ℝ) (f : ι → ℝ → ℂ) :
    (rrF u (fun φ => ∑ i ∈ S, f i φ)).re = ∑ i ∈ S, (rrF u (f i)).re := by
  unfold rrF
  simp only [mul_sum,Complex.re_sum]
  rw [sum_comm]

set_option maxHeartbeats 1500000 in
private lemma rrSquare {ι : Type} (S : Finset ι) {L ε : ℝ} (hl : 1 ≤ L)
    (he : 0 < ε) (he' : ε ≤ 1/10) (p x : ι → ℝ) (hp : ∀ i ∈ S, |p i| ≤ 2) (u : ℝ) :
    ε^2/4*(∑ i ∈ S, rrG (p i))^2-(S.card:ℝ)^2*(540*ε^2/L) ≤
      (rrF u (fun φ => (∑ i ∈ S, rrAtom L ε (p i) (x i) φ)^2)).re := by
  let f (i : ι) (φ : ℝ) := rrAtom L ε (p i) (x i) φ
  have h1 : (fun φ => (∑ i ∈ S, f i φ)^2) =
      fun φ => ∑ i ∈ S, ∑ j ∈ S, f i φ*f j φ := by
    funext φ;rw [sq,sum_mul_sum]
  change _ ≤ (rrF u (fun φ => (∑ i ∈ S, f i φ)^2)).re
  rw [h1,rrSwap]
  have hh := sum_le_sum (s:=S) fun i hi => sum_le_sum (s:=S) fun j hj =>
    rrPair hl he he' (hp i hi) (hp j hj) (x i) (x j) u
  refine le_trans ?_ (hh.trans_eq (sum_congr rfl fun i _ => (rrSwap S u
    (fun j φ => f i φ*f j φ)).symm))
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul,sum_const,nsmul_eq_mul]
  have h2 := mul_nonneg (by positivity : 0 ≤ 5*ε^2/4)
    (sq_nonneg (∑ i ∈ S, rrG (p i)*(rrE (x i)).re))
  have h3 := mul_nonneg (by positivity : 0 ≤ 5*ε^2/4)
    (sq_nonneg (∑ i ∈ S, rrG (p i)*(rrE (x i)).im))
  linarith

private def znM (y : ℝ) := analyticOrderNatAt riemannZeta ((1/2:ℂ)+(y:ℂ)*Complex.I)
private def znMain (T : ℝ) :=
  T/(2*Real.pi)*Real.log (T/(2*Real.pi*Real.exp 1))+7/8
private def znD (y : ℝ) := Real.log (y/(2*Real.pi))/(2*Real.pi)
private def znZ : Prop := ∀ T : ℝ, 3 ≤ T → ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0) ∧
      |((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) - znMain T| ≤
        0.2 * Real.log T + 5
private def znJ (Γ : Finset ℝ) (a b : ℝ) := Γ.filter (fun y => a < y ∧ y ≤ b)
private def znCnt (Γ : Finset ℝ) (a b : ℝ) := ∑ y ∈ znJ Γ a b, (znM y:ℝ)


set_option maxHeartbeats 900000 in
private lemma znDisc (Z : znZ) (rh : RiemannHypothesis) {a b : ℝ} (ha : 3 ≤ a) (hab : a ≤ b)
    (Γ : Finset ℝ) (hΓ : ∀ y : ℝ, a < y → y ≤ b → (y ∈ Γ ↔ 0 < znM y)) :
    |znCnt Γ a b - (znMain b - znMain a)| ≤ 0.2*Real.log a+0.2*Real.log b+10 := by
  obtain ⟨S,hS,h1⟩ := Z a ha
  obtain ⟨T,hT,h2⟩ := Z b (ha.trans hab)
  let L (y : ℝ) := (1/2:ℂ)+(y:ℂ)*Complex.I
  have hi (y : ℝ) : (L y).im = y := by simp [L]
  have hr (y : ℝ) : (L y).re = 1/2 := by norm_num [L]
  have hsub : S ⊆ T := by
    intro z hz
    obtain ⟨h,h',hx,hy,he⟩ := (hS z).mp hz
    exact (hT z).mpr ⟨h,h',hx,hy.trans hab,he⟩
  have himg : (znJ Γ a b).image L ⊆ T \ S := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨hg,hy1,hy2⟩ := mem_filter.mp hy
    have he : riemannZeta (L y) = 0 :=
      apply_eq_zero_of_analyticOrderNatAt_ne_zero ((hΓ y hy1 hy2).mp hg).ne'
    apply Finset.mem_sdiff.mpr
    rw [hT,hS,hr,hi]
    exact ⟨⟨by norm_num,by norm_num,by linarith,hy2,he⟩,fun h => hy1.not_ge h.2.2.2.1⟩
  let f (z : ℂ) := analyticOrderNatAt riemannZeta z
  have he : (∑ z ∈ (znJ Γ a b).image L, f z) = ∑ z ∈ T \ S, f z := by
    apply sum_subset himg
    intro z hz hn
    by_contra h0
    obtain ⟨hzt,hzs⟩ := mem_sdiff.mp hz
    obtain ⟨hu,hv,hw,hx,hz0⟩ := (hT z).mp hzt
    have hl : a < z.im := lt_of_not_ge fun h =>
      hzs ((hS z).mpr ⟨hu,hv,hw,h,hz0⟩)
    have htr : ¬ ∃ n : ℕ, z = -2*(n+1) := by
      rintro ⟨n,rfl⟩
      simp at hw
    have hn1 : z ≠ 1 := by intro h;subst z;simp at hw
    have hline : L z.im = z := Complex.ext ((hr _).trans (rh z hz0 htr hn1).symm) (hi _)
    have hm : 0 < znM z.im := by
      change 0 < f (L z.im)
      rw [hline];exact Nat.pos_of_ne_zero h0
    exact hn (mem_image.mpr ⟨z.im,mem_filter.mpr ⟨(hΓ _ hl hx).mpr hm,hl,hx⟩,hline⟩)
  rw [sum_image (show Set.InjOn L (znJ Γ a b) from fun x _ y _ h =>
    (hi x).symm.trans ((congrArg Complex.im h).trans (hi y)))] at he
  have hh := sum_sdiff (f:=f) hsub
  rw [← he] at hh
  have heq : (∑ z ∈ T, (f z:ℝ)) = znCnt Γ a b + ∑ z ∈ S, (f z:ℝ) := by
    unfold znCnt znM
    have ht := congrArg (fun n : ℕ => (n:ℝ)) hh.symm
    push_cast at ht
    exact ht
  push_cast at h1 h2
  unfold f at heq
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith


private lemma ynMain {a b : ℝ} (ha : 10 ≤ a) (hab : a ≤ b)
    (hla : 12 ≤ Real.log a) :
    b-a ≤ znMain b-znMain a ∧ znMain b-znMain a ≤ (b-a)*Real.log b := by
  have ha0 : 0 < a := by linarith
  have hp : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  have h1 := Real.log_le_log ha0 hab
  have h2 := Real.log_nonneg hp
  have h3 : Real.log (2*Real.pi) ≤ 3 := by
    have h := Real.log_le_log (by positivity : 0 < 2*Real.pi)
      (show 2*Real.pi ≤ 2^3 by linarith [Real.pi_le_four])
    rw [Real.log_pow] at h
    norm_num at h;linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h4 : a*(Real.log b-Real.log a) ≤ b-a := by
    rw [← Real.log_div (ha0.trans_le hab).ne' ha0.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos (ha0.trans_le hab) ha0)
    rw [div_sub_one ha0.ne',le_div_iff₀ ha0] at h
    rwa [mul_comm]
  have he : znMain b-znMain a = ((b-a)*(Real.log b-Real.log (2*Real.pi)-1)+
      a*(Real.log b-Real.log a))/(2*Real.pi) := by
    rw [znMain,znMain,Real.log_div (ha0.trans_le hab).ne' (by positivity),
      Real.log_div ha0.ne' (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_exp]
    ring
  rw [he,le_div_iff₀ (by positivity)]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left
      (show 2*Real.pi ≤ Real.log b-Real.log (2*Real.pi)-1 by linarith [Real.pi_le_four])
      (sub_nonneg.mpr hab),mul_nonneg ha0.le (sub_nonneg.mpr h1)]
  refine le_trans (b:=(b-a)*Real.log b/(2*Real.pi)) ?_
    (div_le_self (mul_nonneg (sub_nonneg.mpr hab) (by linarith)) hp)
  exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hab) h2]) (by positivity)


private def rrI {n : ℕ} (γ : Fin n → ℝ) (a b : ℝ) :=
    univ.filter (fun i => a < γ i ∧ γ i ≤ b)
private def rrList {n : ℕ} (γ : Fin n → ℝ) (T : ℝ) (K : ℕ) :=
    ∀ y : ℝ, (univ.filter (fun i => γ i = y)).card =
      if T-2 ≤ y ∧ y ≤ T+(K:ℝ)+2 then znM y else 0

private lemma rrCount (Z : znZ) (rh : RiemannHypothesis)
    {n K : ℕ} {γ : Fin n → ℝ} {T a b : ℝ} (hg : rrList γ T K)
    (ha : 3 ≤ a) (hab : a ≤ b) (ha' : T-2 ≤ a) (hb : b ≤ T+K+2) :
    |((rrI γ a b).card:ℝ)-(znMain b-znMain a)| ≤ 0.2*Real.log a+0.2*Real.log b+10 := by
  let Γ := univ.image γ
  have hm (y : ℝ) (hy : a < y) (hy' : y ≤ b) :
      (univ.filter (fun i => γ i = y)).card = znM y := by
    rw [hg,if_pos ⟨by linarith,by linarith⟩]
  have h := znDisc Z rh ha hab Γ (fun y hy hy' => by
    rw [← hm y hy hy',card_pos]
    simp [Γ,Finset.Nonempty])
  have hh : znCnt Γ a b = ((rrI γ a b).card:ℝ) := by
    have he : univ.filter (fun i => γ i ∈ znJ Γ a b) = rrI γ a b := by
      ext i
      simp [znJ,rrI,Γ]
    rw [znCnt,sum_congr rfl (fun y hy => congrArg (fun n : ℕ => (n:ℝ))
      (hm y (mem_filter.mp hy).2.1 (mem_filter.mp hy).2.2).symm),← Nat.cast_sum,
      sum_card_fiberwise_eq_card_filter,he]
  rwa [hh] at h

private lemma rrMainLow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hl : 20 ≤ Real.log a) :
    (b-a)*Real.log a/16 ≤ znMain b-znMain a := by
  have hb := ha.trans_le hab
  have hp : 0 < 2*Real.pi := by positivity
  have h1 := Real.log_le_log ha hab
  have h2 := Real.log_le_sub_one_of_pos hp
  have h3 : Real.log a/2 ≤ Real.log a-Real.log (2*Real.pi)-1 := by linarith [Real.pi_le_four]
  have h4 : (b-a)*Real.log a/16*(2*Real.pi) ≤
      b*(Real.log b-Real.log (2*Real.pi)-1)-a*(Real.log a-Real.log (2*Real.pi)-1) := by
    linarith only [mul_le_mul_of_nonneg_left h3 (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_left h1 hb.le,mul_le_mul_of_nonneg_left Real.pi_le_four
        (mul_nonneg (sub_nonneg.mpr hab) (by linarith : 0 ≤ Real.log a))]
  rw [znMain,znMain,Real.log_div hb.ne' (by positivity),Real.log_div ha.ne' (by positivity),
    Real.log_mul hp.ne' (Real.exp_ne_zero _),Real.log_exp]
  refine ((le_div_iff₀ hp).mpr h4).trans_eq ?_
  ring

private lemma rrCounts (Z : znZ) (rh : RiemannHypothesis) {n K : ℕ} {γ : Fin n → ℝ} {T : ℝ}
    (hg : rrList γ T K) (ht : 100 ≤ T) (hl : 100 ≤ Real.log T)
    (hk : 1000 ≤ (K:ℝ)) (hk' : (K:ℝ)+2 ≤ T) :
    (K:ℝ)*Real.log T/32 ≤ ((rrI γ T (T+K)).card:ℝ) ∧
      ∀ j ∈ range K, ((rrI γ (T+j-2) (T+j+3)).card:ℝ) ≤ 20*Real.log T := by
  have h0 : 0 < T := by linarith
  have hh (x : ℝ) (hx : T-2 ≤ x) (hx' : x ≤ T+K+2) :
      12 ≤ Real.log x ∧ Real.log x ≤ 2*Real.log T := by
    have h1 := Real.log_le_log (by positivity : 0 < T/2) (by linarith : T/2 ≤ x)
    have h2 := Real.log_le_log (by linarith : 0 < x) (by linarith : x ≤ 2*T)
    rw [Real.log_div h0.ne' (by norm_num)] at h1
    rw [Real.log_mul (by norm_num) h0.ne'] at h2
    constructor <;> linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  constructor
  · have h1 := (abs_le.mp (rrCount Z rh hg (by linarith : 3 ≤ T)
      (by linarith : T ≤ T+K) (by linarith) (by linarith))).1
    have h2 := rrMainLow h0 (by linarith : T ≤ T+K) (by linarith)
    have h3 := (hh (T+K) (by linarith) (by linarith)).2
    nlinarith
  intro j hj
  have hj' : (j:ℝ)+1 ≤ K := by exact_mod_cast mem_range.mp hj
  have hj0 : (0:ℝ) ≤ j := by positivity
  have h1 := (abs_le.mp (rrCount Z rh hg (by linarith : 3 ≤ T+j-2)
    (by linarith : T+j-2 ≤ T+j+3) (by linarith) (by linarith))).2
  have h2 := hh (T+j-2) (by linarith) (by linarith)
  have h3 := hh (T+j+3) (by linarith) (by linarith)
  have h4 := (ynMain (by linarith : 10 ≤ T+j-2) (by linarith : T+j-2 ≤ T+j+3) h2.1).2
  linarith

private def rrP {n : ℕ} (γ : Fin n → ℝ) (T : ℝ) (j : ℕ) (i : Fin n) :=
    γ i-T-(j:ℝ)-1/2
private def rrS {n : ℕ} (γ : Fin n → ℝ) (T : ℝ) (j : ℕ) :=
    univ.filter (fun i => |rrP γ T j i| ≤ 2)
private def rrMass {n : ℕ} (γ : Fin n → ℝ) (T : ℝ) (j : ℕ) :=
    ∑ i : Fin n, rrG (rrP γ T j i)

private lemma rrEnergy {n K : ℕ} {γ : Fin n → ℝ} {T : ℝ}
    (hk : 0 < (K:ℝ)) (hl : 0 ≤ Real.log T)
    (h : (K:ℝ)*Real.log T/32 ≤ ((rrI γ T (T+K)).card:ℝ)) :
    (K:ℝ)*Real.log T^2/4096 ≤ ∑ j ∈ range K, rrMass γ T j^2 := by
  have hm (i : Fin n) (hi : i ∈ rrI γ T (T+K)) :
      (1:ℝ)/2 ≤ ∑ j ∈ range K, rrG (rrP γ T j i) := by
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hi
    let k := ⌈γ i-T⌉₊
    have h3 : (k:ℝ) < γ i-T+1 := Nat.ceil_lt_add_one (by linarith)
    have h4 : γ i-T ≤ (k:ℝ) := Nat.le_ceil _
    have h5 : k ≤ K := Nat.ceil_le.mpr (by linarith)
    have h6 : (0:ℝ) < k := by linarith
    have h7 : 0 < k := by exact_mod_cast h6
    refine le_trans ?_ (single_le_sum (f:=fun j => rrG (rrP γ T j i))
      (fun j _ => rrG0 _) (mem_range.mpr (show k-1 < K by omega)))
    apply rrGhalf
    rw [rrP,Nat.cast_sub h7,Nat.cast_one,abs_le]
    constructor <;> linarith
  have hs : (K:ℝ)*Real.log T/64 ≤ ∑ j ∈ range K, rrMass γ T j := by
    unfold rrMass
    rw [sum_comm]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (rrI γ T (T+K)))
      (fun i _ _ => sum_nonneg fun _ _ => rrG0 _))
    refine le_trans ?_ (sum_le_sum hm)
    rw [sum_const,nsmul_eq_mul]
    linarith
  have h1 := pow_le_pow_left₀ (by positivity) hs 2
  have h2 := sq_sum_le_card_mul_sum_sq (s:=range K) (f:=rrMass γ T)
  rw [card_range] at h2
  apply le_of_mul_le_mul_left _ hk
  linarith

private def rrQ {n : ℕ} (γ : Fin n → ℝ) (T : ℝ) (K : ℕ) (L ε φ : ℝ) :=
  ∑ j ∈ range K, (∑ i : Fin n, rrAtom L ε (rrP γ T j i) (L*γ i) φ)^2
private lemma rrWindow {n : ℕ} (γ : Fin n → ℝ) (T : ℝ) (j : ℕ) {L ε : ℝ}
    (hl : 1 ≤ L) (he : 0 < ε) (he' : ε ≤ 1/10) (u : ℝ) :
    ε^2/4*(rrMass γ T j)^2-((rrS γ T j).card:ℝ)^2*(540*ε^2/L) ≤
      (rrF u (fun φ => (∑ i : Fin n, rrAtom L ε (rrP γ T j i) (L*γ i) φ)^2)).re := by
  have hG : rrMass γ T j = ∑ i ∈ rrS γ T j, rrG (rrP γ T j i) := by
    symm
    refine sum_subset (subset_univ _) (fun i _ hi => ?_)
    have hi' : ¬ |rrP γ T j i| ≤ 2 := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    rw [rrG,if_neg (by linarith)]
  have hA (φ : ℝ) : (∑ i : Fin n, rrAtom L ε (rrP γ T j i) (L*γ i) φ) =
      ∑ i ∈ rrS γ T j, rrAtom L ε (rrP γ T j i) (L*γ i) φ := by
    symm
    refine sum_subset (subset_univ _) (fun i _ hi => ?_)
    have hi' : ¬ |rrP γ T j i| ≤ 2 := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hh := (rrShiftBd hl he (L*γ i) φ).trans ((div_le_self he.le hl).trans he')
    have h1 := abs_sub_abs_le_abs_add (rrP γ T j i) (rrShift L ε (L*γ i) φ)
    rw [rrAtom,rrG,if_neg (by linarith),Complex.ofReal_zero,zero_mul]
  simp_rw [hA,hG]
  exact rrSquare _ hl he he' _ _ (fun _ hi => (mem_filter.mp hi).2) u

private lemma rrMeasure (good : Set ℝ) (hg : MeasurableSet good)
    (h : ∀ u : ℝ, ∃ j : ℕ, j < 5 ∧ rrφ u j ∈ good) :
    2*Real.pi/5 ≤ (volume (good ∩ Set.Ico 0 (2*Real.pi))).toReal := by
  let d := 2*Real.pi/5
  let I (j : ℕ) := good ∩ Set.Ico ((j:ℝ)*d) (((j:ℝ)+1)*d)
  let J (j : ℕ) := (fun u => u+(j:ℝ)*d) ⁻¹' I j
  have hp : 0 < d := by unfold d;positivity
  have hJ : Set.Ico 0 d ⊆ ⋃ j ∈ range 5, J j := by
    intro u hu
    obtain ⟨j,hj,hg'⟩ := h u
    refine Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr hj,?_,?_,?_⟩
    · change u+(j:ℝ)*d ∈ good
      rwa [show u+(j:ℝ)*d = rrφ u j by unfold rrφ d;ring]
    · linarith [hu.1]
    · linarith [hu.2]
  have hI : (⋃ j ∈ range 5, I j) ⊆ good ∩ Set.Ico 0 (2*Real.pi) := by
    intro u hu
    obtain ⟨j,hj,hj'⟩ := Set.mem_iUnion₂.mp hu
    have hs : (j:ℝ)+1 ≤ 5 := by exact_mod_cast mem_range.mp hj
    have h1 := mul_le_mul_of_nonneg_right hs hp.le
    have hd : 5*d = 2*Real.pi := by unfold d;ring
    exact ⟨hj'.1,(by positivity : 0 ≤ (j:ℝ)*d).trans hj'.2.1,by linarith [hj'.2.2]⟩
  have hdis : (↑(range 5) : Set ℕ).PairwiseDisjoint I := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr ?_
    intro x h1 h2
    rcases lt_or_gt_of_ne hij with hij'|hij'
    · have h3 : (i:ℝ)+1 ≤ j := by exact_mod_cast hij'
      linarith [h1.2.2,h2.2.1,mul_le_mul_of_nonneg_right h3 hp.le]
    have h3 : (j:ℝ)+1 ≤ i := by exact_mod_cast hij'
    linarith [h2.2.2,h1.2.1,mul_le_mul_of_nonneg_right h3 hp.le]
  have h1 : volume (Set.Ico 0 d) ≤ volume (good ∩ Set.Ico 0 (2*Real.pi)) := by
    refine (measure_mono hJ).trans ((measure_biUnion_finset_le _ _).trans ?_)
    have he (j : ℕ) : volume (J j) = volume (I j) := measure_preimage_add_right volume _ _
    simp_rw [he]
    rw [← measure_biUnion_finset hdis (fun _ _ => hg.inter measurableSet_Ico)]
    exact measure_mono hI
  have h2 := ENNReal.toReal_mono
    (ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_right) measure_Ico_lt_top)) h1
  rw [Real.volume_Ico,sub_zero,ENNReal.toReal_ofReal hp.le] at h2
  exact h2

private lemma rrGoodMeas {n : ℕ} (γ : Fin n → ℝ) (T : ℝ) (K : ℕ) (L ε c : ℝ) :
    MeasurableSet {φ : ℝ | c ≤ ‖rrQ γ T K L ε φ‖} := by
  have hg : Continuous rrG := by
    unfold rrG
    refine Continuous.if_le (by fun_prop) continuous_const (by fun_prop) continuous_const ?_
    intro x hx
    change |x| = 1 at hx
    change Real.cos (Real.pi*x/2)^2 = 0
    rw [← Real.cos_abs,abs_div,abs_mul,abs_of_pos Real.pi_pos,hx,mul_one,
      abs_of_pos (by norm_num : (0:ℝ)<2),Real.cos_pi_div_two]
    norm_num
  have hq : Continuous (rrQ γ T K L ε) := by
    unfold rrQ rrAtom rrShift rrE
    fun_prop
  exact (isClosed_le continuous_const hq.norm).measurableSet

set_option maxHeartbeats 1300000 in
private lemma rrTotal (Z : znZ) (rh : RiemannHypothesis) {n K : ℕ} {γ : Fin n → ℝ} {T L ε : ℝ}
    (hg : rrList γ T K) (ht : 100 ≤ T) (hl : 100 ≤ Real.log T)
    (hk : 1000 ≤ (K:ℝ)) (hk' : (K:ℝ)+2 ≤ T) (hL : 100000000000 ≤ L)
    (he : 0 < ε) (he' : ε ≤ 1/10) (u : ℝ) :
    1/20000*ε^2*(K:ℝ)*Real.log T^2 ≤ (rrF u (rrQ γ T K L ε)).re := by
  have h0 : 0 < L := by linarith
  have h1 : 0 < Real.log T := by linarith
  obtain ⟨hcnt,hmax⟩ := rrCounts Z rh hg ht hl hk hk'
  have hm := rrEnergy (by linarith) h1.le hcnt
  have h2 : 540/L ≤ 1/100000000 := by rw [div_le_iff₀ h0];linarith
  have hs (j : ℕ) (hj : j ∈ range K) :
      ε^2/4*(rrMass γ T j)^2-ε^2*Real.log T^2/250000 ≤
      (rrF u (fun φ => (∑ i : Fin n, rrAtom L ε (rrP γ T j i) (L*γ i) φ)^2)).re := by
    have hc : ((rrS γ T j).card:ℝ) ≤ 20*Real.log T := by
      refine le_trans ?_ (hmax j hj)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro i hi
      have h3 := abs_le.mp (mem_filter.mp hi).2
      unfold rrP at h3
      exact mem_filter.mpr ⟨mem_univ _,by linarith,by linarith⟩
    refine le_trans (sub_le_sub_left ?_ _) (rrWindow γ T j (by linarith : 1 ≤ L) he he' u)
    rw [show 540*ε^2/L = 540/L*ε^2 by ring]
    exact (mul_le_mul (pow_le_pow_left₀ (by positivity) hc 2)
      (mul_le_mul_of_nonneg_right h2 (sq_nonneg ε)) (by positivity) (by positivity)).trans_eq (by ring)
  unfold rrQ
  rw [rrSwap]
  refine le_trans ?_ (sum_le_sum hs)
  rw [sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg ε),
    show 0 ≤ ε^2*(K:ℝ)*Real.log T^2 by positivity]

private lemma rrFive (f : ℝ → ℂ) (u D : ℝ) (h : 5*D ≤ (rrF u f).re) :
    ∃ j : ℕ, j < 5 ∧ D ≤ ‖f (rrφ u j)‖ := by
  by_contra! ht
  have hh : (rrF u f).re < ∑ _j ∈ range 5, D := by
    rw [rrF,Complex.re_sum]
    refine sum_lt_sum_of_nonempty (by simp) ?_
    intro j hj
    refine (Complex.re_le_norm _).trans_lt ?_
    rw [norm_mul,rrN,one_mul]
    exact ht j (mem_range.mp hj)
  rw [sum_const,card_range,nsmul_eq_mul] at hh
  norm_num at hh;linarith


set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SR7 : (RiemannHypothesis →
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta ((1/2:ℂ) + (y:ℂ)*Complex.I)
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let g : ℝ → ℝ := fun x => if |x| ≤ 1 then (Real.cos (Real.pi*x/2))^2 else 0
∃ c T₀ : ℝ, 0 < c ∧ 10 ≤ T₀ ∧ ∀ T ε : ℝ, T₀ ≤ T → 0 < ε → ε ≤ 1/10 →
let K := ⌊Real.sqrt T⌋₊
let L := 3*Real.log T/2
∀ (n : ℕ) (γ : Fin n → ℝ),
  (∀ y : ℝ, ((Finset.univ : Finset (Fin n)).filter (fun i => γ i = y)).card =
    if T-2 ≤ y ∧ y ≤ T+(K:ℝ)+2 then mult y else 0) →
let Q : (ℝ → ℝ) → ℝ → ℂ := fun f t =>
  ∑ j ∈ Finset.range K, (∑ i : Fin n,
    (g (f (γ i) - T - (j:ℝ) - 1/2):ℂ) * e (t*f (γ i)))^2
let good : Set ℝ := {φ : ℝ | c*ε^2*(K:ℝ)*Real.log T^2 ≤
  ‖Q (fun t => t + ε*Real.sin (L*t-φ)/L) L‖}
(∀ u : ℝ, ∃ j : ℕ, j < 5 ∧ u + 2*Real.pi*(j:ℝ)/5 ∈ good) ∧
2*Real.pi/5 ≤ (MeasureTheory.volume (good ∩ Set.Ico 0 (2*Real.pi))).toReal) := by
  intro rh mult e g
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (1000000:ℝ)).and (Real.tendsto_log_atTop.eventually_ge_atTop 100000000000))
  refine ⟨1/100000,T₀,by norm_num,by linarith [(hT₀ T₀ le_rfl).1],?_⟩
  intro T ε hT he he' K L n γ hg Q good
  obtain ⟨ht,hl⟩ := hT₀ T hT
  have ht0 : 0 < T := by linarith
  have hL : 100000000000 ≤ L := by unfold L;linarith
  have hL0 : 0 < L := by linarith
  have hk : 1000 ≤ (K:ℝ) := by
    have h1 : 1000 ≤ Real.sqrt T := by rw [Real.le_sqrt (by norm_num) ht0.le];linarith
    exact_mod_cast (Nat.le_floor (by norm_num;exact h1 : ((1000:ℕ):ℝ) ≤ Real.sqrt T))
  have hk' : (K:ℝ)+2 ≤ T := by
    have h1 : (K:ℝ) ≤ Real.sqrt T := Nat.floor_le (by positivity)
    nlinarith [Real.sq_sqrt ht0.le]
  have heq : good = {φ : ℝ | 1/100000*ε^2*(K:ℝ)*Real.log T^2 ≤ ‖rrQ γ T K L ε φ‖} := by
    ext φ
    simp only [good,Set.mem_setOf_eq]
    have h1 : Q (fun t => t+ε*Real.sin (L*t-φ)/L) L = rrQ γ T K L ε φ := by
      unfold Q rrQ
      refine sum_congr rfl fun j _ => congrArg (fun w : ℂ => w^2) (sum_congr rfl fun i _ => ?_)
      rw [rrAtom,rrP,rrShift,
        show γ i+ε*Real.sin (L*γ i-φ)/L-T-(j:ℝ)-1/2 =
          γ i-T-(j:ℝ)-1/2+ε*Real.sin (L*γ i-φ)/L by ring,
        show L*(γ i+ε*Real.sin (L*γ i-φ)/L) = L*γ i+ε*Real.sin (L*γ i-φ) by field_simp]
      rfl
    rw [h1]
  have h5 (u : ℝ) : ∃ j : ℕ, j < 5 ∧ rrφ u j ∈ good := by
    rw [heq]
    refine rrFive _ u _ ?_
    exact le_trans (le_of_eq (by ring)) (rrTotal Conjectures.Goldbach.ZetaZeroCountExplicit rh
      (γ:=γ) (K:=K) (T:=T) hg (by linarith) (by linarith) hk hk' hL he he' u)
  exact ⟨h5,rrMeasure good (by rw [heq];exact rrGoodMeas _ _ _ _ _ _) h5⟩
