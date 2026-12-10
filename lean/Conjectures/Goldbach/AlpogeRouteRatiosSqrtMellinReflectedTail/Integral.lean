import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinReflectedTail.Envelope
import Conjectures.Goldbach.AlpogeRouteRatiosExplicitLogDerivativeTail.PolyTail

open Set Filter MeasureTheory Complex ReflectedExteriorCompose
namespace SqrtReflected
noncomputable section

/-! 反射算术因子与可测性证明沿用已核验的 ExplicitReflectedExterior。
本节将移位后的 Mellin 包络与二次多项式的尾积分结合。 -/

def integrand (q : ℕ) (η : ℝ) (m₀ m₁ : ℂ) (p : ℝ×ℝ) : ℂ :=
  let s := ReflectedExteriorW.point η p.1
  let t := ReflectedExteriorW.point η p.2
  let X := ReflectedExteriorX.xfactor q
  W s t * (m₀*X 0 s*X 0 t + m₁*X 1 s*X 1 t) * kernel q (s+t)

def scale (q : ℕ) (η : ℝ) (m₀ m₁ : ℂ) : ℝ :=
  Real.exp 20 * (20:ℝ)^(-2-2*η)*((q:ℝ)/Real.pi)^(-2*η) *
    (‖m₀‖+‖m₁‖)*budget q (2*η)*(1+1/(2*η))*(1/(2*η)+8/7)

private theorem scale_nonneg (q : ℕ) (η : ℝ) (hη : 0<η) (m₀ m₁ : ℂ) :
    0 ≤ scale q η m₀ m₁ := by
  have hb := budget_nonneg q (2*η)
  unfold scale
  positivity

private theorem sum_re (η u v : ℝ) : (ReflectedExteriorW.point η u+ReflectedExteriorW.point η v).re=1+2*η := by
  simp only [Complex.add_re, ReflectedExteriorW.point_re]
  ring

private theorem measurableIntegrand (q : ℕ) (η : ℝ) (hη : 0<η) (hη' : η≤1/16) (m₀ m₁ : ℂ) :
    Measurable (integrand q η m₀ m₁) := by
  let s (p : ℝ×ℝ) : ℂ := ReflectedExteriorW.point η p.1
  let t (p : ℝ×ℝ) : ℂ := ReflectedExteriorW.point η p.2
  have hs : Continuous s := by dsimp [s,ReflectedExteriorW.point]; fun_prop
  have ht : Continuous t := by dsimp [t,ReflectedExteriorW.point]; fun_prop
  have hs0 (p : ℝ×ℝ) : 0<(s p).re := by unfold s; rw [ReflectedExteriorW.point_re]; linarith
  have ht0 (p : ℝ×ℝ) : 0<(t p).re := by unfold t; rw [ReflectedExteriorW.point_re]; linarith
  have hs1 (p : ℝ×ℝ) : (s p).re<1 := by unfold s; rw [ReflectedExteriorW.point_re]; linarith
  have ht1 (p : ℝ×ℝ) : (t p).re<1 := by unfold t; rw [ReflectedExteriorW.point_re]; linarith
  have hn (p : ℝ×ℝ) : s p+t p≠1 := by
    intro h
    have hx := congrArg Complex.re h
    change (ReflectedExteriorW.point η p.1+ReflectedExteriorW.point η p.2).re=(1:ℂ).re at hx
    rw [sum_re,Complex.one_re] at hx
    linarith
  have hn' (p : ℝ×ℝ) : 2-(s p+t p)≠1 := by
    intro h
    apply hn p
    linear_combination -h
  have hk := measurableKernel q (hs.add ht) hn hn'
  have hm (e : ℕ) (m : ℂ) : Measurable (fun p =>
      m * ReflectedExteriorX.xfactor q e (s p) * ReflectedExteriorX.xfactor q e (t p)) :=
    (measurable_const.mul (measurableX q e hs hs0 hs1)).mul (measurableX q e ht ht0 ht1)
  unfold integrand
  simp_rw [shifted]
  have hs' : Continuous (fun p => s p + (1/2:ℂ)) := hs.add continuous_const
  have ht' : Continuous (fun p => t p + (1/2:ℂ)) := ht.add continuous_const
  have hpos (z : ℂ) (hz : 0<z.re) : 0<(z+1/2).re := by rw [Complex.add_re]; norm_num; linarith
  exact ((measurableW hs' ht' (fun p => hpos _ (hs0 p)) (fun p => hpos _ (ht0 p))).mul ((hm 0 m₀).add (hm 1 m₁))).mul hk

private theorem kernel_bound (q : ℕ) (hq : 0<q) (η u v : ℝ) (hη : 0<η) (hη' : η≤1/16) :
    ‖kernel q (ReflectedExteriorW.point η u+ReflectedExteriorW.point η v)‖ ≤
      budget q (2*η)*(1+|u|)*(1+|v|)*(1/(2*η)+8/7)*(1+1/(2*η)) := by
  let r := ReflectedExteriorW.point η u+ReflectedExteriorW.point η v
  let δ := 2*η
  let y := |u+v|
  let d := Real.sqrt (δ^2+y^2)
  have hδ : 0<δ := by unfold δ; positivity
  have hδ' : δ≤1/8 := by unfold δ; linarith
  have hr : r.re=1+δ := sum_re η u v
  have him : r.im=u+v := by simp [r,Complex.add_im,ReflectedExteriorW.point_im]
  have h := ExteriorKernelProof.bound q hq r δ hδ hδ' hr
  dsimp only at h
  rw [him] at h
  change ‖kernel q r‖ ≤ budget q δ*(1+y)*(1/d+8/7)*
    min (1+1/δ) ((1+δ+y)*(1/d+1/(1+δ))) at h
  have hd : δ≤d := Real.le_sqrt_of_sq_le (by linarith only [sq_nonneg y])
  have hD := one_div_le_one_div_of_le hδ hd
  have hY : 1+y≤(1+|u|)*(1+|v|) := by
    unfold y
    nlinarith only [abs_add_le u v, mul_nonneg (abs_nonneg u) (abs_nonneg v)]
  have hB := budget_nonneg q δ
  have hy : 0≤y := abs_nonneg _
  have hd0 := hδ.trans_le hd
  have h1 : budget q δ*(1+y)*(1/d+8/7) ≤
      budget q δ*((1+|u|)*(1+|v|))*(1/δ+8/7) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hY hB) (add_le_add_left hD _)
      (by positivity) (by positivity)
  refine h.trans ?_
  calc
    _ ≤ (budget q δ*((1+|u|)*(1+|v|))*(1/δ+8/7))*(1+1/δ) :=
      mul_le_mul h1 (min_le_left _ _) (by
        exact le_min (by positivity) (by positivity)) (by positivity)
    _ = _ := by unfold δ; ring

private theorem factor_bound (q : ℕ) (hq : 0<q) (η u v : ℝ) (hη : 0<η) (hη' : η≤1/16)
    (m₀ m₁ : ℂ) :
    ‖m₀*ReflectedExteriorX.xfactor q 0 (ReflectedExteriorW.point η u)*ReflectedExteriorX.xfactor q 0 (ReflectedExteriorW.point η v) +
      m₁*ReflectedExteriorX.xfactor q 1 (ReflectedExteriorW.point η u)*ReflectedExteriorX.xfactor q 1 (ReflectedExteriorW.point η v)‖ ≤
      (9/4)*((q:ℝ)/Real.pi)^(-2*η)*(‖m₀‖+‖m₁‖) := by
  let b : ℝ := ((q:ℝ)/Real.pi)^(-η)*(3/2)
  have hb : 0≤b := by unfold b; positivity
  have hqR : 0<(q:ℝ)/Real.pi := div_pos (by exact_mod_cast hq) Real.pi_pos
  have h1 (m : ℂ) (e : ℕ) :
      ‖m*ReflectedExteriorX.xfactor q e (ReflectedExteriorW.point η u)*ReflectedExteriorX.xfactor q e (ReflectedExteriorW.point η v)‖ ≤
      ‖m‖*b*b := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (ReflectedExteriorX.bound q e hq η u hη hη')
      (norm_nonneg _)) (ReflectedExteriorX.bound q e hq η v hη hη')
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) hb)
  refine (norm_add_le _ _).trans ((add_le_add (h1 m₀ 0) (h1 m₁ 1)).trans_eq ?_)
  rw [show -2*η= -η + -η by ring,Real.rpow_add hqR]
  unfold b
  ring


theorem point_bound (q : ℕ) (hq : 0<q) (η : ℝ) (hη : 0<η) (hη' : η≤1/16) (m₀ m₁ : ℂ)
    (p : ℝ×ℝ) : ‖integrand q η m₀ m₁ p‖ ≤ (324*scale q η m₀ m₁)*BLogTail.product (5/4) 1 p := by
  obtain ⟨u,v⟩ := p
  have hW := bound η u v hη hη'
  have hX := factor_bound q hq η u v hη hη' m₀ m₁
  have hK := kernel_bound q hq η u v hη hη'
  have hWX := mul_le_mul hW hX (norm_nonneg _) (by positivity)
  have h := mul_le_mul hWX hK (norm_nonneg _) (by positivity)
  unfold integrand
  dsimp only
  rw [norm_mul,norm_mul]
  refine h.trans ?_
  have hp (x : ℝ) : (1+|x|)^2 ≤ BLogTail.poly 1 |x| := by
    unfold BLogTail.poly
    nlinarith [abs_nonneg x,sq_nonneg |x|]
  have hP := mul_le_mul (hp u) (hp v) (sq_nonneg _) (BLogTail.poly_nonneg (by norm_num) (abs_nonneg _))
  have hnn := scale_nonneg q η hη m₀ m₁
  have hh := mul_le_mul_of_nonneg_left hP (show 0 ≤ 324*scale q η m₀ m₁ *
    Real.exp (-(5/4)*|u|)*Real.exp (-(5/4)*|v|) by positivity)
  unfold BLogTail.product BLogTail.profile
  dsimp only
  rw [show -(5/4:ℝ)*(|u|+|v|) = -(5/4:ℝ)*|u| + -(5/4)*|v| by ring,Real.exp_add]
  unfold scale at hh ⊢
  linarith only [hh]

def A (x : ℝ) : ℝ := (1+x)^2/(5/4)+2*(1+x)/(5/4)^2+2/(5/4)^3

private theorem tail_le {x : ℝ} (hx : 0≤x) : BLogTail.tailA (5/4) 1 x ≤ 9/4*A x := by
  unfold BLogTail.tailA BLogTail.poly A
  norm_num [div_eq_mul_inv] at *
  nlinarith only [sq_nonneg x,hx]

theorem finish (q : ℕ) (hq : 0<q) (η T : ℝ) (hη : 0<η) (hη' : η≤1/16) (hT : 0≤T)
    (m₀ m₁ : ℂ) :
    Integrable (integrand q η m₀ m₁) ∧
      (∫ p in BLogTail.outside T, ‖integrand q η m₀ m₁ p‖) ≤
        128*Real.pi*Real.exp 4*scale q η m₀ m₁*Real.exp (-(5/4)*T)*A 0*A T := by
  let k : ℝ := 5/4
  let S := BLogTail.outside T
  let c : ℝ := 324*scale q η m₀ m₁
  let F := integrand q η m₀ m₁
  have hP := BLogTail.product_integrable (by norm_num : 0<k) (by norm_num : (0:ℝ)≤1)
  have hP' : Integrable (fun p => c*BLogTail.product k 1 p) := hP.const_mul c
  have hc : 0≤c := mul_nonneg (by norm_num) (scale_nonneg q η hη m₀ m₁)
  have hf := measurableIntegrand q η hη hη' m₀ m₁
  have hpt (p : ℝ×ℝ) : ‖F p‖≤c*BLogTail.product k 1 p := point_bound q hq η hη hη' m₀ m₁ p
  have hi : Integrable F := hP'.mono' hf.aestronglyMeasurable (Eventually.of_forall hpt)
  refine ⟨hi,?_⟩
  have hA (x : ℝ) (hx : 0≤x) : 0≤A x := by unfold A; positivity
  have ht0 (x : ℝ) (hx : 0≤x) : 0≤BLogTail.tailA k 1 x := by
    unfold BLogTail.tailA k
    have := BLogTail.poly_nonneg (by norm_num : (0:ℝ)≤1) hx
    positivity
  have h4 : (5/2:ℝ)^4 ≤ Real.exp 4 := by
    rw [show (4:ℝ)=(4:ℕ)*(1:ℝ) by norm_num, Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    linarith [Real.exp_one_gt_d9]
  have hnum : (324*8*(9/4)^2:ℝ) ≤ 128*Real.pi*Real.exp 4 := by
    have h := mul_le_mul Real.pi_gt_three.le h4 (by norm_num) Real.pi_pos.le
    linarith only [h]
  calc
    (∫ p in S,‖F p‖) ≤ ∫ p in S,c*BLogTail.product k 1 p :=
      integral_mono hi.norm.integrableOn hP'.integrableOn hpt
    _ = c*(∫ p in S,BLogTail.product k 1 p) := integral_const_mul _ _
    _ ≤ c*(8*Real.exp (-k*T)*BLogTail.tailA k 1 0*BLogTail.tailA k 1 T) :=
      mul_le_mul_of_nonneg_left (BLogTail.outside_bound (by norm_num) (by norm_num) hT) hc
    _ ≤ c*(8*Real.exp (-k*T)*(9/4*A 0)*(9/4*A T)) := by
      apply mul_le_mul_of_nonneg_left _ hc
      exact mul_le_mul (mul_le_mul_of_nonneg_left (tail_le le_rfl) (by positivity)) (tail_le hT)
        (ht0 T hT) (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (hA 0 le_rfl)))
    _ = (324*8*(9/4)^2) * (scale q η m₀ m₁*Real.exp (-k*T)*A 0*A T) := by unfold c; ring
    _ ≤ _ := by
      have hnn := scale_nonneg q η hη m₀ m₁
      have h0 := hA 0 le_rfl
      have h1 := hA T hT
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hnum
        (show 0 ≤ scale q η m₀ m₁*Real.exp (-k*T)*A 0*A T by positivity)
end
end SqrtReflected
