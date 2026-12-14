import Mathlib
import Conjectures.Goldbach.GrhGoldbachExceptionDensity

/-! Local copy of Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorWindow from Goldbach-Proofs/goldbach-proofs at commit 7ba6228076419572c41843f9324be0c75834ab02. Original proof and attributions retained. Only packaging and module names differ. -/

namespace LaplaceMajorModelPackage

open Complex MeasureTheory Set

namespace LaplaceMajorWindow
noncomputable section

private def d (b : ℝ) : ℂ := 1-2*(Real.pi:ℂ)*b*I
private def E (y b : ℝ) : ℂ := exp ((↑(-2*Real.pi*b*y):ℂ)*I)
private def K (n : ℕ) (y b : ℝ) : ℂ := E y b / (d b)^n

private lemma norm_E (y b : ℝ) : ‖E y b‖ = 1 := by simp [E,norm_exp]

private lemma norm_d (b : ℝ) : ‖d b‖^2 = 1+(2*Real.pi*b)^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [d]
  ring

private lemma one_le_d (b : ℝ) : 1 ≤ ‖d b‖ := by
  nlinarith [norm_d b,norm_nonneg (d b),sq_nonneg (2*Real.pi*b)]

private lemma int_K (n : ℕ) (hn : 2 ≤ n) (y : ℝ) : Integrable (K n y) := by
  apply integrable_inv_one_add_sq.mono'
  · exact (by unfold K E d; fun_prop : Measurable (K n y)).aestronglyMeasurable
  filter_upwards with b
  rw [K,norm_div,norm_E,norm_pow,one_div]
  apply inv_anti₀ (by positivity)
  calc
    1+b^2 ≤ ‖d b‖^2 := by
      rw [norm_d,mul_pow]
      have hπ : 1 ≤ (2*Real.pi)^2 := one_le_pow₀ (by linarith [Real.pi_gt_three])
      nlinarith only [mul_le_mul_of_nonneg_right hπ (sq_nonneg b)]
    _ ≤ _ := pow_le_pow_right₀ (one_le_d b) hn

private lemma full (y : ℝ) (hy : 0 ≤ y) :
    (∫ b, K 3 y b) = (y:ℂ)^2*Complex.exp (-(y:ℂ))/2 := by
  let c : ℂ := 2*(Real.pi:ℂ)*I
  let u := E y
  let v := fun b : ℝ => ((d b)^2)⁻¹
  let du := fun b : ℝ => (-c*y)*u b
  let dv := fun b : ℝ => (2*c)/(d b)^3
  have hd (b : ℝ) : d b ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (one_le_d b))
  have hu (b : ℝ) : HasDerivAt u (du b) b := by
    have hh := (((hasDerivAt_id' (b:ℂ)).const_mul (-c*y)).cexp).comp_ofReal
    convert hh using 1
    · funext t
      dsimp [u,E,c]
      push_cast
      congr 1
      ring
    · dsimp [du,u,E,c]
      push_cast
      ring_nf
  have hv (b : ℝ) : HasDerivAt v (dv b) b := by
    have hD := ((hasDerivAt_const (b:ℂ) (1:ℂ)).sub ((hasDerivAt_id' (b:ℂ)).const_mul c)).comp_ofReal
    have hD' : HasDerivAt d (-c) b := by
      convert hD using 1
      · funext t; dsimp [d,c]; ring
      · ring
    convert ((hD'.pow 2).inv (pow_ne_zero _ (hd b))) using 1; dsimp [v,dv]; field_simp [hd b]
  have H0 : u*v = K 2 y := by funext b; rfl
  have H1 : u*dv = fun b => (2*c)*K 3 y b := by funext b; dsimp [u,dv,K];ring
  have H2 : du*v = fun b => (-c*y)*K 2 y b := by funext b; dsimp [du,v,u,K];ring
  have H := integral_mul_deriv_eq_deriv_mul_of_integrable (u:=u) (v:=v) (u':=du) (v':=dv)
    (fun b _ => hu b) (fun b _ => hv b)
    (by rw [H1];exact (int_K 3 (by decide) y).const_mul _)
    (by rw [H2];exact (int_K 2 (by decide) y).const_mul _)
    (by rw [H0];exact int_K 2 (by decide) y)
  change (∫ b, (u*dv) b) = -(∫ b, (du*v) b) at H
  rw [H1,H2,integral_const_mul,integral_const_mul] at H
  have hc : c ≠ 0 := by dsimp [c]; exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  rcases hy.eq_or_lt with rfl|hy
  · simp at H ⊢
    exact (H.resolve_left hc)
  · have arch := GoldbachDensity.archimedean_integral (a:=1) (by norm_num) hy
    have h2 : (∫ b, K 2 y b) = y*Complex.exp (-(y:ℂ)) := by
      simpa [K,d,E] using arch
    rw [h2] at H
    apply mul_left_cancel₀ (a:=2*c) (mul_ne_zero (by norm_num) hc)
    linear_combination H

private lemma tail (y L : ℝ) (hL : 0 < L) :
    ‖(∫ b in -L..L, K 3 y b) - ∫ b, K 3 y b‖ ≤ 1/L^2 := by
  let f := K 3 y
  have hf := int_K 3 (by decide) y
  change ‖(∫ b in -L..L, f b) - ∫ b, f b‖ ≤ _
  rw [intervalIntegral.integral_of_le (by linarith : -L≤L),
    ← integral_add_compl measurableSet_Ioc hf,sub_add_cancel_left,norm_neg,
    compl_Ioc,setIntegral_union (Set.disjoint_left.mpr (fun x hx hx' => by
      have hx₁ : x ≤ -L := hx
      have hx₂ : L < x := hx'
      linarith)) measurableSet_Ioi hf.integrableOn hf.integrableOn]
  have hmajor (b : ℝ) (hb : 0 < |b|) : ‖f b‖ ≤ 1/|b|^3 := by
    rw [show ‖f b‖ = 1/‖d b‖^3 by rw [show f b=E y b/(d b)^3 by rfl,norm_div,norm_E,norm_pow]]
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_left₀ (abs_nonneg _) _ 3
    have him := Complex.abs_im_le_norm (d b)
    have hdi : (d b).im = -(2*Real.pi*b) := by simp [d]
    rw [hdi,abs_neg,abs_mul,abs_of_pos (by positivity : 0<2*Real.pi)] at him
    exact (le_mul_of_one_le_left (abs_nonneg b) (by linarith [Real.pi_gt_three])).trans him
  have hI := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hL
  have hmass : (∫ t in Ioi L, t^(-3:ℝ)) = 1/(2*L^2) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hL]
    norm_num [Real.rpow_neg hL.le,one_div]
    ring
  have hcomp {g : ℝ → ℂ} (hg : Integrable g)
      (hdom : ∀ t ∈ Ioi L, ‖g t‖ ≤ 1/t^3) : ‖∫ t in Ioi L, g t‖ ≤ 1/(2*L^2) := by
    apply (norm_integral_le_integral_norm _).trans
    rw [← hmass]
    apply setIntegral_mono_on hg.norm.integrableOn hI measurableSet_Ioi
    intro t ht
    simpa only [Real.rpow_neg (hL.trans ht).le,Real.rpow_ofNat,one_div] using hdom t ht
  have hl : ‖∫ t in Iic (-L), f t‖ ≤ 1/(2*L^2) := by
    rw [← integral_comp_neg_Ioi]
    apply hcomp hf.comp_neg
    intro t ht
    have hp := hL.trans ht
    simpa [abs_of_pos hp] using hmajor (-t) (by simpa [abs_of_pos hp] using hp)
  have hr := hcomp hf (fun t ht => by simpa [abs_of_pos (hL.trans ht)] using hmajor t (by simpa [abs_of_pos (hL.trans ht)] using hL.trans ht))
  exact (norm_add_le ..).trans ((add_le_add hl hr).trans_eq (by ring))

end
end LaplaceMajorWindow

open LaplaceMajorWindow

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtLaplaceSqrtMajorWindow : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let V := fun b : ℝ =>
      ((Real.sqrt Real.pi/2 : ℝ) : ℂ)*(1-((2*Real.pi*b : ℝ) : ℂ)*Complex.I)^((-(3/2 : ℝ)) : ℂ)
    ∀ (y L : ℝ), 0 ≤ y → 1 ≤ L →
      ‖(∫ b : ℝ in (-L)..L, (V b)^2*e (-y*b))-
        ((Real.pi*y^2*Real.exp (-y)/8 : ℝ) : ℂ)‖ ≤ 1/L^2) := by
  intro e V y L hy hL
  let A : ℂ := ((Real.pi/4 : ℝ):ℂ)
  have hh (b : ℝ) : (V b)^2 * e (-y*b) = A*K 3 y b := by
    have hp : ((d b)^((-(3/2 : ℝ)):ℂ))^2 = ((d b)^3)⁻¹ := by
      rw [← Complex.cpow_mul_nat,show ((-(3/2 : ℝ)):ℂ)*(2:ℕ) = -((3:ℕ):ℂ) by push_cast;norm_num,
        Complex.cpow_neg,Complex.cpow_natCast]
    have hsq : ((Real.sqrt Real.pi : ℝ):ℂ)^2 = (Real.pi:ℂ) := by
      rw [← Complex.ofReal_pow,Real.sq_sqrt Real.pi_pos.le]
    have hd : 1-((2*Real.pi*b:ℝ):ℂ)*I = d b := by simp [d]
    have he : e (-y*b) = E y b := by
      dsimp [e,E]
      congr 3 <;> ring
    dsimp only [V]
    rw [hd,mul_pow,hp,he,Complex.ofReal_div,Complex.ofReal_ofNat,div_pow,hsq]
    dsimp only [K,A]
    push_cast
    ring
  simp_rw [hh]
  rw [intervalIntegral.integral_const_mul]
  have main : ((Real.pi*y^2*Real.exp (-y)/8:ℝ):ℂ) = A*(∫ b, K 3 y b) := by
    rw [full y hy]
    dsimp [A]
    push_cast
    ring
  rw [main,←mul_sub,norm_mul]
  apply (mul_le_mul_of_nonneg_left (tail y L (by linarith)) (norm_nonneg A)).trans
  apply mul_le_of_le_one_left (by positivity)
  dsimp [A]
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  linarith [Real.pi_lt_four]

end LaplaceMajorModelPackage
