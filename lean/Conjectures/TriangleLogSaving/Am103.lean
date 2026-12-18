import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsGammaStirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

namespace AM103
open Real
noncomputable section

def q (x : ℝ) : ℝ := x * (Real.log x - 1)

def ent (x y r : ℝ) : ℝ :=
  q x + q y - q (x+y) + x * Real.log (1+r) + y * Real.log ((1+r)/r)

theorem ent_bounds {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 0 < r) :
    0 ≤ ent x y r ∧ ent x y r ≤ (r*x-y)^2/(r*(x+y)) := by
  let u := (1+r)*x/(x+y)
  let v := ((1+r)/r)*y/(x+y)
  have huv : 0 < u ∧ 0 < v := by dsimp [u,v]; constructor <;> positivity
  have hxy : 0 < x+y := by positivity
  have h1r : 0 < 1+r := by positivity
  have he : ent x y r = x * Real.log u + y * Real.log v := by
    unfold ent q u v
    rw [Real.log_div (mul_ne_zero h1r.ne' hx.ne') hxy.ne',
        Real.log_div (mul_ne_zero (div_ne_zero h1r.ne' hr.ne') hy.ne') hxy.ne',
        Real.log_mul h1r.ne' hx.ne',
        Real.log_mul (div_ne_zero h1r.ne' hr.ne') hy.ne']
    ring
  rw [he]
  constructor
  · have a := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (inv_pos.mpr huv.1)) hx.le
    have b := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (inv_pos.mpr huv.2)) hy.le
    rw [Real.log_inv] at a b
    have hzero : x*(u⁻¹-1) + y*(v⁻¹-1) = 0 := by
      unfold u v
      field_simp [hx.ne',hy.ne',hr.ne',hxy.ne',h1r.ne']; ring
    linarith
  · have a := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos huv.1) hx.le
    have b := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos huv.2) hy.le
    have heq : x*(u-1) + y*(v-1) = (r*x-y)^2/(r*(x+y)) := by
      unfold u v
      field_simp [hr.ne', hxy.ne']; ring
    linarith

theorem ent_near {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : 1/2 ≤ r)
    (hd : |y-r*x| ≤ Real.sqrt x/10) : 0 ≤ ent x y r ∧ ent x y r ≤ 1/50 := by
  have hr0 : 0 < r := by linarith
  obtain ⟨h0,h1⟩ := ent_bounds hx hy hr0
  have hsq : (r*x-y)^2 ≤ x/100 := by
    have hnn : 0 ≤ Real.sqrt x/10 := by positivity
    have hds := mul_self_le_mul_self (abs_nonneg _) hd
    have he : (Real.sqrt x/10)^2 = x/100 := by nlinarith [Real.sq_sqrt hx.le]
    rw [← sq,← sq,sq_abs,he] at hds
    nlinarith only [hds]
  have hden : x/2 ≤ r*(x+y) := by
    calc
      x/2 = (1/2)*x := by ring
      _ ≤ r*x := mul_le_mul_of_nonneg_right hr hx.le
      _ ≤ r*(x+y) := by gcongr; linarith
  refine ⟨h0,h1.trans ?_⟩
  apply (div_le_iff₀ (show 0 < r*(x+y) by positivity)).mpr
  linarith

end
end AM103

namespace AM103
open AnalyticNumberTheory.AnalyticTools.Gamma
noncomputable section

def argZ (s t : ℝ) : ℂ := (s:ℂ) + (t:ℂ)*Complex.I

def stExp (s t : ℝ) : ℂ :=
  let z := argZ s t
  Complex.log z * (z-1/2) - z + stirlingRemainder z

theorem gamma_exp (s : ℝ) {t : ℝ} (ht : 0 < t) :
    Complex.Gamma (argZ s t) = (Real.sqrt (2*Real.pi):ℂ) * Complex.exp (stExp s t) := by
  have hs := add_mul_I_mem_slitPlane s ht.ne'
  change argZ s t ∈ Complex.slitPlane at hs
  rw [complex_gamma_eq_stirling hs,Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hs),
      mul_assoc,←Complex.exp_add]
  congr 2
  unfold stExp
  ring

theorem log_norm_bounds (s : ℝ) {t : ℝ} (ht : 0 < t) :
    0 ≤ Real.log ‖argZ s t‖ - Real.log t ∧
    Real.log ‖argZ s t‖ - Real.log t ≤ (s/t)^2/2 := by
  have hp : t ≤ ‖argZ s t‖ := by
    simpa [argZ,abs_of_pos ht] using (Complex.abs_im_le_norm (argZ s t))
  have hps : 0 < ‖argZ s t‖ := ht.trans_le hp
  have hnorm : ‖argZ s t‖ ^ 2 = s^2+t^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [argZ,pow_two]
  have hsq : (‖argZ s t‖/t)^2 = 1+(s/t)^2 := by
    rw [div_pow,hnorm,div_pow]
    field_simp
    ring
  have he := Real.log_le_sub_one_of_pos (show 0 < (‖argZ s t‖/t)^2 by positivity)
  rw [Real.log_pow,Real.log_div hps.ne' ht.ne',hsq] at he
  refine ⟨?_,by linarith⟩
  exact sub_nonneg.mpr (Real.log_le_log ht hp)

theorem im_stExp_bound {s t : ℝ} (hs : s ∈ Set.Icc (1/2:ℝ) 2) (ht : 1 ≤ t) :
    |(stExp s t).im - (q t+(s-1/2)*(Real.pi/2))| ≤ 7/t := by
  have ht0 : 0 < t := by linarith
  have hs0 : 0 ≤ s := by linarith [hs.1]
  have hformula : (stExp s t).im - (q t+(s-1/2)*(Real.pi/2)) =
      t*(Real.log ‖argZ s t‖ - Real.log t) -
        (s-1/2)*Real.arctan (s/t) + (stirlingRemainder (argZ s t)).im := by
    unfold stExp q
    simp only [Complex.add_im,Complex.sub_im,Complex.mul_im,Complex.log_re,Complex.log_im]
    have hre : (argZ s t).re = s := by simp [argZ]
    have him : (argZ s t).im = t := by simp [argZ]
    have ha : (argZ s t).arg = Real.pi/2 - Real.arctan (s/t) := arg_add_mul_I_of_pos ht0
    rw [show (argZ s t - (1/2:ℂ)).re = s-1/2 by simp [hre],
        show (1/2:ℂ).im = 0 by norm_num,him,ha]
    ring
  obtain ⟨hl0,hl1⟩ := log_norm_bounds s ht0
  have hA : |t*(Real.log ‖argZ s t‖ - Real.log t)| ≤ 2/t := by
    rw [abs_of_nonneg (mul_nonneg ht0.le hl0)]
    have hsSq : s^2 ≤ 4 := by nlinarith [hs.2]
    calc
      _ ≤ t*((s/t)^2/2) := mul_le_mul_of_nonneg_left hl1 ht0.le
      _ = (s^2/2)/t := by field_simp
      _ ≤ 2/t := by gcongr; linarith
  have hB : |(s-1/2)*Real.arctan (s/t)| ≤ 3/t := by
    have hr0 : 0 ≤ Real.arctan (s/t) := Real.arctan_nonneg.mpr (by positivity)
    rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hs.1) hr0)]
    calc
      _ ≤ (3/2)*(2/t) := by
        gcongr
        · linarith [hs.2]
        · exact (Real.arctan_le_self (by positivity)).trans (by gcongr; exact hs.2)
      _ = _ := by ring
  have hC : |(stirlingRemainder (argZ s t)).im| ≤ 2/t := by
    apply (Complex.abs_im_le_norm _).trans
    have hb := norm_stirlingRemainder_strip_le hs (by rwa [abs_of_pos ht0])
    change ‖stirlingRemainder (argZ s t)‖ ≤ _ at hb
    apply hb.trans
    rw [abs_of_pos ht0]
    norm_num
    rw [show (21:ℝ)/(12*t) = (7/4)/t by ring]
    exact (div_le_div_iff_of_pos_right ht0).mpr (by norm_num)
  rw [hformula]
  have h1 := abs_sub (t*(Real.log ‖argZ s t‖ - Real.log t))
    ((s-1/2)*Real.arctan (s/t))
  have h2 := abs_add_le
    (t*(Real.log ‖argZ s t‖ - Real.log t) - (s-1/2)*Real.arctan (s/t))
    (stirlingRemainder (argZ s t)).im
  exact h2.trans ((add_le_add h1 (le_refl _)).trans
    ((add_le_add (add_le_add hA hB) hC).trans_eq (by ring)))

def ph (x y r : ℝ) : ℝ :=
  Real.pi/2 + x*Real.log (1+r) + y*Real.log ((1+r)/r)

def exponent (x y r : ℝ) : ℂ :=
  stExp (1/2) x + stExp (1/2) y - stExp 2 (x+y) + Complex.I*(ph x y r:ℂ)

theorem exponent_ratio {x y r : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Complex.Gamma (argZ (1/2) x) * Complex.Gamma (argZ (1/2) y) /
      Complex.Gamma (argZ 2 (x+y)) * Complex.exp (Complex.I * (ph x y r:ℂ)) =
    (Real.sqrt (2*Real.pi):ℂ)*Complex.exp (exponent x y r) := by
  have hxy : 0 < x+y := by positivity
  have hs : (Real.sqrt (2*Real.pi):ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [gamma_exp _ hx,gamma_exp _ hy,gamma_exp _ hxy]
  unfold exponent
  rw [Complex.exp_add,Complex.exp_sub,Complex.exp_add]
  field_simp [hs,Complex.exp_ne_zero]

theorem phase_near {x y r : ℝ} (hx : 1000 ≤ x) (hy : 100 ≤ y) (hr : 1/2 ≤ r)
    (hd : |y-r*x| ≤ Real.sqrt x/10) :
    |(exponent x y r).im| ≤ Real.pi/3 := by
  have hhx : 1 ≤ x := by linarith
  have hhy : 1 ≤ y := by linarith
  have hxy : 1 ≤ x+y := by linarith
  have h1 := im_stExp_bound (by norm_num : (1/2:ℝ) ∈ Set.Icc (1/2) 2) hhx
  have h2 := im_stExp_bound (by norm_num : (1/2:ℝ) ∈ Set.Icc (1/2) 2) hhy
  have h3 := im_stExp_bound (by norm_num : (2:ℝ) ∈ Set.Icc (1/2) 2) hxy
  rw [abs_le] at h1 h2 h3
  have hxE : 7/x ≤ 7/1000 := by gcongr
  have hyE : 7/y ≤ 7/100 := by gcongr
  have hxyE : 7/(x+y) ≤ 7/1000 := by gcongr; linarith
  have hi : (exponent x y r).im =
      (stExp (1/2) x).im + (stExp (1/2) y).im - (stExp 2 (x+y)).im + ph x y r := by
    simp [exponent]
  have hen := ent_near (by linarith : 0 < x) (by linarith : 0 < y) hr hd
  have he : q x + q y - (q (x+y) + (2-1/2)*(Real.pi/2)) + ph x y r =
      ent x y r - Real.pi/4 := by unfold ent ph; ring
  rw [hi,abs_le]
  constructor <;> nlinarith only [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,hxE,hyE,hxyE,
    hen.1,hen.2,he,Real.pi_gt_three]

end
end AM103

namespace AM103
open AnalyticNumberTheory.AnalyticTools.Gamma
noncomputable section

def ker (x y : ℝ) : ℂ :=
  Complex.Gamma (argZ (1/2) x) * Complex.Gamma (argZ (1/2) y) /
    Complex.Gamma (argZ 2 (x+y))

def window (x y : ℝ) : ℝ := (x+y)*Real.sqrt (x+y)

def wave (x y r : ℝ) : ℂ := Complex.exp (Complex.I*(ph x y r:ℂ))

theorem re_wave (x y r : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (ker x y * wave x y r).re = ‖ker x y‖*Real.cos (exponent x y r).im := by
  have he : ker x y * wave x y r = (Real.sqrt (2*Real.pi):ℂ) * Complex.exp (exponent x y r) :=
    exponent_ratio hx hy
  have hw : ‖wave x y r‖ = 1 := by
    rw [wave,Complex.norm_exp]
    simp
  have hn : ‖ker x y‖ = Real.sqrt (2*Real.pi) * Real.exp (exponent x y r).re := by
    calc
      ‖ker x y‖ = ‖ker x y * wave x y r‖ := by rw [norm_mul,hw,mul_one]
      _ = _ := by rw [he,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [he,hn]
  simp [Complex.mul_re,Complex.exp_re,mul_assoc]

theorem mag_lb : ∃ a : ℝ, 0 < a ∧
    ∀ x y : ℝ, 1 ≤ x → 1 ≤ y → a ≤ window x y * ‖ker x y‖ := by
  obtain ⟨c,C,hc,hcC,hΓ⟩ := norm_complex_gamma_strip_bounds (1/2) 2
  have hC : 0 < C := hc.trans_le hcC
  refine ⟨c*c/C,by positivity,fun x y hx hy => ?_⟩
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hm : 0 < x+y := by positivity
  have hmx : 1 ≤ x+y := by linarith
  have ha := (hΓ (σ := (1/2)) (t := x) (by norm_num) (by rwa [abs_of_pos hx0])).1
  have hb := (hΓ (σ := (1/2)) (t := y) (by norm_num) (by rwa [abs_of_pos hy0])).1
  have hd := (hΓ (σ := 2) (t := x+y) (by norm_num) (by rwa [abs_of_pos hm])).2
  rw [abs_of_pos hx0,sub_self,Real.rpow_zero,mul_one] at ha
  rw [abs_of_pos hy0,sub_self,Real.rpow_zero,mul_one] at hb
  have hw : (x+y)^((2:ℝ)-1/2) = window x y := by
    unfold window
    rw [show (2:ℝ)-1/2=1+1/2 by norm_num, Real.rpow_add hm,Real.rpow_one,Real.sqrt_eq_rpow]
  rw [abs_of_pos hm,hw] at hd
  let A := Real.exp (-(Real.pi/2)*x)
  let B := Real.exp (-(Real.pi/2)*y)
  let D := Real.exp (-(Real.pi/2)*(x+y))
  have hA : 0 < A := Real.exp_pos _
  have hB : 0 < B := Real.exp_pos _
  have hD : 0 < D := Real.exp_pos _
  have hAB : A*B = D := by
    unfold A B D
    rw [←Real.exp_add]
    congr 1
    ring
  let U := ‖Complex.Gamma (argZ (1/2) x)‖
  let V := ‖Complex.Gamma (argZ (1/2) y)‖
  let W := ‖Complex.Gamma (argZ 2 (x+y))‖
  change c*A ≤ U at ha
  change c*B ≤ V at hb
  change W ≤ C*D*window x y at hd
  have hW : 0 < W := by
    unfold W
    rw [gamma_exp _ hm]
    exact norm_pos_iff.mpr (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
      (Complex.exp_ne_zero _))
  have hUV : ‖ker x y‖ = U*V/W := by unfold ker; rw [norm_div,norm_mul]
  have hprod : c*c*D ≤ U*V := by
    calc
      _ = (c*A)*(c*B) := by rw [←hAB]; ring
      _ ≤ _ := mul_le_mul ha hb (by positivity) (norm_nonneg _)
  have hgoal : c*c ≤ C*window x y*‖ker x y‖ := by
    apply (le_of_mul_le_mul_right ?_ hD)
    calc
      c*c*D ≤ U*V := hprod
      _ = W*‖ker x y‖ := by rw [hUV]; field_simp
      _ ≤ (C*D*window x y)*‖ker x y‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg _)
      _ = (C*window x y*‖ker x y‖)*D := by ring
  apply (div_le_iff₀ hC).mpr
  convert hgoal using 1; ring

theorem final : ∃ c T : ℝ, 0 < c ∧ 1 ≤ T ∧ ∀ x y r : ℝ,
    T ≤ x → 1/2 ≤ r → r ≤ 2 → |y-r*x| ≤ Real.sqrt x/10 → 0 < y →
    c ≤ window x y * (ker x y * wave x y r).re := by
  obtain ⟨a,ha,hm⟩ := mag_lb
  refine ⟨a/2,1000,by positivity,by norm_num,?_⟩
  intro x y r hx hr _ hd hy
  have hx0 : 0 < x := by linarith
  have hy100 : 100 ≤ y := by
    have hlow := (abs_le.mp hd).1
    have hRoot : Real.sqrt x/10 ≤ x/10 := by
      have hxx : x ≤ x^2 := by
        nlinarith only [mul_nonneg hx0.le (show 0 ≤ x-1 by linarith)]
      exact div_le_div_of_nonneg_right
        ((Real.sqrt_le_sqrt hxx).trans_eq (Real.sqrt_sq hx0.le)) (by norm_num)
    have hrx := mul_le_mul_of_nonneg_right hr hx0.le
    linarith
  have hphase := phase_near hx hy100 hr hd
  have hcos : 1/2 ≤ Real.cos (exponent x y r).im := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hphase
  have hb := hm x y (by linarith) (by linarith)
  rw [re_wave _ _ _ hx0 hy,←mul_assoc]
  calc
    a/2 = a*(1/2) := by ring
    _ ≤ _ := mul_le_mul hb hcos (by norm_num) (ha.le.trans hb)

end
end AM103
/-!
  AM103: phase-corrected Gamma kernel.

  The vertical-strip Stirling estimates are the verified
  AnalyticNumberTheory.AnalyticTools.Gamma development in
  Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.AnalyticToolsGammaStirling.
  The remaining derivation controls the frequency mismatch by the two-point
  relative entropy inequalities and keeps the constant phase shift.
  Source problem: ShueiTsuki, centered.triangle.log.saving, release v1, AM103.
  https://github.com/ShueiTsuki/centered.triangle.log.saving/releases/tag/v1
-/
theorem Conjectures.TriangleLogSaving.Am103 : (
open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∃ c T : ℝ, 0 < c ∧ 1 ≤ T ∧ ∀ x y r : ℝ,
 T ≤ x → 1/2 ≤ r → r ≤ 2 → |y-r*x| ≤ Real.sqrt x/10 → 0 < y →
 let ρ := fun t : ℝ => (1/2:ℂ)+Complex.I*t
 let G := Complex.Gamma (ρ x)*Complex.Gamma (ρ y)/Complex.Gamma (ρ x+ρ y+1)
 let P := Real.pi/2 + x*Real.log (1+r) + y*Real.log ((1+r)/r)
 c ≤ ((x+y)*Real.sqrt (x+y))*(G*e P).re
) := by
  obtain ⟨c,T,hc,hT,h⟩ := AM103.final
  refine ⟨c,T,hc,hT,?_⟩
  intro x y r hx hr1 hr2 hd hy
  have hsum : AM103.argZ (1/2) x + AM103.argZ (1/2) y + 1 =
      AM103.argZ 2 (x+y) := by
    unfold AM103.argZ
    push_cast
    ring
  let rho (t : ℝ) : ℂ := 1/2 + Complex.I*(t:ℂ)
  have he (t : ℝ) : rho t = AM103.argZ (1/2) t := by
    unfold rho AM103.argZ
    push_cast
    ring
  change c ≤ AM103.window x y *
    (Complex.Gamma (rho x) * Complex.Gamma (rho y) /
      Complex.Gamma (rho x + rho y + 1) * AM103.wave x y r).re
  simp only [he,hsum]
  exact h x y r hx hr1 hr2 hd hy
