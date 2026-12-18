import Conjectures.Goldbach.ZetaZeroCountExplicit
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

private def znM (y : ℝ) := analyticOrderNatAt riemannZeta ((1/2:ℂ)+(y:ℂ)*Complex.I)
private def znMain (T : ℝ) :=
  T/(2*Real.pi)*Real.log (T/(2*Real.pi*Real.exp 1))+7/8
private def znD (y : ℝ) := Real.log (y/(2*Real.pi))/(2*Real.pi)
private def znZ : Prop := ∀ T : ℝ, 3 ≤ T → ∃ Z : Finset ℂ,
      (∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ 0 < s.im ∧ s.im ≤ T ∧ riemannZeta s = 0) ∧
      |((∑ ρ ∈ Z, analyticOrderNatAt riemannZeta ρ : ℕ) : ℝ) - znMain T| ≤
        0.2 * Real.log T + 5
private def znPhase (y z : ℝ) := y*Real.log (2*y/(y+z))+z*Real.log (2*z/(y+z))-3*Real.pi/4
private def znH (y z : ℝ) :=
  ((2*Real.sqrt (2*Real.pi)*(y+z)^(-3/2:ℝ):ℝ):ℂ) *
  Complex.exp (Complex.I * (znPhase y z : ℂ))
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

private lemma znDer {x : ℝ} (hx : 0 < x) : HasDerivAt znMain (znD x) x := by
  have h1 := (hasDerivAt_id' x).div_const (2*Real.pi)
  have h2 := ((hasDerivAt_id' x).div_const (2*Real.pi*Real.exp 1)).log (by positivity)
  have h := (h1.mul h2).add_const (7/8:ℝ)
  convert h using 1
  · rfl
  unfold znD
  rw [← div_div x (2*Real.pi) (Real.exp 1),Real.log_div (by positivity) (Real.exp_ne_zero _),
    Real.log_exp]
  field_simp;ring
private lemma znDC {a b : ℝ} (ha : 0 < a) : ContinuousOn znD (Set.Icc a b) := by
  unfold znD
  exact (continuousOn_id.div_const _ |>.log (fun x hx => by
    have := ha.trans_le hx.1
    change x/(2*Real.pi) ≠ 0
    positivity)).div_const _

private lemma znFTC {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℂ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x) (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ x in Set.Icc a b, g x) = f b - f a := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  rw [← Set.uIcc_of_le hab] at hf hg
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hf hg.intervalIntegrable

private def znErr (Γ : Finset ℝ) (a b : ℝ) (f : ℝ → ℂ) :=
    (∑ y ∈ znJ Γ a b, (znM y:ℂ)*f y) - ∫ y in Set.Icc a b, (znD y:ℂ)*f y
private lemma znByParts {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {f g : ℝ → ℂ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x) (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ x in Set.Icc a b, (znD x:ℂ)*f x) =
      ((znMain b-znMain a:ℝ):ℂ)*f b -
        ∫ x in Set.Icc a b, ((znMain x-znMain a:ℝ):ℂ)*g x := by
  have hm (x : ℝ) (hx : x ∈ Set.uIcc a b) :
      HasDerivAt (fun x => ((znMain x-znMain a:ℝ):ℂ)) (znD x:ℂ) x := by
    rw [Set.uIcc_of_le hab] at hx
    exact ((znDer (ha.trans_le hx.1)).sub_const _).ofReal_comp
  have hc : ContinuousOn (fun x => (znD x:ℂ)) (Set.Icc a b) :=
    Complex.continuous_ofReal.comp_continuousOn (znDC ha)
  rw [← Set.uIcc_of_le hab] at hf hg hc
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u':=fun x => (znD x:ℂ))
    hm hf hc.intervalIntegrable hg.intervalIntegrable
  rw [intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc,sub_self,Complex.ofReal_zero,
    zero_mul,sub_zero] at hi
  rw [hi];abel

private def znStep (Γ : Finset ℝ) (a b : ℝ) (g : ℝ → ℂ) (x : ℝ) :=
  ∑ y ∈ znJ Γ a b, (znM y:ℂ)*(Set.Ici y).indicator g x
private lemma znStepEq (Γ : Finset ℝ) (a b : ℝ) (g : ℝ → ℂ) {x : ℝ} (hx : x ≤ b) :
    znStep Γ a b g x = (znCnt Γ a x:ℂ)*g x := by
  have he : znJ Γ a x = (znJ Γ a b).filter (fun y => y ≤ x) := by
    ext y
    simp only [znJ,mem_filter]
    exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.trans hx⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2.1,h.2⟩⟩
  rw [znCnt,he,Complex.ofReal_sum,sum_mul,sum_filter]
  refine sum_congr rfl fun y _ => ?_
  simp [Set.indicator,mul_ite]

private lemma znStepInt (Γ : Finset ℝ) {a b : ℝ} {f g : ℝ → ℂ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x) (hg : ContinuousOn g (Set.Icc a b)) :
    IntegrableOn (znStep Γ a b g) (Set.Icc a b) volume ∧
    (∫ x in Set.Icc a b, znStep Γ a b g x) =
      (znCnt Γ a b:ℂ)*f b - ∑ y ∈ znJ Γ a b, (znM y:ℂ)*f y := by
  have hi (y : ℝ) (_ : y ∈ znJ Γ a b) : IntegrableOn
      (fun x => (znM y:ℂ)*(Set.Ici y).indicator g x) (Set.Icc a b) volume :=
    (hg.integrableOn_Icc.indicator measurableSet_Ici).const_mul _
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold znStep
  rw [integral_finsetSum _ hi,znCnt,Complex.ofReal_sum,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun y hy => ?_
  obtain ⟨_,h1,h2⟩ := mem_filter.mp hy
  have he : Set.Icc a b ∩ Set.Ici y = Set.Icc y b := by
    ext x
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h1.le.trans h.1,h.2⟩,h.1⟩⟩
  have hsub := Set.Icc_subset_Icc h1.le (le_refl b)
  rw [integral_const_mul,setIntegral_indicator measurableSet_Ici,he,
    znFTC h2 (fun x hx => hf x (hsub hx)) (hg.mono hsub),Complex.ofReal_natCast,mul_sub]


set_option maxHeartbeats 700000 in
private lemma znAbel (Γ : Finset ℝ) {a b R F G : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hR : 0 ≤ R) (hd : ∀ x ∈ Set.Icc a b, |znCnt Γ a x-(znMain x-znMain a)| ≤ R)
    {f g : ℝ → ℂ} (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (g x) x)
    (hg : ContinuousOn g (Set.Icc a b)) (hb : ‖f b‖ ≤ F)
    (hG : ∀ x ∈ Set.Icc a b, ‖g x‖ ≤ G) :
    ‖znErr Γ a b f‖ ≤ R*F+R*G*(b-a) := by
  obtain ⟨hi,he⟩ := znStepInt Γ hf hg
  let U (x : ℝ) := ((znMain x-znMain a:ℝ):ℂ)*g x
  have hm : ContinuousOn znMain (Set.Icc a b) :=
    fun x hx => (znDer (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  have hu : IntegrableOn U (Set.Icc a b) volume :=
    ((Complex.continuous_ofReal.comp_continuousOn (hm.sub continuousOn_const)).mul hg).integrableOn_Icc
  have heq : znErr Γ a b f = ((znCnt Γ a b-(znMain b-znMain a):ℝ):ℂ)*f b -
      ∫ x in Set.Icc a b, znStep Γ a b g x - U x := by
    rw [znErr,znByParts ha hab hf hg,integral_sub hi hu,he,Complex.ofReal_sub (znCnt Γ a b) (znMain b-znMain a)]
    unfold U
    ring
  rw [heq]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hd b ⟨hab,le_rfl⟩) hb (norm_nonneg _) hR
  have hnorm (x : ℝ) (hx : x ∈ Set.Icc a b) : ‖znStep Γ a b g x-U x‖ ≤ R*G := by
    rw [znStepEq Γ a b g hx.2]
    unfold U
    rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hd x hx) (hG x hx) (norm_nonneg _) hR
  simpa only [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab)] using
    (norm_setIntegral_le_of_norm_le_const (μ:=volume) measure_Icc_lt_top hnorm)

private lemma znPder {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    HasDerivAt (fun x => znPhase x z) (Real.log (2*y/(y+z))) y := by
  have h1 := hasDerivAt_id' y
  have h2 := h1.add_const z
  have h3 := (((h1.const_mul 2).div h2 (by positivity)).log (by simp only [Pi.div_apply];positivity))
  have h4 := (((hasDerivAt_const y (2*z)).div h2 (by positivity)).log (by simp only [Pi.div_apply];positivity))
  have h := ((h1.mul h3).add (h4.const_mul z)).sub_const (3*Real.pi/4)
  convert h using 1
  · rfl
  simp only [Pi.div_apply]
  field_simp;ring
private def znH' (y z : ℝ) := znH y z *
  ((((-3/2:ℝ)/(y+z):ℝ):ℂ)+Complex.I*(Real.log (2*y/(y+z)):ℂ))
set_option maxHeartbeats 800000 in
private lemma znHder {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    HasDerivAt (fun x => znH x z) (znH' y z) y := by
  have h := ((hasDerivAt_id' y).add_const z).rpow_const (p := (-3/2:ℝ)) (Or.inl (by positivity))
  have h1 := (h.const_mul (2*Real.sqrt (2*Real.pi))).ofReal_comp
  have h2 := ((znPder hy hz).ofReal_comp.const_mul Complex.I).cexp
  convert h1.mul h2 using 1
  · rfl
  unfold znH' znH
  rw [Real.rpow_sub (by positivity : 0 < y+z),Real.rpow_one]
  push_cast;ring
private lemma znHc {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × ℝ => znH p.1 p.2) (Set.Icc a b ×ˢ Set.Icc a b) := by
  intro p hp
  have hy := ha.trans_le hp.1.1
  have hz := ha.trans_le hp.2.1
  apply ContinuousAt.continuousWithinAt
  unfold znH znPhase
  fun_prop (disch := positivity)
private lemma znHc' {a b z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    ContinuousOn (fun x => znH' x z) (Set.Icc a b) := by
  intro x hx
  have hy := ha.trans_le hx.1
  apply ContinuousAt.continuousWithinAt
  unfold znH' znH znPhase
  fun_prop (disch := positivity)
private lemma znSym (x y : ℝ) : znH x y = znH y x := by
  unfold znH znPhase
  rw [add_comm y x,add_comm (y*Real.log _)]

private lemma znLogRatio {a b y z : ℝ} (ha : 0 < a)
    (hy : y ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b) :
    |Real.log (2*y/(y+z))| ≤ (b-a)/a := by
  obtain ⟨hy1,hy2⟩ := hy
  obtain ⟨hz1,hz2⟩ := hz
  have hy0 := ha.trans_le hy1
  have hz0 := ha.trans_le hz1
  have hba : 0 ≤ b-a := by linarith
  refine abs_le.mpr ⟨?_,?_⟩
  · refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (by positivity))
    rw [inv_div]
    have hh : (y+z)/(2*y)-1 ≤ (b-a)/a := by
      rw [div_sub_one (by positivity)]
      exact div_le_div₀ hba (by linarith) ha (by linarith)
    linarith
  · refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one (by positivity)]
    exact div_le_div₀ hba (by linarith) ha (by linarith)

private lemma znAmp {r y z : ℝ} (hr : 1 ≤ r) (hy : r^32 ≤ y) (hz : r^32 ≤ z) :
    ‖znH y z‖ ≤ 6/r^48 := by
  have hr0 : 0 < r := by linarith
  have he : (r^32:ℝ)^(-3/2:ℝ) = 1/r^48 := by
    rw [← Real.rpow_natCast_mul hr0.le]
    norm_num

  have hp : 0 < r^32 := by positivity
  have h1 := Real.rpow_le_rpow_of_nonpos hp (show r^32 ≤ y+z by linarith)
    (by norm_num : (-3/2:ℝ) ≤ 0)
  have h2 : 2*Real.sqrt (2*Real.pi) ≤ 6 := by
    have h := Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)
    nlinarith [Real.pi_le_four]
  rw [znH,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by have : 0 < y+z := (by linarith);positivity)]
  simp only [Complex.mul_re,Complex.I_re,Complex.ofReal_re,zero_mul,Complex.I_im,
    Complex.ofReal_im,mul_zero,sub_zero,Real.exp_zero,mul_one]
  exact (mul_le_mul h2 (h1.trans_eq he) (Real.rpow_nonneg (by linarith) _) (by norm_num)).trans_eq (by ring)

private lemma znDerBd {r a b y z : ℝ} (hr : 1 ≤ r) (ha : a = r^32) (hl : b-a ≤ r^17)
    (hy : y ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b) :
    ‖znH' y z‖ ≤ 18/r^63 := by
  subst a
  have hr0 : 0 < r := by linarith
  have h32 : 0 < r^32 := by positivity
  have h1 : ‖(((-3/2:ℝ)/(y+z):ℝ):ℂ)‖ ≤ 2/r^15 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos
      (show 0 < y+z by linarith [hy.1,hz.1])]
    exact div_le_div₀ (by norm_num) (by norm_num)
      (by positivity) (by linarith [pow_le_pow_right₀ hr (by decide : 15 ≤ 32),hy.1,hz.1])
  have h2 : ‖Complex.I*(Real.log (2*y/(y+z)):ℂ)‖ ≤ 1/r^15 := by
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    refine (znLogRatio h32 hy hz).trans ((div_le_div_of_nonneg_right hl h32.le).trans_eq ?_)
    field_simp
  rw [znH',norm_mul]
  exact (mul_le_mul (znAmp hr hy.1 hz.1) ((norm_add_le _ _).trans (add_le_add h1 h2))
    (norm_nonneg _) (by positivity)).trans_eq (by field_simp;ring)

private lemma znAbelBound (Γ : Finset ℝ) {r a b : ℝ} (hr : 1 ≤ r) (ha : a = r^32)
    (hab : a ≤ b) (hl : b-a ≤ r^17)
    (hd : ∀ x ∈ Set.Icc a b, |znCnt Γ a x-(znMain x-znMain a)| ≤ 11*r)
    (z : ℝ) (hz : z ∈ Set.Icc a b) :
    ‖znErr Γ a b (fun y => znH y z)‖ ≤ 264/r^45 := by
  have hr0 : 0 < r := by linarith
  have ha0 : 0 < a := by rw [ha];positivity
  have hz0 := ha0.trans_le hz.1
  refine (znAbel Γ ha0 hab (by positivity) hd
    (fun x hx => znHder (ha0.trans_le hx.1) hz0) (znHc' ha0 hz0)
    (znAmp hr (ha ▸ hab) (ha ▸ hz.1)) (fun x hx => znDerBd hr ha hl hx hz)).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl (by positivity))).trans ?_
  field_simp
  nlinarith


private lemma znDensity {a b r : ℝ} (ha : 10 ≤ a) (hl : Real.log b ≤ r)
    (x : ℝ) (hx : x ∈ Set.Icc a b) : |znD x| ≤ r := by
  have h1 : 1 ≤ x/(2*Real.pi) := (le_div_iff₀ (by positivity)).mpr
    (by linarith [Real.pi_le_four,hx.1])
  have h2 := Real.log_nonneg h1
  have hp : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  rw [znD,abs_of_nonneg (div_nonneg h2 (by positivity))]
  refine (div_le_self h2 hp).trans ((Real.log_le_log (by linarith : 0 < x/(2*Real.pi))
    ((div_le_self (by linarith [hx.1] : 0 ≤ x) hp).trans hx.2)).trans hl)
private lemma znCountBound (Γ : Finset ℝ) {r a b : ℝ} (hr : 1 ≤ r) (ha : 10 ≤ a)
    (hab : a ≤ b) (hl : b-a ≤ r^17) (hD : ∀ x ∈ Set.Icc a b, |znD x| ≤ r)
    (hd : |znCnt Γ a b-(znMain b-znMain a)| ≤ 11*r) :
    znCnt Γ a b ≤ 12*r^18 := by
  have ha0 : 0 < a := by linarith
  have hc : ContinuousOn znD (Set.uIcc a b) := by rw [Set.uIcc_of_le hab];exact znDC ha0
  have he : (∫ x in Set.Icc a b, znD x) = znMain b - znMain a := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => znDer (ha0.trans_le ((Set.uIcc_of_le hab ▸ hx).1))) hc.intervalIntegrable
  have ht := norm_setIntegral_le_of_norm_le_const (μ:=volume) (f:=znD) measure_Icc_lt_top
    (fun x hx => (Real.norm_eq_abs _).le.trans (hD x hx))
  rw [he,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab),Real.norm_eq_abs] at ht
  have ht' := ht.trans (mul_le_mul_of_nonneg_left hl (by linarith))
  have h1 := pow_le_pow_right₀ hr (by decide : 1 ≤ 18)
  rw [pow_one] at h1
  linarith [(abs_le.mp hd).2,(abs_le.mp ht').2]

private def znDouble (Γ : Finset ℝ) (a b : ℝ) :=
  (∑ y ∈ znJ Γ a b, ∑ z ∈ znJ Γ a b, ((znM y*znM z:ℕ):ℂ)*znH y z) -
  ∫ y in Set.Icc a b, ∫ z in Set.Icc a b, ((znD y*znD z:ℝ):ℂ)*znH y z


private lemma znProdInt {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y => ∫ z in Set.Icc a b, ((znD y*znD z:ℝ):ℂ)*znH y z)
      (Set.Icc a b) volume := by
  let I := Set.Icc a b
  let F (p : ℝ × ℝ) := ((znD p.1*znD p.2:ℝ):ℂ)*znH p.1 p.2
  have h1 : ContinuousOn (fun p : ℝ × ℝ => znD p.1) (I ×ˢ I) :=
    (znDC ha).comp continuous_fst.continuousOn (fun _ h => h.1)
  have h2 : ContinuousOn (fun p : ℝ × ℝ => znD p.2) (I ×ˢ I) :=
    (znDC ha).comp continuous_snd.continuousOn (fun _ h => h.2)
  have hc : ContinuousOn F (I ×ˢ I) :=
    (Complex.continuous_ofReal.comp_continuousOn (h1.mul h2)).mul (znHc ha)
  have hi : Integrable F ((volume.restrict I).prod (volume.restrict I)) := by
    rw [Measure.prod_restrict]
    exact hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact hi.integral_prod_left

set_option maxHeartbeats 1100000 in
private lemma znDoubleEq (Γ : Finset ℝ) {a b : ℝ} (ha : 0 < a) :
    znDouble Γ a b =
      (∑ z ∈ znJ Γ a b, (znM z:ℂ)*znErr Γ a b (fun y => znH y z)) +
      ∫ y in Set.Icc a b, (znD y:ℂ)*znErr Γ a b (fun z => znH z y) := by
  let I := Set.Icc a b
  let J := znJ Γ a b
  let F (z y : ℝ) := (znM z:ℂ)*((znD y:ℂ)*znH y z)
  let U (y : ℝ) := ∫ z in I, ((znD y*znD z:ℝ):ℂ)*znH y z
  have hi (z : ℝ) (hz : z ∈ J) : IntegrableOn (F z) I volume := by
    obtain ⟨_,h1,h2⟩ := mem_filter.mp hz
    have hc : ContinuousOn (fun y => znH y z) I := fun y hy =>
      (znHder (ha.trans_le hy.1) (ha.trans h1)).continuousAt.continuousWithinAt
    exact ((Complex.continuous_ofReal.comp_continuousOn (znDC ha)).mul hc).integrableOn_Icc.const_mul _
  have he (y : ℝ) : (znD y:ℂ)*znErr Γ a b (fun z => znH z y) =
      (∑ z ∈ J, F z y) - U y := by
    have h1 : (znD y:ℂ)*(∑ z ∈ znJ Γ a b, (znM z:ℂ)*znH z y) = ∑ z ∈ J, F z y := by
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by unfold F;rw [znSym z y];ring
    have h2 : (znD y:ℂ)*(∫ z in Set.Icc a b, (znD z:ℂ)*znH z y) = U y := by
      have h3 : (fun z => (znD y:ℂ)*((znD z:ℂ)*znH z y)) =
          (fun z => ((znD y*znD z:ℝ):ℂ)*znH y z) := by
        funext z;rw [znSym z y,Complex.ofReal_mul,mul_assoc]
      unfold U I
      rw [← integral_const_mul,h3]
    exact (mul_sub _ _ _).trans (congrArg₂ (fun x y : ℂ => x-y) h1 h2)
  simp_rw [he]
  have hu : IntegrableOn U I volume := znProdInt ha
  have hh : IntegrableOn (fun y => ∑ z ∈ J, F z y) I volume := integrable_finsetSum J hi
  rw [integral_sub hh hu,integral_finsetSum J hi]
  have hs : (∑ z ∈ J, (znM z:ℂ)*znErr Γ a b (fun y => znH y z)) =
      (∑ y ∈ J, ∑ z ∈ J, ((znM y*znM z:ℕ):ℂ)*znH y z) -
      ∑ z ∈ J, ∫ y in I, F z y := by
    rw [sum_comm (s:=J) (t:=J) (f:=fun y z => ((znM y*znM z:ℕ):ℂ)*znH y z),← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    unfold F
    have h1 : (znM z:ℂ)*(∑ y ∈ J, (znM y:ℂ)*znH y z) =
        ∑ y ∈ J, ((znM y*znM z:ℕ):ℂ)*znH y z := by
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by push_cast;ring
    have h2 := (integral_const_mul (μ:=volume.restrict I) (znM z:ℂ)
      (fun y => (znD y:ℂ)*znH y z)).symm
    exact (mul_sub _ _ _).trans (congrArg₂ (fun x y : ℂ => x-y) h1 h2)
  rw [hs,sub_add_sub_cancel]
  <;> rfl

set_option maxHeartbeats 1000000 in
private lemma znBlock (Z : znZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {r a b : ℝ} (hr : 1 ≤ r) (ha : a = r^32) (ha10 : 10 ≤ a)
    (hab : a ≤ b) (hl : b-a ≤ r^17) (hlog : Real.log b ≤ r)
    (hΓ : ∀ y : ℝ, a < y → y ≤ b → (y ∈ Γ ↔ 0 < znM y)) :
    ‖znDouble Γ a b‖ ≤ 3432/r^24 := by
  have ha0 : 0 < a := by linarith
  have hr0 : 0 < r := by linarith
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) : |znCnt Γ a x-(znMain x-znMain a)| ≤ 11*r := by
    refine (znDisc Z rh (by linarith : 3 ≤ a) hx.1 Γ
      (fun y hy hy' => hΓ y hy (hy'.trans hx.2))).trans ?_
    linarith [Real.log_le_log ha0 hab,Real.log_le_log (ha0.trans_le hx.1) hx.2]
  have hD := znDensity ha10 hlog
  have hA := znAbelBound Γ hr ha hab hl hd
  have hm := znCountBound Γ hr ha10 hab hl hD (hd b ⟨hab,le_rfl⟩)
  rw [znDoubleEq Γ ha0]
  refine (norm_add_le _ _).trans (le_trans (b:=12*r^18*(264/r^45)+r*(264/r^45)*r^17)
    (add_le_add ?_ ?_) ?_)
  · refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity)))
    rw [znCnt,sum_mul]
    refine sum_le_sum fun z hz => ?_
    obtain ⟨_,hz1,hz2⟩ := mem_filter.mp hz
    rw [norm_mul,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (hA z ⟨hz1.le,hz2⟩) (by positivity)
  · have hp (y : ℝ) (hy : y ∈ Set.Icc a b) :
        ‖(znD y:ℂ)*znErr Γ a b (fun z => znH z y)‖ ≤ r*(264/r^45) := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (hD y hy) (hA y hy) (norm_nonneg _) hr0.le
    refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top hp).trans ?_
    rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab)]
    exact mul_le_mul_of_nonneg_left hl (by positivity)
  · refine le_trans (b:=3432/r^27) (by apply le_of_eq;field_simp;ring) ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hr (by decide))


private def znR (x : ℝ) := x^(1/32:ℝ)
private lemma znRp {x : ℝ} (hx : 1 ≤ x) : 1 ≤ znR x :=
  Real.one_le_rpow hx (by norm_num)
private lemma znRM {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : znR x ≤ znR y :=
  Real.rpow_le_rpow hx hxy (by norm_num)
private lemma znPow {x : ℝ} (hx : 0 ≤ x) : x = znR x ^ 32 := by
  unfold znR
  rw [← Real.rpow_mul_natCast hx]
  norm_num
private lemma znSqrt {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x = znR x ^ 16 := by
  unfold znR
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hx]
  norm_num
private lemma znTel {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v) (hv : v^4 ≤ 2*u^4)
    (hh : u^2 ≤ v^4-u^4) : 3432/u^3 ≤ 110000/u-110000/v := by
  have hu0 : 0 < u := by linarith
  have hv0 := hu0.trans_le huv
  have h2 : v ≤ 2*u := by
    by_contra! h
    have h' := pow_le_pow_left₀ (by positivity) h.le 4
    nlinarith [show 0 < u^4 by positivity]
  have h3 : v^3+v^2*u+v*u^2+u^3 ≤ 15*u^3 := by
    calc
      _ ≤ (2*u)^3+(2*u)^2*u+(2*u)*u^2+u^3 := by gcongr
      _ = _ := by ring
  have h4 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr huv)
  have h5 : 1 ≤ 15*u*(v-u) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < u^2)
    nlinarith only [h4,hh]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left h5 hu0.le,h2,hu0]
private def znPot (x : ℝ) := 110000/(znR x)^8
private lemma znDrop {a b : ℝ} (ha : 1 ≤ a) (h1 : Real.sqrt a ≤ b-a) (h2 : b ≤ 2*a) :
    3432/(znR a)^24 ≤ znPot a - znPot b := by
  have ha0 : 0 ≤ a := by linarith
  have hab : a ≤ b := by linarith [Real.sqrt_nonneg a]
  have hb0 := ha0.trans hab
  have h3 := znTel (one_le_pow₀ (znRp ha) (n:=8))
    (pow_le_pow_left₀ (by linarith [znRp ha]) (znRM ha0 hab) 8)
    (by rw [← pow_mul,← pow_mul];exact (show (znR b)^32 ≤ 2*(znR a)^32 by
          rw [← znPow hb0,← znPow ha0];exact h2))
    (by rw [← pow_mul,← pow_mul,← pow_mul];exact (show (znR a)^16 ≤ (znR b)^32-(znR a)^32 by
          rw [← znPow hb0,← znPow ha0,← znSqrt ha0];exact h1))
  rw [← pow_mul] at h3
  exact h3


private lemma znEventually (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 100 ≤ N ∧
      let A := (N:ℝ)^(1/4:ℝ)
      10 ≤ A ∧ 1 ≤ Real.log N ^ 2 ∧ 2*znPot A ≤ ε ∧
      ∀ a : ℝ, A ≤ a → Real.log N ^ 2 ≤ znR a ∧ Real.log (2*a) ≤ znR a := by
  have hA : Tendsto (fun N : ℕ => (N:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp tendsto_natCast_atTop_atTop
  have hE : ∀ᶠ a : ℝ in atTop, 1 ≤ Real.log a ∧ 16*Real.log a^2 ≤ znR a := by
    filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_ge_atTop (1:ℝ),
      (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1/32)).bound
        (by norm_num : (0:ℝ)<1/16)] with a ha ha' h
    simp only [Real.norm_eq_abs,Real.rpow_two,abs_of_nonneg (sq_nonneg (Real.log a)),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ a) _)] at h
    exact ⟨ha,by unfold znR;linarith⟩
  obtain ⟨a₀,h₀⟩ := eventually_atTop.mp hE
  have hR : Tendsto (fun N : ℕ => znR ((N:ℝ)^(1/4:ℝ))) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/32)).comp hA
  filter_upwards [eventually_ge_atTop 100,hA.eventually_ge_atTop 10,
    hA.eventually_ge_atTop a₀,hR.eventually_ge_atTop (220000/ε)] with N hn ha ht hr
  let A := (N:ℝ)^(1/4:ℝ)
  have hlog : Real.log N = 4*Real.log A := by
    unfold A
    rw [Real.log_rpow (by positivity)]
    ring
  have h1 : 1 ≤ Real.log A := (h₀ A ht).1
  have h2 : 1 ≤ znR A := znRp (by linarith : 1 ≤ A)
  refine ⟨hn,ha,one_le_pow₀ (by linarith : 1 ≤ Real.log N),?_,?_⟩
  · change 2*(110000/znR A^8) ≤ ε
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    have hh : 220000/ε ≤ znR A^8 :=
      hr.trans (by simpa only [pow_one] using pow_le_pow_right₀ h2 (by decide : 1 ≤ 8))
    linarith [(div_le_iff₀ he).mp hh]
  intro a haa
  obtain ⟨hl,hu⟩ := h₀ a (le_trans ht haa)
  have h3 := Real.log_le_log (by linarith : 0 < A) haa
  constructor
  · rw [hlog,mul_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h3 2)
      (by norm_num : 0 ≤ (4:ℝ)^2)).trans (by norm_num;exact hu)
  rw [Real.log_mul (by norm_num) (by linarith : a ≠ 0)]
  nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

set_option maxHeartbeats 1200000 in
private lemma znFinish (Z : znZ) (rh : RiemannHypothesis) {A L ε : ℝ} (hA : 10 ≤ A)
    (hL : 1 ≤ L) (he : 2*znPot A ≤ ε)
    (hr : ∀ a : ℝ, A ≤ a → L ≤ znR a ∧ Real.log (2*a) ≤ znR a)
    (W : ℕ) (t : ℕ → ℝ) (Γ : Finset ℝ) (hw : 0 < W) (ht : t 0 = A)
    (hstep : ∀ i < W, t i < t (i+1) ∧ t (i+1) = min (t W) (t i + L*Real.sqrt (t i)))
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ t W ∧ 0 < znM y) :
    (∑ i ∈ range W, ‖znDouble Γ (t i) (t (i+1))‖) ≤ ε := by
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ W) : t i ≤ t j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih => exact (ih (by omega)).trans (hstep j (by omega)).1.le
  have hlow (i : ℕ) (hi : i ≤ W) : A ≤ t i := ht ▸ hmono 0 i (Nat.zero_le i) hi
  have hb (i : ℕ) (hi : i < W) :
      ‖znDouble Γ (t i) (t (i+1))‖ ≤ 3432/(znR (t i))^24 ∧ t (i+1) ≤ 2*t i := by
    have h1 := hlow i hi.le
    have ha : 10 ≤ t i := hA.trans h1
    have hp : 1 ≤ t i := by linarith
    have ha0 : 0 ≤ t i := by linarith
    have h2 := (hstep i hi).1
    obtain ⟨hl,hlog⟩ := hr (t i) h1
    have hm : t (i+1)-t i ≤ (znR (t i))^17 := by
      rw [(hstep i hi).2]
      refine (sub_le_sub (min_le_right (t W) (t i+L*Real.sqrt (t i))) (le_refl (t i))).trans ?_
      rw [add_sub_cancel_left,znSqrt ha0,pow_succ' _ 16]
      exact mul_le_mul_of_nonneg_right hl (by positivity)
    have h3 : t (i+1) ≤ 2*t i := by
      have h4 := pow_le_pow_right₀ (znRp hp) (by decide : 17 ≤ 32)
      linarith [znPow ha0]
    refine ⟨znBlock Z rh Γ (znRp hp) (znPow ha0) ha h2.le hm
      ((Real.log_le_log (by linarith) h3).trans hlog) ?_,h3⟩
    intro y hy hy'
    rw [hg]
    exact ⟨fun h => h.2.2,fun h => ⟨h1.trans_lt hy,hy'.trans (hmono (i+1) W hi le_rfl),h⟩⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  have hs : (∑ i ∈ range m, ‖znDouble Γ (t i) (t (i+1))‖) ≤
      ∑ i ∈ range m, (znPot (t i) - znPot (t (i+1))) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    have h0 : i < m+1 := by omega
    have h1 := hlow i h0.le
    have h2 : t (i+1) < t (m+1) :=
      (hmono (i+1) m hi' (by omega)).trans_lt (hstep m (by omega)).1
    obtain ⟨h3,h4⟩ := hb i h0
    refine h3.trans (znDrop (by linarith) ?_ h4)
    have h5 := (hstep i h0).2
    have hu : t i + L*Real.sqrt (t i) ≤ t (m+1) := by
      by_contra! h
      rw [min_eq_left h.le] at h5
      exact h2.ne h5
    rw [min_eq_right hu] at h5
    rw [h5,add_sub_cancel_left]
    exact le_mul_of_one_le_left (Real.sqrt_nonneg _) hL
  rw [sum_range_sub' (fun i => znPot (t i)),ht] at hs
  have hlast : ‖znDouble Γ (t m) (t (m+1))‖ ≤ znPot A := by
    have h1 := hlow m (by omega)
    have h2 := znRp (by linarith : 1 ≤ A)
    refine (hb m (by omega)).1.trans (div_le_div₀ (by norm_num) (by norm_num)
      (by positivity : 0 < znR A^8) ?_)
    exact (pow_le_pow_right₀ h2 (by decide : 8 ≤ 24)).trans
      (pow_le_pow_left₀ (by linarith) (znRM (by linarith) h1) 24)
  rw [sum_range_succ]
  have hpos : 0 ≤ znPot (t m) := by unfold znPot;positivity
  linarith


set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SN4 : (RiemannHypothesis →
∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 100 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta ((1/2:ℂ) + (y:ℂ)*Complex.I)
let X := (N:ℝ)/2

let η := (N:ℝ)^(-1/10:ℝ)
let A := (N:ℝ)^(1/4:ℝ)
let cap := ⌊Real.sqrt (X*(1-η))/4⌋₊
∀ (W : ℕ) (t : ℕ → ℝ) (Γ : Finset ℝ), 0 < W → t 0 = A →
let B := t W
(∀ i < W, t i < t (i+1) ∧ t (i+1) = min B (t i + Real.log N^2*Real.sqrt (t i))) →
(∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < mult y) → B ∈ Γ →
let M := ∑ y ∈ Γ, mult y
M ≤ cap → (∀ y : ℝ, B < y → 0 < mult y →
  (∀ z : ℝ, B < z → z < y → mult z = 0) → cap < M+mult y) →
let J : ℕ → Finset ℝ := fun i => Γ.filter (fun y => t i < y ∧ y ≤ t (i+1))
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let H : ℝ → ℝ → ℂ := fun y z =>
  ((2*Real.sqrt (2*Real.pi)*(y+z)^(-3/2:ℝ):ℝ):ℂ) *
  e (y*Real.log (2*y/(y+z))+z*Real.log (2*z/(y+z))-3*Real.pi/4)
let D : ℝ → ℝ := fun y => Real.log (y/(2*Real.pi))/(2*Real.pi)
let V : ℕ → ℂ := fun i =>
  ∫ y in Set.Icc (t i) (t (i+1)), ∫ z in Set.Icc (t i) (t (i+1)),
    ((D y*D z:ℝ):ℂ)*H y z
(∑ i ∈ Finset.range W, ‖(∑ y ∈ J i, ∑ z ∈ J i, ((mult y*mult z:ℕ):ℂ)*H y z)-V i‖) ≤ ε) := by
  intro rh ε he
  obtain ⟨n,hn⟩ := eventually_atTop.mp (znEventually ε he)
  refine ⟨n,(hn n le_rfl).1,?_⟩
  intro N hN mult X η A cap W t Γ hw ht B hstep hg _ M _ _ J e H D V
  obtain ⟨_,ha,hl,hp,hr⟩ := hn N hN
  exact znFinish Conjectures.Goldbach.ZetaZeroCountExplicit rh ha hl hp hr W t Γ hw ht hstep hg
