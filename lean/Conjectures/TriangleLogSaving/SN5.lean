import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.EmberEdisonNumberTheory.LixiangExponentialSums.AnalyticNumberTheory.AnalyticTools.FresnelIntegrals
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
private lemma znHc {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun p : ℝ × ℝ => znH p.1 p.2) (Set.Icc a b ×ˢ Set.Icc a b) := by
  intro p hp
  have hy := ha.trans_le hp.1.1
  have hz := ha.trans_le hp.2.1
  apply ContinuousAt.continuousWithinAt
  unfold znH znPhase
  fun_prop (disch := positivity)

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

private lemma ynCap (Z : znZ) (rh : RiemannHypothesis) (Γ : Finset ℝ)
    {A B N : ℝ} (ha : 10 ≤ A) (hla : 12 ≤ Real.log A) (hab : A ≤ B)
    (hg : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y)
    (hc : ((∑ y ∈ Γ, znM y:ℕ):ℝ) ≤ Real.sqrt N/4)
    (he : A+10 ≤ Real.sqrt N/4) : B ≤ Real.sqrt N := by
  have h := znDisc Z rh (by linarith : 3 ≤ A) hab Γ (fun y hy hy' =>
    (hg y).trans ⟨fun hh => hh.2.2,fun hh => ⟨hy,hy',hh⟩⟩)
  have heq : znJ Γ A B = Γ := filter_eq_self.mpr fun y hy =>
    ⟨((hg y).mp hy).1,((hg y).mp hy).2.1⟩
  rw [znCnt,heq] at h
  rw [Nat.cast_sum] at hc
  linarith [(abs_le.mp h).1,(ynMain ha hab hla).1,Real.log_le_log (by linarith) hab,
    Real.log_le_sub_one_of_pos (show 0 < B by linarith)]


private def fnE (x : ℝ) := Complex.exp (Complex.I*(x:ℂ))
private lemma fnEn (x : ℝ) : ‖fnE x‖ = 1 := by simp [fnE,Complex.norm_exp]
private lemma fnEd (x y : ℝ) : ‖fnE x-fnE y‖ ≤ |x-y| := by
  have he : fnE x-fnE y = (fnE (x-y)-1)*fnE y := by
    rw [sub_mul,one_mul,fnE,fnE,fnE,← Complex.exp_add,Complex.ofReal_sub];congr 2;ring
  rw [he,norm_mul,fnEn,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)
private def fnPhase (a y z : ℝ) := (y-z)^2/(4*a)-3*Real.pi/4
private lemma fnDist {a b y z : ℝ} (hy : y ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b) :
    |y-z| ≤ b-a := by
  rw [abs_le]
  constructor <;> linarith [hy.1,hy.2,hz.1,hz.2]
private lemma fnQuot {a b y z d : ℝ} (ha : 0 < a)
    (hy : y ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b) (hd : 2*a ≤ d) (hd' : d ≤ 2*b) :
    |(y-z)/d-(y-z)/(2*a)| ≤ (b-a)^2/a^2 := by
  have h0 : 0 < d := by linarith
  have h1 : 0 ≤ b-a := by linarith [hy.1,hy.2]
  rw [div_sub_div _ _ h0.ne' (by positivity),
    show (y-z)*(2*a)-d*(y-z) = (y-z)*(2*a-d) by ring,
    abs_div,abs_mul,abs_of_nonpos (by linarith : 2*a-d ≤ 0),abs_of_pos (by positivity : 0 < d*(2*a))]
  refine (div_le_div₀ (by positivity : 0 ≤ 2*(b-a)^2) ?_ (by positivity : 0 < 2*a^2)
    (by nlinarith)).trans_eq (by field_simp)
  exact (mul_le_mul (fnDist hy hz) (by linarith : -(2*a-d) ≤ 2*(b-a))
    (by linarith) h1).trans_eq (by ring)
private lemma fnSlope {a b y z : ℝ} (ha : 0 < a)
    (hy : y ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b) :
    |Real.log (2*y/(y+z))-(y-z)/(2*a)| ≤ (b-a)^2/a^2 := by
  have hy0 := ha.trans_le hy.1
  have hz0 := ha.trans_le hz.1
  have h1 := (abs_le.mp (fnQuot ha hy hz (d:=2*y) (by linarith [hy.1]) (by linarith [hy.2]))).1
  have h2 := (abs_le.mp (fnQuot ha hy hz (d:=y+z)
    (by linarith [hy.1,hz.1]) (by linarith [hy.2,hz.2]))).2
  have h3 := Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 2*y/(y+z))
  have h4 := Real.log_le_sub_one_of_pos (by positivity : 0 < 2*y/(y+z))
  rw [inv_div,one_sub_div (by positivity),show 2*y-(y+z) = y-z by ring] at h3
  rw [div_sub_one (by positivity),show 2*y-(y+z) = y-z by ring] at h4
  rw [abs_le];constructor <;> linarith
private lemma fnPhaseBd {a b y z : ℝ} (ha : 0 < a)
    (hy : y ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b) :
    |znPhase y z-fnPhase a y z| ≤ (b-a)^3/a^2 := by
  have hz0 := ha.trans_le hz.1
  let f (x : ℝ) := znPhase x z-fnPhase a x z
  let g (x : ℝ) := Real.log (2*x/(x+z))-(x-z)/(2*a)
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDerivWithinAt f (g x) (Set.Icc a b) x := by
    have h := ((((hasDerivAt_id' x).sub_const z).pow 2).div_const (4*a)).sub_const (3*Real.pi/4)
    apply HasDerivAt.hasDerivWithinAt
    convert (znPder (ha.trans_le hx.1) hz0).sub h using 1
    · rfl
    unfold g;norm_num;ring
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun x hx => (Real.norm_eq_abs _).trans_le (fnSlope ha hx hz)) hz hy
  have h0 : f z = 0 := by
    unfold f znPhase fnPhase
    rw [← two_mul z,div_self (by positivity),Real.log_one];ring
  rw [h0,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at h
  exact (h.trans (mul_le_mul_of_nonneg_left (fnDist hy hz) (by positivity))).trans_eq (by ring)

private def fnAmp (r : ℝ) := Real.sqrt Real.pi/(r*Real.sqrt r)
private lemma fnAmpEq {r : ℝ} (hr : 0 < r) :
    2*Real.sqrt (2*Real.pi)*(2*r)^(-3/2:ℝ) = fnAmp r := by
  have he : (2*r)^(-3/2:ℝ) = ((2*r)*Real.sqrt (2*r))⁻¹ := by
    rw [neg_div,Real.rpow_neg (by positivity),show (3/2:ℝ) = 1+1/2 by norm_num,
      Real.rpow_add (by positivity),Real.rpow_one,Real.sqrt_eq_rpow]
  rw [he,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),fnAmp]
  field_simp
private lemma fnAmp0 {r : ℝ} (hr : 0 < r) : 0 ≤ fnAmp r := by unfold fnAmp;positivity
private lemma fnAmpBd {r : ℝ} (hr : 0 < r) : fnAmp r ≤ 2/(r*Real.sqrt r) :=
    div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [Real.pi_le_four]⟩)
      (by positivity)
private lemma fnAmpDiff {a b r : ℝ} (ha : 0 < a) (hr : r ∈ Set.Icc a b) :
    |fnAmp r-fnAmp a| ≤ 2/(a*Real.sqrt a)*(2*((b-a)/a)) := by
  have h1 := hr.1
  have h2 := hr.2
  have h0 := ha.trans_le h1
  have h3 := Real.sqrt_le_sqrt h1
  have h4 := mul_le_mul h1 h3 (Real.sqrt_nonneg _) h0.le
  have h5 : fnAmp r ≤ fnAmp a :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) h4
  have h6 : a*(Real.sqrt r-Real.sqrt a) ≤ (r-a)*Real.sqrt r := by
    have hh := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg a)
    have hu := mul_le_mul_of_nonneg_right (show a ≤ Real.sqrt r*Real.sqrt a by
      nlinarith [Real.sq_sqrt ha.le]) (Real.sqrt_nonneg a)
    rw [mul_assoc,← sq,Real.sq_sqrt ha.le] at hu
    have hv := mul_le_mul_of_nonneg_right (show a ≤ Real.sqrt r*Real.sqrt a by
      nlinarith [Real.sq_sqrt ha.le]) (Real.sqrt_nonneg r)
    nlinarith only [hv,congrArg (fun x => x*Real.sqrt a) (Real.sq_sqrt h0.le),
      mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr h3)]
  rw [abs_of_nonpos (sub_nonpos.mpr h5),neg_sub]
  have hh : r*Real.sqrt r-a*Real.sqrt a ≤ 2*(b-a)*Real.sqrt r := by
    nlinarith only [h6,mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg r)]
  have h7 : 0 ≤ b-a := by linarith
  calc
    _ = fnAmp a*((r*Real.sqrt r-a*Real.sqrt a)/(r*Real.sqrt r)) := by
      unfold fnAmp;field_simp
    _ ≤ 2/(a*Real.sqrt a)*(2*(b-a)*Real.sqrt r/(a*Real.sqrt r)) :=
      mul_le_mul (fnAmpBd ha) (div_le_div₀ (by positivity) hh (by positivity)
        (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)))
        (div_nonneg (sub_nonneg.mpr h4) (by positivity)) (by positivity)
    _ = _ := by field_simp <;> ring

private lemma znDensity {a b r : ℝ} (ha : 10 ≤ a) (hl : Real.log b ≤ r)
    (x : ℝ) (hx : x ∈ Set.Icc a b) : |znD x| ≤ r := by
  have h1 : 1 ≤ x/(2*Real.pi) := (le_div_iff₀ (by positivity)).mpr
    (by linarith [Real.pi_le_four,hx.1])
  have h2 := Real.log_nonneg h1
  have hp : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  rw [znD,abs_of_nonneg (div_nonneg h2 (by positivity))]
  refine (div_le_self h2 hp).trans ((Real.log_le_log (by linarith : 0 < x/(2*Real.pi))
    ((div_le_self (by linarith [hx.1] : 0 ≤ x) hp).trans hx.2)).trans hl)

private lemma fnDdiff {a b y : ℝ} (ha : 0 < a) (hy : y ∈ Set.Icc a b) :
    |znD y-znD a| ≤ (b-a)/a := by
  have hy0 := ha.trans_le hy.1
  have h1 := Real.log_le_log ha hy.1
  rw [znD,znD,Real.log_div hy0.ne' (by positivity),Real.log_div ha.ne' (by positivity),
    ← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_nonneg (sub_nonneg.mpr h1),
    abs_of_pos (by positivity)]
  refine (div_le_self (sub_nonneg.mpr h1) (by linarith [Real.pi_gt_three] : 1 ≤ 2*Real.pi)).trans ?_
  rw [← Real.log_div hy0.ne' ha.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hy0 ha)).trans ?_
  rw [div_sub_one ha.ne']
  exact div_le_div_of_nonneg_right (sub_le_sub_right hy.2 a) ha.le

private lemma fnPairD {a b y z L q : ℝ} (ha : 10 ≤ a) (hl : Real.log b ≤ L)
    (hy : y ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b) (hq : (b-a)/a ≤ q) :
    |znD y*znD z-znD a^2| ≤ 2*L*q := by
  have ha0 : 0 < a := by linarith
  have hab := hy.1.trans hy.2
  have hL := (abs_nonneg _).trans (znDensity ha hl y hy)
  rw [show znD y*znD z-znD a^2 =
    znD y*(znD z-znD a)+znD a*(znD y-znD a) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul (znDensity ha hl y hy) ((fnDdiff ha0 hz).trans hq)
    (abs_nonneg _) hL) (mul_le_mul (znDensity ha hl a ⟨le_rfl,hab⟩) ((fnDdiff ha0 hy).trans hq)
    (abs_nonneg _) hL)).trans_eq (by ring)

private def fnK (y z : ℝ) := ((znD y*znD z:ℝ):ℂ)*znH y z
private def fnModel (a y z : ℝ) :=
    ((znD a^2*fnAmp a:ℝ):ℂ)*fnE (fnPhase a y z)
set_option maxHeartbeats 1300000 in
private lemma fnApprox {a b y z L q : ℝ} (ha : 10 ≤ a) (hl : Real.log b ≤ L) (hL : 1 ≤ L)
    (hy : y ∈ Set.Icc a b) (hz : z ∈ Set.Icc a b) (hq : (b-a)/a ≤ q)
    (hq' : (b-a)^3/a^2 ≤ q) :
    ‖fnK y z-fnModel a y z‖ ≤ 10*L^2*q/(a*Real.sqrt a) := by
  let r := (y+z)/2
  have hr : r ∈ Set.Icc a b := by unfold r;constructor <;> linarith [hy.1,hy.2,hz.1,hz.2]
  have ha0 : 0 < a := by linarith
  have hr0 := ha0.trans_le hr.1
  have hab := hy.1.trans hy.2
  have hq0 : 0 ≤ q := (div_nonneg (sub_nonneg.mpr hab) ha0.le).trans hq
  have h1 : ‖((znD y*znD z:ℝ):ℂ)‖ ≤ L^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,sq]
    exact mul_le_mul (znDensity ha hl y hy) (znDensity ha hl z hz) (abs_nonneg _) (by linarith)
  have h2 : ‖((znD a^2:ℝ):ℂ)‖ ≤ L^2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (znDensity ha hl a ⟨le_rfl,hab⟩) 2
  have he : fnK y z-fnModel a y z =
      ((znD y*znD z:ℝ):ℂ)*((fnAmp r-fnAmp a:ℝ):ℂ)*fnE (znPhase y z)+
      ((znD y*znD z-znD a^2:ℝ):ℂ)*(fnAmp a:ℂ)*fnE (znPhase y z)+
      ((znD a^2:ℝ):ℂ)*(fnAmp a:ℂ)*(fnE (znPhase y z)-fnE (fnPhase a y z)) := by
    have h3 := fnAmpEq hr0
    rw [show 2*r=y+z by unfold r;ring] at h3
    rw [fnK,znH,h3,fnModel]
    unfold fnE;push_cast;ring
  rw [he]
  refine (norm_add_le _ _).trans (le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_)
  simp only [norm_mul,fnEn,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (fnAmp0 ha0)]
  rw [Complex.norm_real,Real.norm_eq_abs] at h1 h2
  rw [abs_mul] at h1
  have h3 := (fnAmpDiff ha0 hr).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by norm_num : (0:ℝ) ≤ 2))
      (by positivity))
  have h4 := (fnEd _ _).trans ((fnPhaseBd ha0 hy hz).trans hq')
  have h5 := (fnPairD ha hl hy hz hq).trans (mul_le_mul_of_nonneg_right
    (show 2*L ≤ 2*L^2 by nlinarith) hq0)
  refine (add_le_add (add_le_add (mul_le_mul h1 h3 (abs_nonneg _) (by positivity))
    (mul_le_mul h5 (fnAmpBd ha0) (fnAmp0 ha0) (by positivity)))
    (mul_le_mul (mul_le_mul h2 (fnAmpBd ha0) (fnAmp0 ha0) (by positivity)) h4
      (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

private def fnChar (x : ℝ) := Complex.exp (2*Real.pi*(x:ℂ)*Complex.I)
private def fnF : Prop := ∀ {a b v : ℝ}, a ≤ 0 → 0 ≤ b → 0 < v →
    ‖(∫ x in a..b, fnChar (v*x^2)) - ((Real.sqrt v)⁻¹:ℝ)*((1+Complex.I)/2)‖ ≤
      (Real.sqrt v)⁻¹ * (3/(1-Real.sqrt v*a) + 3/(1+Real.sqrt v*b))
private def fnR (a : ℝ) := Real.sqrt (8*Real.pi*a)
private def fnC (a : ℝ) := ((znD a^2*fnAmp a:ℝ):ℂ)*fnE (-3*Real.pi/4)
private def fnMain (a : ℝ) := -Complex.I*((2*Real.pi*znD a^2/a:ℝ):ℂ)
private lemma fnRoots {a : ℝ} (ha : 0 < a) :
    Real.sqrt a ≤ fnR a ∧ fnR a ≤ 6*Real.sqrt a := by
  unfold fnR
  constructor
  · exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
  rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt ha.le]
  exact ⟨by positivity,by nlinarith [Real.pi_le_four]⟩
private lemma fnRot :
    fnE (-3*Real.pi/4) = -((Real.sqrt 2:ℝ):ℂ)/2*(1+Complex.I) := by
  rw [fnE,mul_comm,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    show -3*Real.pi/4 = -(Real.pi-Real.pi/4) by ring,
    Real.cos_neg,Real.sin_neg,Real.cos_pi_sub,Real.sin_pi_sub,Real.cos_pi_div_four,Real.sin_pi_div_four]
  push_cast;ring
private lemma fnMainEq {a : ℝ} (ha : 0 < a) :
    fnC a*((fnR a:ℂ)*((1+Complex.I)/2)) = fnMain a := by
  have hR : fnR a = 2*Real.sqrt 2*Real.sqrt Real.pi*Real.sqrt a := by
    rw [fnR,Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num),
      show (8:ℝ) = 2^2*2 by norm_num,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
  have hc : fnAmp a*fnR a*Real.sqrt 2 = 4*Real.pi/a := by
    rw [fnAmp,hR]
    field_simp
    <;> ring_nf
    <;> rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sq_sqrt Real.pi_pos.le]
    <;> ring
  have hi : (1+Complex.I)^2 = 2*Complex.I := by ring_nf;rw [Complex.I_sq];ring
  rw [fnC,fnRot,fnMain]
  calc
    _ = -((znD a^2*(fnAmp a*fnR a*Real.sqrt 2):ℝ):ℂ)*(1+Complex.I)^2/4 := by push_cast;ring
    _ = _ := by rw [hc,hi];push_cast;ring

private lemma fnModelEq {a : ℝ} (ha : 0 < a) (y z : ℝ) :
    fnModel a y z = fnC a*fnChar (1/(8*Real.pi*a)*(z-y)^2) := by
  unfold fnModel fnC fnChar fnE fnPhase
  rw [mul_assoc,← Complex.exp_add]
  push_cast
  congr 2
  field_simp
  <;> ring

private def fnTail (a b r y : ℝ) := 3/(1+(y-a)/r)+3/(1+(b-y)/r)
private lemma fnStationary (F : fnF) {a b y : ℝ} (ha : 0 < a)
    (hy : y ∈ Set.Icc a b) :
    ‖(∫ z in Set.Icc a b, fnModel a y z)-fnMain a‖ ≤
      ‖fnC a‖*(fnR a*fnTail a b (fnR a) y) := by
  have hh := F (show a-y ≤ 0 by linarith [hy.1]) (show 0 ≤ b-y by linarith [hy.2])
    (by positivity : 0 < 1/(8*Real.pi*a))
  have hs : Real.sqrt (1/(8*Real.pi*a)) = (fnR a)⁻¹ := by
    rw [one_div,Real.sqrt_inv,fnR]
  rw [hs,inv_inv,show 1-(fnR a)⁻¹*(a-y) = 1+(y-a)/fnR a by ring,
    show 1+(fnR a)⁻¹*(b-y) = 1+(b-y)/fnR a by ring] at hh
  have he : (∫ z in Set.Icc a b, fnModel a y z) =
      fnC a*(∫ x in a-y..b-y, fnChar (1/(8*Real.pi*a)*x^2)) := by
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (hy.1.trans hy.2),
      ← intervalIntegral.integral_comp_sub_right (fun x => fnChar (1/(8*Real.pi*a)*x^2)) y,
      ← intervalIntegral.integral_const_mul]
    simp_rw [fnModelEq ha]
  rw [he,← fnMainEq ha,← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left hh (norm_nonneg _)

private lemma fnRow (F : fnF) {a b y L q : ℝ} (ha : 10 ≤ a)
    (hl : Real.log b ≤ L) (hL : 1 ≤ L) (hy : y ∈ Set.Icc a b)
    (hq : (b-a)/a ≤ q) (hq' : (b-a)^3/a^2 ≤ q) :
    ‖(∫ z in Set.Icc a b, fnK y z)-fnMain a‖ ≤
      10*L^2*q/(a*Real.sqrt a)*(b-a)+‖fnC a‖*(fnR a*fnTail a b (fnR a) y) := by
  have ha0 : 0 < a := by linarith
  have hy0 := ha0.trans_le hy.1
  have hab := hy.1.trans hy.2
  have hi : IntegrableOn (fnK y) (Set.Icc a b) volume := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    intro z hz
    have hz0 := ha0.trans_le hz.1
    apply ContinuousAt.continuousWithinAt
    unfold fnK znD znH znPhase
    fun_prop (disch := positivity)
  have hj : IntegrableOn (fnModel a y) (Set.Icc a b) volume := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    unfold fnModel fnE fnPhase
    fun_prop
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ z in Set.Icc a b, fnModel a y z) _).trans
    (add_le_add ?_ (fnStationary F ha0 hy))
  rw [← integral_sub hi hj]
  refine (norm_setIntegral_le_of_norm_le_const measure_Icc_lt_top
    (fun z hz => fnApprox ha hl hL hy hz hq hq')).trans_eq ?_
  rw [Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab)]

private lemma fnTailC {a b r : ℝ} (hr : 0 < r) :
    ContinuousOn (fnTail a b r) (Set.Icc a b) := by
  intro y hy
  have h1 := sub_nonneg.mpr hy.1
  have h2 := sub_nonneg.mpr hy.2
  apply ContinuousAt.continuousWithinAt
  unfold fnTail;fun_prop (disch := positivity)
private lemma fnTailInt {a b r : ℝ} (hab : a ≤ b) (hr : 0 < r) :
    (∫ y in Set.Icc a b, fnTail a b r y) = 6*r*Real.log (1+(b-a)/r) := by
  let f (y : ℝ) := 3*r*(Real.log (1+(y-a)/r)-Real.log (1+(b-y)/r))
  have hf (y : ℝ) (hy : y ∈ Set.Icc a b) : HasDerivAt f (fnTail a b r y) y := by
    have h1 := sub_nonneg.mpr hy.1
    have h2 := sub_nonneg.mpr hy.2
    have h3 := ((((hasDerivAt_id' y).sub_const a).div_const r).const_add 1).log (by positivity)
    have h4 := ((((hasDerivAt_id' y).const_sub b).div_const r).const_add 1).log (by positivity)
    convert (h3.sub h4).const_mul (3*r) using 1
    unfold fnTail
    ring_nf
    <;> field_simp
    <;> ring
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  have hc := fnTailC (a:=a) (b:=b) hr
  rw [← Set.uIcc_of_le hab] at hf hc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf hc.intervalIntegrable]
  simp only [f,sub_self,zero_div,add_zero,Real.log_one];ring

private def fnV (a b : ℝ) := ∫ y in Set.Icc a b, ∫ z in Set.Icc a b, fnK y z
set_option maxHeartbeats 1100000 in
private lemma fnBlock (F : fnF) {a b L q : ℝ} (ha : 10 ≤ a) (hab : a ≤ b)
    (hl : Real.log b ≤ L) (hL : 1 ≤ L) (hq : (b-a)/a ≤ q) (hq' : (b-a)^3/a^2 ≤ q) :
    ‖fnV a b-((b-a:ℝ):ℂ)*fnMain a‖ ≤
      10*L^2*q/(a*Real.sqrt a)*(b-a)^2 +
      ‖fnC a‖*(fnR a*(6*fnR a*Real.log (1+(b-a)/fnR a))) := by
  have ha0 : 0 < a := by linarith
  have hr : 0 < fnR a := by unfold fnR;positivity
  let c := 10*L^2*q/(a*Real.sqrt a)*(b-a)
  let I := Set.Icc a b
  let G (y : ℝ) := ∫ z in I, fnK y z
  have hi : IntegrableOn G I volume := znProdInt ha0
  have ht := (fnTailC (a:=a) (b:=b) hr).integrableOn_compact isCompact_Icc (μ:=volume)
  have hc {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] [CompleteSpace α] (x : α) :
      (∫ _y in I, x) = (b-a) • x := by
    rw [setIntegral_const,show volume.real I = b-a by
      rw [show I = Set.Icc a b from rfl,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hab)]]
  have he : ((b-a:ℝ):ℂ)*fnMain a = ∫ _y in I, fnMain a := by rw [hc,Complex.real_smul]
  have hconst := integrableOn_const (μ:=volume) (s:=I) (C:=fnMain a) measure_Icc_lt_top.ne
  change ‖(∫ y in I, G y)-_‖ ≤ _
  rw [he,← integral_sub hi hconst]
  have hh := integrableOn_const (μ:=volume) (s:=I) (C:=c) measure_Icc_lt_top.ne
  have htail := (ht.const_mul (fnR a)).const_mul ‖fnC a‖
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    (hi.sub hconst).norm (hh.add htail) measurableSet_Icc
    (fun y hy => fnRow F ha hl hL hy hq hq')).trans_eq ?_)
  simp only [Pi.add_apply]
  rw [integral_add hh htail,hc,smul_eq_mul,integral_const_mul,integral_const_mul,fnTailInt hab hr]
  unfold c;ring

private lemma fnSmall {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hL : 1 ≤ L) (hs : b-a ≤ L^2*Real.sqrt a) :
    (b-a)/a ≤ L^6/Real.sqrt a ∧ (b-a)^3/a^2 ≤ L^6/Real.sqrt a ∧
    (b-a)/a ≤ L^2/Real.sqrt a := by
  have h1 : (b-a)/a ≤ L^2/Real.sqrt a := by
    refine (div_le_div_of_nonneg_right hs ha.le).trans_eq ?_
    rw [div_eq_div_iff ha.ne' (by positivity),mul_assoc,← sq,Real.sq_sqrt ha.le]
  refine ⟨h1.trans (div_le_div_of_nonneg_right
    (pow_le_pow_right₀ hL (by decide : 2 ≤ 6)) (by positivity)),?_,h1⟩
  refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hab) hs 3)
    (by positivity : 0 ≤ a^2)).trans_eq ?_
  rw [div_eq_div_iff (by positivity) (by positivity),mul_pow,mul_assoc,← pow_succ,
    show Real.sqrt a^4 = a^2 by rw [show 4 = 2*2 by decide,pow_mul,Real.sq_sqrt ha.le]]
  ring

private lemma fnLogBd {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hL : 1 ≤ L) (hs : b-a ≤ L^2*Real.sqrt a) :
    Real.log (1+(b-a)/fnR a) ≤ 2*L := by
  have hr : 0 < fnR a := by unfold fnR;positivity
  have h1 : (b-a)/fnR a ≤ L^2 := (div_le_iff₀ hr).mpr
    (hs.trans (mul_le_mul_of_nonneg_left (fnRoots ha).1 (sq_nonneg _)))
  have h2 := Real.log_le_log (by have := sub_nonneg.mpr hab;positivity : 0 < 1+(b-a)/fnR a)
    (by nlinarith : 1+(b-a)/fnR a ≤ (1+L)^2)
  rw [Real.log_pow] at h2
  norm_num at h2
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+L)]

set_option maxHeartbeats 1200000 in
private lemma fnBlockBd (F : fnF) {a b L : ℝ} (ha : 10 ≤ a) (hab : a ≤ b)
    (hl : Real.log b ≤ L) (hL : 1 ≤ L) (hs : b-a ≤ L^2*Real.sqrt a)
    (hp : L^9 ≤ Real.sqrt a) :
    ‖fnV a b-((b-a:ℝ):ℂ)*fnMain a‖ ≤ 874*L^3/Real.sqrt a := by
  have ha0 : 0 < a := by linarith
  have hr : 0 < fnR a := by unfold fnR;positivity
  have hd := sub_nonneg.mpr hab
  obtain ⟨h1,h2,_⟩ := fnSmall ha0 hab hL hs
  refine (fnBlock F ha hab hl hL h1 h2).trans ?_
  have hc : ‖fnC a‖ ≤ L^2*(2/(a*Real.sqrt a)) := by
    rw [fnC,norm_mul,fnEn,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,
      abs_of_nonneg (fnAmp0 ha0)]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (znDensity ha hl a ⟨le_rfl,hab⟩) 2)
      (fnAmpBd ha0) (fnAmp0 ha0) (sq_nonneg _)
  have he : 10*L^2*(L^6/Real.sqrt a)/(a*Real.sqrt a)*(b-a)^2 ≤ 10*L^3/Real.sqrt a := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hs 2) (by positivity :
      0 ≤ 10*L^2*(L^6/Real.sqrt a)/(a*Real.sqrt a))).trans ?_
    rw [mul_pow (L^2),Real.sq_sqrt ha0.le]
    field_simp
    <;> nlinarith
  have he' : ‖fnC a‖*(fnR a*(6*fnR a*Real.log (1+(b-a)/fnR a))) ≤
      864*L^3/Real.sqrt a := by
    have hh := (fnRoots ha0).2
    have hlog := fnLogBd ha0 hab hL hs
    have h3 : 0 ≤ Real.log (1+(b-a)/fnR a) := Real.log_nonneg (by
      exact le_add_of_nonneg_right (by positivity))
    refine (show ‖fnC a‖*(fnR a*(6*fnR a*Real.log (1+(b-a)/fnR a))) ≤
      (L^2*(2/(a*Real.sqrt a)))*(6*Real.sqrt a*(6*(6*Real.sqrt a)*(2*L))) by gcongr).trans_eq ?_
    field_simp
    <;> ring_nf
    <;> rw [Real.sq_sqrt ha0.le]
  exact (add_le_add he he').trans_eq (by ring)

private def fnP (a : ℝ) := Real.log (a/(2*Real.pi))^3/(6*Real.pi)
private def fnPd (a : ℝ) := 2*Real.pi*znD a^2/a
private lemma fnPder {a : ℝ} (ha : 0 < a) : HasDerivAt fnP (fnPd a) a := by
  have h := (((((hasDerivAt_id' a).div_const (2*Real.pi)).log (by positivity)).pow 3).div_const
    (6*Real.pi))
  convert h using 1
  · rfl
  unfold fnPd znD
  norm_num
  field_simp
  <;> ring

set_option maxHeartbeats 1000000 in
private lemma fnChange {a b x L : ℝ} (ha : 10 ≤ a) (hl : Real.log b ≤ L)
    (hL : 1 ≤ L) (hx : x ∈ Set.Icc a b) :
    |fnPd x-fnPd a| ≤ 24*L^2*((b-a)/a)/a := by
  have ha0 : 0 < a := by linarith
  have hx0 := ha0.trans_le hx.1
  have hab := hx.1.trans hx.2
  have hh := sub_nonneg.mpr hab
  have h1 := fnPairD ha hl hx hx le_rfl
  rw [← sq] at h1
  have h2 : |znD a^2| ≤ L^2 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (znDensity ha hl a ⟨le_rfl,hab⟩) 2
  have he : fnPd x-fnPd a =
      2*Real.pi*((znD x^2-znD a^2)/x+znD a^2*((a-x)/a)/x) := by
    unfold fnPd;field_simp;ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  have h3 : |(a-x)/a| ≤ (b-a)/a := by
    rw [abs_div,abs_of_nonpos (sub_nonpos.mpr hx.1),abs_of_pos ha0]
    exact div_le_div_of_nonneg_right (by linarith [hx.2]) ha0.le
  have h4 : |(znD x^2-znD a^2)/x+znD a^2*((a-x)/a)/x| ≤
      2*L^2*((b-a)/a)/a+L^2*((b-a)/a)/a := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_div,abs_mul,abs_of_pos hx0]
    exact add_le_add (div_le_div₀ (by positivity)
      (h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))) ha0 hx.1)
      (div_le_div₀ (by positivity) (mul_le_mul h2 h3 (abs_nonneg _) (sq_nonneg _)) ha0 hx.1)
  exact (mul_le_mul (by linarith [Real.pi_le_four] : 2*Real.pi ≤ 8) h4 (abs_nonneg _)
    (by norm_num)).trans_eq (by ring)

private lemma fnMainBd {a b L : ℝ} (ha : 10 ≤ a) (hab : a ≤ b)
    (hl : Real.log b ≤ L) (hL : 1 ≤ L) (hs : b-a ≤ L^2*Real.sqrt a)
    (hp : L^9 ≤ Real.sqrt a) :
    ‖((b-a:ℝ):ℂ)*fnMain a-(-Complex.I*((fnP b-fnP a:ℝ):ℂ))‖ ≤ 24*L^3/Real.sqrt a := by
  have ha0 : 0 < a := by linarith
  let f (x : ℝ) := fnP x-x*fnPd a
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) :
      HasDerivWithinAt f (fnPd x-fnPd a) (Set.Icc a b) x := by
    have hh := ((fnPder (ha0.trans_le hx.1)).sub
      ((hasDerivAt_id' x).mul_const (fnPd a))).hasDerivWithinAt (s:=Set.Icc a b)
    rw [one_mul] at hh
    exact hh
  have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun x hx => (Real.norm_eq_abs _).trans_le (fnChange ha hl hL hx))
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  have he : ((b-a:ℝ):ℂ)*fnMain a-(-Complex.I*((fnP b-fnP a:ℝ):ℂ)) =
      Complex.I*((f b-f a:ℝ):ℂ) := by unfold f fnPd fnMain;push_cast;ring
  rw [he,norm_mul,Complex.norm_I,one_mul,Complex.norm_real]
  rw [Real.norm_eq_abs (b-a),abs_of_nonneg (sub_nonneg.mpr hab)] at h
  refine h.trans ?_
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr hab) hs 2
  rw [mul_pow,Real.sq_sqrt ha0.le] at hh
  have hh' := (pow_le_pow_right₀ hL (by decide : 3 ≤ 9)).trans hp
  calc
    _ = 24*L^2*(b-a)^2/a^2 := by ring
    _ ≤ 24*L^2*((L^2)^2*a)/a^2 := by gcongr
    _ = 24*L^3*L^3/a := by field_simp <;> ring
    _ ≤ 24*L^3*Real.sqrt a/a := by gcongr
    _ = _ := by rw [div_eq_div_iff ha0.ne' (by positivity),mul_assoc,← sq,Real.sq_sqrt ha0.le]

private lemma fnSum {W : ℕ} {L A : ℝ} {t : ℕ → ℝ} (hL : 1 ≤ L)
    (hw : 0 < W) (ht : t 0 = A) (ha : 10 ≤ A) (hp : L^9 ≤ Real.sqrt A)
    (hlog : Real.log (t W) ≤ L)
    (hstep : ∀ i < W, t i < t (i+1) ∧ t (i+1) = min (t W) (t i + L^2*Real.sqrt (t i)))
    (hmono : ∀ i j : ℕ, i ≤ j → j ≤ W → t i ≤ t j) :
    (∑ i ∈ range W, 898*L^3/Real.sqrt (t i)) ≤ 2694*L^2 := by
  have hL0 : 0 < L := by linarith
  have hlow (i : ℕ) (hi : i ≤ W) : A ≤ t i := ht ▸ hmono 0 i (Nat.zero_le i) hi
  have hsmall (i : ℕ) (hi : i ≤ W) :
      L^2 ≤ Real.sqrt (t i) :=
    ((pow_le_pow_right₀ hL (by decide : 2 ≤ 9)).trans hp).trans (Real.sqrt_le_sqrt (hlow i hi))
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  have hh : (∑ i ∈ range m, 898*L^3/Real.sqrt (t i)) ≤
      ∑ i ∈ range m, 1796*L*(Real.log (t (i+1))-Real.log (t i)) := by
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    have h0 : i < m+1 := by omega
    have h1 := hlow i h0.le
    have h2 : t (i+1) < t (m+1) :=
      (hmono (i+1) m hi' (by omega)).trans_lt (hstep m (by omega)).1
    have h5 := (hstep i h0).2
    have hu : t i + L^2*Real.sqrt (t i) ≤ t (m+1) := by
      by_contra! h
      rw [min_eq_left h.le] at h5
      exact h2.ne h5
    rw [min_eq_right hu] at h5
    have h3 : 0 < t i := by linarith
    have h4 : 0 < t (i+1) := h3.trans (hstep i h0).1
    have h6 : t (i+1) ≤ 2*t i := by
      nlinarith only [h5,Real.sq_sqrt h3.le,
        mul_le_mul_of_nonneg_right (hsmall i h0.le) (Real.sqrt_nonneg (t i))]
    have h7 : L^2/(2*Real.sqrt (t i)) ≤ Real.log (t (i+1))-Real.log (t i) := by
      rw [← Real.log_div h4.ne' h3.ne']
      refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos (div_pos h4 h3))
      rw [inv_div,one_sub_div h4.ne',show t (i+1)-t i = L^2*Real.sqrt (t i) by linarith]
      refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) h4 h6)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [congrArg (fun x => L^2*x) (Real.sq_sqrt h3.le)]
    exact le_trans (le_of_eq (by field_simp <;> ring))
      (mul_le_mul_of_nonneg_left h7 (by positivity : 0 ≤ 1796*L))
  rw [← mul_sum,sum_range_sub (fun i => Real.log (t i)),ht] at hh
  have h1 := hlow m (by omega)
  have h2 := Real.log_le_log (by linarith : 0 < t m) (hstep m (by omega)).1.le
  have h3 := mul_le_mul_of_nonneg_left (show Real.log (t m)-Real.log A ≤ L by
    linarith [Real.log_nonneg (by linarith : 1 ≤ A)]) (by positivity : 0 ≤ 1796*L)
  have h4 : 898*L^3/Real.sqrt (t m) ≤ 898*L^2 := by
    have h5 : L ≤ Real.sqrt (t m) := le_trans (by nlinarith) (hsmall m (by omega))
    exact (div_le_div_of_nonneg_left (by positivity) hL0 h5).trans_eq (by field_simp)
  rw [sum_range_succ];linarith

set_option maxHeartbeats 1300000 in
private lemma fnAll (F : fnF) {W : ℕ} {L A : ℝ} {t : ℕ → ℝ} (hL : 1 ≤ L)
    (hw : 0 < W) (ht : t 0 = A) (ha : 10 ≤ A) (hp : L^9 ≤ Real.sqrt A)
    (hlog : Real.log (t W) ≤ L)
    (hstep : ∀ i < W, t i < t (i+1) ∧ t (i+1) = min (t W) (t i + L^2*Real.sqrt (t i)))
    (hmono : ∀ i j : ℕ, i ≤ j → j ≤ W → t i ≤ t j) :
    ‖(∑ i ∈ range W, fnV (t i) (t (i+1)))-(-Complex.I*((fnP (t W)-fnP A:ℝ):ℂ))‖ ≤
      2694*L^2 := by
  have he : -Complex.I*((fnP (t W)-fnP A:ℝ):ℂ) =
      ∑ i ∈ range W, -Complex.I*((fnP (t (i+1))-fnP (t i):ℝ):ℂ) := by
    rw [← mul_sum,← Complex.ofReal_sum,sum_range_sub (fun i => fnP (t i)),ht]
  rw [he,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ (fnSum hL hw ht ha hp hlog hstep hmono))
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  have h1 : A ≤ t i := ht ▸ hmono 0 i (Nat.zero_le i) hi'.le
  have h2 := ha.trans h1
  have h3 := (hstep i hi').1.le
  have h4 := (Real.log_le_log (by linarith : 0 < t (i+1))
    (hmono (i+1) W hi' le_rfl)).trans hlog
  have h5 : t (i+1)-t i ≤ L^2*Real.sqrt (t i) := by
    rw [(hstep i hi').2,sub_le_iff_le_add,add_comm (L^2*_)]
    exact min_le_right _ _
  have h6 := hp.trans (Real.sqrt_le_sqrt h1)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (fnBlockBd F h2 h3 h4 hL h5 h6)
      (fnMainBd h2 h3 h4 hL h5 h6)).trans_eq (by ring))

private def fnMsum (J : Finset ℝ) (K : ℝ → ℝ → ℂ) :=
  ∑ y ∈ J, ∑ z ∈ J, ((znM y*znM z:ℕ):ℂ)*K y z
private lemma fnLift (J : Finset ℝ) (K : ℝ → ℝ → ℂ) (X : ℝ) :
    ‖fnMsum J K-(X:ℂ)*fnMsum J znH‖ ≤
      ∑ y ∈ J, ∑ z ∈ J, ((znM y*znM z:ℕ):ℝ)*‖K y z-(X:ℂ)*znH y z‖ := by
  unfold fnMsum
  rw [mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y _ => ?_)
  rw [mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
  rw [mul_left_comm (X:ℂ),← mul_sub,norm_mul,Complex.norm_natCast]

set_option maxHeartbeats 1200000 in
private lemma fnLiftAll {W : ℕ} {X L ε : ℝ} (J : ℕ → Finset ℝ)
    (V : ℕ → ℂ) (K : ℝ → ℝ → ℂ) (d : ℝ) (hx : 0 < X) (hl : 1 ≤ L)
    (he : 1400 ≤ ε*L)
    (h1 : (∑ i ∈ range W, ∑ y ∈ J i, ∑ z ∈ J i, ((znM y*znM z:ℕ):ℝ)*
        ‖K y z-(X:ℂ)*znH y z‖) ≤ 2*X)
    (h2 : (∑ i ∈ range W, ‖fnMsum (J i) znH-V i‖) ≤ 1)
    (h3 : ‖(∑ i ∈ range W, V i)-(-Complex.I*(d:ℂ))‖ ≤ 2694*L^2) :
    ‖(∑ i ∈ range W, fnMsum (J i) K)+Complex.I*((X*d:ℝ):ℂ)‖ ≤ ε*(2*X)*L^3 := by
  have h4 : ‖(∑ i ∈ range W, fnMsum (J i) K)-(X:ℂ)*(∑ i ∈ range W, fnMsum (J i) znH)‖ ≤
      2*X := by
    rw [mul_sum,← sum_sub_distrib]
    exact (norm_sum_le _ _).trans ((sum_le_sum fun i _ => fnLift (J i) K X).trans h1)
  have h5 : ‖(∑ i ∈ range W, fnMsum (J i) znH)-(-Complex.I*(d:ℂ))‖ ≤ 1+2694*L^2 := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ h3)
    rw [← sum_sub_distrib]
    exact (norm_sum_le _ _).trans h2
  rw [show ∀ w : ℂ, w+Complex.I*((X*d:ℝ):ℂ) = w-(X:ℂ)*(-Complex.I*(d:ℂ)) by
    intro;push_cast;ring]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h4 ?_).trans
    (show 2*X+X*(1+2694*L^2) ≤ ε*(2*X)*L^3 by
      linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ X*L^2),
        mul_le_mul_of_nonneg_left (one_le_pow₀ hl (n:=2)) hx.le,hx]))
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx]
  exact mul_le_mul_of_nonneg_left h5 hx.le

private lemma fnLarge {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, 100 ≤ N ∧
      let A := (N:ℝ)^(1/4:ℝ)
      10 ≤ A ∧ 12 ≤ Real.log A ∧ A+10 ≤ Real.sqrt N/4 ∧
      1 ≤ Real.log N ∧ 1400 ≤ ε*Real.log N ∧ Real.log N^9 ≤ Real.sqrt A := by
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hA : Tendsto (fun N : ℕ => (N:ℝ)^(1/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hn
  have hs := (isLittleO_log_rpow_rpow_atTop 9 (by norm_num : (0:ℝ)<1/8)).bound one_pos
  filter_upwards [eventually_ge_atTop 100,hA.eventually_ge_atTop 12,
    hA.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 12),
    hn.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 1),
    hn.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (1400/ε)),
    hn.eventually hs] with N hN ha hal hnl h1 h
  have h0 : (0:ℝ) < N := by positivity
  have hsq : ((N:ℝ)^(1/4:ℝ))^2 = Real.sqrt N := by
    rw [← Real.rpow_mul_natCast h0.le,Real.sqrt_eq_rpow]
    norm_num
  simp only [Real.norm_eq_abs,show Real.log N ^ (9:ℝ) = Real.log N ^ (9:ℕ) by
      simpa using Real.rpow_natCast (Real.log N) 9,
    abs_of_pos (by positivity : 0 < Real.log N^9),one_mul,
    abs_of_nonneg (Real.rpow_nonneg h0.le _)] at h
  refine ⟨hN,by linarith,hal,by nlinarith,hnl,by linarith [(div_le_iff₀ he).mp h1],?_⟩
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul h0.le,show (1/4:ℝ)*(1/2) = 1/8 by norm_num]
  exact h


set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SN5 : (RiemannHypothesis →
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
let I := (Finset.Icc 1 N).filter (fun n : ℕ => X*(1-η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ X*(1+η))
let f : ℝ → ℕ → ℂ := fun y n => e (y*Real.log ((n:ℝ)/X))/(Real.sqrt n:ℂ)
let K : ℝ → ℝ → ℂ := fun y z =>
  ∑ n ∈ I, ∑ m ∈ I, if n+m ≤ N then f y n * f z m else 0
(∑ i ∈ Finset.range W, ∑ y ∈ J i, ∑ z ∈ J i, ((mult y*mult z:ℕ):ℝ) * ‖K y z-(X:ℂ)*H y z‖) ≤ (N:ℝ) →
(∑ i ∈ Finset.range W, ‖(∑ y ∈ J i, ∑ z ∈ J i, ((mult y*mult z:ℕ):ℂ)*H y z)-V i‖) ≤ 1 →
let d : ℝ := (N:ℝ)*(Real.log (B/(2*Real.pi))^3-Real.log (A/(2*Real.pi))^3)/(12*Real.pi)
‖(∑ i ∈ Finset.range W, ∑ y ∈ J i, ∑ z ∈ J i, ((mult y*mult z:ℕ):ℂ)*K y z)
  + Complex.I*(d:ℂ)‖ ≤ ε*(N:ℝ)*Real.log N^3) := by
  intro rh ε he
  obtain ⟨n,hn⟩ := eventually_atTop.mp (fnLarge he)
  refine ⟨n,(hn n le_rfl).1,?_⟩
  intro N hN mult X η A cap W t Γ hw ht B hstep hg _ M hm _ J e H D V I f K h1 h2 d
  obtain ⟨h0,ha,hla,hc,hL,hε,hp⟩ := hn N hN
  have hn0 : (0:ℝ) < N := by positivity
  have hx : 0 < X := by unfold X;positivity
  have hn1 : (100:ℝ) ≤ N := by exact_mod_cast h0
  have hη : 0 < η := by unfold η;positivity
  have hmono (i j : ℕ) (hij : i ≤ j) (hj : j ≤ W) : t i ≤ t j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j h ih => exact (ih (by omega)).trans (hstep j (by omega)).1.le
  have hb : B ≤ Real.sqrt N := by
    refine ynCap Conjectures.Goldbach.ZetaZeroCountExplicit rh Γ ha hla
      (ht.symm.le.trans (hmono 0 W (Nat.zero_le W) le_rfl)) hg ?_ hc
    have hx' : X = N/2 := rfl
    exact (Nat.cast_le.mpr hm).trans ((Nat.floor_le (by positivity)).trans
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by nlinarith)) (by norm_num)))
  have hb0 : 0 < B := by
    have ha' : 10 ≤ A := ha
    have hB : A ≤ B := ht ▸ hmono 0 W (Nat.zero_le W) le_rfl
    linarith
  have hlog : Real.log (t W) ≤ Real.log N := Real.log_le_log hb0
    (hb.trans (by nlinarith [Real.sq_sqrt hn0.le]))
  have h3 := fnAll LixiangAnalyticNumberTheory.AnalyticTools.norm_scaled_fresnel_sub_le
    hL hw ht ha hp hlog hstep hmono
  have heq : 2*X = N := by unfold X;ring
  have hd : d = X*(fnP (t W)-fnP A) := by unfold d X B fnP;ring
  have hh := fnLiftAll (W:=W) J V K (fnP (t W)-fnP A) hx hL hε
    (by rw [heq];exact h1) h2 h3
  rw [heq,← hd] at hh
  exact hh
