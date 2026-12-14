import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Bound

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
namespace MovingWindow

def bess (z : ℂ) := ∫ t in Set.Ici (0 : ℝ), Complex.exp (-z * Real.cosh t)

def mass (g : ℝ → ℝ) : ℝ := ∫ y : ℝ, Real.exp (y/2) * (g y)^2

def win (g : ℝ → ℝ) (v : ℝ) : ℝ :=
  if 0 < v then Real.rpow (2*v) (-1/2) * (g (Real.log (2*v)))^2 / ((1/2)*mass g) else 0

def mell (g : ℝ → ℝ) (s : ℂ) :=
  ∫ v in Set.Ioi (0 : ℝ), (win g v : ℂ) * Complex.exp ((s-1) * Real.log v)

def shape (v : ℝ) := min (Real.rpow v 1.04) (Real.rpow v (-2.04))
def target (v : ℝ) := min (Real.rpow v 3.08) (Real.rpow v (-2.04))
def factor (w : ℝ → ℝ) (u t : ℝ) := Real.exp t * w (t + Real.log u) * w (t + Real.log (1-u))
def jet (n : ℕ) (f : ℝ → ℝ) (t R : ℝ) : Prop := ∀ k : ℕ, k ≤ n → |iteratedDeriv k f t| ≤ R
def smooth (f : ℝ → ℝ) : Prop := ∀ j : ℕ, ContDiff ℝ j f

lemma mell_one (g : ℝ → ℝ) (hm : mass g ≠ 0) : mell g 1 = 1 := by
  let f := fun x : ℝ => Real.rpow x (-1/2) * (g (Real.log x))^2
  have h0 (y : ℝ) : Real.exp y • f (Real.exp y) = Real.exp (y/2) * (g y)^2 := by
    dsimp only [f]
    change Real.exp y • ((Real.exp y) ^ (-1/2 : ℝ) * (g (Real.log (Real.exp y)))^2) = _
    rw [smul_eq_mul, Real.log_exp, ← mul_assoc, ← Real.exp_mul, ← Real.exp_add]
    congr 2
    ring
  have hf : (∫ x in Ioi (0 : ℝ), f x) = mass g := by
    rw [← integral_comp_exp f]
    simp only [h0, mass]
  have hw : (∫ v in Ioi (0 : ℝ), win g v) = 1 := by
    calc
      _ = ∫ v in Ioi (0 : ℝ), f (2*v) / ((1/2)*mass g) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
        exact ite_eq_left (show 0 < v from hv)
      _ = 1 := by
        rw [integral_div, integral_comp_mul_left_Ioi f 0 (by norm_num : (0 : ℝ) < 2),
          mul_zero, hf, smul_eq_mul, one_div]
        exact div_self (mul_ne_zero (by norm_num) hm)
  simp only [mell, sub_self, zero_mul, Complex.exp_zero, mul_one]
  rw [integral_complex_ofReal, hw, Complex.ofReal_one]

lemma bess_real_int {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ => Real.exp (-a * Real.cosh t)) (Ici (0:ℝ)) := by
  have he : IntegrableOn (fun t : ℝ => Real.exp ((-a/2)*t)) (Ici (0:ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr
      (integrableOn_exp_mul_Ioi (by linarith : -a / 2 < 0) 0)
  refine Integrable.mono' he (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  have ht : t / 2 ≤ Real.cosh t := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp t, Real.exp_pos (-t)]
  nlinarith [mul_le_mul_of_nonneg_left ht ha.le]

lemma bess_int {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z * Real.cosh t)) (Ici (0:ℝ)) := by
  refine Integrable.mono' (bess_real_int hz)
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with t
  simp [Complex.norm_exp, Complex.mul_re]

lemma bess_le_real (z : ℂ) :
    ‖bess z‖ ≤ ∫ t in Ici (0:ℝ), Real.exp (-z.re * Real.cosh t) := by
  unfold bess
  refine (norm_integral_le_integral_norm _).trans ?_
  simp [Complex.norm_exp, Complex.mul_re]

lemma bess_real_eq (a : ℝ) :
    ‖bess (a : ℂ)‖ = ∫ t in Ici (0:ℝ), Real.exp (-a * Real.cosh t) := by
  have h : bess (a : ℂ) = ((∫ t in Ici (0:ℝ), Real.exp (-a * Real.cosh t) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [bess, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_neg]
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  exact integral_nonneg fun _ => (Real.exp_pos _).le

lemma bess_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 0 < a → a ≤ 2 → c ≤ ‖bess (a : ℂ)‖ := by
  have hi := bess_real_int (show (0 : ℝ) < 2 by norm_num)
  refine ⟨∫ t in Ici (0:ℝ), Real.exp (-2 * Real.cosh t), ?_, ?_⟩
  · apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hi).mpr
    rw [Function.support_eq_univ (fun _ => (Real.exp_pos _).ne'), Measure.restrict_apply_univ,
      Real.volume_Ici]
    exact ENNReal.zero_lt_top
  · intro a ha h2
    rw [bess_real_eq]
    refine integral_mono hi (bess_real_int ha) fun t => Real.exp_le_exp.mpr ?_
    exact mul_le_mul_of_nonneg_right (neg_le_neg h2) (Real.cosh_pos _).le

private lemma bess_shift (a b t : ℝ) (hb : 0 < b) (hab : a ≤ 40*b) (ht : 100 ≤ t) :
    Real.exp (-b * Real.cosh t) ≤ Real.exp (-a * Real.cosh (t-100)) := by
  have h : 40 ≤ Real.cosh 100 := by
    rw [Real.cosh_eq]
    linarith [Real.add_one_le_exp 100, Real.exp_pos (-100)]
  have hu : Real.cosh (t-100) * 40 ≤ Real.cosh t := by
    have hk := Real.cosh_add (t-100) 100
    rw [sub_add_cancel] at hk
    rw [hk]
    exact (mul_le_mul_of_nonneg_left h (Real.cosh_pos _).le).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr ht))
        (Real.sinh_nonneg_iff.mpr (by norm_num))))
  rw [Real.exp_le_exp, neg_mul, neg_mul, neg_le_neg_iff]
  calc
    _ ≤ (40*b) * Real.cosh (t-100) := mul_le_mul_of_nonneg_right hab (Real.cosh_pos _).le
    _ = b * (Real.cosh (t-100) * 40) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu hb.le

private lemma bess_additive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ 40*b) :
    (∫ t in Ici (0:ℝ), Real.exp (-b * Real.cosh t)) ≤ 100 + ‖bess (a : ℂ)‖ := by
  let G := (Ici (0:ℝ)).indicator (fun t : ℝ => Real.exp (-a * Real.cosh t))
  let H := (Ico (0:ℝ) 100).indicator (fun _ => (1:ℝ))
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ici).mpr (bess_real_int ha)
  have hH : Integrable H := (integrable_indicator_iff measurableSet_Ico).mpr
    (integrableOn_const (by rw [Real.volume_Ico]; finiteness))
  have he : (∫ t : ℝ, H t + G (t-100)) = 100 + ‖bess (a : ℂ)‖ := by
    rw [integral_add hH (hG.comp_sub_right 100), integral_sub_right_eq_self]
    dsimp only [H, G]
    rw [integral_indicator measurableSet_Ico, integral_indicator measurableSet_Ici,
      setIntegral_const, Real.volume_real_Ico, bess_real_eq]
    norm_num
  rw [← he, ← integral_indicator measurableSet_Ici]
  refine integral_mono ((integrable_indicator_iff measurableSet_Ici).mpr (bess_real_int hb))
    (hH.add (hG.comp_sub_right 100)) ?_
  intro t
  dsimp only [H, G, Pi.add_apply]
  rcases lt_or_ge t 0 with ht | ht
  · rw [Set.indicator_of_notMem (show t ∉ Ici (0:ℝ) from not_le.mpr ht),
        Set.indicator_of_notMem (show t ∉ Ico (0:ℝ) 100 from fun h => (not_le.mpr ht) h.1),
        Set.indicator_of_notMem (show t-100 ∉ Ici (0:ℝ) from
          not_le.mpr (sub_neg.mpr (show t < 100 by linarith))), add_zero]
  rw [Set.indicator_of_mem (show t ∈ Ici (0:ℝ) from ht)]
  rcases lt_or_ge t 100 with ht' | ht'
  · rw [Set.indicator_of_mem (show t ∈ Ico (0:ℝ) 100 from ⟨ht,ht'⟩),
        Set.indicator_of_notMem (show t-100 ∉ Ici (0:ℝ) from not_le.mpr (sub_neg.mpr ht')), add_zero]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le)
      (Real.cosh_pos t).le)
  · rw [Set.indicator_of_notMem (show t ∉ Ico (0:ℝ) 100 from fun h => (not_lt.mpr ht') h.2),
        Set.indicator_of_mem (show t-100 ∈ Ici (0:ℝ) from sub_nonneg.mpr ht'), zero_add]
    exact bess_shift a b t hb hab ht'

lemma bess_compare : ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (z : ℂ) (a : ℝ), 1 ≤ B →
    0 < a → a ≤ 2 * Real.exp (-B) → 0.05 * Real.exp (-B) ≤ z.re →
    ‖bess z‖ ≤ C * ‖bess (a : ℂ)‖ := by
  obtain ⟨c, hc, hlow⟩ := bess_lower
  refine ⟨100 / c + 1, by positivity, ?_⟩
  intro B z a hB ha ha' hz
  have h2 : a ≤ 2 := by
    linarith [Real.exp_le_one_iff.mpr (show -B ≤ 0 by linarith)]
  have hp : 0 < z.re := lt_of_lt_of_le (by positivity) hz
  refine (bess_le_real z).trans ((bess_additive ha hp (by linarith)).trans ?_)
  rw [add_mul, one_mul]
  refine add_le_add ?_ le_rfl
  calc
    (100:ℝ) = (100 / c) * c := (div_mul_cancel₀ _ hc.ne').symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hlow _ ha h2) (by positivity)

lemma trig_arg (B σ x : ℝ) (hσ : 0 ≤ σ) (hσ' : σ ≤ 1.02) :
    0.8 * Real.exp (|x|-B) + 0.05 * Real.exp (-B) ≤
      (2 * (Real.exp (-B) : ℂ) * Complex.cos (((σ : ℂ) + Complex.I*x)-1/2)).re := by
  have hc : 0.85 ≤ Real.cos (σ-1/2) := by
    refine le_trans ?_ (Real.one_sub_sq_div_two_le_cos (x := σ-1/2))
    nlinarith [mul_nonneg hσ (sub_nonneg.mpr hσ')]
  have he : 1 ≤ Real.exp |x| := Real.one_le_exp_iff.mpr (abs_nonneg x)
  have hh : Real.exp |x| ≤ 2 * Real.cosh x := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_pos (-|x|)]
  have hz : (σ : ℂ) + Complex.I*x - 1/2 = ((σ-1/2 : ℝ) : ℂ) + x * Complex.I := by
    push_cast
    ring
  rw [hz, Complex.cos_add, Complex.cos_mul_I, Complex.sin_mul_I]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.ofReal_re, Complex.ofReal_im, show (2 : ℂ).re = 2 by norm_num,
    show (2 : ℂ).im = 0 by norm_num,
    Complex.cos_ofReal_re, Complex.cosh_ofReal_re, Complex.cos_ofReal_im,
    Complex.sin_ofReal_im, Complex.sinh_ofReal_im, Complex.I_re,
    zero_mul, mul_zero, sub_zero, add_zero]
  rw [sub_eq_add_neg |x| B, Real.exp_add]
  calc
    _ ≤ Real.exp (-B) * (2 * (Real.cos (σ - 1 / 2) * Real.cosh x)) := by
      have hbound : 0.8 * Real.exp |x| + 0.05 ≤ 2 * (Real.cos (σ - 1 / 2) * Real.cosh x) := by
        nlinarith [mul_le_mul_of_nonneg_right hc (Real.cosh_pos x).le]
      linarith only [mul_le_mul_of_nonneg_left hbound (Real.exp_pos (-B)).le]
    _ = _ := by ring

lemma trig_arg_one (B : ℝ) :
    2 * (Real.exp (-B) : ℂ) * Complex.cos ((1 : ℂ)-1/2) =
      ((2 * Real.exp (-B) * Real.cos (1/2) : ℝ) : ℂ) := by
  rw [show (1 : ℂ) - 1/2 = 1/2 by ring]
  push_cast
  rfl

lemma trig_prefactor (σ x : ℝ) (hσ : 0 ≤ σ) :
    ‖Complex.exp ((1-((σ : ℂ) + Complex.I*x)) * Real.log 2)‖ ≤ 2 := by
  rw [Complex.norm_exp]
  simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.add_re,
    Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul,
    mul_zero, sub_zero, add_zero]
  calc
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by
      nlinarith [mul_nonneg hσ (Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num))])
    _ = 2 := Real.exp_log (by norm_num)

def identityK (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ B : ℝ, 1 ≤ B → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1.02 →
    mell (g B) s = Complex.exp ((1-s) * Real.log 2) *
      bess (2 * (Real.exp (-B) : ℂ) * Complex.cos (s-1/2)) /
        ((2*Real.pi*mass (g B) : ℝ) : ℂ)

def refArg (B : ℝ) : ℝ := 2 * Real.exp (-B) * Real.cos (1/2)

lemma ref_range (B : ℝ) : 0 < refArg B ∧ refArg B ≤ 2 * Real.exp (-B) := by
  have hcos : 0 < Real.cos (1/2) :=
    lt_of_lt_of_le (by norm_num) (Real.one_sub_sq_div_two_le_cos (x := 1/2))
  exact ⟨mul_pos (by positivity) hcos,
    mul_le_of_le_one_right (by positivity) (Real.cos_le_one _)⟩

lemma ref_norm {g : ℝ → ℝ → ℝ} (idk : identityK g) {B : ℝ} (hB : 1 ≤ B)
    (hm : mass (g B) ≠ 0) :
    ‖bess (refArg B : ℂ)‖ = ‖((2*Real.pi*mass (g B) : ℝ) : ℂ)‖ := by
  have h := idk B hB 1 (by norm_num) (by norm_num)
  rw [mell_one (g B) hm, sub_self, zero_mul, Complex.exp_zero, one_mul, trig_arg_one] at h
  have hn : ((2*Real.pi*mass (g B) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hm
  exact congrArg norm (by simpa only [one_mul, refArg] using (div_eq_iff hn).mp h.symm)

lemma inv_mass {g : ℝ → ℝ → ℝ} (idk : identityK g) :
    ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B → |((1/2)*mass (g B))⁻¹| ≤ K := by
  obtain ⟨c, hc, hlow⟩ := bess_lower
  refine ⟨4 * Real.pi / c, by positivity, ?_⟩
  intro B hB
  by_cases hm : mass (g B) = 0
  · rw [hm, mul_zero, inv_zero, abs_zero]
    positivity
  obtain ⟨ha, ha'⟩ := ref_range B
  have h := hlow _ ha (by linarith [Real.exp_le_one_iff.mpr (show -B ≤ 0 by linarith)])
  rw [ref_norm idk hB hm, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
  rw [abs_inv, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2), ← one_div]
  rw [div_le_div_iff₀ (by positivity) hc]
  linarith

lemma split_decay (z : ℂ) (r b : ℝ) (hr : 0 ≤ r) (hb : 0 < b) (hz : r+b ≤ z.re) :
    ‖bess z‖ ≤ Real.exp (-r) * ‖bess (b : ℂ)‖ := by
  refine (bess_le_real z).trans ?_
  rw [bess_real_eq, ← integral_const_mul]
  refine integral_mono (bess_real_int (show 0 < z.re by linarith))
    ((bess_real_int hb).const_mul _) fun t => ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right hz (Real.cosh_pos t).le,
    mul_le_mul_of_nonneg_left (Real.one_le_cosh t) hr]

lemma mell_decay {g : ℝ → ℝ → ℝ} (idk : identityK g) :
    ∃ C : ℝ, 0 < C ∧ ∀ B σ x : ℝ, 1 ≤ B → 0 ≤ σ → σ ≤ 1.02 →
      ‖mell (g B) ((σ : ℂ) + Complex.I*x)‖ ≤ C*Real.exp (-0.8*Real.exp (|x|-B)) := by
  obtain ⟨C, hC, hcmp⟩ := bess_compare
  refine ⟨2*C, by positivity, ?_⟩
  intro B σ x hB hs hs'
  rw [idk B hB _ (by simpa [Complex.mul_re] using hs) (by simpa [Complex.mul_re] using hs'),
    norm_div, norm_mul]
  by_cases hm : mass (g B) = 0
  · rw [hm, mul_zero, Complex.ofReal_zero, norm_zero, div_zero]
    positivity
  have hd := split_decay _ _ _ (by positivity) (by positivity) (trig_arg B σ x hs hs')
  have hc := hcmp B ((0.05 * Real.exp (-B) : ℝ) : ℂ) (refArg B) hB
    (ref_range B).1 (ref_range B).2 (by rw [Complex.ofReal_re])
  rw [ref_norm idk hB hm] at hc
  have hp : 0 < ‖((2*Real.pi*mass (g B) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    positivity
  rw [div_le_iff₀ hp]
  have hh := mul_le_mul (trig_prefactor σ x hs)
    (hd.trans (mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le))
    (norm_nonneg _) (by norm_num)
  exact hh.trans_eq (by rw [neg_mul]; ring)

private lemma gamma_tangent {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (t : ℝ) :
    d*t - c*exp t ≤ |d*log (d/c)| := by
  have he : d * exp (t - log (d / c)) = c * exp t := by
    rw [exp_sub, exp_log (div_pos hd hc)]
    field_simp
  have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (t - log (d / c))) hd.le
  rw [he] at ht
  linarith only [ht, hd, le_abs_self (d * log (d / c))]

private lemma gamma_loginc {y B : ℝ} (hB : 1 ≤ B) (hy : B ≤ y) :
    log (1 + y) - log (1 + B) ≤ y - B := by
  have h₁ : 0 < 1 + y := by linarith
  have h₂ : 0 < 1 + B := by linarith
  rw [← log_div h₁.ne' h₂.ne']
  refine (log_le_sub_one_of_pos (div_pos h₁ h₂)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ h₂]
  nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ B by linarith)]

private lemma gamma_point {c A B y : ℝ} (hc : 0 < c) (hA : 0 ≤ A) (hB : 1 ≤ B) (hy : 0 ≤ y) :
    Real.rpow (1+y) A * exp (π*y/2 - c*exp (y-B)) ≤
      exp (|(A+π/2+1)*log ((A+π/2+1)/c)|) * Real.rpow (1+B) A * exp (π*B/2) *
      exp (-|y-B|) := by
  have h₁ : 0 < 1 + y := by linarith
  have h₂ : 0 < 1 + B := by linarith
  change (1+y)^A * _ ≤ _ * (1+B)^A * _ * _
  rw [rpow_def_of_pos h₁, rpow_def_of_pos h₂]
  simp only [← exp_add, exp_le_exp]
  rcases le_total y B with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hlog := mul_le_mul_of_nonneg_right (log_le_log h₁ (by linarith : 1+y ≤ 1+B)) hA
    have hpi := mul_nonneg (sub_nonneg.mpr Real.two_le_pi) (sub_nonneg.mpr h)
    have hce := mul_pos hc (exp_pos (y-B))
    linarith only [hlog, hpi, hce, abs_nonneg ((A+π/2+1)*log ((A+π/2+1)/c))]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    have hlog := mul_le_mul_of_nonneg_right (gamma_loginc hB h) hA
    have ht := gamma_tangent hc (by positivity : 0 < A+π/2+1) (y-B)
    linarith only [hlog, ht]

private lemma gamma_int : Integrable (fun x : ℝ => exp (-|x|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  constructor
  · refine (integrableOn_exp_Iic 0).congr_fun ?_ measurableSet_Iic
    intro x hx
    simp only [abs_of_nonpos (mem_Iic.mp hx), neg_neg]
  · refine (integrableOn_exp_neg_Ioi 0).congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp only [abs_of_pos (mem_Ioi.mp hx)]

lemma gamma_env : ∀ c A : ℝ, 0 < c → 0 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
    let R := fun x : ℝ => Real.rpow (1+|x|) A *
      Real.exp (Real.pi*|x|/2 - c*Real.exp (|x|-B))
    MeasureTheory.Integrable R ∧
    ∀ x : ℝ, (∫ y : ℝ, R y) + R x ≤ C*Real.rpow (1+B) A*Real.exp (Real.pi*B/2) := by
  intro c A hc hA
  let E := fun t : ℝ => exp (-|t|)
  let D := exp (|(A+π/2+1)*log ((A+π/2+1)/c)|)
  let J := ∫ t : ℝ, E t
  have hJ : 0 ≤ J := integral_nonneg (fun t => (exp_pos _).le)
  have hD : 0 < D := exp_pos _
  refine ⟨(J + J + 1) * D, by positivity, ?_⟩
  intro B hB R
  let P := D * (1+B)^A * exp (π*B/2)
  have hP : 0 ≤ P := by
    have : 0 < B := by linarith
    dsimp only [P]
    positivity
  have hpt (x : ℝ) : R x ≤ P * E (|x|-B) := gamma_point hc hA hB (abs_nonneg x)
  have hi : Integrable E := gamma_int
  have hpos (x : ℝ) : 0 ≤ E x := (exp_pos _).le
  have hdom (x : ℝ) : R x ≤ P * (E (x-B) + E (x+B)) := by
    refine (hpt x).trans (mul_le_mul_of_nonneg_left ?_ hP)
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (hpos _)
    · rw [abs_of_nonpos h, show -x-B = -(x+B) by ring]
      have hn : E (-(x+B)) = E (x+B) := by simp only [E, abs_neg]
      rw [hn]
      exact le_add_of_nonneg_left (hpos _)
  have hsub := hi.comp_sub_right B
  have hadd := hi.comp_add_right B
  have hfull := (hsub.add hadd).const_mul P
  have hR : Integrable R := by
    refine hfull.mono' ?_ (Eventually.of_forall fun x => ?_)
    · apply Continuous.aestronglyMeasurable
      apply Continuous.mul
      · exact (continuous_const.add continuous_abs).rpow_const fun _ => Or.inr hA
      · fun_prop
    · rw [Real.norm_of_nonneg (show 0 ≤ R x by
        exact mul_nonneg (rpow_nonneg (by positivity) _) (exp_pos _).le)]
      exact hdom x
  refine ⟨hR, fun x => ?_⟩
  have htotal : (∫ t : ℝ, R t) ≤ P * (J + J) := by
    refine (integral_mono hR hfull hdom).trans_eq ?_
    simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add hsub hadd, integral_sub_right_eq_self E B,
      integral_add_right_eq_self E B]
  have hx : R x ≤ P :=
    (hpt x).trans (mul_le_of_le_one_right hP (exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))))
  refine (add_le_add htotal hx).trans_eq ?_
  dsimp only [P]
  change _ = _ * (1+B)^A * _
  ring

lemma jet_mul {n : ℕ} {f g : ℝ → ℝ} {t R S : ℝ} (hf : smooth f) (hg : smooth g)
    (h1 : jet n f t R) (h2 : jet n g t S) : jet n (fun x => f x * g x) t (2^n * R * S) := by
  have hR : 0 ≤ R := (abs_nonneg _).trans (h1 0 (Nat.zero_le n))
  have hS : 0 ≤ S := (abs_nonneg _).trans (h2 0 (Nat.zero_le n))
  intro k hk
  rw [iteratedDeriv_fun_mul (hf k).contDiffAt (hg k).contDiffAt]
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * R * S := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [abs_mul, abs_mul, Nat.abs_cast]
      have hik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (h1 i (hik.trans hk)) (Nat.cast_nonneg _))
        (h2 _ ((Nat.sub_le k i).trans hk)) (abs_nonneg _) (by positivity)
    _ = 2^k * R * S := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      norm_cast
    _ ≤ 2^n * R * S := by
      gcongr
      norm_num

lemma jet_shift {n : ℕ} {f : ℝ → ℝ} {t a R : ℝ} (h : jet n f (t+a) R) :
    jet n (fun x => f (x+a)) t R := by
  intro k hk
  rw [iteratedDeriv_comp_add_const]
  exact h k hk

lemma jet_exp (n : ℕ) (t : ℝ) : jet n Real.exp t (Real.exp t) := by
  intro k _
  rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, abs_of_pos (Real.exp_pos t)]

private lemma win_as_shift (f : ℝ → ℝ) :
    (fun t => win f (Real.exp t)) =
      (fun t => Real.exp ((-1/2)*(t + Real.log 2)) *
       (f (t + Real.log 2) * f (t + Real.log 2)) / ((1/2)*mass f)) := by
  funext t
  rw [win, ite_eq_left (Real.exp_pos t)]
  change (2 * Real.exp t) ^ (-1 / 2 : ℝ) * _ / _ = _
  rw [Real.rpow_def_of_pos (by positivity), Real.log_mul (by norm_num) (Real.exp_pos t).ne',
    Real.log_exp, add_comm (Real.log 2) t, mul_comm (t + Real.log 2) _, pow_two]

private lemma win_decay (t : ℝ) :
    Real.exp ((-1/2)*(t + Real.log 2)) * Real.exp (-0.77*|t + Real.log 2|) *
      Real.exp (-0.77*|t + Real.log 2|) ≤ Real.exp (1.04*Real.log 2) * shape (Real.exp t) := by
  unfold shape
  change _ ≤ _ * min (Real.exp t ^ (1.04 : ℝ)) (Real.exp t ^ (-2.04 : ℝ))
  rw [← Real.exp_mul, ← Real.exp_mul, mul_min_of_nonneg _ _ (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  refine le_min (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
  · linarith [neg_le_abs (t + Real.log 2)]
  · linarith [le_abs_self (t + Real.log 2), Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)]

private lemma win_g_jet (g : ℝ → ℝ → ℝ)
    (hg : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ B y : ℝ, 1 ≤ B →
      |iteratedDeriv j (g B) y| ≤ C*(1+B)^(j+1)*Real.exp (-0.77*|y|)) (n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ B y : ℝ, 1 ≤ B →
      jet n (g B) y (D*(1+B)^(n+1)*Real.exp (-0.77*|y|)) := by
  choose C hc hbound using hg
  let D := ∑ i ∈ Finset.range (n+1), C i
  have hD (k : ℕ) (hk : k ≤ n) : C k ≤ D :=
    Finset.single_le_sum (f := C) (fun i _ => (hc i).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hD' := (hc 0).trans_le (hD 0 (Nat.zero_le n))
  refine ⟨D, hD', ?_⟩
  intro B y hB k hk
  have h1 : 1 ≤ 1+B := by linarith
  exact (hbound k B y hB).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (hD k hk) (pow_le_pow_right₀ h1 (Nat.succ_le_succ hk))
      (pow_nonneg (zero_le_one.trans h1) _) hD'.le) (Real.exp_pos _).le)

private lemma win_half_jet (n : ℕ) (t : ℝ) :
    jet n (fun u => Real.exp ((-1/2)*u)) t (Real.exp ((-1/2)*t)) := by
  intro k _
  rw [iteratedDeriv_exp_const_mul]
  dsimp only
  rw [abs_mul, abs_pow, Real.abs_exp]
  exact mul_le_of_le_one_left (Real.exp_pos _).le
    (pow_le_one₀ (abs_nonneg _) (by norm_num))

lemma win_jets (g : ℝ → ℝ → ℝ) (hs : ∀ B : ℝ, 1 ≤ B → smooth (g B))
    (hg : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ B y : ℝ, 1 ≤ B →
      |iteratedDeriv j (g B) y| ≤ C*(1+B)^(j+1)*Real.exp (-0.77*|y|))
    (hm : ∃ K : ℝ, 0 < K ∧ ∀ B : ℝ, 1 ≤ B → |((1/2)*mass (g B))⁻¹| ≤ K) :
    (∀ B : ℝ, 1 ≤ B → smooth (fun t => win (g B) (Real.exp t))) ∧
    ∀ n : ℕ, ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ B t : ℝ, 1 ≤ B →
      jet n (fun x => win (g B) (Real.exp x)) t (C*(1+B)^d * shape (Real.exp t)) := by
  have he : smooth (fun y => Real.exp ((-1/2)*y)) := by
    intro j
    fun_prop
  constructor
  · intro B hB j
    rw [win_as_shift]
    exact (((he j).mul ((hs B hB j).mul (hs B hB j))).div_const
      ((1/2)*mass (g B))).comp (contDiff_id.add contDiff_const)
  intro n
  obtain ⟨D, hD, hDg⟩ := win_g_jet g hg n
  obtain ⟨K, hK, hKm⟩ := hm
  refine ⟨2^n * 2^n * D^2 * K * Real.exp (1.04 * Real.log 2), (n+1)+(n+1),
    by positivity, ?_⟩
  intro B t hB
  have hp : 0 ≤ 1+B := by linarith
  have hd := hDg B (t + Real.log 2) hB
  have hsq := jet_mul (hs B hB) (hs B hB) hd hd
  have hall := jet_mul he (fun j => (hs B hB j).mul (hs B hB j))
    (win_half_jet n (t + Real.log 2)) hsq
  rw [win_as_shift]
  intro k hk
  rw [iteratedDeriv_div_const, div_eq_mul_inv, abs_mul]
  refine (mul_le_mul ((jet_shift hall) k hk) (hKm B hB) (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = (2^n * 2^n * D^2 * K * (1+B)^((n+1)+(n+1))) *
        (Real.exp ((-1/2)*(t + Real.log 2)) * Real.exp (-0.77*|t + Real.log 2|) *
          Real.exp (-0.77*|t + Real.log 2|)) := by rw [pow_add]; ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left (win_decay t) (by positivity)).trans ?_
      exact le_of_eq (by ring)

lemma convolution_unit (g : ℝ → ℝ) (t : ℝ) :
    (∫ x : ℝ, win g x * win g (Real.exp t - x)) =
      ∫ u in Ioo (0 : ℝ) 1, factor (fun s => win g (Real.exp s)) u t := by
  let f := fun x : ℝ => win g x * win g (Real.exp t - x)
  have ht := Real.exp_pos t
  have hz (x : ℝ) (hx : x ≤ 0) : win g x = 0 := by
    simp only [win, ite_eq_right (not_lt.mpr hx)]
  calc
    _ = ∫ u : ℝ, Real.exp t * f (Real.exp t * u) := by
      rw [integral_const_mul, Measure.integral_comp_mul_left f, abs_of_pos (inv_pos.mpr ht),
        smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    _ = ∫ u in Ioo (0 : ℝ) 1, Real.exp t * f (Real.exp t * u) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro u hu
      dsimp only [f]
      rcases le_or_gt u 0 with hu0 | hu0
      · rw [hz _ (mul_nonpos_of_nonneg_of_nonpos ht.le hu0), zero_mul, mul_zero]
      · have hu1 : 1 ≤ u := not_lt.mp fun hu1 => hu ⟨hu0, hu1⟩
        rw [hz _ (sub_nonpos.mpr (le_mul_of_one_le_right ht.le hu1)), mul_zero, mul_zero]
    _ = _ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      dsimp only [factor, f]
      rw [Real.exp_add, Real.exp_log hu.1, Real.exp_add, Real.exp_log (sub_pos.mpr hu.2),
        mul_sub, mul_one, mul_assoc]

private lemma smooth_step {f : ℝ → ℝ} (hf : smooth f) (n : ℕ) (t : ℝ) :
    HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n + 1) f t) t := by
  rw [iteratedDeriv_succ]
  exact ((ContDiff.differentiable_iteratedDeriv' n (by
    simpa only [Nat.cast_add, Nat.cast_one] using hf (n + 1) :
      ContDiff ℝ (n + 1) f)) t).hasDerivAt

lemma deriv_meas (f : ℝ → ℝ → ℝ) (hs : ∀ u : ℝ, smooth (f u))
    (hm : ∀ t : ℝ, Measurable (fun u => f u t)) (n : ℕ) (t : ℝ) :
    Measurable (fun u => iteratedDeriv n (f u) t) := by
  induction n generalizing t with
  | zero => simpa only [iteratedDeriv_zero] using hm t
  | succ n ih =>
    refine measurable_of_tendsto_metrizable' (𝓝[≠] (0 : ℝ))
      (f := fun h u => h⁻¹ • (iteratedDeriv n (f u) (t + h) - iteratedDeriv n (f u) t))
      (fun h => ((ih (t+h)).sub (ih t)).const_mul (h⁻¹)) ?_
    exact tendsto_pi_nhds.mpr fun u => (smooth_step (hs u) n t).tendsto_slope_zero

lemma deriv_under (f : ℝ → ℝ → ℝ) (hs : ∀ u ∈ Ioo (0:ℝ) 1, smooth (f u))
    (hmeas : ∀ (n : ℕ) (t : ℝ), AEStronglyMeasurable
      (fun u => iteratedDeriv n (f u) t) (volume.restrict (Ioo (0:ℝ) 1)))
    (hb : ∀ n : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ u ∈ Ioo (0:ℝ) 1, ∀ t : ℝ,
      |iteratedDeriv n (f u) t| ≤ D * Real.exp t) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun s => ∫ u in Ioo (0:ℝ) 1, f u s) t =
      ∫ u in Ioo (0:ℝ) 1, iteratedDeriv n (f u) t := by
  induction n generalizing t with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ, funext ih]
    obtain ⟨C, _, hC⟩ := hb n
    obtain ⟨D, hD, hd⟩ := hb (n+1)
    have ha := ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioo (a := (0:ℝ)) (b := 1))
    have hi : Integrable (fun u => iteratedDeriv n (f u) t)
        (volume.restrict (Ioo (0:ℝ) 1)) := by
      refine Integrable.of_bound (hmeas n t) (C * Real.exp t) ?_
      filter_upwards [ha] with u hu
      rw [Real.norm_eq_abs]
      exact hC u hu t
    have hdom : ∀ᵐ u ∂volume.restrict (Ioo (0:ℝ) 1), ∀ x ∈ Iio (t+1),
        ‖iteratedDeriv (n+1) (f u) x‖ ≤ D * Real.exp (t+1) := by
      filter_upwards [ha] with u hu
      intro x hx
      rw [Real.norm_eq_abs]
      exact (hd u hu x).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_lt hx)) hD.le)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s u => iteratedDeriv n (f u) s)
      (F' := fun s u => iteratedDeriv (n + 1) (f u) s)
      (bound := fun _ => D * Real.exp (t+1))
      (Iio_mem_nhds (show t < t + 1 by linarith))
      (Eventually.of_forall (hmeas n)) hi (hmeas (n+1) t) hdom
      (integrable_const _) (ha.mono fun u hu x _ => smooth_step (hs u hu) n x)).2.deriv

private lemma smooth_translate {w : ℝ → ℝ} (hw : smooth w) (a : ℝ) :
    smooth (fun s => w (s + a)) := by
  intro j
  exact (hw j).comp (contDiff_id.add contDiff_const)

lemma factor_smooth {w : ℝ → ℝ} (hw : smooth w) (u : ℝ) : smooth (factor w u) := by
  intro j
  exact (Real.contDiff_exp.mul (smooth_translate hw (Real.log u) j)).mul
    (smooth_translate hw (Real.log (1-u)) j)

lemma factor_jet {w : ℝ → ℝ} {n : ℕ} {R : ℝ} (hw : smooth w)
    (hj : ∀ s : ℝ, jet n w s (R * shape (Real.exp s))) (u t : ℝ) (hu : u ∈ Ioo (0:ℝ) 1) :
    jet n (factor w u) t ((2^n * 2^n * R^2) *
      (Real.exp t * shape (Real.exp t*u) * shape (Real.exp t*(1-u)))) := by
  have h₀ : smooth Real.exp := fun _ => Real.contDiff_exp
  have h₁ := smooth_translate hw (Real.log u)
  have h₂ := smooth_translate hw (Real.log (1-u))
  have hleft := jet_mul h₀ h₁ (jet_exp n t) (jet_shift (hj (t + Real.log u)))
  have h := jet_mul (fun j => (h₀ j).mul (h₁ j)) h₂ hleft
    (jet_shift (hj (t + Real.log (1-u))))
  rw [Real.exp_add, Real.exp_log hu.1, Real.exp_add, Real.exp_log (sub_pos.mpr hu.2)] at h
  refine Eq.mp (congrArg (jet n (factor w u) t) ?_) h
  ring

lemma shape_pos {v : ℝ} (hv : 0 < v) : 0 ≤ shape v := by
  unfold shape
  exact le_min (rpow_nonneg hv.le _) (rpow_nonneg hv.le _)

lemma shape_unit {v : ℝ} (hv : 0 < v) : shape v ≤ 1 := by
  rcases le_total v 1 with h | h
  · exact (min_le_left _ _).trans (rpow_le_one hv.le h (by norm_num))
  · exact (min_le_right _ _).trans (rpow_le_one_of_one_le_of_nonpos h (by norm_num))

lemma shape_meas : Measurable shape := by
  change Measurable (fun v : ℝ => min (v ^ (1.04 : ℝ)) (v ^ (-2.04 : ℝ)))
  fun_prop

private lemma shape_l1 : IntegrableOn shape (Ioi (0:ℝ)) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1), integrableOn_union]
  constructor
  · refine IntegrableOn.of_bound (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
      shape_meas.aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (shape_pos hx.1)]
    exact shape_unit hx.1
  · have hi := integrableOn_Ioi_rpow_of_lt (a := -2.04) (by norm_num) (zero_lt_one : (0:ℝ) < 1)
    refine Integrable.mono' hi shape_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (shape_pos (zero_lt_one.trans hx))]
    exact min_le_right _ _

private lemma shape_scaled {v : ℝ} (hv : 0 < v) :
    (∫ u in Ioo (0:ℝ) 1, v * shape (v*u)) ≤ ∫ x in Ioi (0:ℝ), shape x := by
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left shape v,
    mul_zero, mul_one, intervalIntegral.integral_of_le hv.le]
  exact setIntegral_mono_set shape_l1
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ h => shape_pos h)
    (Eventually.of_forall (fun _ h => h.1))

private lemma shape_scaled_rev (v : ℝ) :
    (∫ u in Ioo (0:ℝ) 1, v * shape (v*(1-u))) =
      ∫ u in Ioo (0:ℝ) 1, v * shape (v*u) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  simpa only [sub_self, sub_zero] using
    (intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1)
      (fun u => v * shape (v*u)) 1)

private lemma shape_prod_nn {v : ℝ} (hv : 0 < v) :
    0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)]
      (fun u => v * shape (v*u) * shape (v*(1-u))) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  exact mul_nonneg (mul_nonneg hv.le (shape_pos (mul_pos hv hu.1)))
    (shape_pos (mul_pos hv (sub_pos.mpr hu.2)))

private lemma shape_small {v : ℝ} (hv : 0 < v) :
    (∫ u in Ioo (0:ℝ) 1, v * shape (v*u) * shape (v*(1-u))) ≤ v ^ (3.08 : ℝ) := by
  have ha {u : ℝ} (hu : 0 < u) (h1 : u ≤ 1) : shape (v*u) ≤ v ^ (1.04 : ℝ) :=
    (min_le_left _ _).trans (Real.rpow_le_rpow (mul_nonneg hv.le hu.le)
      (mul_le_of_le_one_right hv.le h1) (by norm_num))
  calc
    _ ≤ ∫ _u in Ioo (0:ℝ) 1, v * v ^ (1.04 : ℝ) * v ^ (1.04 : ℝ) := by
      refine integral_mono_of_nonneg (shape_prod_nn hv)
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      exact mul_le_mul (mul_le_mul_of_nonneg_left (ha hu.1 hu.2.le) hv.le)
        (ha (sub_pos.mpr hu.2) (sub_le_self 1 hu.1.le))
        (shape_pos (mul_pos hv (sub_pos.mpr hu.2))) (by positivity)
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left zero_le_one, one_smul,
        show (3.08:ℝ) = (1 + 1.04) + 1.04 by norm_num, Real.rpow_add hv,
        Real.rpow_add hv, Real.rpow_one]

private lemma shape_large_point {v u : ℝ} (hv : 0 < v) (hu : u ∈ Ioo (0:ℝ) 1) :
    v * shape (v*u) * shape (v*(1-u)) ≤
      ((1/2:ℝ) ^ (-2.04:ℝ) * v ^ (-2.04:ℝ)) *
        (v * shape (v*u) + v * shape (v*(1-u))) := by
  have hleft := shape_pos (mul_pos hv hu.1)
  have hright := shape_pos (mul_pos hv (sub_pos.mpr hu.2))
  have hh {t : ℝ} (ht : (1/2:ℝ) ≤ t) :
      shape (v*t) ≤ (1/2:ℝ) ^ (-2.04:ℝ) * v ^ (-2.04:ℝ) := by
    rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hv.le]
    apply (min_le_right _ _).trans
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num)
    rw [mul_comm (1/2:ℝ)]
    exact mul_le_mul_of_nonneg_left ht hv.le
  rw [mul_add]
  rcases le_total u (1/2:ℝ) with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [mul_comm _ (shape (v*(1-u)))]
    exact mul_le_mul_of_nonneg_right (hh (by linarith : (1/2:ℝ) ≤ 1-u)) (by positivity)
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [mul_comm v, mul_assoc]
    exact mul_le_mul_of_nonneg_right (hh h) (by positivity)

private lemma shape_large {v : ℝ} (hv : 0 < v) :
    (∫ u in Ioo (0:ℝ) 1, v * shape (v*u) * shape (v*(1-u))) ≤
      (2 * (1/2:ℝ) ^ (-2.04:ℝ) * (∫ x in Ioi (0:ℝ), shape x)) * v ^ (-2.04:ℝ) := by
  have hi : IntegrableOn (fun u => v * shape (v*u)) (Ioo (0:ℝ) 1) := by
    apply Integrable.const_mul
    refine IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      (shape_meas.comp (measurable_const.mul measurable_id)).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    dsimp
    rw [abs_of_nonneg (shape_pos (mul_pos hv hu.1))]
    exact shape_unit (mul_pos hv hu.1)
  have hj : IntegrableOn (fun u => v * shape (v*(1-u))) (Ioo (0:ℝ) 1) := by
    apply Integrable.const_mul
    refine IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      (shape_meas.comp (measurable_const.mul (measurable_const.sub measurable_id))).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    dsimp
    rw [abs_of_nonneg (shape_pos (mul_pos hv (sub_pos.mpr hu.2)))]
    exact shape_unit (mul_pos hv (sub_pos.mpr hu.2))
  calc
    _ ≤ ∫ u in Ioo (0:ℝ) 1, ((1/2:ℝ) ^ (-2.04:ℝ) * v ^ (-2.04:ℝ)) *
        (v * shape (v*u) + v * shape (v*(1-u))) := by
      refine integral_mono_of_nonneg (shape_prod_nn hv)
        ((Integrable.add hi hj).const_mul _) ?_
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun _ hu => shape_large_point hv hu
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hi hj, shape_scaled_rev]
      refine (mul_le_mul_of_nonneg_left (add_le_add (shape_scaled hv) (shape_scaled hv))
        (by positivity : 0 ≤ (1/2:ℝ) ^ (-2.04:ℝ) * v ^ (-2.04:ℝ))).trans_eq ?_
      ring

lemma shape_integral : ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, 0 < v →
    (∫ u in Ioo (0:ℝ) 1, v * shape (v*u) * shape (v*(1-u))) ≤ C * target v := by
  let C := max 1 (2 * (1/2:ℝ) ^ (-2.04:ℝ) * (∫ x in Ioi (0:ℝ), shape x))
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC, fun v hv => ?_⟩
  rw [target, mul_min_of_nonneg _ _ hC.le]
  exact le_min ((shape_small hv).trans (le_mul_of_one_le_left (Real.rpow_nonneg hv.le _)
    (le_max_left _ _))) ((shape_large hv).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hv.le _)))

private lemma shape_prod_norm {v u : ℝ} (hv : 0 < v) (hu : u ∈ Ioo (0:ℝ) 1) :
    ‖v * shape (v*u) * shape (v*(1-u))‖ ≤ v := by
  have ha := mul_pos hv hu.1
  have hb := mul_pos hv (sub_pos.mpr hu.2)
  have hl := mul_nonneg hv.le (shape_pos ha)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hl (shape_pos hb))]
  exact (mul_le_of_le_one_right hl (shape_unit hb)).trans
    (mul_le_of_le_one_right hv.le (shape_unit ha))

lemma factor_bound (w : ℝ → ℝ) (hw : smooth w)
    (hj : ∀ n : ℕ, ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, jet n w t (R * shape (Real.exp t)))
    (n : ℕ) (R : ℝ) (hR : 0 < R) (hn : ∀ t : ℝ, jet n w t (R * shape (Real.exp t)))
    (C : ℝ) (_hC : 0 < C)
    (hshape : ∀ v : ℝ, 0 < v → (∫ u in Ioo (0:ℝ) 1, v * shape (v*u) * shape (v*(1-u))) ≤
      C * target v) (v : ℝ) (hv : 0 < v) :
    |iteratedDeriv n (fun t => ∫ u in Ioo (0:ℝ) 1, factor w u t) (Real.log v)| ≤
      (2^n * 2^n * R^2) * (C * target v) := by
  have hm (t : ℝ) : Measurable (fun u => factor w u t) := by
    have hwm : Measurable w := (hw 0).continuous.measurable
    unfold factor
    fun_prop
  have hb (m : ℕ) : ∃ D : ℝ, 0 < D ∧ ∀ u ∈ Ioo (0:ℝ) 1, ∀ t : ℝ,
      |iteratedDeriv m (factor w u) t| ≤ D * Real.exp t := by
    obtain ⟨T, hT, ht⟩ := hj m
    refine ⟨2^m * 2^m * T^2, by positivity, fun u hu t => ?_⟩
    refine (factor_jet hw ht u t hu m le_rfl).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (le_abs_self _).trans (shape_prod_norm (Real.exp_pos t) hu)
  rw [deriv_under (factor w) (fun u _ => factor_smooth hw u)
    (fun m t => (deriv_meas (factor w) (factor_smooth hw) hm m t).aestronglyMeasurable) hb]
  have ha := ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioo (a := (0:ℝ)) (b := 1))
  have hi : Integrable (fun u => v * shape (v*u) * shape (v*(1-u)))
      (volume.restrict (Ioo (0:ℝ) 1)) := by
    have hmeas := shape_meas
    refine Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) v ?_
    exact ha.mono fun u hu => shape_prod_norm hv hu
  rw [← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le (hi.const_mul (2^n * 2^n * R^2)) ?_) ?_
  · filter_upwards [ha] with u hu
    have h := factor_jet hw hn u (Real.log v) hu n le_rfl
    rw [Real.exp_log hv] at h
    rw [Real.norm_eq_abs]
    exact h
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hshape v hv) (by positivity)

lemma conv_decay (g : ℝ → ℝ → ℝ) (idk : identityK g) (hs : ∀ B : ℝ, 1 ≤ B → smooth (g B))
    (hg : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ B y : ℝ, 1 ≤ B →
      |iteratedDeriv j (g B) y| ≤ C*(1+B)^(j+1)*Real.exp (-0.77*|y|)) :
    ∀ j : ℕ, ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ B v : ℝ, 1 ≤ B → 0 < v →
      |iteratedDeriv j (fun t : ℝ => ∫ x : ℝ, win (g B) x * win (g B) (Real.exp t - x))
        (Real.log v)| ≤ C*(1+B)^d * target v := by
  obtain ⟨hsm, hj⟩ := win_jets g hs hg (inv_mass idk)
  obtain ⟨C, hC, hshape⟩ := shape_integral
  intro j
  obtain ⟨D, d, hD, hd⟩ := hj j
  refine ⟨2^j * 2^j * D^2 * C, d + d, by positivity, ?_⟩
  intro B v hB hv
  have hB' : 0 < 1+B := by linarith
  let w := fun t => win (g B) (Real.exp t)
  have hjet (n : ℕ) : ∃ R : ℝ, 0 < R ∧ ∀ t : ℝ, jet n w t (R * shape (Real.exp t)) := by
    obtain ⟨A, k, hA, ha⟩ := hj n
    exact ⟨A*(1+B)^k, by positivity, fun t => ha B t hB⟩
  simp_rw [convolution_unit]
  refine (factor_bound w (hsm B hB) hjet j (D*(1+B)^d) (by positivity)
    (fun t => hd B t hB) C hC hshape v hv).trans_eq ?_
  rw [pow_add]
  ring

end MovingWindow
end
open MovingWindow

theorem Conjectures.Goldbach.FixedEvenMovingMellinEnvelope : (by
  classical
  exact let h := fun B t : ℝ => Real.exp (-Real.exp (-B) * Real.cosh (2*t))
    let g := fun B y : ℝ =>
      (∫ t : ℝ, h B t * Real.cos (t*y)) / (2*Real.pi)
    let M := fun B : ℝ => ∫ y : ℝ, Real.exp (y/2) * (g B y)^2
    let W : ℝ → ℝ → ℝ := fun B v : ℝ => if 0 < v then
      Real.rpow (2*v) (-1/2) * (g B (Real.log (2*v)))^2 / ((1/2)*M B) else 0
    let F : ℝ → ℝ → ℝ := fun B v : ℝ => ∫ x : ℝ, W B x * W B (v-x)
    let exp := Complex.exp
    let K := fun z : ℂ => ∫ t in Set.Ici (0 : ℝ), exp (-z * Real.cosh t)
    let S := fun (B : ℝ) (s : ℂ) =>
      ∫ v in Set.Ioi (0 : ℝ), (W B v : ℂ) * exp ((s-1) * Real.log v)
    (∀ B : ℝ, 1 ≤ B → ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 1.02 →
      S B s = exp ((1-s) * Real.log 2) *
        K (2 * (Real.exp (-B) : ℂ) * Complex.cos (s-1/2)) / ((2*Real.pi*M B : ℝ) : ℂ)) →
    (∀ B : ℝ, 1 ≤ B → ∀ j : ℕ, ContDiff ℝ j (g B)) →
    (∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ B y : ℝ, 1 ≤ B →
      |iteratedDeriv j (g B) y| ≤ C*(1+B)^(j+1)*Real.exp (-0.77*|y|)) →
    (∃ C : ℝ, 0 < C ∧ ∀ B σ x : ℝ, 1 ≤ B → 0 ≤ σ → σ ≤ 1.02 →
      ‖S B ((σ : ℂ) + Complex.I*x)‖ ≤ C*Real.exp (-0.8*Real.exp (|x|-B))) ∧
    (∀ c A : ℝ, 0 < c → 0 ≤ A → ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, 1 ≤ B →
      let R := fun x : ℝ => Real.rpow (1+|x|) A *
        Real.exp (Real.pi*|x|/2 - c*Real.exp (|x|-B))
      MeasureTheory.Integrable R ∧
      ∀ x : ℝ, (∫ y : ℝ, R y) + R x ≤ C*Real.rpow (1+B) A*Real.exp (Real.pi*B/2)) ∧
    (∀ j : ℕ, ∃ (C : ℝ) (d : ℕ), 0 < C ∧ ∀ B v : ℝ, 1 ≤ B → 0 < v →
      |iteratedDeriv j (fun t : ℝ => F B (Real.exp t)) (Real.log v)| ≤
        C*(1+B)^d * min (Real.rpow v 3.08) (Real.rpow v (-2.04)))) := by
  classical
  intro h g M W F exp K S idk hs hg
  have hk : identityK g := idk
  exact ⟨mell_decay hk, gamma_env, conv_decay g hk hs hg⟩
