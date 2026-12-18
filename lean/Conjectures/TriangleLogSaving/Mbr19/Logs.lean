import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
import Mathlib.NumberTheory.LSeries.WeakPNT
import Mathlib.NumberTheory.Harmonic.Bounds
import Conjectures.TriangleLogSaving.Am112.AmShift
import Conjectures.TriangleLogSaving.Am112.AmEnvelope
namespace MBarLog
open Finset Real MeasureTheory
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

def wing (L u : ℝ) : ℝ := max 0 (Real.exp (-|u-L|) - Real.exp (-L))
def band (x : ℝ) := Icc 1 ⌊x^2⌋₊
def coeff (x : ℝ) (n : ℕ) := Λ n * wing (Real.log x) (Real.log n) / Real.sqrt n
def diag (x : ℝ) : ℝ := ∑ n ∈ band x, coeff x n ^ 2
def wave (a t : ℝ) := Complex.exp (((a*t : ℝ):ℂ) * Complex.I)
def primes (x t : ℝ) : ℂ :=
  ∑ n ∈ band x, (coeff x n : ℂ) * wave (Real.log n) t
def mean (x T : ℝ) := ∫ t in Set.Icc (0:ℝ) T, ‖primes x t‖ ^ 2

theorem wing_cont (L : ℝ) : Continuous (wing L) := by unfold wing; fun_prop

theorem wing_out {L u : ℝ} (hu : u ≤ 0 ∨ 2*L ≤ u) : wing L u = 0 := by
  unfold wing
  apply max_eq_left
  rw [sub_nonpos, Real.exp_le_exp, neg_le_neg_iff]
  rcases hu with h|h
  · exact le_trans (by linarith) (neg_le_abs (u-L))
  · exact le_trans (by linarith) (le_abs_self (u-L))

theorem wing_in {L u : ℝ} (h : 0 ≤ u) (h' : u ≤ 2*L) :
    wing L u = Real.exp (-|u-L|) - Real.exp (-L) := by
  unfold wing
  apply max_eq_right
  rw [sub_nonneg, Real.exp_le_exp, neg_le_neg_iff, abs_le]
  constructor <;> linarith

theorem coeff_nonneg (x : ℝ) (n : ℕ) : 0 ≤ coeff x n :=
  div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (le_max_left _ _))
    (Real.sqrt_nonneg _)

theorem wave_norm (a t : ℝ) : ‖wave a t‖=1 := Complex.norm_exp_ofReal_mul_I _

theorem primes_cont (x : ℝ) : Continuous (primes x) := by unfold primes wave; fun_prop

end
end MBarLog

namespace MBarLog
open MeasureTheory Set AM110Seed
open scoped Interval
noncomputable section

def jet (z : ℂ) (u : ℝ) := Complex.exp (z*(u:ℂ))
def cap (L : ℝ) (z : ℂ) := ∫ u in (0:ℝ)..2*L, jet z u
def shape (L : ℝ) (z : ℂ) := ∫ u in (0:ℝ)..2*L, (wing L u : ℂ)*jet z u

theorem jet_cont (z : ℂ) : Continuous (jet z) := by unfold jet; fun_prop

theorem jet_norm (z : ℂ) (u : ℝ) : ‖jet z u‖ = Real.exp (z.re*u) := by
  simp [jet, Complex.norm_exp, Complex.mul_re]

theorem jet_ftc (a b : ℝ) (z : ℂ) :
    z * (∫ u in a..b, jet z u) = jet z b - jet z a := by
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((continuous_const.mul
    (jet_cont z)).intervalIntegrable a b)
  intro u _
  have h : HasDerivAt (fun v : ℝ => z*(v:ℂ)) z u := by
    simpa using ((hasDerivAt_id' u).ofReal_comp.const_mul z)
  change HasDerivAt (fun v : ℝ => Complex.exp (z * (v:ℂ))) (z * jet z u) u
  rw [mul_comm z (jet z u)]
  exact h.cexp

theorem jet_add (z w : ℂ) (u : ℝ) : jet (z+w) u = jet z u * jet w u := by
  simp [jet,add_mul,Complex.exp_add]

theorem shape_aux {L : ℝ} (hL : 0 ≤ L) (z : ℂ) :
    shape L z + (Real.exp (-L):ℂ) * cap L z =
      (Real.exp (-L):ℂ) * (∫ u in (0:ℝ)..L, jet (z+1) u) +
      (Real.exp L:ℂ) * (∫ u in L..2*L, jet (z-1) u) := by
  let f (u : ℝ) := (wing L u:ℂ) * jet z u + (Real.exp (-L):ℂ)*jet z u
  have c1 : Continuous (fun u => (wing L u:ℂ)*jet z u) :=
    (Complex.continuous_ofReal.comp (wing_cont L)).mul (jet_cont z)
  have c2 : Continuous (fun u => (Real.exp (-L):ℂ)*jet z u) :=
    continuous_const.mul (jet_cont z)
  have hc : Continuous f := c1.add c2
  have hl : L ≤ 2*L := by linarith
  unfold shape cap
  rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add
    (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  change (∫ u in (0:ℝ)..2*L, f u) = _
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 L)
     (hc.intervalIntegrable L (2*L)), ←intervalIntegral.integral_const_mul,
     ←intervalIntegral.integral_const_mul]
  congr 1
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hL] at hu
    unfold f
    dsimp only
    rw [wing_in hu.1 (hu.2.trans hl), abs_of_nonpos (sub_nonpos.mpr hu.2),
      show - -(u-L) = -L+u by ring,Real.exp_add,jet_add]
    push_cast
    simp only [jet, one_mul]
    ring
  · apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hl] at hu
    unfold f
    dsimp only
    rw [wing_in (hL.trans hu.1) hu.2,abs_of_nonneg (sub_nonneg.mpr hu.1),
      show -(u-L) = L + -u by ring,Real.exp_add,sub_eq_add_neg z,jet_add]
    push_cast
    simp only [jet, neg_mul,one_mul]
    ring

theorem shape_id {L : ℝ} (hL : 0 ≤ L) (z : ℂ) :
    (1-z^2)*shape L z =
      2*jet z L - (Real.exp (-L):ℂ)*(1+jet z (2*L)+cap L z) := by
  have ha : (Real.exp (-L):ℂ)*jet (z+1) L = jet z L := by
    rw [Complex.ofReal_exp]
    unfold jet
    rw [←Complex.exp_add]
    push_cast
    congr 1
    ring
  have hb : (Real.exp L:ℂ)*jet (z-1) L = jet z L := by
    rw [Complex.ofReal_exp]
    unfold jet
    rw [←Complex.exp_add]
    congr 1
    ring
  have hc : (Real.exp L:ℂ)*jet (z-1) (2*L) = (Real.exp (-L):ℂ)*jet z (2*L) := by
    rw [Complex.ofReal_exp,Complex.ofReal_exp]
    unfold jet
    rw [←Complex.exp_add,←Complex.exp_add]
    push_cast
    congr 1
    ring
  have h0 (w : ℂ) : jet w 0 = 1 := by simp [jet]
  have h1 := jet_ftc 0 L (z+1)
  have h2 := jet_ftc L (2*L) (z-1)
  have h3 : z*cap L z = jet z (2*L)-1 := by simpa [cap,h0] using jet_ftc 0 (2*L) z
  rw [h0] at h1
  let a : ℂ := Real.exp (-L)
  let b : ℂ := Real.exp L
  linear_combination
    (1-z^2)*shape_aux hL z + (1-z)*a*h1 - (1+z)*b*h2 +
    (1-z)*ha + (1+z)*hb - (1+z)*hc + z*a*h3

theorem cap_norm {L : ℝ} (hL : 0 ≤ L) (z : ℂ) :
    ‖cap L z‖ ≤ 2*L*Real.exp (max 0 z.re*(2*L)) := by
  unfold cap
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=Real.exp (max 0 z.re*(2*L))) ?_).trans_eq ?_
  case refine_2 => rw [sub_zero,abs_of_nonneg (show 0 ≤ 2*L by positivity), mul_comm]
  intro u hu
  rw [uIoc_of_le (by positivity : 0 ≤ 2*L)] at hu
  rw [jet_norm]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul (le_max_right _ _) hu.2 hu.1.le (le_max_left _ _)

end
end MBarLog

namespace MBarLog
open MeasureTheory Set AM110Seed
open scoped Interval FourierTransform
noncomputable section

def cz (t : ℝ) := (t:ℂ)*Complex.I
def ct (L t u : ℝ) := wing L u * Real.cos (t*u)
def st (L t u : ℝ) := wing L u * Real.sin (t*u)

theorem cz_re (s : ℝ) : (cz s).re = 0 := by simp [cz,Complex.mul_re]
theorem cz_im (s : ℝ) : (cz s).im = s := by simp [cz,Complex.mul_im]

theorem ct_ok (L t : ℝ) : Continuous (ct L t) :=
  (wing_cont L).mul (by fun_prop)

theorem st_ok (L t : ℝ) : Continuous (st L t) :=
  (wing_cont L).mul (by fun_prop)

theorem ct_vanish (L t : ℝ) (u : ℝ) (hu : u ≤ 0 ∨ 2*L ≤ u) : ct L t u = 0 := by
  rw [ct,wing_out hu,zero_mul]

theorem st_vanish (L t : ℝ) (u : ℝ) (hu : u ≤ 0 ∨ 2*L ≤ u) : st L t u = 0 := by
  rw [st,wing_out hu,zero_mul]

theorem wing_lap {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ u, u ≤ 0 ∨ 2*L ≤ u → f u = 0) (z : ℂ) :
    lap f z = ∫ u in (0:ℝ)..2*L, (f u : ℂ)*jet z u := by
  rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*L)]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  have hu' : u ≤ 0 ∨ 2*L ≤ u := by simp only [mem_Ioc] at hu; grind
  rw [h _ hu',Complex.ofReal_zero,zero_mul]

theorem pole_lap {f : ℝ → ℝ} {L : ℝ}
    (h : ∀ u, u ≤ 0 ∨ 2*L ≤ u → f u = 0) (w : ℂ) :
    physicalPole f w = lap f (w-1/2) := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  rw [h _ (Or.inl (le_of_not_gt hu)),Complex.ofReal_zero,zero_mul]

theorem mix (L t u : ℝ) :
    (ct L t u:ℂ) + (st L t u:ℂ)*Complex.I = (wing L u:ℂ)*jet (cz t) u := by
  unfold ct st jet cz
  rw [show (t:ℂ)*Complex.I*(u:ℂ) = ((t*u:ℝ):ℂ)*Complex.I by push_cast;ring,
      Complex.exp_mul_I]
  push_cast
  ring

theorem lap_mix {L : ℝ} (hL : 0 ≤ L) (t : ℝ) (z : ℂ) :
    lap (ct L t) z + lap (st L t) z * Complex.I = shape L (z+cz t) := by
  have hc : Continuous (fun u => (ct L t u:ℂ)*jet z u) :=
    (Complex.continuous_ofReal.comp (ct_ok L t)).mul (jet_cont z)
  have hs : Continuous (fun u => (st L t u:ℂ)*jet z u*Complex.I) :=
    ((Complex.continuous_ofReal.comp (st_ok L t)).mul (jet_cont z)).mul continuous_const
  rw [wing_lap hL (ct_vanish L t),wing_lap hL (st_vanish L t),
    ←intervalIntegral.integral_mul_const,←intervalIntegral.integral_add
      (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only
  rw [jet_add]
  linear_combination jet z u * mix L t u

theorem lap_diff {L : ℝ} (hL : 0 ≤ L) (t : ℝ) (z : ℂ) :
    lap (ct L t) z - lap (st L t) z * Complex.I = shape L (z+cz (-t)) := by
  have hc : ct L (-t) = ct L t := by ext; simp [ct]
  have hs : st L (-t) = fun x => -(st L t x) := by ext; simp [st]
  have hl : lap (st L (-t)) z = -lap (st L t) z := by
    simp [lap,hs,integral_neg]
  have hm := lap_mix hL (-t) z
  rw [hc,hl,neg_mul,←sub_eq_add_neg] at hm
  exact hm

def bound (L r : ℝ) := 2*Real.exp (r*L) + Real.exp (-L)*
    (1+Real.exp (r*(2*L))+2*L*Real.exp (max 0 r*(2*L)))

theorem bound_nonneg {L : ℝ} (hL : 0 ≤ L) (r : ℝ) : 0 ≤ bound L r := by
  unfold bound; positivity

theorem shape_num {L : ℝ} (hL : 0 ≤ L) (z : ℂ) :
    ‖1-z^2‖*‖shape L z‖ ≤ bound L z.re := by
  rw [←norm_mul,shape_id hL]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),Complex.norm_ofNat,jet_norm]
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply (norm_add_le _ _).trans
  apply add_le_add _ (cap_norm hL _)
  simpa only [norm_one, jet_norm] using norm_add_le (1:ℂ) (jet z (2*L))

theorem denom_min (z : ℂ) (h : 1/2 ≤ |1-z.re|) (g : 1/2 ≤ |1+z.re|) :
    (1+|z.im|)^2 ≤ 9 * ‖1-z^2‖ := by
  have hm : 1+|z.im| ≤ 3*‖1-z‖ := by
    have a := Complex.abs_re_le_norm (1-z)
    have b := Complex.abs_im_le_norm (1-z)
    simp only [Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      zero_sub,abs_neg] at a b
    linarith
  have hp : 1+|z.im| ≤ 3*‖1+z‖ := by
    have a := Complex.abs_re_le_norm (1+z)
    have b := Complex.abs_im_le_norm (1+z)
    simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
      zero_add] at a b
    linarith
  rw [show (1:ℂ)-z^2=(1-z)*(1+z) by ring, norm_mul, sq]
  exact (mul_le_mul hm hp (by positivity) (by positivity)).trans_eq (by ring)

theorem move (t s : ℝ) :
    1+|t| ≤ (1+|s|)*(1+|(line t + cz s).im|) := by
  have hi : (line t + cz s).im = 2*Real.pi*t+s := by
    simp [line,cz,Complex.mul_im]
  have ht : |t| ≤ |2*Real.pi*t| := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
  rw [hi]
  have ht' : |t| ≤ |2*Real.pi*t+s|+|s| := by
    simpa only [add_sub_cancel_right] using ht.trans (by
      simpa only [add_sub_cancel_right] using abs_sub (2*Real.pi*t+s) s)
  nlinarith [mul_nonneg (abs_nonneg s) (abs_nonneg (2*Real.pi*t+s))]

def ceiling (L s : ℝ) := (1+|s|)^2*9*bound L (3/2)
theorem ceiling_nonneg {L : ℝ} (hL : 0 ≤ L) (s : ℝ) : 0 ≤ ceiling L s := by
  unfold ceiling
  have := bound_nonneg hL (3/2)
  positivity

theorem line_est {L : ℝ} (hL : 0 ≤ L) (s t : ℝ) :
    ‖shape L (line t+cz s)‖ ≤ ceiling L s/(1+|t|)^2 := by
  let z := line t + cz s
  have hz : z.re = 3/2 := by simp [z,line,cz,Complex.mul_re]
  have hn := shape_num hL z
  rw [hz] at hn
  have hd := denom_min z (by rw [hz]; norm_num) (by rw [hz]; norm_num)
  apply (le_div_iff₀ (by positivity : 0 < (1+|t|)^2)).mpr
  change ‖shape L z‖ * _ ≤ _
  calc
    _ ≤ ‖shape L z‖ * ((1+|s|)^2*(1+|z.im|)^2) := by
      rw [←mul_pow]
      gcongr
      exact move t s
    _ ≤ ‖shape L z‖ * ((1+|s|)^2*(9*‖1-z^2‖)) := by gcongr
    _ = (1+|s|)^2*9*(‖1-z^2‖*‖shape L z‖) := by ring
    _ ≤ ceiling L s := mul_le_mul_of_nonneg_left hn (by positivity)

end
end MBarLog

namespace MBarLog
open MeasureTheory Set AM110Seed AnalyticNumberTheory.RiemannZeta
open scoped FourierTransform ArithmeticFunction.vonMangoldt
noncomputable section

theorem half_norm {a b : ℂ} {c : ℝ} (p : ‖a+b‖ ≤ c) (m : ‖a-b‖ ≤ c) :
    ‖a‖ ≤ c ∧ ‖b‖ ≤ c := by
  have h := (norm_add_le (a+b) (a-b)).trans (add_le_add p m)
  have k := (norm_sub_le (a+b) (a-b)).trans (add_le_add p m)
  rw [show a+b+(a-b)=2*a by ring,norm_mul,Complex.norm_ofNat] at h
  rw [show a+b-(a-b)=2*b by ring,norm_mul,Complex.norm_ofNat] at k
  constructor <;> linarith

theorem lines_est {L : ℝ} (hL : 0 ≤ L) (s t : ℝ) :
    ‖linefun (ct L s) t‖ ≤ ceiling L s / (1+|t|)^2 ∧
    ‖linefun (st L s) t‖ ≤ ceiling L s / (1+|t|)^2 := by
  have p := line_est hL s t
  have m := line_est hL (-s) t
  rw [←lap_mix hL] at p
  rw [←lap_diff hL s, show ceiling L (-s) = ceiling L s by simp [ceiling]] at m
  simpa only [linefun,norm_mul,Complex.norm_I,mul_one] using half_norm p m

theorem line_integrable {f : ℝ → ℝ} (hi : Integrable (lineWeight f)) {q : ℝ} (hq : 0 ≤ q)
    (hb : ∀ t, ‖linefun f t‖ ≤ q / (1+|t|)^2) : Integrable (linefun f) := by
  have hc : Continuous (linefun f) := by
    rw [show linefun f = 𝓕⁻ (lineWeight f) from funext (linefun_eq f),
      ← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hi)]
    exact (Real.Lp.fourierTransformInv _).continuous
  apply (AM110Tent.shape_integrable.const_mul q).mono' hc.aestronglyMeasurable
  filter_upwards [] with t
  refine (hb t).trans ?_
  unfold AM110Tent.shape
  rw [div_eq_mul_inv,←Real.rpow_natCast,←Real.rpow_neg (by positivity : 0 ≤ 1+|t|)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by norm_num)) hq

def Formula (Z : ZetaZeroEnumeration) (f : ℝ → ℝ) :=
  Summable (fun n => physicalPole f (Z.zero n)) ∧
  Summable (fun n => physicalPole f (trivialZetaZero n)) ∧
  (∑' n, primeTerm f n) = physicalPole f 1 -
      (∑' n, physicalPole f (Z.zero n)) - ∑' n, physicalPole f (trivialZetaZero n)

theorem formula_base (Z : ZetaZeroEnumeration) {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hc : Continuous f) (h : ∀ u, u ≤ 0 ∨ 2*L ≤ u → f u = 0)
    (s : ℝ) (hb : ∀ t, ‖linefun f t‖ ≤ ceiling L s/(1+|t|)^2) :
    Formula Z f := by
  have hi : Integrable (lineWeight f) := by
    refine AM110Tent.integrable_compact_lap hc (r:=2*L) ?_ _
    intro u hu
    apply h u
    by_cases h0 : u ≤ 0
    · exact Or.inl h0
    · rw [abs_of_pos (not_le.mp h0)] at hu
      exact Or.inr hu
  have hC : Continuous (lineWeight f) := by
    unfold lineWeight
    fun_prop
  exact AM110Tent.compare_L1 Z hC hi (line_integrable hi (ceiling_nonneg hL s) hb)
    (h 0 (Or.inl le_rfl)) (ceiling L s) (ceiling_nonneg hL s) hb

theorem prime_mix (x t : ℝ) (n : ℕ) :
    primeTerm (ct (Real.log x) t) n + primeTerm (st (Real.log x) t) n*Complex.I =
    (coeff x n:ℂ)*wave (Real.log n) t := by
  by_cases hn : n=0
  · simp [hn,primeTerm,coeff]
  have hw : wave (Real.log n) t = jet (cz t) (Real.log n) := by
    unfold wave jet cz
    push_cast
    congr 1
    ring
  rw [primeTerm,primeTerm,ite_eq_right hn,ite_eq_right hn,hw,coeff]
  push_cast
  linear_combination ((Λ n:ℂ)/(Real.sqrt n:ℂ))*mix (Real.log x) t (Real.log n)

theorem prime_support {x : ℝ} (hx : 1 ≤ x) {f : ℝ → ℝ}
    (h : ∀ u, u ≤ 0 ∨ 2*Real.log x ≤ u → f u = 0) :
    (∑' n, primeTerm f n) = ∑ n ∈ band x, primeTerm f n := by
  apply tsum_eq_sum
  intro n hn
  by_cases hz : n=0
  · simp [primeTerm,hz]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hz
  have ht : x^2 < (n : ℝ) := by
    apply Nat.lt_of_floor_lt
    by_contra! h'
    exact hn (Finset.mem_Icc.mpr ⟨hn1,h'⟩)
  have hx' : 0 < x := by linarith
  have hl : 2*Real.log x ≤ Real.log n := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using (Real.log_le_log (by positivity) ht.le)
  simp [primeTerm,h (Real.log n) (Or.inr hl)]

def plot (L t : ℝ) (w : ℂ) := shape L (w-1/2+cz t)

theorem plot_mix {L : ℝ} (hL : 0 ≤ L) (t : ℝ) (w : ℂ) :
    physicalPole (ct L t) w + physicalPole (st L t) w * Complex.I =
    plot L t w := by
  rw [pole_lap (ct_vanish L t),pole_lap (st_vanish L t),lap_mix hL]
  rfl

theorem plot_sum {L : ℝ} (hL : 0 ≤ L) (t : ℝ) (W : ℕ → ℂ)
    (hc : Summable (fun n => physicalPole (ct L t) (W n)))
    (hs : Summable (fun n => physicalPole (st L t) (W n))) :
    Summable (fun n => plot L t (W n)) ∧
    (∑' n, plot L t (W n)) = (∑' n, physicalPole (ct L t) (W n)) +
      (∑' n, physicalPole (st L t) (W n))*Complex.I := by
  simp_rw [← plot_mix hL]
  simpa only [tsum_mul_right] using
    And.intro (hc.add (hs.mul_right Complex.I)) (hc.tsum_add (hs.mul_right Complex.I))

theorem formula (Z : ZetaZeroEnumeration) {x : ℝ} (hx : 1 ≤ x) (t : ℝ) :
    let L := Real.log x
    Summable (fun n => plot L t (Z.zero n)) ∧
    Summable (fun n => plot L t (trivialZetaZero n)) ∧
    primes x t = plot L t 1 - (∑' n, plot L t (Z.zero n))
      - ∑' n, plot L t (trivialZetaZero n) := by
  let L := Real.log x
  have hL := Real.log_nonneg hx
  obtain ⟨zc,tc,hc⟩ := formula_base Z hL (ct_ok L t) (ct_vanish L t) t
    (fun s => (lines_est hL t s).1)
  obtain ⟨zs,ts,hs⟩ := formula_base Z hL (st_ok L t) (st_vanish L t) t
    (fun s => (lines_est hL t s).2)
  have hp : primes x t =
      (∑' n, primeTerm (ct L t) n) + (∑' n, primeTerm (st L t) n)*Complex.I := by
    rw [prime_support hx (ct_vanish L t),prime_support hx (st_vanish L t),
      Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun n _ => (prime_mix x t n).symm)
  obtain ⟨az,ez⟩ := plot_sum hL t Z.zero zc zs
  obtain ⟨atv,etv⟩ := plot_sum hL t trivialZetaZero tc ts
  refine ⟨az,atv,?_⟩
  rw [hp,hc,hs,ez,etv,←plot_mix hL]
  ring

end
end MBarLog

namespace MBarLog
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
end MBarLog

namespace MBarLog
open MeasureTheory Set AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
noncomputable section

def J2 : ℝ := ∑' n : ℕ, 1/((n:ℝ)+1)^2

theorem J2_nonneg : 0 ≤ J2 := tsum_nonneg (fun _ => by positivity)

theorem scalar_aux {x : ℝ} (hx : 1 ≤ x) :
    tiny (Real.log x) ≤ 6 ∧ tiny (Real.log x) * Real.log (x+3) ≤ 36 ∧
      Real.log (x+3) ≤ 6*Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hl := (root_power hx).2
  have hh : Real.log (x+3) ≤ 6*Real.sqrt x := by
    have h := Real.log_le_log (by positivity : 0 < x+3)
      (by linarith : x+3 ≤ 4*x)
    rw [Real.log_mul (by norm_num) hx0.ne'] at h
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  rw [tiny,Real.exp_neg,Real.exp_log hx0,←div_eq_mul_inv]
  refine ⟨(div_le_iff₀ hx0).mpr ?_,?_,hh⟩
  · nlinarith [Real.sq_sqrt hx0.le]
  · rw [div_mul_eq_mul_div,div_le_iff₀ hx0]
    have h := mul_le_mul (show 2+2*Real.log x ≤ 6*Real.sqrt x by linarith) hh
      (Real.log_nonneg (by linarith : 1 ≤ x+3)) (by positivity)
    nlinarith [Real.sq_sqrt hx0.le]

theorem zsum_le {f : ℕ → ℂ} {g : ℕ → ℝ} (hg : Summable g) (h : ∀ n, ‖f n‖ ≤ g n) :
    ‖∑' n, f n‖ ≤ ∑' n, g n := by
  have hn := Summable.of_nonneg_of_le (fun i => norm_nonneg (f i)) h hg
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum h hg)

theorem trivial_bound {x : ℝ} (hx : 1 ≤ x) (s : ℝ) :
    ‖∑' n, plot (Real.log x) (-s) (trivialZetaZero n)‖ ≤ 12*J2 := by
  have hg : Summable (fun n : ℕ => 1/((n:ℝ)+1)^2) := by
    simpa only [Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1<(2:ℕ))))
  refine (zsum_le (hg.mul_left (2*tiny (Real.log x)))
    (trivial_size (Real.log_nonneg hx) s)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_right (by linarith [(scalar_aux hx).1]) J2_nonneg

def cut (Z : ZetaZeroEnumeration) (L T s : ℝ) :=
  ∑ n ∈ posNum Z T, core L s (Z.zero n).im

def exterior (Z : ZetaZeroEnumeration) (T s : ℝ) (n : ℕ) :=
  if 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T then (0:ℝ)
  else 4/(4+((Z.zero n).im-s)^2)

def lor (Z : ZetaZeroEnumeration) (s : ℝ) (n : ℕ) := 1/(4+((Z.zero n).im-s)^2)

theorem trim (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis)
    {L : ℝ} (hl : 0 ≤ L) (T s : ℝ) (hs : Summable (lor Z s))
    (hz : Summable (fun n => plot L (-s) (Z.zero n))) :
    ‖(∑' n, plot L (-s) (Z.zero n)) - cut Z L T s‖ ≤
      4*tiny L * (∑' n, lor Z s n) + 2 * (∑' n, exterior Z T s n) := by
  classical
  let keep (n : ℕ) := if n ∈ posNum Z T then core L s (Z.zero n).im else 0
  have hk (n) (hn : n ∉ posNum Z T) : keep n = 0 := by simp [keep,hn]
  have hk' : Summable keep := summable_of_ne_finset_zero hk
  have he : Summable (exterior Z T s) := by
    refine Summable.of_nonneg_of_le ?_ ?_ (hs.mul_left 4)
    · intro n; unfold exterior; split <;> positivity
    · intro n
      unfold exterior lor
      split
      · positivity
      · rw [←mul_div_assoc,mul_one]
  have hcut : cut Z L T s = ∑' n, keep n := by
    rw [tsum_eq_sum hk]
    exact Finset.sum_congr rfl (fun n hn => by simp [keep,hn])
  rw [hcut,←hz.tsum_sub hk',←tsum_mul_left,←tsum_mul_left,
     ← (hs.mul_left (4*tiny L)).tsum_add (he.mul_left 2)]
  apply zsum_le ((hs.mul_left _).add (he.mul_left _))
  intro n
  have h := critical_bound hl s (Z.zero n).im
  rw [critPt_eta (root_re rh (Z.mem_strip n))] at h
  have hv : ‖core L s (Z.zero n).im - keep n‖ ≤ 2*exterior Z T s n := by
    unfold keep exterior
    simp only [mem_posNum_iff]
    split_ifs
    · simp
    · simpa only [sub_zero] using core_bound L s (Z.zero n).im
  exact (norm_sub_le_norm_sub_add_norm_sub _ (core L s (Z.zero n).im) _).trans
    (add_le_add h hv)

def capAt (T s : ℝ) := 1/(1+|s|) + 1/(1+|s-T|)

theorem capAt_nn (T s : ℝ) : 0 ≤ capAt T s := by unfold capAt; positivity

theorem inner_estimate (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ T x : ℝ, 3 ≤ T → T ≤ x → ∀ s ∈ Icc (0:ℝ) T,
    ‖primes x (-s) + cut Z (Real.log x) T s‖ ≤
      K*(1+Real.sqrt x*capAt T s) := by
  obtain ⟨C,hC,hZ⟩ := zero_cauchy_sum_le Z rh
  obtain ⟨D,hD,hO⟩ := out_cauchy_pointwise Z rh
  have hj := J2_nonneg
  refine ⟨90+144*C+12*D+12*J2,by positivity,?_⟩
  intro T x hT htx s hs
  have h3 : 2 ≤ T := by linarith
  have hx : 1 ≤ x := by linarith
  have ht0 : 1 ≤ Real.sqrt T := by
    simpa using Real.sqrt_le_sqrt (show (1:ℝ) ≤ T by linarith)
  have hs0 := hs.1
  have hst := hs.2
  have hlog := scalar_aux hx
  have hlog2 := Real.log_le_log (by linarith : (0:ℝ) < T+3) (add_le_add_left htx 3)
  have hnon := capAt_nn T s
  have hcap : capAt T s = 1/(1+s) + 1/(1+(T-s)) := by
    unfold capAt
    rw [abs_of_nonneg hs0,abs_of_nonpos (sub_nonpos.mpr hst),neg_sub]
  obtain ⟨hz,_,hf⟩ := formula Z hx (-s)
  obtain ⟨hl,hl'⟩ := hZ s
  have hrest := trim Z rh (Real.log_nonneg hx) T s hl hz
  have hinner : 4*tiny (Real.log x)*(∑' n, lor Z s n) ≤ 144*C := by
    have hZ' : (∑' n, lor Z s n) ≤ C*Real.log (x+3) := by
      apply hl'.trans
      rw [abs_of_nonneg hs0]
      gcongr
      linarith
    have hn := tiny_nn (Real.log_nonneg hx)
    apply (mul_le_mul_of_nonneg_left hZ' (show 0 ≤ 4*tiny (Real.log x) by positivity)).trans
    nlinarith [mul_le_mul_of_nonneg_right hlog.2.1 hC.le]
  have houter : 2*(∑' n, exterior Z T s n) ≤ 2*D*(6*Real.sqrt x*capAt T s+1) := by
    apply (mul_le_mul_of_nonneg_left (hO T h3 s hs) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
    apply mul_le_mul_of_nonneg_left _ hD.le
    apply add_le_add _ ((div_le_one (by linarith : 0 < Real.sqrt T)).mpr ht0)
    rw [show Real.log (T+3)/(1+s)+Real.log (T+3)/(1+(T-s)) = Real.log (T+3)*capAt T s
      by rw [hcap];ring]
    exact mul_le_mul_of_nonneg_right (hlog2.trans hlog.2.2) hnon
  have hp : ‖plot (Real.log x) (-s) 1‖ ≤ 90*Real.sqrt x * capAt T s := by
    apply (pole_size hx s).trans
    rw [capAt,mul_add,←mul_div_assoc,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  rw [hf,show ∀ a b c d : ℂ, a-b-c+d = a-(b-d)-c from fun a b c d => by ring]
  apply (norm_sub_le _ _).trans
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add hp (hrest.trans
    (add_le_add hinner houter)))) (trivial_bound hx s)).trans
  have hn : 0 ≤ Real.sqrt x * capAt T s := by positivity
  nlinarith [mul_nonneg hC.le hn,mul_nonneg hj hn]

end
end MBarLog

namespace MBarLog
open MeasureTheory Set AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open scoped ComplexConjugate
noncomputable section

theorem sq_expand {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ‖∑ n ∈ S, f n‖^2 = ∑ m ∈ S, ∑ n ∈ S, (f m * conj (f n)).re := by
  calc
    _ = ((∑ n ∈ S, f n)*conj (∑ n ∈ S, f n)).re := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
    _ = _ := by rw [map_sum,Finset.sum_mul_sum]; simp_rw [Complex.re_sum]

theorem wave_cross (a b s : ℝ) :
    wave a s * conj (wave b s) = wave (a-b) s := by
  unfold wave
  rw [←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,←Complex.exp_add]
  congr 1; push_cast; ring

theorem scaled_cross (r t a b s : ℝ) :
    ((r:ℂ)*wave a s*conj ((t:ℂ)*wave b s)).re = r*t*Real.cos ((a-b)*s) := by
  rw [map_mul,Complex.conj_ofReal,show (r:ℂ)*wave a s*((t:ℂ)*conj (wave b s)) =
    ((r*t:ℝ):ℂ)*(wave a s*conj (wave b s)) by push_cast;ring,
    wave_cross, Complex.re_ofReal_mul, wave, Complex.exp_ofReal_mul_I_re]

def pulse (y s : ℝ) := 2/(1+(y-s)^2)
def chord (L y z : ℝ) := 4/(4+(y-z)^2)*Real.cos ((y-z)*L)

theorem core_cross (L y z s : ℝ) :
    (core L s y * conj (core L s z)).re =
      Real.cos ((y-z)*L)*(pulse y s*pulse z s) := by
  have hc (t : ℝ) : core L s t = (pulse t s:ℂ)*wave (t-s) L := by
    unfold core pulse wave jet cz
    push_cast
    congr 2
    ring
  rw [hc,hc,scaled_cross,sub_sub_sub_cancel_right,mul_comm]

theorem pulse_prod_int (y z : ℝ) : Integrable (fun s => pulse y s*pulse z s) := by
  apply ((integrable_cauchy_shift y).const_mul 16).mono'
    (by unfold pulse; fun_prop)
  filter_upwards [] with s
  unfold pulse
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤
    2/(1+(y-s)^2)*(2/(1+(z-s)^2))),show (y-s)^2 = (s-y)^2 by ring]
  field_simp
  nlinarith [sq_nonneg (s-y),sq_nonneg (z-s),
    mul_nonneg (sq_nonneg (z-s)) (sq_nonneg (s-y))]

theorem pulse_prod (y z : ℝ) :
    (∫ s : ℝ, pulse y s*pulse z s) = 2*Real.pi*(4/(4+(y-z)^2)) := by
  let f (s : ℝ) := (4/(4+(s-2*y)^2))*(4/(4+(s-2*z)^2))
  have he : (fun s : ℝ => pulse y s*pulse z s) = fun s => 4*f (2*s) := by
    ext s
    unfold pulse f
    field_simp
    ring
  rw [he,integral_const_mul,Measure.integral_comp_mul_left f 2,smul_eq_mul]
  unfold f
  rw [integral_cauchy_prod,abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  field_simp
  ring

theorem core_cross_int (L y z : ℝ) : Integrable
    (fun s : ℝ => (core L s y * conj (core L s z)).re) := by
  simp_rw [core_cross]
  exact (pulse_prod_int y z).const_mul _

theorem core_cross_integral (L y z : ℝ) :
    (∫ s : ℝ, (core L s y * conj (core L s z)).re) = 2*Real.pi*chord L y z := by
  simp_rw [core_cross]
  rw [integral_const_mul,pulse_prod,chord]
  ring

theorem cut_cont (Z : ZetaZeroEnumeration) (L T : ℝ) :
    Continuous (fun s => cut Z L T s) := by
  unfold cut core jet cz
  fun_prop (disch := intro; positivity)

theorem cut_sq_int (Z : ZetaZeroEnumeration) (L T : ℝ) :
    Integrable (fun s => ‖cut Z L T s‖^2) := by
  simp_rw [cut,sq_expand]
  exact integrable_finsetSum _ (fun _ _ => integrable_finsetSum _ (fun _ _ => core_cross_int _ _ _))

def pair (Γ : Finset ℝ) (x : ℝ) :=
  ∑ y ∈ Γ, ∑ z ∈ Γ, (ord y:ℝ)*ord z*(4/(4+(y-z)^2))*Real.cos ((y-z)*Real.log x)

theorem cut_integral (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis)
    {T : ℝ} {Γ : Finset ℝ} (hΓ : ∀ y, y ∈ Γ ↔ y ∈ Ioc 0 T ∧ 0 < ord y) (x : ℝ) :
    (∫ s : ℝ, ‖cut Z (Real.log x) T s‖^2) = 2*Real.pi*pair Γ x := by
  simp_rw [cut,sq_expand]
  have e2 (y : ℝ) : (∫ s : ℝ, ∑ n ∈ posNum Z T,
      (core (Real.log x) s y * conj (core (Real.log x) s (Z.zero n).im)).re) =
      ∑ z ∈ Γ, ord z • (2*Real.pi*chord (Real.log x) y z) := by
    rw [integral_finsetSum _ (fun n _ => core_cross_int _ _ _)]
    simp_rw [core_cross_integral]
    exact posNum_sum_eq_full Z rh hΓ (fun z => 2*Real.pi*chord (Real.log x) y z)
  rw [integral_finsetSum _ (fun _ _ => integrable_finsetSum _ (fun _ _ => core_cross_int _ _ _))]
  simp_rw [e2]
  rw [posNum_sum_eq_full Z rh hΓ
    (fun y => ∑ z ∈ Γ, ord z • (2*Real.pi*chord (Real.log x) y z)),pair,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.smul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  simp only [nsmul_eq_mul,chord]
  ring

end
end MBarLog

namespace MBarLog
open MeasureTheory Set AM110Seed AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open scoped ComplexConjugate
noncomputable section

def gate (T s : ℝ) := (Icc (0:ℝ) T).indicator (fun _ => (1:ℝ)) s

def localPrime (x T s : ℝ) := (Icc (0:ℝ) T).indicator (fun r => primes x (-r)) s

def tailMass (a s : ℝ) := 1/(4+(s-a)^2)

def tax (x T s : ℝ) := gate T s + 4*x*(tailMass 0 s+tailMass T s)

theorem gate_nn (T s : ℝ) : 0 ≤ gate T s := by
  unfold gate; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem tail_nn (a s : ℝ) : 0 ≤ tailMass a s := by unfold tailMass; positivity

theorem tail_l2 (a s : ℝ) : (1/(1+|s-a|))^2 ≤ 4*tailMass a s := by
  unfold tailMass
  rw [div_pow, one_pow,←mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (by positivity : 0 < (1+|s-a|)^2) (by positivity : 0 < 4+(s-a)^2)).mpr
  nlinarith [abs_nonneg (s-a), sq_abs (s-a)]

theorem tax_bound {x : ℝ} (hx : 0 ≤ x) (T s : ℝ) :
    (gate T s+Real.sqrt x*capAt T s)^2 ≤ 3*tax x T s := by
  have hg : gate T s ^2 = gate T s := by
    unfold gate; by_cases h : s ∈ Icc (0:ℝ) T <;> simp [h]
  have h3 (a b c : ℝ) : (a+(b+c))^2 ≤ 3*(a^2+(b^2+c^2)) := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (a-c),sq_nonneg (b-c)]
  rw [capAt,mul_add,tax]
  apply (h3 _ _ _).trans
  rw [hg,mul_pow,mul_pow,Real.sq_sqrt hx,←mul_add,mul_comm 4 x,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 3)
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_left _ hx
  rw [mul_add]
  exact add_le_add (by simpa using tail_l2 0 s) (tail_l2 T s)

theorem gate_int (T : ℝ) : Integrable (gate T) := by
  exact (continuous_const.integrableOn_Icc (a:=(0:ℝ)) (b:=T)).integrable_indicator
    measurableSet_Icc

theorem tax_int (x T : ℝ) : Integrable (tax x T) :=
  (gate_int T).add (((integrable_cauchy_shift 0).add (integrable_cauchy_shift T)).const_mul _)

theorem tax_integral {T x : ℝ} (ht : 0 ≤ T) (hx : T ≤ x) :
    (∫ s, tax x T s) ≤ (1+4*Real.pi)*x := by
  have hi : ∀ a : ℝ, Integrable (tailMass a) := fun a => integrable_cauchy_shift a
  have hg : (∫ s, gate T s) = T := by
    exact (integral_indicator measurableSet_Icc).trans (by
      simp [Real.volume_real_Icc_of_le ht])
  unfold tax
  have hh : Integrable (fun s => 4*x*(tailMass 0 s+tailMass T s)) := ((hi 0).add (hi T)).const_mul _
  rw [integral_add (gate_int T) hh,hg,
    integral_const_mul,integral_add (hi 0) (hi T)]
  unfold tailMass
  rw [integral_four_add_sq, integral_four_add_sq]
  linarith

theorem prime_symm (x s : ℝ) : primes x (-s) = conj (primes x s) := by
  unfold primes
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [map_mul,Complex.conj_ofReal,wave,wave,←Complex.exp_conj,
    map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast;congr 2;ring

theorem local_eq (x T : ℝ) :
    (fun s => ‖localPrime x T s‖^2) =
    (Icc (0:ℝ) T).indicator (fun s => ‖primes x s‖^2) := by
  ext s
  by_cases h : s ∈ Icc (0:ℝ) T <;> simp [localPrime,h,prime_symm]

theorem local_int (x T : ℝ) : Integrable (fun s => ‖localPrime x T s‖^2) := by
  rw [local_eq]
  exact ((primes_cont x).norm.pow 2).integrableOn_Icc.integrable_indicator measurableSet_Icc

theorem local_integral (x T : ℝ) : (∫ s, ‖localPrime x T s‖^2) = mean x T := by
  rw [local_eq, integral_indicator measurableSet_Icc, mean]

theorem outer_estimate (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ T x : ℝ, 3 ≤ T → T ≤ x → ∀ s ∉ Icc (0:ℝ) T,
    ‖cut Z (Real.log x) T s‖ ≤ K*(Real.sqrt x*capAt T s) := by
  obtain ⟨C,hC,ho⟩ := in_cauchy_outside_pointwise Z rh
  refine ⟨12*C,by positivity,?_⟩
  intro T x ht hx s hs
  have hx1 : 1 ≤ x := by linarith
  have hl : Real.log (T+3) ≤ 6*Real.sqrt x :=
    (Real.log_le_log (by linarith : 0 < T+3) (by linarith : T+3 ≤ x+3)).trans (scalar_aux hx1).2.2
  have hT : 2 ≤ T := by linarith
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun n _ => core_bound (Real.log x) s (Z.zero n).im)).trans
  rw [←Finset.mul_sum]
  rcases (not_and_or.mp (show ¬ (0 ≤ s ∧ s ≤ T) from hs)) with h|h
  · have hneg := lt_of_not_ge h
    apply (mul_le_mul_of_nonneg_left ((ho T hT).1 s hneg) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [capAt,abs_of_neg hneg]
    calc
      _ ≤ 2*(C*(6*Real.sqrt x)/(1+ -s)) := by
        have : 0 < -s := neg_pos.mpr hneg
        gcongr
      _ = 12*C*(Real.sqrt x*(1/(1+ -s))) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · have hpos := lt_of_not_ge h
    apply (mul_le_mul_of_nonneg_left ((ho T hT).2 s hpos) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [capAt,abs_of_pos (sub_pos.mpr hpos)]
    calc
      _ ≤ 2*(C*(6*Real.sqrt x)/(1+(s-T))) := by
        have : 0 < s-T := sub_pos.mpr hpos
        gcongr
      _ = 12*C*(Real.sqrt x*(1/(1+(s-T)))) := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (by positivity)

theorem all_estimate (Z : ZetaZeroEnumeration) (rh : RiemannHypothesis) :
    ∃ K : ℝ, 0 < K ∧ ∀ T x : ℝ, 3 ≤ T → T ≤ x → ∀ s : ℝ,
    ‖localPrime x T s + cut Z (Real.log x) T s‖^2 ≤ K * tax x T s := by
  obtain ⟨C,hC,hc⟩ := inner_estimate Z rh
  obtain ⟨D,hD,hd⟩ := outer_estimate Z rh
  refine ⟨3*(C+D)^2,by positivity,?_⟩
  intro T x ht hx s
  have hx0 : 0 ≤ x := by linarith
  have hn := capAt_nn T s
  have hg := gate_nn T s
  have h : ‖localPrime x T s + cut Z (Real.log x) T s‖ ≤
      (C+D)*(gate T s+Real.sqrt x*capAt T s) := by
    by_cases hs : s ∈ Icc (0:ℝ) T
    · simp only [localPrime,gate,indicator_of_mem hs]
      exact (hc T x ht hx s hs).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hD.le) (by positivity))
    · simp only [localPrime,gate,indicator_of_notMem hs,zero_add]
      exact (hd T x ht hx s hs).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC.le) (by positivity))
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  rw [mul_pow,mul_comm 3,mul_assoc]
  exact mul_le_mul_of_nonneg_left (tax_bound hx0 T s) (by positivity)

end
end MBarLog

namespace MBarLog
open MeasureTheory Set AM110Seed AnalyticNumberTheory.RiemannZeta
noncomputable section

theorem energy_step (a b : ℂ) {r : ℝ} (hr : 0 < r) :
    |‖b‖^2-‖a‖^2| ≤ r*‖a‖^2+(1+1/r)*‖a+b‖^2 := by
  have hd : |‖b‖-‖a‖| ≤ ‖a+b‖ := by
    simpa [sub_neg_eq_add,add_comm] using abs_norm_sub_norm_le b (-a)
  have hb : ‖b‖ ≤ ‖a‖+‖a+b‖ := by linarith [(abs_le.mp hd).2]
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖b‖+‖a‖),mul_comm (‖b‖+‖a‖)]
  calc
    _ ≤ ‖a+b‖ * (‖a+b‖ + 2*‖a‖) := mul_le_mul hd (by linarith) (by positivity) (by positivity)
    _ ≤ _ := by
      field_simp
      nlinarith [sq_nonneg (r*‖a‖-‖a+b‖)]

theorem energy_int {a b : ℝ → ℂ} {k : ℝ → ℝ}
    (ha : Integrable (fun s => ‖a s‖^2)) (hb : Integrable (fun s => ‖b s‖^2))
    (hk : Integrable k) {r : ℝ} (hr : 0 < r) (h : ∀ s, ‖a s+b s‖^2 ≤ k s) :
    |(∫ s, ‖b s‖^2)-(∫ s, ‖a s‖^2)| ≤
      r*(∫ s, ‖a s‖^2)+(1+1/r)*(∫ s, k s) := by
  rw [←integral_sub hb ha,←Real.norm_eq_abs,←integral_const_mul,←integral_const_mul,
    ←integral_add (ha.const_mul r) (hk.const_mul (1+1/r))]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (hb.sub ha).norm ((ha.const_mul _).add (hk.const_mul _))
  intro s
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [Real.norm_eq_abs]
  exact (energy_step _ _ hr).trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (h s) (by positivity)))

theorem bridge (rh : RiemannHypothesis) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 3 ≤ T →
    ∃ Γ : Finset ℝ, (∀ y, y ∈ Γ ↔ y ∈ Ioc 0 T ∧ 0 < ord y) ∧
    ∀ x : ℝ, T ≤ x →
      |2*Real.pi*pair Γ x-mean x T| ≤ r*mean x T+C*x := by
  obtain ⟨Z,_⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨K,hK,hk⟩ := all_estimate Z rh
  refine ⟨(1+1/r)*K*(1+4*Real.pi),by positivity,?_⟩
  intro T ht
  refine ⟨positiveOrdinates rh T, positiveOrdinates_spec rh T,?_⟩
  intro x hx
  have hh := energy_int (a:=localPrime x T) (b:=cut Z (Real.log x) T)
    (local_int x T) (cut_sq_int Z (Real.log x) T) ((tax_int x T).const_mul K)
    hr (hk T x ht hx)
  rw [local_integral,cut_integral Z rh (positiveOrdinates_spec rh T),
    integral_const_mul] at hh
  apply hh.trans
  apply add_le_add (le_refl _)
  calc
    _ ≤ (1+1/r)*(K*((1+4*Real.pi)*x)) := by
      gcongr
      exact tax_integral (by linarith) hx
    _ = _ := by ring

end
end MBarLog

namespace MBarLog
open MeasureTheory Finset Real Chebyshev Filter
open scoped ArithmeticFunction.vonMangoldt Topology
noncomputable section

def mass (x : ℝ) := ∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n)^2

theorem mass_nonneg (x : ℝ) : 0 ≤ mass x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_mono : Monotone mass := by
  intro x y h
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono h))
    (fun _ _ _ => sq_nonneg _)

theorem mass_upper (x : ℝ) : mass x ≤ log x * psi x := by
  rw [psi_eq_sum_Icc]
  have he : (∑ n ∈ Icc 0 ⌊x⌋₊, Λ n) = (∑ n ∈ Icc 1 ⌊x⌋₊, Λ n) := by
    rw [←add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
    simp
    apply sum_congr _ (fun _ _ => rfl)
    ext n; simp; omega
  rw [he,Finset.mul_sum]
  apply sum_le_sum
  intro n hn
  obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn1
  have hx : 0 ≤ x := by
    by_contra! h
    rw [Nat.floor_of_nonpos h.le] at hn2; omega
  rw [sq]
  exact mul_le_mul_of_nonneg_right (ArithmeticFunction.vonMangoldt_le_log.trans
    (Real.log_le_log hn' ((Nat.le_floor_iff hx).mp hn2))) ArithmeticFunction.vonMangoldt_nonneg

theorem mass_crude {x : ℝ} (hx : 1 ≤ x) :
    mass x ≤ 8*x*log x := by
  apply (mass_upper x).trans
  have hx0 : 0 ≤ x := by linarith
  have h : psi x ≤ 8*x := by
    exact (psi_le_const_mul_self hx0).trans (mul_le_mul_of_nonneg_right
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]) hx0)
  rw [mul_comm (8*x)]
  exact mul_le_mul_of_nonneg_left h (log_nonneg hx)

theorem mass_lower (x : ℝ) :
    2*theta x*log x - (⌊x⌋₊.primeCounting:ℝ)*log x^2 ≤ mass x := by
  have hs : ⌊x⌋₊.primesLE ⊆ Icc 1 ⌊x⌋₊ := by
    intro p hp
    obtain ⟨h,h'⟩ := Nat.mem_primesLE.mp hp
    exact mem_Icc.mpr ⟨h'.one_lt.le,h⟩
  calc
    _ = ∑ p ∈ ⌊x⌋₊.primesLE, (2*log p*log x-log x^2) := by
      rw [theta_eq_sum_primesLE, sum_sub_distrib,sum_const,nsmul_eq_mul,
        Nat.primesLE_card_eq_primeCounting,←sum_mul,←mul_sum]
    _ ≤ ∑ p ∈ ⌊x⌋₊.primesLE, (Λ p)^2 := by
      apply sum_le_sum
      intro p hp
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2]
      nlinarith [sq_nonneg (log p-log x)]
    _ ≤ mass x := sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)

theorem mass_limit : Tendsto (fun x => mass x/(x*log x)) atTop (𝓝 1) := by
  have hpc : Tendsto (fun x : ℝ => (⌊x⌋₊.primeCounting:ℝ)*log x/x) atTop (𝓝 1) := by
    have hh := tendsto_theta_div_atTop.add
      isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero
    rw [add_zero] at hh
    exact hh.congr (fun x => by simp only [id_eq]; ring)
  have low := (tendsto_theta_div_atTop.const_mul 2).sub hpc
  norm_num at low
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_psi_div_atTop
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have h1 : 0 < x := by linarith
    have h2 := Real.log_pos hx
    apply (le_div_iff₀ (by positivity : 0 < x*log x)).mpr
    apply le_trans _ (mass_lower x)
    exact le_of_eq (by field_simp)
  · filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
    have h1 : 0 < x := by linarith
    have h2 := Real.log_pos hx
    apply (div_le_iff₀ (by positivity : 0 < x*log x)).mpr
    exact (mass_upper x).trans_eq (by field_simp)

theorem mass_scaled {u : ℝ} (hu : 0 < u) :
    Tendsto (fun x => mass (x*u)/(x*log x)) atTop (𝓝 u) := by
  have h1 := mass_limit.comp (tendsto_id.atTop_mul_const hu)
  have hh := ((tendsto_log_atTop.const_div_atTop (log u)).const_add 1)
  have hm := (h1.mul hh).mul_const u
  rw [add_zero,one_mul,one_mul] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ), (tendsto_id.atTop_mul_const hu).eventually
      (eventually_gt_atTop 1)] with x hx hxu
  change 1 < x*u at hxu
  have hx0 : 0 < x := by linarith
  have hx1 := Real.log_pos hx
  have hx2 := Real.log_pos hxu
  change mass (x*u)/(x*u*log (x*u))*(1+log u/log x)*u = _
  field_simp
  rw [Real.log_mul hx0.ne' hu.ne']

end
end MBarLog

namespace MBarLog
open MeasureTheory Finset Real Filter
open scoped ArithmeticFunction.vonMangoldt Topology
noncomputable section

def shell (x : ℝ) (n : ℕ) (u : ℝ) :=
  (Set.Iic (x/n)).indicator (fun v : ℝ => 3*v^2*(Λ n)^2) u -
  (Set.Ici ((n:ℝ)/x)).indicator (fun _ => (Λ n)^2) u

def layers (x u : ℝ) := ∑ n ∈ band x, shell x n u

def radial (x : ℝ) (n : ℕ) := (min 1 (x/n))^3 - max (1-(n:ℝ)/x) 0

def heavy (x : ℝ) := ∑ n ∈ band x, radial x n * (Λ n)^2/x

theorem shell_int (x : ℝ) (n : ℕ) :
    IntegrableOn (shell x n) (Set.Ioc 0 1) := by
  have h1 : Continuous (fun v : ℝ => 3*v^2*(Λ n)^2) := by fun_prop
  have h2 : Continuous (fun _ : ℝ => (Λ n)^2) := continuous_const
  exact (h1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self |>.indicator
    measurableSet_Iic).sub (h2.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self |>.indicator
    measurableSet_Ici)

theorem shell_integral {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    (∫ u in Set.Ioc (0:ℝ) 1, shell x n u) = radial x n * (Λ n)^2 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn2 : 0 < (n:ℝ)/x := by positivity
  have h1 : Continuous (fun v : ℝ => 3*v^2*(Λ n)^2) := by fun_prop
  have h2 : Continuous (fun _ : ℝ => (Λ n)^2) := continuous_const
  have hs : Set.Ioc (0:ℝ) 1 ∩ Set.Ici ((n:ℝ)/x) = Set.Icc ((n:ℝ)/x) 1 := by
    ext u; simp only [Set.mem_inter_iff,Set.mem_Ioc,Set.mem_Ici,Set.mem_Icc]; grind
  have htop : 0 ≤ min 1 (x/(n:ℝ)) := by positivity
  unfold shell
  rw [integral_sub
    ((h1.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Iic)
    ((h2.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Ici),
    setIntegral_indicator measurableSet_Iic, setIntegral_indicator measurableSet_Ici,
    Set.Ioc_inter_Iic, hs,
    ←intervalIntegral.integral_of_le htop, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, integral_pow, setIntegral_const,
    Real.volume_real_Icc,smul_eq_mul]
  unfold radial
  norm_num
  ring

theorem layers_int (x : ℝ) : IntegrableOn (layers x) (Set.Ioc 0 1) :=
  integrable_finsetSum _ (fun n _ => shell_int x n)

theorem layers_integral {x : ℝ} (hx : 0 < x) :
    (∫ u in Set.Ioc (0:ℝ) 1, layers x u/(x*log x)) = heavy x/log x := by
  unfold layers heavy
  rw [integral_div,integral_finsetSum _ (fun n _ => shell_int x n),sum_div,sum_div]
  apply sum_congr rfl
  intro n hn
  rw [shell_integral hx (mem_Icc.mp hn).1]
  ring

theorem band_filter {x y : ℝ} (hy : 0 ≤ y) :
    (band x).filter (fun n : ℕ => (n:ℝ) ≤ y) = Icc 1 ⌊min (x^2) y⌋₊ := by
  ext n
  have hm : 0 ≤ min (x^2) y := by positivity
  simp only [band,mem_filter, mem_Icc,Nat.le_floor_iff (sq_nonneg x), Nat.le_floor_iff hm,le_min_iff]
  tauto

theorem layers_eq {x u : ℝ} (hx : 1 ≤ x) (hu : u ∈ Set.Ioc (0:ℝ) 1) :
    layers x u = 3*u^2*mass (min (x^2) (x/u)) - mass (x*u) := by
  have hx0 : 0 < x := by linarith
  have hu0 := hu.1
  have hl : x*u ≤ x^2 := by nlinarith [hu.2]
  have hhi : (∑ n ∈ band x,
      (Set.Iic (x/n)).indicator (fun v => 3*v^2*(Λ n)^2) u) =
      3*u^2*mass (min (x^2) (x/u)) := by
    unfold mass
    rw [←band_filter (by positivity : 0 ≤ x/u),mul_sum,sum_filter]
    apply sum_congr rfl
    intro n hn
    have hn1 : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
    have hh : u ≤ x/n ↔ (n:ℝ) ≤ x/u := by rw [le_div_iff₀ hn1,le_div_iff₀ hu0,mul_comm]
    simp [Set.indicator,hh]
  have hlo : (∑ n ∈ band x, (Set.Ici ((n:ℝ)/x)).indicator
      (fun _ => (Λ n)^2) u) = mass (x*u) := by
    unfold mass
    rw [←min_eq_right hl,←band_filter (by positivity : 0 ≤ x*u),sum_filter]
    apply sum_congr rfl
    intro n _
    have hh : (n:ℝ)/x ≤ u ↔ (n:ℝ) ≤ x*u := by rw [div_le_iff₀ hx0,mul_comm]
    simp [Set.indicator,hh]
  unfold layers shell
  rw [sum_sub_distrib,hhi,hlo]

end
end MBarLog

namespace MBarLog
open MeasureTheory Finset Real Filter
open scoped ArithmeticFunction.vonMangoldt Topology
noncomputable section

def drift (x : ℝ) (n : ℕ) := Real.exp (-|Real.log n-Real.log x|)

theorem drift_le (x : ℝ) (n : ℕ) : drift x n ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))

theorem drift_lt {x : ℝ} {n : ℕ} (hn : 1 ≤ n) (hx : (n:ℝ) ≤ x) :
    drift x n = (n:ℝ)/x := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [drift,abs_of_nonpos (sub_nonpos.mpr (log_le_log hn0 hx)),neg_neg,
    Real.exp_sub,Real.exp_log hn0,Real.exp_log (hn0.trans_le hx)]

theorem drift_gt {x : ℝ} {n : ℕ} (h : 0 < x) (hx : x ≤ n) :
    drift x n = x/n := by
  rw [drift,abs_of_nonneg (sub_nonneg.mpr (log_le_log h hx)),neg_sub,
    Real.exp_sub,Real.exp_log h,Real.exp_log (h.trans_le hx)]

theorem radial_eq {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) :
    radial x n/x = drift x n ^2 /n := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  rcases le_total (n:ℝ) x with h|h
  · rw [drift_lt hn h,radial,min_eq_left ((le_div_iff₀ hn0).mpr (by linarith)),
       max_eq_left (sub_nonneg.mpr ((div_le_one hx).mpr h))]
    field_simp
    ring
  · rw [drift_gt hx h,radial,min_eq_right ((div_le_one hn0).mpr h),
       max_eq_right (sub_nonpos.mpr ((le_div_iff₀ hx).mpr (by linarith)))]
    field_simp
    ring

theorem log_band {x : ℝ} {n : ℕ} (hn : n ∈ band x) (_hx : 0 < x) :
    0 ≤ Real.log n ∧ Real.log n ≤ 2*Real.log x := by
  have hn0 : 1 ≤ (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hx2 : (n:ℝ) ≤ x^2 := (Nat.le_floor_iff (sq_nonneg _)).mp (mem_Icc.mp hn).2
  refine ⟨Real.log_nonneg hn0,?_⟩
  simpa only [Real.log_pow,Nat.cast_ofNat] using (Real.log_le_log
    (by linarith : (0:ℝ)<n) hx2)

theorem coeff_eq {x : ℝ} {n : ℕ} (hn : n ∈ band x) (hx : 0 < x) :
    coeff x n = Λ n * (drift x n-1/x)/Real.sqrt n := by
  rw [coeff,wing_in (log_band hn hx).1 (log_band hn hx).2,drift,Real.exp_neg (Real.log x),
    Real.exp_log hx,one_div]

theorem coeff_error {x : ℝ} {n : ℕ} (hn : n ∈ band x) (hx : 0 < x) :
    |radial x n*(Λ n)^2/x - coeff x n^2| ≤ (8*Real.log x^2/x)*(n:ℝ)⁻¹ := by
  have hn1 := (mem_Icc.mp hn).1
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn1
  have ha : 0 ≤ drift x n-1/x := by
    have hw : 0 ≤ wing (Real.log x) (Real.log n) := le_max_left _ _
    rw [wing_in (log_band hn hx).1 (log_band hn hx).2,Real.exp_neg (Real.log x),Real.exp_log hx] at hw
    simpa only [one_div,drift] using hw
  have hb : drift x n ≤ 1 := drift_le x n
  have hc : 0 ≤ drift x n := (Real.exp_pos _).le
  have hd : 0 < 1/x := by positivity
  have hw : |drift x n ^ 2 - (drift x n-1/x)^2| ≤ 2/x := by
    rw [abs_of_nonneg (by nlinarith [mul_nonneg ha hd.le] :
      0 ≤ drift x n ^ 2 - (drift x n-1/x)^2)]
    rw [show 2/x=2*(1/x) by ring]
    nlinarith [mul_le_mul_of_nonneg_right hb hd.le,sq_nonneg (1/x)]
  have hh : (Λ n)^2 ≤ (2*Real.log x)^2 := pow_le_pow_left₀
    ArithmeticFunction.vonMangoldt_nonneg
    (ArithmeticFunction.vonMangoldt_le_log.trans (log_band hn hx).2) 2
  rw [coeff_eq hn hx,div_pow,Real.sq_sqrt hn0.le,mul_pow,
    show radial x n*(Λ n)^2/x = (Λ n)^2*(radial x n/x) by ring,radial_eq hx hn1,
    show (Λ n)^2*(drift x n^2/n) - (Λ n)^2*(drift x n-1/x)^2/n =
      (Λ n)^2*(drift x n^2-(drift x n-1/x)^2)*(n:ℝ)⁻¹ by ring,
    abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (Λ n)),abs_of_pos (inv_pos.mpr hn0)]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (mul_le_mul hh hw (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem total_error {x : ℝ} (hx : 1 ≤ x) :
    |heavy x-diag x| ≤ 8*Real.log x^2/x*(1+2*Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hh : (1:ℕ) ≤ ⌊x^2⌋₊ := (Nat.le_floor_iff (sq_nonneg x)).mpr (by simpa using one_le_pow₀ (n:=2) hx)
  have hn : 0 < (⌊x^2⌋₊:ℝ) := by exact_mod_cast hh
  have hl : Real.log (⌊x^2⌋₊:ℝ) ≤ 2*Real.log x := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log hn (Nat.floor_le (sq_nonneg x))
  have he : (∑ n ∈ band x, (n:ℝ)⁻¹) ≤ 1+2*Real.log x := by
    have hg := harmonic_le_one_add_log ⌊x^2⌋₊
    rw [harmonic_eq_sum_Icc,Rat.cast_sum] at hg
    simp only [Rat.cast_inv,Rat.cast_natCast] at hg
    exact hg.trans (add_le_add_right hl 1)
  rw [heavy,diag,←sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (fun n hn => coeff_error hn hx0)).trans ?_
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end
end MBarLog

namespace MBarLog
open Finset Real PairBudget
open scoped ArithmeticFunction.vonMangoldt
noncomputable section

theorem amp_nn {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ aWeight x n :=
  mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (amp_nonneg hx n)

theorem coeff_amp {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : n ∈ band x) :
    coeff x n * Real.sqrt x ≤ aWeight x n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hd : drift x n ≤ (n:ℝ)/x := by
    have h := neg_le_abs (log n-log x)
    apply le_trans (b:=Real.exp (log n-log x)) (Real.exp_le_exp.mpr (by linarith))
    rw [Real.exp_sub,Real.exp_log hn',Real.exp_log hx]
  have hd' : drift x n ≤ x/n := by
    have h := le_abs_self (log n-log x)
    apply le_trans (b:=Real.exp (log x-log n)) (Real.exp_le_exp.mpr (by linarith))
    rw [Real.exp_sub,Real.exp_log hn',Real.exp_log hx]
  rw [coeff_eq hn hx,aWeight,amp,
    show Λ n*(drift x n-1/x)/Real.sqrt n*Real.sqrt x =
      Λ n*((drift x n-1/x)*(Real.sqrt x/Real.sqrt n)) by ring]
  apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
  rw [Real.sqrt_div hn'.le,Real.sqrt_div hx.le]
  apply le_min
  · apply (mul_le_mul_of_nonneg_right ((sub_le_self _ (by positivity : 0 ≤ 1/x)).trans hd)
      (by positivity : 0 ≤ Real.sqrt x/Real.sqrt n)).trans
    apply le_of_eq
    field_simp
    simp [Real.sq_sqrt,hx.le,hn'.le, mul_comm]
  · exact mul_le_mul_of_nonneg_right
      ((sub_le_self _ (by positivity : 0 ≤ 1/x)).trans hd') (by positivity)

theorem vm_mass (N : ℕ) (S : Finset ℕ) (hN : ∀ n ∈ S, n ≤ N) :
    (∑ n ∈ S, Λ n) ≤ 8*N := by
  have hh : S ⊆ Icc 0 N := fun n h => mem_Icc.mpr ⟨Nat.zero_le _,hN n h⟩
  apply (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ =>
    ArithmeticFunction.vonMangoldt_nonneg)).trans
  have hv := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α:=ℝ) N)
  rw [Chebyshev.psi_eq_sum_Icc,Nat.floor_natCast] at hv
  apply hv.trans
  exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]) (by positivity)

theorem amp_block {x : ℝ} (hx : 0 < x) {X : ℕ} (hX : x ≤ X) (j : ℕ) (S : Finset ℕ)
    (lo : ∀ n ∈ S, 2^(2*j)*X < n) (hi : ∀ n ∈ S, n ≤ 2^(2*(j+1))*X) :
    (∑ n ∈ S, aWeight x n) ≤ 32*X/(2:ℝ)^j := by
  have hp : (2:ℝ)^(2*j) = ((2:ℝ)^j)^2 := by rw [Nat.mul_comm,pow_mul]
  have hq : (2:ℝ)^(2*(j+1)) = 4*((2:ℝ)^j)^2 := by
    rw [Nat.mul_add,pow_add,hp]
    ring
  have he : Real.sqrt (1/(2:ℝ)^(2*j)) = 1/(2:ℝ)^j := by
    rw [hp, Real.sqrt_div (by norm_num),Real.sqrt_one,Real.sqrt_sq (by positivity)]
  apply (sum_le_sum (fun n hn => mul_le_mul_of_nonneg_left
    (amp_tail hx hX (lo n hn)) ArithmeticFunction.vonMangoldt_nonneg)).trans
  rw [←sum_mul]
  refine (mul_le_mul_of_nonneg_right (vm_mass _ S hi) (by positivity)).trans_eq ?_
  push_cast
  rw [he,hp,hq]
  field_simp
  ring

theorem amp_total {x : ℝ} (hx : 1 ≤ x) (S : Finset ℕ) :
    (∑ n ∈ S, aWeight x n) ≤ 144*x := by
  let X := ⌈x⌉₊
  let R (j : ℕ) := 2^(2*j)*X
  let F (j : ℕ) := S.filter (fun n => n ≤ R j)
  let G (j : ℕ) := S.filter (fun n => R j < n ∧ n ≤ R (j+1))
  have hx0 : 0 < x := by linarith
  have hX : x ≤ (X:ℝ) := Nat.le_ceil x
  have hX1 : 1 ≤ X := by exact_mod_cast hx.trans hX
  have hr : Monotone R := by
    intro i j hij
    unfold R; gcongr
  have hF (j : ℕ) :
      (∑ n ∈ F j, aWeight x n) ≤ (72-64/(2:ℝ)^j)*X := by
    induction j with
    | zero =>
      have ho : ∀ n ∈ F 0, n ≤ X := fun n hn => by
        simpa [R] using (mem_filter.mp hn).2
      have hh (n : ℕ) (_hn : n ∈ F 0) : aWeight x n ≤ Λ n :=
        mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (amp_unit hx0 n)
      exact ((sum_le_sum hh).trans (vm_mass X _ ho)).trans_eq (by norm_num)
    | succ j ih =>
      have he : F (j+1) = F j ∪ G j := by
        ext n
        simp only [F,G,mem_filter,mem_union]
        have hle : R j ≤ R (j+1) := hr (Nat.le_succ _)
        grind
      have hd : Disjoint (F j) (G j) := by
        apply disjoint_left.mpr
        intro n hn hm
        exact (Nat.not_lt_of_ge (mem_filter.mp hn).2) (mem_filter.mp hm).2.1
      have hblock := amp_block hx0 hX j (G j) (fun _ h => (mem_filter.mp h).2.1)
        (fun _ h => (mem_filter.mp h).2.2)
      rw [he,sum_union hd]
      refine (add_le_add ih hblock).trans_eq ?_
      rw [pow_succ]
      field_simp
      ring
  let J := S.sup id
  have hSJ : F J = S := by
    apply filter_true_of_mem
    intro n hn
    calc
      n ≤ J := le_sup (f:=id) hn
      _ ≤ 2*J := by omega
      _ ≤ 2^(2*J) := Nat.lt_two_pow_self.le
      _ ≤ R J := Nat.le_mul_of_pos_right _ hX1
  have hX2 : (X:ℝ) ≤ 2*x := by
    have h := Nat.ceil_lt_add_one hx0.le
    change (X:ℝ) < x+1 at h
    linarith
  rw [←hSJ]
  apply (hF J).trans
  calc
    _ ≤ (72:ℝ)*X := mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
    _ ≤ _ := by linarith

theorem coeff_mass {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ band x, coeff x n) ≤ 144*Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hx0)
  rw [sum_mul,mul_assoc,←sq,Real.sq_sqrt hx0.le]
  exact (sum_le_sum (fun _ hn => coeff_amp hx0 hn)).trans (amp_total hx _)

end
end MBarLog
