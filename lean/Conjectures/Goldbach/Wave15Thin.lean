import Mathlib
import Conjectures.EmberEdisonNumberTheory.LixiangPrimeDistribution.AnalyticNumberTheory.PrimeDistribution.SharpExplicitFormula
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradov.AnalyticNumberTheory.DirichletSeries.HalfIntegerPerron
import Conjectures.EmberEdisonNumberTheory.LixiangZetaMoments.AnalyticNumberTheory.RiemannZeta.TrivialZeroBounds
import Conjectures.Goldbach.Wave15Jump

/- Truncation at height N (log N)^3, uniformly for half integers up to N+1/2.

   The rectangle and contour identity below adapt FullPerronContour and
   SharpExplicitFormula from lixiang90 and contributors, AnalyticNumberTheory,
   ee0c5f6412e1e6b564f60fda355415ff90173ee3, Apache-2.0, as provided by
   the verified LixiangPrimeDistribution modules. Changes include the variable
   abscissa c, retaining the trivial-zero tail, and integrating x^sigma
   on horizontal edges. The half-integer Perron estimate and zero-band
   comparison are imported from the verified library. Wave15Jump converts
   the two half-integer estimates to the required jump. -/
noncomputable section
open Complex Filter MeasureTheory
open scoped Topology ArithmeticFunction.vonMangoldt
namespace ThinWave
/- The horizontal integral is estimated with its exponential weight intact.
   A length-times-supremum estimate would lose a factor of order sqrt T. -/
lemma weighted_edge {a b x K : ℝ} (ha : a ≤ b) (hx : 1 ≤ Real.log x)
    (hxp : 0 < x) (hK : 0 ≤ K) (f : ℝ → ℂ)
    (hf : ∀ s ∈ Set.Icc a b, ‖f s‖ ≤ K * x^s) :
    ‖∫ s in a..b, f s‖ ≤ K * x^b := by
  have hl : 0 < Real.log x := by linarith
  have hc : Continuous (fun s : ℝ => x^s) :=
    continuous_const.rpow continuous_id (fun _ => Or.inl hxp.ne')
  have hint : (∫ s in a..b, x^s) = x^b / Real.log x - x^a / Real.log x := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => x^s / Real.log x) (fun s _ => ?_) (hc.intervalIntegrable _ _)
    have h := ((hasDerivAt_id' s).const_rpow hxp).div_const (Real.log x)
    convert h using 1
    field_simp
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := f)
    (g := fun s => K * x^s) ha
    (Filter.Eventually.of_forall fun y hy => hf y (Set.Ioc_subset_Icc_self hy))
    ((continuous_const.mul hc).intervalIntegrable a b)
  rw [intervalIntegral.integral_const_mul, hint] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (by positivity)).trans (div_le_self (by positivity) hx)) hK)

def line (L : ℝ) := 1 + 1/L

structure Scale (N T R U x : ℝ) : Prop where
  big : 4 ≤ N
  logbig : 1 ≤ Real.log N
  low : N * (Real.log N)^3 ≤ T
  high : T ≤ N^2
  root : R^2 = T
  rbig : 3 ≤ R
  next : T < U
  small : 4 ≤ x
  cap : x ≤ 2*N

namespace Scale

variable {N T R U x : ℝ} (h : Scale N T R U x)

include h

lemma npos : 0 < N := by linarith [h.big]
lemma lpos : 0 < Real.log N := by linarith [h.logbig]
lemma xpos : 0 < x := by linarith [h.small]
lemma rpos : 0 < R := by linarith [h.rbig]
lemma tbig : 2 ≤ T := by nlinarith [h.rbig,h.root]
lemma tpos : 0 < T := by linarith [h.tbig]
lemma upos : 0 < U := h.tpos.trans h.next
lemma logx : 1 ≤ Real.log x := by
  apply (Real.le_log_iff_exp_le h.xpos).mpr
  linarith [h.small,Real.exp_one_lt_d9]

lemma cgt : 1 < line (Real.log N) :=
  lt_add_of_pos_right _ (one_div_pos.mpr h.lpos)

lemma cle : line (Real.log N) ≤ 2 := by
  unfold line
  linarith [one_div_le_one_div_of_le zero_lt_one h.logbig]

lemma logr_le : Real.log R ≤ Real.log N :=
  Real.log_le_log h.rpos (by nlinarith [h.root,h.high,h.npos])

lemma logt_le : Real.log T ≤ 2 * Real.log N := by
  have ht := Real.log_le_log h.tpos h.high
  rw [Real.log_pow] at ht
  norm_num at ht
  exact ht

lemma log2x_le : Real.log (2*x) ≤ 2 * Real.log N := by
  have hx : 0 < 2*x := mul_pos two_pos h.xpos
  have ht := Real.log_le_log hx (show 2*x ≤ N^2 by nlinarith [h.big,h.cap])
  rw [Real.log_pow] at ht
  norm_num at ht
  exact ht

lemma xc_le : x ^ line (Real.log N) ≤ (2 * Real.exp 2) * N := by
  have hlog : Real.log x ≤ 2 * Real.log N :=
    (Real.log_le_log h.xpos (by linarith [h.xpos] : x ≤ 2*x)).trans h.log2x_le
  rw [line,Real.rpow_add h.xpos,Real.rpow_one,Real.rpow_def_of_pos h.xpos]
  calc
    _ ≤ (2*N) * Real.exp 2 :=
      mul_le_mul h.cap (Real.exp_le_exp.mpr (by rw [← mul_div_assoc,mul_one];exact (div_le_iff₀ h.lpos).mpr hlog))
        (Real.exp_pos _).le (by linarith [h.npos])
    _ = _ := by ring

lemma budget : N * (Real.log N)^2 / U ≤ 1 / Real.log N := by
  rw [div_le_div_iff₀ h.upos h.lpos,one_mul, mul_assoc,← pow_succ]
  exact h.low.trans h.next.le


lemma horizontal {C : ℝ} (hC : 0 < C) :
    C * (Real.log R)^2 / U * x ^ line (Real.log N) ≤ (2 * Real.exp 2 * C) / Real.log N := by
  have hr : 0 ≤ Real.log R := Real.log_nonneg (by linarith [h.rbig])
  have hu := h.upos
  have hx := h.xpos
  have hq : C * (Real.log R)^2 / U ≤ C * (Real.log N)^2 / U :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h.logr_le _) hC.le) hu.le
  calc
    _ ≤ C * (Real.log N)^2 / U * (2 * Real.exp 2 * N) := mul_le_mul hq h.xc_le
      (Real.rpow_nonneg hx.le _) (by positivity)
    _ = 2 * Real.exp 2 * C * (N * (Real.log N)^2 / U) := by ring
    _ ≤ 2 * Real.exp 2 * C * (1 / Real.log N) := mul_le_mul_of_nonneg_left h.budget (by positivity)
    _ = _ := by ring

lemma variation {B : ℝ} (hB : 0 < B) :
    B * x * (Real.log T / T) ≤ (4 * B) / Real.log N := by
  have ht := h.tpos
  have hn := h.npos
  have hx := h.xpos
  have hl := h.lpos
  have hq : Real.log T ≤ 2 * (Real.log N)^2 := h.logt_le.trans (by nlinarith [h.logbig])
  have hb : N * (Real.log N)^2 / T ≤ 1 / Real.log N := by
    rw [div_le_div_iff₀ ht hl,one_mul,mul_assoc,← pow_succ]
    exact h.low
  calc
    _ ≤ B * (2*N) * (2 * (Real.log N)^2 / T) := mul_le_mul
      (mul_le_mul_of_nonneg_left h.cap hB.le) (div_le_div_of_nonneg_right hq ht.le)
      (div_nonneg (Real.log_nonneg (by linarith [h.tbig])) ht.le) (by positivity)
    _ = 4 * B * (N * (Real.log N)^2 / T) := by ring
    _ ≤ 4 * B * (1 / Real.log N) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by ring

lemma vertical {C : ℝ} (hC : 0 < C) :
    4*C*(R^3*Real.exp (-(R*Real.log x))) ≤ 4*C*(R^3*Real.exp (-R)) := by
  have hr := h.rpos
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [h.logx])) (by positivity)) (by positivity)

end Scale

def price : ℝ := (4 / (Real.pi * Real.log 2)) * (2 * Real.exp 2) + (64 / Real.pi) * 8

lemma perron_price {N T R U x : ℝ} (h : Scale N T R U x) :
    (4 / (Real.pi * Real.log 2)) * (x ^ line (Real.log N) / (U * (line (Real.log N) - 1)^2)) +
      (64 / Real.pi) * (x * (Real.log (2*x))^2 / U) ≤ price / Real.log N := by
  have hu := h.upos
  have hn := h.npos
  have hl := h.lpos
  have hx := h.xpos
  have hp := Real.pi_pos
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h1 : x ^ line (Real.log N) / (U * (line (Real.log N) - 1)^2) ≤
      (2 * Real.exp 2) * (N * (Real.log N)^2 / U) := by
    rw [show line (Real.log N) - 1 = 1 / Real.log N by unfold line;ring]
    calc
      _ = x ^ line (Real.log N) * ((Real.log N)^2 / U) := by field_simp
      _ ≤ 2 * Real.exp 2 * N * ((Real.log N)^2 / U) := mul_le_mul_of_nonneg_right h.xc_le (by positivity)
      _ = _ := by ring
  have h3 : x * (Real.log (2*x))^2 / U ≤ 8 * (N * (Real.log N)^2 / U) := by
    have hxl : 0 ≤ Real.log (2*x) := Real.log_nonneg (by linarith [h.small])
    refine (div_le_div_of_nonneg_right
      (mul_le_mul h.cap (pow_le_pow_left₀ hxl h.log2x_le 2) (by positivity) (by positivity)) hu.le).trans_eq ?_
    ring
  refine (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 / (Real.pi * Real.log 2)))
    (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 64 / Real.pi))).trans ?_
  rw [← mul_assoc, ← mul_assoc (64 / Real.pi), ← add_mul]
  have hprice : 0 ≤ price := by unfold price;positivity
  exact (mul_le_mul_of_nonneg_left h.budget hprice).trans_eq (by ring)


lemma tail {f : ℕ → ℂ} {s : ℂ} (hf : HasSum f s)
    (h : ∀ n : ℕ, ‖f n‖ ≤ (1/2:ℝ)^(n+1)) (k : ℕ) :
    ‖s - ∑ i ∈ Finset.range k, f i‖ ≤ (1/2:ℝ)^k := by
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right ((1/2:ℝ)^(k+1))
  have hb := ((hasSum_nat_add_iff' k).mpr hf).norm_le_of_bounded hg
    (fun n => by simpa only [← pow_add, Nat.add_assoc] using h (n+k))
  exact hb.trans_eq (by rw [pow_succ];ring)

def remainder (B C N R : ℝ) : ℝ :=
  4*B/Real.log N + (1/2:ℝ)^⌈R⌉₊ + price/Real.log N +
  ((2*Real.exp 2*C)/Real.log N + (2*Real.exp 2*C)/Real.log N +
    4*C*(R^3*Real.exp (-R)))

lemma tendsto_remainder (B C : ℝ) (r : ℕ → ℝ) (hr : Tendsto r atTop atTop) :
    Tendsto (fun n : ℕ => remainder B C n (r n)) atTop (𝓝 0) := by
  have hL : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ := tendsto_const_nhds (x := (4*B)) |>.div_atTop hL
  have h₂ := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp (tendsto_nat_ceil_atTop.comp hr)
  have h₃ := tendsto_const_nhds (x := price) |>.div_atTop hL
  have h₄ := tendsto_const_nhds (x := (2*Real.exp 2*C)) |>.div_atTop hL
  have h₅ := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hr).const_mul (4*C)
  simpa only [remainder,Function.comp_apply,mul_zero,add_zero] using
    (((h₁.add h₂).add h₃).add ((h₄.add h₄).add h₅))

def RangeOK (height : ℕ → ℝ) := ∀ᶠ n : ℕ in atTop,
  (n:ℝ) * (Real.log n)^3 ≤ height n ∧ height n ≤ (n:ℝ)^2

lemma threshold : ∀ᶠ x : ℝ in atTop, x * (Real.log x)^3 ≤ x^2 := by
  have ht : Tendsto (fun x : ℝ => Real.log x ^ 3 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 one_ne_zero
  filter_upwards [ht.eventually_lt_const zero_lt_one,eventually_gt_atTop (0:ℝ)] with x h hx
  rw [sq]
  exact mul_le_mul_of_nonneg_left (by simpa using ((div_lt_iff₀ hx).mp h).le) hx.le

lemma tends {H : ℕ → ℝ} (hh : RangeOK H) : Tendsto H atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine tendsto_atTop_mono' atTop ?_ hn
  filter_upwards [hh,(Real.tendsto_log_atTop.comp hn).eventually (eventually_ge_atTop 1)]
    with n hn' hl
  exact le_trans (le_mul_of_one_le_right (Nat.cast_nonneg n) (one_le_pow₀ hl)) hn'.1


lemma combine {A S T L F D P top bot left : ℂ} {b e p h u : ℝ}
    (hs : S = A - F - D + (top - bot + I * left)/(2*Real.pi*I))
    (hv : ‖S-T‖ ≤ b) (hf : ‖L-F‖ ≤ e) (hd : ‖D-P‖ ≤ p)
    (ht : ‖top‖ ≤ h) (hb : ‖bot‖ ≤ h) (hl : ‖left‖ ≤ u) :
    ‖A - T - L - P‖ ≤ b + e + p + (h + h + u) := by
  have hu : 1 ≤ ‖(2*Real.pi*I:ℂ)‖ := by
    rw [norm_mul,norm_mul,Complex.norm_I,Complex.norm_of_nonneg Real.pi_pos.le]
    norm_num
    linarith [Real.pi_gt_three]
  have hr : ‖(top - bot + I * left)/(2*Real.pi*I)‖ ≤ h+h+u := by
    rw [norm_div]
    apply (div_le_self (norm_nonneg _) hu).trans
    exact (norm_add_le ..).trans (add_le_add (norm_sub_le_of_le ht hb)
      (by simpa only [norm_mul,Complex.norm_I,one_mul] using hl : ‖I * left‖ ≤ u))
  have hx : A - T - L - P = ((S - T) - (L - F) + (D - P)) -
      (top - bot + I * left)/(2*Real.pi*I) := by rw [hs];abel
  rw [hx]
  exact norm_sub_le_of_le ((norm_add_le ..).trans (add_le_add (norm_sub_le_of_le hv hf) hd)) hr

lemma half_not_nat (m n : ℕ) : (n:ℝ) ≠ (m:ℝ)+1/2 := by
  intro h
  have he : (2:ℝ) * n = 2*m + 1 := by linarith
  have : 2*n = 2*m+1 := by exact_mod_cast he
  omega


open Finset
open scoped Classical
open LixiangAnalyticNumberTheory.AnalyticTools.ComplexAnalysis
open LixiangAnalyticNumberTheory.RiemannZeta
open LixiangAnalyticNumberTheory.DirichletSeries
open LixiangAnalyticNumberTheory.DirichletLFunctions
open LixiangAnalyticNumberTheory.PrimeDistribution

lemma variable_rectangle {x T c : ℝ} (hc : 1 < c) (hc' : c ≤ 2) (hx : 0 < x) (hT : 0 < T) (N : ℕ)
    (havoid : ∀ z ∈ nontrivialZerosUpTo T, |z.im| ≠ T) :
    rectangleBoundary (zetaPerronIntegrand x) ⟨-(2*(N : ℝ)+1),-T⟩ ⟨c,T⟩ =
      2*Real.pi*I*((x : ℂ)-Complex.log (2*(Real.pi : ℂ))-
        (∑ z ∈ nontrivialZerosUpTo T, (zeroMultiplicity z : ℂ)*((x : ℂ)^z/z))-
        ∑ n ∈ range N, (x : ℂ)^(trivialZetaZero n)/(trivialZetaZero n)) := by
  let Z := zetaRectangleZeros N T
  let a := -(2*(N : ℝ)+1)
  have ha : a < 0 := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) N]
  have h₀ (z : ℂ) (hz : z ∈ Z) : z ≠ 0 ∧ z ≠ 1 := by
    have hv := ((mem_zetaRectangleZeros_iff hT.le).mp hz).1
    exact ⟨fun he => by rw [he,riemannZeta_zero] at hv; norm_num at hv,
      fun he => by rw [he] at hv; exact riemannZeta_ne_zero_of_one_le_re (by simp) hv⟩
  have hn₀ : (0 : ℂ) ∉ Z := fun h => (h₀ 0 h).1 rfl
  have hn₁ : (1 : ℂ) ∉ Z := fun h => (h₀ 1 h).2 rfl
  let S := insert 0 (insert 1 Z)
  let w (z : ℂ) := (x : ℂ)^z/z
  let r (z : ℂ) := if z=0 then -Complex.log (2*(Real.pi : ℂ)) else if z=1 then (x : ℂ)
    else -((zeroMultiplicity z : ℂ)*w z)
  have hsum : (∑ z ∈ S, r z) = (x : ℂ)-Complex.log (2*(Real.pi : ℂ)) -
      (∑ z ∈ nontrivialZerosUpTo T, (zeroMultiplicity z : ℂ)*w z) - ∑ n ∈ range N, w (trivialZetaZero n) := by
    have h₀' : (0 : ℂ) ∉ insert 1 Z := by simp [hn₀]
    rw [show S=insert 0 (insert 1 Z) from rfl, sum_insert h₀', sum_insert hn₁]
    have hzr : (∑ z ∈ Z, r z) = -(∑ z ∈ Z, (zeroMultiplicity z : ℂ)*w z) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun z hz => by simp [r, (h₀ z hz).1, (h₀ z hz).2]
    rw [hzr, sum_zetaRectangleZeros]
    simp [r]
    ring
  change rectangleBoundary _ ⟨a,-T⟩ ⟨c,T⟩ = 2*Real.pi*I*_
  rw [← hsum]
  apply rectangleBoundary_eq_sum_simpleResidues (by linarith : a<c) (by linarith : -T<T)
  · intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨⟨by simpa using ha, by simp; linarith⟩, by simpa using neg_lt_zero.mpr hT, by simpa using hT⟩
    rcases mem_insert.mp hz with rfl | hz
    · exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using neg_lt_zero.mpr hT, by simpa using hT⟩
    have hi := zetaRectangleZeros_mem_interior hT havoid hz
    have hzr : z.re < 1 := lt_of_not_ge fun he =>
      riemannZeta_ne_zero_of_one_le_re he ((mem_zetaRectangleZeros_iff hT.le).mp hz).1
    exact ⟨⟨hi.1.1,hzr.trans hc⟩,hi.2⟩
  · intro z hz hnot
    have hn0 : z ≠ 0 := fun he => hnot (mem_insert.mpr (Or.inl he))
    have hn1 : z ≠ 1 := fun he => hnot (mem_insert_of_mem (mem_insert.mpr (Or.inl he)))
    have hn : riemannZeta z ≠ 0 := by
      intro he
      apply hnot
      exact mem_insert_of_mem (mem_insert_of_mem ((mem_zetaRectangleZeros_iff hT.le).mpr
        ⟨he,hz.1.1,hz.1.2.trans hc',abs_le.mpr hz.2⟩))
    have han : AnalyticAt ℂ riemannZeta z :=
      (differentiableOn_riemannZeta.analyticOnNhd isOpen_compl_singleton) z hn1
    have hpow : AnalyticAt ℂ (fun s : ℂ => (x : ℂ)^s) z :=
      (show Differentiable ℂ (fun s : ℂ => (x : ℂ)^s) from fun _ =>
        differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).analyticAt z
    have hlog : AnalyticAt ℂ (logDeriv riemannZeta) z := han.deriv.div han hn
    exact ((hlog.neg.mul hpow).div analyticAt_id hn0).differentiableAt
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · simpa [r] using zetaPerron_principalPart_zero hx
    rcases mem_insert.mp hp with rfl | hp
    · simpa [r] using zetaPerron_principalPart_one hx
    simpa only [r, ite_eq_right (h₀ p hp).1, ite_eq_right (h₀ p hp).2, w] using
      zetaPerron_principalPart_at_zero hx (h₀ p hp).1 (h₀ p hp).2


lemma right_integral (x T c : ℝ) (hc : 1 < c) :
    (∫ t : ℝ in (-T)..T, zetaPerronIntegrand x ((c : ℂ)+t*I)) =
      (2*Real.pi : ℂ)*dirichletContourIntegral (fun n => (Λ n : ℂ)) x c T := by
  rw [dirichletContourIntegral, ←mul_assoc, mul_one_div_cancel (by
    exact mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)), one_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [zetaPerronIntegrand, LSeries_vonMangoldt_eq (by simpa using hc : 1 < ((c : ℂ)+t*I).re), logDeriv_apply, neg_div]

def horiz (x R c y : ℝ) : ℂ :=
  ∫ σ : ℝ in perronLeftEdge R..c, zetaPerronIntegrand x ((σ:ℂ)+y*I)

lemma contour {x T c : ℝ} (hc : 1 < c) (hc' : c ≤ 2) (hx : 0 < x) (hT : 0 < T) (R : ℝ)
    (hoff : ∀ z ∈ nontrivialZerosUpTo T, |z.im| ≠ T) :
    sharpZetaZeroSum x T = (x : ℂ) - Complex.log (2*(Real.pi : ℂ)) -
      (∑ n ∈ range ⌈R⌉₊, (x : ℂ)^(trivialZetaZero n)/trivialZetaZero n) -
      dirichletContourIntegral (fun n => (Λ n : ℂ)) x c T +
      (horiz x R c T - horiz x R c (-T) +
        I*zetaPerronLeft x R T)/(2*Real.pi*I) := by
  have h := variable_rectangle hc hc' hx hT ⌈R⌉₊ hoff
  change horiz x R c (-T) - horiz x R c T +
    I*(∫ t : ℝ in (-T)..T, zetaPerronIntegrand x ((c : ℂ)+t*I)) - I*zetaPerronLeft x R T =
      (2*Real.pi*I)*((x : ℂ)-Complex.log (2*(Real.pi : ℂ))-sharpZetaZeroSum x T-_) at h
  rw [right_integral _ _ _ hc] at h
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hπ, Complex.I_ne_zero]
  linear_combination h



lemma horizontal_estimate {x R U N T y C : ℝ} (h : Scale N T R U x)
    (hy : |y| = U) (hC : 0 < C) (hbound : ∀ σ ∈ Set.Icc (perronLeftEdge R) 2,
      ∀ t : ℝ, |t| = U → ‖logDeriv riemannZeta ((σ:ℂ)+t*I)‖ ≤ C*(Real.log R)^2) :
    ‖horiz x R (line (Real.log N)) y‖ ≤ (2 * Real.exp 2 * C) / Real.log N := by
  have hU := h.upos
  have ha : perronLeftEdge R ≤ line (Real.log N) := by
    linarith [(perronLeftEdge_bounds h.rbig).1,h.rbig,h.cgt]
  apply le_trans _ (h.horizontal hC)
  apply weighted_edge ha h.logx h.xpos (by positivity)
  intro σ hσ
  have hd : U ≤ ‖(σ:ℂ)+y*I‖ := by
    simpa only [← hy,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]
      using Complex.abs_im_le_norm ((σ:ℂ)+y*I)
  rw [zetaPerronIntegrand,norm_div,norm_mul,norm_neg,
    Complex.norm_cpow_eq_rpow_re_of_pos h.xpos,Complex.add_re,Complex.ofReal_re,
    Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero,div_mul_eq_mul_div]
  exact div_le_div₀ (mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) (Real.rpow_nonneg h.xpos.le _))
    (mul_le_mul_of_nonneg_right (hbound σ ⟨hσ.1,hσ.2.trans h.cle⟩ y hy) (Real.rpow_nonneg h.xpos.le _)) hU hd

lemma trivial_tail {x : ℝ} (hx : 1 < x) (hl : 1 ≤ Real.log x) (k : ℕ) :
    ‖(Real.log (1-(x^2)⁻¹) : ℂ)/2 -
      ∑ n ∈ range k, (x:ℂ)^(trivialZetaZero n)/trivialZetaZero n‖ ≤ (1/2:ℝ)^k := by
  have hx' := zero_lt_one.trans hx
  apply tail (hasSum_cpow_trivialZetaZero_div hx)
  intro n
  rw [norm_div,Complex.norm_cpow_eq_rpow_re_of_pos hx',Real.rpow_def_of_pos hx',mul_comm (Real.log x)]
  exact (div_le_self (Real.exp_pos _).le (one_le_norm_trivialZetaZero n)).trans
    (exp_re_trivialZetaZero_le_half_pow n hl)


lemma vertical_perron {m : ℕ} {N T R U : ℝ} (hm : 2 ≤ m)
    (h : Scale N T R U ((m:ℝ)+1/2)) :
    ‖dirichletContourIntegral (fun n : ℕ => (Λ n : ℂ)) ((m:ℝ)+1/2) (line (Real.log N)) U -
      (Chebyshev.psi ((m:ℝ)+1/2) : ℂ)‖ ≤ price / Real.log N := by
  let c := line (Real.log N)
  have hc : 1 < c := h.cgt
  have ha : LSeriesSummable (fun n : ℕ => (Λ n : ℂ)) (c : ℂ) :=
    LixiangAnalyticNumberTheory.DirichletSeries.LSeriesSummable_vonMangoldt_iff.mpr (by simpa using hc)
  have hseries : ∑' n : ℕ, ‖LSeries.term (fun k : ℕ => (Λ k : ℂ)) (c : ℂ) n‖ ≤ 4 / (c-1)^2 := by
    have ht : (fun k : ℕ => (1 : DirichletCharacter ℂ 1) k * (Λ k : ℂ)) =
        (fun k : ℕ => (Λ k : ℂ)) := by
      funext k
      have hk : (1 : DirichletCharacter ℂ 1) k = 1 := by
        simp [Subsingleton.elim ((k : ZMod 1)) 1]
      rw [hk,one_mul]
    simpa only [ht] using tsum_norm_LSeries_term_twist_le (1 : DirichletCharacter ℂ 1) hc
  have hcoeff : ∀ n ∈ Finset.Icc 1 (2*m+1), ‖(Λ n:ℂ)‖ ≤ Real.log (2*((m:ℝ)+1/2)) := by
    intro n hn
    obtain ⟨hn1,hn2⟩ := mem_Icc.mp hn
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    apply ArithmeticFunction.vonMangoldt_le_log.trans
    apply Real.log_le_log (by exact_mod_cast hn1)
    have hu : (n:ℝ) ≤ 2 * (m:ℝ) + 1 := by exact_mod_cast hn2
    linarith
  have hU := h.tbig.trans h.next.le
  have hP := perron_halfInteger_log_error_le hm hc h.cle hU ha hseries hcoeff
  have he : (Chebyshev.psi ((m:ℝ)+1/2) : ℂ) =
      ∑ n ∈ Finset.Icc 1 ⌊(m:ℝ)+1/2⌋₊, (Λ n : ℂ) := by
    rw [LixiangAnalyticNumberTheory.PrimeDistribution.psi_eq_sum_Icc]
    push_cast
    rfl
  rw [he]
  exact hP.trans (perron_price h)


def value (x T : ℝ) : ℂ :=
    (x:ℂ) - Complex.log (2*(Real.pi:ℂ)) - sharpZetaZeroSum x T -
      (Real.log (1-(x^2)⁻¹) : ℂ)/2

lemma fixed_half {H : ℕ → ℝ} (hh : RangeOK H) (m : ℕ) (hm : 1 ≤ m) :
    ∀ᶠ n : ℕ in atTop, ‖value ((m:ℝ)+1/2) (H n) -
      (Chebyshev.psi ((m:ℝ)+1/2) : ℂ)‖ ≤ 1/16 := by
  let x := (m:ℝ)+1/2
  have hx : 1 < x := by dsimp [x]; linarith [show (1:ℝ) ≤ m by exact_mod_cast hm]
  have h := (tendsto_explicit_formula_midpointPsi hx).comp (tends hh)
  rw [midpointPsi_eq_psi_of_not_primePower (fun i _ => half_not_nat m i)] at h
  have hl : Tendsto (fun n => value x (H n)) atTop (𝓝 (Chebyshev.psi x : ℂ)) := by
    apply h.congr'
    filter_upwards with n
    simp only [Function.comp_apply,value]
    abel
  filter_upwards [Metric.tendsto_nhds.mp hl (1/16) (by norm_num)] with n hn
  exact le_of_lt (by simpa only [dist_eq_norm] using hn)

lemma uniform_half {H : ℕ → ℝ} (hh : RangeOK H) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ n →
      ‖value ((m:ℝ)+1/2) (H n) - (Chebyshev.psi ((m:ℝ)+1/2):ℂ)‖ ≤ 1/16 := by
  obtain ⟨U,C,hC,hU⟩ := exists_expandingPerron_heights
  obtain ⟨B,hB,hv⟩ := sharpZetaZeroSum_unit_variation
  let r := fun n => Real.sqrt (H n)
  have hr : Tendsto r atTop atTop := Real.tendsto_sqrt_atTop.comp (tends hh)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hrem := (tendsto_remainder B C r hr).eventually_lt_const (by norm_num : (0:ℝ) < 1/16)
  filter_upwards [hh, hr.eventually hU, hrem, hr.eventually (eventually_ge_atTop 3),
    hn.eventually (eventually_ge_atTop 4), (Real.tendsto_log_atTop.comp hn).eventually
      (eventually_ge_atTop 1), (tends hh).eventually (eventually_ge_atTop 2),
    fixed_half hh 1 (by decide),fixed_half hh 2 (by decide),fixed_half hh 3 (by decide)]
      with n hbounds hbox hsmall hR hN hlog hT hf1 hf2 hf3
  intro m hm hmn
  by_cases hml : m < 4
  · interval_cases m
    · exact hf1
    · exact hf2
    · exact hf3
  let x := (m:ℝ)+1/2
  let R := r n
  have hr2 : R^2 = H n := Real.sq_sqrt (by linarith)
  obtain ⟨hlo,hhi,hoff,htop,hleft⟩ := hbox
  have xlo : 4 ≤ x := by
    dsimp [x]
    linarith [show (4:ℝ) ≤ m by exact_mod_cast (le_of_not_gt hml)]
  have xhi : x ≤ 2*(n:ℝ) := by dsimp [x]; linarith [show (m:ℝ) ≤ n by exact_mod_cast hmn]
  have h : Scale n (H n) R (U R) x :=
    ⟨hN,hlog,hbounds.1,hbounds.2,hr2,hR,hr2 ▸ hlo,xlo,xhi⟩
  have hx : 1 < x := by linarith
  have hv' := (hv hx.le hT h.next.le (by rw [← hr2];exact hhi.le)).trans (h.variation hB)
  have hl := (norm_zetaPerronLeft_le hx hR h.upos hhi hC hleft).trans (h.vertical hC)
  have hd := vertical_perron (m:=m) (by omega) h
  have h₁ := horizontal_estimate h (y:=U R) (abs_of_pos h.upos) hC htop
  have h₂ := horizontal_estimate h (y:=-U R) (by rw [abs_neg,abs_of_pos h.upos]) hC htop
  exact (combine (contour h.cgt h.cle h.xpos h.upos R hoff) hv'
    (trivial_tail hx h.logx ⌈R⌉₊) hd h₁ h₂ hl).trans hsmall.le


def signal (S : Finset ℂ) (x : ℝ) :=
  x - (∑ r ∈ S, (analyticOrderNatAt riemannZeta r : ℂ)*(x:ℂ)^r/r).re -
    Real.log (2*Real.pi) - Real.log (1-1/x^2)/2

lemma real_value (x T : ℝ) : (value x T).re = signal (nontrivialZerosUpTo T) x := by
  simp only [value,signal,sharpZetaZeroSum,zeroMultiplicity,← mul_div_assoc,
    Complex.sub_re,Complex.ofReal_re,Complex.log_re,norm_mul,Complex.norm_of_nonneg Real.pi_pos.le,
    Complex.div_ofNat_re,one_div]
  norm_num
  ring

theorem jump {H : ℕ → ℝ} (hh : RangeOK H) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ S : Finset ℂ, (∀ r : ℂ,
        r ∈ S ↔ 0 < r.re ∧ r.re < 1 ∧ |r.im| ≤ H N ∧ riemannZeta r = 0) ∧
      ∀ n : ℕ, 2 ≤ n → n ≤ N →
        |signal S (n+1/2) - signal S ((n:ℝ)-1/2) - Λ n| ≤ 1/8 := by
  obtain ⟨N₀,h₀⟩ := (uniform_half hh).exists_forall_of_atTop
  refine ⟨N₀,fun N hN => ⟨nontrivialZerosUpTo (H N),?_,?_⟩⟩
  · intro z
    rw [mem_nontrivialZerosUpTo]
    tauto
  · have bound (m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ N) :
        |signal (nontrivialZerosUpTo (H N)) (m+1/2) -
          (∑ n ∈ Icc 1 ⌊(m:ℝ)+1/2⌋₊, Λ n)| ≤ 1/16 := by
      have h := (Complex.abs_re_le_norm _).trans (h₀ N hN m hm hmn)
      rw [Complex.sub_re,real_value,Complex.ofReal_re,
        LixiangAnalyticNumberTheory.PrimeDistribution.psi_eq_sum_Icc] at h
      exact h
    intro n hn hnn
    refine Conjectures.Goldbach.Wave15Jump n _ hn (bound n (by omega) hnn) ?_
    rw [show (n:ℝ) - 1/2 = ((n-1:ℕ):ℝ)+1/2 by rw [Nat.cast_sub (by omega : 1 ≤ n)];push_cast;ring]
    exact bound _ (by omega) (by omega)

lemma thin : RangeOK (fun n => (n:ℝ) * (Real.log n)^3) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually threshold] with n hn
  exact ⟨le_rfl,hn⟩

lemma square : RangeOK (fun n => (n:ℝ)^2) := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually threshold] with n hn
  exact ⟨hn,le_rfl⟩

end ThinWave
end

theorem Conjectures.Goldbach.Wave15Thin : (by
  classical
  exact
    let zeros := fun (T : ℝ) (S : Finset ℂ) => ∀ r : ℂ,
     (r ∈ S ↔ 0 < r.re ∧ r.re < 1 ∧ |r.im| ≤ T ∧ riemannZeta r = 0)
    let W := fun (S : Finset ℂ) (x : ℝ) =>
     x - (∑ r ∈ S, (analyticOrderNatAt riemannZeta r : ℂ)*(x : ℂ)^r/r).re -
     Real.log (2*Real.pi) - Real.log (1-1/x^2)/2
    let J := fun (S : Finset ℂ) (n : ℕ) => W S (n+1/2) - W S ((n : ℝ)-1/2)
    let L := fun n : ℕ => ArithmeticFunction.vonMangoldt n
    let C := fun x : ℝ => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, L n
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    let T := (N : ℝ)*(Real.log N)^3
    ∃ S : Finset ℂ, zeros T S ∧ ∀ n : ℕ, 2 ≤ n → n ≤ N → |J S n - L n| ≤ 1/8) := by
  exact ThinWave.jump ThinWave.thin
