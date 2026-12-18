import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity

open MeasureTheory Set intervalIntegral
noncomputable section

namespace B03aAnalytic

def pi (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 2 then 0 else ∫ t in (2 : ℝ)..x, f t / Real.log t

def partialSum (f : ℝ → ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) *
      pi f (Real.rpow x (1 / (k : ℝ)))

def root (k : ℕ) (x : ℝ) : ℝ := x ^ (1 / (k : ℝ))

def weight (k : ℕ) (x : ℝ) : ℝ := x ^ (1 / (k : ℝ) - 1) / (k : ℝ)

theorem root_two_le {k : ℕ} {x : ℝ} (hk : 1 ≤ k) (hx : (2 : ℝ)^k ≤ x) :
    2 ≤ root k x := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ)^k) hx
    (by positivity : 0 ≤ (1 : ℝ) / k)
  have htwo : (((2 : ℝ)^k : ℝ) ^ (1 / (k : ℝ))) = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
    have he : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
    rw [he, Real.rpow_one]
  rw [htwo] at h
  exact h

theorem weight_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ weight k x := by
  unfold weight
  positivity

theorem weight_antitone {k : ℕ} {x y : ℝ} (hk : 1 ≤ k) (hx : 0 < x) (hxy : x ≤ y) :
    weight k y ≤ weight k x := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (1 : ℝ) / k - 1 ≤ 0 := by
    have := (div_le_iff₀ (show (0 : ℝ) < k by linarith)).2 (show (1 : ℝ) ≤ 1 * k by simpa)
    linarith
  unfold weight
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hx hxy hp) (by positivity)

theorem weight_two_ge_four {x : ℝ} (hx : 4 ≤ x) : weight 2 x ≤ 1/4 := by
  refine (weight_antitone (k := 2) (by decide) (by norm_num) hx).trans_eq ?_
  unfold weight
  push_cast
  have h : ((4 : ℝ) ^ ((1 : ℝ) / 2 - 1)) = 1 / 2 := by
    rw [show (4 : ℝ) = (2 : ℝ)^((2:ℕ)) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  rw [h]
  norm_num

theorem weight_two_ge_eight {x : ℝ} (hx : 8 ≤ x) : weight 2 x ≤ 9/50 := by
  refine (weight_antitone (k := 2) (by decide) (by norm_num) hx).trans ?_
  unfold weight
  push_cast
  have hq : (8 : ℝ) ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt 8)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 8)]
    ring_nf
  rw [hq]
  have hp : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
  have hs : (Real.sqrt 8)^2 = 8 := Real.sq_sqrt (by norm_num)
  have h25 : (25 : ℝ)/9 ≤ Real.sqrt 8 := by nlinarith
  have h' : (Real.sqrt 8)⁻¹ ≤ (9 : ℝ)/25 := by
    apply (inv_le_iff_one_le_mul₀ hp).2
    linarith
  linarith

theorem weight_three_ge_eight {x : ℝ} (hx : 8 ≤ x) : weight 3 x ≤ 1/12 := by
  refine (weight_antitone (k := 3) (by decide) (by norm_num) hx).trans_eq ?_
  unfold weight
  push_cast
  have h : ((8 : ℝ) ^ ((1 : ℝ) / 3 - 1)) = 1 / 4 := by
    rw [show (8 : ℝ) = (2 : ℝ)^((3:ℕ)) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
  rw [h]
  norm_num

theorem weight_geometric {k : ℕ} {x : ℝ} (hk : 4 ≤ k) (hx : (2 : ℝ)^k ≤ x) :
    weight k x ≤ (1/2 : ℝ)^k / 2 := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have base : weight k x ≤ weight k ((2 : ℝ)^k) :=
    weight_antitone (by omega) (by positivity) hx
  refine base.trans ?_
  unfold weight
  conv_lhs =>
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
  have he : (k : ℝ) * (1 / (k : ℝ) - 1) = 1 - (k : ℝ) := by field_simp
  rw [he, Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, Real.rpow_natCast]
  rw [div_pow, one_pow]
  have hp : 0 < (2 : ℝ)^k := by positivity
  apply (div_le_iff₀ hk0).2
  field_simp
  linarith

theorem geometric_partial (K : ℕ) :
    (∑ k ∈ Finset.Icc 4 K, (1/2 : ℝ)^k / 2) ≤ (1 : ℝ)/16 := by
  have aux : ∀ n : ℕ, (∑ k ∈ Finset.Icc 4 n, (1/2 : ℝ)^k / 2) ≤
      1/16 - (1/2 : ℝ)^(n+1) ∨ n < 4 := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn : 4 ≤ n
      · left
        rw [Finset.sum_Icc_succ_top (show 4 ≤ n+1 by omega)]
        have hh := ih.resolve_right (by omega)
        rw [pow_succ (1/2 : ℝ) (n+1)]
        linarith
      · by_cases hs : 4 ≤ n+1
        · left
          have hn' : n+1 = 4 := by omega
          rw [hn', Finset.Icc_self]
          norm_num
        · right
          omega
  rcases aux K with h | h
  · exact h.trans (sub_le_self _ (by positivity))
  · rw [Finset.Icc_eq_empty (by omega)]
    norm_num

theorem sum_start {l K : ℕ} (hl : l ≤ K) (F : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc l K, F k) = F l + ∑ k ∈ Finset.Icc (l+1) K, F k := by
  have hsplit : (Finset.Icc l K).erase l = Finset.Icc (l+1) K := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  rw [← Finset.add_sum_erase (Finset.Icc l K) F
    (Finset.mem_Icc.mpr ⟨le_rfl, hl⟩), hsplit]

theorem tail_bound {K : ℕ} {x : ℝ} (hx : (2 : ℝ)^K ≤ x) :
    (∑ k ∈ Finset.Icc 2 K, weight k x) ≤ 391/1200 := by
  by_cases h2 : 2 ≤ K
  · have hx4 : (4 : ℝ) ≤ x := by
      have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) h2
      norm_num at h
      exact h.trans hx
    rw [sum_start h2]
    by_cases h3 : 3 ≤ K
    · have hx8 : (8 : ℝ) ≤ x := by
        have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) h3
        norm_num at h
        exact h.trans hx
      rw [sum_start h3]
      have ht : (∑ k ∈ Finset.Icc 4 K, weight k x) ≤ 1/16 := by
        refine le_trans (Finset.sum_le_sum ?_) (geometric_partial K)
        intro k hk
        rw [Finset.mem_Icc] at hk
        exact weight_geometric hk.1 ((pow_le_pow_right₀ (by norm_num) hk.2).trans hx)
      linarith [weight_two_ge_eight hx8, weight_three_ge_eight hx8]
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
      linarith [weight_two_ge_four hx4]
  · rw [Finset.Icc_eq_empty (by omega)]
    norm_num

def density (f : ℝ → ℝ) (t : ℝ) : ℝ := f t / Real.log t

def kernel (f : ℝ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  f (root k t) * t ^ (1 / (k : ℝ) - 1) / Real.log t

theorem density_integrable (f : ℝ → ℝ) (hf : Measurable f)
    (hf' : ∀ t : ℝ, 2 ≤ t → (1 / 2 : ℝ) ≤ f t ∧ f t ≤ (3/2 : ℝ))
    {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (density f) volume a b := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : Measurable (density f) := hf.div Real.measurable_log
  refine (intervalIntegrable_const (c := (3/2 : ℝ)/Real.log 2)).mono_fun
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (s := uIoc a b) measurableSet_uIoc] with t ht
  rw [uIoc_of_le hab] at ht
  have ht2 := ha.trans ht.1.le
  have hp : (0 : ℝ) ≤ f t := (by norm_num : (0:ℝ) ≤ 1/2).trans (hf' t ht2).1
  have hlogt := Real.log_le_log (by norm_num : (0:ℝ) < 2) ht2
  have hlt := hlog2.trans_le hlogt
  simp only [Real.norm_eq_abs, density]
  rw [abs_of_nonneg (div_nonneg hp hlt.le),
    abs_of_nonneg (div_nonneg (by norm_num) hlog2.le)]
  exact (div_le_div_of_nonneg_right (hf' t ht2).2 hlt.le).trans
    (div_le_div_of_nonneg_left (by norm_num) hlog2 hlogt)

theorem pi_eq_integral (f : ℝ → ℝ) {x : ℝ} (hx : 2 ≤ x) :
    pi f x = ∫ t in (2 : ℝ)..x, density f t := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [pi]
  · simp [pi, h.not_ge, density]

theorem kernel_change (f : ℝ → ℝ) (hf : Measurable f)
    (hf' : ∀ t : ℝ, 2 ≤ t → (1 / 2 : ℝ) ≤ f t ∧ f t ≤ (3/2 : ℝ))
    {k : ℕ} (hk : 1 ≤ k) {a b : ℝ} (ha : (2 : ℝ)^k ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (kernel f k) volume a b ∧
      pi f (root k b) - pi f (root k a) = ∫ t in a..b, kernel f k t := by
  have hka : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have ha2 : (2 : ℝ) ≤ a := by
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hk
    exact (by simpa using h : (2 : ℝ) ≤ (2 : ℝ)^k).trans ha
  have ha' := root_two_le hk ha
  have hab' : root k a ≤ root k b :=
    Real.rpow_le_rpow (by linarith) hab (by positivity)
  have hb' := ha'.trans hab'
  let d : ℝ → ℝ := fun t => (1 / (k : ℝ)) * t ^ (1 / (k : ℝ) - 1)
  have hcont : ContinuousOn (root k) (uIcc a b) := (Real.continuous_rpow_const (by positivity)).continuousOn
  have hder : ∀ t ∈ Ioo (min a b) (max a b), HasDerivAt (root k) (d t) t := by
    intro t ht
    have ht2 : 2 ≤ t := ha2.trans (by simpa [min_eq_left hab] using ht.1.le)
    exact Real.hasDerivAt_rpow_const (Or.inl (show t ≠ 0 by linarith))
  have hd : ∀ t ∈ Ioo (min a b) (max a b), 0 ≤ d t := by
    intro t ht
    have ht2 : 2 ≤ t := ha2.trans (by simpa [min_eq_left hab] using ht.1.le)
    have hpos : 0 ≤ t := by linarith
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hpos _)
  have heq : EqOn ((fun t => (density f ∘ root k) t * d t)) (kernel f k) (uIcc a b) := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht2 := ha2.trans ht.1
    have hlt : 0 < Real.log t := Real.log_pos (by linarith)
    have ht0 : 0 < t := by linarith
    simp only [Function.comp_apply, density, d, kernel, root, Real.log_rpow ht0]
    field_simp
  have hintchange := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := density f) hcont hder hd).2 (density_integrable f hf hf' ha' hab')
  constructor
  · exact hintchange.congr (heq.mono uIoc_subset_uIcc)
  · rw [pi_eq_integral f hb', pi_eq_integral f ha', integral_interval_sub_left
      (density_integrable f hf hf' le_rfl hb') (density_integrable f hf hf' le_rfl ha')]
    exact (intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (g := density f) hcont hder hd).symm.trans (intervalIntegral.integral_congr heq)

theorem sum_kernel_lower (f : ℝ → ℝ)
    (hf : ∀ t : ℝ, 2 ≤ t → (1 / 2 : ℝ) ≤ f t ∧ f t ≤ (3/2 : ℝ))
    {K : ℕ} (hK : 1 ≤ K) {x : ℝ} (hx : (2 : ℝ)^K ≤ x) :
    (9/800 : ℝ) * x⁻¹ ≤
      ∑ k ∈ Finset.Icc 1 K, ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * kernel f k x := by
  let nut : ℕ → ℝ := fun k => (ArithmeticFunction.moebius k : ℝ) * f (root k x) * weight k x
  have hx2 : 2 ≤ x := by
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hK
    exact (by simpa using h : (2 : ℝ) ≤ (2 : ℝ)^K).trans hx
  have hx0 : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hnum : 9/800 ≤ ∑ k ∈ Finset.Icc 1 K, nut k := by
    rw [sum_start hK nut]
    have hone : nut 1 = f x := by
      simp [nut, root, weight, Real.rpow_one]
    have htail : -(3/2 : ℝ) * (∑ k ∈ Finset.Icc 2 K, weight k x) ≤
        ∑ k ∈ Finset.Icc 2 K, nut k := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hroot : 2 ≤ root k x := root_two_le (by omega)
        ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk.2).trans hx)
      obtain ⟨hflow, hfhigh⟩ := hf _ hroot
      have hm : (-1 : ℝ) ≤ ↑(ArithmeticFunction.moebius k) := by
        have h := (abs_le.mp (ArithmeticFunction.abs_moebius_le_one (n := k))).1
        exact_mod_cast h
      unfold nut
      refine mul_le_mul_of_nonneg_right ?_ (weight_nonneg k hx0.le)
      exact (by linarith : -(3/2 : ℝ) ≤ (-1 : ℝ) * f (root k x)).trans
        (mul_le_mul_of_nonneg_right hm (by linarith))
    rw [hone]
    linarith [(hf x hx2).1, tail_bound hx]
  have hlog_le : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hi : (9/800 : ℝ) * x⁻¹ ≤ (9/800 : ℝ) / Real.log x := by
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by norm_num) hlog hlog_le
  refine hi.trans ?_
  have hid : ∀ k : ℕ, ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * kernel f k x =
      nut k / Real.log x := by
    intro k
    unfold kernel nut weight
    ring
  simp_rw [hid]
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right hnum hlog.le

theorem partial_delta_lower (f : ℝ → ℝ) (K : ℕ) (a b : ℝ)
    (hf : Measurable f)
    (hf' : ∀ t : ℝ, 2 ≤ t → (1 / 2 : ℝ) ≤ f t ∧ f t ≤ (3/2 : ℝ))
    (hK : 1 ≤ K) (hab : a ≤ b) (ha : (2 : ℝ)^K ≤ a) :
    (9/800 : ℝ) * (Real.log b - Real.log a) ≤ partialSum f K b - partialSum f K a := by
  have ha2 : (2 : ℝ) ≤ a := by
    have h := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hK
    exact (by simpa using h : (2 : ℝ) ≤ (2 : ℝ)^K).trans ha
  have ha0 : 0 < a := by linarith
  have hb0 := ha0.trans_le hab
  have hchange : ∀ k ∈ Finset.Icc 1 K, IntervalIntegrable (kernel f k) volume a b ∧
      pi f (root k b) - pi f (root k a) = ∫ t in a..b, kernel f k t := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact kernel_change f hf hf' hk.1
      ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk.2).trans ha) hab
  let w : ℕ → ℝ → ℝ := fun k t =>
    ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * kernel f k t
  have hw : ∀ k ∈ Finset.Icc 1 K, IntervalIntegrable (w k) volume a b :=
    fun k hk => (hchange k hk).1.const_mul _
  have hsumint : IntervalIntegrable (fun t => ∑ k ∈ Finset.Icc 1 K, w k t) volume a b := by
    convert IntervalIntegrable.sum (Finset.Icc 1 K) hw using 1
    funext t
    simp
  have hinv : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a b := by
    refine (continuousOn_id.inv₀ ?_).intervalIntegrable
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact (ha0.trans_le ht.1).ne'
  have hlower := intervalIntegral.integral_mono_on hab (hinv.const_mul (9/800 : ℝ)) hsumint
    (fun x hx => sum_kernel_lower f hf' hK (ha.trans hx.1))
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 hb0, Real.log_div hb0.ne' ha0.ne',
    intervalIntegral.integral_finsetSum hw] at hlower
  refine hlower.trans_eq ?_
  unfold partialSum
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro k hk
  unfold w
  rw [intervalIntegral.integral_const_mul, ← mul_sub]
  exact congrArg (((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) * ·) (hchange k hk).2.symm

end B03aAnalytic

open Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace B03aCore

def pi (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 2 then 0 else ∫ t in (2 : ℝ)..x, f t / Real.log t

def trunc (f : ℝ → ℝ) (K : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 K, ((ArithmeticFunction.moebius k : ℝ)/(k:ℝ)) *
    pi f (Real.rpow x (1/(k:ℝ)))

def depth (x : ℝ) : ℕ := ⌊Real.logb 2 x⌋₊

def target (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 2 then 0 else trunc f (depth x) x

def band (K : ℕ) : Set ℝ := Set.Icc ((2:ℝ)^K) ((2:ℝ)^(K+1))

def density (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Set.Ici (2:ℝ)).indicator (fun t ↦ f t / Real.log t) x

theorem density_integrable (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ t : ℝ, 2 ≤ t → (1/2:ℝ) ≤ f t ∧ f t ≤ 3/2) :
    ∀ a b : ℝ, IntervalIntegrable (density f) volume a b := by
  intro a b
  rw [intervalIntegrable_iff]
  have hm : Measurable (density f) := (hf.div Real.measurable_log).indicator measurableSet_Ici
  refine IntegrableOn.of_bound (by rw [uIoc,Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
    hm.aestronglyMeasurable (3/2/Real.log 2) (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : 2 ≤ t
  · rw [density, Set.indicator_of_mem ht, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by linarith [(hb t ht).1]) (Real.log_nonneg (by linarith)))]
    have hlog : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
    have hpos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact div_le_div_of_nonneg_left (by norm_num) hpos hlog |>.trans'
      (div_le_div_of_nonneg_right (hb t ht).2 (hpos.le.trans hlog))
  · rw [density, Set.indicator_of_notMem ht, norm_zero]
    positivity

theorem pi_eq_primitive (f : ℝ → ℝ) (x : ℝ) : pi f x = ∫ t in (2:ℝ)..x, density f t := by
  rcases le_or_gt x 2 with hx|hx
  · rw [pi, ite_eq_left hx, intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx]
    have heq : (fun t : ℝ ↦ density f t) =ᵐ[volume.restrict (Ioo x 2)] fun _ ↦ 0 :=
      (ae_restrict_mem measurableSet_Ioo).mono fun _ ht ↦
        Set.indicator_of_notMem (not_le_of_gt ht.2) _
    rw [← restrict_Ioo_eq_restrict_Ioc, integral_congr_ae heq]
    simp
  · rw [pi, ite_eq_right hx.not_ge]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx.le] at ht
    change f t / Real.log t = density f t
    rw [density, Set.indicator_of_mem (show t ∈ Ici (2:ℝ) from ht.1)]

theorem continuous_pi (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ t : ℝ, 2 ≤ t → (1/2:ℝ) ≤ f t ∧ f t ≤ 3/2) : Continuous (pi f) := by
  rw [show pi f = (fun x : ℝ ↦ ∫ t in (2:ℝ)..x, density f t) from funext (pi_eq_primitive f)]
  exact intervalIntegral.continuous_primitive (density_integrable f hf hb) 2

theorem continuous_partial (f : ℝ → ℝ) (K : ℕ) (hf : Measurable f)
    (hb : ∀ t : ℝ, 2 ≤ t → (1/2:ℝ) ≤ f t ∧ f t ≤ 3/2) : Continuous (trunc f K) := by
  refine continuous_finsetSum _ fun k _ ↦ ?_
  exact continuous_const.mul ((continuous_pi f hf hb).comp
    (Real.continuous_rpow_const (by positivity)))

theorem dyadic_root {k : ℕ} (hk : 0 < k) :
    Real.rpow ((2:ℝ)^k) (1/(k:ℝ)) = 2 := by
  change ((2:ℝ)^k) ^ ((1:ℝ)/(k:ℝ)) = 2
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2) k]
  have hn : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [show (k:ℝ)*(1/(k:ℝ)) = 1 by field_simp, Real.rpow_one]

theorem partial_stable (f : ℝ → ℝ) {K L : ℕ} (hKL : K ≤ L) {x : ℝ}
    (hx : 0 ≤ x) (hxK : x ≤ (2:ℝ)^(K+1)) :
    trunc f K x = trunc f L x := by
  unfold trunc
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hKL) ?_
  intro k hk hnk
  have hk1 := (Finset.mem_Icc.mp hk).1
  have hKk : K+1 ≤ k := Nat.succ_le_of_lt (lt_of_not_ge fun h ↦
    hnk (Finset.mem_Icc.2 ⟨hk1,h⟩))
  have hxx : x ≤ (2:ℝ)^k :=
    hxK.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hKk)
  have hr : Real.rpow x (1/(k:ℝ)) ≤ 2 := by
    have h := Real.rpow_le_rpow hx hxx (by positivity : 0 ≤ (1:ℝ)/(k:ℝ))
    change Real.rpow x (1/(k:ℝ)) ≤ Real.rpow ((2:ℝ)^k) (1/(k:ℝ)) at h
    exact h.trans_eq (dyadic_root (Nat.zero_lt_of_lt hk1))
  rw [pi, ite_eq_left hr, mul_zero]

theorem depth_spec {x : ℝ} (hx : 2 ≤ x) :
    1 ≤ depth x ∧ x ∈ band (depth x) := by
  have hx0 : 0 < x := by linarith
  have hp : (1:ℝ) < 2 := by norm_num
  have hlog : (1:ℝ) ≤ Real.logb 2 x := (Real.le_logb_iff_rpow_le hp hx0).2 (by simpa using hx)
  have hd1 : 1 ≤ depth x := (Nat.le_floor_iff' (by decide : (1:ℕ) ≠ 0)).2 hlog
  have hLo := Nat.floor_le (show 0 ≤ Real.logb 2 x by linarith)
  have hHi := Nat.lt_floor_add_one (Real.logb 2 x)
  refine ⟨hd1, ?_,?_⟩
  · have h := (Real.le_logb_iff_rpow_le hp hx0).1 hLo
    simpa [depth] using h
  · have h := (Real.logb_lt_iff_lt_rpow hp hx0).1 hHi
    change x ≤ (2:ℝ) ^ (⌊Real.logb 2 x⌋₊+1)
    rw [← Real.rpow_natCast (2:ℝ) (⌊Real.logb 2 x⌋₊+1)]
    simpa only [Nat.cast_add,Nat.cast_one] using h.le

theorem target_eq_partial (f : ℝ → ℝ) {x : ℝ} (hx : 2 ≤ x)
    (K : ℕ) (hK : x ≤ (2:ℝ)^(K+1)) : target f x = trunc f K x := by
  rw [target, ite_eq_right hx.not_gt]
  rcases le_total (depth x) K with h|h
  · exact partial_stable f h (by linarith) (depth_spec hx).2.2
  · exact (partial_stable f h (by linarith) hK).symm

theorem continuous_target (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ t : ℝ, 2 ≤ t → (1/2:ℝ) ≤ f t ∧ f t ≤ 3/2) :
    ContinuousOn (target f) (Ici 2) := by
  intro x hx
  let K := depth (x+1)
  have hx1 : 2 ≤ x+1 := by have h : 2 ≤ x := hx; linarith
  have hu : x+1 ≤ (2:ℝ)^(K+1) := (depth_spec hx1).2.2
  refine (continuous_partial f K hf hb).continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ hx
  have hlt : x < x+1 := lt_add_of_pos_right x (by norm_num)
  have he : ∀ᶠ y in 𝓝[Ici (2:ℝ)] x, y ∈ Iio (x+1) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)
  filter_upwards [he, self_mem_nhdsWithin] with y hy hy'
  exact target_eq_partial f hy' K (hy.le.trans hu)

theorem target_two (f : ℝ → ℝ) : target f 2 = 0 := by
  rw [target_eq_partial f le_rfl 1 (by norm_num)]
  norm_num [trunc, pi, Real.rpow_one]

end B03aCore


open Set
noncomputable section
namespace B03aCore

theorem pow_boundary (i : ℕ) : (2:ℝ)^i ≤ (2:ℝ)^(i+1) :=
  pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)

theorem one_le_two_pow (i : ℕ) (hi : 1 ≤ i) : (2:ℝ) ≤ (2:ℝ)^i := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
  simpa only [pow_one] using h

theorem monotone_of_bands (g : ℝ → ℝ)
    (hg : ∀ K : ℕ, 1 ≤ K → MonotoneOn g (band K)) : MonotoneOn g (Ici 2) := by
  have chain : Monotone (fun i : ℕ ↦ g ((2:ℝ)^(i+1))) := by
    apply monotone_nat_of_le_succ
    intro i
    exact hg (i+1) (by omega) ⟨le_rfl,pow_boundary (i+1)⟩
      ⟨pow_boundary (i+1),le_rfl⟩ (pow_boundary (i+1))
  intro x hx y hy hxy
  obtain ⟨hx1,hxb⟩ := depth_spec hx
  obtain ⟨hy1,hyb⟩ := depth_spec hy
  have hdep : depth x ≤ depth y :=
    Nat.floor_mono (Real.logb_le_logb_of_le (by norm_num) (by have h : 2 ≤ x := hx; linarith) hxy)
  by_cases he : depth x = depth y
  · exact hg (depth x) hx1 hxb (he ▸ hyb) hxy
  have hstep : depth x+1 ≤ depth y := by omega
  have hleft : g x ≤ g ((2:ℝ)^(depth x+1)) :=
    hg (depth x) hx1 hxb ⟨pow_boundary (depth x),le_rfl⟩ hxb.2
  have hright : g ((2:ℝ)^depth y) ≤ g y :=
    hg (depth y) hy1 ⟨le_rfl,pow_boundary (depth y)⟩ hyb hyb.1
  have hmid : g ((2:ℝ)^(depth x+1)) ≤ g ((2:ℝ)^depth y) := by
    have h := chain (show depth x ≤ depth y-1 by omega)
    simpa only [Nat.sub_add_cancel hy1] using h
  exact hleft.trans (hmid.trans hright)

theorem conclude_of_partial_lower (f : ℝ → ℝ) (hf : Measurable f)
    (hb : ∀ t : ℝ, 2 ≤ t → (1/2:ℝ) ≤ f t ∧ f t ≤ 3/2)
    (hpartial : ∀ K : ℕ, ∀ a b : ℝ, 1 ≤ K → a ≤ b → (2:ℝ)^K ≤ a →
      (9/800)*(Real.log b-Real.log a) ≤ trunc f K b-trunc f K a) :
    ContinuousOn (target f) (Ici 2) ∧ MonotoneOn (target f) (Ici 2) ∧
      target f 2 = 0 ∧ (∀ M : ℝ, ∃ x : ℝ, 2 ≤ x ∧ M ≤ target f x) := by
  let c : ℝ := 9/800
  let g : ℝ → ℝ := fun x ↦ target f x-c*Real.log x
  have hglob : MonotoneOn g (Ici 2) := by
    apply monotone_of_bands
    intro K hK a ha b hb' hab
    have ha2 : 2 ≤ a := (one_le_two_pow K hK).trans ha.1
    have hb2 : 2 ≤ b := ha2.trans hab
    have h := hpartial K a b hK hab ha.1
    dsimp [g,c]
    rw [target_eq_partial f ha2 K ha.2,target_eq_partial f hb2 K hb'.2]
    linarith
  refine ⟨continuous_target f hf hb,?_,target_two f,?_⟩
  · intro a ha b hb' hab
    have ha0 : 0<a := by have h : 2≤a := ha; linarith
    have hlog := Real.log_le_log ha0 hab
    have h := hglob ha hb' hab
    dsimp [g,c] at h
    linarith
  · intro M
    let x : ℝ := Real.exp ((800/9)*|M|+Real.log 2)
    have hExp : Real.exp (Real.log (2:ℝ)) = 2 := Real.exp_log (by norm_num)
    have hx : 2 ≤ x := by
      rw [← hExp]
      apply Real.exp_le_exp.2
      linarith [abs_nonneg M]
    have h := hglob (show (2:ℝ) ∈ Ici (2:ℝ) from mem_Ici.mpr (le_refl (2:ℝ))) (show x ∈ Ici 2 from hx) hx
    dsimp [g,c] at h
    rw [target_two f,show Real.log x = (800/9)*|M|+Real.log 2 from Real.log_exp _] at h
    exact ⟨x,hx,by linarith [le_abs_self M]⟩

end B03aCore

theorem Conjectures.TriangleLogSaving.B03aV2 : ∀ f : ℝ → ℝ,
  Measurable f →
  (∀ t : ℝ, 2 ≤ t → (1 / 2 : ℝ) ≤ f t ∧ f t ≤ (3 / 2 : ℝ)) →
  let Pi : ℝ → ℝ := fun x =>
    if x ≤ 2 then 0 else ∫ t in (2 : ℝ)..x, f t / Real.log t
  let Ftilde : ℝ → ℝ := fun x =>
    if x < 2 then 0
    else ∑ k ∈ Finset.Icc 1 ⌊Real.logb 2 x⌋₊,
      ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ)) *
        Pi (Real.rpow x (1 / (k : ℝ)))
  ContinuousOn Ftilde (Set.Ici 2) ∧
  MonotoneOn Ftilde (Set.Ici 2) ∧
  Ftilde 2 = 0 ∧
  (∀ M : ℝ, ∃ x : ℝ, 2 ≤ x ∧ M ≤ Ftilde x) := by
  intro f hf hb
  exact B03aCore.conclude_of_partial_lower f hf hb (fun K a b hK hab ha =>
    B03aAnalytic.partial_delta_lower f K a b hf hb hK hab ha)
