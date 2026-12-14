import Mathlib
import Conjectures.Goldbach.Hua1938LemmaWeylExponentialSumMoments
import Main
import Conjectures.NegMoments.ExpsumUniformGrhClosure

noncomputable section
open Finset MeasureTheory Filter AnalyticNumberTheory.ExponentialSums
namespace PairQ

def E (n : ℕ) (u : ℝ) := hlWaring_vmvE (n * u)
def F (f : ℕ → ℝ) (X : ℕ) (u : ℝ) := ∑ n ∈ Icc 1 X, (f n : ℂ) * E n u
def W (Y : ℕ) (u : ℝ) := ∑ y ∈ Icc 1 Y, E (y^2) u
def L (n : ℕ) : ℝ := ArithmeticFunction.liouville n

lemma cE (n : ℕ) : Continuous (E n) :=
  hlWaring_continuous_vmvE.comp (by fun_prop : Continuous (fun u : ℝ => (n : ℝ) * u))
lemma cF (f : ℕ → ℝ) (X : ℕ) : Continuous (F f X) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul (cE n)
lemma cW (Y : ℕ) : Continuous (W Y) :=
  continuous_finsetSum _ fun y _ => cE (y^2)
lemma orth (n m : ℕ) :
    (∫ u in (0:ℝ)..1, E n u * star (E m u)) = if n = m then 1 else 0 := by
  have h (u : ℝ) : E n u * star (E m u) = hlWaring_vmvE (((n : ℤ) - m : ℤ) * (u : ℝ)) := by
    unfold E
    rw [hlWaring_star_vmvE, ← hlWaring_vmvE_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  rw [hlWaring_intervalIntegral_vmvE_int]
  simp [sub_eq_zero]

lemma coeff (g : ℕ → ℝ) (N n : ℕ) (hn : n ∈ Icc 1 N) :
    (∫ u in (0:ℝ)..1, E n u * star (F g N u)) = g n := by
  have h (u : ℝ) : E n u * star (F g N u) =
      ∑ m ∈ Icc 1 N, (g m : ℂ) * (E n u * star (E m u)) := by
    simp only [F, star_sum, star_mul, mul_sum]
    apply sum_congr rfl
    intro m _
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, orth]
    simp [hn]
  · intro m _
    exact (continuous_const.mul ((cE n).mul (cE m).star)).intervalIntegrable _ _

lemma parseval (f : ℕ → ℝ) (X : ℕ) :
    (∫ u in (0:ℝ)..1, ‖F f X u‖ ^ 2) = ∑ n ∈ Icc 1 X, f n ^ 2 := by
  have h (u : ℝ) : ((‖F f X u‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Icc 1 X, (f n : ℂ) * (E n u * star (F f X u)) := by
    rw [hlWaring_vmv_norm_sq_eq_mul_star]
    conv_lhs => lhs; unfold F
    simp only [sum_mul, mul_assoc]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum]
  · push_cast
    refine sum_congr rfl fun n hn => ?_
    rw [intervalIntegral.integral_const_mul, coeff f X n hn, pow_two]
  · intro n _
    exact (continuous_const.mul ((cE n).mul (cF f X).star)).intervalIntegrable _ _

lemma shifted (f g : ℕ → ℝ) (X : ℕ) :
    (∫ u in (0:ℝ)..1, F f X u * W X.sqrt u * star (F g (2*X) u)) =
      ((∑ z ∈ (Icc 1 X) ×ˢ (Icc 1 X.sqrt), f z.1 * g (z.1 + z.2^2) : ℝ) : ℂ) := by
  have h (u : ℝ) : F f X u * W X.sqrt u * star (F g (2*X) u) =
      ∑ z ∈ (Icc 1 X) ×ˢ (Icc 1 X.sqrt), (f z.1 : ℂ) *
        (E (z.1 + z.2^2) u * star (F g (2*X) u)) := by
    rw [F, W, sum_product, sum_mul, sum_mul]
    apply sum_congr rfl
    intro x _
    rw [mul_sum, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    simp only [E, Nat.cast_add, add_mul, hlWaring_vmvE_add, mul_assoc]
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum]
  · push_cast
    apply sum_congr rfl
    rintro ⟨x,y⟩ hz
    simp only [mem_product, mem_Icc] at hz
    have hy := (Nat.pow_le_pow_left hz.2.2 2).trans (Nat.sqrt_le' X)
    dsimp only
    rw [intervalIntegral.integral_const_mul, coeff g (2*X) (x+y^2) (mem_Icc.mpr (by omega))]
  · intro z _
    exact (continuous_const.mul ((cE _).mul (cF g (2*X)).star)).intervalIntegrable _ _

lemma energy (f : ℕ → ℝ) (X : ℕ) (hf : ∀ n : ℕ, n ≠ 0 → |f n| ≤ 1) :
    (∫ u in (0:ℝ)..1, ‖F f X u‖ ^ 2) ≤ X := by
  rw [parseval]
  calc
    _ ≤ ∑ _n ∈ Icc 1 X, (1 : ℝ) := by
      refine sum_le_sum fun n hn => ?_
      have h := hf n (Nat.ne_of_gt (mem_Icc.mp hn).1)
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = _ := by simp [Nat.card_Icc]

lemma lBound (n : ℕ) (hn : n ≠ 0) : |L n| ≤ 1 := by
  simp [L, ArithmeticFunction.liouville_apply hn, abs_pow]

lemma young (t a b c : ℝ) (ht : 0 < t) (hb : 0 ≤ b) (h : b ≤ t^13) :
    4*t^21 * (a*c*b) ≤ 2*t^28 * a^2 + t^28 * b^2 + t^26 * c^4 := by
  have h₁ := mul_nonneg (show 0 ≤ 2*t^14 by positivity) (sq_nonneg (t^7*a-b*c))
  have h₂ := sq_nonneg (t^14*b-b*c^2)
  have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb h 2) (show 0 ≤ c^4 by positivity)
  linarith only [h₁,h₂,h₃]

set_option maxHeartbeats 1000000 in
lemma corr (f : ℕ → ℝ) (X : ℕ) (t : ℝ) (ht : 0 < t) (hX : (X : ℝ) = t^16)
    (hf : ∀ n : ℕ, n ≠ 0 → |f n| ≤ 1)
    (hg : ∀ u : ℝ, ‖F L (2*X) u‖ ≤ t^13)
    (hw : (∫ u in (0:ℝ)..1, ‖W X.sqrt u‖ ^ 4) ≤ t^18) :
    |∑ z ∈ (Icc 1 X) ×ˢ (Icc 1 X.sqrt), f z.1 * L (z.1 + z.2^2)| ≤ 2*t^23 := by
  let A := F f X
  let B := F L (2*X)
  let D := W X.sqrt
  have ca : Continuous A := cF _ _
  have cb : Continuous B := cF _ _
  have cd : Continuous D := cW _
  have ia := ((continuous_const (y := 2*t^28)).mul (ca.norm.pow 2)).intervalIntegrable (μ := volume) 0 1
  have ib := ((continuous_const (y := t^28)).mul (cb.norm.pow 2)).intervalIntegrable (μ := volume) 0 1
  have idd := ((continuous_const (y := t^26)).mul (cd.norm.pow 4)).intervalIntegrable (μ := volume) 0 1
  have ea := energy f X hf
  have eb := energy L (2*X) lBound
  push_cast at eb
  rw [hX] at ea eb
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← shifted]
  apply le_of_mul_le_mul_left _ (show 0 < 4*t^21 by positivity)
  calc
    _ ≤ 4*t^21 * ∫ u in (0:ℝ)..1, ‖A u * D u * star (B u)‖ :=
      mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm (by norm_num)) (by positivity)
    _ ≤ ∫ u in (0:ℝ)..1, 2*t^28 * ‖A u‖^2 + t^28 * ‖B u‖^2 + t^26 * ‖D u‖^4 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        (Continuous.intervalIntegrable (by fun_prop) _ _) ((ia.add ib).add idd) ?_
      intro u _
      simp only [norm_mul, norm_star]
      exact young t _ _ _ ht (norm_nonneg _) (hg u)
    _ ≤ _ := by
      have ha : IntervalIntegrable (fun u => 2*t^28 * ‖A u‖^2) volume 0 1 := ia
      have hb : IntervalIntegrable (fun u => t^28 * ‖B u‖^2) volume 0 1 := ib
      have hd : IntervalIntegrable (fun u => t^26 * ‖D u‖^4) volume 0 1 := idd
      have hab : IntervalIntegrable (fun u => 2*t^28 * ‖A u‖^2 + t^28 * ‖B u‖^2) volume 0 1 := ha.add hb
      rw [intervalIntegral.integral_add hab hd, intervalIntegral.integral_add ha hb,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left ea (by positivity))
        (mul_le_mul_of_nonneg_left eb (by positivity)))
        (mul_le_mul_of_nonneg_left hw (by positivity))).trans (by
          nlinarith only [show 0 ≤ t^44 by positivity])

def P (a : Fin 2) (n : ℕ) : ℝ := if n.primeFactorsList.length % 2 = a.val then 1 else 0
def sgn (a : Fin 2) : ℝ := (-1)^a.val

lemma pred_eq (a : Fin 2) (n : ℕ) (hn : n ≠ 0) :
    2*P a n = 1 + sgn a * L n := by
  have hp (k : ℕ) : (-1:ℝ)^k = (-1:ℝ)^(k % 2) := by
    conv_lhs => rw [← Nat.mod_add_div k 2, pow_add, pow_mul]
    norm_num
  simp only [P, L, ArithmeticFunction.liouville_apply hn, ArithmeticFunction.cardFactors_apply,
    Int.cast_pow, Int.cast_neg, Int.cast_one, hp n.primeFactorsList.length, sgn]
  have hm : n.primeFactorsList.length % 2 = 0 ∨ n.primeFactorsList.length % 2 = 1 := by omega
  rcases hm with hm | hm <;> fin_cases a <;> norm_num [hm]

lemma pBound (a : Fin 2) (n : ℕ) (_hn : n ≠ 0) : |P a n| ≤ 1 := by
  unfold P
  split <;> norm_num

def box (X : ℕ) := Icc 1 X ×ˢ Icc 1 X.sqrt
def count (X : ℕ) (a b : Fin 2) : ℝ :=
  ((box X).filter (fun z => z.1.primeFactorsList.length % 2 = a.val ∧
    (z.1+z.2^2).primeFactorsList.length % 2 = b.val)).card

lemma decomp (X : ℕ) (a b : Fin 2) :
    4*count X a b - (box X).card =
      sgn a * (X.sqrt * ∑ x ∈ Icc 1 X, L x) +
      2 * sgn b * ∑ z ∈ box X, P a z.1 * L (z.1+z.2^2) := by
  have hc : count X a b = ∑ z ∈ box X, P a z.1 * P b (z.1+z.2^2) := by
    simp [count, P, ← sum_filter, filter_filter, and_comm]
  have hl : (X.sqrt : ℝ) * ∑ x ∈ Icc 1 X, L x = ∑ z ∈ box X, L z.1 := by
    rw [box, sum_product, mul_sum]
    simp [Nat.card_Icc]
  have hc1 : ((box X).card : ℝ) = ∑ _z ∈ box X, (1:ℝ) := by simp
  rw [hc, hl, hc1]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨x,y⟩ h
  simp only [box, mem_product, mem_Icc] at h
  dsimp only
  linear_combination (pred_eq a x (by omega)) + 2 * P a x * (pred_eq b (x+y^2) (by omega))

lemma sizes (X : ℕ) (t : ℝ) (ht : 1 ≤ t) (hX : (X : ℝ) = t^16) :
    (X.sqrt : ℝ) ≤ t^8 ∧ t^8 ≤ 2*(X.sqrt : ℝ) := by
  have h : (X.sqrt : ℝ)^2 ≤ X := by exact_mod_cast Nat.sqrt_le' X
  have h' : (X : ℝ) < ((X.sqrt : ℝ) + 1)^2 := by exact_mod_cast Nat.lt_succ_sqrt' X
  have ht' : 1 ≤ t^8 := one_le_pow₀ ht
  rw [hX, show t^16 = (t^8)^2 by ring] at h h'
  have hy : 1 ≤ X.sqrt := by
    by_contra! hh
    rw [show X.sqrt = 0 by omega, Nat.cast_zero] at h'
    nlinarith
  have hy' : (1:ℝ) ≤ X.sqrt := by exact_mod_cast hy
  constructor <;> nlinarith

lemma marginal (X : ℕ) (t : ℝ) (h : ∀ u : ℝ, ‖F L X u‖ ≤ t^13) :
    |∑ x ∈ Icc 1 X, L x| ≤ t^13 := by
  have h0 : F L X 0 = ((∑ x ∈ Icc 1 X, L x : ℝ) : ℂ) := by
    simp [F, E, AnalyticNumberTheory.ExponentialSums.hlWaring_vmvE_zero]
  simpa only [h0, Complex.norm_real, Real.norm_eq_abs] using h 0

set_option maxHeartbeats 800000 in
lemma finish (X : ℕ) (t : ℝ) (ht : 1 ≤ t) (hX : (X : ℝ) = t^16)
    (hL : 0 < Real.log (Real.log X)) (hLt : Real.log (Real.log X) ≤ t)
    (hg1 : ∀ u : ℝ, ‖F L X u‖ ≤ t^13)
    (hg2 : ∀ u : ℝ, ‖F L (2*X) u‖ ≤ t^13)
    (hw : (∫ u in (0:ℝ)..1, ‖W X.sqrt u‖ ^ 4) ≤ t^18) (a b : Fin 2) :
    |count X a b / (box X).card - 1/4| ≤ 3 / Real.log (Real.log X) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  obtain ⟨hy,hy'⟩ := sizes X t ht hX
  have H := corr (P a) X t ht0 hX (pBound a) hg2 hw
  have hcard : ((box X).card : ℝ) = t^16 * X.sqrt := by
    simp [box, Nat.card_Icc, hX]
  have hsize : t^24 ≤ 2*((box X).card : ℝ) := by
    rw [hcard]
    linarith only [mul_le_mul_of_nonneg_left hy' (show 0 ≤ t^16 by positivity)]
  have hc : (0:ℝ) < (box X).card := by linarith [show 0 < t^24 by positivity]
  have hsum : |4*count X a b - (box X).card| ≤ 5*t^23 := by
    rw [decomp]
    apply (abs_add_le _ _).trans
    have hs (i : Fin 2) : |sgn i| = 1 := by simp [sgn, abs_pow]
    rw [abs_mul, hs, one_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_mul,
      abs_mul (2:ℝ), hs, mul_one, abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hm := mul_le_mul hy (marginal X t hg1) (abs_nonneg _) (by positivity)
    change |∑ z ∈ box X, P a z.1 * L (z.1 + z.2^2)| ≤ 2*t^23 at H
    linarith only [hm,H,pow_le_pow_right₀ ht (show 21 ≤ 23 by decide)]
  rw [show count X a b / (box X).card - 1/4 =
      (4*count X a b - (box X).card)/(4*(box X).card) by field_simp,
    abs_div, abs_of_pos (by positivity : (0:ℝ)<4*(box X).card)]
  apply (div_le_div_iff₀ (by positivity) hL).mpr
  have he := mul_le_mul hsum hLt hL.le (by positivity)
  linarith only [he,hsize,hc]

lemma fourth :
    ∃ D : ℝ, 0 < D ∧ ∀ X : ℕ, 1 ≤ X → ∀ t : ℝ, 1 ≤ t → (X : ℝ) = t^16 → D ≤ t →
      (∫ u in (0:ℝ)..1, ‖W X.sqrt u‖ ^ 4) ≤ t^18 := by
  obtain ⟨D,hD,h⟩ := Conjectures.Goldbach.Hua1938LemmaWeylExponentialSumMoments
    2 2 (by decide) le_rfl (1/8) (by norm_num)
  refine ⟨D,hD,?_⟩
  intro X hX t ht htX hDt
  have hY : 1 ≤ X.sqrt := Nat.le_sqrt.mpr (by simpa)
  have hx := h X.sqrt hY
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)] at hx
  have he : (∫ u in (0:ℝ)..1, ‖W X.sqrt u‖ ^ 4) ≤ D * (X.sqrt : ℝ)^(17/8 : ℝ) := by
    norm_num at hx
    simpa only [W, E, AnalyticNumberTheory.ExponentialSums.hlWaring_vmvE, Nat.cast_pow,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, mul_assoc,
      mul_comm, mul_left_comm] using hx
  apply he.trans
  calc
    _ ≤ t * (t^8)^(17/8 : ℝ) := mul_le_mul hDt
      (Real.rpow_le_rpow (by positivity) (sizes X t ht htX).1 (by norm_num))
      (by positivity) (by linarith)
    _ = t^18 := by
      rw [← Real.rpow_natCast_mul (by linarith : 0 ≤ t),
        show ((8:ℕ):ℝ) * (17/8) = ((17:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      ring

def Estimate (C : ℝ) (M : ℕ) :=
  ∀ u : ℝ, ‖F L M u‖ ≤ C * (M : ℝ)^(3/4 : ℝ) * (Real.log M)^(3/4 : ℝ)

lemma growth (C D : ℝ) (hC : 0 < C) :
    ∀ᶠ X : ℕ in atTop, ∃ t : ℝ, 1 ≤ t ∧ (X : ℝ) = t^16 ∧ D ≤ t ∧
      0 < Real.log (Real.log X) ∧ Real.log (Real.log X) ≤ t ∧
      ∀ M : ℕ, X ≤ M → M ≤ 2*X → Estimate C M → ∀ u : ℝ, ‖F L M u‖ ≤ t^13 := by
  let K := 4*C+1
  have hK : 0 < K := by unfold K; positivity
  have he := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1/16)).bound
    (show 0 < K⁻¹ by positivity)
  have hT := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he, hT.eventually (eventually_ge_atTop D),
    hT.eventually (eventually_ge_atTop 1),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 1),
    eventually_ge_atTop 2] with X h hd ht hl hX
  let t := (X:ℝ)^(1/16 : ℝ)
  change 1 ≤ t at ht
  change 1 < Real.log X at hl
  have ht0 : 0 < t := by linarith
  have hl0 : 0 < Real.log X := by linarith
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have eq : (X:ℝ) = t^16 := by
    unfold t
    rw [← Real.rpow_mul_natCast hX0.le, show (1/16:ℝ)*((16:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]
  have hsmall : K * Real.log X ≤ t := by
    apply (le_inv_mul_iff₀ hK).mp
    simpa only [Real.rpow_one, Real.norm_of_nonneg hl0.le,
      Real.norm_of_nonneg ht0.le, t] using h
  refine ⟨t,ht,eq,hd,Real.log_pos hl,(Real.log_le_self hl0.le).trans ?_,?_⟩
  · unfold K at hsmall
    nlinarith
  intro M hm hm' hM u
  have hm1 : (X:ℝ) ≤ M := by exact_mod_cast hm
  have hm2 : (M:ℝ) ≤ 2*X := by exact_mod_cast hm'
  have hlog1 := hl.le.trans (Real.log_le_log hX0 hm1)
  have hlog2 : Real.log M ≤ 2 * Real.log X := by
    apply (Real.log_le_log (hX0.trans_le hm1) hm2).trans
    rw [Real.log_mul (by norm_num) hX0.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ X by exact_mod_cast hX)]
  have hp : (M : ℝ)^(3/4 : ℝ) ≤ 2*t^12 := by
    apply (Real.rpow_le_rpow (by positivity) hm2 (by norm_num : (0:ℝ)≤3/4)).trans
    rw [Real.mul_rpow (by norm_num) hX0.le, eq, ← Real.rpow_natCast_mul ht0.le,
      show ((16:ℕ):ℝ)*(3/4) = ((12:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)) (by positivity)
  apply (hM u).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hp hC.le)
    ((Real.rpow_le_self_of_one_le hlog1 (by norm_num : (3/4:ℝ)≤1)).trans hlog2)
    (Real.rpow_nonneg (by linarith) _) (by positivity)).trans
  have h4 : 4*C * Real.log X ≤ t := by unfold K at hsmall; nlinarith
  linarith only [mul_le_mul_of_nonneg_right h4 (show 0 ≤ t^12 by positivity)]

lemma estimateEventually : ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℕ in atTop, Estimate C M := by
  obtain ⟨C,x₀,hC,_,H⟩ := 
    Conjectures.NegMoments.ExpsumUniformGrhClosure LFunction_eq_zero_re
  refine ⟨C,hC,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x₀)] with M hM
  intro u
  have he := (H M u hM).2
  rw [Nat.floor_natCast] at he
  simpa only [F,L,E,AnalyticNumberTheory.ExponentialSums.hlWaring_vmvE, mul_comm, mul_left_comm,
    mul_assoc] using he

end PairQ
end

open PairQ

theorem Conjectures.Goldbach.Anon07Parity : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    let S := (Finset.Icc 1 X) ×ˢ (Finset.Icc 1 (Nat.sqrt X))
    let L := Real.log (Real.log X)
    ∀ a b : Fin 2, |((((S.filter (fun z => z.1.primeFactorsList.length % 2 = a.val ∧ (z.1+z.2^2).primeFactorsList.length % 2 = b.val)).card : ℝ)/S.card) - 1/4)| ≤ C / L) := by
  classical
  obtain ⟨D,hD,hw⟩ := fourth
  obtain ⟨C,hC,h⟩ := estimateEventually
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp h
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp (growth C D hC)
  refine ⟨3,by norm_num,max 1 (max N B),?_⟩
  intro X hX
  obtain ⟨t,ht,htX,hd,hl,hlt,hs⟩ := hB X (by omega)
  exact finish X t ht htX hl hlt (hs X le_rfl (by omega) (hN X (by omega)))
    (hs (2*X) (by omega) le_rfl (hN (2*X) (by omega))) (hw X (by omega) t ht htX hd)
