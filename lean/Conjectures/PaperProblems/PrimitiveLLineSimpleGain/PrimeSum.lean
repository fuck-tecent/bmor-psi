import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi

noncomputable section

open Real Finset MeasureTheory ArithmeticFunction
open scoped BigOperators

namespace Conjectures.PaperProblems.PrimitiveLLineSimpleGain.PrimeSum

/-- Weight on the Dirichlet-series side of the quartic-decay Montgomery explicit formula. -/
def dirWeight (x : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else if (n : ℝ) ≤ x then
    (1 / 2 : ℝ) * ((n : ℝ) / x) / Real.sqrt n - (1 / 4 : ℝ) * ((n : ℝ) / x) ^ 2 / Real.sqrt n
  else
    (1 / 2 : ℝ) * (x / (n : ℝ)) / Real.sqrt n - (1 / 4 : ℝ) * (x / (n : ℝ)) ^ 2 / Real.sqrt n

/-- Unsigned Dirichlet coefficient Lambda(n) * dirWeight(x, n). -/
def dirCoeff (x : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * dirWeight x n

lemma dirWeight_zero (x : ℝ) : dirWeight x 0 = 0 := by simp [dirWeight]

lemma dirCoeff_zero (x : ℝ) : dirCoeff x 0 = 0 := by simp [dirCoeff, dirWeight]

lemma dirWeight_nonneg {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 ≤ dirWeight x n := by
  unfold dirWeight
  split_ifs with h0 hle
  · exact le_rfl
  · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hu0 : 0 ≤ (n : ℝ) / x := div_nonneg hn.le hx.le
    have hu1 : (n : ℝ) / x ≤ 1 := (div_le_one hx).mpr hle
    have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hq : 0 ≤ ((1 / 2 : ℝ) * ((n : ℝ) / x) - (1 / 4 : ℝ) * ((n : ℝ) / x) ^ 2) / Real.sqrt n :=
      div_nonneg (by nlinarith) hs
    linarith [sub_div ((1 / 2 : ℝ) * ((n : ℝ) / x)) ((1 / 4 : ℝ) * ((n : ℝ) / x) ^ 2) (Real.sqrt n)]
  · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hgt : x < (n : ℝ) := lt_of_not_ge hle
    have hu0 : 0 ≤ x / (n : ℝ) := div_nonneg hx.le hn.le
    have hu1 : x / (n : ℝ) ≤ 1 := (div_le_one hn).mpr hgt.le
    have hs : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hq : 0 ≤ ((1 / 2 : ℝ) * (x / (n : ℝ)) - (1 / 4 : ℝ) * (x / (n : ℝ)) ^ 2) / Real.sqrt n :=
      div_nonneg (by nlinarith) hs
    linarith [sub_div ((1 / 2 : ℝ) * (x / (n : ℝ))) ((1 / 4 : ℝ) * (x / (n : ℝ)) ^ 2) (Real.sqrt n)]

lemma dirCoeff_nonneg {x : ℝ} (hx : 0 < x) (n : ℕ) : 0 ≤ dirCoeff x n :=
  mul_nonneg vonMangoldt_nonneg (dirWeight_nonneg hx n)

lemma dirWeight_le_of_le {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) (hle : (n : ℝ) ≤ x) :
    dirWeight x n ≤ (1 / 2 : ℝ) * Real.sqrt n / x := by
  have h0 : n ≠ 0 := by omega
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnp
  unfold dirWeight
  rw [ite_eq_right h0, ite_eq_left hle]
  have hsub : 0 ≤ (1 / 4 : ℝ) * ((n : ℝ) / x) ^ 2 / Real.sqrt n := by positivity
  have h1 : (1 / 2 : ℝ) * ((n : ℝ) / x) / Real.sqrt n = (1 / 2 : ℝ) * Real.sqrt n / x := by
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hnp.le
    field_simp [hs.ne', hx.ne']
    linarith [hsq]
  linarith

lemma dirWeight_le_of_gt {x : ℝ} (hx : 0 < x) {n : ℕ} (hgt : x < (n : ℝ)) :
    dirWeight x n ≤ (1 / 2 : ℝ) * x / ((n : ℝ) * Real.sqrt n) := by
  have hnp : (0 : ℝ) < n := lt_trans hx hgt
  have h0 : n ≠ 0 := by intro h; subst h; simp at hnp
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnp
  unfold dirWeight
  rw [ite_eq_right h0, ite_eq_right (not_le_of_gt hgt)]
  have hsub : 0 ≤ (1 / 4 : ℝ) * (x / (n : ℝ)) ^ 2 / Real.sqrt n := by positivity
  have h1 : (1 / 2 : ℝ) * (x / (n : ℝ)) / Real.sqrt n = (1 / 2 : ℝ) * x / ((n : ℝ) * Real.sqrt n) := by
    field_simp [hnp.ne', hs.ne']
  linarith

lemma dirWeight_sq_of_le {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 1 ≤ n) (hle : (n : ℝ) ≤ x) :
    (dirWeight x n) ^ 2 =
      (1 / 4 : ℝ) * x⁻¹ ^ 2 * (n : ℝ) - (1 / 4 : ℝ) * x⁻¹ ^ 3 * (n : ℝ) ^ 2 +
        (1 / 16 : ℝ) * x⁻¹ ^ 4 * (n : ℝ) ^ 3 := by
  have h0 : n ≠ 0 := by omega
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hnp.le
  unfold dirWeight
  rw [ite_eq_right h0, ite_eq_left hle]
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnp).ne'
  have hxne : x ≠ 0 := hx.ne'
  field_simp [hs, hxne]
  nlinarith [hsq]

lemma dirWeight_sq_of_gt {x : ℝ} (hx : 0 < x) {n : ℕ} (hgt : x < (n : ℝ)) :
    (dirWeight x n) ^ 2 =
      (1 / 4 : ℝ) * x ^ 2 * ((n : ℝ) ^ 3)⁻¹ - (1 / 4 : ℝ) * x ^ 3 * ((n : ℝ) ^ 4)⁻¹ +
        (1 / 16 : ℝ) * x ^ 4 * ((n : ℝ) ^ 5)⁻¹ := by
  have hnp : (0 : ℝ) < n := lt_trans hx hgt
  have h0 : n ≠ 0 := by intro h; subst h; simp at hnp
  have hsq : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt hnp.le
  unfold dirWeight
  rw [ite_eq_right h0, ite_eq_right (not_le_of_gt hgt)]
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnp).ne'
  field_simp [hs, hnp.ne']
  nlinarith [hsq]

/-! ### Elementary growth and RH Chebyshev bounds -/

private lemma sum_Icc_one_eq_Icc_zero {g : ℕ → ℝ} (hg0 : g 0 = 0) (m : ℕ) :
    (∑ n ∈ Finset.Icc 1 m, g n) = ∑ n ∈ Finset.Icc 0 m, g n := by
  refine Finset.sum_subset (Finset.Icc_subset_Icc_left (Nat.zero_le 1)) fun n hn hnot => ?_
  simp only [Finset.mem_Icc] at hn hnot
  have : n = 0 := by omega
  subst this
  exact hg0

lemma log_le_rpow_div_pos {t α : ℝ} (ht : 1 ≤ t) (hα : 0 < α) :
    Real.log t ≤ t ^ α / α := by
  have ht0 : 0 < t := by linarith
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 α)
  rw [Real.log_rpow ht0] at h1
  rw [le_div_iff₀ hα]
  linarith

lemma psi_eq_sum_Icc (t : ℝ) :
    Chebyshev.psi t = ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n := by
  have hrng : Finset.Ioc 0 ⌊t⌋₊ = Finset.Icc 1 ⌊t⌋₊ := by
    ext n; simp [Nat.succ_le_iff]
  rw [Chebyshev.psi, hrng]

lemma psi_eq_sum_Icc_zero (t : ℝ) :
    Chebyshev.psi t = ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n := by
  rw [psi_eq_sum_Icc, sum_Icc_one_eq_Icc_zero ArithmeticFunction.map_zero]

private lemma psi_measurable : Measurable Chebyshev.psi := by
  have h : Chebyshev.psi = fun t => ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n :=
    funext psi_eq_sum_Icc
  rw [h]
  have hd : Measurable (fun m : ℕ => ∑ n ∈ Finset.Icc 1 m, ArithmeticFunction.vonMangoldt n) :=
    measurable_from_top
  exact hd.comp (by fun_prop)

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

private lemma psi_le_six_mul {t : ℝ} (ht : 0 ≤ t) : Chebyshev.psi t ≤ 6 * t := by
  have h1 := Chebyshev.psi_le_const_mul_self ht
  nlinarith [log_four_le_two]

lemma psi_sub_self_le_rpow
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → |Chebyshev.psi t - t| ≤ C * (t ^ (3 / 4 : ℝ) + 1) := by
  refine ⟨600, by norm_num, fun t ht => ?_⟩
  by_cases h73 : (73.2 : ℝ) ≤ t
  · have hsch := Conjectures.Goldbach.RhSchoenfeldPsi hRH t h73
    rw [← psi_eq_sum_Icc] at hsch
    have ht1 : 1 ≤ t := by linarith
    have hlog : Real.log t ≤ 8 * t ^ (1 / 8 : ℝ) := by
      have := log_le_rpow_div_pos ht1 (by norm_num : (0 : ℝ) < 1 / 8)
      linarith
    have hlog2 : Real.log t ^ 2 ≤ 64 * t ^ (1 / 4 : ℝ) := by
      have hsq := pow_le_pow_left₀ (Real.log_nonneg ht1) hlog 2
      have hr : (t ^ (1 / 8 : ℝ)) ^ 2 = t ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
        norm_num
      nlinarith
    have hprod : Real.sqrt t * Real.log t ^ 2 ≤ 64 * t ^ (3 / 4 : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hlog2 (Real.sqrt_nonneg t)
      rw [Real.sqrt_eq_rpow] at hm ⊢
      have hr : t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ) = t ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_add (by linarith)]
        norm_num
      linarith [show t ^ (1 / 2 : ℝ) * (64 * t ^ (1 / 4 : ℝ)) = 64 * (t ^ (1 / 2 : ℝ) * t ^ (1 / 4 : ℝ)) by ring, hr]
    have h8pi : (24 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
    have hdiv : Real.sqrt t * Real.log t ^ 2 / (8 * Real.pi) ≤ 3 * t ^ (3 / 4 : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.rpow_nonneg ht (3 / 4 : ℝ)]
    linarith [Real.rpow_nonneg ht (3 / 4 : ℝ)]
  · have hlt : t < 73.2 := lt_of_not_ge h73
    have hpsi_bd : Chebyshev.psi t ≤ 6 * 73.2 := (psi_le_six_mul ht).trans (by linarith)
    have habs : |Chebyshev.psi t - t| ≤ Chebyshev.psi t + t := by
      rw [abs_le]; constructor <;> linarith [Chebyshev.psi_nonneg t]
    linarith [Real.rpow_nonneg ht (3 / 4 : ℝ)]

lemma psi_sub_theta_le_rpow {t : ℝ} (ht : 1 ≤ t) :
    Chebyshev.psi t - Chebyshev.theta t ≤ 16 * t ^ (5 / 8 : ℝ) := by
  have h1 := Chebyshev.psi_sub_theta_le ht
  have hlog : Real.log t ≤ 8 * t ^ (1 / 8 : ℝ) := by
    have := log_le_rpow_div_pos ht (by norm_num : (0 : ℝ) < 1 / 8)
    linarith
  have hm := mul_le_mul_of_nonneg_left hlog (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Real.sqrt_nonneg t))
  rw [Real.sqrt_eq_rpow] at h1 hm
  have hr : t ^ (1 / 2 : ℝ) * t ^ (1 / 8 : ℝ) = t ^ (5 / 8 : ℝ) := by
    rw [← Real.rpow_add (by linarith)]
    norm_num
  linarith [show 2 * t ^ (1 / 2 : ℝ) * (8 * t ^ (1 / 8 : ℝ)) = 16 * (t ^ (1 / 2 : ℝ) * t ^ (1 / 8 : ℝ)) by ring, hr]

/-! ### Derivatives and elementary integrals for Abel summation -/

private lemma hasDerivAt_pow_mul_log {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => u ^ k * Real.log u)
      ((k : ℝ) * t ^ (k - 1) * Real.log t + t ^ (k - 1)) t := by
  have h1 : HasDerivAt (fun u : ℝ => u ^ k) ((k : ℝ) * t ^ (k - 1)) t := hasDerivAt_pow k t
  have h2 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
  refine (h1.mul h2).congr_deriv ?_
  have htk : t ^ k = t ^ (k - 1) * t := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [htk]
  field_simp [ht.ne']

private lemma hasDerivAt_inv_pow_mul_log {k : ℕ} (hk : 1 ≤ k) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ => (u ^ k)⁻¹ * Real.log u)
      (-((k : ℝ) * (t ^ (k + 1))⁻¹ * Real.log t) + (t ^ (k + 1))⁻¹) t := by
  have hpow : HasDerivAt (fun u : ℝ => u ^ k) ((k : ℝ) * t ^ (k - 1)) t := hasDerivAt_pow k t
  have hinv : HasDerivAt (fun u : ℝ => (u ^ k)⁻¹) (-((k : ℝ) * t ^ (k - 1)) / (t ^ k) ^ 2) t :=
    hpow.inv (pow_ne_zero k ht.ne')
  have hlog : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.ne'
  refine (hinv.mul hlog).congr_deriv ?_
  have htk : t ^ k = t ^ (k - 1) * t := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
  rw [pow_succ, htk]
  field_simp [ht.ne']
  rw [pow_succ, htk]
  ring

private lemma integral_pow_mul_log_eq (k : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, t ^ k * Real.log t) =
      b ^ (k + 1) / (k + 1 : ℝ) * (Real.log b - 1 / (k + 1 : ℝ)) -
        a ^ (k + 1) / (k + 1 : ℝ) * (Real.log a - 1 / (k + 1 : ℝ)) := by
  let F : ℝ → ℝ := fun u => u ^ (k + 1) / (k + 1 : ℝ) * (Real.log u - 1 / (k + 1 : ℝ))
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt F (t ^ k * Real.log t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have h1 : HasDerivAt (fun u : ℝ => u ^ (k + 1) / (k + 1 : ℝ)) (t ^ k) t := by
      have := (hasDerivAt_pow (k + 1) t).div_const (k + 1 : ℝ)
      refine this.congr_deriv ?_
      simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      field_simp [hk]
    have h2 : HasDerivAt (fun u : ℝ => Real.log u - 1 / (k + 1 : ℝ)) t⁻¹ t :=
      (Real.hasDerivAt_log ht0.ne').sub_const _
    refine (h1.mul h2).congr_deriv ?_
    rw [pow_succ]
    field_simp [hk, ht0.ne']
    ring
  have hint : IntervalIntegrable (fun t : ℝ => t ^ k * Real.log t) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le ha ht.1).ne'
    fun_prop (disch := assumption)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint

private lemma integral_inv_pow_mul_log_eq {k : ℕ} (hk2 : 2 ≤ k) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (t ^ k)⁻¹ * Real.log t) =
      -((b ^ (k - 1))⁻¹ / (k - 1 : ℝ) * (Real.log b + 1 / (k - 1 : ℝ))) +
        (a ^ (k - 1))⁻¹ / (k - 1 : ℝ) * (Real.log a + 1 / (k - 1 : ℝ)) := by
  let m : ℕ := k - 1
  have hm : 1 ≤ m := by omega
  have hmk : m + 1 = k := by omega
  have hmR : (m : ℝ) = (k - 1 : ℝ) := by simp [m, Nat.cast_sub (show 1 ≤ k by omega)]
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F : ℝ → ℝ := fun u => -((u ^ m)⁻¹ / (m : ℝ) * (Real.log u + 1 / (m : ℝ)))
  have hd : ∀ t ∈ Set.uIcc a b, HasDerivAt F ((t ^ k)⁻¹ * Real.log t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
    have hpow : HasDerivAt (fun u : ℝ => u ^ m) ((m : ℝ) * t ^ (m - 1)) t := hasDerivAt_pow m t
    have hinv : HasDerivAt (fun u : ℝ => (u ^ m)⁻¹ / (m : ℝ))
        (-((m : ℝ) * t ^ (m - 1)) / (t ^ m) ^ 2 / (m : ℝ)) t :=
      (hpow.inv (pow_ne_zero m ht0.ne')).div_const (m : ℝ)
    have hlog : HasDerivAt (fun u : ℝ => Real.log u + 1 / (m : ℝ)) t⁻¹ t :=
      (Real.hasDerivAt_log ht0.ne').add_const _
    refine (hinv.mul hlog).neg.congr_deriv ?_
    have htk : t ^ k = t ^ m * t := by rw [← pow_succ, hmk]
    have htm : t ^ m = t ^ (m - 1) * t := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    rw [htk]
    field_simp [hmne, ht0.ne']
    rw [htm]
    ring
  have hint : IntervalIntegrable (fun t : ℝ => (t ^ k)⁻¹ * Real.log t) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le ha ht.1).ne'
    have hpow0 : t ^ k ≠ 0 := pow_ne_zero k ht0
    fun_prop (disch := assumption)
  have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
  dsimp [F] at hres
  rw [hmR] at hres
  linarith

private lemma integral_rpow_Ioc_pos {p a b : ℝ} (hp : p ≠ -1) (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in Set.Ioc a b, t ^ p) = (b ^ (p + 1) - a ^ (p + 1)) / (p + 1) := by
  rw [← intervalIntegral.integral_of_le hab]
  apply integral_rpow
  right
  exact ⟨hp, fun h0 => by
    rw [Set.uIcc_of_le hab] at h0
    linarith [h0.1]⟩

/-! ### Abel summation for positive powers times log -/

private lemma ibp_deriv_mul_id {f df : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (df t) t)
    (hdf : ContinuousOn df (Set.Icc a b)) (hf : ContinuousOn f (Set.Icc a b)) :
    (∫ t in Set.Ioc a b, df t * t) = f b * b - f a * a - ∫ t in a..b, f t := by
  rw [← intervalIntegral.integral_of_le hab]
  have h1 : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun u : ℝ => f u * u) (df t * t + f t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    simpa only [mul_one] using (hd t ht).fun_mul (hasDerivAt_id' t)
  have hi_df : IntervalIntegrable (fun t : ℝ => df t * t) volume a b :=
    (hdf.mul continuousOn_id).intervalIntegrable_of_Icc hab
  have hi_f : IntervalIntegrable f volume a b := hf.intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt h1 (hi_df.add hi_f)
  rw [intervalIntegral.integral_add hi_df hi_f] at hftc
  linarith

private lemma abel_pow_identity {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 2 ≤ x) :
    let f : ℝ → ℝ := fun u => u ^ k * Real.log u
    let df : ℝ → ℝ := fun u => (k : ℝ) * u ^ (k - 1) * Real.log u + u ^ (k - 1)
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ k * Real.log n * ArithmeticFunction.vonMangoldt n) -
      x ^ (k + 1) / (k + 1 : ℝ) * Real.log x =
    f x * (Chebyshev.psi x - x) -
      (∫ t in Set.Ioc (2 : ℝ) x, df t * (Chebyshev.psi t - t)) +
      (f 2 * 2 - x ^ (k + 1) / ((k + 1 : ℝ) ^ 2) -
        (2 : ℝ) ^ (k + 1) / (k + 1 : ℝ) * (Real.log 2 - 1 / (k + 1 : ℝ))) := by
  intro f df
  have hd : ∀ t ∈ Set.Icc (2 : ℝ) x, HasDerivAt f (df t) t := fun t ht =>
    hasDerivAt_pow_mul_log hk (by linarith [ht.1])
  have hdeq : ∀ t ∈ Set.Icc (2 : ℝ) x, deriv f t = df t := fun t ht => (hd t ht).deriv
  have hdf_cont : ContinuousOn df (Set.Icc (2 : ℝ) x) := by
    intro t ht; have ht0 : t ≠ 0 := by linarith [ht.1]
    dsimp [df]; fun_prop (disch := assumption)
  have hf_cont : ContinuousOn f (Set.Icc (2 : ℝ) x) := by
    intro t ht; have ht0 : t ≠ 0 := by linarith [ht.1]
    dsimp [f]; fun_prop (disch := assumption)
  have hf_int : IntegrableOn (deriv f) (Set.Icc (2 : ℝ) x) :=
    (hdf_cont.congr (fun t ht => hdeq t ht)).integrableOn_Icc
  have habel := sum_mul_eq_sub_integral_mul₁ (f := f) (c := ArithmeticFunction.vonMangoldt)
    ArithmeticFunction.map_zero vonMangoldt_apply_one x
    (fun t ht => (hd t ht).differentiableAt) hf_int
  have hsum_eq : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ k * Real.log n * ArithmeticFunction.vonMangoldt n) =
      ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, f n * ArithmeticFunction.vonMangoldt n :=
    sum_Icc_one_eq_Icc_zero (by simp) ⌊x⌋₊
  have hi_t : IntegrableOn (fun t : ℝ => df t * t) (Set.Ioc (2 : ℝ) x) :=
    (hdf_cont.mul continuousOn_id).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi_err : IntegrableOn (fun t : ℝ => df t * (Chebyshev.psi t - t)) (Set.Ioc (2 : ℝ) x) := by
    have hdf_m : Measurable df := by dsimp [df]; fun_prop
    refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
      (hdf_m.mul (psi_measurable.sub measurable_id)).aestronglyMeasurable
      (M := ((k : ℝ) * x ^ (k - 1) * Real.log x + x ^ (k - 1)) * (7 * x)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have ht1 : 1 ≤ t := by linarith [ht.1]
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hdf_nn : 0 ≤ df t := by dsimp [df]; positivity
    have hdf_le : df t ≤ (k : ℝ) * x ^ (k - 1) * Real.log x + x ^ (k - 1) := by
      dsimp [df]
      have h1 : t ^ (k - 1) ≤ x ^ (k - 1) := pow_le_pow_left₀ ht0 ht.2 (k - 1)
      have h2 : Real.log t ≤ Real.log x := Real.log_le_log (by linarith) ht.2
      have h3 : t ^ (k - 1) * Real.log t ≤ x ^ (k - 1) * Real.log x :=
        mul_le_mul h1 h2 hlog_nn (by positivity)
      have h4 : (k : ℝ) * (t ^ (k - 1) * Real.log t) ≤ (k : ℝ) * (x ^ (k - 1) * Real.log x) :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg k)
      linarith
    have hpsi_bd : |Chebyshev.psi t - t| ≤ 7 * x := by
      have h6 := psi_le_six_mul ht0
      rw [abs_le]; constructor <;> linarith [Chebyshev.psi_nonneg t, ht.2]
    rw [abs_of_nonneg hdf_nn]
    exact mul_le_mul hdf_le hpsi_bd (abs_nonneg _) (by positivity)
  have hsplit : (∫ t in Set.Ioc (2 : ℝ) x, deriv f t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) =
      (∫ t in Set.Ioc (2 : ℝ) x, df t * t) + (∫ t in Set.Ioc (2 : ℝ) x, df t * (Chebyshev.psi t - t)) := by
    rw [← integral_add hi_t hi_err]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [hdeq t (Set.Ioc_subset_Icc_self ht), ← psi_eq_sum_Icc_zero]
    ring
  rw [hsum_eq, habel, ← psi_eq_sum_Icc_zero, hsplit,
    ibp_deriv_mul_id hx hd hdf_cont hf_cont, integral_pow_mul_log_eq k (by norm_num) hx]
  have hk1ne : (k + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hk1ne]; ring

private lemma abel_pow_err_integral {Cψ : ℝ} (hCψ : 0 < Cψ)
    (hψ : ∀ t : ℝ, 0 ≤ t → |Chebyshev.psi t - t| ≤ Cψ * (t ^ (3 / 4 : ℝ) + 1))
    {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 2 ≤ x) :
    let df : ℝ → ℝ := fun u => (k : ℝ) * u ^ (k - 1) * Real.log u + u ^ (k - 1)
    |∫ t in Set.Ioc (2 : ℝ) x, df t * (Chebyshev.psi t - t)| ≤
      Cψ * (16 * (k : ℝ) + 4) * x ^ (k + 1) := by
  intro df
  have hmaj : ∀ t ∈ Set.Ioc (2 : ℝ) x,
      ‖df t * (Chebyshev.psi t - t)‖ ≤ 2 * Cψ * (4 * (k : ℝ) + 1) * t ^ (k : ℝ) := by
    intro t ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have ht1 : 1 ≤ t := by linarith [ht.1]
    have ht0 : 0 < t := by linarith [ht.1]
    have hlogt : Real.log t ≤ 4 * t ^ (1 / 4 : ℝ) := by
      have := log_le_rpow_div_pos ht1 (by norm_num : (0 : ℝ) < 1 / 4); linarith
    have ht14 : (1 : ℝ) ≤ t ^ (1 / 4 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
    have ht34 : t ^ (3 / 4 : ℝ) + 1 ≤ 2 * t ^ (3 / 4 : ℝ) := by
      linarith [Real.one_le_rpow ht1 (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    have hdf_nn : 0 ≤ df t := by dsimp [df]; have := Real.log_nonneg ht1; positivity
    have hdf_le : df t ≤ (4 * (k : ℝ) + 1) * (t ^ (k - 1) * t ^ (1 / 4 : ℝ)) := by
      dsimp [df]
      have ha : (k : ℝ) * t ^ (k - 1) * Real.log t ≤ (k : ℝ) * t ^ (k - 1) * (4 * t ^ (1 / 4 : ℝ)) := by gcongr
      have hb : t ^ (k - 1) ≤ t ^ (k - 1) * t ^ (1 / 4 : ℝ) := le_mul_of_one_le_right (by positivity) ht14
      linarith
    have hprod : (t ^ (k - 1) * t ^ (1 / 4 : ℝ)) * t ^ (3 / 4 : ℝ) = t ^ (k : ℝ) := by
      have h14 : t ^ (1 / 4 : ℝ) * t ^ (3 / 4 : ℝ) = t := by rw [← Real.rpow_add ht0]; norm_num
      rw [mul_assoc, h14, Real.rpow_natCast]
      conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [abs_of_nonneg hdf_nn]
    calc
      df t * |Chebyshev.psi t - t|
        ≤ ((4 * (k : ℝ) + 1) * (t ^ (k - 1) * t ^ (1 / 4 : ℝ))) * (Cψ * (2 * t ^ (3 / 4 : ℝ))) :=
          mul_le_mul hdf_le ((hψ t ht0.le).trans (mul_le_mul_of_nonneg_left ht34 hCψ.le)) (abs_nonneg _) (by positivity)
      _ = 2 * Cψ * (4 * (k : ℝ) + 1) * ((t ^ (k - 1) * t ^ (1 / 4 : ℝ)) * t ^ (3 / 4 : ℝ)) := by ring
      _ = 2 * Cψ * (4 * (k : ℝ) + 1) * t ^ (k : ℝ) := by rw [hprod]
  have hdf_cont : ContinuousOn df (Set.Icc (2 : ℝ) x) := by
    intro t ht; have ht0 : t ≠ 0 := by linarith [ht.1]
    dsimp [df]; fun_prop (disch := assumption)
  have hmaj_int : IntegrableOn (fun t : ℝ => 2 * Cψ * (4 * (k : ℝ) + 1) * t ^ (k : ℝ)) (Set.Ioc (2 : ℝ) x) := by
    have hc : ContinuousOn (fun t : ℝ => 2 * Cψ * (4 * (k : ℝ) + 1) * t ^ k) (Set.Icc (2 : ℝ) x) := by fun_prop
    refine (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t _ => ?_) measurableSet_Ioc
    simp [Real.rpow_natCast]
  have hi_err : IntegrableOn (fun t : ℝ => df t * (Chebyshev.psi t - t)) (Set.Ioc (2 : ℝ) x) := by
    refine hmaj_int.mono' ((hdf_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable.mul
      (psi_measurable.sub measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hmaj t ht
  have hnorm := norm_integral_le_integral_norm (f := fun t => df t * (Chebyshev.psi t - t))
    (μ := volume.restrict (Set.Ioc (2 : ℝ) x))
  rw [Real.norm_eq_abs] at hnorm
  have hmono := setIntegral_mono_on hi_err.norm hmaj_int measurableSet_Ioc hmaj
  have hkne : (k : ℝ) ≠ -1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [integral_const_mul, integral_rpow_Ioc_pos hkne (by norm_num) hx] at hmono
  have hxpow : x ^ ((k : ℝ) + 1) = x ^ (k + 1) := by
    rw [← Nat.cast_one, ← Nat.cast_add, Real.rpow_natCast]
  have hsub : (x ^ ((k : ℝ) + 1) - (2 : ℝ) ^ ((k : ℝ) + 1)) / ((k : ℝ) + 1) ≤ x ^ (k + 1) := by
    rw [hxpow, div_le_iff₀ (by positivity)]
    have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) + 1) := by positivity
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ x) (k + 1)]
  have hfin := (hnorm.trans hmono).trans (mul_le_mul_of_nonneg_left hsub (by positivity))
  have hcoeff : 2 * Cψ * (4 * (k : ℝ) + 1) ≤ Cψ * (16 * (k : ℝ) + 4) := by nlinarith
  exact hfin.trans (mul_le_mul_of_nonneg_right hcoeff (by positivity))

/-- Two-sided Abel summation bound for sum_{n <= x} n^k * (log n) * Lambda(n) (k >= 1). -/
lemma sum_pow_log_mangoldt_approx
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ k * Real.log n * ArithmeticFunction.vonMangoldt n) -
        x ^ (k + 1) / (k + 1 : ℝ) * Real.log x| ≤ C * x ^ (k + 1) := by
  obtain ⟨Cψ, hCψ_pos, hψ⟩ := psi_sub_self_le_rpow hRH
  refine ⟨Cψ * (8 + 16 * (k : ℝ) + 4) + 10, by positivity, fun x hx => ?_⟩
  rw [abel_pow_identity hk hx]
  have hx1 : 1 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hlogx : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    have := log_le_rpow_div_pos hx1 (by norm_num : (0 : ℝ) < 1 / 4); linarith
  have h1 : |x ^ k * Real.log x * (Chebyshev.psi x - x)| ≤ 8 * Cψ * x ^ (k + 1) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hx1))]
    have hx34 : x ^ (3 / 4 : ℝ) + 1 ≤ 2 * x ^ (3 / 4 : ℝ) := by
      linarith [Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    have hpow_prod : x ^ k * Real.log x * x ^ (3 / 4 : ℝ) ≤ 4 * x ^ (k + 1) := by
      have ha : x ^ k * Real.log x * x ^ (3 / 4 : ℝ) ≤ x ^ k * (4 * x ^ (1 / 4 : ℝ)) * x ^ (3 / 4 : ℝ) := by gcongr
      have hb : x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) = x := by rw [← Real.rpow_add hxpos]; norm_num
      calc
        _ ≤ 4 * (x ^ k * (x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ))) := by linarith
        _ = 4 * x ^ (k + 1) := by rw [hb, pow_succ]
    have hle1 : x ^ k * Real.log x * |Chebyshev.psi x - x| ≤
        x ^ k * Real.log x * (Cψ * (2 * x ^ (3 / 4 : ℝ))) :=
      mul_le_mul_of_nonneg_left
        ((hψ x hxpos.le).trans (mul_le_mul_of_nonneg_left hx34 hCψ_pos.le))
        (mul_nonneg (pow_nonneg hxpos.le k) (Real.log_nonneg hx1))
    nlinarith [hpow_prod, hle1]
  have h2 := abel_pow_err_integral hCψ_pos hψ hk hx
  have h3 : |2 ^ k * Real.log 2 * 2 - x ^ (k + 1) / ((k + 1 : ℝ) ^ 2) -
      (2 : ℝ) ^ (k + 1) / (k + 1 : ℝ) * (Real.log 2 - 1 / (k + 1 : ℝ))| ≤ 10 * x ^ (k + 1) := by
    have h2le : (2 : ℝ) ^ (k + 1) ≤ x ^ (k + 1) := pow_le_pow_left₀ (by norm_num) hx (k + 1)
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hk1 : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hk1sq : (1 : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by nlinarith
    have ha : |2 ^ k * Real.log 2 * 2| ≤ x ^ (k + 1) := by
      rw [abs_of_nonneg (by positivity)]
      calc
        (2 : ℝ) ^ k * Real.log 2 * 2 = (2 : ℝ) ^ (k + 1) * Real.log 2 := by rw [pow_succ]; ring
        _ ≤ x ^ (k + 1) * 1 := mul_le_mul h2le hlog2_le hlog2_nn (by positivity)
        _ = x ^ (k + 1) := mul_one _
    have hb : |x ^ (k + 1) / ((k + 1 : ℝ) ^ 2)| ≤ x ^ (k + 1) := by
      rw [abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      nlinarith [pow_nonneg hxpos.le (k + 1)]
    have hc : |(2 : ℝ) ^ (k + 1) / (k + 1 : ℝ) * (Real.log 2 - 1 / (k + 1 : ℝ))| ≤ x ^ (k + 1) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hc1 : (2 : ℝ) ^ (k + 1) / (k + 1 : ℝ) ≤ x ^ (k + 1) := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [pow_nonneg hxpos.le (k + 1)]
      have hc2 : |Real.log 2 - 1 / (k + 1 : ℝ)| ≤ 1 := by
        have h1' : 0 ≤ 1 / (k + 1 : ℝ) := by positivity
        have h2' : 1 / (k + 1 : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hk1
        rw [abs_le]; constructor <;> linarith
      calc
        _ ≤ x ^ (k + 1) * 1 := mul_le_mul hc1 hc2 (abs_nonneg _) (by positivity)
        _ = x ^ (k + 1) := mul_one _
    have ht1 := abs_sub (2 ^ k * Real.log 2 * 2 - x ^ (k + 1) / ((k + 1 : ℝ) ^ 2))
      ((2 : ℝ) ^ (k + 1) / (k + 1 : ℝ) * (Real.log 2 - 1 / (k + 1 : ℝ)))
    have ht2 := abs_sub (2 ^ k * Real.log 2 * 2) (x ^ (k + 1) / ((k + 1 : ℝ) ^ 2))
    linarith [pow_nonneg hxpos.le (k + 1)]
  have ht1 := abs_add_le
    (x ^ k * Real.log x * (Chebyshev.psi x - x) -
      ∫ t in Set.Ioc (2 : ℝ) x, ((k : ℝ) * t ^ (k - 1) * Real.log t + t ^ (k - 1)) * (Chebyshev.psi t - t))
    (2 ^ k * Real.log 2 * 2 - x ^ (k + 1) / ((k + 1 : ℝ) ^ 2) -
      (2 : ℝ) ^ (k + 1) / (k + 1 : ℝ) * (Real.log 2 - 1 / (k + 1 : ℝ)))
  have ht2 := abs_sub (x ^ k * Real.log x * (Chebyshev.psi x - x))
    (∫ t in Set.Ioc (2 : ℝ) x, ((k : ℝ) * t ^ (k - 1) * Real.log t + t ^ (k - 1)) * (Chebyshev.psi t - t))
  linarith [show (Cψ * (8 + 16 * (k : ℝ) + 4) + 10) * x ^ (k + 1) =
    8 * Cψ * x ^ (k + 1) + Cψ * (16 * (k : ℝ) + 4) * x ^ (k + 1) + 10 * x ^ (k + 1) by ring]

/-! ### Abel summation for negative powers times log -/

private lemma abel_inv_pow_identity {k : ℕ} (hk : 3 ≤ k) {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    let f : ℝ → ℝ := fun u => (u ^ k)⁻¹ * Real.log u
    let df : ℝ → ℝ := fun u => -((k : ℝ) * (u ^ (k + 1))⁻¹ * Real.log u) + (u ^ (k + 1))⁻¹
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, ((n : ℝ) ^ k)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) -
      (((x ^ (k - 1))⁻¹ / (k - 1 : ℝ) * Real.log x) - ((y ^ (k - 1))⁻¹ / (k - 1 : ℝ) * Real.log y)) =
    f y * (Chebyshev.psi y - y) - f x * (Chebyshev.psi x - x) -
      (∫ t in Set.Ioc x y, df t * (Chebyshev.psi t - t)) +
      ((x ^ (k - 1))⁻¹ / ((k - 1 : ℝ) ^ 2) - (y ^ (k - 1))⁻¹ / ((k - 1 : ℝ) ^ 2)) := by
  intro f df
  have hd : ∀ t ∈ Set.Icc x y, HasDerivAt f (df t) t := fun t ht =>
    hasDerivAt_inv_pow_mul_log (by omega) (by linarith [ht.1])
  have hdeq : ∀ t ∈ Set.Icc x y, deriv f t = df t := fun t ht => (hd t ht).deriv
  have hdf_cont : ContinuousOn df (Set.Icc x y) := by
    intro t ht; have ht0 : t ≠ 0 := by linarith [ht.1]
    have hpk : t ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) ht0
    dsimp [df]; fun_prop (disch := assumption)
  have hf_cont : ContinuousOn f (Set.Icc x y) := by
    intro t ht; have ht0 : t ≠ 0 := by linarith [ht.1]
    have hpk : t ^ k ≠ 0 := pow_ne_zero k ht0
    dsimp [f]; fun_prop (disch := assumption)
  have hf_int : IntegrableOn (deriv f) (Set.Icc x y) :=
    (hdf_cont.congr (fun t ht => hdeq t ht)).integrableOn_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul (f := f) (c := ArithmeticFunction.vonMangoldt)
    (by linarith : 0 ≤ x) hxy (fun t ht => (hd t ht).differentiableAt) hf_int
  have hi_t : IntegrableOn (fun t : ℝ => df t * t) (Set.Ioc x y) :=
    (hdf_cont.mul continuousOn_id).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hi_err : IntegrableOn (fun t : ℝ => df t * (Chebyshev.psi t - t)) (Set.Ioc x y) := by
    have hdf_m : Measurable df := by dsimp [df]; fun_prop
    refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
      (hdf_m.mul (psi_measurable.sub measurable_id)).aestronglyMeasurable
      (M := (((k : ℝ) * Real.log y + 1) * (x ^ (k + 1))⁻¹) * (7 * y)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have ht0 : 0 < t := by linarith [ht.1]
    have ht1 : 1 ≤ t := by linarith [ht.1]
    have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
    have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
    have hdf_abs : |df t| ≤ ((k : ℝ) * Real.log y + 1) * (x ^ (k + 1))⁻¹ := by
      have htri : |df t| ≤ (k : ℝ) * (t ^ (k + 1))⁻¹ * Real.log t + (t ^ (k + 1))⁻¹ := by
        calc
          |df t| = |-((k : ℝ) * (t ^ (k + 1))⁻¹ * Real.log t) + (t ^ (k + 1))⁻¹| := rfl
          _ ≤ |-((k : ℝ) * (t ^ (k + 1))⁻¹ * Real.log t)| + |(t ^ (k + 1))⁻¹| := abs_add_le _ _
          _ = (k : ℝ) * (t ^ (k + 1))⁻¹ * Real.log t + (t ^ (k + 1))⁻¹ := by
              rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have hinv : (t ^ (k + 1))⁻¹ ≤ (x ^ (k + 1))⁻¹ :=
        inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) ht.1.le _)
      have hlogt : Real.log t ≤ Real.log y := Real.log_le_log ht0 ht.2
      have h1 : (k : ℝ) * (t ^ (k + 1))⁻¹ * Real.log t ≤ (k : ℝ) * (x ^ (k + 1))⁻¹ * Real.log y := by gcongr
      linarith
    have hpsi_bd : |Chebyshev.psi t - t| ≤ 7 * y := by
      have h6 := psi_le_six_mul ht0.le
      rw [abs_le]; constructor <;> linarith [Chebyshev.psi_nonneg t, ht.2]
    exact mul_le_mul hdf_abs hpsi_bd (abs_nonneg _) (by positivity)
  have hsplit : (∫ t in Set.Ioc x y, deriv f t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) =
      (∫ t in Set.Ioc x y, df t * t) + (∫ t in Set.Ioc x y, df t * (Chebyshev.psi t - t)) := by
    rw [← integral_add hi_t hi_err]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    rw [hdeq t (Set.Ioc_subset_Icc_self ht), ← psi_eq_sum_Icc_zero]
    ring
  change (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, f n * ArithmeticFunction.vonMangoldt n) - _ = _
  rw [habel, ← psi_eq_sum_Icc_zero, ← psi_eq_sum_Icc_zero, hsplit,
    ibp_deriv_mul_id hxy hd hdf_cont hf_cont,
    integral_inv_pow_mul_log_eq (by omega) (by linarith) hxy]
  have hk1ne : (k - 1 : ℝ) ≠ 0 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  field_simp [hk1ne]; ring

private lemma abel_inv_pow_err_integral {Cψ : ℝ} (hCψ : 0 < Cψ)
    (hψ : ∀ t : ℝ, 0 ≤ t → |Chebyshev.psi t - t| ≤ Cψ * (t ^ (3 / 4 : ℝ) + 1))
    {k : ℕ} (hk : 3 ≤ k) {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    let df : ℝ → ℝ := fun u => -((k : ℝ) * (u ^ (k + 1))⁻¹ * Real.log u) + (u ^ (k + 1))⁻¹
    |∫ t in Set.Ioc x y, df t * (Chebyshev.psi t - t)| ≤
      Cψ * (16 * (k : ℝ) + 2) * (x ^ (k - 1))⁻¹ := by
  intro df
  have hmaj : ∀ t ∈ Set.Ioc x y,
      ‖df t * (Chebyshev.psi t - t)‖ ≤ 2 * Cψ * (8 * (k : ℝ) + 1) * t ^ (-((k : ℝ) + 1 / 8)) := by
    intro t ht
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have ht1 : 1 ≤ t := by linarith [ht.1]
    have ht0 : 0 < t := by linarith [ht.1]
    have hlogt : Real.log t ≤ 8 * t ^ (1 / 8 : ℝ) := by
      have := log_le_rpow_div_pos ht1 (by norm_num : (0 : ℝ) < 1 / 8); linarith
    have ht18 : (1 : ℝ) ≤ t ^ (1 / 8 : ℝ) := Real.one_le_rpow ht1 (by norm_num)
    have ht34 : t ^ (3 / 4 : ℝ) + 1 ≤ 2 * t ^ (3 / 4 : ℝ) := by
      linarith [Real.one_le_rpow ht1 (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    have hdf_abs : |df t| ≤ (8 * (k : ℝ) + 1) * ((t ^ (k + 1))⁻¹ * t ^ (1 / 8 : ℝ)) := by
      have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
      have htri : |df t| ≤ (k : ℝ) * (t ^ (k + 1))⁻¹ * Real.log t + (t ^ (k + 1))⁻¹ := by
        calc
          |df t| = |-((k : ℝ) * (t ^ (k + 1))⁻¹ * Real.log t) + (t ^ (k + 1))⁻¹| := rfl
          _ ≤ |-((k : ℝ) * (t ^ (k + 1))⁻¹ * Real.log t)| + |(t ^ (k + 1))⁻¹| := abs_add_le _ _
          _ = (k : ℝ) * (t ^ (k + 1))⁻¹ * Real.log t + (t ^ (k + 1))⁻¹ := by
              rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have ha : (k : ℝ) * (t ^ (k + 1))⁻¹ * Real.log t ≤
          (k : ℝ) * (t ^ (k + 1))⁻¹ * (8 * t ^ (1 / 8 : ℝ)) := by gcongr
      have hb : (t ^ (k + 1))⁻¹ ≤ (t ^ (k + 1))⁻¹ * t ^ (1 / 8 : ℝ) :=
        le_mul_of_one_le_right (by positivity) ht18
      linarith
    have hprod : ((t ^ (k + 1))⁻¹ * t ^ (1 / 8 : ℝ)) * t ^ (3 / 4 : ℝ) = t ^ (-((k : ℝ) + 1 / 8)) := by
      rw [← Real.rpow_natCast t (k + 1), ← Real.rpow_neg ht0.le, mul_assoc,
        ← Real.rpow_add ht0, ← Real.rpow_add ht0]
      congr 1; push_cast; ring
    calc
      |df t| * |Chebyshev.psi t - t|
        ≤ ((8 * (k : ℝ) + 1) * ((t ^ (k + 1))⁻¹ * t ^ (1 / 8 : ℝ))) * (Cψ * (2 * t ^ (3 / 4 : ℝ))) :=
          mul_le_mul hdf_abs ((hψ t ht0.le).trans (mul_le_mul_of_nonneg_left ht34 hCψ.le)) (abs_nonneg _) (by positivity)
      _ = 2 * Cψ * (8 * (k : ℝ) + 1) * (((t ^ (k + 1))⁻¹ * t ^ (1 / 8 : ℝ)) * t ^ (3 / 4 : ℝ)) := by ring
      _ = 2 * Cψ * (8 * (k : ℝ) + 1) * t ^ (-((k : ℝ) + 1 / 8)) := by rw [hprod]
  have hdf_cont : ContinuousOn df (Set.Icc x y) := by
    intro t ht; have ht0 : t ≠ 0 := by linarith [ht.1]
    have hpk : t ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) ht0
    dsimp [df]; fun_prop (disch := assumption)
  have hmaj_int : IntegrableOn (fun t : ℝ => 2 * Cψ * (8 * (k : ℝ) + 1) * t ^ (-((k : ℝ) + 1 / 8))) (Set.Ioc x y) := by
    refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
    intro t ht; have ht0 : t ≠ 0 := by linarith [ht.1]
    exact (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (Or.inl ht0))).continuousWithinAt
  have hi_err : IntegrableOn (fun t : ℝ => df t * (Chebyshev.psi t - t)) (Set.Ioc x y) := by
    refine hmaj_int.mono' ((hdf_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).aestronglyMeasurable.mul
      (psi_measurable.sub measurable_id).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hmaj t ht
  have hnorm := norm_integral_le_integral_norm (f := fun t => df t * (Chebyshev.psi t - t))
    (μ := volume.restrict (Set.Ioc x y))
  rw [Real.norm_eq_abs] at hnorm
  have hmono := setIntegral_mono_on hi_err.norm hmaj_int measurableSet_Ioc hmaj
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hp_ne : -((k : ℝ) + 1 / 8) ≠ -1 := by linarith
  rw [integral_const_mul, integral_rpow_Ioc_pos hp_ne (by linarith) hxy] at hmono
  have hint_le : (y ^ (-((k : ℝ) + 1 / 8) + 1) - x ^ (-((k : ℝ) + 1 / 8) + 1)) / (-((k : ℝ) + 1 / 8) + 1) ≤
      (x ^ (k - 1))⁻¹ := by
    have hrew : (y ^ (-((k : ℝ) + 1 / 8) + 1) - x ^ (-((k : ℝ) + 1 / 8) + 1)) / (-((k : ℝ) + 1 / 8) + 1) =
        (x ^ (-((k : ℝ) - 7 / 8)) - y ^ (-((k : ℝ) - 7 / 8))) / ((k : ℝ) - 7 / 8) := by
      have ha : -((k : ℝ) + 1 / 8) + 1 = -((k : ℝ) - 7 / 8) := by ring
      rw [ha]; field_simp [show (k : ℝ) - 7 / 8 ≠ 0 by linarith]; ring
    rw [hrew, div_le_iff₀ (by linarith)]
    have hynn : 0 ≤ y ^ (-((k : ℝ) - 7 / 8)) := Real.rpow_nonneg (by linarith) _
    have hxle : x ^ (-((k : ℝ) - 7 / 8)) ≤ (x ^ (k - 1))⁻¹ := by
      rw [← Real.rpow_natCast x (k - 1), ← Real.rpow_neg (by linarith)]
      apply Real.rpow_le_rpow_of_exponent_le (by linarith)
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega)
      linarith
    have hxinv_nn : 0 ≤ (x ^ (k - 1))⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
    nlinarith
  have hfin := (hnorm.trans hmono).trans (mul_le_mul_of_nonneg_left hint_le (by positivity))
  have hcoeff : 2 * Cψ * (8 * (k : ℝ) + 1) = Cψ * (16 * (k : ℝ) + 2) := by ring
  rw [hcoeff] at hfin
  exact hfin

/-- Two-sided Abel summation bound for sum_{x < n <= y} n^{-k} * (log n) * Lambda(n) (k >= 3). -/
lemma sum_inv_pow_log_mangoldt_approx
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (k : ℕ) (hk : 3 ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, 2 ≤ x → x ≤ y →
      |(∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, ((n : ℝ) ^ k)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) -
        (((x ^ (k - 1))⁻¹ / (k - 1 : ℝ) * Real.log x) -
          ((y ^ (k - 1))⁻¹ / (k - 1 : ℝ) * Real.log y))| ≤ C * (x ^ (k - 1))⁻¹ := by
  obtain ⟨Cψ, hCψ_pos, hψ⟩ := psi_sub_self_le_rpow hRH
  refine ⟨Cψ * (18 + 16 * (k : ℝ)) + 2, by positivity, fun x y hx hxy => ?_⟩
  rw [abel_inv_pow_identity hk hx hxy]
  have hbd_pt : ∀ z : ℝ, x ≤ z → |(z ^ k)⁻¹ * Real.log z * (Chebyshev.psi z - z)| ≤ 8 * Cψ * (x ^ (k - 1))⁻¹ := by
    intro z hz
    have hz1 : 1 ≤ z := by linarith
    have hz0 : 0 < z := by linarith
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hz1))]
    have hlogz : Real.log z ≤ 4 * z ^ (1 / 4 : ℝ) := by
      have := log_le_rpow_div_pos hz1 (by norm_num : (0 : ℝ) < 1 / 4); linarith
    have hz34 : z ^ (3 / 4 : ℝ) + 1 ≤ 2 * z ^ (3 / 4 : ℝ) := by
      linarith [Real.one_le_rpow hz1 (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    have hpow_z : (z ^ k)⁻¹ * (z ^ (1 / 4 : ℝ) * z ^ (3 / 4 : ℝ)) = (z ^ (k - 1))⁻¹ := by
      have h1 : z ^ (1 / 4 : ℝ) * z ^ (3 / 4 : ℝ) = z := by rw [← Real.rpow_add hz0]; norm_num
      rw [h1]
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      field_simp [hz0.ne']
    have hzk : (z ^ (k - 1))⁻¹ ≤ (x ^ (k - 1))⁻¹ :=
      inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) hz _)
    calc
      (z ^ k)⁻¹ * Real.log z * |Chebyshev.psi z - z|
        ≤ (z ^ k)⁻¹ * (4 * z ^ (1 / 4 : ℝ)) * (Cψ * (2 * z ^ (3 / 4 : ℝ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlogz (by positivity))
            ((hψ z hz0.le).trans (mul_le_mul_of_nonneg_left hz34 hCψ_pos.le)) (abs_nonneg _) (by positivity)
      _ = 8 * Cψ * ((z ^ k)⁻¹ * (z ^ (1 / 4 : ℝ) * z ^ (3 / 4 : ℝ))) := by ring
      _ = 8 * Cψ * (z ^ (k - 1))⁻¹ := by rw [hpow_z]
      _ ≤ 8 * Cψ * (x ^ (k - 1))⁻¹ := mul_le_mul_of_nonneg_left hzk (by positivity)
  have h1 := hbd_pt y hxy
  have h2 := hbd_pt x le_rfl
  have h3 := abel_inv_pow_err_integral hCψ_pos hψ hk hx hxy
  have h4 : |(x ^ (k - 1))⁻¹ / ((k - 1 : ℝ) ^ 2) - (y ^ (k - 1))⁻¹ / ((k - 1 : ℝ) ^ 2)| ≤
      2 * (x ^ (k - 1))⁻¹ := by
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k - 1 : ℝ) := by linarith
    have hk1_sq : (1 : ℝ) ≤ (k - 1 : ℝ) ^ 2 := by nlinarith
    have hinv_le : (y ^ (k - 1))⁻¹ ≤ (x ^ (k - 1))⁻¹ :=
      inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) hxy _)
    have hdiff_nn : 0 ≤ (x ^ (k - 1))⁻¹ / ((k - 1 : ℝ) ^ 2) - (y ^ (k - 1))⁻¹ / ((k - 1 : ℝ) ^ 2) :=
      sub_nonneg.mpr (div_le_div_of_nonneg_right hinv_le (sq_nonneg _))
    rw [abs_of_nonneg hdiff_nn]
    have hxinv_nn : 0 ≤ (x ^ (k - 1))⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) _)
    have h1' : (x ^ (k - 1))⁻¹ / ((k - 1 : ℝ) ^ 2) ≤ (x ^ (k - 1))⁻¹ := by
      rw [div_le_iff₀ (sq_pos_of_pos hk1_pos)]; nlinarith
    have h2' : 0 ≤ (y ^ (k - 1))⁻¹ / ((k - 1 : ℝ) ^ 2) := div_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith) _)) (sq_nonneg _)
    linarith
  have ht1 := abs_add_le
    ((y ^ k)⁻¹ * Real.log y * (Chebyshev.psi y - y) - (x ^ k)⁻¹ * Real.log x * (Chebyshev.psi x - x) -
      ∫ t in Set.Ioc x y, (-((k : ℝ) * (t ^ (k + 1))⁻¹ * Real.log t) + (t ^ (k + 1))⁻¹) * (Chebyshev.psi t - t))
    ((x ^ (k - 1))⁻¹ / ((k - 1 : ℝ) ^ 2) - (y ^ (k - 1))⁻¹ / ((k - 1 : ℝ) ^ 2))
  have ht2 := abs_sub
    ((y ^ k)⁻¹ * Real.log y * (Chebyshev.psi y - y) - (x ^ k)⁻¹ * Real.log x * (Chebyshev.psi x - x))
    (∫ t in Set.Ioc x y, (-((k : ℝ) * (t ^ (k + 1))⁻¹ * Real.log t) + (t ^ (k + 1))⁻¹) * (Chebyshev.psi t - t))
  have ht3 := abs_sub
    ((y ^ k)⁻¹ * Real.log y * (Chebyshev.psi y - y))
    ((x ^ k)⁻¹ * Real.log x * (Chebyshev.psi x - x))
  linarith [show (Cψ * (18 + 16 * (k : ℝ)) + 2) * (x ^ (k - 1))⁻¹ =
    8 * Cψ * (x ^ (k - 1))⁻¹ + 8 * Cψ * (x ^ (k - 1))⁻¹ +
      Cψ * (16 * (k : ℝ) + 2) * (x ^ (k - 1))⁻¹ + 2 * (x ^ (k - 1))⁻¹ by ring]

/-! ### Prime-power gap for Lambda(n)^2 vs Lambda(n) * log n -/

private lemma vonMangoldt_sq_le_log_mul (n : ℕ) :
    (ArithmeticFunction.vonMangoldt n) ^ 2 ≤ Real.log n * ArithmeticFunction.vonMangoldt n := by
  rw [sq]
  exact mul_le_mul_of_nonneg_right vonMangoldt_le_log vonMangoldt_nonneg

private lemma log_mul_sub_sq_nonprime (n : ℕ) :
    Real.log n * ArithmeticFunction.vonMangoldt n - (ArithmeticFunction.vonMangoldt n) ^ 2 ≤
      if n.Prime then 0 else Real.log n * ArithmeticFunction.vonMangoldt n := by
  split_ifs with hp
  · rw [vonMangoldt_apply_prime hp]; ring_nf; exact le_rfl
  · linarith [sq_nonneg (ArithmeticFunction.vonMangoldt n)]

private lemma primePower_tail_inv_pow4 {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, ((n : ℝ) ^ 4)⁻¹ *
      (Real.log n * ArithmeticFunction.vonMangoldt n - (ArithmeticFunction.vonMangoldt n) ^ 2)) ≤
      300 * (x ^ 3)⁻¹ := by
  let c : ℕ → ℝ := fun n => if n.Prime then 0 else ArithmeticFunction.vonMangoldt n
  have hstep :
      (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, ((n : ℝ) ^ 4)⁻¹ *
        (Real.log n * ArithmeticFunction.vonMangoldt n - (ArithmeticFunction.vonMangoldt n) ^ 2)) ≤
      ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (((n : ℝ) ^ 4)⁻¹ * Real.log n) * c n := by
    apply Finset.sum_le_sum
    intro n _
    have h1 := log_mul_sub_sq_nonprime n
    have h2 : (((n : ℝ) ^ 4)⁻¹ * Real.log n) * c n =
        ((n : ℝ) ^ 4)⁻¹ * (if n.Prime then 0 else Real.log n * ArithmeticFunction.vonMangoldt n) := by
      dsimp [c]; split_ifs <;> ring
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  refine hstep.trans ?_
  let f : ℝ → ℝ := fun u => (u ^ 4)⁻¹ * Real.log u
  let df : ℝ → ℝ := fun u => -((4 : ℝ) * (u ^ 5)⁻¹ * Real.log u) + (u ^ 5)⁻¹
  have hd : ∀ t ∈ Set.Icc x y, HasDerivAt f (df t) t := fun t ht =>
    hasDerivAt_inv_pow_mul_log (by norm_num) (by linarith [ht.1])
  have hdeq : ∀ t ∈ Set.Icc x y, deriv f t = df t := fun t ht => (hd t ht).deriv
  have hdf_cont : ContinuousOn df (Set.Icc x y) := by
    intro t ht; have ht0 : t ≠ 0 := by linarith [ht.1]
    have hpk : t ^ 5 ≠ 0 := pow_ne_zero 5 ht0
    dsimp [df]; fun_prop (disch := assumption)
  have hf_int : IntegrableOn (deriv f) (Set.Icc x y) :=
    (hdf_cont.congr (fun t ht => hdeq t ht)).integrableOn_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul (f := f) (c := c) (by linarith : 0 ≤ x) hxy
    (fun t ht => (hd t ht).differentiableAt) hf_int
  change ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, f n * c n ≤ _
  rw [habel]
  have hsum_c : ∀ t : ℝ, ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n = Chebyshev.psi t - Chebyshev.theta t := by
    intro t
    have hc0 : c 0 = 0 := by simp [c]
    have hrng : Finset.Ioc 0 ⌊t⌋₊ = Finset.Icc 1 ⌊t⌋₊ := by ext n; simp [Nat.succ_le_iff]
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, ← sum_Icc_one_eq_Icc_zero hc0, ← hrng, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [c]; split_ifs <;> rfl
  have hsum_c_nn : ∀ t : ℝ, 0 ≤ ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n := fun t =>
    Finset.sum_nonneg fun n _ => by dsimp [c]; split_ifs; exact le_rfl; exact vonMangoldt_nonneg
  have hfy : f y * ∑ n ∈ Finset.Icc 0 ⌊y⌋₊, c n ≤ 64 * (x ^ 3)⁻¹ := by
    rw [hsum_c y]
    have hy1 : 1 ≤ y := by linarith
    have hy0 : 0 < y := by linarith
    have h1 := psi_sub_theta_le_rpow hy1
    have hlog : Real.log y ≤ 4 * y ^ (1 / 4 : ℝ) := by
      have := log_le_rpow_div_pos hy1 (by norm_num : (0 : ℝ) < 1 / 4); linarith
    have hprod : (y ^ 4)⁻¹ * (y ^ (1 / 4 : ℝ) * y ^ (5 / 8 : ℝ)) ≤ (y ^ 3)⁻¹ := by
      rw [← Real.rpow_natCast y 4, ← Real.rpow_neg hy0.le, ← Real.rpow_natCast y 3,
        ← Real.rpow_neg hy0.le, ← Real.rpow_add hy0, ← Real.rpow_add hy0]
      exact Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
    have hyx : (y ^ 3)⁻¹ ≤ (x ^ 3)⁻¹ := inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) hxy _)
    calc
      f y * (Chebyshev.psi y - Chebyshev.theta y)
        ≤ ((y ^ 4)⁻¹ * (4 * y ^ (1 / 4 : ℝ))) * (16 * y ^ (5 / 8 : ℝ)) := by
          dsimp [f]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hlog (by positivity)) h1
            (by rw [← hsum_c y]; exact hsum_c_nn y) (by positivity)
      _ = 64 * ((y ^ 4)⁻¹ * (y ^ (1 / 4 : ℝ) * y ^ (5 / 8 : ℝ))) := by ring
      _ ≤ 64 * (y ^ 3)⁻¹ := mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ ≤ 64 * (x ^ 3)⁻¹ := mul_le_mul_of_nonneg_left hyx (by norm_num)
  have hfx_nn : 0 ≤ f x * ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, c n := by
    dsimp [f]; have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ x)
    exact mul_nonneg (by positivity) (hsum_c_nn x)
  have hint_bd : -(∫ t in Set.Ioc x y, deriv f t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n) ≤ 200 * (x ^ 3)⁻¹ := by
    have hpt : ∀ t ∈ Set.Ioc x y, -(deriv f t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n) ≤
        512 * t ^ (-(4 + 1 / 4 : ℝ)) := by
      intro t ht
      rw [hdeq t (Set.Ioc_subset_Icc_self ht), hsum_c t]
      have ht1 : 1 ≤ t := by linarith [ht.1]
      have ht0 : 0 < t := by linarith [ht.1]
      have hlogt : Real.log t ≤ 8 * t ^ (1 / 8 : ℝ) := by
        have := log_le_rpow_div_pos ht1 (by norm_num : (0 : ℝ) < 1 / 8); linarith
      have hsub : 0 ≤ Chebyshev.psi t - Chebyshev.theta t := by rw [← hsum_c t]; exact hsum_c_nn t
      have hneg_df : -df t ≤ 32 * ((t ^ 5)⁻¹ * t ^ (1 / 8 : ℝ)) := by
        dsimp [df]
        have h1 : (4 : ℝ) * (t ^ 5)⁻¹ * Real.log t ≤ 4 * (t ^ 5)⁻¹ * (8 * t ^ (1 / 8 : ℝ)) := by gcongr
        linarith [inv_nonneg.mpr (pow_nonneg ht0.le 5)]
      have hprod : ((t ^ 5)⁻¹ * t ^ (1 / 8 : ℝ)) * t ^ (5 / 8 : ℝ) = t ^ (-(4 + 1 / 4 : ℝ)) := by
        rw [← Real.rpow_natCast t 5, ← Real.rpow_neg ht0.le, mul_assoc,
          ← Real.rpow_add ht0, ← Real.rpow_add ht0]
        congr 1; norm_num
      calc
        -(df t * (Chebyshev.psi t - Chebyshev.theta t))
          = (-df t) * (Chebyshev.psi t - Chebyshev.theta t) := by ring
        _ ≤ (32 * ((t ^ 5)⁻¹ * t ^ (1 / 8 : ℝ))) * (16 * t ^ (5 / 8 : ℝ)) := by
            by_cases hnd : 0 ≤ -df t
            · exact mul_le_mul hneg_df (psi_sub_theta_le_rpow ht1) hsub (by positivity)
            · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hnd) hsub).trans (by positivity)
        _ = 512 * (((t ^ 5)⁻¹ * t ^ (1 / 8 : ℝ)) * t ^ (5 / 8 : ℝ)) := by ring
        _ = 512 * t ^ (-(4 + 1 / 4 : ℝ)) := by rw [hprod]
    have hcm : Measurable (fun t : ℝ => ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n) := by
      have hd : Measurable (fun m : ℕ => ∑ n ∈ Finset.Icc 0 m, c n) := measurable_from_top
      exact hd.comp (by fun_prop)
    have hint_lhs : IntegrableOn (fun t : ℝ => -(deriv f t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n)) (Set.Ioc x y) := by
      have hdf_m : Measurable df := by dsimp [df]; fun_prop
      have heq_f : Set.EqOn (fun t : ℝ => -(deriv f t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n))
          (fun t : ℝ => -(df t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n)) (Set.Ioc x y) := fun t ht => by
        dsimp only; rw [hdeq t (Set.Ioc_subset_Icc_self ht)]
      refine (Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
        (hdf_m.mul hcm).neg.aestronglyMeasurable
        (M := ((4 * Real.log y + 1) * (x ^ 5)⁻¹) * (16 * y ^ (5 / 8 : ℝ))) ?_).congr_fun
        heq_f.symm measurableSet_Ioc
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      change ‖-(df t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n)‖ ≤ _
      rw [norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have ht1 : 1 ≤ t := by linarith [ht.1]
      have ht0 : 0 < t := by linarith [ht.1]
      have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
      have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
      have hdf_abs : |df t| ≤ (4 * Real.log y + 1) * (x ^ 5)⁻¹ := by
        have htri : |df t| ≤ (4 : ℝ) * (t ^ 5)⁻¹ * Real.log t + (t ^ 5)⁻¹ := by
          calc
            |df t| = |-((4 : ℝ) * (t ^ 5)⁻¹ * Real.log t) + (t ^ 5)⁻¹| := rfl
            _ ≤ |-((4 : ℝ) * (t ^ 5)⁻¹ * Real.log t)| + |(t ^ 5)⁻¹| := abs_add_le _ _
            _ = (4 : ℝ) * (t ^ 5)⁻¹ * Real.log t + (t ^ 5)⁻¹ := by
                rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        have hinv : (t ^ 5)⁻¹ ≤ (x ^ 5)⁻¹ := inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_left₀ (by linarith) ht.1.le _)
        have hlogt : Real.log t ≤ Real.log y := Real.log_le_log ht0 ht.2
        have h1 : (4 : ℝ) * (t ^ 5)⁻¹ * Real.log t ≤ 4 * (x ^ 5)⁻¹ * Real.log y := by gcongr
        linarith
      have hsum_le : |∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n| ≤ 16 * y ^ (5 / 8 : ℝ) := by
        rw [abs_of_nonneg (hsum_c_nn t), hsum_c t]
        exact (psi_sub_theta_le_rpow ht1).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0.le ht.2 (by norm_num)) (by norm_num))
      exact mul_le_mul hdf_abs hsum_le (abs_nonneg _) (by positivity)
    have hint_rhs : IntegrableOn (fun t : ℝ => (512 : ℝ) * t ^ (-(4 + 1 / 4 : ℝ))) (Set.Ioc x y) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
      intro t ht; have ht0 : t ≠ 0 := by linarith [ht.1]
      exact (continuousAt_const.mul (Real.continuousAt_rpow_const t _ (Or.inl ht0))).continuousWithinAt
    rw [← integral_neg]
    have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpt
    rw [integral_const_mul, integral_rpow_Ioc_pos (by norm_num) (by linarith) hxy] at hmono
    have hrew : (y ^ (-(4 + 1 / 4 : ℝ) + 1) - x ^ (-(4 + 1 / 4 : ℝ) + 1)) / (-(4 + 1 / 4 : ℝ) + 1) =
        (x ^ (-(13 / 4 : ℝ)) - y ^ (-(13 / 4 : ℝ))) / (13 / 4 : ℝ) := by
      have ha : -(4 + 1 / 4 : ℝ) + 1 = -(13 / 4 : ℝ) := by norm_num
      rw [ha]; ring
    rw [hrew] at hmono
    have hynn : 0 ≤ y ^ (-(13 / 4 : ℝ)) := Real.rpow_nonneg (by linarith) _
    have hxle : x ^ (-(13 / 4 : ℝ)) ≤ (x ^ 3)⁻¹ := by
      rw [← Real.rpow_natCast x 3, ← Real.rpow_neg (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hxinv_nn : 0 ≤ (x ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) 3)
    linarith
  have hxinv_nn : 0 ≤ (x ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith) 3)
  linarith

/-! ### Main exported prime-sum bounds -/

private lemma sum_inv_sq_le_two (N : ℕ) : (∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ 2)⁻¹) ≤ 2 := by
  have htelesc : ∀ j : ℕ, (∑ n ∈ Finset.Icc 1 (j + 1), ((n : ℝ) ^ 2)⁻¹) ≤ 2 - 1 / ((j + 1 : ℕ) : ℝ) := by
    intro j
    induction j with
    | zero => norm_num
    | succ r ihr =>
      have hs : Finset.Icc 1 (r + 2) = insert (r + 2) (Finset.Icc 1 (r + 1)) := by
        ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp)]
      have hr1 : (0 : ℝ) < (r + 1 : ℕ) := by positivity
      have hr2 : (0 : ℝ) < (r + 2 : ℕ) := by positivity
      have hstep : (((r + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 / ((r + 1 : ℕ) : ℝ) - 1 / ((r + 2 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hr1.ne' hr2.ne', inv_eq_one_div, div_le_div_iff₀ (pow_pos hr2 2) (mul_pos hr1 hr2)]
        push_cast; nlinarith
      linarith
  cases N with
  | zero => simp
  | succ k => linarith [htelesc k, (show (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) by positivity)]

private lemma primeSum_sq_small {x : ℝ} (hx : 1 ≤ x) (hx2 : x < 2) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, (dirCoeff x n) ^ 2) ≤ 32 := by
  have hxpos : 0 < x := by linarith
  have hpt : ∀ n ∈ Finset.Icc 1 N, (dirCoeff x n) ^ 2 ≤ 16 * ((n : ℝ) ^ 2)⁻¹ := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hnn := dirCoeff_nonneg hxpos n
    by_cases hnx : (n : ℝ) ≤ x
    · have hn_eq : n = 1 := by
        have hlt : (n : ℝ) < 2 := lt_of_le_of_lt hnx hx2
        have : n < 2 := by exact_mod_cast hlt
        omega
      subst hn_eq
      simp only [dirCoeff, vonMangoldt_apply_one, zero_mul, zero_pow (by norm_num : 2 ≠ 0)]
      positivity
    · have hgt : x < (n : ℝ) := lt_of_not_ge hnx
      have hw := dirWeight_le_of_gt hxpos hgt
      have hlogn : Real.log n ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
        have := log_le_rpow_div_pos (show (1 : ℝ) ≤ (n : ℝ) from by exact_mod_cast hn1) (by norm_num : (0 : ℝ) < 1 / 2); linarith
      have hdc : dirCoeff x n ≤ 2 / (n : ℝ) := by
        unfold dirCoeff
        have h1 : ArithmeticFunction.vonMangoldt n * dirWeight x n ≤
            (2 * (n : ℝ) ^ (1 / 2 : ℝ)) * ((1 / 2 : ℝ) * x / ((n : ℝ) * Real.sqrt n)) :=
          mul_le_mul (vonMangoldt_le_log.trans hlogn) hw (dirWeight_nonneg hxpos n) (by positivity)
        rw [Real.sqrt_eq_rpow] at h1
        have hsn : (n : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hnp _).ne'
        have hsimp : (2 * (n : ℝ) ^ (1 / 2 : ℝ)) * ((1 / 2 : ℝ) * x / ((n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ))) =
            x / (n : ℝ) := by field_simp [hsn, hnp.ne']
        rw [hsimp] at h1
        exact h1.trans (div_le_div_of_nonneg_right hx2.le hnp.le)
      have hsq := pow_le_pow_left₀ hnn hdc 2
      rw [div_pow, div_eq_mul_inv] at hsq
      have : (2 : ℝ) ^ 2 * ((n : ℝ) ^ 2)⁻¹ ≤ 16 * ((n : ℝ) ^ 2)⁻¹ := by
        nlinarith [inv_nonneg.mpr (sq_nonneg (n : ℝ))]
      exact hsq.trans this
  have hsum := Finset.sum_le_sum hpt
  rw [← Finset.mul_sum] at hsum
  linarith [sum_inv_sq_le_two N]

private lemma primeSum_sq_left_part {C1 C2 C3 : ℝ}
    (h1 : ∀ x : ℝ, 2 ≤ x → |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ 1 * Real.log n * ArithmeticFunction.vonMangoldt n) -
      x ^ 2 / 2 * Real.log x| ≤ C1 * x ^ 2)
    (h2 : ∀ x : ℝ, 2 ≤ x → |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ 2 * Real.log n * ArithmeticFunction.vonMangoldt n) -
      x ^ 3 / 3 * Real.log x| ≤ C2 * x ^ 3)
    (h3 : ∀ x : ℝ, 2 ≤ x → |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ 3 * Real.log n * ArithmeticFunction.vonMangoldt n) -
      x ^ 4 / 4 * Real.log x| ≤ C3 * x ^ 4)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2) (hC3 : 0 ≤ C3) {x : ℝ} (hx : 2 ≤ x) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dirCoeff x n) ^ 2) ≤ (11 / 192 : ℝ) * Real.log x + (C1 + C2 + C3 + 20) := by
  have hxpos : 0 < x := by linarith
  have hpt : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      (dirCoeff x n) ^ 2 ≤
        (1 / 4 : ℝ) * x⁻¹ ^ 2 * ((n : ℝ) ^ 1 * Real.log n * ArithmeticFunction.vonMangoldt n) -
        (1 / 4 : ℝ) * x⁻¹ ^ 3 * ((n : ℝ) ^ 2 * Real.log n * ArithmeticFunction.vonMangoldt n) +
        (1 / 16 : ℝ) * x⁻¹ ^ 4 * ((n : ℝ) ^ 3 * Real.log n * ArithmeticFunction.vonMangoldt n) +
        (1 / 4 : ℝ) * x⁻¹ ^ 3 * ((n : ℝ) ^ 2 *
          (Real.log n * ArithmeticFunction.vonMangoldt n - (ArithmeticFunction.vonMangoldt n) ^ 2)) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hxpos.le).mp (Finset.mem_Icc.mp hn).2
    rw [dirCoeff, mul_pow, dirWeight_sq_of_le hxpos hn1 hnx]
    have hsq := vonMangoldt_sq_le_log_mul n
    have ha := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (1 / 4 : ℝ) * x⁻¹ ^ 2 * (n : ℝ) by positivity)
    have hc := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (1 / 16 : ℝ) * x⁻¹ ^ 4 * (n : ℝ) ^ 3 by positivity)
    linarith [show (ArithmeticFunction.vonMangoldt n) ^ 2 *
        ((1 / 4 : ℝ) * x⁻¹ ^ 2 * (n : ℝ) - (1 / 4 : ℝ) * x⁻¹ ^ 3 * (n : ℝ) ^ 2 +
          (1 / 16 : ℝ) * x⁻¹ ^ 4 * (n : ℝ) ^ 3) =
        (1 / 4 : ℝ) * x⁻¹ ^ 2 * (n : ℝ) * (ArithmeticFunction.vonMangoldt n) ^ 2 -
        (1 / 4 : ℝ) * x⁻¹ ^ 3 * (n : ℝ) ^ 2 * (ArithmeticFunction.vonMangoldt n) ^ 2 +
        (1 / 16 : ℝ) * x⁻¹ ^ 4 * (n : ℝ) ^ 3 * (ArithmeticFunction.vonMangoldt n) ^ 2 by ring,
      show (1 / 4 : ℝ) * x⁻¹ ^ 2 * (n : ℝ) * (Real.log n * ArithmeticFunction.vonMangoldt n) =
        (1 / 4 : ℝ) * x⁻¹ ^ 2 * ((n : ℝ) ^ 1 * Real.log n * ArithmeticFunction.vonMangoldt n) by ring,
      show (1 / 16 : ℝ) * x⁻¹ ^ 4 * (n : ℝ) ^ 3 * (Real.log n * ArithmeticFunction.vonMangoldt n) =
        (1 / 16 : ℝ) * x⁻¹ ^ 4 * ((n : ℝ) ^ 3 * Real.log n * ArithmeticFunction.vonMangoldt n) by ring]
  have hsum_le := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_le
  have hpp2 : (1 / 4 : ℝ) * x⁻¹ ^ 3 *
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ 2 *
        (Real.log n * ArithmeticFunction.vonMangoldt n - (ArithmeticFunction.vonMangoldt n) ^ 2)) ≤ 20 := by
    have hstep1 : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ 2 *
        (Real.log n * ArithmeticFunction.vonMangoldt n - (ArithmeticFunction.vonMangoldt n) ^ 2)) ≤
        x ^ 2 * Real.log x * (Chebyshev.psi x - Chebyshev.theta x) := by
      have h1' : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ 2 *
          (Real.log n * ArithmeticFunction.vonMangoldt n - (ArithmeticFunction.vonMangoldt n) ^ 2)) ≤
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if n.Prime then 0 else x ^ 2 * Real.log x * ArithmeticFunction.vonMangoldt n := by
        apply Finset.sum_le_sum
        intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff hxpos.le).mp (Finset.mem_Icc.mp hn).2
        have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        split_ifs with hp
        · rw [vonMangoldt_apply_prime hp]; ring_nf; exact le_rfl
        · have hprod : (n : ℝ) ^ 2 * Real.log n ≤ x ^ 2 * Real.log x :=
            mul_le_mul (pow_le_pow_left₀ hnp.le hnx 2) (Real.log_le_log hnp hnx)
              (Real.log_nonneg (by exact_mod_cast hn1)) (by positivity)
          have hsub : Real.log n * ArithmeticFunction.vonMangoldt n - (ArithmeticFunction.vonMangoldt n) ^ 2 ≤
              Real.log n * ArithmeticFunction.vonMangoldt n := by linarith [sq_nonneg (ArithmeticFunction.vonMangoldt n)]
          calc
            (n : ℝ) ^ 2 * (Real.log n * ArithmeticFunction.vonMangoldt n - (ArithmeticFunction.vonMangoldt n) ^ 2)
              ≤ (n : ℝ) ^ 2 * (Real.log n * ArithmeticFunction.vonMangoldt n) :=
                mul_le_mul_of_nonneg_left hsub (by positivity)
            _ = ((n : ℝ) ^ 2 * Real.log n) * ArithmeticFunction.vonMangoldt n := by ring
            _ ≤ (x ^ 2 * Real.log x) * ArithmeticFunction.vonMangoldt n :=
                mul_le_mul_of_nonneg_right hprod vonMangoldt_nonneg
      refine h1'.trans_eq ?_
      have hrng : Finset.Ioc 0 ⌊x⌋₊ = Finset.Icc 1 ⌊x⌋₊ := by ext n; simp [Nat.succ_le_iff]
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, ← hrng, Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> rfl
    have hlogx : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
      have := log_le_rpow_div_pos (by linarith : (1 : ℝ) ≤ x) (by norm_num : (0 : ℝ) < 1 / 4); linarith
    have hprod : x⁻¹ ^ 3 * (x ^ 2 * (4 * x ^ (1 / 4 : ℝ)) * (16 * x ^ (5 / 8 : ℝ))) ≤ 64 := by
      have hr : x ^ (1 / 4 : ℝ) * x ^ (5 / 8 : ℝ) ≤ x := by
        rw [← Real.rpow_add hxpos]
        exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1 / 4 : ℝ) + 5 / 8 ≤ 1)).trans_eq
          (Real.rpow_one x)
      have hsimp : x⁻¹ ^ 3 * (x ^ 2 * (4 * x ^ (1 / 4 : ℝ)) * (16 * x ^ (5 / 8 : ℝ))) =
          64 * (x⁻¹ * (x ^ (1 / 4 : ℝ) * x ^ (5 / 8 : ℝ))) := by field_simp [hxpos.ne']; ring
      rw [hsimp]
      have : x⁻¹ * (x ^ (1 / 4 : ℝ) * x ^ (5 / 8 : ℝ)) ≤ 1 := by
        rw [← div_eq_inv_mul]; exact (div_le_one hxpos).mpr hr
      linarith
    have hψθ_nn : 0 ≤ Chebyshev.psi x - Chebyshev.theta x := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
      exact Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
    have hmul : x ^ 2 * Real.log x * (Chebyshev.psi x - Chebyshev.theta x) ≤
        x ^ 2 * (4 * x ^ (1 / 4 : ℝ)) * (16 * x ^ (5 / 8 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlogx (by positivity))
        (psi_sub_theta_le_rpow (by linarith)) hψθ_nn (by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left (hstep1.trans hmul) (show 0 ≤ (1 / 4 : ℝ) * x⁻¹ ^ 3 by positivity)
    linarith
  have ha1 := (abs_le.mp (h1 x hx)).2
  have ha2 := (abs_le.mp (h2 x hx)).1
  have ha3 := (abs_le.mp (h3 x hx)).2
  have hm1 : (1 / 4 : ℝ) * x⁻¹ ^ 2 *
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ 1 * Real.log n * ArithmeticFunction.vonMangoldt n) ≤
      (1 / 8 : ℝ) * Real.log x + C1 / 4 := by
    have := mul_le_mul_of_nonneg_left (by linarith :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ 1 * Real.log n * ArithmeticFunction.vonMangoldt n) ≤
      x ^ 2 / 2 * Real.log x + C1 * x ^ 2) (show 0 ≤ (1 / 4 : ℝ) * x⁻¹ ^ 2 by positivity)
    have heq : (1 / 4 : ℝ) * x⁻¹ ^ 2 * (x ^ 2 / 2 * Real.log x + C1 * x ^ 2) = (1 / 8 : ℝ) * Real.log x + C1 / 4 := by
      field_simp [hxpos.ne']; ring
    linarith
  have hm2 : -((1 / 4 : ℝ) * x⁻¹ ^ 3 *
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ 2 * Real.log n * ArithmeticFunction.vonMangoldt n)) ≤
      -(1 / 12 : ℝ) * Real.log x + C2 / 4 := by
    have := mul_le_mul_of_nonneg_left (by linarith :
      x ^ 3 / 3 * Real.log x - C2 * x ^ 3 ≤
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ 2 * Real.log n * ArithmeticFunction.vonMangoldt n))
      (show 0 ≤ (1 / 4 : ℝ) * x⁻¹ ^ 3 by positivity)
    have heq : (1 / 4 : ℝ) * x⁻¹ ^ 3 * (x ^ 3 / 3 * Real.log x - C2 * x ^ 3) = (1 / 12 : ℝ) * Real.log x - C2 / 4 := by
      field_simp [hxpos.ne']; ring
    linarith
  have hm3 : (1 / 16 : ℝ) * x⁻¹ ^ 4 *
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ 3 * Real.log n * ArithmeticFunction.vonMangoldt n) ≤
      (1 / 64 : ℝ) * Real.log x + C3 / 16 := by
    have := mul_le_mul_of_nonneg_left (by linarith :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n : ℝ) ^ 3 * Real.log n * ArithmeticFunction.vonMangoldt n) ≤
      x ^ 4 / 4 * Real.log x + C3 * x ^ 4) (show 0 ≤ (1 / 16 : ℝ) * x⁻¹ ^ 4 by positivity)
    have heq : (1 / 16 : ℝ) * x⁻¹ ^ 4 * (x ^ 4 / 4 * Real.log x + C3 * x ^ 4) = (1 / 64 : ℝ) * Real.log x + C3 / 16 := by
      field_simp [hxpos.ne']; ring
    linarith
  linarith

private lemma primeSum_sq_right_part {D3 D4 D5 : ℝ}
    (hd3 : ∀ x y : ℝ, 2 ≤ x → x ≤ y →
      |(∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, ((n : ℝ) ^ 3)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) -
        (((x ^ 2)⁻¹ / 2 * Real.log x) - ((y ^ 2)⁻¹ / 2 * Real.log y))| ≤ D3 * (x ^ 2)⁻¹)
    (hd4 : ∀ x y : ℝ, 2 ≤ x → x ≤ y →
      |(∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, ((n : ℝ) ^ 4)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) -
        (((x ^ 3)⁻¹ / 3 * Real.log x) - ((y ^ 3)⁻¹ / 3 * Real.log y))| ≤ D4 * (x ^ 3)⁻¹)
    (hd5 : ∀ x y : ℝ, 2 ≤ x → x ≤ y →
      |(∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, ((n : ℝ) ^ 5)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) -
        (((x ^ 4)⁻¹ / 4 * Real.log x) - ((y ^ 4)⁻¹ / 4 * Real.log y))| ≤ D5 * (x ^ 4)⁻¹)
    (hD3 : 0 ≤ D3) (hD4 : 0 ≤ D4) (hD5 : 0 ≤ D5) {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (dirCoeff x n) ^ 2) ≤ (11 / 192 : ℝ) * Real.log x + (D3 + D4 + D5 + 75) := by
  have hxpos : 0 < x := by linarith
  have hpt : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊,
      (dirCoeff x n) ^ 2 ≤
        (1 / 4 : ℝ) * x ^ 2 * (((n : ℝ) ^ 3)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) -
        (1 / 4 : ℝ) * x ^ 3 * (((n : ℝ) ^ 4)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) +
        (1 / 16 : ℝ) * x ^ 4 * (((n : ℝ) ^ 5)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) +
        (1 / 4 : ℝ) * x ^ 3 * (((n : ℝ) ^ 4)⁻¹ *
          (Real.log n * ArithmeticFunction.vonMangoldt n - (ArithmeticFunction.vonMangoldt n) ^ 2)) := by
    intro n hn
    have hgt : x < (n : ℝ) := (Nat.floor_lt hxpos.le).mp (Finset.mem_Ioc.mp hn).1
    rw [dirCoeff, mul_pow, dirWeight_sq_of_gt hxpos hgt]
    have hsq := vonMangoldt_sq_le_log_mul n
    have ha := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (1 / 4 : ℝ) * x ^ 2 * ((n : ℝ) ^ 3)⁻¹ by positivity)
    have hc := mul_le_mul_of_nonneg_left hsq (show 0 ≤ (1 / 16 : ℝ) * x ^ 4 * ((n : ℝ) ^ 5)⁻¹ by positivity)
    linarith [show (ArithmeticFunction.vonMangoldt n) ^ 2 *
        ((1 / 4 : ℝ) * x ^ 2 * ((n : ℝ) ^ 3)⁻¹ - (1 / 4 : ℝ) * x ^ 3 * ((n : ℝ) ^ 4)⁻¹ +
          (1 / 16 : ℝ) * x ^ 4 * ((n : ℝ) ^ 5)⁻¹) =
        (1 / 4 : ℝ) * x ^ 2 * ((n : ℝ) ^ 3)⁻¹ * (ArithmeticFunction.vonMangoldt n) ^ 2 -
        (1 / 4 : ℝ) * x ^ 3 * ((n : ℝ) ^ 4)⁻¹ * (ArithmeticFunction.vonMangoldt n) ^ 2 +
        (1 / 16 : ℝ) * x ^ 4 * ((n : ℝ) ^ 5)⁻¹ * (ArithmeticFunction.vonMangoldt n) ^ 2 by ring,
      show (1 / 4 : ℝ) * x ^ 2 * ((n : ℝ) ^ 3)⁻¹ * (Real.log n * ArithmeticFunction.vonMangoldt n) =
        (1 / 4 : ℝ) * x ^ 2 * (((n : ℝ) ^ 3)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) by ring,
      show (1 / 16 : ℝ) * x ^ 4 * ((n : ℝ) ^ 5)⁻¹ * (Real.log n * ArithmeticFunction.vonMangoldt n) =
        (1 / 16 : ℝ) * x ^ 4 * (((n : ℝ) ^ 5)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) by ring]
  have hsum_le := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_le
  have hb3 := (abs_le.mp (hd3 x y hx hxy)).2
  have hb4 := (abs_le.mp (hd4 x y hx hxy)).1
  have hb5 := (abs_le.mp (hd5 x y hx hxy)).2
  have hpp4_mul : (1 / 4 : ℝ) * x ^ 3 *
      (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, ((n : ℝ) ^ 4)⁻¹ *
        (Real.log n * ArithmeticFunction.vonMangoldt n - (ArithmeticFunction.vonMangoldt n) ^ 2)) ≤ 75 := by
    have := mul_le_mul_of_nonneg_left (primePower_tail_inv_pow4 hx hxy) (show 0 ≤ (1 / 4 : ℝ) * x ^ 3 by positivity)
    have heq : (1 / 4 : ℝ) * x ^ 3 * (300 * (x ^ 3)⁻¹) = 75 := by field_simp [hxpos.ne']; ring
    linarith
  set u : ℝ := x / y
  have hypos : 0 < y := by linarith
  have hu0 : 0 ≤ u := div_nonneg hxpos.le hypos.le
  have hu1 : u ≤ 1 := (div_le_one (by linarith)).mpr hxy
  have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hy_comb : -((1 / 8 : ℝ) * u ^ 2 - (1 / 12 : ℝ) * u ^ 3 + (1 / 64 : ℝ) * u ^ 4) * Real.log y ≤ 0 := by
    have hq : 0 ≤ (1 / 8 : ℝ) * u ^ 2 - (1 / 12 : ℝ) * u ^ 3 + (1 / 64 : ℝ) * u ^ 4 := by
      have : (1 / 8 : ℝ) * u ^ 2 - (1 / 12 : ℝ) * u ^ 3 + (1 / 64 : ℝ) * u ^ 4 =
          u ^ 2 * ((1 / 8 : ℝ) - (1 / 12 : ℝ) * u + (1 / 64 : ℝ) * u ^ 2) := by ring
      rw [this]; exact mul_nonneg (sq_nonneg u) (by nlinarith)
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) hlogy_nn
  have hm3 : (1 / 4 : ℝ) * x ^ 2 *
      (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, ((n : ℝ) ^ 3)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) ≤
      (1 / 8 : ℝ) * Real.log x - (1 / 8 : ℝ) * u ^ 2 * Real.log y + D3 / 4 := by
    have := mul_le_mul_of_nonneg_left (by linarith :
      (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, ((n : ℝ) ^ 3)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) ≤
      ((x ^ 2)⁻¹ / 2 * Real.log x - (y ^ 2)⁻¹ / 2 * Real.log y) + D3 * (x ^ 2)⁻¹)
      (show 0 ≤ (1 / 4 : ℝ) * x ^ 2 by positivity)
    have heq : (1 / 4 : ℝ) * x ^ 2 * (((x ^ 2)⁻¹ / 2 * Real.log x - (y ^ 2)⁻¹ / 2 * Real.log y) + D3 * (x ^ 2)⁻¹) =
        (1 / 8 : ℝ) * Real.log x - (1 / 8 : ℝ) * u ^ 2 * Real.log y + D3 / 4 := by
      dsimp [u]; field_simp [hxpos.ne', (show y ≠ 0 by linarith)]; ring
    linarith
  have hm4 : -((1 / 4 : ℝ) * x ^ 3 *
      (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, ((n : ℝ) ^ 4)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n)) ≤
      -(1 / 12 : ℝ) * Real.log x + (1 / 12 : ℝ) * u ^ 3 * Real.log y + D4 / 4 := by
    have := mul_le_mul_of_nonneg_left (by linarith :
      ((x ^ 3)⁻¹ / 3 * Real.log x - (y ^ 3)⁻¹ / 3 * Real.log y) - D4 * (x ^ 3)⁻¹ ≤
      (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, ((n : ℝ) ^ 4)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n))
      (show 0 ≤ (1 / 4 : ℝ) * x ^ 3 by positivity)
    have heq : (1 / 4 : ℝ) * x ^ 3 * (((x ^ 3)⁻¹ / 3 * Real.log x - (y ^ 3)⁻¹ / 3 * Real.log y) - D4 * (x ^ 3)⁻¹) =
        (1 / 12 : ℝ) * Real.log x - (1 / 12 : ℝ) * u ^ 3 * Real.log y - D4 / 4 := by
      dsimp [u]; field_simp [hxpos.ne', (show y ≠ 0 by linarith)]; ring
    linarith
  have hm5 : (1 / 16 : ℝ) * x ^ 4 *
      (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, ((n : ℝ) ^ 5)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) ≤
      (1 / 64 : ℝ) * Real.log x - (1 / 64 : ℝ) * u ^ 4 * Real.log y + D5 / 16 := by
    have := mul_le_mul_of_nonneg_left (by linarith :
      (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, ((n : ℝ) ^ 5)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) ≤
      ((x ^ 4)⁻¹ / 4 * Real.log x - (y ^ 4)⁻¹ / 4 * Real.log y) + D5 * (x ^ 4)⁻¹)
      (show 0 ≤ (1 / 16 : ℝ) * x ^ 4 by positivity)
    have heq : (1 / 16 : ℝ) * x ^ 4 * (((x ^ 4)⁻¹ / 4 * Real.log x - (y ^ 4)⁻¹ / 4 * Real.log y) + D5 * (x ^ 4)⁻¹) =
        (1 / 64 : ℝ) * Real.log x - (1 / 64 : ℝ) * u ^ 4 * Real.log y + D5 / 16 := by
      dsimp [u]; field_simp [hxpos.ne', (show y ≠ 0 by linarith)]; ring
    linarith
  linarith

/-- Main diagonal sum bound: sum_{1 <= n <= N} (dirCoeff x n)^2 <= (11/96) log x + C. -/
theorem primeSum_sq_le
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → ∀ N : ℕ,
      (∑ n ∈ Finset.Icc 1 N, (dirCoeff x n) ^ 2) ≤ (11 / 96 : ℝ) * Real.log x + C := by
  obtain ⟨C1, hC1, h1⟩ := sum_pow_log_mangoldt_approx hRH 1 (by norm_num)
  obtain ⟨C2, hC2, h2⟩ := sum_pow_log_mangoldt_approx hRH 2 (by norm_num)
  obtain ⟨C3, hC3, h3⟩ := sum_pow_log_mangoldt_approx hRH 3 (by norm_num)
  obtain ⟨D3, hD3, hd3⟩ := sum_inv_pow_log_mangoldt_approx hRH 3 (by norm_num)
  obtain ⟨D4, hD4, hd4⟩ := sum_inv_pow_log_mangoldt_approx hRH 4 (by norm_num)
  obtain ⟨D5, hD5, hd5⟩ := sum_inv_pow_log_mangoldt_approx hRH 5 (by norm_num)
  refine ⟨C1 + C2 + C3 + D3 + D4 + D5 + 100, by positivity, fun x hx N => ?_⟩
  by_cases hx2 : x < 2
  · have := primeSum_sq_small hx hx2 N
    have hln : 0 ≤ Real.log x := Real.log_nonneg hx
    linarith
  · have hxge2 : 2 ≤ x := le_of_not_gt hx2
    let M : ℕ := max N ⌊x⌋₊
    let y : ℝ := (M : ℝ) + 1
    have hxy : x ≤ y := by
      have h1' : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
      have h2' : (⌊x⌋₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right N ⌊x⌋₊
      dsimp [y]; linarith
    have hfy : ⌊y⌋₊ = M + 1 := by dsimp [y]; rw [← Nat.cast_one, ← Nat.cast_add, Nat.floor_natCast]
    have hsub : (∑ n ∈ Finset.Icc 1 N, (dirCoeff x n) ^ 2) ≤
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dirCoeff x n) ^ 2) + (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (dirCoeff x n) ^ 2) := by
      rw [hfy]
      have hNle : N ≤ M + 1 := le_trans (le_max_left _ _) (Nat.le_succ _)
      have hle : (∑ n ∈ Finset.Icc 1 N, (dirCoeff x n) ^ 2) ≤ ∑ n ∈ Finset.Icc 1 (M + 1), (dirCoeff x n) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hNle) (fun _ _ _ => sq_nonneg _)
      have hsplit : Finset.Icc 1 (M + 1) = Finset.Icc 1 ⌊x⌋₊ ∪ Finset.Ioc ⌊x⌋₊ (M + 1) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        have : ⌊x⌋₊ ≤ M + 1 := le_trans (le_max_right _ _) (Nat.le_succ _); omega
      have hdisj : Disjoint (Finset.Icc 1 ⌊x⌋₊) (Finset.Ioc ⌊x⌋₊ (M + 1)) := by
        rw [Finset.disjoint_left]; intro n a b; simp only [Finset.mem_Icc, Finset.mem_Ioc] at a b; omega
      rw [hsplit, Finset.sum_union hdisj] at hle
      exact hle
    have h1' : ∀ z : ℝ, 2 ≤ z → |(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (n : ℝ) ^ 1 * Real.log n * ArithmeticFunction.vonMangoldt n) -
        z ^ 2 / 2 * Real.log z| ≤ C1 * z ^ 2 := fun z hz => by
      have := h1 z hz; norm_num at this; simpa only [pow_one] using this
    have h2' : ∀ z : ℝ, 2 ≤ z → |(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (n : ℝ) ^ 2 * Real.log n * ArithmeticFunction.vonMangoldt n) -
        z ^ 3 / 3 * Real.log z| ≤ C2 * z ^ 3 := fun z hz => by
      have := h2 z hz; norm_num at this; exact this
    have h3' : ∀ z : ℝ, 2 ≤ z → |(∑ n ∈ Finset.Icc 1 ⌊z⌋₊, (n : ℝ) ^ 3 * Real.log n * ArithmeticFunction.vonMangoldt n) -
        z ^ 4 / 4 * Real.log z| ≤ C3 * z ^ 4 := fun z hz => by
      have := h3 z hz; norm_num at this; exact this
    have hd3' : ∀ z w : ℝ, 2 ≤ z → z ≤ w →
        |(∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊w⌋₊, ((n : ℝ) ^ 3)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) -
          (((z ^ 2)⁻¹ / 2 * Real.log z) - ((w ^ 2)⁻¹ / 2 * Real.log w))| ≤ D3 * (z ^ 2)⁻¹ := fun z w hz hzw => by
      have := hd3 z w hz hzw; norm_num at this; exact this
    have hd4' : ∀ z w : ℝ, 2 ≤ z → z ≤ w →
        |(∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊w⌋₊, ((n : ℝ) ^ 4)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) -
          (((z ^ 3)⁻¹ / 3 * Real.log z) - ((w ^ 3)⁻¹ / 3 * Real.log w))| ≤ D4 * (z ^ 3)⁻¹ := fun z w hz hzw => by
      have := hd4 z w hz hzw; norm_num at this; exact this
    have hd5' : ∀ z w : ℝ, 2 ≤ z → z ≤ w →
        |(∑ n ∈ Finset.Ioc ⌊z⌋₊ ⌊w⌋₊, ((n : ℝ) ^ 5)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) -
          (((z ^ 4)⁻¹ / 4 * Real.log z) - ((w ^ 4)⁻¹ / 4 * Real.log w))| ≤ D5 * (z ^ 4)⁻¹ := fun z w hz hzw => by
      have := hd5 z w hz hzw; norm_num at this; exact this
    have hl := primeSum_sq_left_part h1' h2' h3' hC1 hC2 hC3 hxge2
    have hr := primeSum_sq_right_part hd3' hd4' hd5' hD3 hD4 hD5 hxge2 hxy
    linarith

private lemma primeSum_lin_sq_left {x : ℝ} (hx : 1 ≤ x) (N : ℕ) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ x), (n : ℝ) * (dirCoeff x n) ^ 2) ≤
      2 * x * Real.log x := by
  have hxpos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hpt : ∀ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ x),
      (n : ℝ) * (dirCoeff x n) ^ 2 ≤ (1 / 4 : ℝ) * Real.log x * ArithmeticFunction.vonMangoldt n := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have hn1 : 1 ≤ n := hn.1.1
    have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hnx : (n : ℝ) ≤ x := hn.2
    have hw := dirWeight_le_of_le hxpos hn1 hnx
    have hw2 : (dirWeight x n) ^ 2 ≤ (1 / 4 : ℝ) * (n : ℝ) / x ^ 2 := by
      have hs := pow_le_pow_left₀ (dirWeight_nonneg hxpos n) hw 2
      rw [div_pow, mul_pow, Real.sq_sqrt hnp.le] at hs
      linarith [show ((1 / 2 : ℝ) ^ 2 * (n : ℝ)) / x ^ 2 = (1 / 4 : ℝ) * (n : ℝ) / x ^ 2 by ring]
    have hlam2 : (ArithmeticFunction.vonMangoldt n) ^ 2 ≤ Real.log x * ArithmeticFunction.vonMangoldt n :=
      (vonMangoldt_sq_le_log_mul n).trans
        (mul_le_mul_of_nonneg_right (Real.log_le_log hnp hnx) vonMangoldt_nonneg)
    have hnx2 : (n : ℝ) ^ 2 / x ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hxpos)).mpr (pow_le_pow_left₀ hnp.le hnx 2)
    unfold dirCoeff; rw [mul_pow]
    calc
      (n : ℝ) * ((ArithmeticFunction.vonMangoldt n) ^ 2 * (dirWeight x n) ^ 2)
        ≤ (n : ℝ) * ((Real.log x * ArithmeticFunction.vonMangoldt n) * ((1 / 4 : ℝ) * (n : ℝ) / x ^ 2)) := by gcongr
      _ = (1 / 4 : ℝ) * ((n : ℝ) ^ 2 / x ^ 2) * (Real.log x * ArithmeticFunction.vonMangoldt n) := by ring
      _ ≤ (1 / 4 : ℝ) * 1 * (Real.log x * ArithmeticFunction.vonMangoldt n) := by
          have h0 : 0 ≤ Real.log x * ArithmeticFunction.vonMangoldt n := mul_nonneg hlog_nn vonMangoldt_nonneg
          gcongr
      _ = (1 / 4 : ℝ) * Real.log x * ArithmeticFunction.vonMangoldt n := by ring
  have hsub : (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ x) ⊆ Finset.Icc 1 ⌊x⌋₊ := by
    intro n hn; rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact Finset.mem_Icc.mpr ⟨hn.1.1, Nat.le_floor hn.2⟩
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 / 4 : ℝ) * Real.log x * ArithmeticFunction.vonMangoldt n :=
        (Finset.sum_le_sum hpt).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => mul_nonneg (by positivity) vonMangoldt_nonneg))
    _ = (1 / 4 : ℝ) * Real.log x * Chebyshev.psi x := by rw [← Finset.mul_sum, ← psi_eq_sum_Icc]
    _ ≤ (1 / 4 : ℝ) * Real.log x * (6 * x) := by gcongr; exact psi_le_six_mul hxpos.le
    _ ≤ 2 * x * Real.log x := by nlinarith

private lemma sum_inv_sq_log_mangoldt_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, ((n : ℝ) ^ 2)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) ≤
      18 * (Real.log x + 1) / x := by
  have hxpos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  let f : ℝ → ℝ := fun u => (u ^ 2)⁻¹ * Real.log u
  let df : ℝ → ℝ := fun u => -((2 : ℝ) * (u ^ 3)⁻¹ * Real.log u) + (u ^ 3)⁻¹
  have hd : ∀ t ∈ Set.Icc x y, HasDerivAt f (df t) t := fun t ht =>
    hasDerivAt_inv_pow_mul_log (by norm_num) (by linarith [ht.1])
  have hdeq : ∀ t ∈ Set.Icc x y, deriv f t = df t := fun t ht => (hd t ht).deriv
  have hdf_cont : ContinuousOn df (Set.Icc x y) := by
    intro t ht; have ht0 : t ≠ 0 := by linarith [ht.1]
    have hpk : t ^ 3 ≠ 0 := pow_ne_zero 3 ht0
    dsimp [df]; fun_prop (disch := assumption)
  have hf_int : IntegrableOn (deriv f) (Set.Icc x y) :=
    (hdf_cont.congr (fun t ht => hdeq t ht)).integrableOn_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul (f := f) (c := ArithmeticFunction.vonMangoldt)
    hxpos.le hxy (fun t ht => (hd t ht).differentiableAt) hf_int
  change (∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, f n * ArithmeticFunction.vonMangoldt n) ≤ _
  rw [habel, ← psi_eq_sum_Icc_zero, ← psi_eq_sum_Icc_zero]
  have hfy_le : f y * Chebyshev.psi y ≤ 6 * (Real.log x + 1) / x := by
    have hypos : 0 < y := by linarith
    have hlog_yx : Real.log y ≤ Real.log x + y / x := by
      have h1' := Real.log_le_sub_one_of_pos (div_pos hypos hxpos)
      rw [Real.log_div hypos.ne' hxpos.ne'] at h1'; linarith
    have h2' : f y * Chebyshev.psi y ≤ 6 * (Real.log y / y) := by
      dsimp [f]
      have h1' : (y ^ 2)⁻¹ * Real.log y * Chebyshev.psi y ≤ (y ^ 2)⁻¹ * Real.log y * (6 * y) := by
        have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ y); gcongr; exact psi_le_six_mul hypos.le
      have heq : (y ^ 2)⁻¹ * Real.log y * (6 * y) = 6 * (Real.log y / y) := by field_simp [hypos.ne']
      linarith
    have h3' : Real.log y / y ≤ (Real.log x + 1) / x := by
      rw [div_le_div_iff₀ hypos hxpos]
      have hm := mul_le_mul_of_nonneg_left hlog_yx hxpos.le
      rw [mul_add, mul_div_cancel₀ _ hxpos.ne'] at hm
      nlinarith [hlog_nn]
    have h4' : 6 * (Real.log y / y) ≤ 6 * (Real.log x + 1) / x := by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left h3' (by norm_num)
    linarith
  have hfx_nn : 0 ≤ f x * Chebyshev.psi x := by
    dsimp [f]; exact mul_nonneg (by positivity) (Chebyshev.psi_nonneg x)
  have hint_le : -(∫ t in Set.Ioc x y, deriv f t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) ≤
      12 * (Real.log x + 1) / x := by
    have hpt' : ∀ t ∈ Set.Ioc x y,
        -(deriv f t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n) ≤
          12 * ((t ^ 2)⁻¹ * Real.log t) := by
      intro t ht
      rw [hdeq t (Set.Ioc_subset_Icc_self ht), ← psi_eq_sum_Icc_zero]
      have ht0 : 0 < t := by linarith [ht.1]
      have hneg_df : -df t ≤ 2 * (t ^ 3)⁻¹ * Real.log t := by
        dsimp [df]; linarith [inv_nonneg.mpr (pow_nonneg ht0.le 3)]
      have hψnn : 0 ≤ Chebyshev.psi t := Chebyshev.psi_nonneg t
      have hlt_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith [ht.1])
      calc
        -(df t * Chebyshev.psi t) = (-df t) * Chebyshev.psi t := by ring
        _ ≤ (2 * (t ^ 3)⁻¹ * Real.log t) * (6 * t) := by
            by_cases hnd : 0 ≤ -df t
            · exact mul_le_mul hneg_df (psi_le_six_mul ht0.le) hψnn (by positivity)
            · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hnd) hψnn).trans (by positivity)
        _ = 12 * ((t ^ 2)⁻¹ * Real.log t) := by field_simp [ht0.ne']; ring
    have hint_lhs : IntegrableOn (fun t : ℝ => -(deriv f t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n)) (Set.Ioc x y) := by
      have hdf_m : Measurable df := by dsimp [df]; fun_prop
      have heq_f : Set.EqOn (fun t : ℝ => -(deriv f t * ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, ArithmeticFunction.vonMangoldt n))
          (fun t : ℝ => -(df t * Chebyshev.psi t)) (Set.Ioc x y) := fun t ht => by
        dsimp only
        rw [hdeq t (Set.Ioc_subset_Icc_self ht), ← psi_eq_sum_Icc_zero]
      refine (Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne
        (hdf_m.mul psi_measurable).neg.aestronglyMeasurable
        (M := ((2 * Real.log y + 1) * (x ^ 3)⁻¹) * (6 * y)) ?_).congr_fun heq_f.symm measurableSet_Ioc
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      change ‖-(df t * Chebyshev.psi t)‖ ≤ _
      rw [norm_neg, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have ht0 : 0 < t := by linarith [ht.1]
      have ht1 : 1 ≤ t := by linarith [ht.1]
      have hlogt_nn : 0 ≤ Real.log t := Real.log_nonneg ht1
      have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
      have hdf_abs : |df t| ≤ (2 * Real.log y + 1) * (x ^ 3)⁻¹ := by
        have htri : |df t| ≤ (2 : ℝ) * (t ^ 3)⁻¹ * Real.log t + (t ^ 3)⁻¹ := by
          calc
            |df t| = |-((2 : ℝ) * (t ^ 3)⁻¹ * Real.log t) + (t ^ 3)⁻¹| := rfl
            _ ≤ |-((2 : ℝ) * (t ^ 3)⁻¹ * Real.log t)| + |(t ^ 3)⁻¹| := abs_add_le _ _
            _ = (2 : ℝ) * (t ^ 3)⁻¹ * Real.log t + (t ^ 3)⁻¹ := by
                rw [abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        have hinv : (t ^ 3)⁻¹ ≤ (x ^ 3)⁻¹ := inv_anti₀ (pow_pos hxpos _) (pow_le_pow_left₀ hxpos.le ht.1.le _)
        have hlogt : Real.log t ≤ Real.log y := Real.log_le_log ht0 ht.2
        have h1' : (2 : ℝ) * (t ^ 3)⁻¹ * Real.log t ≤ 2 * (x ^ 3)⁻¹ * Real.log y := by gcongr
        linarith
      have hψb : |Chebyshev.psi t| ≤ 6 * y := by
        rw [abs_of_nonneg (Chebyshev.psi_nonneg t)]
        exact (psi_le_six_mul ht0.le).trans (by linarith [ht.2])
      exact mul_le_mul hdf_abs hψb (abs_nonneg _) (by positivity)
    have hint_rhs : IntegrableOn (fun t : ℝ => (12 : ℝ) * ((t ^ 2)⁻¹ * Real.log t)) (Set.Ioc x y) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
      intro t ht; have ht0 : t ≠ 0 := by linarith [ht.1]
      have hp0 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
      fun_prop (disch := assumption)
    rw [← integral_neg]
    have hmono := setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpt'
    rw [integral_const_mul] at hmono
    have hrhs : (∫ a in Set.Ioc x y, (a ^ 2)⁻¹ * Real.log a) = ∫ a in x..y, (a ^ 2)⁻¹ * Real.log a :=
      (intervalIntegral.integral_of_le hxy).symm
    rw [hrhs, integral_inv_pow_mul_log_eq (by norm_num : 2 ≤ 2) hxpos hxy] at hmono
    norm_num at hmono
    have hy_nn : 0 ≤ y⁻¹ * (Real.log y + 1) :=
      mul_nonneg (inv_nonneg.mpr (by linarith)) (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ y)])
    have heq : x⁻¹ * (Real.log x + 1) = (Real.log x + 1) / x := by field_simp [hxpos.ne']
    have h12 : 12 * ((Real.log x + 1) / x) = 12 * (Real.log x + 1) / x := by ring
    linarith
  have h18 : 6 * (Real.log x + 1) / x + 12 * (Real.log x + 1) / x = 18 * (Real.log x + 1) / x := by ring
  linarith [hfy_le, hfx_nn, hint_le, h18]

private lemma primeSum_lin_sq_right {x : ℝ} (hx : 1 ≤ x) (N : ℕ) :
    (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬((n : ℝ) ≤ x)), (n : ℝ) * (dirCoeff x n) ^ 2) ≤
      90 * x * (Real.log x + 1) := by
  have hxpos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  let M : ℕ := max N ⌊x⌋₊
  let y : ℝ := (M : ℝ) + 1
  have hxy : x ≤ y := by
    have h1' : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2' : (⌊x⌋₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right N ⌊x⌋₊
    dsimp [y]; linarith
  have hfy : ⌊y⌋₊ = M + 1 := by dsimp [y]; rw [← Nat.cast_one, ← Nat.cast_add, Nat.floor_natCast]
  have hsub : (Finset.Icc 1 N).filter (fun n : ℕ => ¬((n : ℝ) ≤ x)) ⊆ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    intro n hn; rw [Finset.mem_filter, Finset.mem_Icc] at hn; rw [Finset.mem_Ioc, hfy]
    have hgt : x < (n : ℝ) := lt_of_not_ge hn.2
    have hnm : n ≤ M := le_trans hn.1.2 (le_max_left _ _)
    exact ⟨(Nat.floor_lt hxpos.le).mpr hgt, by omega⟩
  have hpt : ∀ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊,
      (n : ℝ) * (dirCoeff x n) ^ 2 ≤
        (1 / 4 : ℝ) * x ^ 2 * (((n : ℝ) ^ 2)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) := by
    intro n hn
    have hgt : x < (n : ℝ) := (Nat.floor_lt hxpos.le).mp (Finset.mem_Ioc.mp hn).1
    have hnp : (0 : ℝ) < n := lt_trans hxpos hgt
    have hw := dirWeight_le_of_gt hxpos hgt
    have hw2 : (dirWeight x n) ^ 2 ≤ (1 / 4 : ℝ) * x ^ 2 / ((n : ℝ) ^ 3) := by
      have hs := pow_le_pow_left₀ (dirWeight_nonneg hxpos n) hw 2
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hnp.le] at hs
      have heq : ((1 / 2 : ℝ) ^ 2 * x ^ 2) / ((n : ℝ) ^ 2 * (n : ℝ)) = (1 / 4 : ℝ) * x ^ 2 / (n : ℝ) ^ 3 := by
        rw [pow_succ]; ring
      linarith
    unfold dirCoeff; rw [mul_pow]
    calc
      (n : ℝ) * ((ArithmeticFunction.vonMangoldt n) ^ 2 * (dirWeight x n) ^ 2)
        ≤ (n : ℝ) * ((Real.log n * ArithmeticFunction.vonMangoldt n) * ((1 / 4 : ℝ) * x ^ 2 / (n : ℝ) ^ 3)) := by
          have := vonMangoldt_sq_le_log_mul n; gcongr
      _ = (1 / 4 : ℝ) * x ^ 2 * (((n : ℝ) ^ 2)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) := by
          field_simp [hnp.ne']
  have hstep1 :
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬((n : ℝ) ≤ x)), (n : ℝ) * (dirCoeff x n) ^ 2) ≤
      (1 / 4 : ℝ) * x ^ 2 * ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊,
        (((n : ℝ) ^ 2)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) := by
    calc
      _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (n : ℝ) * (dirCoeff x n) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ ∑ n ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊,
          (1 / 4 : ℝ) * x ^ 2 * (((n : ℝ) ^ 2)⁻¹ * Real.log n * ArithmeticFunction.vonMangoldt n) :=
          Finset.sum_le_sum hpt
      _ = _ := by rw [← Finset.mul_sum]
  have hcomb := sum_inv_sq_log_mangoldt_le hx hxy
  have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ (1 / 4 : ℝ) * x ^ 2 by positivity)
  have heq : (1 / 4 : ℝ) * x ^ 2 * (18 * (Real.log x + 1) / x) = (9 / 2 : ℝ) * x * (Real.log x + 1) := by
    field_simp [hxpos.ne']; ring
  nlinarith

/-- MV74 linear-weighted error sum: sum_{1 <= n <= N} n * (dirCoeff x n)^2 <= C * x * (log x + 1). -/
theorem primeSum_lin_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ∀ N : ℕ,
      (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (dirCoeff x n) ^ 2) ≤ C * x * (Real.log x + 1) := by
  refine ⟨100, by norm_num, fun x hx N => ?_⟩
  have hsplit : (∑ n ∈ Finset.Icc 1 N, (n : ℝ) * (dirCoeff x n) ^ 2) =
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => (n : ℝ) ≤ x), (n : ℝ) * (dirCoeff x n) ^ 2) +
      (∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ¬((n : ℝ) ≤ x)), (n : ℝ) * (dirCoeff x n) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have h1 := primeSum_lin_sq_left hx N
  have h2 := primeSum_lin_sq_right hx N
  have hxpos : 0 < x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  nlinarith

/-- Elementary sum-integral comparison for n^{-5/4} on (N, M]. -/
private lemma sum_rpow_neg_five_fourths_le {N M : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Ioc N M, (n : ℝ) ^ (-(5 / 4 : ℝ))) ≤ 4 / (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  by_cases hNM : N ≤ M
  · have hstep : ∀ k : ℕ, (∑ n ∈ Finset.Ioc N (N + k), (n : ℝ) ^ (-(5 / 4 : ℝ))) ≤
        4 * ((N : ℝ) ^ (-(1 / 4 : ℝ)) - ((N + k : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
      intro k
      induction k with
      | zero => simp
      | succ r ihr =>
        have hs : Finset.Ioc N (N + (r + 1)) = insert (N + r + 1) (Finset.Ioc N (N + r)) := by
          ext a; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp)]
        have ha : (0 : ℝ) < (N + r : ℕ) := by positivity
        have hb : (0 : ℝ) < (N + r + 1 : ℕ) := by positivity
        have hab : ((N + r : ℕ) : ℝ) ≤ ((N + r + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N + r ≤ N + r + 1)
        have hpt_int : ((N + r + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) ≤
            ∫ t in Set.Ioc ((N + r : ℕ) : ℝ) ((N + r + 1 : ℕ) : ℝ), t ^ (-(5 / 4 : ℝ)) := by
          have hint_c : IntegrableOn (fun _ : ℝ => ((N + r + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)))
              (Set.Ioc ((N + r : ℕ) : ℝ) ((N + r + 1 : ℕ) : ℝ)) := integrableOn_const measure_Ioc_lt_top.ne
          have hint_r : IntegrableOn (fun t : ℝ => t ^ (-(5 / 4 : ℝ)))
              (Set.Ioc ((N + r : ℕ) : ℝ) ((N + r + 1 : ℕ) : ℝ)) := by
            refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
            intro t ht; have ht0 : t ≠ 0 := by linarith [ht.1]
            exact (Real.continuousAt_rpow_const t _ (Or.inl ht0)).continuousWithinAt
          have hmono := setIntegral_mono_on hint_c hint_r measurableSet_Ioc (fun t ht => by
            have ht0 : 0 < t := lt_trans ha ht.1
            rw [Real.rpow_neg hb.le, Real.rpow_neg ht0.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos ht0 _) (Real.rpow_le_rpow ht0.le ht.2 (by norm_num)))
          rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul] at hmono
          have hlen : ((N + r + 1 : ℕ) : ℝ) - ((N + r : ℕ) : ℝ) = 1 := by push_cast; ring
          rw [hlen, one_mul] at hmono
          exact hmono
        rw [integral_rpow_Ioc_pos (by norm_num) ha hab] at hpt_int
        have hrew : (((N + r + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ) + 1) - ((N + r : ℕ) : ℝ) ^ (-(5 / 4 : ℝ) + 1)) /
            (-(5 / 4 : ℝ) + 1) =
            4 * (((N + r : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) - ((N + r + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
          have : -(5 / 4 : ℝ) + 1 = -(1 / 4 : ℝ) := by norm_num
          rw [this]; ring
        rw [hrew] at hpt_int
        have hcast : ((N + (r + 1) : ℕ) : ℝ) = ((N + r + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]
        linarith
    have hM := hstep (M - N)
    rw [show N + (M - N) = M by omega] at hM
    have hMnn : 0 ≤ (M : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (Nat.cast_nonneg M) _
    have hdiv : 4 * (N : ℝ) ^ (-(1 / 4 : ℝ)) = 4 / (N : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_neg hNpos.le, div_eq_mul_inv 4]
    linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

/-- Absolute tail bound for the Dirichlet series sum_{n > N} |dirCoeff x n| when x <= N. -/
theorem primeSum_abs_tail_le {x : ℝ} (hx : 1 ≤ x) {N M : ℕ} (hxN : x ≤ (N : ℝ)) :
    (∑ n ∈ Finset.Ioc N M, |dirCoeff x n|) ≤ 16 * x / (N : ℝ) ^ (1 / 4 : ℝ) := by
  have hxpos : 0 < x := by linarith
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) ≤ (N : ℝ) := le_trans hx hxN
    exact_mod_cast this
  have hpt : ∀ n ∈ Finset.Ioc N M, |dirCoeff x n| ≤ 4 * x * ((n : ℝ) ^ (-(5 / 4 : ℝ))) := by
    intro n hn
    have hNn : N < n := (Finset.mem_Ioc.mp hn).1
    have hgt : x < (n : ℝ) := lt_of_le_of_lt hxN (by exact_mod_cast hNn)
    have hnp : (0 : ℝ) < n := lt_trans hxpos hgt
    have hn1 : (1 : ℝ) ≤ n := by linarith
    rw [abs_of_nonneg (dirCoeff_nonneg hxpos n)]
    have hw := dirWeight_le_of_gt hxpos hgt
    have hlog : Real.log n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have := log_le_rpow_div_pos hn1 (by norm_num : (0 : ℝ) < 1 / 4); linarith
    have hprod : (4 * (n : ℝ) ^ (1 / 4 : ℝ)) * ((1 / 2 : ℝ) * x / ((n : ℝ) * Real.sqrt n)) =
        2 * x * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      have hden : (n : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hnp]; norm_num
      rw [hden, div_eq_mul_inv ((1 / 2 : ℝ) * x), ← Real.rpow_neg hnp.le]
      calc
        4 * (n : ℝ) ^ (1 / 4 : ℝ) * ((1 / 2 : ℝ) * x * (n : ℝ) ^ (-(3 / 2 : ℝ)))
          = 2 * x * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
        _ = 2 * x * (n : ℝ) ^ (-(5 / 4 : ℝ)) := by rw [← Real.rpow_add hnp]; congr 2; norm_num
    unfold dirCoeff
    have h1 := mul_le_mul (vonMangoldt_le_log.trans hlog) hw (dirWeight_nonneg hxpos n) (by positivity)
    rw [hprod] at h1
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * x) (Real.rpow_nonneg hnp.le (-(5 / 4 : ℝ)))]
  have hsum : (∑ n ∈ Finset.Ioc N M, |dirCoeff x n|) ≤
      4 * x * ∑ n ∈ Finset.Ioc N M, (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
  have hcmp := sum_rpow_neg_five_fourths_le (M := M) hN1
  have hmul := mul_le_mul_of_nonneg_left hcmp (by positivity : (0 : ℝ) ≤ 4 * x)
  linarith [show 4 * x * (4 / (N : ℝ) ^ (1 / 4 : ℝ)) = 16 * x / (N : ℝ) ^ (1 / 4 : ℝ) by ring]

theorem summable_abs_dirCoeff {x : ℝ} (hx : 1 ≤ x) :
    Summable (fun n : ℕ => |dirCoeff x n|) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge x
  refine summable_of_sum_range_le (c := (∑ n ∈ Finset.Icc 0 N₀, |dirCoeff x n|) +
      16 * x / (N₀ : ℝ) ^ (1 / 4 : ℝ)) (fun _ => abs_nonneg _) fun m => ?_
  by_cases hm : m ≤ N₀ + 1
  · have hsub : Finset.range m ⊆ Finset.Icc 0 N₀ := by
      intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  · have hsplit : Finset.range m = Finset.Icc 0 N₀ ∪ Finset.Ioc N₀ (m - 1) := by
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 0 N₀) (Finset.Ioc N₀ (m - 1)) := by
      rw [Finset.disjoint_left]; intro n a b; simp only [Finset.mem_Icc, Finset.mem_Ioc] at a b; omega
    rw [hsplit, Finset.sum_union hdisj]
    exact add_le_add le_rfl (primeSum_abs_tail_le hx hN₀)

end Conjectures.PaperProblems.PrimitiveLLineSimpleGain.PrimeSum
