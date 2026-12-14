import Conjectures.Goldbach.Ogp12SmallPrimes.Dirichlet
import Conjectures.Goldbach.Ogp12SmallPrimes.Quadratic

namespace Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse

open Finset Filter Topology
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux (logInv logInv_drop abelWeight abelWeight_drop dirWeight dirWeight_eq dirWeight_abel firstTerms firstTerms_range abel_limit prime_range)
noncomputable section

lemma tendsto_abel {δ : ℕ} (hδ : 0 < δ) : ∃ b : ℝ, Tendsto (fun N => ∑ n ∈ range (N + 1),
    abelWeight n * twistedPrime δ n) atTop (𝓝 b) := by
  obtain ⟨C, hc, h⟩ := balance_bound hδ
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n := ht.eventually (eventually_ge_atTop _)
  have hs : Summable (fun n => (abelWeight (n + 1) - abelWeight n) * primeBalance δ n) := by
    refine (logInv_drop.mul_left (C * 2)).of_norm_bounded_eventually_nat ?_
    filter_upwards [h, hev, eventually_ge_atTop 1] with n he hl hn
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ?_
    rw [mul_div_assoc, mul_left_comm, mul_assoc C]
    exact mul_le_mul_of_nonneg_left (abelWeight_drop n hn hl) hc.le
  have hend : Tendsto (fun n => abelWeight n * primeBalance δ n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Real.norm_eq_abs]
    have hz : Tendsto (fun n : ℕ => C / Real.log n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ht
    refine squeeze_zero' (Eventually.of_forall fun n => abs_nonneg _) ?_ hz
    filter_upwards [h, hev, eventually_ge_atTop 1] with n he hl hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hl' : 0 < Real.log n := by linarith
    rw [abs_mul, abelWeight, logInv, abs_of_pos (by positivity : 0 < 1 / Real.log n / n)]
    refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
    field_simp
    nlinarith
  refine ⟨_, (hend.sub hs.tendsto_sum_tsum_nat).congr' (Eventually.of_forall fun n => ?_)⟩
  simpa only [smul_eq_mul, Nat.add_sub_cancel, primeBalance] using
    (sum_range_by_parts abelWeight (twistedPrime δ) (n + 1)).symm

def signedRecip (δ p : ℕ) : ℝ := if p.Prime then (((roots δ p).card : ℝ) - 1) / p else 0

def logFactor (δ p : ℕ) : ℝ := if p.Prime then Real.log (factor δ p) else 0

def movingFactor (δ : ℕ) (s : ℝ) (p : ℕ) := rootEuler δ s p / (1 - 1 / (p : ℝ) ^ s)

def movingLog (δ : ℕ) (s : ℝ) (p : ℕ) := if p.Prime then Real.log (movingFactor δ s p) else 0

lemma movingFactor_one (δ p : ℕ) : movingFactor δ 1 p = factor δ p := by
  simp [movingFactor, rootEuler, factor]

lemma factor_pos (δ : ℕ) {p : ℕ} (hp : p.Prime) : 0 < factor δ p :=
  lt_of_lt_of_le (by norm_num) (factor_lb δ hp)

lemma roots_two (δ : ℕ) : (roots δ 2).card = if Odd δ then 1 else 0 := by
  rw [roots, show range 2 = {0,1} by decide]
  have he : form δ 1 1 % 2 = 0 ↔ Odd δ := by simp [form, Nat.odd_iff]; omega
  have hn : form δ 1 0 % 2 ≠ 0 := by norm_num [form]
  rw [filter_insert, ite_eq_right hn, filter_singleton]
  by_cases ho : Odd δ <;> simp [he, ho]

lemma movingFactor_eq (δ : ℕ) {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    movingFactor δ s p = ((p : ℝ) ^ s - (roots δ p).card) / ((p : ℝ) ^ s - 1) := by
  have hx : 1 < (p : ℝ) ^ s := Real.one_lt_rpow (Nat.one_lt_cast.mpr hp.one_lt) (by linarith)
  have hpos : 0 < (p : ℝ) ^ s := by linarith
  rw [movingFactor, rootEuler, show 1 - 1 / (p : ℝ) ^ s = ((p : ℝ) ^ s - 1) / (p : ℝ) ^ s by
    field_simp]
  field_simp

lemma root_lt (δ : ℕ) {p : ℕ} (hp : p.Prime) : (roots δ p).card < p := by
  by_cases h : p = 2
  · subst p; rw [roots_two]; split <;> decide
  · have := hp.two_le; have := prime_roots δ hp; omega

lemma movingFactor_pos (δ : ℕ) {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 1 ≤ s) :
    0 < movingFactor δ s p := by
  have hle := Real.self_le_rpow_of_one_le (Nat.one_le_cast.mpr hp.pos : 1 ≤ (p : ℝ)) hs
  rw [movingFactor_eq δ hp hs]
  exact div_pos (sub_pos.mpr ((Nat.cast_lt.mpr (root_lt δ hp)).trans_le hle))
    (sub_pos.mpr ((Nat.one_lt_cast.mpr hp.one_lt).trans_le hle))

lemma logarithm_bound {t r : ℝ} (ht : 2 ≤ t) (hr : 0 ≤ r) (hr' : r ≤ 2) (htr : r + 1 ≤ t) :
    |Real.log ((t - r) / (t - 1)) + (r - 1) / t| ≤ 6 * (1 / t ^ 2) := by
  have ht0 : 0 < t := by linarith
  have ht1 : 0 < t - 1 := by linarith
  have ht2 : 0 < t - r := by linarith
  have hp := div_pos ht2 ht1
  rw [abs_le]
  constructor
  · refine le_trans ?_ (add_le_add_left (Real.one_sub_inv_le_log_of_pos hp) _)
    rw [inv_div]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hr') hr,
      mul_le_mul_of_nonneg_right (show r ^ 2 - r ≤ 2 by nlinarith) ht0.le]
  · refine le_trans (add_le_add_left (Real.log_le_sub_one_of_pos hp) _) ?_
    field_simp
    nlinarith

lemma movingLog_remainder (δ : ℕ) {s : ℝ} (hs : 1 ≤ s) (p : ℕ) :
    |movingLog δ s p + dirWeight s p * signedRecip δ p| ≤ 6 * (1 / (p : ℝ) ^ 2) := by
  by_cases hp : p.Prime
  · rw [movingLog, signedRecip, ite_eq_left hp, ite_eq_left hp, dirWeight_eq hp.pos,
      movingFactor_eq δ hp hs]
    have h0 : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
    rw [show (p : ℝ) / (p : ℝ) ^ s * ((((roots δ p).card : ℝ) - 1) / p) =
        (((roots δ p).card : ℝ) - 1) / (p : ℝ) ^ s by field_simp]
    have hle := Real.self_le_rpow_of_one_le (Nat.one_le_cast.mpr hp.pos : 1 ≤ (p : ℝ)) hs
    refine (logarithm_bound (le_trans (by exact_mod_cast hp.two_le) hle) (Nat.cast_nonneg _)
      (by exact_mod_cast prime_roots δ hp) (le_trans (by exact_mod_cast root_lt δ hp) hle)).trans ?_
    gcongr
  · simp [movingLog, signedRecip, hp]

lemma logFactor_limit {δ : ℕ} (hδ : 0 < δ) : ∃ b : ℝ,
    Tendsto (fun N => ∑ n ∈ range (N + 1), logFactor δ n) atTop (𝓝 b) := by
  have hs : Summable (fun n => logFactor δ n + abelWeight n * twistedPrime δ n) := by
    refine ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left 6
      ).of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_gt_atTop (4 * δ)] with n hn
    have h : abelWeight n * twistedPrime δ n = signedRecip δ n := by
      by_cases hp : n.Prime
      · have hcop := hp.coprime_iff_not_dvd.mpr (fun hd => hn.not_ge (Nat.le_of_dvd (by omega) hd))
        have hl := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt : (1 : ℝ) < n)
        rw [signedRecip, ite_eq_left hp, twist_prime hp hcop, add_sub_cancel_right, abelWeight,
          logInv, twistedPrime, primeWeight, ite_eq_left hp]
        field_simp
      · simp [signedRecip, twistedPrime, primeWeight, hp]
    rw [h, Real.norm_eq_abs]
    simpa only [movingLog, movingFactor_one, logFactor, dirWeight, sub_self, mul_zero,
      Real.exp_zero, one_mul] using movingLog_remainder δ (s := 1) le_rfl n
  obtain ⟨b, hb⟩ := tendsto_abel hδ
  have ht := hs.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  refine ⟨_, (ht.sub hb).congr' (Eventually.of_forall fun N => ?_)⟩
  simp only [Function.comp_apply, sum_add_distrib, add_sub_cancel_right]

lemma psi_one {δ : ℕ} (hδ : 0 < δ) : Tendsto (trunc δ 1) atTop (𝓝 (psi δ 1)) := by
  obtain ⟨b, hb⟩ := logFactor_limit hδ
  have ht : Tendsto (trunc δ 1) atTop (𝓝 (Real.exp b)) := by
    refine hb.rexp.congr' (Eventually.of_forall fun N => ?_)
    rw [Real.exp_sum, trunc, ← prime_range, prod_filter]
    refine prod_congr rfl fun p _ => ?_
    by_cases hp : p.Prime
    · simp [logFactor, hp, Real.exp_log (factor_pos δ hp)]
    · simp [logFactor, hp]
  exact tendsto_nhds_limUnder ⟨_, ht⟩

end
end Conjectures.Goldbach.Ogp12SmallPrimes_aux.Ellipse
