import Conjectures.Goldbach.Ogp12ErdosDistinct.Core
import Conjectures.Goldbach.CosetLograngeAp

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset Filter Topology GoldbachMajorArc
noncomputable section

def twistedPrime (n : ℕ) : ℝ :=
  (if n % 4 = 1 then primeWeight n else 0) - (if n % 4 = 3 then primeWeight n else 0)

def primeBalance (n : ℕ) := ∑ i ∈ range (n + 1), twistedPrime i

lemma balance_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    |primeBalance n| ≤ C * n / Real.log n := by
  obtain ⟨C, hc, N, hap⟩ := Conjectures.Goldbach.CosetLograngeAp 1 1
  refine ⟨2 * C, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N, (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop 4)] with n hn hl
  have h := hap n hn 4 (by decide) (by simpa using hl)
  have h₁ := h 1 (by decide) (by decide)
  have h₃ := h 3 (by decide) (by decide)
  change |classMass (n + 1) 4 1 - (n : ℝ) / Nat.totient 4| ≤ _ at h₁
  change |classMass (n + 1) 4 3 - (n : ℝ) / Nat.totient 4| ≤ _ at h₃
  have he : primeBalance n = classMass (n + 1) 4 1 - classMass (n + 1) 4 3 := by
    simp only [primeBalance, twistedPrime, classMass, sum_filter, sum_sub_distrib]
  rw [he]
  refine (abs_sub_le _ ((n : ℝ) / Nat.totient 4) _).trans ?_
  rw [abs_sub_comm _ (classMass _ _ 3)]
  exact (add_le_add h₁ h₃).trans_eq (by rw [pow_one]; ring)

def logInv (n : ℕ) : ℝ := 1 / Real.log n

def abelWeight (n : ℕ) : ℝ := logInv n / n

lemma logInv_drop : Summable fun n => logInv n - logInv (n + 1) := by
  rw [← summable_nat_add_iff 2]
  have hp (n : ℕ) : 0 < (n : ℝ) + 2 := by positivity
  have hl (n : ℕ) : 0 < Real.log (n + 2 : ℕ) := Real.log_pos (by push_cast; linarith [hp n, Nat.cast_nonneg (α := ℝ) n])
  have hnn (n : ℕ) : 0 ≤ logInv (n + 2) - logInv (n + 2 + 1) := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (hl n)
    exact Real.log_le_log (by positivity) (by push_cast; linarith)
  apply summable_of_sum_range_le (c := logInv 2) hnn
  intro n
  have he := sum_range_sub' (fun i => logInv (i + 2)) n
  simp only [Nat.add_right_comm _ 1 2, zero_add] at he
  rw [he]
  exact sub_le_self _ (div_nonneg zero_le_one (hl n).le)

lemma abelWeight_drop (n : ℕ) (hn : 1 ≤ n) (hl : 1 ≤ Real.log n) :
    |abelWeight (n + 1) - abelWeight n| * ((n : ℝ) / Real.log n) ≤
      2 * (logInv n - logInv (n + 1)) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlt : 0 < Real.log n := by linarith
  have hmono := Real.log_le_log hn' (show (n : ℝ) ≤ n + 1 by linarith)
  have hlt' : 0 < Real.log (n + 1 : ℝ) := hlt.trans_le hmono
  have hd : 1 / (n + 1 : ℝ) ≤ Real.log (n + 1) - Real.log n := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < ((n : ℝ) + 1) / n by positivity)
    rw [Real.log_div (by positivity) hn'.ne', inv_div] at h
    refine le_trans (le_of_eq ?_) h
    field_simp
    ring
  have hdrop : 1 / Real.log ((n : ℝ) + 1) ≤ 1 / Real.log n :=
    one_div_le_one_div_of_le hlt hmono
  unfold abelWeight logInv
  push_cast
  have hle : 1 / Real.log (n + 1 : ℝ) / (n + 1 : ℝ) ≤ 1 / Real.log n / n :=
    (div_le_div_of_nonneg_right hdrop (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) hn' (by linarith))
  rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
  have h1 : 1 ≤ ((n : ℝ) + 1) * (Real.log (n + 1) - Real.log n) := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hd
  field_simp
  nlinarith only [h1, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hmono),
    mul_nonneg (sub_nonneg.mpr hl) (mul_nonneg hn'.le (sub_nonneg.mpr hmono))]

lemma tendsto_abel : ∃ b : ℝ, Tendsto (fun N => ∑ n ∈ range (N + 1),
    abelWeight n * twistedPrime n) atTop (𝓝 b) := by
  obtain ⟨C, hc, h⟩ := balance_bound
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n := ht.eventually (eventually_ge_atTop _)
  have hs : Summable (fun n => (abelWeight (n + 1) - abelWeight n) * primeBalance n) := by
    refine (logInv_drop.mul_left (C * 2)).of_norm_bounded_eventually_nat ?_
    filter_upwards [h, hev, eventually_ge_atTop 1] with n he hl hn
    rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ?_
    rw [mul_div_assoc, mul_left_comm, mul_assoc C]
    exact mul_le_mul_of_nonneg_left (abelWeight_drop n hn hl) hc.le
  have hend : Tendsto (fun n => abelWeight n * primeBalance n) atTop (𝓝 0) := by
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
    (sum_range_by_parts abelWeight twistedPrime (n + 1)).symm

def signedRecip (p : ℕ) : ℝ := if p.Prime then (ZMod.χ₄ p : ℝ) / p else 0

theorem signedRecip_limit : ∃ b : ℝ, Tendsto (fun N => ∑ n ∈ range (N + 1), signedRecip n)
    atTop (𝓝 b) := by
  obtain ⟨b, hb⟩ := tendsto_abel
  refine ⟨b, hb.congr' (Eventually.of_forall fun N => sum_congr rfl fun n _ => ?_)⟩
  by_cases hn : n.Prime
  · have hl : 0 < Real.log n := Real.log_pos (Nat.one_lt_cast.mpr hn.one_lt)
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn.pos
    simp only [abelWeight, logInv, twistedPrime, primeWeight, signedRecip,
      ite_eq_left hn, ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> first | omega | (push_cast; field_simp; ring)
  · simp [signedRecip, twistedPrime, primeWeight, hn]

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
