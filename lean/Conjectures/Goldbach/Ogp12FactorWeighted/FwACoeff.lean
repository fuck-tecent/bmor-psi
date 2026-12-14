import Conjectures.Goldbach.Ogp12FactorWeighted.FwBase
import Conjectures.Goldbach.Ogp12FiWeighted.TypeICoefficients

/- Adapted from TypeICoefficients in Conjectures.Goldbach.Ogp12FiWeighted,
   based on OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, Apache-2.0. -/
namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

def fwCoefficientSaving (θ α β : ℝ) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ q ∈ moduli X θ,
  |logCoeff (fwSmallCut X β) (fwLargeCut X α) q| +
    |mainCoeff (fwSmallCut X β) (fwLargeCut X α) q - normalizer q| ≤ 1 / Real.log X ^ j

lemma fw_root_range (J : ℕ) : ∀ᶠ X : ℝ in atTop, ∀ N : ℕ, X ^ (3 / 8 : ℝ) ≤ (N : ℝ) →
    ∀ q : ℕ, 0 < q → (q : ℝ) ≤ 2 * X ^ (7 / 48 : ℝ) → ∀ k : ℕ, k ≤ 1 →
    |rootSeries q k N - rootValue q k| ≤ 1 / Real.log X ^ J := by
  obtain ⟨T, ht⟩ := eventually_atTop.mp (rootValue_uniform (J + 1))
  filter_upwards [eventually_gt_atTop 1, log_large (4 * 4 ^ J),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).eventually (eventually_ge_atTop (T : ℝ)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 48)).eventually (eventually_ge_atTop 2)]
    with X hx hl hT h2
  intro N hn q hq hq' k hk
  have hx0 : 0 < X := by linarith
  have hL := Real.log_pos hx
  have hn' : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hn
  have hqn : (q : ℝ) ≤ (N : ℝ) ^ (4 / 9 : ℝ) := by
    refine hq'.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_)
    rw [← Real.rpow_add hx0, show (1 / 48 + 7 / 48 : ℝ) = 3 / 8 * (4 / 9) by norm_num,
      Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow (by positivity) hn (by norm_num)
  refine (ht N (Nat.cast_le.mp (hT.trans hn)) q hq hqn k hk).trans ?_
  have hlog := Real.log_le_log (by positivity) hn
  rw [Real.log_rpow hx0] at hlog
  apply one_div_le_one_div_of_le (by positivity)
  rw [pow_succ]
  have hw : Real.log X ≤ 4 * Real.log N := by linarith
  have hu : 4 ^ J ≤ Real.log N := by linarith
  refine (pow_le_pow_left₀ hL.le hw J).trans ?_
  rw [mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left hu (pow_nonneg (by linarith) _)

lemma fw_large_floor {X α : ℝ} (ha : 9/16 < α) (hx : 1 ≤ X) (ht : 2 ≤ X ^ (1 / 16 : ℝ))
    {g : ℕ} (hg : 0 < g) (hgX : (g : ℝ) ≤ X ^ (1 / 8 : ℝ)) :
    X ^ (3 / 8 : ℝ) ≤ ((fwLargeCut X α / g : ℕ) : ℝ) := by
  have hx0 : 0 < X := by linarith
  have hy : 1 ≤ X ^ (3 / 8 : ℝ) := Real.one_le_rpow hx (by norm_num)
  by_contra! hn
  have hh : fwLargeCut X α < (fwLargeCut X α / g + 1) * g := (Nat.div_lt_iff_lt_mul hg).mp (Nat.lt_succ_self _)
  have h1 : X ^ α < (((fwLargeCut X α / g + 1) * g : ℕ) : ℝ) := by
    refine (Nat.lt_floor_add_one _).trans_le ?_
    exact_mod_cast (show fwLargeCut X α + 1 ≤ _ from hh)
  push_cast at h1
  have hh' := mul_le_mul (show ((fwLargeCut X α / g : ℕ) : ℝ) + 1 ≤ 2 * X ^ (3 / 8 : ℝ) by linarith)
    hgX (by positivity) (by positivity)
  rw [mul_assoc, ← Real.rpow_add hx0] at hh'
  have hh'' := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ X ^ (3 / 8 + 1 / 8 : ℝ))
  rw [← Real.rpow_add hx0, show (1 / 16 + (3 / 8 + 1 / 8) : ℝ) = 9 / 16 by norm_num] at hh''
  exact h1.not_ge (hh'.trans (hh''.trans (Real.rpow_le_rpow_of_exponent_le hx ha.le)))

set_option maxHeartbeats 600000 in
theorem fw_coefficient_saving {θ α β : ℝ} (hθ : 1/8 ≤ θ)
    (hα : 9/16 < α) (hb : 0 < β) (hb' : θ + β < 7/48) : fwCoefficientSaving θ α β := by
  intro J
  filter_upwards [eventually_gt_atTop 1, fw_root_range (J + 10), log_large 514,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 16)).eventually (eventually_ge_atTop 2)]
    with X hx hs hl ht
  intro q hq
  obtain ⟨hq, hq'⟩ := (mem_moduli hx.le).mp hq
  have hx0 : 0 < X := by linarith
  have hL := Real.log_pos hx
  have hu : 1 ≤ fwSmallCut X β := Nat.le_floor (by simpa using Real.one_le_rpow hx.le hb.le)
  have hu' : (fwSmallCut X β : ℝ) ≤ X ^ (β) := Nat.floor_le (by positivity)
  have huX := hu'.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith : β ≤ 1 / 8))
  have hlog : 0 ≤ Real.log (fwSmallCut X β) := Real.log_nonneg (Nat.one_le_cast.mpr hu)
  have hlog' : Real.log (fwSmallCut X β) ≤ Real.log X := Real.log_le_log (Nat.cast_pos.mpr hu)
    (huX.trans ((Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (1 / 8 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)))
  have hq0 : 0 < 2 * q := by omega
  have hbound : ((2 * q : ℕ) : ℝ) ≤ 2 * X ^ (7 / 48 : ℝ) := by
    push_cast; exact mul_le_mul_of_nonneg_left (hq'.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)))
      (by norm_num)
  have hv : X ^ (3 / 8 : ℝ) ≤ (fwLargeCut X α : ℝ) := by
    simpa using fw_large_floor hα hx.le ht one_pos (by push_cast; exact Real.one_le_rpow hx.le (by norm_num))
  have h0 := hs _ hv _ hq0 hbound 0 (by decide)
  rw [rootValue_zero hq0, sub_zero] at h0
  have h1 := hs _ hv _ hq0 hbound 1 le_rfl
  have h2 : |kernelShort (fwSmallCut X β) (fwLargeCut X α) (2 * q)| ≤
      2 * Real.log (fwSmallCut X β) * (1 / Real.log X ^ (J + 10)) * (1 + Real.log (fwSmallCut X β)) ^ 8 := by
    refine kernelShort_bound hu (by positivity) ?_
    intro a ha g hg
    obtain ⟨ha, ha'⟩ := mem_Icc.mp ha
    have hgX : (g : ℝ) ≤ X ^ (1 / 8 : ℝ) :=
      (Nat.cast_le.mpr ((Nat.le_of_dvd ha (Nat.dvd_of_mem_divisors hg)).trans ha')).trans huX
    have ha0 := Nat.mul_pos ha hq0
    have haX : ((a * (2 * q) : ℕ) : ℝ) ≤ 2 * X ^ (7 / 48 : ℝ) := by
      push_cast
      rw [mul_left_comm]
      have he := mul_le_mul ((Nat.cast_le.mpr ha').trans hu') hq' (by positivity) (by positivity)
      rw [← Real.rpow_add hx0] at he
      have he := he.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by linarith : β + θ ≤ 7/48))
      exact mul_le_mul_of_nonneg_left he (by norm_num)
    have he := hs _ (fw_large_floor hα hx.le ht (Nat.pos_of_mem_divisors hg) hgX) _ ha0 haX 0 (by decide)
    rwa [rootValue_zero ha0, sub_zero] at he
  rw [logCoeff_eq hu, mainCoeff_eq hu, ← rootValue_normalizer hq]
  refine le_trans ?_ (typeI_coeff_budget hlog hlog' hl J)
  apply add_le_add h0
  rw [neg_sub_neg, abs_sub_comm, add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
