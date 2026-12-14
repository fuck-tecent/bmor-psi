import Conjectures.Goldbach.Ogp12FiWeighted.DivisorSum
import Conjectures.Goldbach.Ogp12FiWeighted.Energy

namespace Conjectures.Goldbach.Ogp12FiWeighted_aux

open Finset Filter
noncomputable section

def normalizer (q : ℕ) : ℝ := (if Odd q then 2 else 1) * psi q * q / q.totient

def CoefficientSaving (θ : ℝ) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ q ∈ moduli X θ,
  |logCoeff (smallCut X θ) (largeCut X) q| +
    |mainCoeff (smallCut X θ) (largeCut X) q - normalizer q| ≤ 1 / Real.log X ^ j

def AxisSaving (θ : ℝ) := UnitEstimate θ fun X q c => axisSum X q c * normalizer q - mainTerm X q c

lemma primitive_card (X : ℝ) (q c : ℕ) :
    ((primitivePairs X q c).card : ℝ) ≤ 4 * ∑ n ∈ Icc 1 ⌊X⌋₊ with n % q = c % q, tau n ^ 3 := by
  let S := primitivePairs X q c
  let T := (Icc 1 ⌊X⌋₊).filter fun n => n % q = c % q
  have hm : ∀ z ∈ S, normSq z ∈ T := by
    intro z hz
    have hp := (mem_filter.mp (mem_filter.mp hz).1).1
    exact mem_filter.mpr ⟨norm_mem hp, (mem_pairs.mp hp).2.2⟩
  calc
    _ = ∑ _z ∈ S, (1 : ℝ) := by simp [S]
    _ ≤ 4 * ∑ n ∈ T, tau n ^ 3 := by
      rw [← sum_fiberwise_of_maps_to hm (fun _ => (1 : ℝ)), mul_sum]
      refine sum_le_sum fun n hn => ?_
      have hn' := (mem_Icc.mp (mem_filter.mp hn).1).1
      rw [sum_const, nsmul_eq_mul, mul_one]
      refine le_trans (b := 4 * tau n) ?_ ?_
      · unfold tau; exact_mod_cast fiber_card S hn'
      · exact mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_tau hn') (by decide : 3 ≠ 0)) (by norm_num)

lemma count_primitive {X θ : ℝ} (hx : 1 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (c : ℕ → ℕ) :
    ∑ q ∈ unitModuli X θ c, ((primitivePairs X q (c q)).card : ℝ) ≤
      12 * X * (1 + Real.log X) ^ 64 := by
  have hx' : 0 < X := by linarith
  obtain ⟨hr, _⟩ := modulus_range hx hθ (by linarith)
  have hr' : (⌊X ^ θ⌋₊ : ℝ) ^ 2 ≤ X := by
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ X ^ θ)) 2).trans ?_
    rw [← Real.rpow_mul_natCast hx'.le]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith : θ * (↑(2 : ℕ) : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one X)
  have hs : unitModuli X θ c ⊆ Icc 1 ⌊X ^ θ⌋₊ := filter_subset _ _
  refine (sum_le_sum (fun q _ => primitive_card X q (c q))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (ap_divisor_moment hr hr' hs c) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
    (by ring)

lemma axis_bounds {X : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) (q c : ℕ) :
    |axisSum X q c| ≤ ((primitivePairs X q c).card : ℝ) * Real.log X ^ 2 ∧
    |axisLogSum X q c| ≤ ((primitivePairs X q c).card : ℝ) * Real.log X ^ 2 := by
  have hcast (n : ℕ) (hn : n ∈ Icc 1 ⌊X⌋₊) : |Real.log n| ≤ Real.log X := by
    obtain ⟨hn, hm⟩ := mem_Icc.mp hn
    rw [abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn))]
    exact Real.log_le_log (Nat.cast_pos.mpr hn) ((Nat.cast_le.mpr hm).trans (Nat.floor_le (by linarith)))
  have hpair {z : ℕ × ℤ} (hz : z ∈ primitivePairs X q c) : z ∈ pairs X q c :=
    (mem_filter.mp (mem_filter.mp hz).1).1
  rw [← nsmul_eq_mul, ← sum_const]
  constructor
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
    exact (hcast z.1 (mem_product.mp (mem_filter.mp (hpair hz)).1).1).trans (by nlinarith)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
    rw [abs_mul, sq]
    exact mul_le_mul (hcast z.1 (mem_product.mp (mem_filter.mp (hpair hz)).1).1)
      (hcast _ (norm_mem (hpair hz))) (abs_nonneg _) (by linarith)

def scalarError (X θ : ℝ) (q c : ℕ) := axisLogSum X q c * logCoeff (smallCut X θ) (largeCut X) q +
  axisSum X q c * (mainCoeff (smallCut X θ) (largeCut X) q - normalizer q)

theorem scalar_estimate {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (h : CoefficientSaving θ) :
    UnitEstimate θ fun X => scalarError X θ := by
  intro j
  filter_upwards [eventually_gt_atTop 1, log_large (12 * 2 ^ 64), h (67 + j)] with X hx hl he
  intro c
  have hl' : 1 ≤ Real.log X := by linarith
  have hlog := Real.log_pos hx
  have hx' : 0 < X := by linarith
  calc
    _ ≤ ∑ q ∈ unitModuli X θ c, ((primitivePairs X q (c q)).card : ℝ) *
        Real.log X ^ 2 * (1 / Real.log X ^ (67 + j)) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨ha, hb⟩ := axis_bounds hx.le hl' q (c q)
      refine (abs_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
        (he q (mem_filter.mp hq).1) (by positivity)))
      rw [abs_mul, abs_mul, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    _ ≤ 12 * X * (2 * Real.log X) ^ 64 * Real.log X ^ 2 * (1 / Real.log X ^ (67 + j)) := by
      rw [← sum_mul, ← sum_mul]
      have hh := count_primitive hx.le hθ hθ' c
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hh.trans (by gcongr; linarith)) (sq_nonneg _)) (by positivity)
    _ = 12 * 2 ^ 64 * (X / Real.log X ^ (1 + j)) := by
      rw [mul_pow, pow_add, pow_add]; field_simp
    _ ≤ Real.log X * (X / Real.log X ^ (1 + j)) := by gcongr
    _ = _ := by rw [pow_add, pow_one]; field_simp

theorem first_estimate {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (hh : UnitEstimate θ fun X => highSum X θ) (hs : CoefficientSaving θ) (ha : AxisSaving θ) :
    UnitEstimate θ fun X q c => firstSum X θ q c - mainTerm X q c := by
  intro j
  filter_upwards [eventually_ge_atTop 1, log_large 3, hh (j + 1),
    scalar_estimate hθ hθ' hs (j + 1), ha (j + 1)] with X hx hl hh' hs' ha'
  intro c
  have hl' : 0 < Real.log X := by linarith
  have hx' : 0 < X := by linarith
  refine le_trans ?_ ((add_le_add (hh' c) (add_le_add (hs' c) (ha' c))).trans ?_)
  · rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [firstSum_modes hx hθ' (mem_filter.mp hq).2]
    refine le_trans ?_ ((abs_add_le (highSum X θ q (c q))
      (scalarError X θ q (c q) + (axisSum X q (c q) * normalizer q - mainTerm X q (c q)))).trans
      (add_le_add_right (abs_add_le _ _) _))
    unfold scalarError; exact le_of_eq (congrArg abs (by ring))
  · rw [pow_succ]; field_simp; linarith

theorem weighted_of_estimates
    (hh : ∀ ξ : ℝ, 0 < ξ → ξ < 1 / 8 → UnitEstimate ξ fun X => highSum X ξ)
    (hs : ∀ ξ : ℝ, 0 < ξ → ξ < 1 / 8 → CoefficientSaving ξ)
    (ha : ∀ ξ : ℝ, 0 < ξ → ξ < 1 / 8 → AxisSaving ξ)
    (he : ∀ ξ : ℝ, 0 < ξ → ξ < 1 / 8 → EnergySaving ξ)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) (J C : ℝ) : Weighted θ J C := by
  apply weighted_of_endpoint _ hθ hθ'
  intro ξ hξ hξ'
  exact endpoint_of_sums hξ.le hξ'
    (first_estimate hξ.le hξ' (hh ξ hξ hξ') (hs ξ hξ hξ') (ha ξ hξ hξ'))
    (second_estimate hξ.le hξ' (he ξ hξ hξ'))

end
end Conjectures.Goldbach.Ogp12FiWeighted_aux
