import Conjectures.Goldbach.Ogp12FactorWeighted.FwAAxis
import Conjectures.Goldbach.Ogp12FactorWeighted.FwACoeff
import Conjectures.Goldbach.Ogp12FactorWeighted.FwAHigh

/- Adapted from DivisorSum and Assembly in Conjectures.Goldbach.Ogp12FiWeighted,
   based on OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, Apache-2.0. -/
namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

def fwAxisLogSum (X : ℝ) (q c : ℕ) := ∑ z ∈ fwPrimitivePairs X q c, Real.log z.1 * Real.log (normSq z)

theorem fw_modes {X α β : ℝ} (hx : 1 ≤ X) (hb : 0 < β) {q c : ℕ} (hc : c.Coprime q) :
    fwFirstSum X α β q c = fwHighSum X α β q c +
      (fwAxisLogSum X q c * logCoeff (fwSmallCut X β) (fwLargeCut X α) q +
       fwAxisSum X q c * mainCoeff (fwSmallCut X β) (fwLargeCut X α) q) := by
  have hu : 1 ≤ fwSmallCut X β := Nat.le_floor (by simpa using Real.one_le_rpow hx (hb.le))
  rw [fwFirstSum, fwHighSum, fwAxisLogSum, fwAxisSum, sum_comm (s := labels _ _ q), sum_mul, sum_mul,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  rw [typeI_modes hu hc (fwPrimitive_subset hx q c hz), nonzeroModes, mul_add, mul_sum]
  simp only [mul_assoc, mul_add]

lemma fw_primitive_card (X : ℝ) (q c : ℕ) :
    ((fwPrimitivePairs X q c).card : ℝ) ≤ 4 * ∑ n ∈ Icc 1 ⌊X⌋₊ with n % q = c % q, tau n ^ 3 := by
  let S := fwPrimitivePairs X q c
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

lemma fw_count_primitive {X θ : ℝ} (hx : 1 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ < 3 / 22) (c : ℕ → ℕ) :
    ∑ q ∈ unitModuli X θ c, ((fwPrimitivePairs X q (c q)).card : ℝ) ≤
      12 * X * (1 + Real.log X) ^ 64 := by
  have hx' : 0 < X := by linarith
  obtain ⟨hr, _⟩ := modulus_range hx hθ (by linarith)
  have hr' : (⌊X ^ θ⌋₊ : ℝ) ^ 2 ≤ X := by
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ X ^ θ)) 2).trans ?_
    rw [← Real.rpow_mul_natCast hx'.le]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith : θ * (↑(2 : ℕ) : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one X)
  have hs : unitModuli X θ c ⊆ Icc 1 ⌊X ^ θ⌋₊ := filter_subset _ _
  refine (sum_le_sum (fun q _ => fw_primitive_card X q (c q))).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (ap_divisor_moment hr hr' hs c) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq
    (by ring)

lemma fw_axis_bounds {X : ℝ} (hx : 1 ≤ X) (hl : 1 ≤ Real.log X) (q c : ℕ) :
    |fwAxisSum X q c| ≤ ((fwPrimitivePairs X q c).card : ℝ) * Real.log X ^ 2 ∧
    |fwAxisLogSum X q c| ≤ ((fwPrimitivePairs X q c).card : ℝ) * Real.log X ^ 2 := by
  have hcast (n : ℕ) (hn : n ∈ Icc 1 ⌊X⌋₊) : |Real.log n| ≤ Real.log X := by
    obtain ⟨hn, hm⟩ := mem_Icc.mp hn
    rw [abs_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hn))]
    exact Real.log_le_log (Nat.cast_pos.mpr hn) ((Nat.cast_le.mpr hm).trans (Nat.floor_le (by linarith)))
  have hpair {z : ℕ × ℤ} (hz : z ∈ fwPrimitivePairs X q c) : z ∈ pairs X q c :=
    (mem_filter.mp (mem_filter.mp hz).1).1
  rw [← nsmul_eq_mul, ← sum_const]
  constructor
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
    exact (hcast z.1 (mem_product.mp (mem_filter.mp (hpair hz)).1).1).trans (by nlinarith)
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => ?_)
    rw [abs_mul, sq]
    exact mul_le_mul (hcast z.1 (mem_product.mp (mem_filter.mp (hpair hz)).1).1)
      (hcast _ (norm_mem (hpair hz))) (abs_nonneg _) (by linarith)

def fwScalarError (X α β : ℝ) (q c : ℕ) := fwAxisLogSum X q c * logCoeff (fwSmallCut X β) (fwLargeCut X α) q +
  fwAxisSum X q c * (mainCoeff (fwSmallCut X β) (fwLargeCut X α) q - normalizer q)

theorem fw_scalar_estimate {θ α β : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 3 / 22) (h : fwCoefficientSaving θ α β) :
    UnitEstimate θ fun X => fwScalarError X α β := by
  intro j
  filter_upwards [eventually_gt_atTop 1, log_large (12 * 2 ^ 64), h (67 + j)] with X hx hl he
  intro c
  have hl' : 1 ≤ Real.log X := by linarith
  have hlog := Real.log_pos hx
  have hx' : 0 < X := by linarith
  calc
    _ ≤ ∑ q ∈ unitModuli X θ c, ((fwPrimitivePairs X q (c q)).card : ℝ) *
        Real.log X ^ 2 * (1 / Real.log X ^ (67 + j)) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨ha, hb⟩ := fw_axis_bounds hx.le hl' q (c q)
      refine (abs_add_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
        (he q (mem_filter.mp hq).1) (by positivity)))
      rw [abs_mul, abs_mul, mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
        (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
    _ ≤ 12 * X * (2 * Real.log X) ^ 64 * Real.log X ^ 2 * (1 / Real.log X ^ (67 + j)) := by
      rw [← sum_mul, ← sum_mul]
      have hh := fw_count_primitive hx.le hθ hθ' c
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (hh.trans (by gcongr; linarith)) (sq_nonneg _)) (by positivity)
    _ = 12 * 2 ^ 64 * (X / Real.log X ^ (1 + j)) := by
      rw [mul_pow, pow_add, pow_add]; field_simp
    _ ≤ Real.log X * (X / Real.log X ^ (1 + j)) := by gcongr
    _ = _ := by rw [pow_add, pow_one]; field_simp

theorem fw_typeI_estimate {θ α β : ℝ} (hθ : 1/8 ≤ θ) (hθ' : θ < 3/22)
    (ha : 9/16 < α) (hb : 0 < β) (hb' : θ + β < 7/48) (hab : α + β + 3*θ < 1) :
    UnitEstimate θ (fun X q c => fwFirstSum X α β q c - mainTerm X q c) := by
  have hh := fw_high_saving hθ hθ' ha hb hab
  have hs := fw_coefficient_saving hθ ha hb hb'
  have haxis := fw_axis_saving hθ hθ'
  intro j
  filter_upwards [eventually_ge_atTop 1, log_large 3, hh (j + 1),
    fw_scalar_estimate (by linarith) hθ' hs (j + 1), haxis (j + 1)] with X hx hl hh' hs' ha'
  intro c
  have hl' : 0 < Real.log X := by linarith
  have hx' : 0 < X := by linarith
  refine le_trans ?_ ((add_le_add (hh' c) (add_le_add (hs' c) (ha' c))).trans ?_)
  · rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [fw_modes hx hb (mem_filter.mp hq).2]
    refine le_trans ?_ ((abs_add_le (fwHighSum X α β q (c q))
      (fwScalarError X α β q (c q) + (fwAxisSum X q (c q) * normalizer q - mainTerm X q (c q)))).trans
      (add_le_add_right (abs_add_le _ _) _))
    unfold fwScalarError; exact le_of_eq (congrArg abs (by ring))
  · rw [pow_succ]; field_simp; linarith

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
