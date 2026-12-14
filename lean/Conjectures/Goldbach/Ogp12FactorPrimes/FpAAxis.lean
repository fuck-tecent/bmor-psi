import Conjectures.Goldbach.Ogp12FactorPrimes.FpAHigh
import Conjectures.Goldbach.Ogp12FactorPrimes.FpAArc

/- Adapted from Ogp12FiPrimes and Ogp12FactorWeighted (TypeIAxis, FwAAxis, FwATypeI),
   following OurGoldbachProofs/fouvry-iwaniec-bv-and-artin. -/
namespace Conjectures.Goldbach.Ogp12FactorPrimes_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Conjectures.Goldbach.Ogp12FiPrimes_aux
open Finset Filter MeasureTheory
noncomputable section

def fpLineMass (X : ℝ) (q : ℕ) (r : ℕ × ℕ) : ℝ :=
  ∑ n ∈ fwPrimes X (Real.sqrt X) q r.1, ((typeILine X q r.2 n).card : ℝ)

theorem fpAxisSum_fibers {X : ℝ} (hx : 0 ≤ X) (hx' : 2 ≤ X ^ (7 / 16 : ℝ))
    {q c : ℕ} (hq : 1 ≤ q) (hq' : (q : ℝ) ≤ X ^ (7 / 16 : ℝ)) (hc : c.Coprime q) :
    fpAxisSum X q c = ∑ r ∈ typeIConic q c, fpLineMass X q r := by
  rw [fpAxisSum, ← sum_fiberwise_of_maps_to (fun _ hz => fwPrimitiveCode hq hq' hz)]
  refine sum_congr rfl fun r hr => ?_
  have he (z : ℕ × ℤ) := fwPrimitiveCode_iff hx hx' hq hc hr z.1 z.2
  rw [fpLineMass, ← sum_fiberwise_of_maps_to (fun z hz => ((he z).mp (mem_filter.mp hz)).1)]
  refine sum_congr rfl fun n hn => ?_
  rw [show ((typeILine X q r.2 n).card : ℝ) = ∑ _m ∈ typeILine X q r.2 n, (1 : ℝ) by simp]
  symm
  refine sum_bij' (fun m _ => (n, m)) (fun z _ => z.2) ?_ ?_ ?_ ?_ ?_
  · exact fun m hm => mem_filter.mpr ⟨mem_filter.mpr ((he (n, m)).mpr ⟨hn, hm⟩), rfl⟩
  · intro z hz
    obtain ⟨hz, h⟩ := mem_filter.mp hz
    rw [← h]; exact ((he z).mp (mem_filter.mp hz)).2
  · exact fun _ _ => rfl
  · exact fun z hz => Prod.ext (mem_filter.mp hz).2.symm rfl
  · exact fun _ _ => rfl

lemma fpLineMass_error {X : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) {q : ℕ} (hq : 1 ≤ q)
    (hqX : (q : ℝ) ≤ X ^ (5 / 32 : ℝ)) (r : ℕ × ℕ) :
    |fpLineMass X q r - rowScale q * fpArcMass X q r.1| ≤
      12 * Real.log X ^ 2 * X ^ (15 / 16 : ℝ) / (q : ℝ) ^ 2 := by
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let S := fwPrimes X (Real.sqrt X) q r.1
  have hcard : (S.card : ℝ) ≤ 2 * Real.sqrt X := by
    have hs : S ⊆ range (⌊Real.sqrt X⌋₊ + 1) := filter_subset _ _
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [card_range, Nat.cast_add, Nat.cast_one]
    linarith [(sqrt_bounds hx).1, Nat.floor_le (Real.sqrt_nonneg X)]
  rw [fpLineMass, fpArcMass, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _n ∈ S, (6 * X ^ (1 / 8 : ℝ)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
      obtain ⟨_, _, hp, hcut⟩ := (fwPrimes_mem (Real.sqrt_nonneg _)).mp hn
      rw [rowScale, div_mul_eq_mul_div]
      exact typeILine_bound hx1 hq r.2 hp ((Real.rpow_le_rpow_of_exponent_le hx1
        (by norm_num : (3 / 8 : ℝ) ≤ 7 / 16)).trans_lt hcut)
    _ ≤ 2 * Real.sqrt X * ((6 * X ^ (1 / 8 : ℝ))) := by
      rw [sum_const, nsmul_eq_mul]; gcongr
    _ ≤ _ := by
      rw [le_div_iff₀ (sq_pos_of_pos hqr), Real.sqrt_eq_rpow]
      have hqq : (q : ℝ) ^ 2 ≤ X ^ (5 / 16 : ℝ) := by
        refine (pow_le_pow_left₀ hqr.le hqX 2).trans_eq ?_
        rw [← Real.rpow_mul_natCast hx0.le]
        norm_num
      have he : X ^ (15 / 16 : ℝ) = X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ) * X ^ (5 / 16 : ℝ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
      rw [he]
      have hm := mul_le_mul (one_le_pow₀ hl (n := 2)) hqq (sq_nonneg _) (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left hm (by positivity :
        0 ≤ 12 * X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ))]

theorem fp_axis_discrepancy : ∃ B : ℝ, 0 < B ∧ ∀ {X : ℝ}, 4 ≤ X → 1 ≤ Real.log X →
    2 ≤ X ^ (7 / 16 : ℝ) → ∀ {q c : ℕ}, 1 ≤ q → (q : ℝ) ≤ X ^ (5 / 32 : ℝ) → c.Coprime q →
    |fpAxisSum X q c * normalizer q - unweightedMain X q c| ≤
      B * Real.log X ^ 2 * X ^ (15 / 16 : ℝ) * (tau q ^ 3 / q) := by
  obtain ⟨A, hA, ha⟩ := fpArcMass_estimate
  have hp := psi_one.1
  refine ⟨(12 + 2 * A) * (2 * psi 1), by positivity, ?_⟩
  intro X hx hl hx' q c hq hqX hc
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqX' := hqX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (5 / 32 : ℝ) ≤ 7 / 16))
  have hrow : 0 ≤ rowScale q ∧ rowScale q ≤ 2 / q := by
    rw [rowScale]
    refine ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) hqr ?_⟩
    exact le_mul_of_one_le_left hqr.le (Nat.one_le_cast.mpr (parityScale_pos q))
  let E := (12 + 2 * A) * Real.log X ^ 2 * X ^ (15 / 16 : ℝ) / (q : ℝ) ^ 2
  have hone (r : ℕ × ℕ) (hr : r ∈ typeIConic q c) :
      |fpLineMass X q r - rowScale q * (unweightedIntegral X / 2 / q.totient)| ≤ E := by
    obtain ⟨hr, hu, _⟩ := mem_filter.mp hr
    refine (abs_sub_le _ (rowScale q * fpArcMass X q r.1) _).trans
      ((add_le_add (fpLineMass_error hx hl hq hqX r)
        (show _ ≤ 2 / (q : ℝ) * (A * Real.log X ^ 2 * (X ^ (15 / 16 : ℝ) / q)) from ?_)).trans_eq ?_)
    · rw [← mul_sub, abs_mul, abs_of_nonneg hrow.1]
      exact mul_le_mul hrow.2 (ha hx hl hqX (mem_range.mp (mem_product.mp hr).1) hu)
        (abs_nonneg _) (by positivity)
    · unfold E; ring
  have hs : |fpAxisSum X q c - ∑ _r ∈ typeIConic q c,
      rowScale q * (unweightedIntegral X / 2 / q.totient)| ≤ tau q * q * E := by
    rw [fpAxisSum_fibers hx0.le hx' hq hqX' hc, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hone).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold E; positivity)
    unfold tau; exact_mod_cast conic_le hq hc
  rw [axis1_normalization hq hc, ← sub_mul, abs_mul, abs_of_nonneg (normalizer_bounds hq).1]
  refine (mul_le_mul hs (normalizer_bounds hq).2 (normalizer_bounds hq).1
    ((abs_nonneg _).trans hs)).trans_eq ?_
  unfold E; field_simp

theorem fp_axis_saving {θ : ℝ} (hθ : 1/8 ≤ θ) (hθ' : θ < 3 / 22) :
    UnitEstimate θ (fun X q c => fpAxisSum X q c * normalizer q - unweightedMain X q c) := by
  obtain ⟨B, hB, hb⟩ := fp_axis_discrepancy
  intro j
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 16)).eventually
    (eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop 4, log_large 1, hlarge,
    power_saving (by linarith : (15 / 16 : ℝ) < 1) (B * 2 ^ 8) 10 j] with X hx hl hx' he
  intro c
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hl' : 0 < Real.log X := by linarith
  let N := ⌊X ^ θ⌋₊
  obtain ⟨hN, hNX⟩ := modulus_range hx1 (show 0 ≤ θ by linarith) (by linarith)
  have hmass : ∑ q ∈ unitModuli X θ c, tau q ^ 3 / q ≤ (2 * Real.log X) ^ 8 := by
    refine (sum_le_sum_of_subset_of_nonneg (show unitModuli X θ c ⊆ Icc 1 N from filter_subset _ _)
      (fun _ _ _ => by unfold tau; positivity)).trans ((harmonic_majorant hN 3).trans ?_)
    have hn : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    have hlog := Real.log_nonneg hn
    have he' : Real.log N ≤ Real.log X := Real.log_le_log (zero_lt_one.trans_le hn) hNX
    exact pow_le_pow_left₀ (by positivity) (by linarith) 8
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hmass (by positivity :
    0 ≤ B * Real.log X ^ 2 * X ^ (15 / 16 : ℝ))).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq, hc⟩ := mem_filter.mp hq
    obtain ⟨hq, hqX⟩ := (mem_moduli hx1).mp hq
    exact hb hx hl hx' hq (hqX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))) hc
  · exact le_trans (le_of_eq (by ring)) he

theorem fp_typeI_estimate {θ α β : ℝ} (hθ : 1/8 ≤ θ) (hθ' : θ < 3/22)
    (ha : 9/16 < α) (hb : 0 < β) (hb' : θ + β < 7/48) (hab : α + β + 3*θ < 1) :
    UnitEstimate θ (fun X q c => fpFirstSum X α β q c - unweightedMain X q c) := by
  have hh := fp_high_saving hθ hθ' ha hb hab
  have hs := fw_coefficient_saving hθ ha hb hb'
  have haxis := fp_axis_saving hθ hθ'
  intro j
  filter_upwards [eventually_ge_atTop 1, log_large 3, hh (j + 1),
    fp_scalar_estimate (by linarith) hθ' hs (j + 1), haxis (j + 1)] with X hx hl hh' hs' ha'
  intro c
  have hl' : 0 < Real.log X := by linarith
  have hx' : 0 < X := by linarith
  refine le_trans ?_ ((add_le_add (hh' c) (add_le_add (hs' c) (ha' c))).trans ?_)
  · rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun q hq => ?_
    rw [fp_modes hx hb (mem_filter.mp hq).2]
    refine le_trans ?_ ((abs_add_le (fpHighSum X α β q (c q))
      (fpScalarError X α β q (c q) + (fpAxisSum X q (c q) * normalizer q - unweightedMain X q (c q)))).trans
      (add_le_add_right (abs_add_le _ _) _))
    unfold fpScalarError; exact le_of_eq (congrArg abs (by ring))
  · rw [pow_succ]; field_simp; linarith

end
end Conjectures.Goldbach.Ogp12FactorPrimes_aux
