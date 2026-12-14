import Conjectures.Goldbach.Ogp12FiWeighted.TypeIRows
import Conjectures.Goldbach.Ogp12FiWeighted.Assembly

namespace Conjectures.Goldbach.Ogp12FiWeighted_aux

open Finset Filter
noncomputable section

def lineMass (X : ℝ) (q : ℕ) (r : ℕ × ℕ) :=
  ∑ n ∈ typeIPrimes X (Real.sqrt X) q r.1, Real.log n * ((typeILine X q r.2 n).card : ℝ)

def rowScale (q : ℕ) : ℝ := 2 / (parityScale q * (q : ℝ))

lemma lineMass_error {X : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) {q : ℕ} (hq : 1 ≤ q)
    (hqX : (q : ℝ) ≤ X ^ (1 / 4 : ℝ)) (r : ℕ × ℕ) :
    |lineMass X q r - rowScale q * arcMass X q r.1| ≤
      12 * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) / q := by
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let S := typeIPrimes X (Real.sqrt X) q r.1
  have hcard : (S.card : ℝ) ≤ 2 * Real.sqrt X := by
    have hs : S ⊆ range (⌊Real.sqrt X⌋₊ + 1) := filter_subset _ _
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [card_range, Nat.cast_add, Nat.cast_one]
    linarith [(sqrt_bounds hx).1, Nat.floor_le (Real.sqrt_nonneg X)]
  rw [lineMass, arcMass, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _n ∈ S, Real.log X * (6 * X ^ (1 / 8 : ℝ)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
      obtain ⟨hn, _, hp, hcut⟩ := (typeIPrimes_mem (Real.sqrt_nonneg _)).mp hn
      rw [mul_left_comm (rowScale q), ← mul_sub, abs_mul, abs_of_nonneg
        (Real.log_nonneg (Nat.one_le_cast.mpr hp.pos)), rowScale, div_mul_eq_mul_div]
      exact mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr hp.pos) (hn.trans (sqrt_bounds hx).2))
        (typeILine_bound hx1 hq r.2 hp hcut) (abs_nonneg _) hL.le
    _ ≤ 2 * Real.sqrt X * (Real.log X * (6 * X ^ (1 / 8 : ℝ))) := by
      rw [sum_const, nsmul_eq_mul]; gcongr
    _ ≤ _ := by
      rw [le_div_iff₀ hqr, Real.sqrt_eq_rpow]
      have he : X ^ (7 / 8 : ℝ) = X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ) * X ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
      rw [he]
      have hm := mul_le_mul (show Real.log X ≤ Real.log X ^ 2 by nlinarith) hqX hqr.le (sq_nonneg _)
      linarith only [mul_le_mul_of_nonneg_left hm (by positivity :
        0 ≤ 12 * X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ))]

lemma normalizer_bounds {q : ℕ} (hq : 1 ≤ q) :
    0 ≤ normalizer q ∧ normalizer q ≤ 2 * psi 1 * tau q ^ 2 := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hp := psi_pos hq
  have hp' := psi_one.1
  have ht := one_le_tau hq
  have ht' : 0 < tau q := by linarith
  rw [normalizer, div_le_iff₀ hφ]
  refine ⟨by split <;> positivity, ?_⟩
  calc
    _ ≤ 2 * (psi 1 * tau q) * (tau q * q.totient) := by
      have hs : (if Odd q then (2 : ℝ) else 1) ≤ 2 := by split <;> norm_num
      exact mul_le_mul (mul_le_mul hs (psi_le hq) hp.le (by norm_num)) (totient_bound hq)
        hq'.le (by positivity)
    _ = _ := by ring

lemma axis_normalization {q c : ℕ} (hq : 1 ≤ q) (hc : c.Coprime q) (X : ℝ) :
    mainTerm X q c = (∑ _r ∈ typeIConic q c, rowScale q * (Real.pi / 4 * X / q.totient)) *
      normalizer q := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  rw [mainTerm_eq, density, ite_eq_left hc, sum_const, nsmul_eq_mul,
    show (typeIConic q c).card = conic q c from rfl, rowScale, parityScale, normalizer]
  split <;> push_cast <;> field_simp <;> ring

theorem axis_discrepancy : ∃ B : ℝ, 0 < B ∧ ∀ {X : ℝ}, 4 ≤ X → 1 ≤ Real.log X →
    2 ≤ X ^ (3 / 8 : ℝ) → ∀ {q c : ℕ}, 1 ≤ q → (q : ℝ) ≤ X ^ (1 / 4 : ℝ) → c.Coprime q →
    |axisSum X q c * normalizer q - mainTerm X q c| ≤
      B * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) * tau q ^ 3 := by
  obtain ⟨A, hA, ha⟩ := arcMass_estimate
  have hp := psi_one.1
  refine ⟨(12 + 2 * A) * (2 * psi 1), by positivity, ?_⟩
  intro X hx hl hx' q c hq hqX hc
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqX' := hqX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 4 : ℝ) ≤ 3 / 8))
  have hqX'' := hqX.trans ((Real.rpow_le_rpow_of_exponent_le hx1
    (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hrow : 0 ≤ rowScale q ∧ rowScale q ≤ 2 / q := by
    rw [rowScale]
    refine ⟨by positivity, div_le_div_of_nonneg_left (by norm_num) hqr ?_⟩
    exact le_mul_of_one_le_left hqr.le (Nat.one_le_cast.mpr (parityScale_pos q))
  let E := (12 + 2 * A) * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) / q
  have hone (r : ℕ × ℕ) (hr : r ∈ typeIConic q c) :
      |lineMass X q r - rowScale q * (Real.pi / 4 * X / q.totient)| ≤ E := by
    obtain ⟨hr, hu, _⟩ := mem_filter.mp hr
    refine (abs_sub_le _ (rowScale q * arcMass X q r.1) _).trans
      ((add_le_add (lineMass_error hx hl hq hqX r)
        (show _ ≤ 2 / (q : ℝ) * (A * Real.log X ^ 2 * X ^ (7 / 8 : ℝ)) from ?_)).trans_eq ?_)
    · rw [← mul_sub, abs_mul, abs_of_nonneg hrow.1]
      exact mul_le_mul hrow.2 (ha hx hl hqX'' (mem_range.mp (mem_product.mp hr).1) hu)
        (abs_nonneg _) (by positivity)
    · unfold E; ring
  have hs : |axisSum X q c - ∑ _r ∈ typeIConic q c,
      rowScale q * (Real.pi / 4 * X / q.totient)| ≤ tau q * q * E := by
    rw [axisSum_fibers hx0.le hx' hq hqX' hc, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hone).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold E; positivity)
    unfold tau; exact_mod_cast conic_le hq hc
  rw [axis_normalization hq hc, ← sub_mul, abs_mul, abs_of_nonneg (normalizer_bounds hq).1]
  refine (mul_le_mul hs (normalizer_bounds hq).2 (normalizer_bounds hq).1
    ((abs_nonneg _).trans hs)).trans_eq ?_
  unfold E; field_simp

theorem typeI_axis_saving {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) : AxisSaving θ := by
  obtain ⟨B, hB, hb⟩ := axis_discrepancy
  intro j
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).eventually
    (eventually_ge_atTop 2)
  filter_upwards [eventually_ge_atTop 4, log_large 1, hlarge,
    power_saving (by linarith : 7 / 8 + θ < 1) (B * 2 ^ 8) 10 j] with X hx hl hx' he
  intro c
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hl' : 0 < Real.log X := by linarith
  let N := ⌊X ^ θ⌋₊
  obtain ⟨hN, hNX⟩ := modulus_range hx1 hθ (by linarith)
  have hmass : ∑ q ∈ unitModuli X θ c, tau q ^ 3 ≤ X ^ θ * (2 * Real.log X) ^ 8 := by
    calc
      _ ≤ ∑ q ∈ unitModuli X θ c, X ^ θ * (tau q ^ 3 / q) := by
        refine sum_le_sum fun q hq => ?_
        obtain ⟨hq, hq'⟩ := (mem_moduli hx1).mp (mem_filter.mp hq).1
        have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
        rw [← mul_div_assoc, le_div_iff₀ hqr, mul_comm]
        exact mul_le_mul_of_nonneg_right hq' (by unfold tau; positivity)
      _ ≤ ∑ q ∈ Icc 1 N, X ^ θ * (tau q ^ 3 / q) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by unfold tau; positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ((harmonic_majorant hN 3).trans ?_) (by positivity)
        have hn : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
        have hlog := Real.log_nonneg hn
        have he' : Real.log N ≤ Real.log X := Real.log_le_log (zero_lt_one.trans_le hn) hNX
        exact pow_le_pow_left₀ (by positivity) (by linarith) 8
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hmass (by positivity :
    0 ≤ B * Real.log X ^ 2 * X ^ (7 / 8 : ℝ))).trans ?_)
  · rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    obtain ⟨hq, hc⟩ := mem_filter.mp hq
    obtain ⟨hq, hqX⟩ := (mem_moduli hx1).mp hq
    exact hb hx hl hx' hq (hqX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))) hc
  · rw [Real.rpow_add hx0] at he
    exact le_trans (le_of_eq (by ring)) he

end
end Conjectures.Goldbach.Ogp12FiWeighted_aux
