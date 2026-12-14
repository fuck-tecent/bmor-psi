import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIRows
import Conjectures.Goldbach.Ogp12DiagonalWeighted.LocalDensity

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Filter
noncomputable section

def normalizer (a b q : ℕ) : ℝ :=
  psi a b q * (q : ℝ) / ((q.totient : ℝ) * extraDensity a b q)

def AxisSaving (a b : ℕ) (θ : ℝ) : Prop :=
  ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
    ∑ q ∈ unitModuli X θ c, |axisSum a b X q (c q) * normalizer a b q - mainTerm a b X q (c q)| ≤
      X / Real.log X ^ j

def lineMass (a b : ℕ) (X : ℝ) (q : ℕ) (r : ℕ × ℕ) : ℝ :=
  ∑ n ∈ typeIPrimes X (Real.sqrt (X / (a : ℝ))) q r.1,
    Real.log n * ((typeILine a b X q r.2 n).card : ℝ)

def rowScale (a b q : ℕ) : ℝ := 2 * extraDensity a b q / (q : ℝ)

lemma lineMass_error {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {X : ℝ} (hx : 4 ≤ X)
    (hl : 1 ≤ Real.log X) {q : ℕ} (hq : 1 ≤ q) (hqX : (q : ℝ) ≤ X ^ (1 / 4 : ℝ)) (r : ℕ × ℕ) :
    |lineMass a b X q r - rowScale a b q * arcMass a b X q r.1| ≤
      2 * (4 * (a : ℝ) + 4) * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) / (q : ℝ) := by
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have ha1 : (1 : ℝ) ≤ a := Nat.one_le_cast.mpr ha
  let S := typeIPrimes X (Real.sqrt (X / (a : ℝ))) q r.1
  have hRa_le : Real.sqrt (X / (a : ℝ)) ≤ Real.sqrt X :=
    Real.sqrt_le_sqrt (div_le_self hx0.le ha1)
  have hcard : (S.card : ℝ) ≤ 2 * Real.sqrt X := by
    have hs : S ⊆ range (⌊Real.sqrt (X / (a : ℝ))⌋₊ + 1) := filter_subset _ _
    refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
    rw [card_range, Nat.cast_add, Nat.cast_one]
    linarith [(sqrt_bounds hx).1, Nat.floor_le (Real.sqrt_nonneg (X / (a : ℝ))), hRa_le]
  rw [lineMass, arcMass, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ _n ∈ S, Real.log X * ((4 * (a : ℝ) + 4) * X ^ (1 / 8 : ℝ)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun n hn => ?_)
      obtain ⟨hn, _, hp, hcut⟩ := (typeIPrimes_mem (Real.sqrt_nonneg _)).mp hn
      rw [mul_left_comm (rowScale a b q), ← mul_sub, abs_mul, abs_of_nonneg
        (Real.log_nonneg (Nat.one_le_cast.mpr hp.pos))]
      have hscale : rowScale a b q * arcHeight a b X n =
          2 * arcHeight a b X n * extraDensity a b q / (q : ℝ) := by
        unfold rowScale; ring
      rw [hscale]
      exact mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr hp.pos)
          (hn.trans (hRa_le.trans (sqrt_bounds hx).2)))
        (typeILine_bound ha hb hx1 hq r.2 hp hcut) (abs_nonneg _) hL.le
    _ ≤ 2 * Real.sqrt X * (Real.log X * ((4 * (a : ℝ) + 4) * X ^ (1 / 8 : ℝ))) := by
      rw [sum_const, nsmul_eq_mul]; gcongr
    _ ≤ _ := by
      rw [le_div_iff₀ hqr, Real.sqrt_eq_rpow]
      have he : X ^ (7 / 8 : ℝ) = X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ) * X ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; norm_num
      rw [he]
      have hm := mul_le_mul (show Real.log X ≤ Real.log X ^ 2 by nlinarith) hqX hqr.le (sq_nonneg _)
      have hc : 0 ≤ 2 * (4 * (a : ℝ) + 4) * X ^ (1 / 2 : ℝ) * X ^ (1 / 8 : ℝ) := by positivity
      linarith only [mul_le_mul_of_nonneg_left hm hc]

lemma normalizer_bounds {a b q : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) (hq : 1 ≤ q) :
    0 ≤ normalizer a b q ∧ normalizer a b q ≤ 2 * (a : ℝ) * psi a b 1 * tau q ^ 2 := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hd := extraDensity_pos a b q
  have hd_lo := extraDensity_lower ha b q
  have hp := psi_pos ha hb hab hq
  have hp' := (psi_one ha hb hab).1
  have ht := one_le_tau hq
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  rw [normalizer, div_le_iff₀ (mul_pos hφ hd)]
  refine ⟨by positivity, ?_⟩
  have h1 : 1 ≤ 2 * (a : ℝ) * extraDensity a b q := by
    have := mul_le_mul_of_nonneg_left hd_lo (by positivity : (0 : ℝ) ≤ 2 * (a : ℝ))
    field_simp at this
    exact this
  calc
    psi a b q * (q : ℝ)
      ≤ (psi a b 1 * tau q) * (tau q * (q.totient : ℝ)) :=
        mul_le_mul (psi_le ha hb hab hq) (totient_bound hq) hq'.le (by positivity)
    _ = (psi a b 1 * tau q ^ 2 * (q.totient : ℝ)) * 1 := by ring
    _ ≤ (psi a b 1 * tau q ^ 2 * (q.totient : ℝ)) * (2 * (a : ℝ) * extraDensity a b q) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * (a : ℝ) * psi a b 1 * tau q ^ 2 * ((q.totient : ℝ) * extraDensity a b q) := by ring

lemma axis_normalization {a b q c : ℕ} (hq : 1 ≤ q) (hc : c.Coprime q) (X : ℝ) :
    mainTerm a b X q c =
      (∑ _r ∈ typeIConic a b q c,
        rowScale a b q * (Real.pi / 4 * X / Real.sqrt ((a : ℝ) * b) / (q.totient : ℝ))) *
      normalizer a b q := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hφ : 0 < (q.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hd : 0 < extraDensity a b q := extraDensity_pos a b q
  rw [mainTerm, density, area, ite_eq_left hc, sum_const, nsmul_eq_mul,
    show (typeIConic a b q c).card = conic a b q c from rfl, rowScale, normalizer]
  field_simp
  ring

theorem axis_discrepancy {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    ∃ B : ℝ, 0 < B ∧ ∀ {X : ℝ}, 4 ≤ X → 1 ≤ Real.log X →
      (2 * a * b : ℝ) ≤ X ^ (3 / 8 : ℝ) →
      ∀ {q c : ℕ}, 1 ≤ q → (q : ℝ) ≤ X ^ (1 / 4 : ℝ) → c.Coprime q →
        |axisSum a b X q c * normalizer a b q - mainTerm a b X q c| ≤
          B * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) * tau q ^ 3 := by
  obtain ⟨A, hA, ha_est⟩ := arcMass_estimate ha hb
  have hp := (psi_one ha hb hab).1
  have ha' : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  refine ⟨(2 * (4 * (a : ℝ) + 4) + 2 * A) * (2 * (a : ℝ) * psi a b 1), by positivity, ?_⟩
  intro X hx hl hx' q c hq hqX hc
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqX' := hqX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (1 / 4 : ℝ) ≤ 3 / 8))
  have hqX'' := hqX.trans ((Real.rpow_le_rpow_of_exponent_le hx1
    (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hrow : 0 ≤ rowScale a b q ∧ rowScale a b q ≤ 2 / (q : ℝ) := by
    rw [rowScale]
    refine ⟨div_nonneg (mul_nonneg (by norm_num) (extraDensity_pos a b q).le) hqr.le,
      div_le_div_of_nonneg_right ?_ hqr.le⟩
    linarith [extraDensity_le_one a b q]
  let E := (2 * (4 * (a : ℝ) + 4) + 2 * A) * Real.log X ^ 2 * X ^ (7 / 8 : ℝ) / (q : ℝ)
  have hone (r : ℕ × ℕ) (hr : r ∈ typeIConic a b q c) :
      |lineMass a b X q r -
        rowScale a b q * (Real.pi / 4 * X / Real.sqrt ((a : ℝ) * b) / (q.totient : ℝ))| ≤ E := by
    obtain ⟨hr, hu, _⟩ := mem_filter.mp hr
    refine (abs_sub_le _ (rowScale a b q * arcMass a b X q r.1) _).trans
      ((add_le_add (lineMass_error ha hb hx hl hq hqX r)
        (show _ ≤ 2 / (q : ℝ) * (A * Real.log X ^ 2 * X ^ (7 / 8 : ℝ)) from ?_)).trans_eq ?_)
    · rw [← mul_sub, abs_mul, abs_of_nonneg hrow.1]
      exact mul_le_mul hrow.2 (ha_est hx hl hqX'' (mem_range.mp (mem_product.mp hr).1) hu)
        (abs_nonneg _) (by positivity)
    · unfold E; ring
  have hs : |axisSum a b X q c - ∑ _r ∈ typeIConic a b q c,
      rowScale a b q * (Real.pi / 4 * X / Real.sqrt ((a : ℝ) * b) / (q.totient : ℝ))| ≤
        tau q * (q : ℝ) * E := by
    rw [axisSum_fibers ha hb hab hx0.le hx' hq hqX' hc, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hone).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold E; positivity)
    unfold tau; exact_mod_cast conic_le ha hb hab hq hc
  have hnb := normalizer_bounds ha hb hab hq
  rw [axis_normalization hq hc, ← sub_mul, abs_mul, abs_of_nonneg hnb.1]
  refine (mul_le_mul hs hnb.2 hnb.1 ((abs_nonneg _).trans hs)).trans_eq ?_
  unfold E; field_simp

theorem typeI_axis_saving {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) : AxisSaving a b θ := by
  obtain ⟨B, hB, hb_est⟩ := axis_discrepancy ha hb hab
  intro j
  have hlarge := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 8)).eventually
    (eventually_ge_atTop (2 * a * b : ℝ))
  filter_upwards [eventually_ge_atTop 4, log_large 1, hlarge,
    power_saving (by linarith : 7 / 8 + θ < 1) (B * 2 ^ 8) 10 j] with X hx hl hx' he
  intro c
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hl' : 0 < Real.log X := by linarith
  let N := ⌊X ^ θ⌋₊
  have hN : 1 ≤ N := Nat.le_floor (by simpa using Real.one_le_rpow hx1 hθ)
  have hNX : (N : ℝ) ≤ X :=
    (Nat.floor_le (by positivity : 0 ≤ X ^ θ)).trans
      ((Real.rpow_le_rpow_of_exponent_le hx1 (by linarith : θ ≤ 1)).trans_eq (Real.rpow_one X))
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
    exact hb_est hx hl hx' hq (hqX.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))) hc
  · rw [Real.rpow_add hx0] at he
    exact le_trans (le_of_eq (by ring)) he

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
