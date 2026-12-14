import Conjectures.Erdos.P1017.Part078

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- CuspOutsideLargeSplitGap
section
namespace Erdos1017.CuspOutsideLargeSplitGap
theorem outside_large_contradiction {m ell x : ℝ} (hm : 9 ≤ m)
    (hell : 2 - 2 / m - 2 / (m + 1) ≤ ell) (hx0 : 0 ≤ x) (hx2 : x < 2)
    (hB : m * (m + 3) / (2 * (2 * m + 1)) ≤ x ^ 2)
    (hgap : 0 < m ^ 2 * Benchmark.splitValue (x / m) - (1 - 1 / m) -
      ell * (x ^ 2 - 1) / 2) : False := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m + 1 := by linarith
  have hr : x / m ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    constructor
    · exact div_nonneg hx0 hm0.le
    · apply (div_le_iff₀ hm0).mpr
      linarith
  have hbound := Benchmark.splitValue_le_nineteen_twentieths hr
  have hscaled := mul_le_mul_of_nonneg_left hbound (pow_nonneg hm0.le 3)
  have hupper : m ^ 3 * ((x / m) ^ 2 * (1 - (19 / 20) * (x / m))) =
      m * x ^ 2 - (19 / 20) * x ^ 3 := by
    field_simp [hm0.ne']
  rw [hupper] at hscaled
  have hD : m * (1 - ell / 2) ≤ (2 * m + 1) / (m + 1) := by
    calc
      m * (1 - ell / 2) ≤ m * (1 - (2 - 2 / m - 2 / (m + 1)) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hm0.le
      _ = (2 * m + 1) / (m + 1) := by
        field_simp [hm0.ne', hm1.ne']
        ring
  have hpositive := mul_pos hm0 hgap
  have hgapIdentity : m * (m ^ 2 * Benchmark.splitValue (x / m) - (1 - 1 / m) -
      ell * (x ^ 2 - 1) / 2) = m ^ 3 * Benchmark.splitValue (x / m) - m + 1 -
        (m * ell / 2) * (x ^ 2 - 1) := by
    field_simp [hm0.ne']
    ring
  rw [hgapIdentity] at hpositive
  have henv : 0 < (m * (1 - ell / 2)) * (x ^ 2 - 1) + 1 - (19 / 20) * x ^ 3 := by
    nlinarith
  have hnegative := CuspOutsideLarge.outside_large_excess_neg hm hD hx0 hB
  nlinarith
end Erdos1017.CuspOutsideLargeSplitGap
end
-- CuspOutsideSmallRangeCertificates
section
namespace Erdos1017.CuspOutsideSmallRange
theorem six_cell_three_neg (x : ℝ) :
    (-107 * x ^ 2 + 336 * x - 264) / 84 < 0 := by
  have hid : 107 * (107 * x ^ 2 - 336 * x + 264) = (107 * x - 168) ^ 2 + 24 := by
    ring
  have hpositive : 0 < 107 * x ^ 2 - 336 * x + 264 := by
    nlinarith [sq_nonneg (107 * x - 168)]
  exact div_neg_of_neg_of_pos (by linarith) (by norm_num)
theorem six_cell_four_neg {x : ℝ} (hx : 11 / 5 ≤ x ^ 2) :
    (-479 * x ^ 2 + 1260 * x - 816) / 420 < 0 := by
  have hid : (479 * x ^ 2 + 816) ^ 2 - (1260 * x) ^ 2 =
      85801 / 25 + (1018342 / 5) * (x ^ 2 - 11 / 5) +
        229441 * (x ^ 2 - 11 / 5) ^ 2 := by ring
  have hgap : 0 < (479 * x ^ 2 + 816) ^ 2 - (1260 * x) ^ 2 := by
    nlinarith [sq_nonneg (x ^ 2 - 11 / 5)]
  have hpositive : 0 < 479 * x ^ 2 + 816 := by nlinarith [sq_nonneg x]
  have hlinear : 1260 * x < 479 * x ^ 2 + 816 := by
    by_contra hnot
    have hle := le_of_not_gt hnot
    have hproduct := mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ 1260 * x + (479 * x ^ 2 + 816) by linarith)
    nlinarith
  exact div_neg_of_neg_of_pos (by linarith) (by norm_num)
theorem seven_cell_four_neg {x : ℝ} (hx : 51 / 20 ≤ x ^ 2) :
    (-331 * x ^ 2 + 980 * x - 721) / 280 < 0 := by
  have hid : (331 * x ^ 2 + 721) ^ 2 - (980 * x) ^ 2 =
      144601 / 400 + (756631 / 10) * (x ^ 2 - 51 / 20) +
        109561 * (x ^ 2 - 51 / 20) ^ 2 := by ring
  have hgap : 0 < (331 * x ^ 2 + 721) ^ 2 - (980 * x) ^ 2 := by
    nlinarith [sq_nonneg (x ^ 2 - 51 / 20)]
  have hpositive : 0 < 331 * x ^ 2 + 721 := by nlinarith [sq_nonneg x]
  have hlinear : 980 * x < 331 * x ^ 2 + 721 := by
    by_contra hnot
    have hle := le_of_not_gt hnot
    have hproduct := mul_nonneg (sub_nonneg.mpr hle)
      (show 0 ≤ 980 * x + (331 * x ^ 2 + 721) by linarith)
    nlinarith
  exact div_neg_of_neg_of_pos (by linarith) (by norm_num)
theorem seven_envelope_bound {D x : ℝ} (hD : D ≤ 15 / 8) (hx : 7 / 4 ≤ x) :
    D * (x ^ 2 - 1) + 1 - (15 / 16) * x ^ 3 ≤ -161 / 1024 := by
  have hparameter := mul_le_mul_of_nonneg_right hD
    (show 0 ≤ x ^ 2 - 1 by nlinarith)
  have hshift : 0 ≤ x - 7 / 4 := sub_nonneg.mpr hx
  have hcube := mul_nonneg (sq_nonneg (x - 7 / 4)) hshift
  have hid : (15 / 8) * (x ^ 2 - 1) + 1 - (15 / 16) * x ^ 3 =
      -161 / 1024 - (525 / 256) * (x - 7 / 4) -
        (195 / 64) * (x - 7 / 4) ^ 2 - (15 / 16) * (x - 7 / 4) ^ 3 := by ring
  nlinarith [sq_nonneg (x - 7 / 4)]
theorem eight_envelope_bound {D x : ℝ} (hD : D ≤ 17 / 9) (hx : 5 / 3 ≤ x) :
    D * (x ^ 2 - 1) + 1 - (19 / 20) * x ^ 3 ≤ -13 / 324 := by
  have hparameter := mul_le_mul_of_nonneg_right hD
    (show 0 ≤ x ^ 2 - 1 by nlinarith)
  have hshift : 0 ≤ x - 5 / 3 := sub_nonneg.mpr hx
  have hcube := mul_nonneg (sq_nonneg (x - 5 / 3)) hshift
  have hid : (17 / 9) * (x ^ 2 - 1) + 1 - (19 / 20) * x ^ 3 =
      -13 / 324 - (175 / 108) * (x - 5 / 3) -
        (103 / 36) * (x - 5 / 3) ^ 2 - (19 / 20) * (x - 5 / 3) ^ 3 := by ring
  nlinarith [sq_nonneg (x - 5 / 3)]
end Erdos1017.CuspOutsideSmallRange
end
-- CuspOutsideSmallCaps
section
namespace Erdos1017.CuspOutsideSmallCaps
theorem outside_six_cap {ell x : ℝ} (hx0 : 0 ≤ x) (hbase : 27 / 13 ≤ x ^ 2)
    (hx2 : x < 2) (hell : 29 / 21 ≤ ell)
    (hgap : 0 < 36 * Benchmark.splitValue (x / 6) - 5 / 6 - ell * (x ^ 2 - 1) / 2) :
    x / 6 ∈ Set.Ioo (1 / 5 : ℝ) (1 / 4) ∧ x ^ 2 < 11 / 5 := by
  have hrlo : 1 / 5 < x / 6 := by
    by_contra hnot
    have hupper : x ≤ 6 / 5 := by linarith
    have hsq := mul_le_mul hupper hupper hx0 (by norm_num : (0 : ℝ) ≤ 6 / 5)
    nlinarith
  have hslope := mul_nonneg (sub_nonneg.mpr hell) (show 0 ≤ x ^ 2 - 1 by linarith)
  have hgapLower :
      0 < 36 * Benchmark.splitValue (x / 6) - 5 / 6 - (29 / 21) * (x ^ 2 - 1) / 2 := by
    nlinarith
  have hrhi : x / 6 < 1 / 4 := by
    by_contra hnot
    have hcell : Benchmark.splitValue (x / 6) = Benchmark.splitPolynomial 3 (x / 6) := by
      apply Benchmark.splitValue_on_cell 2
      norm_num
      constructor <;> linarith
    rw [hcell] at hgapLower
    norm_num [Benchmark.splitPolynomial] at hgapLower
    have hnegative := CuspOutsideSmallRange.six_cell_three_neg x
    nlinarith
  have hcell : Benchmark.splitValue (x / 6) = Benchmark.splitPolynomial 4 (x / 6) := by
    apply Benchmark.splitValue_on_cell 3
    norm_num
    constructor <;> linarith
  have hcap : x ^ 2 < 11 / 5 := by
    by_contra hnot
    have hnegative := CuspOutsideSmallRange.six_cell_four_neg (le_of_not_gt hnot)
    rw [hcell] at hgapLower
    norm_num [Benchmark.splitPolynomial] at hgapLower
    nlinarith
  exact ⟨⟨hrlo, hrhi⟩, hcap⟩
theorem outside_seven_cap {ell x : ℝ} (hx0 : 0 ≤ x) (hbase : 7 / 3 ≤ x ^ 2)
    (hx2 : x < 2) (hell : 41 / 28 ≤ ell)
    (hgap : 0 < 49 * Benchmark.splitValue (x / 7) - 6 / 7 - ell * (x ^ 2 - 1) / 2) :
    x / 7 ∈ Set.Ioo (1 / 5 : ℝ) (1 / 4) ∧ x ^ 2 < 51 / 20 := by
  have hr : x / 7 ∈ Set.Icc (0 : ℝ) (1 / 3) := ⟨by linarith, by linarith⟩
  have hbound := Benchmark.splitValue_le_fifteen_sixteenths hr
  have hD : 7 * (1 - ell / 2) ≤ 15 / 8 := by linarith
  have henv : 0 < (7 * (1 - ell / 2)) * (x ^ 2 - 1) + 1 - (15 / 16) * x ^ 3 := by
    nlinarith
  have hxhi : x < 7 / 4 := by
    by_contra hnot
    have hnegative := CuspOutsideSmallRange.seven_envelope_bound hD (le_of_not_gt hnot)
    linarith
  have hrlo : 1 / 5 < x / 7 := by
    by_contra hnot
    have hupper : x ≤ 7 / 5 := by linarith
    have hsq := mul_le_mul hupper hupper hx0 (by norm_num : (0 : ℝ) ≤ 7 / 5)
    nlinarith
  have hrhi : x / 7 < 1 / 4 := by linarith
  have hslope := mul_nonneg (sub_nonneg.mpr hell) (show 0 ≤ x ^ 2 - 1 by linarith)
  have hgapLower :
      0 < 49 * Benchmark.splitValue (x / 7) - 6 / 7 - (41 / 28) * (x ^ 2 - 1) / 2 := by
    nlinarith
  have hcell : Benchmark.splitValue (x / 7) = Benchmark.splitPolynomial 4 (x / 7) := by
    apply Benchmark.splitValue_on_cell 3
    norm_num
    constructor <;> linarith
  have hcap : x ^ 2 < 51 / 20 := by
    by_contra hnot
    have hnegative := CuspOutsideSmallRange.seven_cell_four_neg (le_of_not_gt hnot)
    rw [hcell] at hgapLower
    norm_num [Benchmark.splitPolynomial] at hgapLower
    nlinarith
  exact ⟨⟨hrlo, hrhi⟩, hcap⟩
theorem outside_eight_cap {ell x : ℝ} (hx0 : 0 ≤ x) (hx2 : x < 2)
    (hell : 55 / 36 ≤ ell)
    (hgap : 0 < 64 * Benchmark.splitValue (x / 8) - 7 / 8 - ell * (x ^ 2 - 1) / 2) :
    x ^ 2 < 25 / 9 := by
  have hr : x / 8 ∈ Set.Icc (0 : ℝ) (1 / 4) := ⟨by linarith, by linarith⟩
  have hbound := Benchmark.splitValue_le_nineteen_twentieths hr
  have hD : 8 * (1 - ell / 2) ≤ 17 / 9 := by linarith
  have henv : 0 < (8 * (1 - ell / 2)) * (x ^ 2 - 1) + 1 - (19 / 20) * x ^ 3 := by
    nlinarith
  have hxhi : x < 5 / 3 := by
    by_contra hnot
    have hnegative := CuspOutsideSmallRange.eight_envelope_bound hD (le_of_not_gt hnot)
    linarith
  nlinarith
end Erdos1017.CuspOutsideSmallCaps
end
-- CuspOutsideHoleCertificates
section
namespace Erdos1017.CuspOutsideHole
theorem weighted_inventory_bound {w p t W Z H : ℝ} (hw : 2 ≤ w)
    (hp : p ^ 2 ≤ W) (ht : t ^ 2 + Z ≤ H) :
    w * (W + 2 * p * t - 2 * p ^ 2 + Z) ≤
      w * (w - 1) * W + (w - 1) * Z + H := by
  have hw0 : 0 ≤ w := by linarith
  have hproduct : 0 ≤ w * (w - 2) * (W - p ^ 2) :=
    mul_nonneg (mul_nonneg hw0 (sub_nonneg.mpr hw)) (sub_nonneg.mpr hp)
  have hgap : 0 ≤ H - t ^ 2 - Z := by linarith
  have hnonneg := add_nonneg (add_nonneg (sq_nonneg (w * p - t)) hproduct) hgap
  have hid : (w * p - t) ^ 2 + w * (w - 2) * (W - p ^ 2) + (H - t ^ 2 - Z) =
      w * (w - 1) * W + (w - 1) * Z + H -
        w * (W + 2 * p * t - 2 * p ^ 2 + Z) := by ring
  rw [hid] at hnonneg
  exact sub_nonneg.mp hnonneg
theorem outside_six_contradiction {p t W Z : ℝ}
    (hinventory : 1 ≤ W + 2 * p * t - 2 * p ^ 2 + Z)
    (hp : p ^ 2 ≤ W) (ht : t ^ 2 + Z ≤ 11 / 5)
    (hW : W ≤ 24 / 1015) (hZ : Z ≤ 18 / 35) : False := by
  have hbound := weighted_inventory_bound (w := 8) (by norm_num) hp ht
  norm_num at hbound
  nlinarith
theorem outside_seven_contradiction {p t W Z : ℝ}
    (hinventory : 1 ≤ W + 2 * p * t - 2 * p ^ 2 + Z)
    (hp : p ^ 2 ≤ W) (ht : t ^ 2 + Z ≤ 51 / 20)
    (hW : W ≤ 91 / 3280) (hZ : Z ≤ 217 / 400) : False := by
  have hbound := weighted_inventory_bound (w := 9) (by norm_num) hp ht
  norm_num at hbound
  nlinarith
theorem outside_eight_contradiction {p t W Z : ℝ}
    (hinventory : 1 ≤ W + 2 * p * t - 2 * p ^ 2 + Z)
    (hp : p ^ 2 ≤ W) (ht : t ^ 2 + Z ≤ 25 / 9)
    (hW : W ≤ 232 / 13365) (hZ : Z ≤ 128 / 243) : False := by
  have hbound := weighted_inventory_bound (w := 11) (by norm_num) hp ht
  norm_num at hbound
  nlinarith
end Erdos1017.CuspOutsideHole
end
-- CuspOutsideSmallExclusion
section
namespace Erdos1017.CuspOutsideSmallExclusion
private theorem budget_estimates {U lam b k ell x t W Z : ℝ}
    (hlam : 1 < lam) (hU : lam < U) (hU2 : U < 2)
    (hell : ell ∈ Set.Ico lam U) (hW : 0 ≤ W)
    (hb0 : 0 ≤ b - 1) (hk0 : 0 ≤ k)
    (hbid : (b - 1) * (2 - lam) = U - 1)
    (hkid : k * (U - lam) * (2 - lam) = (U - 1) * lam)
    (hH : x ^ 2 = t ^ 2 + Z)
    (hreserve : U - ell < (2 - ell) * Z - ell * W)
    (hvariance : (ell - 1) * Z < (U - ell) * (t ^ 2 - 1)) :
    0 < Z ∧ b + k * W < x ^ 2 ∧ (U - 1) * Z < (U - ell) * (x ^ 2 - 1) := by
  have hA : 0 < U - 1 := by linarith
  have hd : 0 < U - ell := sub_pos.mpr hell.2
  have he : 0 < 2 - ell := by linarith [hell.2]
  have hell0 : 0 ≤ ell := by linarith [hell.1]
  have hZ : 0 < Z := by
    have hproduct := mul_nonneg hell0 hW
    have hpos : 0 < (2 - ell) * Z := by linarith
    exact pos_of_mul_pos_right hpos he.le
  have hvar : (U - 1) * Z < (U - ell) * (x ^ 2 - 1) := by
    rw [hH]
    nlinarith only [hvariance]
  have hdelta : U - ell ≤ U - lam := by linarith [hell.1]
  have heta : 2 - ell ≤ 2 - lam := by linarith [hell.1]
  have hproduct := mul_le_mul hdelta heta he.le (sub_nonneg.mpr hU.le)
  have hk : k * (U - ell) * (2 - ell) ≤ (U - 1) * ell := by
    calc
      k * (U - ell) * (2 - ell) = k * ((U - ell) * (2 - ell)) := by ring
      _ ≤ k * ((U - lam) * (2 - lam)) := mul_le_mul_of_nonneg_left hproduct hk0
      _ = (U - 1) * lam := by nlinarith only [hkid]
      _ ≤ (U - 1) * ell := mul_le_mul_of_nonneg_left hell.1 hA.le
  have hb : (b - 1) * (2 - ell) ≤ U - 1 := by
    calc
      (b - 1) * (2 - ell) ≤ (b - 1) * (2 - lam) :=
        mul_le_mul_of_nonneg_left heta hb0
      _ = U - 1 := hbid
  have hr := mul_lt_mul_of_pos_left hreserve hA
  have hz := mul_lt_mul_of_pos_left hvar he
  have hc : (U - 1) * ell * W <
      (U - ell) * (2 - ell) * (x ^ 2 - 1) - (U - ell) * (U - 1) := by
    nlinarith only [hr, hz]
  have hkw := mul_le_mul_of_nonneg_right hk hW
  have hbd := mul_le_mul_of_nonneg_left hb hd.le
  have hnegative : (U - ell) * (2 - ell) * (b + k * W - x ^ 2) < 0 := by
    nlinarith only [hc, hkw, hbd]
  refine ⟨hZ, ?_, hvar⟩
  by_contra hnot
  have hnonnegative :=
    mul_nonneg (mul_pos hd he).le (sub_nonneg.mpr (le_of_not_gt hnot))
  exact (not_lt_of_ge hnonnegative) hnegative
theorem outside_six_contradiction {ell x p t W Z : ℝ}
    (hell : ell ∈ Set.Ico (29 / 21 : ℝ) (5 / 3)) (hx0 : 0 ≤ x) (hx2 : x < 2)
    (hgap : 0 < 36 * Benchmark.splitValue (x / 6) - 5 / 6 - ell * (x ^ 2 - 1) / 2)
    (hH : x ^ 2 = t ^ 2 + Z) (hp : p ^ 2 ≤ W)
    (hinventory : 1 ≤ W + 2 * p * t - 2 * p ^ 2 + Z)
    (hreserve : 5 / 3 - ell < (2 - ell) * Z - ell * W)
    (hvariance : (ell - 1) * Z < (5 / 3 - ell) * (t ^ 2 - 1)) : False := by
  have hW0 : 0 ≤ W := (sq_nonneg p).trans hp
  obtain ⟨hZ0, hlower, hvar⟩ := budget_estimates (b := (27 / 13 : ℝ)) (k := (203 / 39 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hell hW0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hH hreserve hvariance
  have hbase : (27 / 13 : ℝ) ≤ x ^ 2 := by nlinarith only [hlower, hW0]
  have hcap := (CuspOutsideSmallCaps.outside_six_cap hx0 hbase hx2 hell.1 hgap).2
  have hWcap : W < 24 / 1015 := by nlinarith only [hlower, hcap]
  have hd : 0 < 5 / 3 - ell := sub_pos.mpr hell.2
  have hsmall := mul_lt_mul_of_pos_left
    (show x ^ 2 - 1 < (11 / 5 : ℝ) - 1 by linarith) hd
  have hbound := mul_le_mul_of_nonneg_right
    (show 5 / 3 - ell ≤ (2 / 7 : ℝ) by linarith [hell.1])
    (by norm_num : (0 : ℝ) ≤ 11 / 5 - 1)
  have hZcap : Z ∈ Set.Ioo (0 : ℝ) (18 / 35) :=
    ⟨hZ0, by nlinarith only [hvar, hsmall, hbound]⟩
  apply CuspOutsideHole.outside_six_contradiction hinventory hp ?_ hWcap.le hZcap.2.le
  rw [← hH]
  exact hcap.le
theorem outside_seven_contradiction {ell x p t W Z : ℝ}
    (hell : ell ∈ Set.Ico (41 / 28 : ℝ) (12 / 7)) (hx0 : 0 ≤ x) (hx2 : x < 2)
    (hgap : 0 < 49 * Benchmark.splitValue (x / 7) - 6 / 7 - ell * (x ^ 2 - 1) / 2)
    (hH : x ^ 2 = t ^ 2 + Z) (hp : p ^ 2 ≤ W)
    (hinventory : 1 ≤ W + 2 * p * t - 2 * p ^ 2 + Z)
    (hreserve : 12 / 7 - ell < (2 - ell) * Z - ell * W)
    (hvariance : (ell - 1) * Z < (12 / 7 - ell) * (t ^ 2 - 1)) : False := by
  have hW0 : 0 ≤ W := (sq_nonneg p).trans hp
  obtain ⟨hZ0, hlower, hvar⟩ := budget_estimates (b := (7 / 3 : ℝ)) (k := (164 / 21 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hell hW0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hH hreserve hvariance
  have hbase : (7 / 3 : ℝ) ≤ x ^ 2 := by nlinarith only [hlower, hW0]
  have hcap := (CuspOutsideSmallCaps.outside_seven_cap hx0 hbase hx2 hell.1 hgap).2
  have hWcap : W < 91 / 3280 := by nlinarith only [hlower, hcap]
  have hd : 0 < 12 / 7 - ell := sub_pos.mpr hell.2
  have hsmall := mul_lt_mul_of_pos_left
    (show x ^ 2 - 1 < (51 / 20 : ℝ) - 1 by linarith) hd
  have hbound := mul_le_mul_of_nonneg_right
    (show 12 / 7 - ell ≤ (1 / 4 : ℝ) by linarith [hell.1])
    (by norm_num : (0 : ℝ) ≤ 51 / 20 - 1)
  have hZcap : Z ∈ Set.Ioo (0 : ℝ) (217 / 400) :=
    ⟨hZ0, by nlinarith only [hvar, hsmall, hbound]⟩
  apply CuspOutsideHole.outside_seven_contradiction hinventory hp ?_ hWcap.le hZcap.2.le
  rw [← hH]
  exact hcap.le
theorem outside_eight_contradiction {ell x p t W Z : ℝ}
    (hell : ell ∈ Set.Ico (55 / 36 : ℝ) (7 / 4)) (hx0 : 0 ≤ x) (hx2 : x < 2)
    (hgap : 0 < 64 * Benchmark.splitValue (x / 8) - 7 / 8 - ell * (x ^ 2 - 1) / 2)
    (hH : x ^ 2 = t ^ 2 + Z) (hp : p ^ 2 ≤ W)
    (hinventory : 1 ≤ W + 2 * p * t - 2 * p ^ 2 + Z)
    (hreserve : 7 / 4 - ell < (2 - ell) * Z - ell * W)
    (hvariance : (ell - 1) * Z < (7 / 4 - ell) * (t ^ 2 - 1)) : False := by
  have hW0 : 0 ≤ W := (sq_nonneg p).trans hp
  obtain ⟨hZ0, hlower, hvar⟩ := budget_estimates (b := (44 / 17 : ℝ)) (k := (1485 / 136 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) hell hW0 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hH hreserve hvariance
  have hcap := CuspOutsideSmallCaps.outside_eight_cap hx0 hx2 hell.1 hgap
  have hWcap : W < 232 / 13365 := by nlinarith only [hlower, hcap]
  have hd : 0 < 7 / 4 - ell := sub_pos.mpr hell.2
  have hsmall := mul_lt_mul_of_pos_left
    (show x ^ 2 - 1 < (25 / 9 : ℝ) - 1 by linarith) hd
  have hbound := mul_le_mul_of_nonneg_right
    (show 7 / 4 - ell ≤ (2 / 9 : ℝ) by linarith [hell.1])
    (by norm_num : (0 : ℝ) ≤ 25 / 9 - 1)
  have hZcap : Z ∈ Set.Ioo (0 : ℝ) (128 / 243) :=
    ⟨hZ0, by nlinarith only [hvar, hsmall, hbound]⟩
  apply CuspOutsideHole.outside_eight_contradiction hinventory hp ?_ hWcap.le hZcap.2.le
  rw [← hH]
  exact hcap.le
end Erdos1017.CuspOutsideSmallExclusion
end
-- CuspOutsidePeakScalar
section
namespace Erdos1017.CuspOutsidePeakScalar
theorem squared_base_of_raw_budgets {m ell x t W Z : ℝ} (hm : 9 ≤ m)
    (hell : ell ∈ Set.Ico (2 - 2 / m - 2 / (m + 1)) (2 - 2 / m))
    (hW : 0 ≤ W) (hH : x ^ 2 = t ^ 2 + Z)
    (hreserve : 2 - 2 / m - ell < (2 - ell) * Z - ell * W)
    (hvariance : (ell - 1) * Z < (2 - 2 / m - ell) * (t ^ 2 - 1)) :
    m * (m + 3) / (2 * (2 * m + 1)) < x ^ 2 := by
  let U := 2 - 2 / m
  let B := m * (m + 3) / (2 * (2 * m + 1))
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m + 1 := by linarith
  have hm2 : 0 < 2 * (2 * m + 1) := by linarith
  have hquot : 2 / m < 1 := (div_lt_iff₀ hm0).mpr (by linarith)
  have hquot1 : 2 / (m + 1) < 1 := (div_lt_iff₀ hm1).mpr (by linarith)
  have hU : 1 < U := by dsimp [U]; linarith
  have hU2 : U < 2 := by dsimp [U]; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hm0]
  have hell0 : 0 ≤ ell := by linarith [hell.1]
  have hd : 0 < U - ell := sub_pos.mpr hell.2
  have he : 0 < 2 - ell := by linarith [hell.2]
  have hB : 0 ≤ B - 1 := by
    have hB1 : 1 ≤ B := by
      apply (le_div_iff₀ hm2).mpr
      nlinarith
    linarith
  have hidentity : (B - 1) * (2 - (2 - 2 / m - 2 / (m + 1))) = U - 1 := by
    dsimp [B, U]
    field_simp
    ring
  have hb : (B - 1) * (2 - ell) ≤ U - 1 := by
    calc
      (B - 1) * (2 - ell) ≤
          (B - 1) * (2 - (2 - 2 / m - 2 / (m + 1))) :=
        mul_le_mul_of_nonneg_left (by linarith [hell.1]) hB
      _ = U - 1 := hidentity
  have hr : U - ell < (2 - ell) * Z := by
    dsimp [U]
    linarith [mul_nonneg hell0 hW]
  have hv : (U - 1) * Z < (U - ell) * (x ^ 2 - 1) := by
    rw [hH]
    dsimp [U]
    nlinarith only [hvariance]
  have hr' := mul_lt_mul_of_pos_left hr (show 0 < U - 1 by linarith)
  have hv' := mul_lt_mul_of_pos_left hv he
  have hc : (U - ell) * (U - 1) < (U - ell) * ((2 - ell) * (x ^ 2 - 1)) := by
    nlinarith only [hr', hv']
  have hc' := (mul_lt_mul_iff_right₀ hd).mp hc
  have hfinal : (2 - ell) * (B - 1) < (2 - ell) * (x ^ 2 - 1) := by
    nlinarith only [hb, hc']
  have := (mul_lt_mul_iff_right₀ he).mp hfinal
  dsimp [B] at this
  linarith
theorem outside_contradiction {k : ℕ} {ell x p t W Z : ℝ} (hk : 6 ≤ k)
    (hell : ell ∈ Set.Ico (2 - 2 / (k : ℝ) - 2 / ((k : ℝ) + 1))
      (2 - 2 / (k : ℝ)))
    (hx0 : 0 ≤ x) (hx2 : x < 2)
    (hgap : 0 < (k : ℝ) ^ 2 * Benchmark.splitValue (x / k) -
      (1 - 1 / (k : ℝ)) - ell * (x ^ 2 - 1) / 2)
    (hH : x ^ 2 = t ^ 2 + Z) (hp : p ^ 2 ≤ W)
    (hinventory : 1 ≤ W + 2 * p * t - 2 * p ^ 2 + Z)
    (hreserve : 2 - 2 / (k : ℝ) - ell < (2 - ell) * Z - ell * W)
    (hvariance : (ell - 1) * Z < (2 - 2 / (k : ℝ) - ell) * (t ^ 2 - 1)) :
    False := by
  by_cases hk9 : 9 ≤ k
  · have hm : (9 : ℝ) ≤ k := by exact_mod_cast hk9
    have hbase := squared_base_of_raw_budgets hm hell
      (le_trans (sq_nonneg p) hp) hH hreserve hvariance
    exact CuspOutsideLargeSplitGap.outside_large_contradiction hm hell.1 hx0 hx2
      hbase.le hgap
  · have hcases : k = 6 ∨ k = 7 ∨ k = 8 := by omega
    rcases hcases with rfl | rfl | rfl
    · norm_num at hell hgap hreserve hvariance
      exact CuspOutsideSmallExclusion.outside_six_contradiction hell hx0 hx2 (by linarith) hH hp
        hinventory hreserve hvariance
    · norm_num at hell hgap hreserve hvariance
      exact CuspOutsideSmallExclusion.outside_seven_contradiction hell hx0 hx2 (by linarith) hH hp
        hinventory hreserve hvariance
    · norm_num at hell hgap hreserve hvariance
      exact CuspOutsideSmallExclusion.outside_eight_contradiction hell hx0 hx2 (by linarith) hH hp
        hinventory hreserve hvariance
end Erdos1017.CuspOutsidePeakScalar
end
-- SelectedCuspOutsidePeak
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
open KernelOperator
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
set_option maxHeartbeats 800000 in
private theorem outside_missing_blocks (R : S.ReverseRecovery) (r i : S.I)
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (hr : R.plateau = {r})
    (hout : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∉ {x | S.ρ x = r.val} ∪ R.cuspSource) :
    let b := S.originalAtomMass r
    let A := S.originalAtomMass i
    let s := μ.real R.cuspSource
    let qS := ∫ p in R.cuspSource ×ˢ R.cuspSource, 1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
    b ^ 2 + 2 * b * s + qS + A ^ 2 ≤ 1 - 2 * d ∧
      b ^ 2 + qS + A ^ 2 ≤ ∑' j, (S.originalAtomMass j) ^ 2 := by
  classical
  let : Countable S.I := S.hI.to_subtype
  let P := {x | S.ρ x = r.val}
  let I := {x | S.ρ x = i.val}
  let C := R.cuspSource
  let Z := MultipartiteClassMasses.independentPairs S.collapsedPartLabel
  let K := fun p : Ω × Ω => 1 - adjacencyKernel W p.1 p.2
  have hP : MeasurableSet P := (S.hfibers r.val r.property).1
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hC : MeasurableSet C := R.measurableSet_cuspSource
  have hZ : MeasurableSet Z :=
    MultipartiteClassMasses.independentPairs_measurable _ S.measurable_collapsedPartLabel
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear
      (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
      (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hK : Integrable K (μ.prod μ) := (integrable_const 1).sub hG
  have hPP := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hP.prod hP)
  have hII := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hI.prod hI)
  have hPC := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hP.prod hC)
  have hCP := (integrable_const (1 : ℝ) (μ := μ.prod μ)).indicator (hC.prod hP)
  have hCC := hK.indicator (hC.prod hC)
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  have hSource : C = S.reverseCompulsorySource {r} := by dsimp [C, cuspSource]; rw [hr]
  rw [← hSource] at hg
  have hout' : ∀ᵐ x ∂μ, x ∈ I → x ∉ P ∪ C := (ae_restrict_iff' hI).mp hout
  have hhalf := S.ae_collapsed_half_support hW hd hgap true
  rw [Measure.prod_restrict] at hhalf
  have hhalf' := (ae_restrict_iff' ((S.measurableSet_half true).prod
    (S.measurableSet_half true))).mp hhalf
  have hevents := (Measure.quasiMeasurePreserving_fst.ae hout').and
    (Measure.quasiMeasurePreserving_snd.ae hout')
  have hle : (∫ p, ((P ×ˢ P).indicator (fun _ => (1 : ℝ)) p +
      (C ×ˢ C).indicator K p + (I ×ˢ I).indicator (fun _ => (1 : ℝ)) p) +
      (P ×ˢ C).indicator (fun _ => (1 : ℝ)) p +
      (C ×ˢ P).indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ) ≤ ∫ p, K p ∂μ.prod μ := by
    apply integral_mono_ae ((((hPP.add hCC).add hII).add hPC).add hCP) hK
    filter_upwards [hevents, hg.zero_II, hg.zero_IC,
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae hg.zero_IC,
      singleton_zero_II (S := S) i, adjacencyKernel_symm W] with p ho hpp hpc hcp hii hsym
    change (p.2 ∈ P → p.1 ∈ C → adjacencyKernel W p.2 p.1 = 0) at hcp
    have hdis : ∀ ⦃x⦄, x ∈ P → x ∉ C := Set.disjoint_left.mp hg.disjoint_IC
    have hnonneg : 0 ≤ K p := sub_nonneg.mpr (adjacency_moment_mem W p).2
    simp only [Pi.add_apply]
    repeat' rw [Set.indicator_apply]
    by_cases hxp : p.1 ∈ P <;> by_cases hyp : p.2 ∈ P <;>
      by_cases hxc : p.1 ∈ C <;> by_cases hyc : p.2 ∈ C <;>
      by_cases hxi : p.1 ∈ I <;> by_cases hyi : p.2 ∈ I
    all_goals first
      | exact False.elim (hdis hxp hxc)
      | exact False.elim (hdis hyp hyc)
      | exact False.elim (ho.1 hxi (Or.inl hxp))
      | exact False.elim (ho.1 hxi (Or.inr hxc))
      | exact False.elim (ho.2 hyi (Or.inl hyp))
      | exact False.elim (ho.2 hyi (Or.inr hyc))
      | skip
    all_goals try simp only [Set.mem_prod, hxp, hyp, hxc, hyc, hxi, hyi,
      and_self, and_true, and_false, ite_true, ite_false, zero_add, add_zero]
    all_goals first
      | exact le_rfl
      | exact hnonneg
      | dsimp [K]; rw [hpp hxp hyp]; norm_num
      | dsimp [K]; rw [hpc hxp hyc]; norm_num
      | have hz := hsym.trans (hcp hyp hxc); dsimp [K]; rw [hz]; norm_num
      | dsimp [K]; rw [hii hxi hyi]; norm_num
  have hleZ : (∫ p, (P ×ˢ P).indicator (fun _ => (1 : ℝ)) p +
      (C ×ˢ C).indicator K p + (I ×ˢ I).indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ) ≤
      ∫ p, Z.indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ := by
    apply integral_mono_ae ((hPP.add hCC).add hII) ((integrable_const 1).indicator hZ)
    filter_upwards [hevents, hhalf'] with p ho hh
    have hdis : ∀ ⦃x⦄, x ∈ P → x ∉ C := Set.disjoint_left.mp hg.disjoint_IC
    have hpZ : p.1 ∈ P → p.2 ∈ P → p ∈ Z := by
      intro hx hy
      apply mem_iUnion.mpr
      exact ⟨r, by simpa only [S.collapsedPartLabel_fiber] using (show p ∈ P ×ˢ P from ⟨hx, hy⟩)⟩
    have hiZ : p.1 ∈ I → p.2 ∈ I → p ∈ Z := by
      intro hx hy
      apply mem_iUnion.mpr
      exact ⟨i, by simpa only [S.collapsedPartLabel_fiber] using (show p ∈ I ×ˢ I from ⟨hx, hy⟩)⟩
    have hcK : p.1 ∈ C → p.2 ∈ C →
        K p = if p ∈ Z then 1 else 0 := by
      intro hx hy
      have he := hh ⟨Or.inl hx.1, Or.inl hy.1⟩
      change adjacencyKernel W p.1 p.2 = _ at he
      dsimp [K]
      rw [he]
      have hz := MultipartiteClassMasses.mem_independentPairs_iff S.collapsedPartLabel p
      change (p ∈ Z ↔ _) at hz
      split_ifs <;> simp_all
    simp only [Pi.add_apply]
    repeat' rw [Set.indicator_apply]
    by_cases hxp : p.1 ∈ P <;> by_cases hyp : p.2 ∈ P <;>
      by_cases hxc : p.1 ∈ C <;> by_cases hyc : p.2 ∈ C <;>
      by_cases hxi : p.1 ∈ I <;> by_cases hyi : p.2 ∈ I
    all_goals first
      | exact False.elim (hdis hxp hxc)
      | exact False.elim (hdis hyp hyc)
      | exact False.elim (ho.1 hxi (Or.inl hxp))
      | exact False.elim (ho.1 hxi (Or.inr hxc))
      | exact False.elim (ho.2 hyi (Or.inl hyp))
      | exact False.elim (ho.2 hyi (Or.inr hyc))
      | skip
    all_goals try simp only [Set.mem_prod, hxp, hyp, hxc, hyc, hxi, hyi,
      and_self, and_true, and_false, ite_true, ite_false, zero_add, add_zero]
    all_goals first
      | rw [ite_eq_left (hpZ hxp hyp)]
      | rw [ite_eq_left (hiZ hxi hyi)]
      | rw [hcK hxc hyc]
      | skip
    all_goals try split_ifs
    all_goals norm_num
  have hrect (D E : Set Ω) (hD : MeasurableSet D) (hE : MeasurableSet E) :
      (∫ p, (D ×ˢ E).indicator (fun _ => (1 : ℝ)) p ∂μ.prod μ) = μ.real D * μ.real E := by
    rw [integral_indicator (hD.prod hE), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_prod_prod]
  have hadd {f g : Ω × Ω → ℝ} (hf : Integrable f (μ.prod μ))
      (hg : Integrable g (μ.prod μ)) :
      (∫ p, (f + g) p ∂μ.prod μ) = (∫ p, f p ∂μ.prod μ) + ∫ p, g p ∂μ.prod μ :=
    integral_add' hf hg
  have hsum := hadd (((hPP.add hCC).add hII).add hPC) hCP
  rw [hadd ((hPP.add hCC).add hII) hPC, hadd (hPP.add hCC) hII,
    hadd hPP hCC] at hsum
  simp only [Pi.add_apply] at hsum
  rw [hsum, hrect P P hP hP, hrect I I hI hI, hrect P C hP hC, hrect C P hC hP,
    integral_indicator (hC.prod hC), integral_sub (integrable_const 1) hG] at hle
  have hsumZ := hadd (hPP.add hCC) hII
  rw [hadd hPP hCC] at hsumZ
  simp only [Pi.add_apply] at hsumZ
  rw [hsumZ, hrect P P hP hP, hrect I I hI hI, integral_indicator (hC.prod hC),
    integral_indicator hZ, setIntegral_const, smul_eq_mul, mul_one,
    MultipartiteClassMasses.independentPairs_mass _ S.measurable_collapsedPartLabel] at hleZ
  have heq : (∑' j, MultipartiteClassMasses.classMass μ S.collapsedPartLabel j ^ 2) =
      ∑' j, (S.originalAtomMass j) ^ 2 := by
    apply tsum_congr
    intro j
    rw [MultipartiteClassMasses.classMass, S.collapsedPartLabel_fiber]
    rfl
  rw [heq] at hleZ
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  have hd' : (∫ p, adjacencyKernel W p.1 p.2 ∂μ.prod μ) = 2 * d := by
    have hd' := hW.density_eq
    change (∫ p, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2 = d at hd'
    linarith
  rw [hd'] at hle
  constructor <;> dsimp [originalAtomMass, P, I, C] at * <;> nlinarith
set_option maxHeartbeats 800000 in
theorem no_cusp_outside_original_peak (R : S.ReverseRecovery) (r i : S.I)
    (k : ℕ) (hk : 6 ≤ k) (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2)
    (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hr : R.plateau = {r}) (hpeak : S.IsCommonForwardPeak d c i)
    (hout : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
      x ∉ {x | S.ρ x = r.val} ∪ R.cuspSource) : False := by
  obtain ⟨hd, hslope, hell, _, hmargin⟩ :=
    hW.cusp_contact_parameters k (by omega) hdk hgap hglobal
  obtain ⟨hDelta, j, _, _, hj, _, hreserve, _⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  have hji : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hDelta
  subst j
  let b := S.originalAtomMass r
  let A := S.originalAtomMass i
  let s := μ.real R.cuspSource
  let qS := ∫ p in R.cuspSource ×ˢ R.cuspSource,
    1 - adjacencyKernel W p.1 p.2 ∂μ.prod μ
  let QO := R.cuspWholeOutsideSquares r
  let H := 1 - 2 * density R.isFullReverseFlow.endpoint
  let x := (k : ℝ) * Real.sqrt H
  let t := (k : ℝ) * R.height
  let p := (k : ℝ) * b
  let Z := (k : ℝ) ^ 2 * QO
  let V := (k : ℝ) ^ 2 * (b ^ 2 + qS)
  have hk0 : (0 : ℝ) < k := by positivity
  have hk2 : 0 < (k : ℝ) ^ 2 := sq_pos_of_pos hk0
  have hcancel : (k : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2) = 1 := by field_simp
  have hmissing : 1 - 2 * d = 1 / (k : ℝ) ^ 2 := by rw [hdk]; ring
  have hG : Integrable (fun p : Ω × Ω => adjacencyKernel W p.1 p.2) (μ.prod μ) := by
    simpa only [mul_one] using integrable_kernel_bilinear
      (adjacencyKernel_measurable W) (adjacencyKernel_bound W)
      (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))
  have hqS : qS = s ^ 2 - ∫ p in R.cuspSource ×ˢ R.cuspSource,
      adjacencyKernel W p.1 p.2 ∂μ.prod μ := by
    dsimp [qS, s]
    rw [integral_sub (integrable_const 1) hG.integrableOn,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_prod_prod]
    ring
  have hq0 : 0 ≤ qS := integral_nonneg (fun p => sub_nonneg.mpr (adjacency_moment_mem W p).2)
  have hheight : R.height = b + s := by
    simpa only [b, s, cuspSource, hr, originalAtomMass] using R.singleton_height_eq_mass_add_source r hr
  have hH := R.cuspEndpoint_missing_eq_whole r hW hd hgap hr
  change H = R.height ^ 2 + QO at hH
  have hSource : R.cuspSource = S.reverseCompulsorySource {r} := by rw [cuspSource, hr]
  have hg := R.singleton_retainedSourceGeometry r hW hd hgap hr
  rw [← hSource] at hg
  have hf : MissingFlow.sourceSlice R.cuspSource R.flow =ᵐ[μ.prod μ]
      MissingFlow.OneCenter.sourceDensity μ {x | S.ρ x = r.val} R.cuspSource := by
    filter_upwards [R.sourceSlice_singleton hW r hr] with p hp
    change MissingFlow.sourceSlice R.cuspSource R.flow p =
      MissingFlow.AtomicAssignment.recipientDensity μ {x | S.ρ x = r.val} p.1 *
        R.cuspSource.indicator (fun _ => 1) p.2
    simpa only [hSource] using hp
  have hdrop : density R.cuspPartialModel - density R.isFullReverseFlow.endpoint =
      (∫ p in R.cuspSource ×ˢ R.cuspSource, adjacencyKernel W p.1 p.2 ∂μ.prod μ) / 2 := by
    have he := R.isFullReverseFlow.endpoint_density_eq_retained_sub (C := R.cuspSource) hg hf
    change density R.isFullReverseFlow.endpoint = density R.cuspPartialModel - _ at he
    linarith
  have hdrop' := R.cuspDensityDrop_nonnegative hW hd hgap
  obtain ⟨hblocks, hsquares⟩ := R.outside_missing_blocks r i hW hd hgap hr hout
  change b ^ 2 + 2 * b * s + qS + A ^ 2 ≤ 1 - 2 * d at hblocks
  change b ^ 2 + qS + A ^ 2 ≤ ∑' j, (S.originalAtomMass j) ^ 2 at hsquares
  have hpartial : 1 - 2 * density R.cuspPartialModel =
      b ^ 2 + 2 * b * s + qS + QO := by
    dsimp [H] at hH
    rw [hheight] at hH
    nlinarith only [hdrop, hH, hqS]
  have hQO : A ^ 2 ≤ QO := by
    change 0 ≤ d - density R.cuspPartialModel at hdrop'
    linarith only [hblocks, hpartial, hdrop']
  have hinventory : 1 / (k : ℝ) ^ 2 ≤ b ^ 2 + 2 * b * s + qS + QO := by
    change 0 ≤ d - density R.cuspPartialModel at hdrop'
    linarith only [hpartial, hmissing, hdrop']
  have hweighted := mul_le_mul_of_nonneg_left hsquares (show 0 ≤ -m by linarith [hell.1])
  have hQweighted := mul_le_mul_of_nonneg_left hQO (show 0 ≤ 2 + m by linarith [hell.2])
  have hrawReserve : (2 - 2 / (k : ℝ) + m) / (k : ℝ) ^ 2 <
      (2 + m) * QO - (-m) * (b ^ 2 + qS) := by
    change 2 * (c - m * d) + m + (-m) * (∑' j, (S.originalAtomMass j) ^ 2) ≤ 2 * A ^ 2 at hreserve
    nlinarith only [hmargin, hreserve, hweighted, hQweighted]
  have hbudget := R.cusp_endpoint_source_budget_whole r k (by omega) hdk hW hgap hglobal hr
  have henergy := R.isFullReverseFlow.energy_nonnegative hW hd hgap
  have he : 0 < c - ((k : ℝ) - 1) / (k : ℝ) ^ 3 := by
    have hid : 2 * (c - m * d) + m - (2 - 2 / (k : ℝ) + m) / (k : ℝ) ^ 2 =
        2 * (c - ((k : ℝ) - 1) / (k : ℝ) ^ 3) := by
      rw [hdk]
      field_simp
      ring
    linarith only [hmargin, hid]
  have hrawVariance : (-m - 1) * QO <
      (2 - 2 / (k : ℝ) + m) * (R.height ^ 2 - 1 / (k : ℝ) ^ 2) := by
    dsimp [QO]
    linarith only [hbudget, henergy, he]
  obtain ⟨hx0, hx2, _, _, hgapSplit⟩ := R.cusp_endpoint_normalized_range k hk hdk hW hgap hglobal
  change 0 ≤ x at hx0
  change x < 2 at hx2
  change 0 < (k : ℝ) ^ 2 * Benchmark.splitValue (x / k) - (1 - 1 / (k : ℝ)) -
    (-m) * (x ^ 2 - 1) / 2 at hgapSplit
  let := R.isFullReverseFlow.endpoint_probability
  have hxH : x ^ 2 = t ^ 2 + Z := by
    have hH0 : 0 ≤ H := by dsimp [H]; linarith [(density_mem R.isFullReverseFlow.endpoint).2]
    dsimp [x, t, Z]
    rw [mul_pow, Real.sq_sqrt hH0, hH]
    ring
  have hpV : p ^ 2 ≤ V := by dsimp [p, V]; nlinarith [mul_nonneg hk2.le hq0]
  have hinv : 1 ≤ V + 2 * p * t - 2 * p ^ 2 + Z := by
    have hi := mul_le_mul_of_nonneg_left hinventory hk2.le
    rw [hcancel] at hi
    dsimp [V, p, t, Z]
    rw [hheight]
    nlinarith only [hi]
  have hres : 2 - 2 / (k : ℝ) - (-m) < (2 - (-m)) * Z - (-m) * V := by
    have hi := mul_lt_mul_of_pos_left hrawReserve hk2
    have hc : (k : ℝ) ^ 2 * ((2 - 2 / (k : ℝ) + m) / (k : ℝ) ^ 2) =
        2 - 2 / (k : ℝ) + m := by field_simp
    rw [hc] at hi
    dsimp [V, Z]
    nlinarith only [hi]
  have hvar : (-m - 1) * Z < (2 - 2 / (k : ℝ) - (-m)) * (t ^ 2 - 1) := by
    have hi := mul_lt_mul_of_pos_left hrawVariance hk2
    have hc : (k : ℝ) ^ 2 * ((2 - 2 / (k : ℝ) + m) *
        (R.height ^ 2 - 1 / (k : ℝ) ^ 2)) =
        (2 - 2 / (k : ℝ) + m) * ((k : ℝ) ^ 2 * R.height ^ 2 - 1) := by
      field_simp
    rw [hc] at hi
    dsimp [Z, t]
    nlinarith only [hi]
  exact CuspOutsidePeakScalar.outside_contradiction hk ⟨hslope.1.le, hslope.2⟩
    hx0 hx2 hgapSplit hxH hpV hinv hres hvar
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedCuspLargeExclusion
section
noncomputable section
open MeasureTheory Filter Set
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ}
theorem no_cusp_contact_of_six_le (S : SelectedHighLowStructure W m)
    (k : ℕ) (hk : 6 ≤ k) (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2)
    (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) : False := by
  have hd := (hW.cusp_contact_parameters k (by omega) hdk hgap hglobal).1
  obtain ⟨R⟩ := S.exists_reverseRecovery hW hd hgap
  obtain ⟨r, hr⟩ := R.cusp_plateau_singleton k (by omega) hdk hW hgap hglobal
  obtain ⟨_, i, _, _, hpeak, _, _, _⟩ := S.exists_original_atomic_square_reserve hW hd hgap
  change S.IsCommonForwardPeak d c i at hpeak
  have hir : i ≠ r := by
    intro heq
    subst i
    have hmass := R.common_peak_head_mass r (by rw [hr]; simp) hW hpeak
    change S.originalAtomMass r = R.height at hmass
    obtain ⟨_, _, _, _, _, hcap, _, _⟩ :=
      S.cusp_atom_contact_guards r hW k (by omega) hdk hgap hglobal
    have hheight := R.cusp_height_gt_reciprocal k (by omega) hdk hW hgap hglobal
    linarith only [hmass, hcap, hheight]
  have hlocation := S.ae_compulsorySource_iff_fiberPredicate i R.plateau hW
  change ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val},
    x ∈ R.cuspSource ↔ S.fiberCompulsoryPredicate i R.plateau at hlocation
  by_cases hsource : S.fiberCompulsoryPredicate i R.plateau
  · exact R.no_cusp_source_peak r i k hk hdk hW hgap hglobal hr
      (hlocation.mono (fun _ hx => hx.mpr hsource)) hpeak
  · apply R.no_cusp_outside_original_peak r i k hk hdk hW hgap hglobal hr hpeak
    filter_upwards [hlocation, ae_restrict_mem (S.hfibers i.val i.property).1] with x hx hi
    intro hmem
    rcases hmem with hhead | hinside
    · exact hir (Subtype.ext (hi.symm.trans hhead))
    · exact hsource (hx.mp hinside)
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCuspExclusion
section
noncomputable section
open MeasureTheory
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {W : Model Ω μ} {m d c : ℝ}
theorem no_cusp_contact (S : SelectedHighLowStructure W m)
    (k : ℕ) (hk : 3 ≤ k) (hdk : d = (1 - 1 / (k : ℝ) ^ 2) / 2)
    (hW : FullStationaryClass d c W m) (hgap : benchmark d < c)
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) : False := by
  by_cases hlarge : 6 ≤ k
  · exact S.no_cusp_contact_of_six_le k hlarge hdk hW hgap hglobal
  · have hcases : k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact S.no_cusp_three_contact (by norm_num at hdk ⊢; exact hdk) hW hgap hglobal
    · exact S.no_cusp_four_contact (by norm_num at hdk ⊢; exact hdk) hW hgap hglobal
    · exact S.no_cusp_five_contact (by norm_num at hdk ⊢; exact hdk) hW hgap hglobal
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- CornerPrivateScalar
section
noncomputable section
open Set
namespace Erdos1017.CornerPrivateScalar
private theorem tangent_eq (h : ℝ) :
    Benchmark.mixedTangent (117 / 100) (h / 2) =
      217 / 702 * h + 4640687 / 89356878 := by
  norm_num [Benchmark.mixedTangent, Benchmark.mixedValue, Benchmark.mixedDensity,
    Benchmark.mixedDenominator]
  ring
private theorem rectangle_guards {h delta : ℝ}
    (hh : h ∈ Icc (23 / 100 : ℝ) (467 / 2000))
    (hdelta : delta ∈ Icc (2 / 11 : ℝ) (226 / 589)) :
    123 / 1000 < Benchmark.mixedTangent (117 / 100) (h / 2) ∧
      57 / 1000 < 2 * Benchmark.mixedTangent (117 / 100) (h / 2) - (1 - delta) * h ∧
      7 / 500 < 2 * Benchmark.mixedTangent (117 / 100) (h / 2) - h ∧
      79 / 100 * delta <
        3 * (2 * Benchmark.mixedTangent (117 / 100) (h / 2) - (1 - delta) * h) ∧
      2 * Benchmark.mixedTangent (117 / 100) (h / 2) - (1 - delta) * h < 1 / 2 := by
  rw [tangent_eq]
  have hll := mul_nonneg (sub_nonneg.mpr hdelta.1) (sub_nonneg.mpr hh.1)
  have hlu := mul_nonneg (sub_nonneg.mpr hdelta.1) (sub_nonneg.mpr hh.2)
  have hul := mul_nonneg (sub_nonneg.mpr hdelta.2) (sub_nonneg.mpr hh.1)
  have huu := mul_nonneg (sub_nonneg.mpr hdelta.2) (sub_nonneg.mpr hh.2)
  refine ⟨by linarith [hh.1], ?_, by linarith [hh.2], ?_, ?_⟩ <;>
    nlinarith [hh.1, hh.2, hdelta.1, hdelta.2]
private theorem alpha_lt_radius {A b h : ℝ}
    (hh : h ≤ (467 / 2000 : ℝ)) (hA : (1 / 3 : ℝ) < A) (hb : 0 ≤ b)
    (hbody : (A + b) ^ 2 ≤ h) : A + b < 121 / 250 := by
  nlinarith
theorem triangle_margin {A b k h delta c : ℝ}
    (hh : h ∈ Icc (23 / 100 : ℝ) (467 / 2000))
    (hdelta : delta ∈ Icc (2 / 11 : ℝ) (226 / 589))
    (hA : 1 / 3 < A) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hc : Benchmark.mixedTangent (117 / 100) (h / 2) < c)
    (hbody : (A + b) ^ 2 ≤ h)
    (htrace : b ≤ 2 * c - (1 - delta) * h →
      2 * (A + b) ^ 2 + (A + (2 * c - (1 - delta) * h) - b) ^ 2 + 4 * b * k ≤
        2 * h) :
    2 * delta * A < 3 * (2 * c - (1 - delta) * h) := by
  let gamma := 2 * c - (1 - delta) * h
  have hguards := rectangle_guards hh hdelta
  have hfloor : 2 * Benchmark.mixedTangent (117 / 100) (h / 2) -
      (1 - delta) * h < gamma := by dsimp only [gamma]; linarith only [hc]
  have hd : 0 < delta := by linarith [hdelta.1]
  have hA0 : 0 ≤ A := by linarith
  by_cases hbg : b ≤ gamma
  · have ht := htrace hbg
    have hterm : A ^ 2 ≤ (A + gamma - b) ^ 2 := by
      nlinarith [mul_nonneg hA0 (sub_nonneg.mpr hbg)]
    have hmass : A ^ 2 ≤ (A + b) ^ 2 := by nlinarith [mul_nonneg hA0 hb]
    have hsmall : A < (79 / 200 : ℝ) := by
      change 2 * (A + b) ^ 2 + (A + gamma - b) ^ 2 + 4 * b * k ≤ 2 * h at ht
      nlinarith [hh.2, mul_nonneg hb hk]
    have hmargin : (79 / 100 : ℝ) * delta < 3 * gamma := by
      linarith only [hguards.2.2.2.1, hfloor]
    change 2 * delta * A < 3 * gamma
    nlinarith [mul_pos hd (sub_pos.mpr hsmall)]
  · have hbg : gamma < b := lt_of_not_ge hbg
    have hcap := alpha_lt_radius hh.2 hA hb hbody
    have hlinear : 7 / 500 + 23 / 100 * delta < gamma := by
      have hp := mul_nonneg hd.le (sub_nonneg.mpr hh.1)
      nlinarith only [hguards.2.2.1, hfloor, hp]
    have hp := mul_pos (show 0 < 3 + 2 * delta by linarith) (sub_pos.mpr hlinear)
    have ha := mul_pos hd (show 0 < 121 / 250 - A - gamma by linarith)
    change 2 * delta * A < 3 * gamma
    nlinarith [sq_nonneg (delta - 25 / 92)]
theorem unsaturated_small_b_false {A b k h delta c : ℝ}
    (hh : h ∈ Icc (23 / 100 : ℝ) (467 / 2000))
    (hdelta : delta ∈ Icc (2 / 11 : ℝ) (226 / 589))
    (hA : 1 / 3 < A) (hb : 0 ≤ b) (hk : 0 ≤ k)
    (hc : Benchmark.mixedTangent (117 / 100) (h / 2) < c)
    (hbody : (A + b) ^ 2 ≤ h)
    (hbg : b ≤ 2 * c - (1 - delta) * h)
    (htrace : 2 * (A + b) ^ 2 +
      (A + (2 * c - (1 - delta) * h) - b) ^ 2 + 4 * b * k ≤ 2 * h)
    (hdemand : 2 * c ≤ (A + b) * (1 - A - b) - b * k) : False := by
  let alpha := A + b
  let B0 := Benchmark.mixedTangent (117 / 100) (h / 2)
  let g0 := 2 * B0 - (1 - delta) * h
  let z := 2 / 3 - alpha + g0
  let L := alpha * (1 - alpha) - 2 * B0
  have hguards := rectangle_guards hh hdelta
  have halpha : (1 / 3 : ℝ) ≤ alpha := by dsimp only [alpha]; linarith
  have halpha' : alpha < (1 / 2 : ℝ) := by
    have h := alpha_lt_radius hh.2 hA hb hbody
    dsimp only [alpha]
    linarith
  have hg0 : 0 < g0 := by dsimp only [g0, B0]; linarith [hguards.2.1]
  have hz : 0 < z := by dsimp only [z]; linarith
  have hactual : 0 ≤ A + (2 * c - (1 - delta) * h) - b := by linarith
  have hcompare : z ≤ A + (2 * c - (1 - delta) * h) - b := by
    dsimp only [z, alpha, g0, B0]
    linarith
  have hsquare := mul_nonneg (sub_nonneg.mpr hcompare) (show
      0 ≤ A + (2 * c - (1 - delta) * h) - b + z by linarith)
  have hT : 2 * alpha ^ 2 + z ^ 2 - 2 * h ≤ 0 := by
    dsimp only [alpha]
    nlinarith [mul_nonneg hb hk]
  have hL : 0 < L := by
    dsimp only [L, alpha, B0]
    nlinarith only [hc, hdemand, mul_nonneg hb hk]
  let zL := 2 / 3 - alpha + (2 * B0 - (9 / 11) * h)
  let Bmin := Benchmark.mixedTangent (117 / 100) ((23 / 100) / 2)
  let zmin := 2 / 3 - alpha + (2 * Bmin - (9 / 11) * (23 / 100))
  have hLguards := rectangle_guards hh
    (by norm_num : (2 / 11 : ℝ) ∈ Icc (2 / 11 : ℝ) (226 / 589))
  have hmin := rectangle_guards
    (by norm_num : (23 / 100 : ℝ) ∈ Icc (23 / 100 : ℝ) (467 / 2000))
    (by norm_num : (2 / 11 : ℝ) ∈ Icc (2 / 11 : ℝ) (226 / 589))
  have hzL : 0 < zL := by dsimp only [zL, B0]; linarith [hLguards.2.1]
  have hzmin : 0 < zmin := by dsimp only [zmin, Bmin]; linarith [hmin.2.1]
  have hzLupper : zL ≤ 5 / 6 := by
    dsimp only [zL, B0]
    linarith [hLguards.2.2.2.2]
  have hzminupper : zmin ≤ 5 / 6 := by
    dsimp only [zmin, Bmin]
    linarith [hmin.2.2.2.2]
  have hzorder : zL ≤ z := by
    have hp := mul_nonneg (sub_nonneg.mpr hdelta.1) (show 0 ≤ h by linarith [hh.1])
    dsimp only [zL, z, g0]
    nlinarith only [hp]
  have hsquares : zL ^ 2 ≤ z ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hzorder) (show 0 ≤ z + zL by linarith)]
  have hcoefficient : 0 < (zL + zmin) * (217 / 351 - 9 / 11) - 2 + 7 * (217 / 351) := by
    linarith only [hzLupper, hzminupper]
  have hdifference :
      (2 * alpha ^ 2 + zL ^ 2 - 2 * h - 7 * L) -
        (2 * alpha ^ 2 + zmin ^ 2 - 2 * (23 / 100) -
          7 * (alpha * (1 - alpha) - 2 * Bmin)) =
      (h - 23 / 100) *
        ((zL + zmin) * (217 / 351 - 9 / 11) - 2 + 7 * (217 / 351)) := by
    dsimp only [zL, zmin, L, B0, Bmin]
    rw [tangent_eq, tangent_eq]
    ring
  have hbase : 0 < 2 * alpha ^ 2 + zmin ^ 2 - 2 * (23 / 100) -
      7 * (alpha * (1 - alpha) - 2 * Bmin) := by
    have hid : 2 * alpha ^ 2 + zmin ^ 2 - 2 * (23 / 100) -
        7 * (alpha * (1 - alpha) - 2 * Bmin) =
        10 * (alpha - 11534488387 / 27303490500) ^ 2 +
          67716218641374307 / 24849353116119675000 := by
      dsimp only [zmin, Bmin]
      rw [tangent_eq]
      ring
    rw [hid]
    positivity
  have hdiff := mul_nonneg (sub_nonneg.mpr hh.1) hcoefficient.le
  linarith only [hdifference, hdiff, hbase, hsquares, hT, hL]
theorem unsaturated_large_b_false {A b k h delta c : ℝ}
    (hh : h ∈ Icc (23 / 100 : ℝ) (467 / 2000))
    (hdelta : delta ∈ Icc (2 / 11 : ℝ) (226 / 589))
    (hA : 1 / 3 < A)
    (hbg : 2 * c - (1 - delta) * h < b) (hk : 0 < k)
    (hc : Benchmark.mixedTangent (117 / 100) (h / 2) < c)
    (hbody : (A + b) ^ 2 ≤ h)
    (hdemand : 2 * c ≤ (A + b) * (1 - A - b) - b * k)
    (hcov : (A + b + k - h) ^ 2 <
      2 * (2 * c - (1 - delta) * h + 1 - delta) * k * (A + k)) : False := by
  have hguards := rectangle_guards hh hdelta
  have hc0 : (123 / 1000 : ℝ) < c := hguards.1.trans hc
  have hgamma : (57 / 1000 : ℝ) < 2 * c - (1 - delta) * h := by
    linarith only [hguards.2.1, hc]
  have hb : 0 < b := by linarith
  have hcap := alpha_lt_radius hh.2 hA hb.le hbody
  have halpha : A + b < (1 / 2 : ℝ) := by linarith
  have hlow : (109 / 250 : ℝ) < A + b := by
    by_contra hn
    have hp := mul_nonneg (show 0 ≤ 109 / 250 - (A + b) by linarith)
      (show 0 ≤ 1 - 109 / 250 - (A + b) by linarith)
    nlinarith [mul_pos hb hk]
  have hbk : b * k < (1 / 250 : ℝ) := by
    nlinarith only [hdemand, hc0, sq_nonneg (A + b - 1 / 2)]
  have hsmall : k < (4 / 57 : ℝ) := by
    have hp := mul_pos hk (show 0 < b - 57 / 1000 by linarith)
    nlinarith only [hp, hbk]
  have hnu : 2 * c - (1 - delta) * h + 1 - delta ≤ (22 / 25 : ℝ) := by
    have hp := mul_nonneg (sub_nonneg.mpr hdelta.1) (show 0 ≤ 1 - h by linarith [hh.2])
    nlinarith [hh.1, hdemand, mul_pos hb hk, sq_nonneg (A + b - 1 / 2)]
  have hleft : (81 / 400 + k) ^ 2 < (A + b + k - h) ^ 2 := by
    have hp := mul_pos (show 0 < A + b - h - 81 / 400 by linarith [hh.2])
      (show 0 < A + b - h + 81 / 400 + 2 * k by linarith [hh.2])
    nlinarith only [hp]
  have hright : 2 * (2 * c - (1 - delta) * h + 1 - delta) * k * (A + k) ≤
      (44 / 25 : ℝ) * k * (1 / 2 + k) := by
    have hp := mul_nonneg (sub_nonneg.mpr hnu)
      (show 0 ≤ k * (A + k) by positivity)
    have hq := mul_nonneg (show 0 ≤ (44 / 25 : ℝ) * k by positivity)
      (show 0 ≤ 1 / 2 - A by linarith)
    nlinarith only [hp, hq]
  have hsq : k ^ 2 ≤ (4 / 57 : ℝ) ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 4 / 57 - k by linarith)
      (show 0 ≤ 4 / 57 + k by positivity)]
  nlinarith only [hleft.trans (hcov.trans_le hright), hsq, hsmall]
private theorem cubic_positive {k K C : ℝ}
    (hk : 0 ≤ k) (hK : k ≤ K) (ha : 4 / 3 - C ≤ -3 * K)
    (hb : 2 * (7789 / 66000 : ℝ) - C / 3 < 0)
    (hend : 0 < (K + 7789 / 66000) ^ 2 - (C - K) * K * (K + 1 / 3)) :
    0 < (k + 7789 / 66000) ^ 2 - (C - k) * k * (k + 1 / 3) := by
  have hK0 : 0 ≤ K := hk.trans hK
  have hsq : k ^ 2 ≤ K ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hK) (add_nonneg hK0 hk)]
  have hcross : k * K ≤ K ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hK) hK0]
  have hp := mul_nonneg (show 0 ≤ -(4 / 3 - C) - 3 * K by linarith)
    (add_nonneg hk hK0)
  have hq := mul_nonneg hK0 hk
  have hbracket : 0 < -(k ^ 2 + k * K + K ^ 2) -
      (4 / 3 - C) * (k + K) - (2 * (7789 / 66000 : ℝ) - C / 3) := by
    nlinarith only [hsq, hcross, hp, hq, hb]
  have hid :
      ((k + 7789 / 66000) ^ 2 - (C - k) * k * (k + 1 / 3)) -
        ((K + 7789 / 66000) ^ 2 - (C - K) * K * (K + 1 / 3)) =
      (K - k) * (-(k ^ 2 + k * K + K ^ 2) -
        (4 / 3 - C) * (k + K) - (2 * (7789 / 66000 : ℝ) - C / 3)) := by ring
  have hp := mul_nonneg (sub_nonneg.mpr hK) hbracket.le
  linarith only [hid, hp, hend]
private theorem covariance_forces_cubic {A b k h nu C : ℝ}
    (hA : (1 / 3 : ℝ) < A) (hb : (1 / 55 : ℝ) < b) (hk : 0 < k)
    (hh : h ≤ (467 / 2000 : ℝ)) (hnu : 2 * nu < C - k)
    (hcov : (A + b + k - h) ^ 2 < 2 * nu * k * (A + k)) :
    (k + 7789 / 66000) ^ 2 < (C - k) * k * (k + 1 / 3) := by
  let r := A + k
  let r0 := k + 1 / 3
  let d := (1 / 55 : ℝ) - 467 / 2000
  have hr : 0 < r := by dsimp only [r]; linarith
  have hr0 : 0 < r0 := by dsimp only [r0]; linarith
  have hrr : r0 < r := by dsimp only [r, r0]; linarith
  have hrd : 0 < r + d := by dsimp only [r, d]; linarith
  have hleft : (r + d) ^ 2 < (A + b + k - h) ^ 2 := by
    have hp := mul_pos (show 0 < A + b + k - h - (r + d) by
      dsimp only [r, d]; linarith) (show 0 < A + b + k - h + (r + d) by
      dsimp only [r, d]; linarith)
    nlinarith only [hp]
  have hupper : (r + d) ^ 2 < (C - k) * k * r := by
    have hp := mul_pos (sub_pos.mpr hnu) (mul_pos hk hr)
    dsimp only [r] at hp ⊢
    nlinarith only [hleft, hcov, hp]
  have hd : d ^ 2 < r * r0 := by
    have hp := mul_pos (show 0 < r - 1 / 3 by dsimp only [r]; linarith) hr0
    have hq := mul_pos hk (show 0 < (1 / 3 : ℝ) by norm_num)
    dsimp only [d, r0] at hp hq ⊢
    nlinarith only [hp, hq]
  have hmon := mul_nonneg (sub_nonneg.mpr hrr.le) (sub_nonneg.mpr hd.le)
  have hratio : (r0 + d) ^ 2 * r ≤ (r + d) ^ 2 * r0 := by
    nlinarith only [hmon]
  have hmul := mul_lt_mul_of_pos_right hupper hr0
  have hfinal : (r0 + d) ^ 2 < (C - k) * k * r0 := by
    apply (mul_lt_mul_iff_left₀ hr).mp
    nlinarith only [hratio, hmul]
  convert hfinal using 1
  dsimp only [r0, d]
  ring
theorem saturated_false {A b k h delta c : ℝ}
    (hh : h ∈ Icc (23 / 100 : ℝ) (467 / 2000))
    (hdelta : delta ∈ Icc (2 / 11 : ℝ) (226 / 589))
    (hA : 1 / 3 < A) (hb : 0 < b) (hk : 0 < k) (hAk : k < A)
    (hc : Benchmark.mixedTangent (117 / 100) (h / 2) < c)
    (hbody : (A + b) ^ 2 ≤ h)
    (htrace : b ≤ 2 * c - (1 - delta) * h →
      2 * (A + b) ^ 2 + (A + (2 * c - (1 - delta) * h) - b) ^ 2 + 4 * b * k ≤
        2 * h)
    (hDelta : 0 < delta - 2 * (2 * c - (1 - delta) * h))
    (hV : 0 < 1 - 2 * h - A + k)
    (hcost : 2 * c ≤ A - A ^ 2 + 2 * b - 4 * A * b - 2 * b ^ 2 - b * k)
    (hbill : k + 2 * (2 * c - h) +
      ((A - k) * k / (1 - 2 * h - A + k)) *
        (delta - 2 * (2 * c - (1 - delta) * h)) < delta * (1 - 2 * h - A))
    (hcov : (A + b + k - h) ^ 2 <
      2 * (2 * c - (1 - delta) * h + 1 - delta) * k * (A + k)) : False := by
  let B0 := Benchmark.mixedTangent (117 / 100) (h / 2)
  let gamma := 2 * c - (1 - delta) * h
  let nu := gamma + 1 - delta
  let kappa := 2 * B0 - h
  let g0 := 2 * B0 - (1 - delta) * h
  let K0 := 2 * c - h
  let V0 := 1 - 2 * h - A
  let Hk := (A - k) * k / (V0 + k)
  let Delta := delta - 2 * gamma
  let Delta0 := delta - 2 * g0
  have hguards := rectangle_guards hh hdelta
  have hd : 0 < delta := by linarith only [hdelta.1]
  have hc0 : (123 / 1000 : ℝ) < c := hguards.1.trans hc
  have hgamma : (57 / 1000 : ℝ) < gamma := by
    dsimp only [gamma]
    linarith only [hguards.2.1, hc]
  have hkgap : kappa < K0 := by dsimp only [kappa, K0, B0]; linarith only [hc]
  have hcap := alpha_lt_radius hh.2 hA hb.le hbody
  have hV0 : 0 < V0 := by dsimp only [V0]; linarith only [hh.2, hcap, hb]
  have hHpos : 0 < Hk := div_pos (mul_pos (sub_pos.mpr hAk) hk) hV
  have hHone : Hk < 1 := by
    apply (div_lt_one hV).mpr
    have hp := mul_pos hk (show 0 < 1 - A + k by linarith)
    dsimp only [V0] at hV0
    nlinarith only [hp, hV0]
  have hpay : k + 2 * K0 + Hk * Delta < delta * V0 := hbill
  have hbasic : k + 2 * K0 < delta * V0 := by
    have hp : 0 < Hk * Delta := mul_pos hHpos hDelta
    linarith only [hpay, hp]
  have hpay0 : k + 2 * kappa + Hk * Delta0 < delta * V0 := by
    have hid : (2 * K0 + Hk * Delta) - (2 * kappa + Hk * Delta0) =
        2 * (K0 - kappa) * (1 - Hk) := by
      dsimp only [K0, kappa, Delta, Delta0, gamma, g0]
      ring
    have hp := mul_pos (sub_pos.mpr hkgap) (sub_pos.mpr hHone)
    nlinarith only [hid, hp, hpay]
  have hU : k < delta * (2 / 3 - 2 * h) - 2 * kappa := by
    have hp := mul_pos hd (show 0 < A - 1 / 3 by linarith)
    dsimp only [V0] at hbasic
    linarith only [hbasic, hp, hkgap]
  have hUmax : k < (4449466 / 94321149 : ℝ) := by
    have hp := mul_nonneg (sub_nonneg.mpr hdelta.2)
      (show 0 ≤ 2 / 3 - 2 * h by linarith [hh.2])
    dsimp only [kappa, B0] at hU
    rw [tangent_eq] at hU
    nlinarith only [hU, hp, hh.1]
  have hbmin : (1 / 55 : ℝ) < b := by
    by_contra hn
    have hbsmall : b ≤ (1 / 55 : ℝ) := le_of_not_gt hn
    have ht := htrace (show b ≤ gamma by linarith only [hbsmall, hgamma])
    have hterm : A ^ 2 ≤ (A + gamma - b) ^ 2 := by
      have hp := mul_nonneg (show 0 ≤ A by linarith)
        (show 0 ≤ gamma - b by linarith)
      nlinarith only [hp, sq_nonneg (gamma - b)]
    have hmass : A ^ 2 ≤ (A + b) ^ 2 := by
      nlinarith only [mul_pos (show 0 < A by linarith only [hA]) hb, sq_nonneg b]
    have hsmall : A < (79 / 200 : ℝ) := by
      change 2 * (A + b) ^ 2 + (A + gamma - b) ^ 2 + 4 * b * k ≤ 2 * h at ht
      nlinarith only [hh.2, mul_pos hb hk, ht, hterm, hmass, hA]
    have hp := mul_nonneg (show 0 ≤ 79 / 200 - A by linarith)
      (show 0 ≤ 1 - 79 / 200 - A - 4 * b by linarith)
    have hq := mul_nonneg (show 0 ≤ 1 / 55 - b by linarith)
      (show 0 ≤ 2 - 4 * (79 / 200) - 2 * (1 / 55) - 2 * b by linarith)
    have hcmin := hc
    rw [tangent_eq] at hcmin
    nlinarith only [hcmin, hh.1, hcost, hp, hq, mul_pos hb hk]
  have hnu : 2 * nu < 2 - 4 * delta / 3 - k := by
    have hp := mul_pos hd (show 0 < A - 1 / 3 by linarith)
    dsimp only [K0, V0] at hbasic
    dsimp only [nu, gamma]
    nlinarith only [hbasic, hp]
  by_cases hlow : delta ≤ (3 / 10 : ℝ)
  · have hsmall : k < (1 / 32 : ℝ) := by
      have hp := mul_nonneg (sub_nonneg.mpr hlow)
        (show 0 ≤ 2 / 3 - 2 * h by linarith [hh.2])
      dsimp only [kappa, B0] at hU
      rw [tangent_eq] at hU
      nlinarith only [hU, hp, hh.1, hh.2]
    have hnu' : 2 * nu < 58 / 33 - k := by linarith only [hnu, hdelta.1]
    have hforced := covariance_forces_cubic hA hbmin hk hh.2 hnu' hcov
    have hpositive := cubic_positive hk.le hsmall.le
      (by norm_num : 4 / 3 - (58 / 33 : ℝ) ≤ -3 * (1 / 32))
      (by norm_num : 2 * (7789 / 66000 : ℝ) - (58 / 33) / 3 < 0)
      (by norm_num : 0 < ((1 / 32 : ℝ) + 7789 / 66000) ^ 2 -
        (58 / 33 - 1 / 32) * (1 / 32) * (1 / 32 + 1 / 3))
    linarith only [hforced, hpositive]
  · by_cases hmiddle : delta ≤ (1 / 3 : ℝ)
    · have hsmall : k < (3 / 80 : ℝ) := by
        have hp := mul_nonneg (sub_nonneg.mpr hmiddle)
          (show 0 ≤ 2 / 3 - 2 * h by linarith [hh.2])
        dsimp only [kappa, B0] at hU
        rw [tangent_eq] at hU
        nlinarith only [hU, hp, hh.1, hh.2]
      have hnu' : 2 * nu < 8 / 5 - k := by linarith
      have hforced := covariance_forces_cubic hA hbmin hk hh.2 hnu' hcov
      have hpositive := cubic_positive hk.le hsmall.le
        (by norm_num : 4 / 3 - (8 / 5 : ℝ) ≤ -3 * (3 / 80))
        (by norm_num : 2 * (7789 / 66000 : ℝ) - (8 / 5) / 3 < 0)
        (by norm_num : 0 < ((3 / 80 : ℝ) + 7789 / 66000) ^ 2 -
          (8 / 5 - 3 / 80) * (3 / 80) * (3 / 80 + 1 / 3))
      linarith only [hforced, hpositive]
    · have hdelta' : (1 / 3 : ℝ) < delta := lt_of_not_ge hmiddle
      have hDelta0 : (7 / 50 : ℝ) < Delta0 := by
        have hll := mul_nonneg (sub_nonneg.mpr hdelta'.le) (sub_nonneg.mpr hh.1)
        have hlu := mul_nonneg (sub_nonneg.mpr hdelta'.le) (sub_nonneg.mpr hh.2)
        have hul := mul_nonneg (sub_nonneg.mpr hdelta.2) (sub_nonneg.mpr hh.1)
        have huu := mul_nonneg (sub_nonneg.mpr hdelta.2) (sub_nonneg.mpr hh.2)
        dsimp only [Delta0, g0, B0]
        rw [tangent_eq]
        nlinarith only [hll, hlu, hul, huu, hh.1, hh.2, hdelta.2, hdelta']
      have hsmall : k < (1 / 24 : ℝ) := by
        by_contra hn
        have hkl : (1 / 24 : ℝ) ≤ k := le_of_not_gt hn
        have hAk' : (17 / 60 : ℝ) < A - k := by linarith
        have hVk : V0 + k < (77 / 300 : ℝ) := by
          dsimp only [V0]
          linarith [hh.1]
        have hp := mul_pos (mul_pos (show 0 < A - k - 17 / 60 by linarith) hk)
          (show 0 < Delta0 by linarith)
        have hq := mul_nonneg (mul_nonneg (sub_nonneg.mpr hkl)
          (show 0 ≤ (17 / 60 : ℝ) by norm_num)) (show 0 ≤ Delta0 by linarith)
        have hr := mul_pos (show 0 < Delta0 - 7 / 50 by linarith)
          (show 0 < (17 / 60 : ℝ) * (1 / 24) by norm_num)
        have hnum : (17 / 2640 : ℝ) * (V0 + k) < (A - k) * k * Delta0 := by
          nlinarith only [hp, hq, hr, hVk]
        have hH : (17 / 2640 : ℝ) < Hk * Delta0 := by
          dsimp only [Hk]
          rw [div_mul_eq_mul_div]
          exact (lt_div_iff₀ hV).mpr hnum
        have hbudget : Hk * Delta0 < (4449466 / 94321149 : ℝ) - k := by
          have hp := mul_nonneg (sub_nonneg.mpr hdelta.2)
            (show 0 ≤ 2 / 3 - 2 * h by linarith [hh.2])
          have hq := mul_pos hd (show 0 < A - 1 / 3 by linarith)
          dsimp only [V0, kappa, B0] at hpay0
          rw [tangent_eq] at hpay0
          nlinarith only [hpay0, hp, hq, hh.1]
        linarith only [hH, hbudget, hkl]
      have hnu' : 2 * nu < 14 / 9 - k := by linarith
      have hforced := covariance_forces_cubic hA hbmin hk hh.2 hnu' hcov
      have hpositive := cubic_positive hk.le hsmall.le
        (by norm_num : 4 / 3 - (14 / 9 : ℝ) ≤ -3 * (1 / 24))
        (by norm_num : 2 * (7789 / 66000 : ℝ) - (14 / 9) / 3 < 0)
        (by norm_num : 0 < ((1 / 24 : ℝ) + 7789 / 66000) ^ 2 -
          (14 / 9 - 1 / 24) * (1 / 24) * (1 / 24 + 1 / 3))
      linarith only [hforced, hpositive]
end Erdos1017.CornerPrivateScalar
end
end
-- SelectedPrivateSaturatedQuota
section
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators Classical ENNReal
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω]
private theorem twice_cost_le_rootLeaves_add_two
    (η : PhysicalPrimal.Laws Ω) [∀ n, IsFiniteMeasure (η n)]
    (I : Set Ω) (hI : MeasurableSet I) [IsFiniteMeasure (PhysicalPrimal.rootLeaves η I)]
    (hsmall : ∀ n, n < 2 → η n = 0)
    (hroot : ∀ n, ∀ᵐ v ∂η n, ∃ i : Fin n, v i ∈ I) :
    2 * PhysicalPrimal.cost η ≤
      (PhysicalPrimal.rootLeaves η I).real univ + (η 2).real univ := by
  have hord (n : ℕ) : 2 * η n univ ≤
      PhysicalPrimal.orderRootLeaves n (η n) I univ + if n = 2 then η 2 univ else 0 := by
    by_cases hn : 3 ≤ n
    · exact (PhysicalPrimal.twice_mass_le_orderRootLeaves n hn (η n) I hI
        (hroot n)).trans (le_add_right le_rfl)
    · have hn' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hn' with rfl | rfl | rfl
      · simp [hsmall 0 (by omega)]
      · simp [hsmall 1 (by omega)]
      · have h := add_le_add_right
          (PhysicalPrimal.mass_le_orderFirstOccupation_of_has_root 2 (η 2) I hI
            (hroot 2)) (η 2 univ)
        simpa [PhysicalPrimal.orderRootLeaves_mass 2 (η 2) I hI, two_mul] using h
  have htotal : 2 * (∑' n, η n univ) ≤
      PhysicalPrimal.rootLeaves η I univ + η 2 univ := by
    calc
      2 * (∑' n, η n univ) = ∑' n, 2 * η n univ := (ENNReal.tsum_mul_left).symm
      _ ≤ ∑' n, (PhysicalPrimal.orderRootLeaves n (η n) I univ +
          if n = 2 then η 2 univ else 0) := ENNReal.tsum_le_tsum hord
      _ = PhysicalPrimal.rootLeaves η I univ + η 2 univ := by
        rw [ENNReal.tsum_add]
        simp [PhysicalPrimal.rootLeaves]
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) htotal
  have hcost : (∑' n, η n univ).toReal = PhysicalPrimal.cost η := by
    simpa only [PhysicalPrimal.cost, measureReal_def] using
      ENNReal.tsum_toReal_eq (fun n => measure_ne_top (η n) univ)
  rw [ENNReal.toReal_mul, hcost, ENNReal.toReal_add
    (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  simpa only [ENNReal.toReal_ofNat, measureReal_def] using hreal
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
  [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ} {S : SelectedHighLowStructure W m}
  {i p q : S.I} {c : ℝ}
namespace PrivatePhysicalPrimal
private theorem two_mass_le_saturated_stock_local (P : S.PrivatePhysicalPrimal i p c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hell : -m < 1) (hsat : S.IsSaturatedAtomPair p q) :
    (P.laws 2).real univ ≤
      μ.real {x | S.ρ x = p.val} * μ.real {x | S.ρ x = q.val} := by
  have : IsFiniteMeasure (P.laws 2) := P.finite 2
  let Y : Ω × Ω → ℝ := W.moment CappedColor.charge
  let T : Set (Ω × Ω) := {z | Y z = 1}
  let ρ := PhysicalPrimal.orderOccupation 2 (P.laws 2)
  have hρdom : ρ ≤ μ.prod μ := by
    calc
      ρ ≤ PhysicalPrimal.occupation P.laws :=
        Measure.le_sum (fun n => PhysicalPrimal.orderOccupation n (P.laws n)) 2
      _ = PhysicalPrimal.graphDemand μ
          {z | PhysicalRepresentative.adjacency W m z.1 z.2 = true} := P.feasible.2.2.2
      _ ≤ μ.prod μ := Measure.restrict_le_self
  have : IsFiniteMeasure ρ := isFiniteMeasure_of_le (μ.prod μ) hρdom
  have hρmass : ρ.real univ = 2 * (P.laws 2).real univ := by
    rw [show ρ = PhysicalPrimal.orderOccupation 2 (P.laws 2) from rfl,
      PhysicalPrimal.orderOccupation_mass]
    norm_num [show Fintype.card (PhysicalPrimal.PairIndex 2) = 2 by decide]
  have hYi : Integrable Y (μ.prod μ) :=
    Integrable.of_bound (chargeKernel_measurable W) 3 (chargeKernel_bound W)
  have hYρ : Integrable Y ρ := hYi.mono_measure hρdom
  have hcharge := (PhysicalPrimal.integral_charge 2 (P.laws 2) Y hYρ).2
  have ht : (∫ v, PhysicalPrimal.charge Y v ∂P.laws 2) = (P.laws 2).real univ := by
    have hYeq : Function.uncurry (chargeKernel W) = Y := rfl
    have htight : ∀ᵐ v ∂P.laws 2, PhysicalPrimal.charge Y v = 1 := by
      simpa only [hYeq] using P.tight_original 2
    rw [integral_congr_ae htight]
    simp only [integral_const, smul_eq_mul, mul_one]
  have hslack : (∫ z, 1 - Y z ∂ρ) = 0 := by
    rw [integral_sub (integrable_const 1) hYρ, integral_const, smul_eq_mul, mul_one,
      hρmass]
    change (∫ v, PhysicalPrimal.charge Y v ∂P.laws 2) = (∫ z, Y z ∂ρ) / 2 at hcharge
    linarith
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun z => sub_nonneg.mpr
      ((charge_moment_le_adjacency W z).trans (adjacency_moment_mem W z).2)))
    ((integrable_const 1).sub hYρ)).mp hslack
  have hconull : T =ᵐ[ρ] univ := by
    filter_upwards [hzero] with z hz
    change 1 - Y z = 0 at hz
    exact ⟨fun _ => mem_univ z, fun _ => by change Y z = 1; linarith⟩
  have hρsat : ρ.real univ ≤ (μ.prod μ).real T := by
    rw [measureReal_def, ← measure_congr hconull, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hρdom T)
  have hsatmass := hsat.saturated_mass_eq hW hd hgap hell
  change (μ.prod μ).real T =
    2 * μ.real {x | S.ρ x = p.val} * μ.real {x | S.ρ x = q.val} at hsatmass
  rw [hρmass, hsatmass] at hρsat
  linarith
theorem saturated_objective_le_private_quota (P : S.PrivatePhysicalPrimal i p c)
    {d : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hpeak : S.IsCommonForwardPeak d c i)
    (hhigh : ∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1)
    (hA : 1 / 3 < μ.real {x | S.ρ x = i.val})
    (hell : -m ∈ Ioo (1 / 2 : ℝ) 1)
    (hmargin : 2 * (1 + m) * μ.real {x | S.ρ x = i.val} <
      3 * (2 * (c - m * d) + m)) (hsat : S.IsSaturatedAtomPair p q) :
    let A := μ.real {x | S.ρ x = i.val}
    let b := μ.real {x | S.ρ x = p.val}
    let k := μ.real (({x | S.ρ x = i.val} ∪
      {x | S.ρ x = p.val})ᶜ \ S.rootNeighborhood p)
    2 * c ≤ A - A ^ 2 + 2 * b - 4 * A * b - 2 * b ^ 2 - b * k := by
  let I := {x | S.ρ x = i.val}
  let Pset := {x | S.ρ x = p.val}
  let Q := {x | S.ρ x = q.val}
  let E := I ∪ Pset
  let K := Eᶜ \ S.rootNeighborhood p
  let A := μ.real I
  let b := μ.real Pset
  let k := μ.real K
  have hI : MeasurableSet I := (S.hfibers i.val i.property).1
  have hP : MeasurableSet Pset := (S.hfibers p.val p.property).1
  have hE : MeasurableSet E := hI.union hP
  have hdis : Disjoint I Pset := Set.disjoint_left.mpr (by
    intro x hx hy
    exact P.distinct_roots (Subtype.ext (hx.symm.trans hy)))
  have hleaves : PhysicalPrimal.rootLeaves P.laws E =
      PhysicalPrimal.rootLeaves P.laws I + PhysicalPrimal.rootLeaves P.laws Pset := by
    unfold PhysicalPrimal.rootLeaves
    calc
      Measure.sum (fun n => PhysicalPrimal.orderRootLeaves n (P.laws n) E) =
          Measure.sum (fun n => PhysicalPrimal.orderRootLeaves n (P.laws n) I +
            PhysicalPrimal.orderRootLeaves n (P.laws n) Pset) := by
              congr 1
              funext n
              exact PhysicalPrimal.orderRootLeaves_union n (P.laws n) I Pset hP hdis
      _ = _ := (Measure.sum_add_sum _ _).symm
  have hquota : PhysicalPrimal.rootLeaves P.laws E =
      μ I • μ.restrict Eᶜ + μ Pset • μ.restrict (S.rootNeighborhood p) := by
    rw [hleaves, P.leaves_first, P.leaves_second]
  have : ∀ n, IsFiniteMeasure (P.laws n) := P.finite
  have hfirstfinite : IsFiniteMeasure (μ I • μ.restrict Eᶜ) := by
    constructor
    rw [Measure.smul_apply, Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top (measure_ne_top μ I) (measure_ne_top μ Eᶜ))
  have hsecondfinite : IsFiniteMeasure
      (μ Pset • μ.restrict (S.rootNeighborhood p)) := by
    constructor
    rw [Measure.smul_apply, Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
      (measure_ne_top μ Pset) (measure_ne_top μ (S.rootNeighborhood p)))
  have : IsFiniteMeasure (PhysicalPrimal.rootLeaves P.laws E) := by
    constructor
    rw [hquota, Measure.add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hfirstfinite.1, hsecondfinite.1⟩
  have hsmall : ∀ n, n < 2 → P.laws n = 0 := by
    intro n hn
    interval_cases n
    · exact P.feasible.1
    · exact P.feasible.2.1
  have hroot (n : ℕ) : ∀ᵐ v ∂P.laws n, ∃ j : Fin n, v j ∈ E := by
    simpa only [E, I, Pset, Set.mem_union, Set.mem_ofPred_eq] using
      P.ae_has_combined_root hW hd hgap hpeak hhigh hprivate hA hell hmargin n
  have hcost := twice_cost_le_rootLeaves_add_two P.laws E hE hsmall hroot
  rw [P.cost] at hcost
  have hstock := P.two_mass_le_saturated_stock_local hW hd hgap hell.2 hsat
  have hquotaReal : (PhysicalPrimal.rootLeaves P.laws E).real univ =
      A * μ.real Eᶜ + b * μ.real (S.rootNeighborhood p) := by
    rw [hquota, measureReal_add_apply hfirstfinite.1.ne hsecondfinite.1.ne]
    simp only [measureReal_def, Measure.smul_apply, Measure.restrict_apply_univ,
      smul_eq_mul, ENNReal.toReal_mul, A, b]
  have hEreal : μ.real Eᶜ = 1 - A - b := by
    rw [measureReal_compl hE, probReal_univ, measureReal_union hdis hP]
    dsimp only [A, b]
    ring
  obtain ⟨_, _, _, hhinge, hdegree, _⟩ :=
    S.private_saturated_bill_geometry i p q P.distinct_roots hW hd hgap hell.2
      hsat hhigh hprivate
  have hN : μ.real (S.rootNeighborhood p) = 1 - A - b - k := by
    rw [← S.wholeRowDegree_eq_neighborhood_mass p]
    exact hdegree
  have hQsub : Q ⊆ (S.rootNeighborhood q)ᶜ := by
    intro x hx
    exact Set.disjoint_left.mp (S.rootNeighborhood_disjoint q) hx
  have hQmass : μ.real Q ≤ 1 - wholeRowDegree q.val := by
    rw [S.wholeRowDegree_eq_neighborhood_mass q]
    have h := measureReal_mono (μ := μ) hQsub
    rwa [measureReal_compl (S.measurableSet_rootNeighborhood q), probReal_univ] at h
  have hRN : μ.real Q ≤ 1 - 2 * A - b := by linarith only [hQmass, hhinge]
  have hbound := mul_le_mul_of_nonneg_left hRN (show 0 ≤ b from measureReal_nonneg)
  rw [hquotaReal, hEreal, hN] at hcost
  change (P.laws 2).real univ ≤ b * μ.real Q at hstock
  change 2 * c ≤ A - A ^ 2 + 2 * b - 4 * A * b - 2 * b ^ 2 - b * k
  nlinarith only [hcost, hstock, hbound]
end PrivatePhysicalPrimal
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCornerPrivateExclusion
section
noncomputable section
open MeasureTheory Set Filter
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m : ℝ}
private theorem corner_private_peak_gt_third_high
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c i)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) :
    1 / 3 < μ.real {x | S.ρ x = i.val} ∧
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = i.val}, x ∈ S.H) := by
  obtain ⟨hΔ, j, hA, hj, _, _⟩ :=
    S.exists_sharp_corner_peak hW hd hgap he heq hglobal
  have hji : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
  subst j
  change 1 / 3 < μ.real {x | S.ρ x = i.val} at hA
  obtain ⟨hΔ, j, _, hside, hj, _, _, _⟩ :=
    S.exists_original_atomic_square_reserve hW hd hgap
  have hji : j = i := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
  subst j
  refine ⟨hA, ?_⟩
  rcases hside with hH | hN
  · exact hH
  · let I := {x | S.ρ x = i.val}
    let P := {x | S.ρ x = p.val}
    have hI : MeasurableSet I := (S.hfibers i.val i.property).1
    have hP : MeasurableSet P := (S.hfibers p.val p.property).1
    have hprob : 0 < (μ.restrict I).prod (μ.restrict P) Set.univ := by
      rw [← Set.univ_prod_univ, Measure.prod_prod]
      have hi : 0 < μ I := (S.hfibers i.val i.property).2.1
      have hp : 0 < μ P := (S.hfibers p.val p.property).2.1
      simpa only [Measure.restrict_apply_univ, show (⊥ : ENNReal) = 0 from rfl] using
        (mul_ne_zero hi.ne' hp.ne').bot_lt
    have hneutral := S.neutral_atom_adjacency i hW hd hgap hN
    have hboth : ∀ᵐ z ∂(μ.restrict I).prod (μ.restrict P), False := by
      filter_upwards [ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
          hprivate,
        ae_mono (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
          hneutral,
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hI),
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hP)] with z hp hn hi hj
      have hzero := hp hi
      have hone := hn hi
      have hpi : S.ρ z.2 = p.val := hj
      have hneq : S.ρ z.2 ≠ i.val := by
        intro he
        exact hip (Subtype.ext (he.symm.trans hpi))
      simp only [hpi, or_true, ite_true] at hzero
      simp only [hneq, ite_false] at hone
      exact zero_ne_one (hzero.symm.trans hone)
    have hzero : (μ.restrict I).prod (μ.restrict P) Set.univ = 0 := by
      simpa only [ae_iff, not_false_eq_true, ofPred_true] using hboth
    exact False.elim ((ne_of_gt hprob) hzero)
private theorem reduced_corner_private_bill {A k E δ η Δ u v V0 K0 : ℝ}
    (hAk : k ≤ A) (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hu : 0 ≤ u)
    (hw : 0 < V0 + k) (hvw : v ≤ V0 + k)
    (hE : k < E)
    (hbill : E + δ * k + (A - k) * η + min δ η * u + 2 * K0 ≤ δ * v)
    (htangent : Δ * k ≤ η * v) :
    k + 2 * K0 + ((A - k) * k / (V0 + k)) * Δ < δ * V0 := by
  have hmin : 0 ≤ min δ η * u := mul_nonneg (le_min hδ hη) hu
  have hηv := mul_le_mul_of_nonneg_left hvw hη
  have hηw : Δ * k / (V0 + k) ≤ η :=
    (div_le_iff₀ hw).mpr (htangent.trans hηv)
  have hmul := mul_le_mul_of_nonneg_left hηw (sub_nonneg.mpr hAk)
  have hδv := mul_le_mul_of_nonneg_left hvw hδ
  have heq : (A - k) * (Δ * k / (V0 + k)) =
      ((A - k) * k / (V0 + k)) * Δ := by ring
  rw [heq] at hmul
  nlinarith only [hE, hbill, hmin, hmul, hδv]
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem no_corner_private_common_peak
    (S : SelectedHighLowStructure W m) (i p : S.I) (hip : i ≠ p)
    {d c : ℝ} (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hpeak : S.IsCommonForwardPeak d c i)
    (hprivate : ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = i.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = i.val ∨ S.ρ z.2 = p.val then 0 else 1) : False := by
  obtain ⟨hA, hhigh⟩ := S.corner_private_peak_gt_third_high i p hip hW hd hgap
    he heq hglobal hpeak hprivate
  have hs := hW.strict_gap_structure hd hgap
  obtain ⟨hell, _, _, _⟩ := hW.corner_contact_parameters hd hgap he heq hglobal
  have hellI : -m ∈ Ioo (1 / 2 : ℝ) 1 := by
    constructor <;> linarith [hell.1, hell.2]
  have hbox := (Benchmark.crossing_contact_location he heq).1
  let I := {x | S.ρ x = i.val}
  let Pset := {x | S.ρ x = p.val}
  let K := (I ∪ Pset)ᶜ \ S.rootNeighborhood p
  let A := μ.real I
  let b := μ.real Pset
  let k := μ.real K
  let h := 1 - 2 * d
  let δ := 1 + m
  let γ := 2 * c - (1 - δ) * h
  let ν := γ + 1 - δ
  let E := ∫ z in K, (i.val : Ω → ℝ) z ∂μ
  have hγeq : γ = 2 * (c - m * d) + m := by
    dsimp [γ, δ, h]
    ring
  have hνeq : ν = 2 * (c - m * d) := by
    dsimp [ν, γ, δ, h]
    ring
  have hh : h ∈ Icc (23 / 100 : ℝ) (467 / 2000) := by
    dsimp [h]
    constructor <;> linarith [hbox.1, hbox.2]
  have hδ : δ ∈ Icc (2 / 11 : ℝ) (226 / 589) := by
    dsimp [δ]
    constructor <;> linarith [hell.1, hell.2]
  have hcurve : benchmark d = Benchmark.mixedCurve (h / 2) := by
    have heps : h / 2 = 1 / 2 - d := by
      dsimp [h]
      ring
    rw [heps]
    simp only [Erdos1017.benchmark, not_le.mpr hd.1, ite_false, hd.2, ite_true, heq, max_self]
  have hcostlower : Benchmark.mixedTangent (117 / 100) (h / 2) < c := by
    apply lt_of_le_of_lt (Benchmark.mixedTangent_le_mixedCurve (by norm_num) ?_) _
    · have heps : h / 2 = 1 / 2 - d := by
        dsimp [h]
        ring
      rw [heps]
      exact ⟨by linarith [he.1, Benchmark.epsilonStar_lt_tenth,
        Benchmark.tenth_lt_epsilonC], he.2⟩
    · rwa [← hcurve]
  have hb : 0 ≤ b := measureReal_nonneg
  have hbpos : 0 < b := ENNReal.toReal_pos (S.hfibers p.val p.property).2.1.ne'
    (measure_ne_top μ Pset)
  have hk : 0 < μ K := S.private_hole_measure_pos i p hip hW hd hgap hprivate
  have hkreal : 0 < k := ENNReal.toReal_pos hk.ne' (measure_ne_top μ K)
  let J := IndependentAtomCopy.missingBody (PhysicalRepresentative.adjacency W m) (I ∪ Pset)
  have hinventory : h = (A + b) ^ 2 +
      (∫ z : Ω × Ω, (J z.1 z.2) ^ 2 ∂μ.prod μ) + 2 * b * k :=
    S.private_body_missing_inventory i p hip hW hd hgap hprivate
  have hbody : (A + b) ^ 2 ≤ h := by
    have he : 0 ≤ ∫ z : Ω × Ω, (J z.1 z.2) ^ 2 ∂μ.prod μ :=
      integral_nonneg (fun _ => sq_nonneg _)
    have hbk := mul_nonneg hb hkreal.le
    nlinarith only [hinventory, he, hbk]
  have htrace (hbg : b ≤ γ) :
      2 * (A + b) ^ 2 + (A + γ - b) ^ 2 + 4 * b * k ≤ 2 * h := by
    have ht := S.private_body_strong_trace i p hip hW hd hgap hprivate
      (by
        change b ≤ _
        rwa [← hγeq])
    change 2 * (A + b) ^ 2 + (A + (2 * (c - m * d) + m) - b) ^ 2 +
      4 * b * k ≤ 2 * h at ht
    rwa [← hγeq] at ht
  have hmargin : 2 * (1 + m) * A < 3 * (2 * (c - m * d) + m) := by
    rw [← hγeq]
    exact CornerPrivateScalar.triangle_margin hh hδ hA hb hkreal.le hcostlower hbody htrace
  obtain ⟨P⟩ := S.exists_private_physical_primal i p hip hW hd hgap hprivate
  have hE : k < E := P.private_hole_exposure_gt_mass hW hd hgap hpeak hhigh
    hprivate hA hellI hmargin
  have hnA : 1 - 2 * d < A := by
    dsimp [h] at hh
    linarith only [hh.2, hA]
  have hcov : (A + b + k - h) ^ 2 < 2 * ν * k * (A + k) := by
    have hc := S.private_covariance_of_private_hole i p hip hW hd hgap hhigh
      hprivate hnA hk hE
    change (A + b + k - h) ^ 2 < 2 * (2 * (c - m * d)) * k * (A + k) at hc
    rwa [← hνeq] at hc
  by_cases hsat : ∃ q : S.I, S.IsSaturatedAtomPair p q
  · obtain ⟨q, hpq⟩ := hsat
    let η := 1 - m - S.headPairing i q
    let Δ := 1 - m - 2 * ν
    let v := 4 * d - wholeRowDegree p.val - wholeRowDegree q.val
    let U := (Pset ∪ S.rootNeighborhood p)ᶜ \ S.rootNeighborhood q
    have hΔν : Δ = 1 - m - 2 * (2 * (c - m * d)) := by
      dsimp [Δ]
      rw [hνeq]
    have hgeom : 0 < η ∧ 0 < Δ ∧ 0 < v ∧
        2 * A + b ≤ wholeRowDegree q.val ∧
        wholeRowDegree p.val = 1 - A - b - k ∧
        ν ≤ (1 - m) * wholeRowDegree p.val := by
      rw [hΔν, hνeq]
      exact S.private_saturated_bill_geometry i p q hip hW hd hgap hellI.2 hpq hhigh hprivate
    obtain ⟨hη, hΔ, hv, hgQ, hgP, hrow⟩ := hgeom
    have hgp : 1 / 3 < wholeRowDegree p.val := by
      have hνpos : -m < ν := by
        rw [hνeq]
        linarith only [hs.gamma_pos]
      have hm : 0 ≤ 1 - m := by linarith only [hellI.1]
      by_contra hnot
      have hbound := mul_le_mul_of_nonneg_left (le_of_not_gt hnot) hm
      have hthird : (1 - m) * (1 / 3 : ℝ) < -m := by linarith only [hellI.1]
      linarith only [hrow, hνpos, hbound, hthird]
    have hAk : k < A := by linarith only [hgp, hgP, hA, hb]
    have hvbound : v ≤ 1 - 2 * h - A + k ∧ 0 < 1 - 2 * h - A + k := by
      have hupper : v ≤ 1 - 2 * h - A + k := by
        dsimp [v, h]
        linarith only [hgP, hgQ]
      exact ⟨hupper, hv.trans_le hupper⟩
    have hbill : E + δ * k + (A - k) * η +
        min δ η * μ.real U + 2 * (2 * c - h) ≤ δ * v :=
      S.private_saturated_whole_hole_bill i p q hip hW hd hgap hellI.2 hpq hhigh hprivate
    have htangent : Δ * k ≤ η * v := by
      rw [hΔν]
      exact S.private_saturated_tangent_le i p q hip hW hd hgap hellI.2 hpq hprivate hk
    have hred : k + 2 * (2 * c - h) +
        ((A - k) * k / (1 - 2 * h - A + k)) * Δ < δ * (1 - 2 * h - A) :=
      reduced_corner_private_bill hAk.le (by dsimp [δ]; linarith [hellI.2]) hη.le
        measureReal_nonneg hvbound.2 hvbound.1 hE hbill htangent
    have hΔeq : δ - 2 * γ = Δ := by
      dsimp [δ, γ, Δ, ν, h]
      ring
    have hcost : 2 * c ≤ A - A ^ 2 + 2 * b - 4 * A * b - 2 * b ^ 2 - b * k :=
      P.saturated_objective_le_private_quota hW hd hgap hpeak hhigh hprivate hA
        hellI hmargin hpq
    exact CornerPrivateScalar.saturated_false hh hδ hA hbpos hkreal hAk hcostlower hbody
      htrace (by rwa [hΔeq]) hvbound.2 hcost (by rwa [hΔeq]) hcov
  · have hunsat : ∀ q : S.I, p ≠ q → ¬S.IsSaturatedAtomPair p q := by
      intro q _ hpq
      exact hsat ⟨q, hpq⟩
    have hdemand : 2 * c ≤ (A + b) * (1 - A - b) - b * k :=
      P.objective_le_half_private_quota hW hd hgap hpeak hhigh hprivate hA hellI hmargin hunsat
    by_cases hbg : b ≤ γ
    · exact CornerPrivateScalar.unsaturated_small_b_false hh hδ hA hb hkreal.le hcostlower
        hbody hbg (htrace hbg) hdemand
    · exact CornerPrivateScalar.unsaturated_large_b_false hh hδ hA (lt_of_not_ge hbg)
        hkreal hcostlower hbody hdemand hcov
end Erdos1017.CappedModel.SelectedHighLowStructure
end
end
-- SelectedCornerPositiveSource
section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
private theorem singleton_objective_le_height_sq
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r : S.I) (hr : R.plateau = {r}) :
    c ≤ R.height ^ 2 := by
  let C := S.reverseCompulsorySource {r}
  have hA : 0 ≤ ∫ p in C ×ˢ C, adjacencyKernel W p.1 p.2 ∂μ.prod μ := by
    apply integral_nonneg_of_ae
    exact ae_restrict_of_ae (Filter.Eventually.of_forall (fun p => (adjacency_moment_mem W p).1))
  have hM : 0 ≤ ∫ p in C ×ˢ C, shiftedKernel W m p.1 p.2 ∂μ.prod μ := by
    apply integral_nonneg_of_ae
    exact ae_restrict_of_ae (hW.moment_mem.mono (fun _ hp => hp.1))
  have hm := (hW.strict_gap_structure hd hgap).multiplier_neg
  have hcredit := R.singleton_source_credit hW hd hgap r hr
  rw [← R.singleton_height_eq_mass_add_source r hr] at hcredit
  nlinarith [mul_nonneg (show 0 ≤ -m by linarith) hA]
private theorem singleton_height_gt_third
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (r : S.I) (hr : R.plateau = {r}) : 1 / 3 < R.height := by
  have hbox := (Benchmark.crossing_contact_location he heq).1
  have hfloor := Benchmark.crossing_box_value_lower hbox
  have hvalue : benchmark d = Benchmark.mixedCurve (1 / 2 - d) := by
    simp only [Erdos1017.benchmark, not_le.mpr hd.1, ite_false, hd.2, ite_true,
      heq, max_self]
  have hc : (1 / 9 : ℝ) < c := by rw [← hvalue] at hfloor; linarith
  have hle := R.singleton_objective_le_height_sq hW hd hgap r hr
  have hnonneg : 0 ≤ R.height := by
    rw [R.singleton_height_eq_mass_add_source r hr]
    exact add_nonneg (measureReal_nonneg) (measureReal_nonneg)
  nlinarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem singleton_peak_ne_head
    (hW : FullStationaryClass d c W m) (r : S.I) (hr : R.plateau = {r})
    (hsource : 0 < μ (S.reverseCompulsorySource R.plateau))
    (k : S.I) (hpeak : S.IsCommonForwardPeak d c k) : k ≠ r := by
  intro heq
  subst k
  have hmass := R.common_peak_head_mass r (by rw [hr]; simp) hW hpeak
  have hheight := R.singleton_height_eq_mass_add_source r hr
  rw [← hmass] at hheight
  have hs : 0 < μ.real (S.reverseCompulsorySource {r}) := by
    rw [hr] at hsource
    exact ENNReal.toReal_pos hsource.ne' (measure_ne_top μ _)
  linarith
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ] in
private theorem singleton_whole_row_le (r : S.I) (hm : m ≤ 1) :
    ∀ᵐ x ∂μ, r.val x ≤ 1 - m := by
  let Ir : Set Ω := {x | S.ρ x = r.val}
  have hpair : ∀ᵐ p ∂μ.prod μ, p.1 ∈ Ir → r.val p.2 ≤ 1 - m := by
    filter_upwards [S.ae_kernel_eq_fiber_row r.val r.property] with p hp hIr
    exact (hp hIr) ▸ shiftedKernel_le_one_sub hm p
  obtain ⟨x, hx, hsection⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (S.hfibers r.val r.property).2.1.ne'
    (ae_restrict_of_ae (Measure.ae_ae_of_ae_prod hpair))
  exact hsection.mono (fun _ hy => hy hx)
private theorem singleton_stationary_row_le_neighborhood
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (r : S.I) :
    2 * (c - m * d) ≤ (1 - m) * μ.real (S.rootNeighborhood r) := by
  let N := S.rootNeighborhood r
  have hN := S.measurableSet_rootNeighborhood r
  have hf : Integrable (r.val : Ω → ℝ) μ := (Lp.memLp r.val).integrable (by norm_num)
  have hoff : (r.val : Ω → ℝ) =ᵐ[μ.restrict Nᶜ] fun _ => 0 := by
    filter_upwards [ae_restrict_mem hN.compl, ae_restrict_of_ae (S.ae_rootNeighborhood_iff r),
      ae_restrict_of_ae (S.ae_whole_row_nonneg r hW)] with x hx hiff hnonneg
    exact le_antisymm (le_of_not_gt (fun h => hx (hiff.mpr h))) hnonneg
  have hoffint : (∫ x in Nᶜ, (r.val : Ω → ℝ) x ∂μ) = 0 := integral_eq_zero_of_ae hoff
  have hNint : (∫ x in N, (r.val : Ω → ℝ) x ∂μ) = 2 * (c - m * d) := by
    have hpart := integral_add_compl hN hf
    rw [hoffint, add_zero, S.row_integral_of_stationary r hW] at hpart
    exact hpart
  have hm : m ≤ 1 := le_of_lt (lt_trans
    (hW.strict_gap_structure hd hgap).multiplier_neg (by norm_num))
  have hbound : (∫ x in N, (r.val : Ω → ℝ) x ∂μ) ≤
      (∫ x in N, (1 - m : ℝ) ∂μ) :=
    integral_mono_ae hf.integrableOn (integrable_const (1 - m)).integrableOn
      (ae_restrict_of_ae (singleton_whole_row_le (S := S) r hm))
  rw [hNint, setIntegral_const, smul_eq_mul] at hbound
  simpa only [N, mul_comm] using hbound
private theorem singleton_neighborhood_mass_gt_third
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) (r : S.I) :
    1 / 3 < μ.real (S.rootNeighborhood r) := by
  obtain ⟨hell, _, _, _⟩ := hW.corner_contact_parameters hd hgap he heq hglobal
  have hgamma := (hW.strict_gap_structure hd hgap).gamma_pos
  have hrow := singleton_stationary_row_le_neighborhood (S := S) hW hd hgap r
  have hn : 0 ≤ μ.real (S.rootNeighborhood r) := measureReal_nonneg
  by_contra h
  have hnle : μ.real (S.rootNeighborhood r) ≤ 1 / 3 := le_of_not_gt h
  have hprod := mul_nonneg (show 0 ≤ 1 - m by linarith [hell.1])
    (show 0 ≤ 1 / 3 - μ.real (S.rootNeighborhood r) by linarith)
  nlinarith [hell.1]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem singleton_mass_partition
    (r : S.I) (hr : R.plateau = {r}) :
    μ.real (({x | S.ρ x = r.val} ∪ S.reverseCompulsorySource {r}) ∪
      S.rootNeighborhood r) = R.height + μ.real (S.rootNeighborhood r) := by
  let I : Set Ω := {x | S.ρ x = r.val}
  let C : Set Ω := S.reverseCompulsorySource {r}
  let N := S.rootNeighborhood r
  have hI : MeasurableSet I := (S.hfibers r.val r.property).1
  have hC : MeasurableSet C := R.singleton_measurableSet_source r hr
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood r
  have hIC : Disjoint I C := S.disjoint_singleton_fiber_source r
  have hIN : Disjoint I N := S.rootNeighborhood_disjoint r
  have hCN : Disjoint C N := by
    apply disjoint_left.mpr
    intro x hx hy
    exact (not_le_of_gt hy.2) (S.mem_singleton_compulsorySource_missing r hx).2
  have hUC : Disjoint (I ∪ C) N := disjoint_union_left.mpr ⟨hIN, hCN⟩
  rw [measureReal_union hUC hN, measureReal_union hIC hC,
    R.singleton_height_eq_mass_add_source r hr]
omit [StandardBorelSpace Ω] [MeasurableEq Ω] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)] in
private theorem singleton_height_add_neighborhood_le_one
    (r : S.I) (hr : R.plateau = {r}) :
    R.height + μ.real (S.rootNeighborhood r) ≤ 1 := by
  rw [← R.singleton_mass_partition r hr]
  exact measureReal_le_one
private theorem singleton_outside_mass_lt_third
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W)) (r : S.I) (hr : R.plateau = {r}) :
    μ.real ((({x | S.ρ x = r.val} ∪ S.reverseCompulsorySource {r}) ∪
      S.rootNeighborhood r)ᶜ) < 1 / 3 := by
  have hm := R.singleton_mass_partition r hr
  have ht := R.singleton_height_gt_third hW hd hgap he heq r hr
  have hn := singleton_neighborhood_mass_gt_third (S := S) hW hd hgap he heq hglobal r
  rw [measureReal_compl ((S.hfibers r.val r.property).1.union
    (R.singleton_measurableSet_source r hr) |>.union (S.measurableSet_rootNeighborhood r)),
    probReal_univ, hm]
  linarith
private theorem singleton_peak_source_or_neighborhood
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (r k : S.I) (hr : R.plateau = {r}) (hkr : k ≠ r)
    (hA : 1 / 3 < μ.real {x | S.ρ x = k.val}) :
    (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
      x ∈ S.reverseCompulsorySource {r}) ∨
      (∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.rootNeighborhood r) := by
  by_cases hC : S.fiberCompulsoryPredicate k {r}
  · left
    exact (S.ae_compulsorySource_iff_fiberPredicate k {r} hW).mono
      (fun _ hx => hx.mpr hC)
  have hnotC : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
      x ∉ S.reverseCompulsorySource {r} :=
    (S.ae_compulsorySource_iff_fiberPredicate k {r} hW).mono
      (fun _ hx h => hC (hx.mp h))
  rcases S.ae_fiber_missing_or_not k r hW with hmissing | hjoined
  · have hK : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
        x ∈ ((({y | S.ρ y = r.val} ∪ S.reverseCompulsorySource {r}) ∪
          S.rootNeighborhood r)ᶜ) := by
      filter_upwards [hmissing, hnotC, ae_restrict_mem (S.hfibers k.val k.property).1]
        with x hm hc hk
      have hxr : S.ρ x ≠ r.val := fun heq => hkr (Subtype.ext (hk.symm.trans heq))
      have hnotN : x ∉ S.rootNeighborhood r := fun hN => not_le_of_gt hN.2 hm.2
      exact fun h => h.elim (fun h => h.elim (fun h => hxr h) hc) hnotN
    have hle : μ.real {x | S.ρ x = k.val} ≤
        μ.real ((({y | S.ρ y = r.val} ∪ S.reverseCompulsorySource {r}) ∪
          S.rootNeighborhood r)ᶜ) :=
      ENNReal.toReal_mono (measure_ne_top μ _)
        (measure_mono_ae ((ae_restrict_iff' (S.hfibers k.val k.property).1).mp hK))
    have hsmall := R.singleton_outside_mass_lt_third hW hd hgap he heq hglobal r hr
    exact False.elim (not_le_of_gt hA (hle.trans_lt hsmall).le)
  · right
    filter_upwards [hjoined, ae_restrict_mem (S.hfibers k.val k.property).1] with x hx hk
    have hxr : S.ρ x ≠ r.val := fun heq => hkr (Subtype.ext (hk.symm.trans heq))
    exact ⟨hxr, lt_of_not_ge (fun h => hx ⟨hxr, h⟩)⟩
private theorem singleton_joined_unsaturated_mass
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c) (k r : S.I) (hkr : k ≠ r)
    (hjoined : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.rootNeighborhood r)
    (hnot : ¬S.IsSaturatedAtomPair k r) :
    2 * μ.real {x | S.ρ x = k.val} ≤ μ.real (S.rootNeighborhood r) := by
  let I : Set Ω := {x | S.ρ x = k.val}
  let P : Set Ω := {x | S.ρ x = r.val}
  let N := S.rootNeighborhood r
  let Z := N \ I
  have hI : MeasurableSet I := (S.hfibers k.val k.property).1
  have hN : MeasurableSet N := S.measurableSet_rootNeighborhood r
  have hZ : MeasurableSet Z := hN.diff hI
  have hblock : ∀ᵐ p ∂μ.prod μ, S.ρ p.1 = k.val → S.ρ p.2 = r.val →
      adjacencyKernel W p.1 p.2 = if true = true then 1 else 0 := by
    have hjoined' := (ae_restrict_iff' hI).mp hjoined
    filter_upwards [(Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae
      (S.ae_original_root_adjacency r hW hd hgap),
      Measure.quasiMeasurePreserving_fst.ae hjoined', adjacencyKernel_symm W]
      with p hr hj hs hk _
    have h := hr (show S.ρ p.2 = r.val from ‹S.ρ p.2 = r.val›)
    change adjacencyKernel W p.2 p.1 = if p.1 ∈ N then 1 else 0 at h
    rw [ite_eq_left (hj hk)] at h
    exact hs.trans h
  have hmem : ∀ᵐ x ∂μ.restrict P, x ∈ S.rootNeighborhood k := by
    have h := S.ae_rootNeighborhood_on_constant_block k r hW hd hgap true hblock
    filter_upwards [ae_restrict_of_ae h, ae_restrict_mem (S.hfibers r.val r.property).1]
      with x hx hρ
    exact (hx hρ).mpr rfl
  have hslack := S.ae_rootChargeRow_lt_one_of_not_saturated k r hkr hW hd hgap hnot
  have hcover : ∀ᵐ p ∂μ.prod μ, p.1 ∈ P → p.2 ∈ S.rootNeighborhood k →
      p.2 ∉ Z → adjacencyKernel W p.1 p.2 = 0 := by
    filter_upwards [S.ae_original_root_adjacency r hW hd hgap] with p hp hP hNk hnotZ
    by_cases hAdj : adjacencyKernel W p.1 p.2 = 0
    · exact hAdj
    have hNr : p.2 ∈ N := by
      have he := hp hP
      by_cases hz : p.2 ∈ N
      · exact hz
      · change adjacencyKernel W p.1 p.2 = if p.2 ∈ N then 1 else 0 at he
        rw [ite_eq_right hz] at he
        exact False.elim (hAdj he)
    have hI' : p.2 ∈ I := by
      by_contra h
      exact hnotZ ⟨hNr, h⟩
    exact False.elim (hNk.1 hI')
  have hcap := S.root_mass_le_cover_of_unsaturated_head k hW hd hgap
    P Z (S.hfibers r.val r.property).1 (S.hfibers r.val r.property).2.1 hZ
    hmem hslack hcover
  have hsub := (ae_restrict_iff' hI).mp hjoined
  have hinter : μ.real (N ∩ I) = μ.real I := by
    apply measureReal_congr
    filter_upwards [hsub] with x hx
    exact ⟨And.right, fun hi => ⟨hx hi, hi⟩⟩
  have hsplit := measureReal_sdiff_add_inter (μ := μ) (s := N) hI
  rw [hinter] at hsplit
  change μ.real Z + μ.real I = μ.real N at hsplit
  linarith
private theorem singleton_source_fiber_private_row (k p : S.I)
    (hW : FullStationaryClass d c W m)
    (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hgap : benchmark d < c)
    (hp : R.plateau = {p})
    (hsource : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val},
      x ∈ S.reverseCompulsorySource {p}) :
    ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = k.val →
      adjacencyKernel W z.1 z.2 =
        if S.ρ z.2 = k.val ∨ S.ρ z.2 = p.val then 0 else 1 := by
  have hsrc := (ae_restrict_iff' (S.hfibers k.val k.property).1).mp hsource
  have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hsrc,
    singleton_zero_II (S := S) k,
    hswap.ae (singleton_zero_IC (S := S) p hW hd hgap),
    adjacencyKernel_symm W, hW.moment_mem, hW.complementary, S.hcoverage, S.hrelation,
    hswap.ae (R.ae_reverse_pair_to_singleton_source p hW hp),
    actualZeroRelation_symm W m S.ρ] with z hC hself hhead hsym hm hc hcover hrel hraw hZsym hk
  have hxC := hC hk
  by_cases hy : S.ρ z.2 = k.val ∨ S.ρ z.2 = p.val
  · rw [ite_eq_left hy]
    rcases hy with hy | hy
    · exact hself hk hy
    · exact hsym.trans (hhead hy hxC)
  · rw [ite_eq_right hy]
    have hpos : 0 < shiftedKernel W m z.1 z.2 := by
      apply lt_of_le_of_ne hm.1
      intro he
      rcases hcover he.symm with ⟨q, _, hxq, hyq⟩ | hZ
      · exact hy (Or.inl (hyq.trans (hxq.symm.trans hk)))
      · rcases hrel hZ with h | h
        · have hR : (z.2, z.1) ∈ S.reverseAssignmentRelation := ⟨hZsym.mp hZ, h.2.2⟩
          exact hy (Or.inr (hraw hxC hR))
        · exact disjoint_left.mp S.hpartition.2.2.2.2.1 hxC.1 h.2.1
    have hz := (mul_eq_zero.mp hc).resolve_right (ne_of_gt hpos)
    change 1 - adjacencyKernel W z.1 z.2 = 0 at hz
    linarith only [hz]
private theorem exists_corner_one_center_peak_geometry
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hcard : R.plateau.card = 1)
    (hsource : 0 < μ (S.reverseCompulsorySource R.plateau))
    (k : S.I) (hpeak : S.IsCommonForwardPeak d c k) :
    ∃ p : S.I, R.plateau = {p} ∧ k ≠ p ∧
      ((∀ᵐ z ∂μ.prod μ, S.ρ z.1 = k.val →
          adjacencyKernel W z.1 z.2 =
            if S.ρ z.2 = k.val ∨ S.ρ z.2 = p.val then 0 else 1) ∨
        (S.IsSaturatedAtomPair k p ∧
          ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = k.val →
            adjacencyKernel W z.1 z.2 = if S.ρ z.2 = k.val then 0 else 1)) := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
  obtain ⟨hΔ, i, hA, hi, _, _⟩ :=
    S.exists_sharp_corner_peak hW hd hgap he heq hglobal
  have heq : i = k := (hi S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
  subst i
  change 1 / 3 < μ.real {x | S.ρ x = k.val} at hA
  have hkr := R.singleton_peak_ne_head hW p hp hsource k hpeak
  have hloc := R.singleton_peak_source_or_neighborhood hW hd hgap he heq hglobal
    p k hp hkr (by linarith : 1 / 3 < μ.real {x | S.ρ x = k.val})
  refine ⟨p, hp, hkr, ?_⟩
  rcases hloc with hsrc | hjoin
  · exact Or.inl (R.singleton_source_fiber_private_row k p hW hd hgap hp hsrc)
  · right
    have hpair : S.IsSaturatedAtomPair k p := by
      by_contra hnot
      have hmass := singleton_joined_unsaturated_mass (S := S) hW hd hgap k p hkr hjoin hnot
      have ht := R.singleton_height_gt_third hW hd hgap he heq p hp
      have hpartition := R.singleton_height_add_neighborhood_le_one p hp
      linarith
    obtain ⟨hΔ', j, _, hside, hj, _, _, _⟩ :=
      S.exists_original_atomic_square_reserve hW hd hgap
    have heq' : j = k := (hj S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
      (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ'
    subst j
    have hell : -m < 1 := by
      linarith [(hW.corner_contact_parameters hd hgap he heq hglobal).1.2]
    have hN : ∀ᵐ x ∂μ.restrict {x | S.ρ x = k.val}, x ∈ S.N := by
      rcases hside with hH | hN
      · have hz := hpair.high_head_null hW hd hgap hell
        have hraw := (ae_restrict_iff' (S.hfibers k.val k.property).1).mp hH
        have heq : μ ({x | S.ρ x = k.val} ∩ S.H) = μ {x | S.ρ x = k.val} := by
          apply measure_congr
          filter_upwards [hraw] with x hx
          exact ⟨fun h => h.1, fun h => ⟨h, hx h⟩⟩
        rw [heq] at hz
        exact False.elim ((S.hfibers k.val k.property).2.1.ne' hz)
      · exact hN
    exact ⟨hpair, S.neutral_atom_adjacency k hW hd hgap hN⟩
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem exists_corner_one_center_saturated_universal
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hcard : R.plateau.card = 1)
    (hsource : 0 < μ (S.reverseCompulsorySource R.plateau))
    (k : S.I) (hpeak : S.IsCommonForwardPeak d c k) :
    ∃ p : S.I, R.plateau = {p} ∧ k ≠ p ∧ S.IsSaturatedAtomPair k p ∧
      ∀ᵐ z ∂μ.prod μ, S.ρ z.1 = k.val →
        adjacencyKernel W z.1 z.2 = if S.ρ z.2 = k.val then 0 else 1 := by
  obtain ⟨p, hp, hkp, hcases⟩ := R.exists_corner_one_center_peak_geometry
    hW hd hgap he heq hglobal hcard hsource k hpeak
  rcases hcases with hprivate | ⟨hpair, huniv⟩
  · exact False.elim (S.no_corner_private_common_peak k p hkp hW hd hgap he heq
      hglobal hpeak hprivate)
  · exact ⟨p, hp, hkp, hpair, huniv⟩
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- SelectedCornerTwoCenter
section
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
variable {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableEq Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] [NullSingletonClass μ]
  [TopologicalSpace.SeparableSpace (Lp ℝ 2 μ)]
  {W : Model Ω μ} {m d c : ℝ} {S : SelectedHighLowStructure W m}
  (R : S.ReverseRecovery)
private theorem corner_common_peak_mem_plateau
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hcard : R.plateau.card = 2) (k : S.I) (hpeak : S.IsCommonForwardPeak d c k) :
    k ∈ R.plateau := by
  obtain ⟨hΔ, i, hA, hi, _, _⟩ :=
    S.exists_sharp_corner_peak hW hd hgap he heq hglobal
  have heq : i = k := (hi S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2.unique
    (hpeak S.forwardFlow S.forwardFlow_isFullForwardFlow).2.2 hΔ
  subst i
  obtain ⟨hell, _, _, hgamma⟩ :=
    hW.corner_contact_parameters hd hgap he heq hglobal
  obtain ⟨r, u, hru, hp⟩ := Finset.card_eq_two.mp hcard
  have hintercept : (1 + m) / 4 < 2 * (c - m * d) + m := by linarith [hell.1]
  have ht := (R.two_center_parameters hW hd hgap hcard hintercept).2.2.1
  change 1 / 3 < μ.real {x | S.ρ x = k.val} at hA
  have hlarge : 1 - 2 * R.height < μ.real {x | S.ρ x = k.val} := by linarith
  rcases R.original_atom_twoCenter_location k r u hru hW hp hlarge with
    hr | hu | hprivateFirst | hprivateSecond | hshared
  · obtain ⟨x, hx, hrx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers k.val k.property).2.1.ne' hr
    have hkr : k = r := Subtype.ext (hx.symm.trans hrx)
    rw [hkr, hp]
    simp
  · obtain ⟨x, hx, hux⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (S.hfibers k.val k.property).2.1.ne' hu
    have hku : k = u := Subtype.ext (hx.symm.trans hux)
    rw [hku, hp]
    simp
  · have hb := R.private_atom_mass_lt_third k r u hru hW hd hgap hp hintercept hprivateFirst
    linarith
  · have hp' : R.plateau = {u, r} := by simpa only [Finset.pair_comm] using hp
    have hb := R.private_atom_mass_lt_third k u r hru.symm hW hd hgap hp'
      hintercept hprivateSecond
    linarith
  · have hb := R.twoCenter_shared_mass_lt r u hru hW hd hgap hp hintercept (by linarith [hell.1])
    have hsub := (ae_restrict_iff' (S.hfibers k.val k.property).1).mp hshared
    have hm : S.originalAtomMass k ≤ μ.real (S.twoCenterShared r u) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hsub)
    change μ.real {x | S.ρ x = k.val} ≤ μ.real (S.twoCenterShared r u) at hm
    linarith
private theorem not_corner_head_trace {A ell gamma h : ℝ}
    (hA : 0 ≤ A) (hell : ell ∈ Icc (363 / 589 : ℝ) (9 / 11))
    (hgamma : 2 * (138261458236451 / 1116960975000000 : ℝ) -
      ell * (23243417 / 10 ^ 8) < gamma)
    (hh : h < (23243417 / 10 ^ 8 : ℝ))
    (hbudget : gamma ≤ 2 * (1 - ell) * A ^ 2)
    (htrace : 3 * A ^ 2 + 2 * A * gamma + gamma ^ 2 ≤ 2 * h) : False := by
  have hdelta : 0 < 1 - ell := by linarith [hell.2]
  by_cases hhigh : (1 / 4 : ℝ) ≤ 1 - ell
  · have hsmall : (46 / 125 : ℝ) < A := by
      by_contra hn
      have hsq : A ^ 2 ≤ (46 / 125 : ℝ) ^ 2 := by
        nlinarith only [hA, le_of_not_gt hn]
      have hp := mul_nonneg hdelta.le (sub_nonneg.mpr hsq)
      have hq := mul_nonneg
        (show 0 ≤ 226 / 589 - (1 - ell) by linarith [hell.1])
        (show 0 ≤ 2 * (46 / 125 : ℝ) ^ 2 - 23243417 / 10 ^ 8 by norm_num)
      nlinarith only [hgamma, hbudget, hp, hq]
    have hg : (73 / 1000 : ℝ) < gamma := by linarith only [hgamma, hhigh]
    have hp := mul_pos (sub_pos.mpr hsmall) (sub_pos.mpr hg)
    nlinarith [sq_nonneg (A - 46 / 125), sq_nonneg (gamma - 73 / 1000)]
  · have hsmall : (191 / 500 : ℝ) < A := by
      by_contra hn
      have hsq : A ^ 2 ≤ (191 / 500 : ℝ) ^ 2 := by
        nlinarith only [hA, le_of_not_gt hn]
      have hp := mul_nonneg hdelta.le (sub_nonneg.mpr hsq)
      have hq := mul_nonneg
        (show 0 ≤ 1 / 4 - (1 - ell) by linarith only [hhigh])
        (show 0 ≤ 2 * (191 / 500 : ℝ) ^ 2 - 23243417 / 10 ^ 8 by norm_num)
      nlinarith only [hgamma, hbudget, hp, hq]
    have hg : (57 / 1000 : ℝ) < gamma := by linarith only [hgamma, hell.2]
    have hp := mul_pos (sub_pos.mpr hsmall) (sub_pos.mpr hg)
    nlinarith [sq_nonneg (A - 191 / 500), sq_nonneg (gamma - 57 / 1000)]
variable [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
theorem no_corner_two_center
    (hW : FullStationaryClass d c W m) (hd : d ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hgap : benchmark d < c)
    (he : 1 / 2 - d ∈ Icc Benchmark.epsilonC Benchmark.epsilonD)
    (heq : Benchmark.twoHeadCurve (1 / 2 - d) = Benchmark.mixedCurve (1 / 2 - d))
    (hglobal : ∀ (ν : Measure Ω) [IsProbabilityMeasure ν] (V : Model Ω ν),
      FullFeasible V → objective V - benchmark (density V) ≤
        objective W - benchmark (density W))
    (hcard : R.plateau.card = 2) : False := by
  obtain ⟨_, k, _, hpeak, _, _⟩ := S.exists_sharp_corner_peak hW hd hgap he heq hglobal
  change S.IsCommonForwardPeak d c k at hpeak
  have hk := R.corner_common_peak_mem_plateau hW hd hgap he heq hglobal hcard k hpeak
  let I := {x | S.ρ x = k.val}
  have hzero : PhysicalPrimal.bodyPositiveEnergy μ
      (Function.uncurry (chargeKernel W)) I ≠ 0 :=
    fun hz => S.no_corner_zero_body k hW hd hgap he heq hglobal hz
  have hpositive := lt_of_le_of_ne (bodyPositiveEnergy_nonnegative W I) (Ne.symm hzero)
  rw [hW.bodyPositiveEnergy_eq_physicalBody hd hgap I (S.hfibers k.val k.property).1]
    at hpositive
  have htrace := R.common_peak_head_positive_body_trace k hk hW hd hgap hpeak hpositive
  have hbudget := R.common_peak_head_square_budget k hk hW hd hgap hpeak hcard
  obtain ⟨hell, _, hh, hgamma⟩ := hW.corner_contact_parameters hd hgap he heq hglobal
  apply not_corner_head_trace (A := μ.real I) measureReal_nonneg hell hgamma hh ?_ htrace
  simpa only [sub_neg_eq_add] using hbudget
end Erdos1017.CappedModel.SelectedHighLowStructure.ReverseRecovery
end
end
-- EmptySatCornerMoments
section
noncomputable section
open MeasureTheory Set Filter
namespace Erdos1017.EmptySatCorner
theorem deficit_floor_tangent {L E a q : ℝ}
    (hLE : E ≤ L) (ha : 2 * a < L + E) (hq : 2 * q < L + E) :
    (L - q) / (L + E - 2 * q) +
      (L - E) / (L + E - 2 * q) ^ 2 * (a - q) ≤
        (L - a) / (L + E - 2 * a) := by
  have hdena : 0 < L + E - 2 * a := by linarith only [ha]
  have hdenq : 0 < L + E - 2 * q := by linarith only [hq]
  have hid : ((L - a) / (L + E - 2 * a) - (L - q) / (L + E - 2 * q) -
      (L - E) / (L + E - 2 * q) ^ 2 * (a - q)) *
        ((L + E - 2 * a) * (L + E - 2 * q) ^ 2) =
          2 * (L - E) * (a - q) ^ 2 := by
    field_simp [hdena.ne', hdenq.ne',
      show L + E - a * 2 ≠ 0 by nlinarith only [ha],
      show L + E - q * 2 ≠ 0 by nlinarith only [hq]]
    ring
  have hr : 0 ≤ 2 * (L - E) * (a - q) ^ 2 :=
    mul_nonneg (by linarith only [hLE]) (sq_nonneg (a - q))
  have hnonneg : 0 ≤ (L - a) / (L + E - 2 * a) - (L - q) / (L + E - 2 * q) -
      (L - E) / (L + E - 2 * q) ^ 2 * (a - q) := by
    apply (mul_nonneg_iff_of_pos_right (mul_pos hdena (sq_pos_of_pos hdenq))).mp
    rw [hid]
    exact hr
  linarith only [hnonneg]
theorem cubic_pos_between {a b c d E L M : ℝ}
    (ha : 0 ≤ a) (hEL : E ≤ L) (hLM : L ≤ M)
    (hslope : 0 ≤ -3 * a * E ^ 2 + 2 * b * E + c)
    (hleft : 0 < -a * E ^ 3 + b * E ^ 2 + c * E + d)
    (hright : 0 < -a * M ^ 3 + b * M ^ 2 + c * M + d) :
    0 < -a * L ^ 3 + b * L ^ 2 + c * L + d := by
  by_cases heq : L = E
  · simpa only [heq] using hleft
  by_cases hmeq : L = M
  · simpa only [hmeq] using hright
  have hEL' : 0 < L - E := sub_pos.mpr (lt_of_le_of_ne hEL (Ne.symm heq))
  have hLM' : 0 < M - L := sub_pos.mpr (lt_of_le_of_ne hLM hmeq)
  let SL := -a * (L ^ 2 + L * E + E ^ 2) + b * (L + E) + c
  let SR := -a * (M ^ 2 + M * L + L ^ 2) + b * (M + L) + c
  have hleftId : (-a * L ^ 3 + b * L ^ 2 + c * L + d) -
      (-a * E ^ 3 + b * E ^ 2 + c * E + d) = (L - E) * SL := by
    dsimp only [SL]
    ring
  have hrightId : (-a * M ^ 3 + b * M ^ 2 + c * M + d) -
      (-a * L ^ 3 + b * L ^ 2 + c * L + d) = (M - L) * SR := by
    dsimp only [SR]
    ring
  by_contra hn
  have hSL : SL < 0 := by
    have hp : (L - E) * SL < 0 := by linarith only [hn, hleft, hleftId]
    by_contra hnot
    have hnonneg := mul_nonneg hEL'.le (le_of_not_gt hnot)
    linarith only [hp, hnonneg]
  have hSR : 0 < SR := by
    have hp : 0 < (M - L) * SR := by linarith only [hn, hright, hrightId]
    exact (mul_pos_iff_of_pos_left hLM').mp hp
  have hchange : SL - (-3 * a * E ^ 2 + 2 * b * E + c) =
      (L - E) * (b - a * (L + 2 * E)) := by
    dsimp only [SL]
    ring
  have hcoef : b - a * (L + 2 * E) < 0 := by
    have hp : (L - E) * (b - a * (L + 2 * E)) < 0 := by
      linarith only [hSL, hslope, hchange]
    by_contra hnot
    have hnonneg := mul_nonneg hEL'.le (le_of_not_gt hnot)
    linarith only [hp, hnonneg]
  have hcoef' : b - a * (M + L + E) < 0 := by
    have hp := mul_nonneg ha (show 0 ≤ M - E by linarith only [hEL, hLM])
    nlinarith only [hcoef, hp]
  have hdiff : SR - SL = (M - E) * (b - a * (M + L + E)) := by
    dsimp only [SL, SR]
    ring
  have hp := mul_neg_of_pos_of_neg (show 0 < M - E by linarith only [hEL', hLM']) hcoef'
  linarith only [hSL, hSR, hp, hdiff]
theorem deficit_moment_bounds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (a d : Ω → ℝ) {L E delta : ℝ}
    (hj : 0 < μ.real univ) (ha : Integrable a μ) (hameas : Measurable a)
    (hd : Integrable d μ) (had : Integrable (fun x => a x * d x) μ)
    (ha0 : ∀ᵐ x ∂μ, 0 ≤ a x) (hcap : ∀ᵐ x ∂μ, 2 * a x < L + E)
    (hLE : E < L) (hdelta : 0 < delta)
    (hrow : ∀ᵐ x ∂μ, delta * (L - a x) ≤ (L + E - 2 * a x) * d x) :
    let j := μ.real univ
    let q := (∫ x, a x ∂μ) / j
    0 ≤ q ∧ 2 * q < L + E ∧
      delta * j * ((L - q) / (L + E - 2 * q)) ≤ ∫ x, d x ∂μ ∧
      delta * j * q * ((L - q) / (L + E - 2 * q)) ≤ ∫ x, a x * d x ∂μ := by
  let j := μ.real univ
  let q := (∫ x, a x ∂μ) / j
  let C := L + E
  let f : Ω → ℝ := fun x => (L - a x) / (C - 2 * a x)
  let fq := (L - q) / (C - 2 * q)
  have hj' : 0 < j := hj
  have hq : 0 ≤ q := div_nonneg (integral_nonneg_of_ae ha0) hj'.le
  have hmean : j * q = ∫ x, a x ∂μ := by
    dsimp only [q]
    exact mul_div_cancel₀ _ hj'.ne'
  have hden : ∀ᵐ x ∂μ, 0 < C - 2 * a x := hcap.mono (fun _ hx => sub_pos.mpr hx)
  have hdenint : Integrable (fun x => C - 2 * a x) μ :=
    (integrable_const C).sub (ha.const_mul 2)
  have hsupport : Function.support (fun x => C - 2 * a x) =ᵐ[μ] univ :=
    hden.mono (fun x hx => by
      change (C - 2 * a x ≠ 0) ↔ True
      exact (iff_true_intro hx.ne'))
  have hμpos : 0 < μ univ := by
    by_contra hn
    have hz := le_antisymm (le_of_not_gt hn) zero_le
    simp only [measureReal_def, hz, ENNReal.toReal_zero, lt_self_iff_false] at hj
  have hdenpos : 0 < ∫ x, C - 2 * a x ∂μ := by
    apply (integral_pos_iff_support_of_nonneg_ae (hden.mono (fun _ hx => hx.le)) hdenint).mpr
    rwa [measure_congr hsupport]
  have hdeneq : (∫ x, C - 2 * a x ∂μ) = C * j - 2 * (∫ x, a x ∂μ) := by
    rw [integral_sub (integrable_const C) (ha.const_mul 2), integral_const_mul,
      integral_const, smul_eq_mul]
    dsimp only [j]
    ring
  have hqcap : 2 * q < C := by nlinarith only [hdenpos, hdeneq, hmean, hj']
  have hC : 0 < C := by linarith only [hqcap, hq]
  have hdenq : 0 < C - 2 * q := by linarith only [hqcap]
  have hf0 : ∀ᵐ x ∂μ, 0 ≤ f x := by
    filter_upwards [hcap, hden] with x hx hdx
    exact div_nonneg (by linarith only [hx, hLE]) hdx.le
  have hfd : ∀ᵐ x ∂μ, delta * f x ≤ d x := by
    filter_upwards [hden, hrow] with x hx hr
    dsimp only [f]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hx).mpr (by nlinarith only [hr])
  have hfmeas : Measurable f := (measurable_const.sub hameas).div
    (measurable_const.sub (hameas.const_mul 2))
  have hfi : Integrable f μ := (hd.div_const delta).mono_nonneg
    hfmeas.aestronglyMeasurable hf0 (by
      filter_upwards [hfd] with x hx
      exact (le_div_iff₀ hdelta).mpr (by nlinarith only [hx]))
  let slope := (L - E) / (C - 2 * q) ^ 2
  have hlinint : Integrable (fun x => fq + slope * (a x - q)) μ :=
    (integrable_const fq).add ((ha.sub (integrable_const q)).const_mul slope)
  have htangent : ∀ᵐ x ∂μ, fq + slope * (a x - q) ≤ f x := by
    filter_upwards [hcap] with x hx
    exact deficit_floor_tangent hLE.le hx hqcap
  have hJensen := integral_mono_ae hlinint hfi htangent
  have hlin : (∫ x, fq + slope * (a x - q) ∂μ) = j * fq := by
    have hsum := integral_add (integrable_const fq)
      ((ha.sub (integrable_const q)).const_mul slope)
    have hsub := integral_sub ha (integrable_const q)
    simp only [Pi.sub_apply] at hsum hsub
    rw [hsum, integral_const_mul, hsub, integral_const,
      integral_const, smul_eq_mul, smul_eq_mul]
    change j * fq + slope * ((∫ x, a x ∂μ) - j * q) = j * fq
    rw [hmean]
    ring
  rw [hlin] at hJensen
  have hfirst := integral_mono_ae (hfi.const_mul delta) hd hfd
  rw [integral_const_mul] at hfirst
  have hafEq : (fun x => a x * f x) =ᵐ[μ]
      fun x => (C * f x - L + a x) / 2 := by
    filter_upwards [hden] with x hx
    have hcancel : (C - 2 * a x) * f x = L - a x := by
      dsimp only [f]
      exact mul_div_cancel₀ _ hx.ne'
    nlinarith only [hcancel]
  have hafi : Integrable (fun x => a x * f x) μ :=
    ((((hfi.const_mul C).sub (integrable_const L)).add ha).div_const 2).congr hafEq.symm
  have hafint : 2 * (∫ x, a x * f x ∂μ) =
      C * (∫ x, f x ∂μ) - j * L + j * q := by
    have hint : (∫ x, a x * f x ∂μ) =
        (C * (∫ x, f x ∂μ) - j * L + ∫ x, a x ∂μ) / 2 := by
      have hsum := integral_add ((hfi.const_mul C).sub (integrable_const L)) ha
      have hsub := integral_sub (hfi.const_mul C) (integrable_const L)
      simp only [Pi.sub_apply] at hsum hsub
      rw [integral_congr_ae hafEq, integral_div, hsum, hsub,
        integral_const_mul, integral_const, smul_eq_mul]
    nlinarith only [hint, hmean]
  have hfqId : 2 * q * fq = C * fq - L + q := by
    have hcancel : (C - 2 * q) * fq = L - q := by
      dsimp only [fq]
      exact mul_div_cancel₀ _ hdenq.ne'
    nlinarith only [hcancel]
  have hweighted : j * q * fq ≤ ∫ x, a x * f x ∂μ := by
    have hp := mul_nonneg hC.le (sub_nonneg.mpr hJensen)
    have hscaled := congrArg (fun z => j * z) hfqId
    nlinarith only [hp, hscaled, hafint]
  have hlast := integral_mono_ae (hafi.const_mul delta) had (by
    filter_upwards [ha0, hfd] with x hax hdx
    have h := mul_le_mul_of_nonneg_left hdx hax
    nlinarith only [h])
  rw [integral_const_mul] at hlast
  refine ⟨hq, hqcap, ?_, ?_⟩
  · have hp := mul_le_mul_of_nonneg_left hJensen hdelta.le
    nlinarith only [hp, hfirst]
  · have hp := mul_le_mul_of_nonneg_left hweighted hdelta.le
    nlinarith only [hp, hlast]
theorem mean_mass_bounds_of_deficit_budget {j q L E delta D : ℝ}
    (hj : 0 < j) (hq : 0 ≤ q) (hcap : 2 * q < L + E) (hLE : E < L)
    (hdelta : 0 < delta)
    (hlower : delta * j * ((L - q) / (L + E - 2 * q)) ≤ D)
    (hupper : D ≤ delta * (j - L)) :
    2 * L < j ∧ 0 < E ∧ q < E ∧ (L + E) * L ≤ E * j ∧
      (j - 2 * L) * q ≤ E * j - (L + E) * L := by
  have hden : 0 < L + E - 2 * q := by linarith only [hcap]
  have hC : 0 < L + E := by linarith only [hcap, hq]
  have hL : 0 < L := by linarith only [hC, hLE]
  have hratio : 1 / 2 < (L - q) / (L + E - 2 * q) :=
    (lt_div_iff₀ hden).mpr (by linarith only [hLE])
  have hraw : j * ((L - q) / (L + E - 2 * q)) ≤ j - L := by
    apply (mul_le_mul_iff_right₀ hdelta).mp
    nlinarith only [hlower, hupper]
  have hjL : 2 * L < j := by
    have hp := mul_lt_mul_of_pos_left hratio hj
    nlinarith only [hp, hraw]
  have hscaled : j * (L - q) ≤ (j - L) * (L + E - 2 * q) := by
    have h := mul_le_mul_of_nonneg_right hraw hden.le
    have hid : j * ((L - q) / (L + E - 2 * q)) * (L + E - 2 * q) = j * (L - q) := by
      rw [mul_assoc, div_mul_cancel₀ _ hden.ne']
    rwa [hid] at h
  have hmoment : (j - 2 * L) * q ≤ E * j - (L + E) * L := by
    nlinarith only [hscaled]
  have hqnonneg := mul_nonneg (show 0 ≤ j - 2 * L by linarith only [hjL]) hq
  have hEL : (L + E) * L ≤ E * j := by linarith only [hmoment, hqnonneg]
  have hE : 0 < E := by
    by_contra hn
    have hp := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hn) hj.le
    have hpos := mul_pos hC hL
    linarith only [hEL, hp, hpos]
  have hqE : q < E := by
    by_contra hn
    have hp := mul_le_mul_of_nonneg_left (le_of_not_gt hn)
      (show 0 ≤ j - 2 * L by linarith only [hjL])
    have hpos := mul_pos hL (sub_pos.mpr hLE)
    nlinarith only [hp, hmoment, hpos]
  exact ⟨hjL, hE, hqE, hEL, hmoment⟩
theorem triangle_deficit_moment_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (a d : Ω → ℝ) (G : Ω → Ω → ℝ)
    (M : Ω × Ω → ℝ) {delta : ℝ}
    (hd : Integrable d μ) (had : Integrable (fun x => a x * d x) μ)
    (hM : Integrable M (μ.prod μ)) (hG : Measurable (Function.uncurry G))
    (hGbox : ∀ x y, G x y ∈ Icc (0 : ℝ) 1)
    (hGsym : ∀ᵐ q ∂μ.prod μ, G q.1 q.2 = G q.2 q.1)
    (hmarginal : ∀ᵐ x ∂μ, (∫ y, G x y ∂μ) = μ.real univ - a x)
    (htriangle : ∀ᵐ q ∂μ.prod μ,
      M q + delta * G q.1 q.2 ≤ (d q.1 + d q.2) * G q.1 q.2) :
    (∫ q, M q ∂μ.prod μ) / 2 +
        delta * (∫ q : Ω × Ω, G q.1 q.2 ∂μ.prod μ) / 2 + (∫ x, a x * d x ∂μ) ≤
      μ.real univ * (∫ x, d x ∂μ) := by
  have hGb : ∀ q : Ω × Ω, ‖G q.1 q.2‖ ≤ 1 := fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hGbox q.1 q.2).1]
    exact (hGbox q.1 q.2).2
  have hGi : Integrable (fun q : Ω × Ω => G q.1 q.2) (μ.prod μ) :=
    Integrable.of_bound hG.aestronglyMeasurable 1 (Eventually.of_forall hGb)
  have hd1 : Integrable (fun q : Ω × Ω => d q.1) (μ.prod μ) := by
    simpa only [mul_one] using hd.mul_prod (integrable_const (1 : ℝ))
  have hd2 : Integrable (fun q : Ω × Ω => d q.2) (μ.prod μ) := by
    simpa only [one_mul] using (integrable_const (1 : ℝ)).mul_prod hd
  have hfirsti := hd1.mul_bdd hG.aestronglyMeasurable (Eventually.of_forall hGb)
  have hsecondi := hd2.mul_bdd hG.aestronglyMeasurable (Eventually.of_forall hGb)
  have hbound := integral_mono_ae (hM.add (hGi.const_mul delta))
    (hfirsti.add hsecondi) (by
      filter_upwards [htriangle] with q hq
      change M q + delta * G q.1 q.2 ≤ d q.1 * G q.1 q.2 + d q.2 * G q.1 q.2
      nlinarith only [hq])
  have hleft := integral_add hM (hGi.const_mul delta)
  have hright := integral_add hfirsti hsecondi
  change (∫ q, M q + delta * G q.1 q.2 ∂μ.prod μ) ≤
    ∫ q : Ω × Ω, d q.1 * G q.1 q.2 + d q.2 * G q.1 q.2 ∂μ.prod μ at hbound
  dsimp only [Function.uncurry] at hright
  rw [hleft, hright, integral_const_mul] at hbound
  have hfirst : (∫ q : Ω × Ω, d q.1 * G q.1 q.2 ∂μ.prod μ) =
      μ.real univ * (∫ x, d x ∂μ) - ∫ x, a x * d x ∂μ := by
    rw [integral_prod (fun q : Ω × Ω => d q.1 * G q.1 q.2) hfirsti]
    have hrows : (fun x => ∫ y, d x * G x y ∂μ) =ᵐ[μ]
        fun x => μ.real univ * d x - a x * d x := by
      filter_upwards [hmarginal] with x hx
      rw [integral_const_mul, hx]
      ring
    rw [integral_congr_ae hrows,
      integral_sub (hd.const_mul (μ.real univ)) had, integral_const_mul]
  have hsecond : (∫ q : Ω × Ω, d q.2 * G q.1 q.2 ∂μ.prod μ) =
      μ.real univ * (∫ x, d x ∂μ) - ∫ x, a x * d x ∂μ := by
    calc
      _ = ∫ q : Ω × Ω, d q.2 * G q.2 q.1 ∂μ.prod μ :=
        integral_congr_ae (hGsym.mono (fun q hq => by rw [hq]))
      _ = ∫ q : Ω × Ω, d q.1 * G q.1 q.2 ∂μ.prod μ :=
        integral_prod_swap (fun q : Ω × Ω => d q.1 * G q.1 q.2)
      _ = _ := hfirst
  rw [hfirst, hsecond] at hbound
  nlinarith only [hbound]
theorem square_moment_triangle_bound {j q L E delta F e D Q : ℝ}
    (hj : 0 ≤ j) (hq : 0 ≤ q) (hcap : 2 * q < L + E) (hLE : E ≤ L)
    (hdelta : 0 ≤ delta) (hsquare : 2 * e = j ^ 2 - j * q)
    (htriangle : F / 2 + delta * e + Q ≤ j * D)
    (hQ : delta * j * q * ((L - q) / (L + E - 2 * q)) ≤ Q) :
    F ≤ 2 * j * D - delta * j ^ 2 - delta * j * (L - E) * q / (L + E - 2 * q) ∧
      F ≤ 2 * j * D - delta * j ^ 2 - delta * j * (L - E) * q / (L + E) := by
  have hden : 0 < L + E - 2 * q := by linarith only [hcap]
  have hC : 0 < L + E := by linarith only [hcap, hq]
  have hid : 2 * delta * j * q * ((L - q) / (L + E - 2 * q)) - delta * j * q =
      delta * j * (L - E) * q / (L + E - 2 * q) := by
    field_simp [hden.ne', show L + E - q * 2 ≠ 0 by nlinarith only [hcap]]
    ring
  have hscaled := congrArg (fun z => delta * z) hsquare
  have hfirst : F ≤ 2 * j * D - delta * j ^ 2 -
      delta * j * (L - E) * q / (L + E - 2 * q) := by
    nlinarith only [htriangle, hQ, hscaled, hid]
  refine ⟨hfirst, hfirst.trans ?_⟩
  have hnum : 0 ≤ delta * j * (L - E) * q := by positivity
  have hdiv : delta * j * (L - E) * q / (L + E) ≤
      delta * j * (L - E) * q / (L + E - 2 * q) := by
    apply (div_le_div_iff₀ hC hden).mpr
    have hp := mul_nonneg hnum hq
    nlinarith only [hp]
  linarith only [hdiv]
end Erdos1017.EmptySatCorner
end
end
