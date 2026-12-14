import Conjectures.Goldbach.Ogp12FactorWeighted.FwBase
import Conjectures.Goldbach.Ogp12FiWeighted.Progressions

/- Adapted from Boundary and Counting in Conjectures.Goldbach.Ogp12FiWeighted,
   based on OurGoldbachProofs/fouvry-iwaniec-bv-and-artin, Apache-2.0. -/
namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

lemma fw_trim_card {X : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X) (q c : ℕ) :
    (((pairs X q c \ fwRetained X q c).filter (fun z => weight z ≠ 0)).card : ℝ) ≤
      9 * Real.log X * X ^ (15 / 16 : ℝ) := by
  let R := ⌊Real.sqrt X⌋₊
  let U := Icc 1 ⌊X ^ (7 / 16 : ℝ)⌋₊ ∪ powers R
  let V := Icc (-(R : ℤ)) (R : ℤ)
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  have hr := (sqrt_bounds hx).1
  have hR : 2 ≤ R := Nat.le_floor (by simpa using hr)
  have hR' : (R : ℝ) ≤ Real.sqrt X := Nat.floor_le (Real.sqrt_nonneg _)
  have hs : ((pairs X q c \ fwRetained X q c).filter (fun z => weight z ≠ 0)) ⊆ U ×ˢ V := by
    intro z hz
    obtain ⟨hz, hn⟩ := mem_filter.mp hz
    obtain ⟨hz, he⟩ := mem_sdiff.mp hz
    obtain ⟨hu, hv⟩ := axis_le hx hz
    change z.2.natAbs ≤ R at hv
    refine mem_product.mpr ⟨?_, mem_Icc.mpr (by omega)⟩
    by_cases hp : z.1.Prime
    · have hle : (z.1 : ℝ) ≤ X ^ (7 / 16 : ℝ) :=
        le_of_not_gt fun h => he (mem_filter.mpr ⟨hz, hp, h⟩)
      exact mem_union_left _ (mem_Icc.mpr ⟨(mem_pairs.mp hz).1, Nat.le_floor hle⟩)
    · exact mem_union_right _ (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨(mem_pairs.mp hz).1, hu⟩, (powers_of_weight hn).1, hp⟩)
  have hV : (V.card : ℝ) ≤ 3 * Real.sqrt X := by
    have he : V.card = 2 * R + 1 := by unfold V; rw [Int.card_Icc]; omega
    rw [he]; push_cast; linarith
  have hU : (U.card : ℝ) ≤ 3 * Real.log X * X ^ (7 / 16 : ℝ) := by
    have hp := powers_le hR hR' (sqrt_bounds hx).2
    have hsqr : Real.sqrt (Real.sqrt X) ≤ X ^ (7 / 16 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    have hb := hp.trans (mul_le_mul_of_nonneg_right hsqr (by positivity))
    have hw : 0 < X ^ (7 / 16 : ℝ) := by positivity
    refine (Nat.cast_le.mpr (card_union_le (Icc 1 ⌊X ^ (7 / 16 : ℝ)⌋₊) (powers R))).trans ?_
    rw [Nat.cast_add, Nat.card_Icc, Nat.add_sub_cancel]
    nlinarith only [hb, Nat.floor_le hw.le, mul_nonneg (sub_nonneg.mpr hl) hw.le]
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_product, Nat.cast_mul]
  refine (mul_le_mul hU hV (by positivity) (by positivity)).trans_eq ?_
  rw [Real.sqrt_eq_rpow, show (15 / 16 : ℝ) = 7 / 16 + 1 / 2 by norm_num, Real.rpow_add hx0]
  ring

/-- A single set of norms contains all omitted nonzero terms in every progression. -/
def fwBoundary (X : ℝ) : Finset ℕ :=
  (((pairs X 1 0 \ fwRetained X 1 0).filter (fun z => weight z ≠ 0)).image normSq)

lemma fwBoundary_subset (X : ℝ) : fwBoundary X ⊆ Icc 1 ⌊X⌋₊ := by
  intro n hn
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hn
  exact norm_mem (mem_sdiff.mp (mem_filter.mp hz).1).1

lemma fw_trim_mass {X : ℝ} (hx : 1 ≤ X) (c : ℕ → ℕ) (q : ℕ) :
    |mass X q (c q) - fwTrimmed X q (c q)| ≤
      (∑ n ∈ fwBoundary X, hits c n q) * (8 * Real.log X ^ 2) := by
  have hs : fwRetained X q (c q) ⊆ pairs X q (c q) := filter_subset _ _
  let T := (fwBoundary X).filter fun n => n % q = c q % q
  have hT : T ⊆ Icc 1 ⌊X⌋₊ := Subset.trans (filter_subset _ _) (fwBoundary_subset X)
  have he : ∑ n ∈ fwBoundary X, hits c n q = (T.card : ℝ) := by
    unfold hits T
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [mass, fwTrimmed, ← sum_sdiff_eq_sub hs,
    abs_of_nonneg (sum_nonneg fun z _ => weight_nonneg z), support_mass, he]
  refine mass_on_norms hx hT ?_
  intro z hz
  obtain ⟨hz, hw⟩ := mem_filter.mp hz
  obtain ⟨hz, he⟩ := mem_sdiff.mp hz
  obtain ⟨hu, hn, hq⟩ := mem_pairs.mp hz
  refine mem_filter.mpr ⟨mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_sdiff.mpr ⟨?_, ?_⟩, hw⟩, rfl⟩, hq⟩
  · exact mem_pairs.mpr ⟨hu, hn, by rw [Nat.mod_one, Nat.mod_one]⟩
  · exact fun h => he (mem_filter.mpr ⟨hz, (mem_filter.mp h).2⟩)

lemma fw_trim_average {X θ : ℝ} (hx : 4 ≤ X) (hl : 1 ≤ Real.log X)
    (hθ : 1/8 ≤ θ) (hθ' : θ < 3/22) (c : ℕ → ℕ) :
    ∑ q ∈ moduli X θ, |mass X q (c q) - fwTrimmed X q (c q)| ≤
      96 * Real.log X ^ 4 * X ^ (31 / 32 : ℝ) := by
  let R := ⌊X ^ θ⌋₊
  let Q := moduli X θ
  let S := fwBoundary X
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hL : 0 < Real.log X := by linarith
  obtain ⟨hR, hRX⟩ := modulus_range hx1 (show 0 ≤ θ by linarith) (by linarith)
  have hlog : 1 + Real.log R ≤ 2 * Real.log X := by
    linarith [Real.log_le_log (Nat.cast_pos.mpr hR) hRX]
  have hR2 : (R : ℝ) ^ 2 ≤ X := by
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ X ^ θ)) 2).trans ?_
    rw [← Real.rpow_mul_natCast hx0.le]
    exact (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith : θ * (↑(2 : ℕ) : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one X)
  have hc : (S.card : ℝ) ≤ 9 * Real.log X * X ^ (15 / 16 : ℝ) :=
    (Nat.cast_le.mpr card_image_le).trans (fw_trim_card hx hl 1 0)
  have hm : ∑ n ∈ S, multiplicity Q c n ^ 2 ≤ 2 * X * (2 * Real.log X) ^ 3 := by
    refine (sum_le_sum_of_subset_of_nonneg (fwBoundary_subset X)
      (fun _ _ _ => sq_nonneg _)).trans ((multiplicity_second hR hR2
        (show Q ⊆ Icc 1 R from Subset.rfl) c).trans ?_)
    have hr := Real.log_nonneg (Nat.one_le_cast.mpr hR : 1 ≤ (R : ℝ))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlog 3) (by positivity)
  have hs : ∑ n ∈ S, multiplicity Q c n ≤ 12 * Real.log X ^ 2 * X ^ (31 / 32 : ℝ) := by
    refine le_of_sq_le_sq (sq_sum_le_card_mul_sum_sq.trans
      ((mul_le_mul hc hm (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq ?_)) (by positivity)
    rw [mul_pow _ _ 2, ← Real.rpow_mul_natCast hx0.le,
      show (31 / 32 : ℝ) * ↑(2 : ℕ) = 15 / 16 + 1 by norm_num, Real.rpow_add hx0, Real.rpow_one]
    ring
  refine (sum_le_sum (s := Q) (fun q _ => fw_trim_mass hx1 c q)).trans ?_
  rw [← sum_mul, sum_comm]
  exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 8 * Real.log X ^ 2)).trans_eq (by ring)

theorem fw_trim_saving {θ : ℝ} (hθ : 1/8 ≤ θ) (hθ' : θ < 3/22) :
    ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
      ∑ q ∈ moduli X θ, |mass X q (c q) - fwTrimmed X q (c q)| ≤ X / Real.log X ^ j := by
  intro j
  filter_upwards [eventually_ge_atTop 4, log_large 1,
    power_saving (show (31 / 32 : ℝ) < 1 by norm_num) 96 4 j] with X hx hl he
  exact fun c => (fw_trim_average hx hl hθ hθ' c).trans he

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
