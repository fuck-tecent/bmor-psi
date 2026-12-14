import Conjectures.Goldbach.OaildGoldRough.FI.UpperWeights

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/UpperCount.lean, Apache-2.0. -/

/-!
The upper weights are nonnegative after summation over divisors. Thus
proper prime powers on the progression only increase the bound.
-/

noncomputable section
namespace FIGold
open Filter Finset Dyadic2k.RI
open ArithmeticFunction (vonMangoldt vonMangoldt_nonneg vonMangoldt_apply_prime)

def goldPairs (H : ℕ) : Finset ℕ :=
  (Icc 2 H).filter (fun p => p.Prime ∧ (H - p).Prime)

private def centralPairs (H : ℕ) : Finset ℕ :=
  (goldPairs H).filter (fun p =>
    (H : ℝ) ^ (9999 / 10000 : ℝ) ≤ p ∧ upperZ H < H - p)

def upperSum (H : ℕ) (w : ArithmeticFunction ℝ) : ℝ :=
  ∑ n ∈ Ico 1 H with Odd n, vonMangoldt n * divisorSum w (H - n)

private theorem central_cover (H : ℕ) :
    goldPairs H ⊆ centralPairs H ∪ range ⌈(H : ℝ) ^ (9999 / 10000 : ℝ)⌉₊ ∪
      (range (upperZ H + 1)).image (fun m => H - m) := by
  intro n hn
  have hnH := (mem_Icc.mp (mem_filter.mp hn).1).2
  by_cases hp : (H : ℝ) ^ (9999 / 10000 : ℝ) ≤ n
  · by_cases hq : upperZ H < H - n
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn, hp, hq⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨H - n, mem_range.mpr (by omega), by omega⟩)
  · exact mem_union_left _ (mem_union_right _ (mem_range.mpr (Nat.lt_ceil.mpr (not_le.mp hp))))

private theorem small_pairs (H : ℕ) (hH : 1 ≤ H) :
    ((goldPairs H).card : ℝ) ≤ ((centralPairs H).card : ℝ) +
      5 * (H : ℝ) ^ (9999 / 10000 : ℝ) := by
  have h := (card_le_card (central_cover H)).trans (card_union_le _ _)
  have hi := h.trans (Nat.add_le_add (card_union_le _ _) card_image_le)
  rw [card_range, card_range] at hi
  have h1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hu := Nat.ceil_lt_add_one (by positivity : 0 ≤ (H : ℝ) ^ (9999/10000:ℝ))
  have hz := Nat.ceil_lt_add_one (by positivity : 0 ≤ (H : ℝ) ^ (2649/10000:ℝ))
  have hpow := Real.rpow_le_rpow_of_exponent_le h1
    (by norm_num : (2649/10000:ℝ) ≤ 9999/10000)
  have hpow1 := Real.one_le_rpow h1 (by norm_num : (0:ℝ) ≤ 9999/10000)
  have ht := Nat.cast_le (α := ℝ) |>.mpr hi
  push_cast at ht
  unfold upperZ at ht
  linarith only [ht, hu, hz, hpow, hpow1]

theorem goldPairs_log_le {η : ℝ} {H : ℕ} {s : ArithmeticFunction ℝ}
    (h : UpperBrun η H s) (hH : 1 ≤ H) (hbig : (2 : ℝ) < (H : ℝ) ^ (9999 / 10000 : ℝ))
    (hD : 1 < upperD H)
    (hlev : upperZ H < upperD H) (hz : ⌊(H : ℝ) ^ η⌋₊ ≤ upperZ H) :
    ((goldPairs H).card : ℝ) * (9999 / 10000 * Real.log H) ≤
      upperSum H (upperW η H s) + 5 * (H : ℝ) ^ (9999 / 10000 : ℝ) * (9999 / 10000 * Real.log H) := by
  have hlog := Real.log_natCast_nonneg H
  refine le_trans (mul_le_mul_of_nonneg_right (small_pairs H hH) (by positivity)) ?_
  rw [add_mul]
  apply add_le_add_left
  have hsub : centralPairs H ⊆ (Ico 1 H).filter Odd := by
    intro n hn
    obtain ⟨hn, hp, hq⟩ := mem_filter.mp hn
    have h2 : 2 < n := by exact_mod_cast hbig.trans_le hp
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩,
      (mem_filter.mp hn).2.1.odd_of_ne_two h2.ne'⟩
  rw [← nsmul_eq_mul, ← sum_const]
  refine le_trans (b := ∑ n ∈ centralPairs H, vonMangoldt n * divisorSum (upperW η H s) (H - n))
    (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg hsub ?_)
  · intro n hn
    obtain ⟨hn, hp, hq⟩ := mem_filter.mp hn
    obtain ⟨hnp, hnq⟩ := (mem_filter.mp hn).2
    have hH0 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H from hH)
    have h₁ := Real.log_le_log (Real.rpow_pos_of_pos hH0 _) hp
    rw [Real.log_rpow hH0, ← vonMangoldt_apply_prime hnp] at h₁
    exact h₁.trans (le_mul_of_one_le_right vonMangoldt_nonneg (upperW_prime h hD hlev hz hnq hq))
  · intro n hn _
    exact mul_nonneg vonMangoldt_nonneg (upperW_nonneg h hD hlev
      (Nat.sub_pos_of_lt (mem_Ico.mp (mem_filter.mp hn).1).2).ne')

private theorem upper_divisorSum {H T : ℕ} (w : ArithmeticFunction ℝ)
    (hsupp : ∀ d, w d ≠ 0 → Odd d ∧ d ≤ T) {n : ℕ} (hn : n < H) :
    divisorSum w (H - n) = ∑ d ∈ oddModuli T with n % d = H % d, w d := by
  have hiff (d : ℕ) : d ∣ H - n ↔ n % d = H % d := (Nat.modEq_iff_dvd' hn.le).symm
  apply sum_congr_of_eq_on_inter
  · intro d hd hnot
    by_contra hne
    obtain ⟨ho, hl⟩ := hsupp d hne
    have hd0 := Nat.pos_of_mem_divisors hd
    exact hnot (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hd0, hl⟩, ho⟩,
      (hiff d).mp (Nat.dvd_of_mem_divisors hd)⟩)
  · intro d hd hnot
    exact False.elim (hnot (Nat.mem_divisors.mpr ⟨(hiff d).mpr (mem_filter.mp hd).2, by omega⟩))
  · exact fun _ _ _ => rfl

theorem upper_expansion (H T : ℕ) (w : ArithmeticFunction ℝ)
    (hsupp : ∀ d, w d ≠ 0 → Odd d ∧ d ≤ T) :
    upperSum H w = (H : ℝ) * oddTotientMass T w +
      (∑ d ∈ oddModuli T, w d *
        ((∑ n ∈ Ico 1 H with Odd n ∧ n % d = H % d, vonMangoldt n) - (H : ℝ) / d.totient)) := by
  calc
    _ = ∑ n ∈ Ico 1 H with Odd n, ∑ d ∈ oddModuli T,
          w d * (if n % d = H % d then vonMangoldt n else 0) := by
      apply sum_congr rfl
      intro n hn
      rw [upper_divisorSum w hsupp (mem_Ico.mp (mem_filter.mp hn).1).2, mul_comm, sum_filter, sum_mul]
      apply sum_congr rfl
      intro d _
      split <;> simp
    _ = ∑ d ∈ oddModuli T, w d *
          (∑ n ∈ Ico 1 H with Odd n ∧ n % d = H % d, vonMangoldt n) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← mul_sum, ← sum_filter, filter_filter]
    _ = _ := by
      unfold oddTotientMass
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro d _
      ring

end FIGold
