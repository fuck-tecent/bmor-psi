import Mathlib

namespace KcChangedInterval

open Finset
open scoped BigOperators

/-- Partition integer abscissas into blocks of real diameter at most `H`,
using at most `1 + |I| / H` blocks. -/
theorem card_le_of_short_blocks {ι : Type*} (S : Finset ι) (x : ι → ℤ)
    (lo hi : ℤ) (H B : ℝ) (hH : 0 < H) (hB : 0 ≤ B)
    (hx : ∀ a ∈ S, x a ∈ Icc lo hi)
    (hlocal : ∀ T ⊆ S,
      (∀ a ∈ T, ∀ b ∈ T, |((x a - x b : ℤ) : ℝ)| ≤ H) → (T.card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ B * (1 + ((Icc lo hi).card : ℝ) / H) := by
  classical
  let d := ⌊H⌋₊ + 1
  have hd : 0 < d := Nat.succ_pos _
  let len := (Icc lo hi).card
  let offset (a : ι) := (x a - lo).toNat
  let block (a : ι) := offset a / d
  let indices := range (len / d + 1)
  have hoffset (a : ι) (ha : a ∈ S) : (offset a : ℤ) = x a - lo :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (mem_Icc.mp (hx a ha)).1)
  have hmap : (S : Set ι).MapsTo block indices := by
    intro a ha
    have ha' : a ∈ S := ha
    obtain ⟨hl, hh⟩ := mem_Icc.mp (hx a ha')
    have hc : (len : ℤ) = hi + 1 - lo := Int.card_Icc_of_le lo hi (by omega)
    have hle : offset a ≤ len := by
      have ho := hoffset a ha'
      omega
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
  have hfiber (k : ℕ) : ((S.filter fun a => block a = k).card : ℝ) ≤ B := by
    apply hlocal _ (filter_subset _ _)
    intro a ha b hb
    obtain ⟨ha, ha'⟩ := mem_filter.mp ha
    obtain ⟨hb, hb'⟩ := mem_filter.mp hb
    have hmoda : offset a % d < ⌊H⌋₊ + 1 := Nat.mod_lt (offset a) hd
    have hmodb : offset b % d < ⌊H⌋₊ + 1 := Nat.mod_lt (offset b) hd
    have hea : offset a % d + d * block a = offset a := Nat.mod_add_div (offset a) d
    have heb : offset b % d + d * block b = offset b := Nat.mod_add_div (offset b) d
    rw [ha'] at hea
    rw [hb'] at heb
    have hoa := hoffset a ha
    have hob := hoffset b hb
    have hdiff : |x a - x b| ≤ (⌊H⌋₊ : ℤ) := by
      rw [abs_le]
      constructor <;> omega
    exact (show |((x a - x b : ℤ) : ℝ)| ≤ (⌊H⌋₊ : ℝ) by exact_mod_cast hdiff).trans
      (Nat.floor_le hH.le)
  have hindices : (indices.card : ℝ) ≤ 1 + (len : ℝ) / H := by
    have hcast : H ≤ (d : ℝ) := by
      simpa [d] using (Nat.lt_floor_add_one H).le
    have hquot : ((len / d : ℕ) : ℝ) ≤ (len : ℝ) / H := by
      apply (le_div_iff₀ hH).2
      exact (mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg _)).trans
        (by exact_mod_cast Nat.div_mul_le_self len d)
    simpa [indices, add_comm] using add_le_add_left hquot 1
  calc
    (S.card : ℝ) = ∑ k ∈ indices, ((S.filter fun a => block a = k).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_fiberwise hmap
    _ ≤ ∑ _k ∈ indices, B := sum_le_sum fun k _ => hfiber k
    _ = B * (indices.card : ℝ) := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hindices hB

/-- The number of integer points in an interval on which a positive-slope affine
function occupies a real interval of width at most `B - A`. -/
theorem interval_card_le_of_affine (lo hi : ℤ) (base step A B : ℝ) (hstep : 0 < step)
    (hAB : A ≤ B) (h : ∀ n ∈ Icc lo hi, A ≤ base + step * n ∧ base + step * n ≤ B) :
    ((Icc lo hi).card : ℝ) ≤ 1 + (B - A) / step := by
  by_cases hle : lo ≤ hi
  · have h₁ := (h lo (mem_Icc.mpr ⟨le_rfl, hle⟩)).1
    have h₂ := (h hi (mem_Icc.mpr ⟨hle, le_rfl⟩)).2
    have hcard : ((Icc lo hi).card : ℝ) = (hi : ℝ) + 1 - (lo : ℝ) := by
      exact_mod_cast Int.card_Icc_of_le lo hi (by omega : lo ≤ hi + 1)
    have hwidth : (hi : ℝ) - (lo : ℝ) ≤ (B - A) / step := by
      apply (le_div_iff₀ hstep).2
      linarith only [h₁, h₂, show ((hi : ℝ) - (lo : ℝ)) * step =
        step * (hi : ℝ) - step * (lo : ℝ) by ring]
    linarith only [hcard, hwidth]
  · have hempty : Icc lo hi = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro n hn
      exact hle ((mem_Icc.mp hn).1.trans (mem_Icc.mp hn).2)
    rw [hempty, card_empty, Nat.cast_zero]
    positivity

/-- The interval cardinality estimate in (C.33), using slope `q / κ`. -/
theorem slice_interval_card_le (lo hi : ℤ) (Y e q κ s base : ℝ)
    (hq : 0 < q) (hκ : 0 < κ) (he : 0 < e)
    (hκs : κ ≤ s) (hs : s ≤ 4 * Y / e)
    (h : ∀ n ∈ Icc lo hi, 0 ≤ base + (q / κ) * n ∧ base + (q / κ) * n ≤ 2 * e) :
    ((Icc lo hi).card : ℝ) ≤ 1 + 8 * Y / q := by
  have hcard := interval_card_le_of_affine lo hi base (q / κ) 0 (2 * e)
    (div_pos hq hκ) (by positivity) h
  have hprod : e * κ ≤ 4 * Y := by
    have hs' := (le_div_iff₀ he).mp hs
    calc
      e * κ ≤ s * e := by simpa [mul_comm] using mul_le_mul_of_nonneg_right hκs he.le
      _ ≤ _ := hs'
  calc
    ((Icc lo hi).card : ℝ) ≤ 1 + (2 * e - 0) / (q / κ) := hcard
    _ = 1 + (2 * (e * κ)) / q := by rw [sub_zero, div_div_eq_mul_div]; ring
    _ ≤ 1 + 8 * Y / q :=
      (add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith only [hprod]) hq.le))

/-- The numerical part of the exceptional interval estimate in C.7. -/
theorem exceptional_interval_numeric {Y q : ℝ} (hY : 1 ≤ Y)
    (hqlo : Y ^ (49 / 100 : ℝ) ≤ q) :
    1 + 8 * Y / q ≤ 20 * Y ^ (51 / 100 : ℝ) := by
  have hY' : 0 < Y := zero_lt_one.trans_le hY
  have hYpow : 1 ≤ Y ^ (51 / 100 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hq : 0 < q := (Real.rpow_pos_of_pos hY' _).trans_le hqlo
  have h8 : 8 * Y / q ≤ 8 * Y ^ (51 / 100 : ℝ) := by
    apply (div_le_iff₀ hq).2
    calc
      8 * Y = (8 * Y ^ (51 / 100 : ℝ)) * Y ^ (49 / 100 : ℝ) := by
        rw [mul_assoc, ← Real.rpow_add hY',
          show (51 / 100 + 49 / 100 : ℝ) = 1 by norm_num, Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hqlo (by positivity)
  linarith only [hYpow, h8]

/-- Each of the two exceptional residue classes contains at most one point in a
range shorter than both moduli. -/
theorem card_exceptional_residues (S : Finset ℤ) (ξ₀ : ℤ) (p r : ℕ)
    (hp : ∀ a ∈ S, ∀ b ∈ S, (a - b).natAbs < p)
    (hr : ∀ a ∈ S, ∀ b ∈ S, (a - b).natAbs < r) :
    (S.filter (fun ξ => (p : ℤ) ∣ ξ - ξ₀ ∨ (r : ℤ) ∣ ξ)).card ≤ 2 := by
  let A := S.filter fun ξ => (p : ℤ) ∣ ξ - ξ₀
  let B := S.filter fun ξ => (r : ℤ) ∣ ξ
  have hA : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha, hda⟩ := mem_filter.mp ha
    obtain ⟨hb, hdb⟩ := mem_filter.mp hb
    apply sub_eq_zero.mp
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (by simpa only [sub_sub_sub_cancel_right] using dvd_sub hda hdb)
      (by simpa only [Int.natAbs_natCast] using hp a ha b hb)
  have hB : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨ha, hda⟩ := mem_filter.mp ha
    obtain ⟨hb, hdb⟩ := mem_filter.mp hb
    apply sub_eq_zero.mp
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (dvd_sub hda hdb)
      (by simpa only [Int.natAbs_natCast] using hr a ha b hb)
  have hfilter : S.filter (fun ξ => (p : ℤ) ∣ ξ - ξ₀ ∨ (r : ℤ) ∣ ξ) = A ∪ B := by
    ext ξ
    simp only [A, B, mem_filter, mem_union]
    exact and_or_left
  rw [hfilter]
  exact (card_union_le A B).trans (Nat.add_le_add hA hB)

/-- Bounding the number of triples from exceptional slices as in (C.38). -/
theorem sum_exceptional_counts {ι : Type*} (bad : Finset ι) (count : ι → ℕ)
    {Y : ℝ} (hY : 1 ≤ Y) (hbad : (bad.card : ℝ) ≤ 8 * Y ^ (1 / 4 : ℝ))
    (hcount : ∀ i ∈ bad, (count i : ℝ) ≤ 20 * Y ^ (51 / 100 : ℝ)) :
    (∑ i ∈ bad, (count i : ℝ)) ≤ 160 * Y ^ (76 / 100 : ℝ) := by
  have hY' : 0 < Y := zero_lt_one.trans_le hY
  calc
    (∑ i ∈ bad, (count i : ℝ)) ≤ ∑ _i ∈ bad, 20 * Y ^ (51 / 100 : ℝ) := sum_le_sum hcount
    _ = (bad.card : ℝ) * (20 * Y ^ (51 / 100 : ℝ)) := by simp
    _ ≤ (8 * Y ^ (1 / 4 : ℝ)) * (20 * Y ^ (51 / 100 : ℝ)) :=
      mul_le_mul_of_nonneg_right hbad (by positivity)
    _ = 160 * Y ^ (76 / 100 : ℝ) := by
      rw [show (8 * Y ^ (1 / 4 : ℝ)) * (20 * Y ^ (51 / 100 : ℝ)) =
        160 * (Y ^ (1 / 4 : ℝ) * Y ^ (51 / 100 : ℝ)) by ring, ← Real.rpow_add hY']
      congr 1
      norm_num

/-- The sum of the ordinary slices, using the interval counts from (C.34)
and the abstract short-rectangle estimate. -/
theorem sum_ordinary_counts {ι : Type*} (good : Finset ι) (count length : ι → ℕ)
    {Y Q C : ℝ} (hY : 1 ≤ Y) (hC : 0 ≤ C)
    (hQlo : Y ^ (3 / 2 : ℝ) ≤ Q) (hQhi : Q ≤ 16 * Y ^ (2 : ℝ))
    (hslices : (good.card : ℝ) ≤ 512 * Y ^ (76 / 100 : ℝ))
    (hintervals : (∑ i ∈ good, (length i : ℝ)) ≤ 128 * Y)
    (hcount : ∀ i ∈ good, (count i : ℝ) ≤ C * Q ^ (1 / 4000 : ℝ) *
      (1 + (length i : ℝ) / Q ^ (1 / 250 : ℝ))) :
    (∑ i ∈ good, (count i : ℝ)) ≤ 1280 * C * Y ^ (1 - 1 / 200 : ℝ) := by
  have hY' : 0 < Y := zero_lt_one.trans_le hY
  have hQ : 0 < Q := (Real.rpow_pos_of_pos hY' _).trans_le hQlo
  have hQpow : 0 < Q ^ (1 / 250 : ℝ) := Real.rpow_pos_of_pos hQ _
  have hlow : Y ^ (3 / 500 : ℝ) ≤ Q ^ (1 / 250 : ℝ) := by
    calc
      _ = (Y ^ (3 / 2 : ℝ)) ^ (1 / 250 : ℝ) := by
        rw [← Real.rpow_mul hY'.le]
        congr 1
        norm_num
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hQlo (by norm_num)
  have hh : (16 : ℝ) ^ (1 / 4000 : ℝ) ≤ 2 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    rw [h16, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  have hhigh : Q ^ (1 / 4000 : ℝ) ≤ 2 * Y ^ (1 / 2000 : ℝ) := by
    calc
      _ ≤ (16 * Y ^ (2 : ℝ)) ^ (1 / 4000 : ℝ) :=
        Real.rpow_le_rpow hQ.le hQhi (by norm_num)
      _ = (16 : ℝ) ^ (1 / 4000 : ℝ) * Y ^ (1 / 2000 : ℝ) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 16) (by positivity), ← Real.rpow_mul hY'.le]
        congr 1
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)
  have hYquot : Y / Q ^ (1 / 250 : ℝ) ≤ Y ^ (1 - 3 / 500 : ℝ) := by
    rw [Real.rpow_sub hY', Real.rpow_one]
    exact div_le_div_of_nonneg_left hY'.le (by positivity) hlow
  have hcq : 0 ≤ C * Q ^ (1 / 4000 : ℝ) := mul_nonneg hC (by positivity)
  have hsum :
      (good.card : ℝ) + (∑ i ∈ good, (length i : ℝ)) / Q ^ (1 / 250 : ℝ) ≤
        512 * Y ^ (76 / 100 : ℝ) + 128 * Y ^ (1 - 3 / 500 : ℝ) := by
    refine add_le_add hslices ?_
    calc
      _ ≤ (128 * Y) / Q ^ (1 / 250 : ℝ) := div_le_div_of_nonneg_right hintervals hQpow.le
      _ = 128 * (Y / Q ^ (1 / 250 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hYquot (by norm_num)
  have hfirst : Y ^ (1 / 2000 : ℝ) * Y ^ (76 / 100 : ℝ) ≤ Y ^ (1 - 1 / 200 : ℝ) := by
    rw [← Real.rpow_add hY']
    exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hsecond : Y ^ (1 / 2000 : ℝ) * Y ^ (1 - 3 / 500 : ℝ) ≤ Y ^ (1 - 1 / 200 : ℝ) := by
    rw [← Real.rpow_add hY']
    exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  calc
    (∑ i ∈ good, (count i : ℝ)) ≤
        ∑ i ∈ good, C * Q ^ (1 / 4000 : ℝ) * (1 + (length i : ℝ) / Q ^ (1 / 250 : ℝ)) :=
      sum_le_sum hcount
    _ = C * Q ^ (1 / 4000 : ℝ) *
        ((good.card : ℝ) + (∑ i ∈ good, (length i : ℝ)) / Q ^ (1 / 250 : ℝ)) := by
      rw [← mul_sum, sum_add_distrib, ← sum_div]
      simp
    _ ≤ C * Q ^ (1 / 4000 : ℝ) * (512 * Y ^ (76 / 100 : ℝ) + 128 * Y ^ (1 - 3 / 500 : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum hcq
    _ ≤ C * (2 * Y ^ (1 / 2000 : ℝ)) * (512 * Y ^ (76 / 100 : ℝ) + 128 * Y ^ (1 - 3 / 500 : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhigh hC) (by positivity)
    _ = C * (1024 * (Y ^ (1 / 2000 : ℝ) * Y ^ (76 / 100 : ℝ)) +
          256 * (Y ^ (1 / 2000 : ℝ) * Y ^ (1 - 3 / 500 : ℝ))) := by ring
    _ ≤ C * (1024 * Y ^ (1 - 1 / 200 : ℝ) + 256 * Y ^ (1 - 1 / 200 : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hfirst (by norm_num))
        (mul_le_mul_of_nonneg_left hsecond (by norm_num))) hC
    _ = _ := by ring

/-- Combining the two estimates yields the saving in Lemma C.4 for the changed
largest interval, before the fixed multiplicity factor in (C.23). -/
theorem sum_changed_interval_counts {ι : Type*} (good bad : Finset ι)
    (count length : ι → ℕ) {Y Q C : ℝ} (hY : 1 ≤ Y) (hC : 0 ≤ C)
    (hQlo : Y ^ (3 / 2 : ℝ) ≤ Q) (hQhi : Q ≤ 16 * Y ^ (2 : ℝ))
    (hgood : (good.card : ℝ) ≤ 512 * Y ^ (76 / 100 : ℝ))
    (hbad : (bad.card : ℝ) ≤ 8 * Y ^ (1 / 4 : ℝ))
    (hintervals : (∑ i ∈ good, (length i : ℝ)) ≤ 128 * Y)
    (hcount : ∀ i ∈ good, (count i : ℝ) ≤ C * Q ^ (1 / 4000 : ℝ) *
      (1 + (length i : ℝ) / Q ^ (1 / 250 : ℝ)))
    (hexceptional : ∀ i ∈ bad, (count i : ℝ) ≤ 20 * Y ^ (51 / 100 : ℝ)) :
    (∑ i ∈ good, (count i : ℝ)) + (∑ i ∈ bad, (count i : ℝ)) ≤
      (1280 * C + 160) * Y ^ (1 - 1 / 200 : ℝ) := by
  have h₁ := sum_ordinary_counts good count length hY hC hQlo hQhi hgood hintervals hcount
  have h₂ := sum_exceptional_counts bad count hY hbad hexceptional
  have hpow : Y ^ (76 / 100 : ℝ) ≤ Y ^ (1 - 1 / 200 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  calc
    _ ≤ 1280 * C * Y ^ (1 - 1 / 200 : ℝ) + 160 * Y ^ (76 / 100 : ℝ) := add_le_add h₁ h₂
    _ ≤ 1280 * C * Y ^ (1 - 1 / 200 : ℝ) + 160 * Y ^ (1 - 1 / 200 : ℝ) :=
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow (by norm_num)))
    _ = _ := by ring


end KcChangedInterval
