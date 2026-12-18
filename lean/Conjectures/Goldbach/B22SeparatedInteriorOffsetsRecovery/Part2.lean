import Conjectures.Goldbach.B22SeparatedInteriorOffsetsRecovery.Part1

section

open Finset
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

def b22PhysicalCutoff (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (1 / 48 : ℝ)⌋₊

/-- Remove physical addends with a large divisor shared with the target, or
with a square of a large integer. -/
def b22GoodPhysical (n m : ℕ) : Prop :=
  m.gcd n ≤ b22PhysicalCutoff n ∧ ∀ b > b22PhysicalCutoff n, ¬b ^ 2 ∣ m

def b22BadPhysicalSet (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun m => ¬b22GoodPhysical n m

theorem b22PhysicalCutoff_pos {n : ℕ} (hn : 1 ≤ n) : 0 < b22PhysicalCutoff n :=
  Nat.le_floor (Real.one_le_rpow (by exact_mod_cast hn) (by norm_num))

theorem b22PhysicalCutoff_le_self {n : ℕ} (hn : 1 ≤ n) : b22PhysicalCutoff n ≤ n :=
  Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))

theorem b22PhysicalCutoff_cube_le_cutoff {n : ℕ} (hn : 1 ≤ n) :
    b22PhysicalCutoff n ^ 3 ≤ cutoff n := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  apply Nat.le_floor
  push_cast
  calc
    _ ≤ ((n : ℝ) ^ (1 / 48 : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) 3
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num

theorem b22PhysicalCutoff_rpow_le_two_mul {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 / 48 : ℝ) ≤ 2 * (b22PhysicalCutoff n : ℝ) := by
  have h := Nat.lt_floor_add_one ((n : ℝ) ^ (1 / 48 : ℝ))
  have hOne : (1 : ℝ) ≤ (b22PhysicalCutoff n : ℝ) := by exact_mod_cast b22PhysicalCutoff_pos hn
  change (n : ℝ) ^ (1 / 48 : ℝ) < (b22PhysicalCutoff n : ℝ) + 1 at h
  linarith only [h, hOne]

theorem b22Atom_physical_mem_Icc {n : ℕ} {a : Atom} (ha : a ∈ atoms n .second) :
    a.physical ∈ Icc 1 n := by
  have hP := (mem_sigma.mp (mem_sigma.mp ha).2).1
  have hNonzero := (Nat.mem_divisors.mp (mem_filter.mp hP).1).2
  exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hNonzero,
    Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp ha).1)⟩

theorem b22Atom_short_pos {n : ℕ} {a : Atom} (ha : a ∈ atoms n .second) : 0 < a.short := by
  have h := (mem_filter.mp (mem_sigma.mp (mem_sigma.mp ha).2).1).2.1
  exact (Nat.zero_le _).trans_lt h

theorem card_multiples_in_Icc_le_div {n d : ℕ} (hd : 0 < d) :
    (((Icc 1 n).filter fun m => d ∣ m).card : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hCast : (↑(n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) :=
    (le_div_iff₀ hdR).2 (by exact_mod_cast Nat.div_mul_le_self n d)
  exact (show (((Icc 1 n).filter fun m => d ∣ m).card : ℝ) ≤ ↑(n / d : ℕ) by
    exact_mod_cast card_multiples_in_Icc_le d n hd).trans hCast

/-- The inverse-square tail above a positive integer telescopes. -/
theorem reciprocal_square_tail_le {Y n : ℕ} (hY : 0 < Y) (hYn : Y ≤ n) :
    (∑ b ∈ Ico (Y + 1) (n + 1), ((b : ℝ) ^ 2)⁻¹) ≤ (Y : ℝ)⁻¹ := by
  let f (b : ℕ) := ((b : ℝ) - 1)⁻¹
  have hStep (b : ℕ) (hb : b ∈ Ico (Y + 1) (n + 1)) :
      ((b : ℝ) ^ 2)⁻¹ ≤ f b - f (b + 1) := by
    have hB : (1 : ℝ) < b := by
      exact_mod_cast (show 1 < b by have := (mem_Ico.mp hb).1; omega)
    have hB0 : (0 : ℝ) < b := zero_lt_one.trans hB
    have hB1 : 0 < (b : ℝ) - 1 := sub_pos.mpr hB
    dsimp only [f]
    push_cast
    rw [show (b : ℝ) + 1 - 1 = b by ring]
    field_simp [hB0.ne', hB1.ne']
    nlinarith only [hB]
  calc
    _ ≤ ∑ b ∈ Ico (Y + 1) (n + 1), (f b - f (b + 1)) := sum_le_sum hStep
    _ = -(∑ b ∈ Ico (Y + 1) (n + 1), (f (b + 1) - f b)) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ = (Y : ℝ)⁻¹ - (n : ℝ)⁻¹ := by
      rw [sum_Ico_sub f (Nat.add_le_add_right hYn 1)]
      simp [f]
    _ ≤ _ := sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg _))

private theorem large_square_count_le {Y n : ℕ} (hY : 0 < Y) (hYn : Y ≤ n) :
    (((Icc 1 n).filter fun m => ∃ b > Y, b ^ 2 ∣ m).card : ℝ) ≤ (n : ℝ) / Y := by
  let I := Ico (Y + 1) (n + 1)
  let S (b : ℕ) := (Icc 1 n).filter fun m => b ^ 2 ∣ m
  have hSub : ((Icc 1 n).filter fun m => ∃ b > Y, b ^ 2 ∣ m) ⊆ I.biUnion S := by
    intro m hm
    obtain ⟨hmI, b, hb, hD⟩ := mem_filter.mp hm
    have hm0 := (mem_Icc.mp hmI).1
    have hb0 := (Nat.zero_le Y).trans_lt hb
    have hSquare := Nat.le_of_dvd hm0 hD
    have hle : b ≤ b ^ 2 := by
      have h := Nat.pow_le_pow_right hb0 (show 1 ≤ 2 by decide)
      simpa only [pow_one] using h
    have hbn : b ≤ n := hle.trans (hSquare.trans (mem_Icc.mp hmI).2)
    exact mem_biUnion.mpr ⟨b, mem_Ico.mpr ⟨hb, by omega⟩, mem_filter.mpr ⟨hmI, hD⟩⟩
  calc
    _ ≤ ∑ b ∈ I, ((S b).card : ℝ) := by exact_mod_cast (card_le_card hSub).trans card_biUnion_le
    _ ≤ ∑ b ∈ I, (n : ℝ) * (((b : ℝ) ^ 2)⁻¹) := by
      refine sum_le_sum fun b hb => ?_
      have hb0 : 0 < b := by have := (mem_Ico.mp hb).1; omega
      have h := card_multiples_in_Icc_le_div (n := n) (pow_pos hb0 2)
      simpa only [S, Nat.cast_pow, div_eq_mul_inv] using h
    _ = (n : ℝ) * ∑ b ∈ I, ((b : ℝ) ^ 2)⁻¹ := (mul_sum _ _ _).symm
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (reciprocal_square_tail_le hY hYn) (Nat.cast_nonneg _)

private theorem large_gcd_count_le {Y n : ℕ} (hY : 0 < Y) (hn : 1 ≤ n) :
    (((Icc 1 n).filter fun m => Y < m.gcd n).card : ℝ) ≤
      (n : ℝ) / Y * n.divisors.card := by
  let I := n.divisors.filter fun d => Y < d
  let S (d : ℕ) := (Icc 1 n).filter fun m => d ∣ m
  have hSub : ((Icc 1 n).filter fun m => Y < m.gcd n) ⊆ I.biUnion S := by
    intro m hm
    obtain ⟨hmI, hmG⟩ := mem_filter.mp hm
    exact mem_biUnion.mpr ⟨m.gcd n,
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right m n, by omega⟩, hmG⟩,
      mem_filter.mpr ⟨hmI, Nat.gcd_dvd_left m n⟩⟩
  have hYR : (0 : ℝ) < Y := by exact_mod_cast hY
  calc
    _ ≤ ∑ d ∈ I, ((S d).card : ℝ) := by exact_mod_cast (card_le_card hSub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ I, (n : ℝ) / Y := by
      refine sum_le_sum fun d hd => ?_
      have hD := (mem_filter.mp hd).2
      exact (card_multiples_in_Icc_le_div (n := n) ((Nat.zero_le _).trans_lt hD)).trans
        (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hYR (by exact_mod_cast hD.le))
    _ = (I.card : ℝ) * ((n : ℝ) / Y) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card (filter_subset _ _))
        (by positivity)

/-- The removed positive physical frequencies have the claimed reciprocal
density, with the actual divisor count of the target. -/
theorem b22BadPhysicalSet_card_le {n : ℕ} (hn : 1 ≤ n) :
    ((b22BadPhysicalSet n).card : ℝ) ≤
      (n : ℝ) * ((n.divisors.card : ℝ) + 1) / (b22PhysicalCutoff n : ℝ) := by
  let Y := b22PhysicalCutoff n
  let A := (Icc 1 n).filter fun m => Y < m.gcd n
  let B := (Icc 1 n).filter fun m => ∃ b > Y, b ^ 2 ∣ m
  have hSub : b22BadPhysicalSet n ⊆ A ∪ B := by
    intro m hm
    obtain ⟨hmI, hmN⟩ := mem_filter.mp hm
    by_cases hG : m.gcd n ≤ Y
    · have hBad : ∃ b > Y, b ^ 2 ∣ m := by
        by_contra! h
        exact hmN ⟨hG, h⟩
      exact mem_union_right _ (mem_filter.mpr ⟨hmI, hBad⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hmI, lt_of_not_ge hG⟩)
  have hCard : ((b22BadPhysicalSet n).card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
    exact_mod_cast (card_le_card hSub).trans (card_union_le A B)
  have hY : 0 < Y := b22PhysicalCutoff_pos hn
  calc
    _ ≤ _ := hCard
    _ ≤ (n : ℝ) / Y * n.divisors.card + (n : ℝ) / Y :=
      (add_le_add) (large_gcd_count_le hY hn) (large_square_count_le hY (b22PhysicalCutoff_le_self hn))
    _ = _ := by dsimp only [Y]; ring

def b22RestrictPhysical (P : ℕ → Prop) (u : ℕ → ℕ → ℝ) (a k : ℕ) : ℝ :=
  if P (a * k) then u a k else 0

def b22GoodVaughanRest (n : ℕ) : ℕ → ℕ → ℝ :=
  b22RestrictPhysical (b22GoodPhysical n) (b22VaughanRest n)

def b22GoodVaughanMark (n r : ℕ) : ℕ → ℕ → ℝ :=
  b22RestrictPhysical (b22GoodPhysical n) (b22VaughanMarkedRest n r)

def b22GoodPrimeMarks (n : ℕ) : Finset ℕ :=
  (Icc (cutoff n + 1) n).filter fun r => r.Prime ∧ ¬r ∣ n

/-- The physical cuts force every surviving Vaughan marker to be a true prime
above the original cutoff, coprime to the target and occurring once. -/
theorem b22GoodVaughanMark_support {n r : ℕ} {a : Atom}
    (hn : 1 ≤ n) (ha : a ∈ atoms n .second)
    (hMark : b22GoodVaughanMark n r a.short a.long ≠ 0) :
    r ∈ b22GoodPrimeMarks n ∧ r ∣ a.physical ∧ ¬r ^ 2 ∣ a.physical := by
  have hGood : b22GoodPhysical n a.physical := by
    by_contra hg
    exact hMark (by simp [b22GoodVaughanMark, b22RestrictPhysical, ← b22Atom_physical_eq_mul ha, hg])
  have hM : b22VaughanMarkedRest n r a.short a.long ≠ 0 := by
    simpa [b22GoodVaughanMark, b22RestrictPhysical, ← b22Atom_physical_eq_mul ha, hGood] using hMark
  have hDivMem : r ∈ a.long.divisors := by
    by_contra hd
    exact hM (by simp [b22VaughanMarkedRest, hd])
  have hrD := (Nat.mem_divisors.mp hDivMem).1
  have hrN := (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hDivMem).2) hrD).trans
    (b22Atom_long_le ha)
  have hrM : r ∣ a.physical := by
    rw [b22Atom_physical_eq_mul ha]
    exact dvd_mul_of_dvd_right hrD a.short
  have hrCut : b22SecondaryCutoff n a.short < r := by
    by_contra! h
    exact hM (b22VaughanMarkedRest_eq_zero_of_cutoff h)
  have hrLower := (b22PhysicalCutoff_cube_le_cutoff hn).trans_lt
    ((b22SecondaryCutoff_ge_cutoff hn (b22Atom_short_pos ha) (b22Atom_short_le_edgeTwo ha)).trans_lt hrCut)
  have hY0 := b22PhysicalCutoff_pos hn
  have hYleCube : b22PhysicalCutoff n ≤ b22PhysicalCutoff n ^ 3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hY0 (show 1 ≤ 3 by decide)
  have hYr := hYleCube.trans_lt hrLower
  have hNotN : ¬r ∣ n := by
    intro hd
    have hm0 : 0 < a.physical := (mem_Icc.mp (b22Atom_physical_mem_Icc ha)).1
    exact (not_le_of_gt hYr) ((Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n hm0) (Nat.dvd_gcd hrM hd)).trans hGood.1)
  have hLam : lambda r ≠ 0 := by
    intro h
    exact hM (by simp [b22VaughanMarkedRest, b22VaughanLambdaFactor_apply, h])
  have hPP : IsPrimePow r := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hLam
  have hPrime : r.Prime := by
    by_contra hNp
    obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff r).mp hPP
    have hk2 : 2 ≤ k := by
      by_contra! h
      have he : k = 1 := by omega
      have hpEq : p = r := by simpa [he] using hpk
      exact hNp (hpEq ▸ hp)
    let b := p ^ (k / 2)
    have hBadSq : b ^ 2 ∣ r := by
      rw [← hpk]
      dsimp only [b]
      rw [← pow_mul]
      exact Nat.pow_dvd_pow p (by omega)
    have hLarge : r ≤ b ^ 3 := by
      rw [← hpk]
      dsimp only [b]
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hp.pos (by omega)
    have hbY : b22PhysicalCutoff n < b := by
      by_contra! h
      exact (not_le_of_gt hrLower) (hLarge.trans (Nat.pow_le_pow_left h 3))
    exact hGood.2 b hbY (hBadSq.trans hrM)
  exact ⟨mem_filter.mpr ⟨mem_Icc.mpr
    ⟨by have := (b22SecondaryCutoff_ge_cutoff hn (b22Atom_short_pos ha) (b22Atom_short_le_edgeTwo ha)).trans_lt hrCut
        omega, hrN⟩, hPrime, hNotN⟩, hrM, hGood.2 r hYr⟩

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset

namespace B22SeparatedInteriorOffsetsRecoveryProof

/-- Rounding each endpoint separately changes their difference by less than one. -/
theorem floorDifference_error_lt_one (x y : ℝ) :
    |((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) - (x - y)| < 1 := by
  push_cast
  exact abs_lt.mpr ⟨by linarith [Int.floor_le y, Int.lt_floor_add_one x],
    by linarith [Int.floor_le x, Int.lt_floor_add_one y]⟩

/-- A gap in the real readings preserves a strict threshold under integer labels. -/
theorem floorDifference_strictCut_iff {x y t : ℝ} (hgap : 1 ≤ abs (|x - y| - t)) :
    ⌊t⌋ < |(⌊x⌋ - ⌊y⌋ : ℤ)| ↔ t < |x - y| := by
  rw [Int.floor_lt, Int.cast_abs]
  let z : ℝ := ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ)
  have hUpper : |z| - |x - y| < 1 :=
    (abs_sub_abs_le_abs_sub _ _).trans_lt (floorDifference_error_lt_one x y)
  have hLower : |x - y| - |z| < 1 := by
    refine (abs_sub_abs_le_abs_sub _ _).trans_lt ?_
    rw [abs_sub_comm]
    exact floorDifference_error_lt_one x y
  change t < |z| ↔ t < |x - y|
  constructor
  · intro h
    by_contra! hn
    rw [abs_of_nonpos (sub_nonpos.mpr hn)] at hgap
    linarith
  · intro h
    rw [abs_of_pos (sub_pos.mpr h)] at hgap
    linarith

/-- Moving the threshold between its adjacent readings preserves ties and
places it at least half the separation distance from every reading. -/
theorem finiteThreshold_with_margin (S : Finset ℝ) {δ t : ℝ}
    (hSep : ∀ x ∈ S, ∀ y ∈ S, x < y → δ ≤ y - x)
    (hLeft : ∃ x ∈ S, x ≤ t) (hRight : ∃ x ∈ S, t < x) :
    ∃ t' : ℝ, ∀ x ∈ S, (x ≤ t ↔ x ≤ t') ∧ δ / 2 ≤ |x - t'| := by
  let left := S.filter fun x => x ≤ t
  let right := S.filter fun x => t < x
  have hl : left.Nonempty := by simpa [left, Finset.Nonempty] using hLeft
  have hr : right.Nonempty := by simpa [right, Finset.Nonempty] using hRight
  let l := left.max' hl
  let r := right.min' hr
  have hlmem := mem_filter.mp (max'_mem left hl)
  have hrmem := mem_filter.mp (min'_mem right hr)
  have hGap : δ ≤ r - l := hSep l hlmem.1 r hrmem.1 (hlmem.2.trans_lt hrmem.2)
  refine ⟨(l + r) / 2, fun x hx => ?_⟩
  rcases le_or_gt x t with hx' | hx'
  · have hxl : x ≤ l := le_max' left x (mem_filter.mpr ⟨hx, hx'⟩)
    have hxmid : x ≤ (l + r) / 2 := by linarith
    refine ⟨iff_of_true hx' hxmid, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hxmid)]
    linarith
  · have hxr : r ≤ x := min'_le right x (mem_filter.mpr ⟨hx, hx'⟩)
    have hmid : (l + r) / 2 < x := by linarith
    refine ⟨iff_of_false hx'.not_ge hmid.not_ge, ?_⟩
    rw [abs_of_pos (sub_pos.mpr hmid)]
    linarith

/-- Distinct positive ratios with bounded numerator and denominator give
uniformly separated logarithmic readings. -/
theorem logRatio_sub_logRatio_ge {a b c d B : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (haB : a ≤ B) (hdB : d ≤ B) (hRatio : c * b < a * d) :
    1 / (B : ℝ) ^ 2 ≤ Real.log ((a : ℝ) / b) - Real.log ((c : ℝ) / d) := by
  let u := (a : ℝ) * d
  let v := (c : ℝ) * b
  have hu : 0 < u := mul_pos (by exact_mod_cast ha) (by exact_mod_cast hd)
  have hv : 0 < v := mul_pos (by exact_mod_cast hc) (by exact_mod_cast hb)
  have huB : u ≤ (B : ℝ) ^ 2 := by
    dsimp [u]
    exact_mod_cast (Nat.mul_le_mul haB hdB).trans_eq (pow_two B).symm
  have huv : v + 1 ≤ u := by
    dsimp [v, u]
    exact_mod_cast (show c * b + 1 ≤ a * d from hRatio)
  have hLogs : Real.log ((a : ℝ) / b) - Real.log ((c : ℝ) / d) = -Real.log (v / u) := by
    dsimp [v, u]
    rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    ring
  calc
    _ ≤ 1 / u := one_div_le_one_div_of_le hu huB
    _ ≤ (u - v) / u := div_le_div_of_nonneg_right (by linarith) hu.le
    _ = 1 - v / u := by rw [sub_div, div_self hu.ne']
    _ ≤ _ := by
      rw [hLogs]
      linarith [Real.log_le_sub_one_of_pos (div_pos hv hu)]

/-- A short-factor label at resolution finer than the gap between rational readings. -/
noncomputable def shortLogLabel (B a : ℕ) : ℤ :=
  ⌊(8 * (B : ℝ) ^ 2) * Real.log (a : ℝ)⌋

private theorem abs_log_ratio (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    |Real.log ((a : ℝ) / b)| = Real.log (((max a b : ℕ) : ℝ) / (min a b : ℕ)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rcases le_total b a with h | h
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg]
    exact Real.log_nonneg ((le_div_iff₀ hb').2 (by simpa only [one_mul, Nat.cast_le] using h))
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos]
    · rw [Real.log_div ha'.ne' hb'.ne', Real.log_div hb'.ne' ha'.ne']
      ring
    · exact Real.log_nonpos (div_nonneg ha'.le hb'.le)
        ((div_le_iff₀ hb').2 (by simpa only [one_mul, Nat.cast_le] using h))

/-- Uniform bounds for all labels in the original short-factor range. -/
theorem shortLogLabel_bounds {B a : ℕ} (ha : 1 ≤ a) (hB : a ≤ B) :
    0 ≤ shortLogLabel B a ∧ shortLogLabel B a ≤ shortLogLabel B B := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hB' : (a : ℝ) ≤ B := by exact_mod_cast hB
  exact ⟨Int.floor_nonneg.mpr (mul_nonneg (by positivity) (Real.log_nonneg ha')),
    Int.floor_mono (mul_le_mul_of_nonneg_left
      (Real.log_le_log (zero_lt_one.trans_le ha') hB') (by positivity))⟩

/-- An odd period with room for all signed differences of the short labels. -/
noncomputable def shortRatioModulus (B : ℕ) : ℕ :=
  4 * ((shortLogLabel B B).toNat + 1) + 1

instance (B : ℕ) : NeZero (shortRatioModulus B) := ⟨by unfold shortRatioModulus; omega⟩

theorem shortRatioModulus_properties {B : ℕ} (hB : 0 < B) :
    2 * shortLogLabel B B < (shortRatioModulus B : ℤ) ∧
      shortRatioModulus B % 2 = 1 ∧ 3 ≤ shortRatioModulus B := by
  have hD := (shortLogLabel_bounds hB le_rfl).1
  unfold shortRatioModulus
  omega

theorem shortRatioModulus_log_le {B : ℕ} (hB : 0 < B) :
    Real.log (shortRatioModulus B : ℝ) ≤ Real.log 37 + 3 * Real.log B := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hD := (shortLogLabel_bounds hB le_rfl).1
  have hDUpper : (shortLogLabel B B : ℝ) ≤ 8 * (B : ℝ) ^ 3 := calc
    _ ≤ 8 * (B : ℝ) ^ 2 * Real.log B := Int.floor_le _
    _ ≤ 8 * (B : ℝ) ^ 2 * (B : ℝ) :=
      mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hB').trans (by linarith)) (by positivity)
    _ = _ := by ring
  have hCast : ((shortLogLabel B B).toNat : ℝ) = (shortLogLabel B B : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hD
  have hPow : (1 : ℝ) ≤ (B : ℝ) ^ 3 := one_le_pow₀ hB1
  have hBound : (shortRatioModulus B : ℝ) ≤ 37 * (B : ℝ) ^ 3 := by
    unfold shortRatioModulus
    push_cast
    rw [hCast]
    linarith
  have hN : (0 : ℝ) < shortRatioModulus B := by exact_mod_cast NeZero.pos (shortRatioModulus B)
  apply (Real.log_le_log hN hBound).trans_eq
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hB'.ne'), Real.log_pow]
  norm_num

set_option maxHeartbeats 800000 in
/-- Every real threshold on the full short-factor grid is exactly an integer cut
on differences of one common set of labels. A threshold of `-1` admits every pair. -/
theorem shortLogLabel_realCut (B : ℕ) (hB : 0 < B) (s : ℝ) :
    ∃ d : ℤ, -1 ≤ d ∧ d ≤ shortLogLabel B B ∧
      ∀ a b : ℕ, 1 ≤ a → a ≤ B → 1 ≤ b → b ≤ B →
        (d < |shortLogLabel B a - shortLogLabel B b| ↔
          Real.exp s * ((min a b : ℕ) : ℝ) < ((max a b : ℕ) : ℝ)) := by
  classical
  let S := Icc 1 B ×ˢ Icc 1 B
  let reading : ℕ × ℕ → ℝ := fun p => |Real.log ((p.1 : ℝ) / p.2)|
  let R := S.image reading
  let K : ℝ := 8 * (B : ℝ) ^ 2
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hK : 0 < K := by dsimp [K]; positivity
  have hD : 0 ≤ shortLogLabel B B := (shortLogLabel_bounds hB le_rfl).1
  have hmem (a b : ℕ) (ha : 1 ≤ a) (haB : a ≤ B) (hb : 1 ≤ b) (hbB : b ≤ B) :
      reading (a, b) ∈ R :=
    mem_image_of_mem reading (mem_product.mpr ⟨mem_Icc.mpr ⟨ha, haB⟩, mem_Icc.mpr ⟨hb, hbB⟩⟩)
  have hReal (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
      s < reading (a, b) ↔ Real.exp s * ((min a b : ℕ) : ℝ) < ((max a b : ℕ) : ℝ) := by
    have hm : (0 : ℝ) < (min a b : ℕ) := by exact_mod_cast lt_min ha hb
    have hM : (0 : ℝ) < (max a b : ℕ) := by exact_mod_cast ha.trans (le_max_left a b)
    change s < |Real.log ((a : ℝ) / b)| ↔ _
    rw [abs_log_ratio a b ha hb, ← lt_div_iff₀ hm]
    exact Real.exp_lt_exp.symm.trans (by rw [Real.exp_log (div_pos hM hm)])
  have hRange : ∀ x ∈ R, 0 ≤ x ∧ x ≤ Real.log B := by
    intro x hx
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨ha, haB⟩, ⟨hb, hbB⟩⟩ :=
      (mem_product.mp hp).imp (fun h => mem_Icc.mp h) (fun h => mem_Icc.mp h)
    refine ⟨abs_nonneg _, ?_⟩
    have hm : (1 : ℝ) ≤ (min a b : ℕ) := by exact_mod_cast le_min ha hb
    have hM : (0 : ℝ) < (max a b : ℕ) := by exact_mod_cast ha.trans (le_max_left a b)
    have hMB : ((max a b : ℕ) : ℝ) ≤ B := by exact_mod_cast max_le haB hbB
    change |Real.log ((a : ℝ) / b)| ≤ _
    rw [abs_log_ratio a b ha hb]
    exact Real.log_le_log (div_pos hM (by positivity))
      ((div_le_self hM.le hm).trans hMB)
  have hSep : ∀ x ∈ R, ∀ y ∈ R, x < y → 1 / (B : ℝ) ^ 2 ≤ y - x := by
    intro x hx y hy hxy
    obtain ⟨⟨a, b⟩, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨⟨c, e⟩, hq, rfl⟩ := mem_image.mp hy
    obtain ⟨⟨ha, haB⟩, ⟨hb, hbB⟩⟩ :=
      (mem_product.mp hp).imp (fun h => mem_Icc.mp h) (fun h => mem_Icc.mp h)
    obtain ⟨⟨hc, hcB⟩, ⟨he, heB⟩⟩ :=
      (mem_product.mp hq).imp (fun h => mem_Icc.mp h) (fun h => mem_Icc.mp h)
    change |Real.log ((a : ℝ) / b)| < |Real.log ((c : ℝ) / e)| at hxy
    rw [abs_log_ratio a b ha hb, abs_log_ratio c e hc he] at hxy
    have hLowPos : (0 : ℝ) < (min a b : ℕ) := by exact_mod_cast lt_min ha hb
    have hHighPos : (0 : ℝ) < (min c e : ℕ) := by exact_mod_cast lt_min hc he
    have haPos : (0 : ℝ) < (max a b : ℕ) := by exact_mod_cast ha.trans (le_max_left a b)
    have hcPos : (0 : ℝ) < (max c e : ℕ) := by exact_mod_cast hc.trans (le_max_left c e)
    have hRat := (Real.log_lt_log_iff (div_pos haPos hLowPos) (div_pos hcPos hHighPos)).mp hxy
    have hCross := (div_lt_div_iff₀ hLowPos hHighPos).mp hRat
    change 1 / (B : ℝ) ^ 2 ≤ |Real.log ((c : ℝ) / e)| - |Real.log ((a : ℝ) / b)|
    rw [abs_log_ratio a b ha hb, abs_log_ratio c e hc he]
    exact logRatio_sub_logRatio_ge (hc.trans (le_max_left c e)) (lt_min hc he)
      (ha.trans (le_max_left a b)) (lt_min ha hb) (max_le hcB heB) (le_trans (min_le_left a b) haB)
      (by exact_mod_cast hCross)
  by_cases hL : ∃ x ∈ R, x ≤ s
  · by_cases hR : ∃ x ∈ R, s < x
    · obtain ⟨t, ht⟩ := finiteThreshold_with_margin R hSep hL hR
      obtain ⟨l, hl, hl'⟩ := hL
      obtain ⟨r, hr, hr'⟩ := hR
      have htB : t ≤ Real.log B := (lt_of_not_ge (fun h => hr'.not_ge ((ht r hr).1.mpr h))).le.trans
        (hRange r hr).2
      refine ⟨⌊K * t⌋, ?_, Int.floor_mono (mul_le_mul_of_nonneg_left htB hK.le), ?_⟩
      · have ht0 := (hRange l hl).1.trans ((ht l hl).1.mp hl')
        exact (by omega : (-1 : ℤ) ≤ 0).trans (Int.floor_nonneg.mpr (mul_nonneg hK.le ht0))
      · intro a b ha haB hb hbB
        have hT := ht _ (hmem a b ha haB hb hbB)
        have hscaled : |K * Real.log (a : ℝ) - K * Real.log (b : ℝ)| = K * reading (a, b) := by
          change _ = K * |Real.log ((a : ℝ) / b)|
          rw [← mul_sub, abs_mul, abs_of_pos hK, Real.log_div (by positivity) (by positivity)]
        have hgap : 1 ≤ abs (|K * Real.log (a : ℝ) - K * Real.log (b : ℝ)| - K * t) := by
          rw [hscaled, ← mul_sub, abs_mul, abs_of_pos hK]
          refine le_trans ?_ (mul_le_mul_of_nonneg_left hT.2 hK.le)
          dsimp [K]
          field_simp [hB'.ne']
          norm_num
        change ⌊K * t⌋ < |(⌊K * Real.log (a : ℝ)⌋ - ⌊K * Real.log (b : ℝ)⌋ : ℤ)| ↔ _
        rw [floorDifference_strictCut_iff hgap, hscaled, mul_lt_mul_iff_right₀ hK, ← hReal a b ha hb]
        simpa only [not_le] using hT.1.not.symm
    · refine ⟨shortLogLabel B B, (by omega), le_rfl, ?_⟩
      intro a b ha haB hb hbB
      have ha' := shortLogLabel_bounds ha haB
      have hb' := shortLogLabel_bounds hb hbB
      have hab : |shortLogLabel B a - shortLogLabel B b| ≤ shortLogLabel B B := abs_le.mpr
        ⟨by omega, by omega⟩
      exact iff_of_false hab.not_gt (fun h => hR ⟨_, hmem _ _ ha haB hb hbB, (hReal _ _ ha hb).mpr h⟩)
  · refine ⟨-1, le_rfl, by omega, ?_⟩
    intro a b ha haB hb hbB
    rw [← hReal a b ha hb]
    exact iff_of_true ((by omega : (-1 : ℤ) < 0).trans_le (abs_nonneg _))
      (lt_of_not_ge fun h => hL ⟨_, hmem _ _ ha haB hb hbB, h⟩)

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

variable {N : ℕ} [NeZero N]

/-- Normalize the discrete Fourier coefficients so inversion is a sum of characters. -/
def normalizedDFT (f : ZMod N → ℂ) (k : ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * ZMod.dft f k

theorem normalizedDFT_sub (f : ZMod N → ℂ) (a b : ZMod N) :
    f (a - b) = ∑ k : ZMod N, normalizedDFT f k *
      ZMod.stdAddChar (k * a) * ZMod.stdAddChar (-(k * b)) := by
  have h := congrFun (ZMod.dft.symm_apply_apply f) (a - b)
  rw [ZMod.invDFT_apply] at h
  rw [← h]
  simp only [smul_eq_mul, mul_sum, normalizedDFT]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
  ring

/-- The indicator of the part outside the centered interval `[-d,d]`. -/
def centeredShortCut (d : ℤ) (x : ZMod N) : ℂ :=
  if d < |x.valMinAbs| then 1 else 0

/-- A single envelope for all centered cuts at this modulus. -/
def centeredCutEnvelope (k : ZMod N) : ℝ :=
  if k.valMinAbs = 0 then 1 else 1 / (2 * |(k.valMinAbs : ℝ)|)

omit [NeZero N] in
theorem centeredCutEnvelope_nonneg (k : ZMod N) : 0 ≤ centeredCutEnvelope k := by
  unfold centeredCutEnvelope
  split_ifs <;> positivity

private theorem sum_centeredInterval {A : Type*} [AddCommMonoid A]
    (f : ZMod N → A) {d : ℤ} (hd : 2 * d < (N : ℤ)) :
    ∑ x : ZMod N, (if |x.valMinAbs| ≤ d then f x else 0) =
      ∑ x ∈ Icc (-d) d, f (x : ZMod N) := by
  classical
  rw [← sum_filter]
  refine sum_bij (fun x _ => x.valMinAbs) ?_ ?_ ?_ ?_
  · intro x hx
    exact mem_Icc.mpr (abs_le.mp (mem_filter.mp hx).2)
  · exact fun _ _ _ _ h => ZMod.injective_valMinAbs h
  · intro x hx
    obtain ⟨hl, hu⟩ := mem_Icc.mp hx
    have hv : (x : ZMod N).valMinAbs = x := (ZMod.valMinAbs_spec _ _).2
      ⟨rfl, ⟨by omega, by omega⟩⟩
    refine ⟨(x : ZMod N), mem_filter.mpr ⟨mem_univ _, ?_⟩, hv⟩
    rw [hv]
    exact abs_le.mpr ⟨hl, hu⟩
  · intro x _
    rw [ZMod.coe_valMinAbs]

private theorem norm_stdAddChar (x : ZMod N) : ‖ZMod.stdAddChar x‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  simp

private theorem centeredInterval_geometric (d : ℤ) (k : ZMod N) :
    ∑ x ∈ Icc (-d) d, ZMod.stdAddChar (-( (x : ZMod N) * k)) =
      ZMod.stdAddChar ((d : ZMod N) * k) *
        ∑ j ∈ range (2 * d + 1).toNat, (ZMod.stdAddChar (-k)) ^ j := by
  rw [mul_sum]
  symm
  refine sum_bij (fun j _ => (j : ℤ) - d) ?_ ?_ ?_ ?_
  · intro j hj
    have hj' := mem_range.mp hj
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ hij
    omega
  · intro x hx
    obtain ⟨hl, hu⟩ := mem_Icc.mp hx
    exact ⟨(x + d).toNat, mem_range.mpr (by omega), by omega⟩
  · intro j _
    rw [← (ZMod.stdAddChar (N := N)).map_nsmul_eq_pow, nsmul_eq_mul,
      ← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring

private theorem centeredCut_dft_mul_chord_le {d : ℤ} (hd : 2 * d < (N : ℤ))
    {k : ZMod N} (hk : k ≠ 0) :
    ‖ZMod.dft (centeredShortCut d) k‖ * ‖ZMod.stdAddChar (-k) - 1‖ ≤ 2 := by
  have hZero : ∑ x : ZMod N, ZMod.stdAddChar (-(x * k)) = 0 := by
    simp only [mul_comm _ k, ← neg_mul]
    exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N (neg_ne_zero.mpr hk))
  have hCut : ZMod.dft (centeredShortCut d) k =
      -(∑ x ∈ Icc (-d) d, ZMod.stdAddChar (-( (x : ZMod N) * k))) := by
    rw [ZMod.dft_apply]
    calc
      _ = ∑ x : ZMod N, (ZMod.stdAddChar (-(x * k)) -
          if |x.valMinAbs| ≤ d then ZMod.stdAddChar (-(x * k)) else 0) := by
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : |x.valMinAbs| ≤ d
        · simp [centeredShortCut, hx, not_lt_of_ge hx]
        · simp [centeredShortCut, hx, lt_of_not_ge hx]
      _ = _ := by rw [sum_sub_distrib, hZero, zero_sub, sum_centeredInterval _ hd]
  rw [hCut, norm_neg, centeredInterval_geometric, norm_mul, norm_stdAddChar, one_mul, ← norm_mul,
    geom_sum_mul]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_pow, norm_stdAddChar, one_pow, norm_one]; norm_num)

private theorem stdAddChar_chord_lower (k : ZMod N) :
    4 * |(k.valMinAbs : ℝ)| / (N : ℝ) ≤ ‖ZMod.stdAddChar k - 1‖ := by
  let u : ℝ := k.valMinAbs
  let r : ℝ := Real.pi * u / N
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hPos : u * 2 ≤ (N : ℝ) := by
    dsimp only [u]
    exact_mod_cast (ZMod.valMinAbs_mem_Ioc k).2
  have hNeg : -(N : ℝ) < u * 2 := by
    dsimp only [u]
    exact_mod_cast (ZMod.valMinAbs_mem_Ioc k).1
  have hU : |u| ≤ (N : ℝ) / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hr : |r| ≤ Real.pi / 2 := by
    dsimp [r]
    rw [abs_div, abs_mul, abs_of_pos hN, abs_of_pos Real.pi_pos]
    exact (div_le_iff₀ hN).2 (by
      have h := mul_le_mul_of_nonneg_left hU Real.pi_pos.le
      linarith only [h, (show Real.pi * (↑N / 2) = Real.pi / 2 * ↑N by ring)])
  have hExp : ZMod.stdAddChar k = Complex.exp (Complex.I * ((2 * r : ℝ) : ℂ)) := by
    calc
      _ = ZMod.stdAddChar (k.valMinAbs : ZMod N) := by rw [ZMod.coe_valMinAbs]
      _ = _ := by
        rw [ZMod.stdAddChar_coe]
        congr 1
        dsimp [r, u]
        push_cast
        ring
  have hSin := Real.mul_abs_le_abs_sin hr
  rw [hExp, Complex.norm_exp_I_mul_ofReal_sub_one, mul_div_cancel_left₀ _ (by norm_num),
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    _ = 2 * (2 / Real.pi * |r|) := by
      dsimp [r, u]
      rw [abs_div, abs_mul, abs_of_pos hN, abs_of_pos Real.pi_pos]
      field_simp [Real.pi_ne_zero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hSin (by norm_num)

theorem normalizedDFT_centeredShortCut_le {d : ℤ} (hd : 2 * d < (N : ℤ)) (k : ZMod N) :
    ‖normalizedDFT (centeredShortCut d) k‖ ≤ centeredCutEnvelope k := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast NeZero.pos N
  by_cases hk : k = 0
  · subst k
    rw [centeredCutEnvelope, ZMod.valMinAbs_zero, ite_eq_left rfl, normalizedDFT, norm_mul,
      norm_inv, Complex.norm_natCast, ZMod.dft_apply_zero]
    have hSum : ‖∑ x : ZMod N, centeredShortCut d x‖ ≤ N := by
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _x : ZMod N, (1 : ℝ) := by
          refine sum_le_sum fun x _ => ?_
          unfold centeredShortCut
          split_ifs <;> simp
        _ = _ := by simp
    exact (mul_le_mul_of_nonneg_left hSum (inv_nonneg.mpr hN.le)).trans_eq
      (inv_mul_cancel₀ hN.ne')
  · have hval : k.valMinAbs ≠ 0 := fun h => hk (ZMod.valMinAbs_inj.mp (by simpa using h))
    have hD : 0 < |(k.valMinAbs : ℝ)| := abs_pos.mpr (by exact_mod_cast hval)
    have hChord := stdAddChar_chord_lower (-k)
    have hAbs : |((-k).valMinAbs : ℝ)| = |(k.valMinAbs : ℝ)| := by
      simp only [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ZMod.natAbs_valMinAbs_neg]
    rw [hAbs] at hChord
    have hProd := centeredCut_dft_mul_chord_le hd hk
    have hDft := (le_div_iff₀ (show 0 < 4 * |(k.valMinAbs : ℝ)| / (N : ℝ) by positivity)).2
      ((mul_le_mul_of_nonneg_left hChord (norm_nonneg _)).trans hProd)
    rw [centeredCutEnvelope, ite_eq_right hval, normalizedDFT, norm_mul, norm_inv, Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left hDft (inv_nonneg.mpr hN.le)).trans_eq ?_
    field_simp [hD.ne', hN.ne']
    ring

private theorem sum_symmetric_integer_interval (M : ℕ) (f : ℤ → ℝ) :
    (∑ i ∈ Icc (-(M : ℤ)) (M : ℤ), f i) =
      f 0 + ∑ j ∈ Icc 1 M, (f (j : ℤ) + f (-(j : ℤ))) := by
  let P : Finset ℤ := Icc 1 (M : ℤ)
  let Q := P.map (Equiv.neg ℤ).toEmbedding
  have memQ (i : ℤ) : i ∈ Q ↔ -i ∈ P := by
    change i ∈ P.map (Equiv.neg ℤ).toEmbedding ↔ _
    rw [mem_map]
    constructor
    · rintro ⟨j, hj, heq⟩
      change -j = i at heq
      rwa [show -i = j by omega]
    · exact fun hi => ⟨-i, hi, neg_neg i⟩
  have hSplit : Icc (-(M : ℤ)) (M : ℤ) = insert 0 (P ∪ Q) := by
    ext i
    simp only [mem_insert, mem_union, memQ, P, mem_Icc]
    have hM : (0 : ℤ) ≤ M := by positivity
    omega
  have hZero : (0 : ℤ) ∉ P ∪ Q := by
    simp [memQ, P]
  have hDisjoint : Disjoint P Q := disjoint_left.mpr fun i hi hj => by
    have hi' := (mem_Icc.mp hi).1
    have hj' := (mem_Icc.mp ((memQ i).mp hj)).1
    omega
  have hCast :
      (∑ j ∈ Icc 1 M, (f (j : ℤ) + f (-(j : ℤ)))) = ∑ i ∈ P, (f i + f (-i)) := by
    refine sum_bij (fun j _ => (j : ℤ)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      obtain ⟨hl, hr⟩ := mem_Icc.mp hj
      exact mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
    · exact fun _ _ _ _ h => Int.ofNat_inj.mp h
    · intro i hi
      obtain ⟨hl, hr⟩ := mem_Icc.mp hi
      exact ⟨i.toNat, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  rw [hSplit, sum_insert hZero, sum_union hDisjoint, hCast, sum_add_distrib]
  simp only [Q, sum_map, Equiv.toEmbedding_apply, Equiv.neg_apply]

/-- The common envelope has logarithmic mass. The modulus used by the short-factor
labels is odd, so every centered integer up to its half-range occurs exactly once. -/
theorem centeredCutEnvelope_sum_le (hOdd : N % 2 = 1) (hN : 3 ≤ N) :
    ∑ k : ZMod N, centeredCutEnvelope k ≤ 2 + Real.log N := by
  let M := N / 2
  let f : ℤ → ℝ := fun j => if j = 0 then 1 else 1 / (2 * |(j : ℝ)|)
  have hMN : 2 * (M : ℤ) < (N : ℤ) := by dsimp [M]; omega
  have hFull (x : ZMod N) : |x.valMinAbs| ≤ (M : ℤ) := by
    have h : (x.valMinAbs.natAbs : ℤ) ≤ (M : ℤ) := by
      exact_mod_cast ZMod.natAbs_valMinAbs_le x
    simpa only [Int.natCast_natAbs] using h
  have hExpand : (∑ k : ZMod N, centeredCutEnvelope k) = ∑ j ∈ Icc (-(M : ℤ)) (M : ℤ), f j := by
    calc
      _ = ∑ j ∈ Icc (-(M : ℤ)) (M : ℤ), centeredCutEnvelope (j : ZMod N) := by
        simpa only [hFull, ite_true] using sum_centeredInterval centeredCutEnvelope hMN
      _ = _ := by
        refine sum_congr rfl fun j hj => ?_
        obtain ⟨hl, hr⟩ := mem_Icc.mp hj
        have hv : (j : ZMod N).valMinAbs = j := (ZMod.valMinAbs_spec _ _).2
          ⟨rfl, ⟨by omega, by omega⟩⟩
        rw [centeredCutEnvelope, hv]
  have hPair (j : ℕ) (hj : j ∈ Icc 1 M) :
      f (j : ℤ) + f (-(j : ℤ)) = (j : ℝ)⁻¹ := by
    have hj' := (mem_Icc.mp hj).1
    have hj0 : (j : ℤ) ≠ 0 := by omega
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj'
    simp only [f, hj0, neg_eq_zero, ite_false, Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg hjR.le]
    field_simp
    ring
  have hM : 0 < M := by dsimp [M]; omega
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hML : Real.log M ≤ Real.log N := Real.log_le_log hM'
    (by exact_mod_cast (Nat.div_le_self N 2))
  have hH : (∑ j ∈ Icc 1 M, (j : ℝ)⁻¹) ≤ 1 + Real.log M := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
      harmonic_le_one_add_log M
  rw [hExpand, sum_symmetric_integer_interval, show f 0 = 1 by simp [f],
    sum_congr rfl hPair]
  linarith only [hH, hML]

open scoped Classical in
/-- A sharp ratio cutoff factors exactly into fixed phases on the two coordinates.
The coefficient envelope is independent of the real threshold. -/
theorem shortLogLabel_fourierCut (B : ℕ) (hB : 0 < B) (s : ℝ)
    (hN : 2 * shortLogLabel B B < (N : ℤ)) :
    ∃ c : ZMod N → ℂ, (∀ k, ‖c k‖ ≤ centeredCutEnvelope k) ∧
      ∀ a b : ℕ, 1 ≤ a → a ≤ B → 1 ≤ b → b ≤ B →
        (if Real.exp s * min (a : ℝ) b < max (a : ℝ) b then (1 : ℂ) else 0) =
          ∑ k : ZMod N, c k * ZMod.stdAddChar (k * (shortLogLabel B a : ZMod N)) *
            ZMod.stdAddChar (-(k * (shortLogLabel B b : ZMod N))) := by
  obtain ⟨d, _, hd, hcut⟩ := shortLogLabel_realCut B hB s
  refine ⟨normalizedDFT (centeredShortCut d), normalizedDFT_centeredShortCut_le (by omega), ?_⟩
  intro a b ha haB hb hbB
  have ha' := shortLogLabel_bounds ha haB
  have hb' := shortLogLabel_bounds hb hbB
  let z := shortLogLabel B a - shortLogLabel B b
  have hz : (z : ZMod N).valMinAbs = z := (ZMod.valMinAbs_spec _ _).2
    ⟨rfl, ⟨by dsimp [z]; omega, by dsimp [z]; omega⟩⟩
  have hCondition : (Real.exp s * min (a : ℝ) b < max (a : ℝ) b) ↔ d < |z| := by
    simpa only [Nat.cast_min, Nat.cast_max, z] using (hcut a b ha haB hb hbB).symm
  rw [← normalizedDFT_sub, ← Int.cast_sub]
  change _ = centeredShortCut d (z : ZMod N)
  simp only [hCondition, centeredShortCut, hz]

/-- A logarithmic common envelope at the uniform short-label modulus. -/
theorem shortRatioEnvelope_sum_le (B : ℕ) (hB : 0 < B) :
    ∑ k : ZMod (shortRatioModulus B), centeredCutEnvelope k ≤ 2 + Real.log 37 + 3 * Real.log B := by
  have hMod := shortRatioModulus_properties hB
  exact (centeredCutEnvelope_sum_le hMod.2.1 hMod.2.2).trans (by
    linarith only [shortRatioModulus_log_le hB])

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset MeasureTheory Set

namespace B22SeparatedInteriorOffsetsRecoveryProof

/-- A uniform finite cover transfers targetwise coefficients to the second moments
of a common collection of coefficients. Each target may choose different terms. -/
theorem varyingTargetEnergy_le {ι κ : Type*}
    (T : Finset ι) (boxes : Finset κ) (use : ι → Finset κ) (limit : ℕ)
    (F : ι → ℂ) (coeff : κ → ι → ℂ) (w : ι → κ → ℂ) (mass : κ → ℝ)
    (hSub : ∀ n ∈ T, use n ⊆ boxes)
    (hSize : ∀ n ∈ T, (use n).card ≤ limit)
    (hWeight : ∀ n ∈ T, ∀ k ∈ use n, ‖w n k‖ ≤ 1)
    (hF : ∀ n ∈ T, F n = ∑ k ∈ use n, w n k * coeff k n)
    (hMass : ∀ k ∈ boxes, ∑ n ∈ T, ‖coeff k n‖ ^ 2 ≤ mass k) :
    ∑ n ∈ T, ‖F n‖ ^ 2 ≤ (limit : ℝ) * ∑ k ∈ boxes, mass k := by
  calc
    _ ≤ ∑ n ∈ T, (limit : ℝ) * ∑ k ∈ boxes, ‖coeff k n‖ ^ 2 := by
      refine sum_le_sum fun n hn => ?_
      have hNorm : ‖F n‖ ≤ ∑ k ∈ use n, ‖coeff k n‖ := by
        rw [hF n hn]
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hWeight n hn k hk)
      have hCauchy := sum_mul_sq_le_sq_mul_sq (use n) (fun _ => (1 : ℝ)) (fun k => ‖coeff k n‖)
      have hSize' : ((use n).card : ℝ) ≤ limit := by exact_mod_cast hSize n hn
      calc
        _ ≤ (∑ k ∈ use n, ‖coeff k n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hNorm 2
        _ ≤ ((use n).card : ℝ) * ∑ k ∈ use n, ‖coeff k n‖ ^ 2 := by simpa using hCauchy
        _ ≤ _ := mul_le_mul hSize'
          (sum_le_sum_of_subset_of_nonneg (hSub n hn) (fun k _ _ => sq_nonneg ‖coeff k n‖))
          (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    _ = (limit : ℝ) * ∑ k ∈ boxes, ∑ n ∈ T, ‖coeff k n‖ ^ 2 := by
      rw [← mul_sum, sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum hMass) (Nat.cast_nonneg _)

/-- Bessel's inequality after a target-dependent choice from a fixed family of functions. -/
theorem varyingFourierTargetEnergy_le {κ : Type*}
    (T : Finset ℤ) (boxes : Finset κ) (use : ℤ → Finset κ) (limit : ℕ)
    (F : ℤ → ℂ) (g : κ → ℝ → ℂ) (w : ℤ → κ → ℂ)
    (hSub : ∀ n ∈ T, use n ⊆ boxes)
    (hSize : ∀ n ∈ T, (use n).card ≤ limit)
    (hWeight : ∀ n ∈ T, ∀ k ∈ use n, ‖w n k‖ ≤ 1)
    (hF : ∀ n ∈ T, F n =
      ∑ k ∈ use n, w n k * fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (g k) n)
    (hL2 : ∀ k ∈ boxes, MemLp (g k) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    ∑ n ∈ T, ‖F n‖ ^ 2 ≤
      (limit : ℝ) * ∑ k ∈ boxes, ∫ t in (0 : ℝ)..1, ‖g k t‖ ^ 2 := by
  refine varyingTargetEnergy_le T boxes use limit F
    (fun k => fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (g k)) w
    (fun k => ∫ t in (0 : ℝ)..1, ‖g k t‖ ^ 2) hSub hSize hWeight hF ?_
  intro k hk
  have hParseval := hasSum_sq_fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (hL2 k hk)
  exact (hParseval.summable.sum_le_tsum T (fun i _ => sq_nonneg _)).trans_eq
    (by simpa using hParseval.tsum_eq)

/-- A common absolute envelope allows the Fourier coefficients of the cutoff to
vary with the target, at the cost of the square of the envelope's mass. -/
theorem varyingWeightedTargetEnergy_le {ι κ : Type*}
    (T : Finset ι) (frequencies : Finset κ) (F : ι → ℂ)
    (coeff w : ι → κ → ℂ) (envelope : κ → ℝ) (budget : ℝ)
    (hWeight : ∀ n ∈ T, ∀ k ∈ frequencies, ‖w n k‖ ≤ envelope k)
    (hEnvelope : ∀ k ∈ frequencies, 0 ≤ envelope k)
    (hF : ∀ n ∈ T, F n = ∑ k ∈ frequencies, w n k * coeff n k)
    (hBudget : ∀ k ∈ frequencies, ∑ n ∈ T, ‖coeff n k‖ ^ 2 ≤ budget) :
    ∑ n ∈ T, ‖F n‖ ^ 2 ≤ (∑ k ∈ frequencies, envelope k) ^ 2 * budget := by
  let W := ∑ k ∈ frequencies, envelope k
  have hW : 0 ≤ W := sum_nonneg hEnvelope
  have hLocal (n : ι) (hn : n ∈ T) :
      ‖F n‖ ^ 2 ≤ W * ∑ k ∈ frequencies, envelope k * ‖coeff n k‖ ^ 2 := by
    have hNorm : ‖F n‖ ≤ ∑ k ∈ frequencies, envelope k * ‖coeff n k‖ := by
      rw [hF n hn]
      refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hWeight n hn k hk) (norm_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans ?_
    exact sum_sq_le_sum_mul_sum_of_sq_le_mul frequencies hEnvelope
      (fun k hk => mul_nonneg (hEnvelope k hk) (sq_nonneg _)) fun k _ => by
        rw [mul_pow]
        ring_nf
        exact le_rfl
  calc
    _ ≤ ∑ n ∈ T, W * ∑ k ∈ frequencies, envelope k * ‖coeff n k‖ ^ 2 := sum_le_sum hLocal
    _ = W * ∑ k ∈ frequencies, envelope k * ∑ n ∈ T, ‖coeff n k‖ ^ 2 := by
      rw [← mul_sum, sum_comm]
      congr 1
      exact sum_congr rfl fun k _ => (mul_sum ..).symm
    _ ≤ W * ∑ k ∈ frequencies, envelope k * budget :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (hBudget k hk) (hEnvelope k hk)) hW
    _ = _ := by rw [← sum_mul, ← mul_assoc, ← pow_two]

/-- An energy budget bounds the number of targets exceeding a fixed threshold. -/
theorem count_large_targets_mul_sq_le {ι : Type*} (T : Finset ι) (F : ι → ℂ)
    {threshold : ℝ} (hThreshold : 0 ≤ threshold) :
    ((T.filter fun n => threshold ≤ ‖F n‖).card : ℝ) * threshold ^ 2 ≤
      ∑ n ∈ T, ‖F n‖ ^ 2 := by
  let S := T.filter fun n => threshold ≤ ‖F n‖
  calc
    _ = ∑ _n ∈ S, threshold ^ 2 := by simp [S, sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ S, ‖F n‖ ^ 2 := by
      exact sum_le_sum fun n hn => pow_le_pow_left₀ hThreshold (mem_filter.mp hn).2 2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)

/-- The quantitative exception bound obtained from an `X ^ (8 / 3)` budget. -/
theorem count_large_targets_le_of_eightThirds_energy {ι : Type*} (T : Finset ι) (F : ι → ℂ)
    {X L C : ℝ} (K J : ℕ) (hX : 0 < X) (hL : 0 < L)
    (hEnergy : ∑ n ∈ T, ‖F n‖ ^ 2 ≤ C * X ^ (8 / 3 : ℝ) * L ^ K) :
    ((T.filter fun n => X / L ^ J ≤ ‖F n‖).card : ℝ) ≤
      C * X ^ (2 / 3 : ℝ) * L ^ (K + 2 * J) := by
  have hcut : 0 < X / L ^ J := div_pos hX (pow_pos hL J)
  have hExp : X ^ (8 / 3 : ℝ) = X ^ (2 / 3 : ℝ) * X ^ 2 := by
    rw [← Real.rpow_natCast X 2, ← Real.rpow_add hX]
    norm_num
  have hLog : L ^ (2 * J) = (L ^ J) ^ 2 := by rw [mul_comm 2 J, pow_mul]
  apply (mul_le_mul_iff_left₀ (pow_pos hcut 2)).mp
  calc
    _ ≤ C * X ^ (8 / 3 : ℝ) * L ^ K :=
      (count_large_targets_mul_sq_le T F hcut.le).trans hEnergy
    _ = (C * X ^ (2 / 3 : ℝ) * L ^ (K + 2 * J)) * (X / L ^ J) ^ 2 := by
      rw [hExp, pow_add, hLog, div_pow]
      field_simp

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

variable {N : ℕ} [NeZero N]

/-- Fixed short-factor phases replace the comparison after Fourier expansion. -/
def b22PhaseValue (n : ℕ) (u v : ℕ → ℕ → ℝ) (lhs rhs : ℕ → ℂ) : ℂ :=
  ∑ r ∈ atoms n .second, ∑ t ∈ atoms n .second,
    (r.weight (u r.short) : ℂ) * lhs r.short * (t.weight (v t.short) : ℂ) * rhs t.short *
      kernel (wideArcs n)ᶜ ((r.physical : ℤ) + t.physical - n)

private theorem b22Second_short_bounds {n : ℕ} {r : Atom} (hr : r ∈ atoms n .second) :
    1 ≤ r.short ∧ r.short ≤ edgeTwo n := by
  have hm := (mem_sigma.mp (mem_sigma.mp hr).2).1
  have hf := (mem_filter.mp hm).2
  exact ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt hf.1), hf.2.1⟩

/-- Exact expansion of the frozen comparison. The same modulus and phase functions
work for all targets sharing the bound `B` on their short factors. -/
theorem b22Separated_fourier_expansion (B n : ℕ) (hB : 0 < B) (hEdge : edgeTwo n ≤ B)
    (hN : 2 * shortLogLabel B B < (N : ℤ)) :
    ∃ c : ZMod N → ℂ, (∀ k, ‖c k‖ ≤ centeredCutEnvelope k) ∧
      ∀ u v : ℕ → ℕ → ℝ, b22SeparatedWeighted n u v =
        ∑ k : ZMod N, c k * b22PhaseValue n u v
          (fun a => ZMod.stdAddChar (k * (shortLogLabel B a : ZMod N)))
          (fun b => ZMod.stdAddChar (-(k * (shortLogLabel B b : ZMod N)))) := by
  let s := (1 + Real.log n) ^ (3 / 50 : ℝ)
  obtain ⟨c, hc, hcut⟩ := shortLogLabel_fourierCut B hB s hN
  refine ⟨c, hc, ?_⟩
  intro u v
  have hMask (r t : Atom) (hr : r ∈ atoms n .second) (ht : t ∈ atoms n .second) :
      (if ¬ balancedShorts n r t then (1 : ℂ) else 0) =
        ∑ k : ZMod N, c k * ZMod.stdAddChar (k * (shortLogLabel B r.short : ZMod N)) *
          ZMod.stdAddChar (-(k * (shortLogLabel B t.short : ZMod N))) := by
    have hR := b22Second_short_bounds hr
    have hT := b22Second_short_bounds ht
    simpa only [balancedShorts, not_le, s] using
      hcut r.short t.short hR.1 (hR.2.trans hEdge) hT.1 (hT.2.trans hEdge)
  unfold b22SeparatedWeighted b22PhaseValue
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (ZMod N))) (t := atoms n .second)]
  refine sum_congr rfl fun r hr => ?_
  rw [sum_comm (s := (univ : Finset (ZMod N))) (t := atoms n .second)]
  refine sum_congr rfl fun t ht => ?_
  let term : ℂ := (r.weight (u r.short) : ℂ) * (t.weight (v t.short) : ℂ) *
    kernel (wideArcs n)ᶜ ((r.physical : ℤ) + t.physical - n)
  calc
    _ = (if ¬ balancedShorts n r t then (1 : ℂ) else 0) * term := by
      by_cases h : ¬ balancedShorts n r t <;> simp [h, term]
    _ = _ := by
      rw [hMask r t hr ht, sum_mul]
      exact sum_congr rfl fun k _ => by dsimp [term]; ring

/-- Weighted finite Fourier transfer of any common phase-energy budget to the
original separated coefficients over a finite collection of targets. -/
theorem b22Separated_energy_le_of_phaseEnergy (T : Finset ℕ) (B : ℕ) (hB : 0 < B)
    (hEdge : ∀ n ∈ T, edgeTwo n ≤ B) (hN : 2 * shortLogLabel B B < (N : ℤ))
    (u v : ℕ → ℕ → ℕ → ℝ) (budget : ℝ)
    (hBudget : ∀ k : ZMod N, ∑ n ∈ T, ‖b22PhaseValue n (u n) (v n)
        (fun a => ZMod.stdAddChar (k * (shortLogLabel B a : ZMod N)))
        (fun b => ZMod.stdAddChar (-(k * (shortLogLabel B b : ZMod N))))‖ ^ 2 ≤ budget) :
    ∑ n ∈ T, ‖b22SeparatedWeighted n (u n) (v n)‖ ^ 2 ≤
      (∑ k : ZMod N, centeredCutEnvelope k) ^ 2 * budget := by
  choose c hc hExact using fun n hn =>
    b22Separated_fourier_expansion (N := N) B n hB (hEdge n hn) hN
  let weights (n : ℕ) : ZMod N → ℂ := if hn : n ∈ T then c n hn else fun _ => 0
  refine varyingWeightedTargetEnergy_le T univ
    (fun n => b22SeparatedWeighted n (u n) (v n)) (fun n k =>
      b22PhaseValue n (u n) (v n)
        (fun a => ZMod.stdAddChar (k * (shortLogLabel B a : ZMod N)))
        (fun b => ZMod.stdAddChar (-(k * (shortLogLabel B b : ZMod N)))))
    weights centeredCutEnvelope budget ?_ (fun k _ => centeredCutEnvelope_nonneg k) ?_
    (fun k _ => hBudget k)
  · intro n hn k _
    simpa only [weights, dite_eq_left hn] using hc n hn k
  · intro n hn
    simpa only [weights, dite_eq_left hn] using hExact n hn (u n) (v n)


/-- A uniform bound for a pair of short phases transfers pointwise to the
original strict inequality of the short-factor scales. -/
theorem b22Separated_norm_le_of_phaseBound (n B : ℕ) (hB : 0 < B) (hEdge : edgeTwo n ≤ B)
    (u v : ℕ → ℕ → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hBound : ∀ lhs rhs : ℕ → ℂ, (∀ a, ‖lhs a‖ ≤ 1) → (∀ a, ‖rhs a‖ ≤ 1) →
      ‖b22PhaseValue n u v lhs rhs‖ ≤ K) :
    ‖b22SeparatedWeighted n u v‖ ≤ (2 + Real.log 37 + 3 * Real.log B) * K := by
  let Q := shortRatioModulus B
  have hChar (x : ZMod Q) : ‖ZMod.stdAddChar x‖ ≤ 1 := by
    rw [ZMod.stdAddChar_apply]
    simp
  obtain ⟨c, hc, hEq⟩ := b22Separated_fourier_expansion (N := Q) B n hB hEdge
    (shortRatioModulus_properties hB).1
  rw [hEq u v]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k : ZMod Q, centeredCutEnvelope k * K := by
      refine sum_le_sum fun k _ => ?_
      rw [norm_mul]
      exact mul_le_mul (hc k) (hBound _ _ (fun _ => hChar _) (fun _ => hChar _))
        (norm_nonneg _) (centeredCutEnvelope_nonneg k)
    _ = (∑ k : ZMod Q, centeredCutEnvelope k) * K := (sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (shortRatioEnvelope_sum_le B hB) hK

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset MeasureTheory AddCircle

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

/-- The same divisor records can be used for every target up to a common bound. -/
def b22AmbientAtoms (M : ℕ) : Finset Atom :=
  (range (M + 1)).sigma fun m => m.divisors.sigma fun a => a.divisors

/-- The original atom set is the intersection of four coordinate cuts on the
common records. The short interval uses both endpoints. -/
theorem b22Atoms_eq_ambientFilter {n M : ℕ} (hn : n ≤ M) :
    atoms n .second =
      (b22AmbientAtoms M).filter fun r =>
        r.physical ≤ n ∧ edgeOne n < r.short ∧ r.short ≤ edgeTwo n ∧
          cutoff n < r.long ∧ r.divisor ≤ cutoff n := by
  classical
  ext r
  rcases r with ⟨m, a, d⟩
  constructor
  · intro h
    obtain ⟨hm, hrest⟩ := mem_sigma.mp h
    obtain ⟨ha, hd⟩ := mem_sigma.mp hrest
    obtain ⟨haDiv, haLow, haHi, haLong⟩ := mem_filter.mp ha
    obtain ⟨hdDiv, hdCut⟩ := mem_filter.mp hd
    have hm' := mem_range.mp hm
    have hmLow := Nat.le_of_lt_succ hm'
    exact mem_filter.mpr
      ⟨mem_sigma.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hmLow.trans hn)),
        mem_sigma.mpr ⟨haDiv, hdDiv⟩⟩, ⟨hmLow, haLow, haHi, haLong, hdCut⟩⟩
  · intro h
    obtain ⟨hm, hmLow, haLow, haHi, haLong, hdCut⟩ := mem_filter.mp h
    obtain ⟨_, hrest⟩ := mem_sigma.mp hm
    obtain ⟨haDiv, hdDiv⟩ := mem_sigma.mp hrest
    exact mem_sigma.mpr
      ⟨mem_range.mpr (by simpa [Atom.physical] using Nat.lt_succ_of_le hmLow),
        mem_sigma.mpr ⟨mem_filter.mpr ⟨haDiv, haLow, haHi, haLong⟩, mem_filter.mpr ⟨hdDiv, hdCut⟩⟩⟩

/-- A fixed finite collection of B22 records gives a trigonometric polynomial. -/
def atomFourierSeries (A : Finset Atom) (w : Atom → ℂ) (t : ℝ) : ℂ :=
  ∑ r ∈ A, w r * mode r.physical t

private theorem norm_mode_eq_one (h : ℤ) (t : ℝ) : ‖mode h t‖ = 1 := by
  simp [mode, phase, Complex.norm_exp]

private theorem norm_atomFourierSeries_le (A : Finset Atom) (w : Atom → ℂ) (t : ℝ) :
    ‖atomFourierSeries A w t‖ ≤ ∑ r ∈ A, ‖w r‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  rw [norm_mul, norm_mode_eq_one, mul_one]

/-- The product attached to one fixed box and one fixed arc mask is square
integrable on the period interval. -/
theorem memLp_atomFourierProduct {s : Set ℝ} (hs : MeasurableSet s)
    (A B : Finset Atom) (u v : Atom → ℂ) :
    MemLp (s.indicator fun t => atomFourierSeries A u t * atomFourierSeries B v t)
      2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hSeries (S : Finset Atom) (w : Atom → ℂ) : Continuous (atomFourierSeries S w) := by
    unfold atomFourierSeries mode phase
    fun_prop
  have hCont : Continuous (fun t => atomFourierSeries A u t * atomFourierSeries B v t) :=
    (hSeries A u).mul (hSeries B v)
  refine MemLp.of_bound (hCont.aestronglyMeasurable.indicator hs)
    ((∑ r ∈ A, ‖u r‖) * ∑ t ∈ B, ‖v t‖) (Filter.Eventually.of_forall fun t => ?_)
  by_cases ht : t ∈ s
  · rw [Set.indicator_of_mem ht, norm_mul]
    exact mul_le_mul (norm_atomFourierSeries_le A u t) (norm_atomFourierSeries_le B v t)
      (norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)
  · rw [Set.indicator_of_notMem ht, norm_zero]
    exact mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)

private theorem maskedAtomFourierProduct_intervalIntegral {s : Set ℝ} (hs : MeasurableSet s) (n : ℤ)
    (A B : Finset Atom) (u v : Atom → ℂ) :
    (∫ x in (0 : ℝ)..1, mode (-n) x *
      s.indicator (fun t => atomFourierSeries A u t * atomFourierSeries B v t) x) =
      ∑ r ∈ A, ∑ t ∈ B, u r * v t * kernel s ((r.physical : ℤ) + t.physical - n) := by
  let f (r t : Atom) : ℝ → ℂ := fun x =>
    u r * v t * s.indicator (mode ((r.physical : ℤ) + t.physical - n)) x
  have hf (r t : Atom) : IntervalIntegrable (f r t) volume 0 1 :=
    (kernel_integrable s hs _).const_mul _
  calc
    _ = ∫ x in (0 : ℝ)..1, ∑ r ∈ A, ∑ t ∈ B, f r t x := by
      apply intervalIntegral.integral_congr
      intro x _
      change mode (-n) x *
        s.indicator (fun t => atomFourierSeries A u t * atomFourierSeries B v t) x =
        ∑ r ∈ A, ∑ t ∈ B, f r t x
      by_cases hx : x ∈ s
      · simp only [Set.indicator_of_mem hx, atomFourierSeries, f]
        rw [sum_mul_sum, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun t _ => ?_
        calc
          _ = u r * v t * (mode r.physical x * mode t.physical x * mode (-n) x) := by ring
          _ = _ := by
            congr 1
            unfold mode
            rw [phase_add, phase_add]
            congr 1
            push_cast
            ring
      · simp [f, hx]
    _ = ∑ r ∈ A, ∑ t ∈ B, ∫ x in (0 : ℝ)..1, f r t x := by
      rw [intervalIntegral.integral_finsetSum]
      · exact sum_congr rfl fun r _ => intervalIntegral.integral_finsetSum fun t _ => hf r t
      · intro r _
        convert IntervalIntegrable.sum (f := f r) B (fun t _ => hf r t) using 1
        ext x
        simp
    _ = _ := by simp only [f, intervalIntegral.integral_const_mul, kernel]

/-- On a fixed arc mask, the finite atom kernel sum is exactly the target
Fourier coefficient of the product of the two box polynomials. -/
theorem fourierCoeffOn_atomFourierProduct {s : Set ℝ} (hs : MeasurableSet s) (n : ℤ)
    (A B : Finset Atom) (u v : Atom → ℂ) :
    fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
        (s.indicator fun t => atomFourierSeries A u t * atomFourierSeries B v t) n =
      ∑ r ∈ A, ∑ t ∈ B, u r * v t * kernel s ((r.physical : ℤ) + t.physical - n) := by
  have hPhase (x : ℝ) : fourier (-n) (x : AddCircle ((1 : ℝ) - 0)) = mode (-n) x := by
    rw [fourier_coe_apply, mode, phase]
    simp only [sub_zero, Complex.ofReal_one, div_one]
    congr 1
    push_cast
    ring
  rw [fourierCoeffOn_eq_integral, show (1 : ℝ) / (1 - 0) = 1 by norm_num, one_smul]
  simpa only [hPhase, smul_eq_mul] using maskedAtomFourierProduct_intervalIntegral hs n A B u v

/-- The unfrozen phase coefficients in the sharp-cut expansion already have
the correct Fourier normalization for Bessel on a common target set. -/
theorem b22PhaseValue_eq_fourierCoeffOn (n : ℕ) (u v : ℕ → ℕ → ℝ)
    (lhs rhs : ℕ → ℂ) :
    b22PhaseValue n u v lhs rhs = fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
      ((wideArcs n)ᶜ.indicator fun t =>
        atomFourierSeries (atoms n .second) (fun r => (r.weight (u r.short) : ℂ) * lhs r.short) t *
          atomFourierSeries (atoms n .second) (fun r => (r.weight (v r.short) : ℂ) * rhs r.short) t)
      (n : ℤ) := by
  rw [fourierCoeffOn_atomFourierProduct (wideArcs_measurable n).compl]
  unfold b22PhaseValue
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset MeasureTheory AddCircle

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

private def zeroAtom : Atom := ⟨0, 0, 0⟩

private theorem atomFourierSeries_zeroAtom (x : ℝ) :
    atomFourierSeries {zeroAtom} (fun _ => 1) x = 1 := by
  simp [atomFourierSeries, zeroAtom, Atom.physical, mode, phase]

private theorem kernel_univ_eq (k : ℤ) :
    kernel Set.univ k = if k = 0 then 1 else 0 := by
  let this : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hMode (x : ℝ) : fourier k (x : AddCircle (1 : ℝ)) = mode k x := by
    rw [fourier_coe_apply, mode, phase]
    simp only [Complex.ofReal_one, div_one]
    congr 1
    push_cast
    ring
  have hCoeff : fourierCoeff (fourier (T := (1 : ℝ)) k) 0 = kernel Set.univ k := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, kernel, Set.indicator_univ]
    simp only [zero_add, div_one, one_smul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simpa using hMode x
  rw [← hCoeff, fourierCoeff_fourier]
  by_cases hk : k = 0 <;> simp [hk, eq_comm]

/-- The ordinary Fourier coefficient groups exactly the atoms of the same frequency. -/
theorem fourierCoeffOn_atomFourierSeries (A : Finset Atom) (w : Atom → ℂ) (k : ℤ) :
    fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (atomFourierSeries A w) k =
      ∑ r ∈ A.filter (fun r => (r.physical : ℤ) = k), w r := by
  have h := fourierCoeffOn_atomFourierProduct (s := Set.univ) MeasurableSet.univ k
    A {zeroAtom} w (fun _ => 1)
  have hSeries : fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (atomFourierSeries A w) k =
      ∑ r ∈ A, w r * kernel Set.univ ((r.physical : ℤ) - k) := by
    simp only [Set.indicator_univ, atomFourierSeries_zeroAtom, mul_one, sum_singleton] at h
    simpa only [Atom.physical, zeroAtom, Nat.cast_zero, add_zero] using h
  rw [hSeries, sum_filter]
  exact sum_congr rfl fun r _ => by simp [kernel_univ_eq, sub_eq_zero, mul_ite]

theorem memLp_atomFourierSeries (A : Finset Atom) (w : Atom → ℂ) :
    MemLp (atomFourierSeries A w) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  simpa only [Set.indicator_univ, atomFourierSeries_zeroAtom, mul_one] using
    memLp_atomFourierProduct (s := Set.univ) MeasurableSet.univ A {zeroAtom} w (fun _ => 1)

theorem intervalIntegrable_sq_norm_atomFourierSeries (A : Finset Atom) (w : Atom → ℂ) :
    IntervalIntegrable (fun x => ‖atomFourierSeries A w x‖ ^ 2) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
    ((memLp_atomFourierSeries A w).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))

/-- Parseval for an atom series supported on frequencies from zero to M. -/
theorem integral_sq_norm_atomFourierSeries (A : Finset Atom) (w : Atom → ℂ) (M : ℕ)
    (hSupport : ∀ r ∈ A, r.physical ≤ M) :
    (∫ x in (0 : ℝ)..1, ‖atomFourierSeries A w x‖ ^ 2) =
      ∑ m ∈ range (M + 1), ‖∑ r ∈ A.filter (fun r => r.physical = m), w r‖ ^ 2 := by
  have hP := tsum_sq_fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (memLp_atomFourierSeries A w)
  have hP' : (∑' k : ℤ, ‖fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
      (atomFourierSeries A w) k‖ ^ 2) = ∫ x in (0 : ℝ)..1, ‖atomFourierSeries A w x‖ ^ 2 := by
    simpa only [sub_zero, inv_one, one_smul] using hP
  let T := (range (M + 1)).image (fun m : ℕ => (m : ℤ))
  rw [← hP', tsum_eq_sum (s := T)]
  · dsimp only [T]
    rw [sum_image]
    · refine sum_congr rfl fun m _ => ?_
      simpa only [Int.natCast_inj] using congrArg (fun z : ℂ => ‖z‖ ^ 2)
        (fourierCoeffOn_atomFourierSeries A w (m : ℤ))
    · intro i _ j _ h
      change (i : ℤ) = (j : ℤ) at h
      exact_mod_cast h
  · intro k hk
    rw [fourierCoeffOn_atomFourierSeries]
    have hEmpty : A.filter (fun r => (r.physical : ℤ) = k) = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun r hr => hk ?_
      obtain ⟨hr, hrk⟩ := mem_filter.mp hr
      exact mem_image.mpr ⟨r.physical, mem_range.mpr (Nat.lt_succ_of_le (hSupport r hr)), hrk⟩
    simp [hEmpty]

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

namespace B22SeparatedInteriorOffsetsRecoveryProof

/-- A rational approximation of quality `q⁻²` separates all phases whose
frequencies differ by a nonzero integer of absolute value at most `q/2`. -/
theorem rationalApprox_difference_abs_ge {α : ℝ} {a q h k : ℤ}
    (hq : 0 < q) (hCoprime : IsCoprime q a) (hh : h ≠ 0) (hHalf : 2 * |h| ≤ q)
    (hApprox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) :
    1 / (2 * (q : ℝ)) ≤ |α * (h : ℝ) - (k : ℝ)| := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hsmall : h.natAbs < q.natAbs := by
    have h : (h.natAbs : ℤ) < (q.natAbs : ℤ) := by
      rw [Int.natCast_natAbs, Int.natCast_natAbs, abs_of_pos hq]
      have h0 := abs_nonneg h
      omega
    exact_mod_cast h
  have hDet : a * h - k * q ≠ 0 := by
    intro hzero
    have hdiv : q ∣ a * h := ⟨k, (sub_eq_zero.mp hzero).trans (mul_comm _ _)⟩
    exact hh (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hCoprime.dvd_of_dvd_mul_left hdiv) hsmall)
  have hDetOne : (1 : ℝ) ≤ |((a * h - k * q : ℤ) : ℝ)| := by
    have hInt : (1 : ℤ) ≤ |a * h - k * q| := by
      have hPos := abs_pos.mpr hDet
      omega
    exact_mod_cast hInt
  have hRational : 1 / (q : ℝ) ≤ |(a : ℝ) / q * (h : ℝ) - (k : ℝ)| := by
    rw [show (a : ℝ) / q * (h : ℝ) - (k : ℝ) =
        ((a * h - k * q : ℤ) : ℝ) / q by push_cast; field_simp,
      abs_div, abs_of_pos hq']
    exact div_le_div_of_nonneg_right hDetOne hq'.le
  have hhHalf : |(h : ℝ)| ≤ (q : ℝ) / 2 := by
    have h : 2 * |(h : ℝ)| ≤ (q : ℝ) := by exact_mod_cast hHalf
    linarith
  have hError : |(α - (a : ℝ) / q) * (h : ℝ)| ≤ 1 / (2 * (q : ℝ)) := by
    rw [abs_mul]
    calc
      _ ≤ (1 / (q : ℝ) ^ 2) * ((q : ℝ) / 2) :=
        mul_le_mul hApprox hhHalf (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hTriangle := abs_sub_abs_le_abs_sub ((a : ℝ) / q * h - k) (α * h - k)
  rw [show ((a : ℝ) / q * h - k) - (α * h - k) = -((α - (a : ℝ) / q) * h) by ring,
    abs_neg] at hTriangle
  have hSplit : 1 / (q : ℝ) = 1 / (2 * (q : ℝ)) + 1 / (2 * (q : ℝ)) := by
    field_simp
    norm_num
  linarith only [hRational, hError, hTriangle, hSplit]

/-- Label the fractional phase by its interval of length `1 / (2*q)`. -/
noncomputable def arcSpacingLabel (q : ℕ) (α : ℝ) (h : ℤ) : ℕ :=
  ⌊2 * (q : ℝ) * Int.fract (α * (h : ℝ))⌋₊

theorem arcSpacingLabel_lt {q : ℕ} (hq : 0 < q) (α : ℝ) (h : ℤ) :
    arcSpacingLabel q α h < 2 * q := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  unfold arcSpacingLabel
  apply (Nat.floor_lt (mul_nonneg (by positivity) (Int.fract_nonneg _))).2
  push_cast
  simpa only [mul_one] using mul_lt_mul_of_pos_left (Int.fract_lt_one (α * (h : ℝ)))
    (show (0 : ℝ) < 2 * q by positivity)

/-- A short frequency block occupies each fractional-phase interval at most once. -/
theorem arcSpacingLabel_injOn {q : ℕ} (hq : 0 < q) {a : ℤ} {α : ℝ} (S : Set ℤ)
    (hCoprime : IsCoprime (q : ℤ) a)
    (hApprox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hDiameter : ∀ x ∈ S, ∀ y ∈ S, 2 * |x - y| ≤ (q : ℤ)) :
    Set.InjOn (arcSpacingLabel q α) S := by
  intro x hx y hy heq
  by_contra hne
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  let s : ℝ := 2 * (q : ℝ) * Int.fract (α * (x : ℝ))
  let t : ℝ := 2 * (q : ℝ) * Int.fract (α * (y : ℝ))
  have hEqNat : ⌊s⌋₊ = ⌊t⌋₊ := heq
  have hEq : (⌊s⌋₊ : ℝ) = (⌊t⌋₊ : ℝ) := by exact_mod_cast hEqNat
  have hs : 0 ≤ s := mul_nonneg (by positivity) (Int.fract_nonneg _)
  have ht : 0 ≤ t := mul_nonneg (by positivity) (Int.fract_nonneg _)
  have hClose : |s - t| < 1 := abs_lt.mpr
    ⟨by linarith [Nat.floor_le hs, Nat.lt_floor_add_one t],
     by linarith [Nat.floor_le ht, Nat.lt_floor_add_one s]⟩
  change |2 * (q : ℝ) * Int.fract (α * ↑x) - 2 * (q : ℝ) * Int.fract (α * ↑y)| < 1 at hClose
  rw [← mul_sub, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * q by positivity)] at hClose
  have hd : |Int.fract (α * (x : ℝ)) - Int.fract (α * (y : ℝ))| < 1 / (2 * (q : ℝ)) :=
    (lt_div_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hClose)
  have hFrac : Int.fract (α * (x : ℝ)) - Int.fract (α * (y : ℝ)) =
      α * ((x - y : ℤ) : ℝ) -
        ((⌊α * (x : ℝ)⌋ - ⌊α * (y : ℝ)⌋ : ℤ) : ℝ) := by
    unfold Int.fract
    push_cast
    ring
  have hFar := rationalApprox_difference_abs_ge
    (k := ⌊α * (x : ℝ)⌋ - ⌊α * (y : ℝ)⌋) (by exact_mod_cast hq) hCoprime
    (sub_ne_zero.mpr hne) (hDiameter x hx y hy)
    (by simpa only [Int.cast_natCast] using hApprox)
  rw [← hFrac] at hFar
  exact hd.not_ge hFar

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

/-- The geometric-sum majorant, with the value at an integral phase set to
the length of the summation interval. -/
def cappedPhaseInverse (A θ : ℝ) : ℝ :=
  let d := min (Int.fract θ) (1 - Int.fract θ)
  if d = 0 then A else min A d⁻¹

private def arcSlotWeight (q : ℕ) (A : ℝ) (j : ℕ) : ℝ :=
  if j = 0 ∨ j + 1 = 2 * q then A
  else 2 * (q : ℝ) * ((j : ℝ)⁻¹ + ((2 * q - (j + 1) : ℕ) : ℝ)⁻¹)

private theorem arcSlotWeight_nonneg (q : ℕ) {A : ℝ} (hA : 0 ≤ A) (j : ℕ) :
    0 ≤ arcSlotWeight q A j := by
  unfold arcSlotWeight
  split
  · exact hA
  · positivity

private theorem cappedPhaseInverse_le_arcSlotWeight {q : ℕ} (hq : 0 < q)
    (A α : ℝ) (h : ℤ) :
    cappedPhaseInverse A (α * (h : ℝ)) ≤ arcSlotWeight q A (arcSpacingLabel q α h) := by
  let j := arcSpacingLabel q α h
  let m := 2 * q - (j + 1)
  let z := Int.fract (α * (h : ℝ))
  let scale : ℝ := 2 * (q : ℝ)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hScale : 0 < scale := by dsimp [scale]; positivity
  have hJ := arcSpacingLabel_lt hq α h
  change cappedPhaseInverse A (α * (h : ℝ)) ≤ arcSlotWeight q A j
  by_cases he : j = 0 ∨ j + 1 = 2 * q
  · rw [arcSlotWeight, ite_eq_left he]
    change (if min z (1 - z) = 0 then A else min A (min z (1 - z))⁻¹) ≤ A
    split
    · exact le_rfl
    · exact min_le_left _ _
  · have hj : 0 < j := Nat.pos_of_ne_zero (not_or.mp he).1
    have hm : 0 < m := by dsimp [m]; omega
    have hjR : (0 : ℝ) < j := by exact_mod_cast hj
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hLow : (j : ℝ) ≤ scale * z :=
      Nat.floor_le (mul_nonneg hScale.le (Int.fract_nonneg _))
    have hHigh : scale * z < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hLo : (j : ℝ) / scale ≤ z := (div_le_iff₀ hScale).2 (by linarith)
    have hHi : (m : ℝ) / scale ≤ 1 - z := by
      have hCast : (m : ℝ) = scale - ((j : ℝ) + 1) := by
        dsimp [m, scale]
        rw [Nat.cast_sub (Nat.succ_le_of_lt hJ)]
        push_cast
        ring
      exact (div_le_iff₀ hScale).2 (by linarith only [hCast, hHigh])
    have hz : 0 < z := (div_pos hjR hScale).trans_le hLo
    have hz' : 0 < 1 - z := (div_pos hmR hScale).trans_le hHi
    have hd : 0 < min z (1 - z) := lt_min hz hz'
    rw [arcSlotWeight, ite_eq_right he]
    change (if min z (1 - z) = 0 then A else min A (min z (1 - z))⁻¹) ≤
      scale * ((j : ℝ)⁻¹ + (m : ℝ)⁻¹)
    rw [ite_eq_right hd.ne']
    refine (min_le_right _ _).trans ?_
    rcases le_total z (1 - z) with hle | hle
    · rw [min_eq_left hle]
      calc
        _ ≤ ((j : ℝ) / scale)⁻¹ := inv_anti₀ (div_pos hjR hScale) hLo
        _ = scale * (j : ℝ)⁻¹ := by rw [inv_div, div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hScale.le
    · rw [min_eq_right hle]
      calc
        _ ≤ ((m : ℝ) / scale)⁻¹ := inv_anti₀ (div_pos hmR hScale) hHi
        _ = scale * (m : ℝ)⁻¹ := by rw [inv_div, div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) hScale.le

private theorem sum_arcSlotWeight (q : ℕ) (hq : 0 < q) (A : ℝ) :
    ∑ j ∈ range (2 * q), arcSlotWeight q A j =
      2 * A + 4 * (q : ℝ) * (harmonic (2 * q - 2) : ℝ) := by
  let d := 2 * q - 1
  let inner := Icc 1 (d - 1)
  have hRange : range (2 * q) = insert 0 (insert d inner) := by
    ext j
    simp only [mem_range, mem_insert, inner, mem_Icc, d]
    omega
  have hd0 : 0 < d := by dsimp [d]; omega
  have hz : 0 ∉ insert d inner := by simp [hd0.ne, inner]
  have hdin : d ∉ inner := by
    intro hd
    have h := (mem_Icc.mp hd).2
    omega
  have hLast : d + 1 = 2 * q := by dsimp [d]; omega
  have hW (j : ℕ) (hj : j ∈ inner) :
      arcSlotWeight q A j = 2 * (q : ℝ) * ((j : ℝ)⁻¹ + ((d - j : ℕ) : ℝ)⁻¹) := by
    obtain ⟨hl, hu⟩ := mem_Icc.mp hj
    have h0 : j ≠ 0 := by omega
    have hend : j + 1 ≠ 2 * q := by omega
    have hSub : 2 * q - (j + 1) = d - j := by dsimp [d]; omega
    simp only [arcSlotWeight, h0, hend, or_self, ite_false, hSub]
  have hMirror : ∑ j ∈ inner, ((d - j : ℕ) : ℝ)⁻¹ = ∑ j ∈ inner, (j : ℝ)⁻¹ := by
    refine sum_bij (fun j _ => d - j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      obtain ⟨hl, hu⟩ := mem_Icc.mp hj
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    · intro i hi j hj heq
      have hi' := (mem_Icc.mp hi).2
      have hj' := (mem_Icc.mp hj).2
      omega
    · intro j hj
      obtain ⟨hl, hu⟩ := mem_Icc.mp hj
      exact ⟨d - j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hH : (∑ j ∈ inner, (j : ℝ)⁻¹) = (harmonic (2 * q - 2) : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rw [show 2 * q - 2 = d - 1 by dsimp [d]; omega]
  rw [hRange, sum_insert hz, sum_insert hdin,
    show arcSlotWeight q A 0 = A by simp [arcSlotWeight],
    show arcSlotWeight q A d = A by simp [arcSlotWeight, hLast],
    sum_congr rfl hW, ← mul_sum, sum_add_distrib, hMirror, hH]
  ring

/-- The one-block harmonic estimate used on the common deep arcs. -/
theorem cappedPhaseInverse_sum_le_of_rationalApprox {q : ℕ} (hq : 0 < q) {a : ℤ} {α A : ℝ}
    (hA : 0 ≤ A) (S : Finset ℤ) (hCoprime : IsCoprime (q : ℤ) a)
    (hApprox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hDiameter : ∀ x ∈ S, ∀ y ∈ S, 2 * |x - y| ≤ (q : ℤ)) :
    ∑ h ∈ S, cappedPhaseInverse A (α * (h : ℝ)) ≤
      2 * A + 4 * (q : ℝ) * (harmonic (2 * q - 2) : ℝ) := by
  let label := arcSpacingLabel q α
  have hInj := arcSpacingLabel_injOn hq (↑S : Set ℤ) hCoprime hApprox hDiameter
  have hSub : S.image label ⊆ range (2 * q) := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (arcSpacingLabel_lt hq α x)
  calc
    _ ≤ ∑ x ∈ S, arcSlotWeight q A (label x) :=
      sum_le_sum fun x _ => cappedPhaseInverse_le_arcSlotWeight hq A α x
    _ = ∑ j ∈ S.image label, arcSlotWeight q A j :=
      (sum_image (fun _ hi _ hj h => hInj hi hj h)).symm
    _ ≤ ∑ j ∈ range (2 * q), arcSlotWeight q A j :=
      sum_le_sum_of_subset_of_nonneg hSub fun j _ _ => arcSlotWeight_nonneg q hA j
    _ = _ := sum_arcSlotWeight q hq A

/-- The two slots touching zero and one in the fractional-part grid. -/
abbrev arcEndpointSlot (q : ℕ) (α : ℝ) (x : ℤ) : Prop :=
  arcSpacingLabel q α x = 0 ∨ arcSpacingLabel q α x + 1 = 2 * q

/-- Each endpoint slot contains at most one row in a single rational block. -/
theorem arcEndpointSlot_count_le_of_rationalApprox {q : ℕ} (hq : 0 < q)
    {a : ℤ} {α : ℝ} (S : Finset ℤ) (hCoprime : IsCoprime (q : ℤ) a)
    (hApprox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hDiameter : ∀ x ∈ S, ∀ y ∈ S, 2 * |x - y| ≤ (q : ℤ)) :
    (S.filter (arcEndpointSlot q α)).card ≤ 2 := by
  let T := S.filter (arcEndpointSlot q α)
  let label := arcSpacingLabel q α
  have hInj := arcSpacingLabel_injOn hq (↑S : Set ℤ) hCoprime hApprox hDiameter
  have hSub : T.image label ⊆ ({0, 2 * q - 1} : Finset ℕ) := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
    obtain h | h := (mem_filter.mp hx).2
    · exact mem_insert.mpr (Or.inl h)
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by change arcSpacingLabel q α x = 2 * q - 1; omega)))
  calc
    _ = (T.image label).card :=
      (card_image_of_injOn (fun _ hx _ hy h => hInj (mem_filter.mp hx).1 (mem_filter.mp hy).1 h)).symm
    _ ≤ ({0, 2 * q - 1} : Finset ℕ).card := card_le_card hSub
    _ ≤ 2 := by simpa only [card_singleton] using (card_insert_le (s := {2 * q - 1}) (a := 0))

/-- Off the two endpoint slots, the reciprocal-phase budget is independent
of the original length cutoff. -/
theorem cappedPhaseInverse_sum_away_le_of_rationalApprox {q : ℕ} (hq : 0 < q)
    {a : ℤ} {α A : ℝ} (S : Finset ℤ) (hCoprime : IsCoprime (q : ℤ) a)
    (hApprox : |α - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2)
    (hDiameter : ∀ x ∈ S, ∀ y ∈ S, 2 * |x - y| ≤ (q : ℤ)) :
    (∑ x ∈ S.filter (fun x => ¬arcEndpointSlot q α x), cappedPhaseInverse A (α * (x : ℝ))) ≤
      4 * (q : ℝ) * (harmonic (2 * q - 2) : ℝ) := by
  let T := S.filter (fun x => ¬arcEndpointSlot q α x)
  let label := arcSpacingLabel q α
  have hInj := arcSpacingLabel_injOn hq (↑S : Set ℤ) hCoprime hApprox hDiameter
  have hSub : T.image label ⊆ range (2 * q) := by
    intro j hj
    obtain ⟨x, _, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (arcSpacingLabel_lt hq α x)
  calc
    _ ≤ ∑ x ∈ T, arcSlotWeight q 0 (label x) := by
      refine sum_le_sum fun x hx => ?_
      have hOff := (mem_filter.mp hx).2
      have hMajor := cappedPhaseInverse_le_arcSlotWeight hq A α x
      simpa only [label, arcSlotWeight, ite_eq_right hOff] using hMajor
    _ = ∑ j ∈ T.image label, arcSlotWeight q 0 j :=
      (sum_image (fun _ hx _ hy h => hInj (mem_filter.mp hx).1 (mem_filter.mp hy).1 h)).symm
    _ ≤ ∑ j ∈ range (2 * q), arcSlotWeight q 0 j :=
      sum_le_sum_of_subset_of_nonneg hSub fun j _ _ => arcSlotWeight_nonneg q le_rfl j
    _ = _ := by simpa only [mul_zero, zero_add] using sum_arcSlotWeight q hq 0

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

private theorem norm_phase_eq_one (θ : ℝ) : ‖phase θ‖ = 1 := by
  simp [phase, Complex.norm_exp]

theorem phase_intCast (k : ℤ) : phase (k : ℝ) = 1 := by
  unfold phase
  rw [show ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I =
    (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

private theorem phase_fract (θ : ℝ) : phase θ = phase (Int.fract θ) := by
  have hθ : (⌊θ⌋ : ℝ) + Int.fract θ = θ := by unfold Int.fract; ring
  calc
    _ = phase ((⌊θ⌋ : ℝ) + Int.fract θ) := congrArg phase hθ.symm
    _ = _ := by rw [← phase_add, phase_intCast, one_mul]

private theorem phase_chord_lower (θ : ℝ) :
    4 * min (Int.fract θ) (1 - Int.fract θ) ≤ ‖phase θ - 1‖ := by
  let z := Int.fract θ
  let d := min z (1 - z)
  have hz : 0 ≤ z := Int.fract_nonneg _
  have hz' : z < 1 := Int.fract_lt_one _
  have hd : 0 ≤ d := le_min hz (by linarith)
  have hd' : d ≤ 1 / 2 := by
    have h1 : d ≤ z := min_le_left _ _
    have h2 : d ≤ 1 - z := min_le_right _ _
    linarith only [h1, h2]
  have hp : Real.pi * d ≤ Real.pi / 2 := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hd' Real.pi_pos.le
  have hSin : 2 * d ≤ Real.sin (Real.pi * d) := by
    calc
      _ = 2 / Real.pi * (Real.pi * d) := by field_simp [Real.pi_ne_zero]
      _ ≤ _ := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hd) hp
  have hSymm : Real.sin (Real.pi * z) = Real.sin (Real.pi * d) := by
    rcases le_total z (1 - z) with hzL | hzR
    · simp only [d, min_eq_left hzL]
    · rw [show d = 1 - z from min_eq_right hzR, mul_sub, mul_one, Real.sin_pi_sub]
  have hPhase : phase z = Complex.exp (Complex.I * ((2 * Real.pi * z : ℝ) : ℂ)) := by
    unfold phase
    rw [mul_comm]
  have hSin0 : 0 ≤ Real.sin (Real.pi * d) := by linarith only [hSin, hd]
  change 4 * d ≤ ‖phase θ - 1‖
  rw [phase_fract, show Int.fract θ = z from rfl, hPhase, Complex.norm_exp_I_mul_ofReal_sub_one,
    show (2 * Real.pi * z) / 2 = Real.pi * z by ring, hSymm, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) hSin0)]
  linarith only [hSin]

/-- A genuine phase sum on an interval is controlled by its capped reciprocal
distance from the integers. -/
theorem norm_phase_Ico_sum_le_cappedInverse (a b : ℕ) (hab : a ≤ b) (θ : ℝ) :
    ‖∑ j ∈ Ico a b, phase ((j : ℝ) * θ)‖ ≤ cappedPhaseInverse (↑(b - a) : ℝ) θ := by
  let z := phase θ
  let G := ∑ j ∈ Ico a b, z ^ j
  let d := min (Int.fract θ) (1 - Int.fract θ)
  have hz : ‖z‖ = 1 := norm_phase_eq_one θ
  have hPow (j : ℕ) : phase ((j : ℝ) * θ) = z ^ j := by
    induction j with
    | zero => simp [phase]
    | succ j ih => rw [Nat.cast_succ, add_mul, ← phase_add, ih, one_mul, pow_succ]
  simp_rw [hPow]
  change ‖G‖ ≤ if d = 0 then (↑(b - a) : ℝ) else min (↑(b - a) : ℝ) d⁻¹
  have hLength : ‖G‖ ≤ (↑(b - a) : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_pow, hz, Nat.card_Ico]
  by_cases hd : d = 0
  · simpa only [hd, ite_true] using hLength
  · have hd0 : 0 < d := lt_of_le_of_ne
      (le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one θ).le)) (fun h => hd h.symm)
    rw [ite_eq_right hd]
    refine le_min hLength ?_
    have hGeo : ‖G‖ * ‖z - 1‖ ≤ 2 := by
      dsimp only [G]
      rw [← norm_mul, geom_sum_Ico_mul _ hab]
      exact (norm_sub_le _ _).trans_eq (by simp [norm_pow, hz]; norm_num)
    have hChord : 4 * d ≤ ‖z - 1‖ := phase_chord_lower θ
    have hMult := (mul_le_mul_of_nonneg_left hChord (norm_nonneg G)).trans hGeo
    rw [← one_div]
    exact (le_div_iff₀ hd0).2 (by linarith only [hMult])

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset MeasureTheory
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

def b22FiniteFrequencySeries (M : ℕ) (c : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ m ∈ range (M + 1), c m * mode (m : ℤ) x

theorem continuous_b22FiniteFrequencySeries (M : ℕ) (c : ℕ → ℂ) :
    Continuous (b22FiniteFrequencySeries M c) := by
  unfold b22FiniteFrequencySeries mode phase
  fun_prop

theorem b22FiniteFrequencySeries_translate (M : ℕ) (c : ℕ → ℂ) (x : ℝ) (j : ℕ) :
    b22FiniteFrequencySeries M c (x + j) = b22FiniteFrequencySeries M c x := by
  unfold b22FiniteFrequencySeries
  refine sum_congr rfl fun m _ => ?_
  have hInt : (m : ℝ) * (j : ℝ) = (((m * j : ℕ) : ℤ) : ℝ) := by norm_cast
  have hPhase : phase (↑(m * j : ℕ) : ℝ) = 1 := by
    simpa only [Int.cast_natCast] using phase_intCast ((m * j : ℕ) : ℤ)
  simp only [mode, Int.cast_natCast, mul_add, ← phase_add, hInt, hPhase, mul_one]

private def frequencyAtom (m : ℕ) : Atom := ⟨m, 1, 1⟩

private def frequencyEmbedding : ℕ ↪ Atom :=
  ⟨frequencyAtom, fun _ _ h => congrArg Atom.physical h⟩

/-- Parseval with each coefficient placed at one natural frequency. -/
theorem integral_sq_norm_b22FiniteFrequencySeries (M : ℕ) (c : ℕ → ℂ) :
    (∫ x in 0..1, ‖b22FiniteFrequencySeries M c x‖ ^ 2) =
      ∑ m ∈ range (M + 1), ‖c m‖ ^ 2 := by
  let A := (range (M + 1)).map frequencyEmbedding
  let w (a : Atom) := c a.physical
  have hSupp : ∀ a ∈ A, a.physical ≤ M := by
    intro a ha
    obtain ⟨m, hm, rfl⟩ := mem_map.mp ha
    exact Nat.le_of_lt_succ (mem_range.mp hm)
  have hSeries (x : ℝ) : atomFourierSeries A w x = b22FiniteFrequencySeries M c x := by
    rw [atomFourierSeries, b22FiniteFrequencySeries]
    change (∑ a ∈ (range (M + 1)).map frequencyEmbedding, w a * mode a.physical x) = _
    rw [sum_map]
    rfl
  calc
    _ = ∫ x in 0..1, ‖atomFourierSeries A w x‖ ^ 2 := by
      exact intervalIntegral.integral_congr fun x _ => by rw [hSeries]
    _ = _ := by
      rw [integral_sq_norm_atomFourierSeries A w M hSupp]
      refine sum_congr rfl fun m hm => ?_
      have hFiber : A.filter (fun a => a.physical = m) = {frequencyAtom m} := by
        ext a
        constructor
        · intro ha
          obtain ⟨ha, hmA⟩ := mem_filter.mp ha
          obtain ⟨k, _, rfl⟩ := mem_map.mp ha
          change k = m at hmA
          exact mem_singleton.mpr (congrArg frequencyAtom hmA)
        · intro ha
          rw [mem_singleton.mp ha]
          exact mem_filter.mpr ⟨mem_map.mpr ⟨m, hm, rfl⟩, rfl⟩
      rw [hFiber, sum_singleton]
      rfl

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset MeasureTheory
open scoped Classical

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

private theorem continuous_circle_phase : Continuous phase := by
  unfold phase
  fun_prop

theorem norm_circle_phase (x : ℝ) : ‖phase x‖ = 1 := by
  simp [phase, Complex.norm_exp]

/-- The target phase makes a complete set of prime lift indices sum to zero
whenever the lift modulus does not divide the target. -/
theorem sum_phase_lift_eq_zero {n r : ℕ} (hr : 0 < r) (hNot : ¬r ∣ n) :
    ∑ j ∈ range r, phase (-(n : ℝ) * (j : ℝ) / r) = 0 := by
  let t : ℝ := -(n : ℝ) / r
  let z := phase t
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hPower (j : ℕ) : phase ((j : ℝ) * t) = z ^ j := by
    induction j with
    | zero => simp [phase]
    | succ j hi => rw [Nat.cast_succ, add_mul, one_mul, ← phase_add, hi, pow_succ]
  have hz : z ^ r = 1 := by
    rw [← hPower]
    have h : (r : ℝ) * t = ((-(n : ℤ) : ℤ) : ℝ) := by
      dsimp only [t]
      push_cast
      field_simp [hrR.ne']
    rw [h, phase_intCast]
  have hne : z ≠ 1 := by
    intro hz1
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz1
    have hI : ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I :=
      hk.trans (by push_cast; ring)
    have hReal := Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hI)
    have hArg : t = (k : ℝ) :=
      mul_left_cancel₀ (show (2 * Real.pi : ℝ) ≠ 0 by positivity) hReal
    have hT : -(n : ℝ) = (k : ℝ) * r := (div_eq_iff hrR.ne').mp hArg
    have hInt : (n : ℤ) = (r : ℤ) * (-k) := by
      exact_mod_cast (show (n : ℝ) = (r : ℝ) * (-(k : ℝ)) by nlinarith only [hT])
    exact hNot (Int.natCast_dvd_natCast.mp ⟨-k, hInt⟩)
  have hProd : (∑ j ∈ range r, z ^ j) * (z - 1) = 0 := by
    rw [geom_sum_mul, hz, sub_self]
  calc
    _ = ∑ j ∈ range r, z ^ j := by
      refine sum_congr rfl fun j _ => ?_
      rw [← hPower]
      congr 1
      dsimp only [t]
      ring
    _ = 0 := (mul_eq_zero.mp hProd).resolve_right (sub_ne_zero.mpr hne)

/-- The signed sum of the indicators at the lifts of one parameter. -/
def signedLiftMask (A : Set ℝ) (n r : ℕ) (u : ℝ) : ℂ :=
  ∑ j ∈ range r, if (u + (j : ℝ)) / r ∈ A then phase (-(n : ℝ) * (j : ℝ) / r) else 0

private def liftTerm (A : Set ℝ) (n r : ℕ) (F : ℝ → ℂ) (j : ℕ) : ℝ → ℂ :=
  ((fun u : ℝ => (u + (j : ℝ)) / r) ⁻¹' A).indicator fun u =>
    F u * phase (-(n : ℝ) * u / r) * phase (-(n : ℝ) * (j : ℝ) / r)

private theorem intervalIntegrable_liftTerm (A : Set ℝ) (n r : ℕ) (F : ℝ → ℂ) (j : ℕ)
    (hA : MeasurableSet A) (hF : Continuous F) :
    IntervalIntegrable (liftTerm A n r F j) volume 0 1 := by
  have hP := continuous_circle_phase.comp (show Continuous (fun u : ℝ => -(n : ℝ) * u / r) by fun_prop)
  have hC := (hF.mul hP).mul (continuous_const (y := phase (-(n : ℝ) * (j : ℝ) / r)))
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
    (hC.integrableOn_Ioc.indicator (hA.preimage (by fun_prop)))

private theorem sum_liftTerm_eq (A : Set ℝ) (n r : ℕ) (F : ℝ → ℂ) (u : ℝ) :
    (∑ j ∈ range r, liftTerm A n r F j u) = F u * phase (-(n : ℝ) * u / r) * signedLiftMask A n r u := by
  unfold signedLiftMask
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : (u + (j : ℝ)) / r ∈ A <;> simp [liftTerm, h]

/-- Exact lift substitution for a one-periodic factor with the fixed target phase. -/
theorem integral_signedLiftMask_eq (A : Set ℝ) (n r : ℕ) (F : ℝ → ℂ) (hr : 0 < r)
    (hA : MeasurableSet A) (hF : Continuous F) (hPeriod : ∀ u : ℝ, ∀ j : ℕ, F (u + j) = F u) :
    (∫ x in 0..1, A.indicator (fun t => F ((r : ℝ) * t) * phase (-(n : ℝ) * t)) x) =
      ((r : ℝ)⁻¹) •
        ∫ u in 0..1, F u * phase (-(n : ℝ) * u / r) * signedLiftMask A n r u := by
  let f := A.indicator (fun t => F ((r : ℝ) * t) * phase (-(n : ℝ) * t))
  let cut (j : ℕ) : ℝ := (j : ℝ) / r
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hC : Continuous (fun t : ℝ => F ((r : ℝ) * t) * phase (-(n : ℝ) * t)) :=
    (hF.comp (by fun_prop)).mul (continuous_circle_phase.comp (by fun_prop))
  have hAlong (j : ℕ) (_ : j < r) : IntervalIntegrable f volume (cut j) (cut (j + 1)) := by
    have hOrder : cut j ≤ cut (j + 1) := by
      dsimp only [cut]
      gcongr
      omega
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hOrder).2 (hC.integrableOn_Ioc.indicator hA)
  have hSum := (intervalIntegral.sum_integral_adjacent_intervals (f := f) hAlong).symm
  have hStart : cut 0 = 0 := by simp [cut]
  have hEnd : cut r = 1 := by simp [cut, hrR.ne']
  rw [hStart, hEnd] at hSum
  have hChange (j : ℕ) : (∫ x in cut j..cut (j + 1), f x) =
      ((r : ℝ)⁻¹) • ∫ u in 0..1, liftTerm A n r F j u := by
    have hCuts : cut (j + 1) = (j : ℝ) / r + (1 : ℝ) / r := by
      simp [cut, Nat.cast_add, add_div]
    rw [hCuts]
    calc
      _ = ((r : ℝ)⁻¹) • ∫ u in 0..1, f ((j : ℝ) / r + u / r) := by
        simpa only [cut, zero_div, add_zero] using
          (intervalIntegral.inv_smul_integral_comp_add_div (a := 0) (b := 1) f (r : ℝ)
            ((j : ℝ) / r)).symm
      _ = _ := by
        congr 1
        apply intervalIntegral.integral_congr
        intro u _
        change f ((j : ℝ) / r + u / r) = liftTerm A n r F j u
        rw [show (j : ℝ) / r + u / r = (u + (j : ℝ)) / r by rw [← add_div, add_comm]]
        have hShift : F ((r : ℝ) * ((u + (j : ℝ)) / r)) = F u := by
          rw [show (r : ℝ) * ((u + (j : ℝ)) / r) = u + (j : ℝ) by field_simp [hrR.ne'], hPeriod]
        have hPhase : phase (-(n : ℝ) * ((u + (j : ℝ)) / r)) =
            phase (-(n : ℝ) * u / r) * phase (-(n : ℝ) * (j : ℝ) / r) := by
          rw [phase_add]
          congr 1
          ring
        by_cases h : (u + (j : ℝ)) / r ∈ A
        · simp only [f, liftTerm, Set.indicator_apply, Set.mem_preimage, h, ite_true, hShift, hPhase, mul_assoc]
        · simp only [f, liftTerm, Set.indicator_apply, Set.mem_preimage, h, ite_false]
  rw [hSum]
  simp_rw [hChange]
  rw [← smul_sum, ← intervalIntegral.integral_finsetSum]
  · congr 1
    exact intervalIntegral.integral_congr (fun u _ => sum_liftTerm_eq A n r F u)
  · exact fun j _ => intervalIntegrable_liftTerm A n r F j hA hF

/-- A uniform bound on the signed mask controls the original fixed target
integral, without changing the periodic factor. -/
theorem norm_integral_signedLiftMask_le (A : Set ℝ) (n r : ℕ) (F : ℝ → ℂ) (hr : 0 < r)
    (hA : MeasurableSet A) (hF : Continuous F) (hPeriod : ∀ u : ℝ, ∀ j : ℕ, F (u + j) = F u)
    (K : ℝ) (hBound : ∀ u ∈ Set.Icc (0 : ℝ) 1, ‖signedLiftMask A n r u‖ ≤ K) :
    ‖∫ x in 0..1, A.indicator (fun t => F ((r : ℝ) * t) * phase (-(n : ℝ) * t)) x‖ ≤
      (K / (r : ℝ)) * ∫ u in 0..1, ‖F u‖ := by
  let G (u : ℝ) := F u * phase (-(n : ℝ) * u / r) * signedLiftMask A n r u
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hG : IntervalIntegrable G volume 0 1 := by
    have h := IntervalIntegrable.sum (range r)
      (fun j _ => intervalIntegrable_liftTerm A n r F j hA hF)
    convert h using 1
    ext u
    rw [Finset.sum_apply, sum_liftTerm_eq]
  have hR : IntervalIntegrable (fun u => K * ‖F u‖) volume 0 1 :=
    (hF.norm.intervalIntegrable 0 1).const_mul K
  rw [integral_signedLiftMask_eq A n r F hr hA hF hPeriod, norm_smul]
  have hInv : ‖(r : ℝ)⁻¹‖ = (r : ℝ)⁻¹ := Real.norm_of_nonneg (inv_nonneg.mpr hrR.le)
  rw [hInv]
  change (r : ℝ)⁻¹ * ‖∫ u in 0..1, G u‖ ≤ _
  calc
    _ ≤ (r : ℝ)⁻¹ * ∫ u in 0..1, ‖G u‖ :=
      mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm zero_le_one)
        (inv_nonneg.mpr hrR.le)
    _ ≤ (r : ℝ)⁻¹ * ∫ u in 0..1, K * ‖F u‖ := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hrR.le)
      refine intervalIntegral.integral_mono_on zero_le_one hG.norm hR fun u hu => ?_
      dsimp only [G]
      rw [norm_mul, norm_mul, norm_circle_phase, mul_one, mul_comm K]
      exact mul_le_mul_of_nonneg_left (hBound u hu) (norm_nonneg _)
    _ = _ := by rw [intervalIntegral.integral_const_mul]; ring

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

namespace B22SeparatedInteriorOffsetsRecoveryProof

/-- Outside a common inner cover on the unit interval, the reduced
Dirichlet approximant lies strictly above the covered denominators. -/
theorem exists_reduced_approx_of_not_mem_rationalArcCover {α width : ℝ} {Q N : ℕ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hN : 0 < N)
    (hWidth : 1 / ((N : ℝ) + 1) ≤ width) (hOut : α ∉ rationalArcCover Q width) :
    ∃ q : ℕ, ∃ r : ℤ, 0 < q ∧ Q < q ∧ q ≤ N ∧ 0 ≤ r ∧ r ≤ (q : ℤ) ∧ IsCoprime (q : ℤ) r ∧
      |α - (r : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
  obtain ⟨t, hDirichlet, hDen⟩ := Real.exists_rat_abs_sub_le_and_den_le α hN
  let q := t.den
  let r := t.num
  have hq : 0 < q := t.pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : 0 < (N : ℝ) + 1 := by positivity
  have hDist : |α - (r : ℝ) / (q : ℝ)| ≤ 1 / (((N : ℝ) + 1) * (q : ℝ)) := by
    simpa only [Rat.cast_def, q, r] using hDirichlet
  have hScaled : (q : ℝ) * |α - (r : ℝ) / (q : ℝ)| ≤ 1 / ((N : ℝ) + 1) := by
    calc
      _ ≤ (q : ℝ) * (1 / (((N : ℝ) + 1) * (q : ℝ))) := mul_le_mul_of_nonneg_left hDist hqR.le
      _ = _ := by field_simp [hqR.ne', hN1.ne']
  have hOne : 1 / ((N : ℝ) + 1) < 1 := (div_lt_one hN1).mpr (by linarith)
  have hScaledEq : (q : ℝ) * |α - (r : ℝ) / (q : ℝ)| = |(q : ℝ) * α - (r : ℝ)| := by
    have hMul : (q : ℝ) * (α - (r : ℝ) / (q : ℝ)) = (q : ℝ) * α - (r : ℝ) := by
      field_simp [hqR.ne']
    rw [← hMul, abs_mul, abs_of_pos hqR]
  have hNear : |(q : ℝ) * α - (r : ℝ)| < 1 := by
    rw [← hScaledEq]
    exact hScaled.trans_lt hOne
  have hαlo : 0 ≤ (q : ℝ) * α := mul_nonneg hqR.le hα.1
  have hαhi : (q : ℝ) * α ≤ q := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hα.2 hqR.le
  have hr0 : 0 ≤ r := by
    by_contra! hneg
    have hNeg : (r : ℝ) ≤ -1 := by exact_mod_cast (show r ≤ -1 by omega)
    linarith only [(abs_lt.mp hNear).2, hαlo, hNeg]
  have hrq : r ≤ (q : ℤ) := by
    by_contra! hLarge
    have hLargeR : (q : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (show (q : ℤ) + 1 ≤ r by omega)
    linarith only [(abs_lt.mp hNear).1, hαhi, hLargeR]
  have hNat : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
  have hAbs : r.natAbs = r.toNat := (congrArg Int.natAbs hNat.symm).trans (Int.natAbs_natCast _)
  have hC : Nat.Coprime r.toNat q := by
    rw [← hAbs]
    exact t.reduced
  have hSmall : Q < q := by
    by_contra! hle
    have ha : r.toNat ≤ q := by exact_mod_cast (hNat.trans_le hrq)
    have haR : (r.toNat : ℝ) = (r : ℝ) := by exact_mod_cast hNat
    exact hOut ⟨q, r.toNat, ⟨hq, hle, ha, hC⟩, by
      change (q : ℝ) * |α - (r.toNat : ℝ) / (q : ℝ)| ≤ width
      rw [haR]
      exact hScaled.trans hWidth⟩
  have hCI : IsCoprime (q : ℤ) r := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, hAbs]
    exact hC.symm
  refine ⟨q, r, hq, hSmall, hDen, hr0, hrq, hCI, hDist.trans ?_⟩
  have hqN : (q : ℝ) ≤ N := by exact_mod_cast hDen
  exact one_div_le_one_div_of_le (by positivity) (by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith only [hqN]) hqR.le)

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

/-- The common inner arc complement for the targets between X and 2X. -/
def b22CommonDeepArcs (X : ℕ) : Set ℝ :=
  (rationalArcCover (edgeTwo X) (1 / ((edgeThree X : ℝ) + 1)))ᶜ

theorem measurableSet_b22CommonDeepArcs (X : ℕ) : MeasurableSet (b22CommonDeepArcs X) :=
  (measurableSet_rationalArcCover _ _).compl

/-- The actual frozen width contains the common Dirichlet-width cover of
denominator at most the cube root of the base target. -/
theorem b22_deepArcs_subset_commonDeepArcs {X n : ℕ} (hX : 1 ≤ X) (hXn : X ≤ n) (hn : n ≤ 2 * X) :
    (wideArcs n)ᶜ ⊆ b22CommonDeepArcs X := by
  have hXR1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hXR : (0 : ℝ) < X := zero_lt_one.trans_le hXR1
  have hXRn : (X : ℝ) ≤ n := by exact_mod_cast hXn
  have hnR : (0 : ℝ) < n := hXR.trans_le hXRn
  have hQ : edgeTwo X ≤ edgeTwo n := by
    unfold edgeTwo
    exact Nat.floor_mono (Real.rpow_le_rpow hXR.le hXRn (by norm_num))
  have hQ1 : 1 ≤ edgeTwo X := by
    exact Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hXR1 (by norm_num : 0 ≤ (1 / 3 : ℝ)))
  have hQ1R : (1 : ℝ) ≤ edgeTwo X := by exact_mod_cast hQ1
  have hFloor : (X : ℝ) ^ (1 / 3 : ℝ) < (edgeTwo X : ℝ) + 1 := Nat.lt_floor_add_one _
  have hNFloor : (X : ℝ) ^ (2 / 3 : ℝ) ≤ (edgeThree X : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  have hLog : 1 ≤ Nat.log 2 (n + 2) := Nat.le_log_of_pow_le (by decide) (by simp)
  have hLogSq : 1 ≤ (Nat.log 2 (n + 2)) ^ 2 := Nat.succ_le_of_lt (pow_pos hLog _)
  have hHeightNat : 4 * edgeTwo X ≤ height n := calc
    _ ≤ 256 * edgeTwo n := Nat.mul_le_mul (by decide) hQ
    _ ≤ _ := by simpa only [height, Nat.mul_one] using Nat.mul_le_mul_left (256 * edgeTwo n) hLogSq
  have hHeightR : (4 : ℝ) * (edgeTwo X : ℝ) ≤ height n := by exact_mod_cast hHeightNat
  have hHeight : 2 * (X : ℝ) ^ (1 / 3 : ℝ) ≤ height n := by
    linarith only [hFloor, hQ1R, hHeightR]
  have hPower : (X : ℝ) ^ (2 / 3 : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ) = X := by
    rw [← Real.rpow_add hXR, show (2 / 3 : ℝ) + 1 / 3 = 1 by norm_num, Real.rpow_one]
  have hProduct : (n : ℝ) ≤ ((edgeThree X : ℝ) + 1) * (height n : ℝ) := calc
    _ ≤ 2 * (X : ℝ) := by exact_mod_cast hn
    _ = 2 * ((X : ℝ) ^ (2 / 3 : ℝ) * (X : ℝ) ^ (1 / 3 : ℝ)) := congrArg (2 * ·) hPower.symm
    _ = (X : ℝ) ^ (2 / 3 : ℝ) * (2 * (X : ℝ) ^ (1 / 3 : ℝ)) := by ring
    _ ≤ _ := mul_le_mul hNFloor hHeight (by positivity) (by positivity)
  unfold b22CommonDeepArcs
  apply b22_deepArcs_subset_of_innerCover hQ
  unfold b22NormalizedArcWidth
  exact (div_le_div_iff₀ (by positivity) hnR).mpr (by simpa only [one_mul, mul_one, mul_comm] using hProduct)

/-- The reduced approximant for the common B22 deep arcs has the actual
one-third to two-thirds denominator range. -/
theorem b22CommonDeepArcs_exists_reduced_approx {X : ℕ} (hX : 1 ≤ X) {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hDeep : α ∈ b22CommonDeepArcs X) :
    ∃ q : ℕ, ∃ r : ℤ, 0 < q ∧ (X : ℝ) ^ (1 / 3 : ℝ) ≤ q ∧ q ≤ (X : ℝ) ^ (2 / 3 : ℝ) ∧
      IsCoprime (q : ℤ) r ∧ |α - (r : ℝ) / (q : ℝ)| ≤ 1 / ((q : ℝ) ^ 2) := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hN : 0 < edgeThree X := by
    exact Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hX1 (by norm_num : 0 ≤ (2 / 3 : ℝ)))
  obtain ⟨q, r, hq, hQ, hqN, _, _, hC, hError⟩ :=
    exists_reduced_approx_of_not_mem_rationalArcCover hα hN le_rfl hDeep
  have hLower : (X : ℝ) ^ (1 / 3 : ℝ) ≤ q := calc
    _ ≤ (edgeTwo X : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    _ ≤ _ := by exact_mod_cast Nat.succ_le_of_lt hQ
  have hUpper : (q : ℝ) ≤ (X : ℝ) ^ (2 / 3 : ℝ) := calc
    _ ≤ (edgeThree X : ℝ) := by exact_mod_cast hqN
    _ ≤ _ := Nat.floor_le (by positivity)
  exact ⟨q, r, hq, hLower, hUpper, hC, hError⟩

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset Filter

namespace B22SeparatedInteriorOffsetsRecoveryProof

private theorem eventually_one_add_log_pow_le_self (k : ℕ) :
    ∀ᶠ x : ℝ in atTop, (1 + Real.log x) ^ k ≤ x := by
  have hBound := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < ((2 : ℝ) ^ k)⁻¹ by positivity)
  filter_upwards [hBound, Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (1 : ℝ)] with x hx hLog hx1
  have h0 : 0 ≤ Real.log x := zero_le_one.trans hLog
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hLogPow : (Real.log x) ^ k ≤ ((2 : ℝ) ^ k)⁻¹ * x := by
    simpa only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg h0 _), abs_of_nonneg hx0] using hx
  calc
    _ ≤ (2 * Real.log x) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ = (2 : ℝ) ^ k * (Real.log x) ^ k := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ k * (((2 : ℝ) ^ k)⁻¹ * x) :=
      mul_le_mul_of_nonneg_left hLogPow (by positivity)
    _ = x := by rw [← mul_assoc, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ k ≠ 0), one_mul]

/-- The divisor moments give eventual subpower bounds on each fixed power of the
divisor count. This is useful for the few terms closest to an integer phase. -/
theorem eventually_natDivisorCount_pow_le_rpow (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (natDivisorCount n : ℝ) ^ k ≤ (n : ℝ) ^ ε := by
  obtain ⟨j, hj⟩ := exists_nat_gt (2 / ε)
  have hjR : (0 : ℝ) < j := (show (0 : ℝ) < 2 / ε by positivity).trans hj
  have hj0 : 0 < j := by exact_mod_cast hjR
  have hExp : (2 : ℝ) ≤ ε * j := by
    simpa only [mul_comm] using ((div_lt_iff₀ hε).mp hj).le
  have hCast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := hCast.eventually (eventually_one_add_log_pow_le_self (2 ^ (k * j) - 1))
  filter_upwards [hLog, eventually_ge_atTop (1 : ℕ)] with n hnLog hn1
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) ≤ n := zero_le_one.trans hnR
  have hSelf : (natDivisorCount n : ℝ) ^ (k * j) ≤
      ∑ m ∈ Icc 1 n, (natDivisorCount m : ℝ) ^ (k * j) :=
    single_le_sum (f := fun m : ℕ => (natDivisorCount m : ℝ) ^ (k * j))
      (fun _ _ => by positivity) (mem_Icc.mpr ⟨hn1, le_rfl⟩)
  have hPow : ((natDivisorCount n : ℝ) ^ k) ^ j ≤ ((n : ℝ) ^ ε) ^ j := calc
    _ = (natDivisorCount n : ℝ) ^ (k * j) := (pow_mul _ _ _).symm
    _ ≤ (n : ℝ) * (1 + Real.log (n : ℝ)) ^ (2 ^ (k * j) - 1) :=
      hSelf.trans (divisorMoment_le n (k * j) hn1)
    _ ≤ (n : ℝ) * n := mul_le_mul_of_nonneg_left hnLog hn0
    _ = (n : ℝ) ^ (2 : ℝ) := (pow_two (n : ℝ)).symm.trans (Real.rpow_two _).symm
    _ ≤ (n : ℝ) ^ (ε * j) := Real.rpow_le_rpow_of_exponent_le hnR hExp
    _ = _ := by rw [Real.rpow_mul hn0, Real.rpow_natCast]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hj0.ne').mp hPow

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset Filter

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

/-- Integer powers of this scale express the two sets of Vaughan bounds. -/
def b22VaughanScale (X : ℕ) : ℝ := (X : ℝ) ^ (1 / 24 : ℝ)

/-- A common auxiliary Vaughan cutoff for every short slice. -/
def b22VaughanUniformCutoff (X : ℕ) : ℕ := ⌊(b22VaughanScale X) ^ 2⌋₊

/-- A common logarithmic bound for the coefficient and harmonic estimates. -/
def b22VaughanLogScale (cap : ℕ) : ℝ := 1 + Real.log ((8 * (cap + 1) : ℕ) : ℝ)

theorem b22VaughanScale_pow (X k : ℕ) :
    (b22VaughanScale X) ^ k = (X : ℝ) ^ ((k : ℝ) / 24) := by
  unfold b22VaughanScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg X)]
  congr 1
  ring

theorem b22VaughanScale_one_le {X : ℕ} (hX : 1 ≤ X) : 1 ≤ b22VaughanScale X :=
  Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)

theorem b22VaughanScale_pow_twentyFour (X : ℕ) : (b22VaughanScale X) ^ 24 = (X : ℝ) := by
  rw [b22VaughanScale_pow]
  norm_num

theorem b22VaughanScale_pow_six (X : ℕ) : (b22VaughanScale X) ^ 6 = (X : ℝ) ^ (1 / 4 : ℝ) := by
  rw [b22VaughanScale_pow, show ((6 : ℕ) : ℝ) / 24 = 1 / 4 by norm_num]

theorem b22VaughanScale_pow_eight (X : ℕ) : (b22VaughanScale X) ^ 8 = (X : ℝ) ^ (1 / 3 : ℝ) := by
  rw [b22VaughanScale_pow, show ((8 : ℕ) : ℝ) / 24 = 1 / 3 by norm_num]

theorem b22VaughanScale_pow_sixteen (X : ℕ) : (b22VaughanScale X) ^ 16 = (X : ℝ) ^ (2 / 3 : ℝ) := by
  rw [b22VaughanScale_pow, show ((16 : ℕ) : ℝ) / 24 = 2 / 3 by norm_num]

/-- The fixed short window contains the original short range of every
target between X and 2X. -/
def b22VaughanShortRange (X : ℕ) : Finset ℕ := Ico (edgeOne X + 1) (edgeTwo (2 * X) + 1)

theorem b22VaughanShortRange_mem {X n a : ℕ} (hXn : X ≤ n) (hn : n ≤ 2 * X)
    (ha : edgeOne n < a) (ha' : a ≤ edgeTwo n) : a ∈ b22VaughanShortRange X := by
  have h1 : edgeOne X ≤ edgeOne n := Nat.floor_mono <|
    Real.rpow_le_rpow (Nat.cast_nonneg X) (by exact_mod_cast hXn) (by norm_num)
  have h2 : edgeTwo n ≤ edgeTwo (2 * X) := Nat.floor_mono <|
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn) (by norm_num)
  exact mem_Ico.mpr ⟨Nat.succ_le_of_lt (h1.trans_lt ha), Nat.lt_succ_of_le (ha'.trans h2)⟩

theorem b22VaughanShortRange_scales {X : ℕ} (hX : 1 ≤ X) :
    (b22VaughanScale X) ^ 6 ≤ (↑(edgeOne X + 1) : ℝ) ∧
      (↑(edgeTwo (2 * X) + 1) : ℝ) ≤ 3 * (b22VaughanScale X) ^ 8 := by
  constructor
  · rw [b22VaughanScale_pow_six, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  · rw [Nat.cast_add, Nat.cast_one, b22VaughanScale_pow_eight]
    have hEnd : (edgeTwo (2 * X) : ℝ) ≤ (↑(2 * X) : ℝ) ^ (1 / 3 : ℝ) :=
      Nat.floor_le (by positivity)
    have hDouble : (↑(2 * X) : ℝ) ^ (1 / 3 : ℝ) ≤ 2 * (X : ℝ) ^ (1 / 3 : ℝ) := by
      push_cast
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg X)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (1 / 3 : ℝ) ≤ 1)
    have hRoot : 1 ≤ (X : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow (by exact_mod_cast hX) (by norm_num)
    linarith only [hEnd.trans hDouble, hRoot]

theorem b22VaughanUniformCutoff_scales {X : ℕ} (hX : 1 ≤ X) :
    1 ≤ b22VaughanUniformCutoff X ∧ (b22VaughanUniformCutoff X : ℝ) ≤ (b22VaughanScale X) ^ 2 ∧
      (b22VaughanScale X) ^ 2 < (↑(b22VaughanUniformCutoff X + 1) : ℝ) ∧
      (b22VaughanUniformCutoff X) ^ 2 ≤ X := by
  let s := b22VaughanScale X
  let V := b22VaughanUniformCutoff X
  have hs := b22VaughanScale_one_le hX
  have hV : (V : ℝ) ≤ s ^ 2 := Nat.floor_le (by positivity)
  have hV2 : (V : ℝ) ^ 2 ≤ X := calc
    _ ≤ (s ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hV 2
    _ = s ^ 4 := by ring
    _ ≤ s ^ 24 := pow_le_pow_right₀ hs (by decide)
    _ = _ := b22VaughanScale_pow_twentyFour X
  refine ⟨Nat.le_floor (by simpa using pow_le_pow_left₀ zero_le_one hs 2), hV, ?_, by exact_mod_cast hV2⟩
  rw [Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one _

theorem b22VaughanLogScale_bounds (cap m : ℕ) (hm : m ≤ 8 * (cap + 1)) :
    1 + Real.log (m : ℝ) ≤ b22VaughanLogScale cap := by
  by_cases h0 : m = 0
  · subst m
    simp only [Nat.cast_zero, Real.log_zero, add_zero, b22VaughanLogScale]
    exact le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  · have hmPos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hmR : (m : ℝ) ≤ ((8 * (cap + 1) : ℕ) : ℝ) := by exact_mod_cast hm
    exact add_le_add le_rfl (Real.log_le_log hmPos hmR)

theorem b22VaughanLogScale_one_le (cap : ℕ) : 1 ≤ b22VaughanLogScale cap := by
  simpa only [Nat.cast_zero, Real.log_zero, add_zero] using b22VaughanLogScale_bounds cap 0 (Nat.zero_le _)

theorem b22VaughanLogScale_harmonic_le {cap q : ℕ} (hq : q ≤ cap) :
    (harmonic (2 * q - 2) : ℝ) ≤ b22VaughanLogScale cap :=
  (harmonic_le_one_add_log _).trans (b22VaughanLogScale_bounds cap _ (by omega))

/-- The endpoint-row bound needed in the Type I estimate holds uniformly
throughout every relevant row interval at sufficiently large ambient size. -/
theorem eventually_b22VaughanRowDivisorBound :
    ∀ᶠ X : ℕ in atTop, ∀ x : ℕ, (b22VaughanScale X) ^ 6 ≤ (x : ℝ) → x ≤ 8 * X →
      (natDivisorCount x : ℝ) ^ 3 ≤ 64 * b22VaughanScale X := by
  obtain ⟨b, hb⟩ := eventually_atTop.1
    (eventually_natDivisorCount_pow_le_rpow 3 (show (0 : ℝ) < 1 / 24 by norm_num))
  refine eventually_atTop.2 ⟨(b + 1) ^ 4, ?_⟩
  intro X hX x hx hCap
  have hPow : (((b + 1 : ℕ) ^ 4 : ℕ) : ℝ) ^ (1 / 4 : ℝ) = (↑(b + 1) : ℝ) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast (↑(b + 1) : ℝ) 4, ← Real.rpow_mul (Nat.cast_nonneg (b + 1)),
      show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hbX : (↑(b + 1) : ℝ) ≤ (b22VaughanScale X) ^ 6 := by
    rw [b22VaughanScale_pow_six, ← hPow]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hX) (by norm_num)
  have hbx : b ≤ x := by
    exact (Nat.le_succ b).trans (by exact_mod_cast hbX.trans hx)
  have hEight : (8 : ℝ) ^ (1 / 24 : ℝ) ≤ 8 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8) (by norm_num : (1 / 24 : ℝ) ≤ 1)
  calc
    _ ≤ (x : ℝ) ^ (1 / 24 : ℝ) := hb x hbx
    _ ≤ (8 * (X : ℝ)) ^ (1 / 24 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hCap) (by norm_num)
    _ = (8 : ℝ) ^ (1 / 24 : ℝ) * b22VaughanScale X :=
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) (Nat.cast_nonneg X)
    _ ≤ _ := mul_le_mul_of_nonneg_right (hEight.trans (by norm_num)) (by unfold b22VaughanScale; positivity)

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset MeasureTheory

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

def b22AtomCoordinates (r : Atom) : Fin 4 → ℕ :=
  ![r.short, r.long, r.divisor, r.physical]

private def b22CutLower (n : ℕ) : Fin 4 → ℕ :=
  ![edgeOne n + 1, cutoff n + 1, 0, 0]

private def b22CutUpper (n M : ℕ) : Fin 4 → ℕ :=
  ![edgeTwo n + 1, M + 1, cutoff n + 1, n + 1]

/-- One depth works for all four coordinates and all positive targets at most M. -/
def b22BoxDepth (M : ℕ) : ℕ := Nat.clog 2 (M + 1)

private theorem b22CutUpper_le_pow {n M : ℕ} (hPos : 1 ≤ n) (hn : n ≤ M) (i : Fin 4) :
    b22CutUpper n M i ≤ 2 ^ b22BoxDepth M := by
  have he : edgeTwo n ≤ n :=
    Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hPos) (by norm_num))
  have hc : cutoff n ≤ n :=
    Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hPos) (by norm_num))
  refine le_trans ?_ (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (M + 1))
  fin_cases i
  · exact Nat.succ_le_succ (he.trans hn)
  · exact le_rfl
  · exact Nat.succ_le_succ (hc.trans hn)
  · exact Nat.succ_le_succ hn

private theorem b22Atoms_eq_coordinate_box {n M : ℕ} (hn : n ≤ M) :
    atoms n .second = (b22AmbientAtoms M).filter fun r =>
      ∀ i, b22CutLower n i ≤ b22AtomCoordinates r i ∧ b22AtomCoordinates r i < b22CutUpper n M i := by
  classical
  rw [b22Atoms_eq_ambientFilter hn]
  apply filter_congr
  intro r hr
  have hm : r.physical ≤ M := Nat.le_of_lt_succ (mem_range.mp (mem_sigma.mp hr).1)
  have hLong : r.long ≤ M := (Nat.div_le_self r.physical r.short).trans hm
  constructor
  · rintro ⟨hPhysical, hShortLo, hShortHi, hLongLo, hDivisor⟩ i
    fin_cases i
    · exact ⟨hShortLo, Nat.lt_succ_of_le hShortHi⟩
    · exact ⟨hLongLo, Nat.lt_succ_of_le hLong⟩
    · exact ⟨Nat.zero_le _, Nat.lt_succ_of_le hDivisor⟩
    · exact ⟨Nat.zero_le _, Nat.lt_succ_of_le hPhysical⟩
  · intro h
    exact ⟨Nat.le_of_lt_succ (h 3).2, (h 0).1, Nat.le_of_lt_succ (h 0).2,
      (h 1).1, Nat.le_of_lt_succ (h 2).2⟩

/-- The four-coordinate boxes selected by the physical bounds of one target. -/
def b22TargetBoxes (M n : ℕ) : Finset (Fin 4 → DyadicCell) :=
  dyadicRectangleCells (fun _ => b22BoxDepth M) (b22CutLower n) (b22CutUpper n M)

/-- Records in a fixed dyadic box, independent of the target. -/
def b22BoxAtoms (M : ℕ) (C : Fin 4 → DyadicCell) : Finset Atom :=
  (b22AmbientAtoms M).filter fun r => ∀ i, b22AtomCoordinates r i ∈ dyadicCell (C i)

theorem b22TargetBoxes_subset {M n : ℕ} (hPos : 1 ≤ n) (hn : n ≤ M) :
    b22TargetBoxes M n ⊆ dyadicRectangles (fun _ : Fin 4 => b22BoxDepth M) :=
  dyadicRectangleCells_subset _ _ _ (b22CutUpper_le_pow hPos hn)

theorem b22TargetBoxes_card_le (M n : ℕ) :
    (b22TargetBoxes M n).card ≤ (2 * (b22BoxDepth M + 1)) ^ 4 := by
  simpa only [b22TargetBoxes, prod_const, card_univ, Fintype.card_fin] using
    dyadicRectangleCells_card_le (fun _ => b22BoxDepth M) (b22CutLower n) (b22CutUpper n M)

theorem b22BoxAtoms_disjoint_of_same_levels (M : ℕ) {C D : Fin 4 → DyadicCell}
    (hLevels : ∀ i, (C i).1 = (D i).1) (hne : C ≠ D) :
    Disjoint (b22BoxAtoms M C) (b22BoxAtoms M D) :=
  Finset.disjoint_left.mpr fun _ hr hs =>
    Set.disjoint_left.mp (dyadicRectangle_disjoint_of_same_levels hLevels hne)
      (mem_filter.mp hr).2 (mem_filter.mp hs).2

/-- Exact expansion with the same atom weights in all the selected boxes. -/
theorem b22Atoms_sum_targetBoxes {A : Type*} [AddCommMonoid A] {M n : ℕ}
    (hPos : 1 ≤ n) (hn : n ≤ M) (f : Atom → A) :
    (∑ r ∈ atoms n .second, f r) =
      ∑ C ∈ b22TargetBoxes M n, ∑ r ∈ b22BoxAtoms M C, f r := by
  rw [b22Atoms_eq_coordinate_box hn]
  unfold b22TargetBoxes b22BoxAtoms
  convert dyadicRectangle_sum_filter (b22AmbientAtoms M) b22AtomCoordinates f
    (fun _ => b22BoxDepth M) (b22CutLower n) (b22CutUpper n M) (b22CutUpper_le_pow hPos hn) using 1
  · refine sum_congr ?_ fun _ _ => rfl
    exact Finset.ext fun _ => by simp only [mem_filter]
  · refine sum_congr rfl fun _ _ => sum_congr ?_ fun _ _ => rfl
    exact Finset.ext fun _ => by simp only [mem_filter]

/-- The phase coefficient is exactly the sum of the Fourier coefficients
of the fixed box products, at the original deep-arc mask for this target. -/
theorem b22PhaseValue_eq_dyadicFourier {M n : ℕ} (hPos : 1 ≤ n) (hn : n ≤ M)
    (u v : ℕ → ℕ → ℝ) (lhs rhs : ℕ → ℂ) :
    b22PhaseValue n u v lhs rhs =
      ∑ C ∈ b22TargetBoxes M n, ∑ D ∈ b22TargetBoxes M n,
        fourierCoeffOn (show (0 : ℝ) < 1 by norm_num)
          ((wideArcs n)ᶜ.indicator fun x =>
            atomFourierSeries (b22BoxAtoms M C) (fun r => (r.weight (u r.short) : ℂ) * lhs r.short) x *
              atomFourierSeries (b22BoxAtoms M D) (fun r => (r.weight (v r.short) : ℂ) * rhs r.short) x)
          (n : ℤ) := by
  let f (r t : Atom) : ℂ :=
    ((r.weight (u r.short) : ℂ) * lhs r.short) * ((t.weight (v t.short) : ℂ) * rhs t.short) *
      kernel (wideArcs n)ᶜ ((r.physical : ℤ) + t.physical - n)
  calc
    _ = ∑ r ∈ atoms n .second, ∑ t ∈ atoms n .second, f r t := by
      unfold b22PhaseValue
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by dsimp only [f]; ring
    _ = ∑ C ∈ b22TargetBoxes M n, ∑ D ∈ b22TargetBoxes M n,
        ∑ r ∈ b22BoxAtoms M C, ∑ t ∈ b22BoxAtoms M D, f r t := by
      rw [b22Atoms_sum_targetBoxes hPos hn (fun r => ∑ t ∈ atoms n .second, f r t)]
      refine sum_congr rfl fun C _ => ?_
      calc
        _ = ∑ r ∈ b22BoxAtoms M C, ∑ D ∈ b22TargetBoxes M n, ∑ t ∈ b22BoxAtoms M D, f r t :=
          sum_congr rfl fun r _ => b22Atoms_sum_targetBoxes hPos hn (f r)
        _ = _ := sum_comm
    _ = _ := by
      refine sum_congr rfl fun C _ => sum_congr rfl fun D _ => ?_
      rw [fourierCoeffOn_atomFourierProduct (wideArcs_measurable n).compl]

end

end B22SeparatedInteriorOffsetsRecoveryProof

end

section

open Finset Filter

namespace B22SeparatedInteriorOffsetsRecoveryProof

noncomputable section

private theorem one_half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num at h ⊢
  exact h

private theorem two_log_bound_of_pow_le {n k : ℕ} (h : 2 ^ k ≤ n) :
    (k : ℝ) ≤ 2 * Real.log (n : ℝ) := by
  have hp : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ k) hp
  rw [Real.log_pow] at hlog
  have hklog := mul_le_mul_of_nonneg_left one_half_le_log_two (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  linarith only [hklog, hlog]

theorem b22BoxDepth_add_one_le_logScale {M cap : ℕ} (hM : M + 1 ≤ 8 * (cap + 1)) :
    (↑(b22BoxDepth M + 1) : ℝ) ≤ 2 * b22VaughanLogScale cap := by
  have hL := b22VaughanLogScale_one_le cap
  by_cases h0 : b22BoxDepth M = 0
  · simp only [h0, zero_add, Nat.cast_one]
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have hp : 2 ^ k < M + 1 := Nat.pow_lt_of_lt_clog (by
    change k < b22BoxDepth M
    rw [hk]
    exact Nat.lt_succ_self k)
  have hLog := two_log_bound_of_pow_le hp.le
  have hBound := b22VaughanLogScale_bounds cap (M + 1) hM
  rw [hk]
  push_cast
  linarith only [hLog, hBound]

theorem b22EdgeTwo_monotone : Monotone edgeTwo := by
  intro m n hmn
  exact Nat.floor_mono (Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hmn) (by norm_num))

theorem b22EdgeTwo_le_self {n : ℕ} (hn : 1 ≤ n) : edgeTwo n ≤ n :=
  Nat.floor_le_of_le (Real.rpow_le_self_of_one_le (by exact_mod_cast hn) (by norm_num))

private theorem b22Height_monotone : Monotone height := by
  intro m n hmn
  unfold height
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (b22EdgeTwo_monotone hmn))
    (Nat.pow_le_pow_left (Nat.log_mono_right (Nat.add_le_add_right hmn 2)) _)

/-- All normalized widths in the ambient target interval. -/
def b22TargetArcWidths (X : ℕ) : Finset ℝ :=
  (Icc X (2 * X)).image b22NormalizedArcWidth

/-- One outer radius that includes the frozen wide arcs of every target
from X to 2X. -/
def b22OuterArcWidth (X : ℕ) : ℝ := (height (2 * X) : ℝ) / (X : ℝ)

theorem b22OuterArcWidth_nonneg (X : ℕ) : 0 ≤ b22OuterArcWidth X := by
  unfold b22OuterArcWidth
  positivity

theorem b22NormalizedArcWidth_le_outer {X n : ℕ} (hX : 1 ≤ X) (hXn : X ≤ n) (hn : n ≤ 2 * X) :
    b22NormalizedArcWidth n ≤ b22OuterArcWidth X := by
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (zero_lt_one.trans_le hX)
  unfold b22NormalizedArcWidth b22OuterArcWidth
  exact (div_le_div_of_nonneg_right (by exact_mod_cast b22Height_monotone hn) (Nat.cast_nonneg n)).trans <|
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hX0 (by exact_mod_cast hXn)

theorem b22TargetArcBoxDepth_le_logScale {X : ℕ} (hX : 1 ≤ X) :
    (↑(b22ArcBoxDepth (b22TargetArcWidths X) (edgeTwo (2 * X)) + 1) : ℝ) ≤
      2 * b22VaughanLogScale (2 * X) := by
  have hCap : 1 ≤ 2 * X := by omega
  have hQ := b22EdgeTwo_le_self hCap
  have hS : (b22TargetArcWidths X).card ≤ 2 * X + 1 := by
    classical
    have hSub : Icc X (2 * X) ⊆ range (2 * X + 1) :=
      fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
    simpa only [card_range, b22TargetArcWidths] using (card_image_le.trans (card_le_card hSub) :
      ((Icc X (2 * X)).image b22NormalizedArcWidth).card ≤ (range (2 * X + 1)).card)
  have hMax : max (edgeTwo (2 * X)) (b22TargetArcWidths X).card ≤ 2 * X + 1 :=
    max_le (hQ.trans (Nat.le_succ _)) hS
  change (↑(b22BoxDepth (max (edgeTwo (2 * X)) (b22TargetArcWidths X).card) + 1) : ℝ) ≤ _
  exact b22BoxDepth_add_one_le_logScale (by omega)

private theorem eventually_log_nat_sq_le_vaughanScale :
    ∀ᶠ X : ℕ in atTop, (Real.log (X : ℝ)) ^ 2 ≤ (b22VaughanScale X) ^ 4 := by
  have hCast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := hCast.eventually ((isLittleO_log_rpow_rpow_atTop (2 : ℝ)
    (show (0 : ℝ) < 1 / 6 by norm_num)).bound (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [hLog] with X h
  rw [b22VaughanScale_pow]
  norm_num only [Nat.cast_ofNat, show (4 / 24 : ℝ) = 1 / 6 by norm_num]
  simpa only [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (Real.log (X : ℝ))),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), one_mul] using h

/-- The common outer windows around reduced fractions are disjoint for all
sufficiently large ambient intervals. -/
theorem eventually_b22OuterArcWidth_small :
    ∀ᶠ X : ℕ in atTop, 2 * b22OuterArcWidth X * (edgeTwo (2 * X) : ℝ) < 1 := by
  let c : ℕ := 663553
  have hCast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop (c ^ 6),
    hCast.eventually (Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)),
    eventually_log_nat_sq_le_vaughanScale] with X hX hLarge hLog hLogSq
  let Q := edgeTwo (2 * X)
  let k := Nat.log 2 (2 * X + 2)
  let s := b22VaughanScale X
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (zero_lt_one.trans_le hX)
  have hs : 0 < s := zero_lt_one.trans_le (b22VaughanScale_one_le hX)
  have hX24 : s ^ 24 = (X : ℝ) := b22VaughanScale_pow_twentyFour X
  have hq : (Q : ℝ) ≤ 3 * s ^ 8 := by
    have h := (b22VaughanShortRange_scales hX).2
    push_cast at h
    change (Q : ℝ) + 1 ≤ 3 * s ^ 8 at h
    linarith only [h]
  have hK := two_log_bound_of_pow_le (Nat.pow_log_le_self 2 (show 2 * X + 2 ≠ 0 by omega))
  have hLog4 : Real.log (4 : ℝ) ≤ 3 := by
    exact (Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)).trans_eq (by norm_num)
  have hFour : (↑(2 * X + 2 : ℕ) : ℝ) ≤ 4 * (X : ℝ) := by exact_mod_cast (show 2 * X + 2 ≤ 4 * X by omega)
  have hL := Real.log_le_log (by positivity : (0 : ℝ) < (↑(2 * X + 2 : ℕ) : ℝ)) hFour
  rw [Real.log_mul (by norm_num) hX0.ne'] at hL
  change (k : ℝ) ≤ 2 * Real.log (↑(2 * X + 2 : ℕ) : ℝ) at hK
  have hk : (k : ℝ) ≤ 12 * Real.log (X : ℝ) := by linarith only [hK, hL, hLog4, hLog]
  have hk2 : (k : ℝ) ^ 2 ≤ 144 * s ^ 4 := calc
    _ ≤ (12 * Real.log (X : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg k) hk 2
    _ = 144 * (Real.log (X : ℝ)) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLogSq (by norm_num)
  have hc : (c : ℝ) ≤ s ^ 4 := by
    have hPower : ((c : ℝ) ^ 6) ≤ X := by exact_mod_cast hLarge
    have hScale : s ^ 4 = (X : ℝ) ^ (1 / 6 : ℝ) := by rw [b22VaughanScale_pow]; norm_num
    have hRoot : ((c : ℝ) ^ 6) ^ (1 / 6 : ℝ) = (c : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg c)]
      norm_num
    rw [hScale, ← hRoot]
    exact Real.rpow_le_rpow (by positivity) hPower (by norm_num)
  have hSmall : 2 * (256 * (Q : ℝ) * (k : ℝ) ^ 2) * (Q : ℝ) < (X : ℝ) := calc
    _ = 512 * (Q : ℝ) ^ 2 * (k : ℝ) ^ 2 := by ring
    _ ≤ 512 * (3 * s ^ 8) ^ 2 * (144 * s ^ 4) := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg Q) hq 2) (by norm_num))
        hk2 (sq_nonneg _) (by positivity)
    _ = 663552 * s ^ 20 := by ring
    _ < s ^ 4 * s ^ 20 := by
      apply mul_lt_mul_of_pos_right _ (pow_pos hs 20)
      exact (show (663552 : ℝ) < c by norm_num [c]).trans_le hc
    _ = (X : ℝ) := by rw [← pow_add]; exact hX24
  unfold b22OuterArcWidth
  have hHeight : (height (2 * X) : ℝ) = 256 * (Q : ℝ) * (k : ℝ) ^ 2 := by
    unfold height Q k
    push_cast
    rfl
  rw [hHeight, ← mul_div_assoc, div_mul_eq_mul_div]
  exact (div_lt_iff₀ hX0).2 (by simpa only [one_mul] using hSmall)

end

end B22SeparatedInteriorOffsetsRecoveryProof

end
