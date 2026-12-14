import Mathlib
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle009

section
namespace SmoothPred

open scoped Classical


noncomputable def circleDist (x : ℝ) : ℝ := |x - (round x : ℝ)|

theorem circleDist_nonneg (x : ℝ) : 0 ≤ circleDist x := abs_nonneg _

theorem circleDist_le_abs_sub_int (x : ℝ) (m : ℤ) :
    circleDist x ≤ |x - (m : ℝ)| :=
  round_le x m

private theorem circleDist_neg_le (x : ℝ) : circleDist (-x) ≤ circleDist x := by
  calc
    circleDist (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| :=
      circleDist_le_abs_sub_int _ _
    _ = |-(x - (round x : ℝ))| := by rw [Int.cast_neg]; congr 1 <;> ring
    _ = circleDist x := abs_neg _

theorem circleDist_neg (x : ℝ) : circleDist (-x) = circleDist x :=
  le_antisymm (circleDist_neg_le x) (by simpa only [neg_neg] using circleDist_neg_le (-x))

theorem circleDist_le_add_abs_sub (x y : ℝ) :
    circleDist x ≤ circleDist y + |x - y| := by
  calc
    circleDist x ≤ |x - (round y : ℝ)| := circleDist_le_abs_sub_int _ _
    _ = |(y - (round y : ℝ)) + (x - y)| := by congr 1 <;> ring
    _ ≤ circleDist y + |x - y| := abs_add_le _ _

private theorem circleDist_rational_ge {b : ℤ} {r j : ℕ} (hr : 0 < r)
    (hcop : Int.gcd b (r : ℤ) = 1) (hj : 0 < j) (hjr : j < r) :
    1 / (r : ℝ) ≤ circleDist ((b : ℝ) / (r : ℝ) * (j : ℝ)) := by
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  let q : ℝ := (b : ℝ) / (r : ℝ) * (j : ℝ)
  let z : ℤ := round q
  let n : ℤ := b * (j : ℤ) - z * (r : ℤ)
  have hn : n ≠ 0 := by
    intro hz
    have heq : b * (j : ℤ) = z * (r : ℤ) := sub_eq_zero.mp hz
    have hd : (r : ℤ) ∣ b * (j : ℤ) := ⟨z, heq.trans (mul_comm z (r : ℤ))⟩
    have hdj : (r : ℤ) ∣ (j : ℤ) :=
      Int.dvd_of_dvd_mul_right_of_gcd_one hd ((Int.gcd_comm _ _).trans hcop)
    exact (not_le_of_gt hjr) (Nat.le_of_dvd hj (Int.natCast_dvd_natCast.mp hdj))
  have hnum : (1 : ℝ) ≤ |(n : ℝ)| := by
    have hnumInt : (1 : ℤ) ≤ |n| := by
      have hnpos : 0 < |n| := abs_pos.mpr hn
      omega
    exact_mod_cast hnumInt
  have hq : (n : ℝ) / (r : ℝ) = q - (z : ℝ) := by
    dsimp only [n, q]
    push_cast
    field_simp [hrpos.ne'] <;> ring
  calc
    1 / (r : ℝ) ≤ |(n : ℝ)| / (r : ℝ) := div_le_div_of_nonneg_right hnum hrpos.le
    _ = |(n : ℝ) / (r : ℝ)| := by rw [abs_div, abs_of_pos hrpos]
    _ = circleDist q := by rw [hq]; rfl


theorem circleDist_mul_ge_of_approx {a : ℝ} {b : ℤ} {r j : ℕ} (hr : 0 < r)
    (hcop : Int.gcd b (r : ℤ) = 1) (happrox : |a - (b : ℝ) / (r : ℝ)| ≤ 1 / (r : ℝ) ^ 2)
    (hj : 0 < j) (hjr : 2 * j ≤ r) :
    1 / (2 * (r : ℝ)) ≤ circleDist (a * (j : ℝ)) := by
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have htwo : 0 < 2 * (r : ℝ) := by positivity
  have hjr' : 2 * (j : ℝ) ≤ (r : ℝ) := by exact_mod_cast hjr
  have herror : |(b : ℝ) / (r : ℝ) * (j : ℝ) - a * (j : ℝ)| ≤ 1 / (2 * (r : ℝ)) := by
    have hjnonneg : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    rw [← sub_mul, abs_mul, abs_of_nonneg hjnonneg]
    calc
      _ = |a - (b : ℝ) / (r : ℝ)| * (j : ℝ) := by rw [abs_sub_comm]
      _ ≤ (1 / (r : ℝ) ^ 2) * (j : ℝ) :=
        mul_le_mul_of_nonneg_right happrox (Nat.cast_nonneg j)
      _ = (j : ℝ) / (r : ℝ) ^ 2 := one_div_mul_eq_div _ _
      _ ≤ 1 / (2 * (r : ℝ)) := by
        rw [div_le_div_iff₀ (pow_pos hrpos 2) htwo]
        nlinarith only [mul_le_mul_of_nonneg_right hjr' hrpos.le]
  have hrational := circleDist_rational_ge hr hcop hj (by omega : j < r)
  have hdist := hrational.trans (circleDist_le_add_abs_sub
    ((b : ℝ) / (r : ℝ) * (j : ℝ)) (a * (j : ℝ)))
  have hsplit : 1 / (r : ℝ) = 1 / (2 * (r : ℝ)) + 1 / (2 * (r : ℝ)) := by
    field_simp [hrpos.ne'] <;> ring
  rw [hsplit] at hdist
  linarith only [hdist, herror]


theorem circleDist_sub_mul_ge_of_approx {a : ℝ} {b : ℤ} {r k l : ℕ} (hr : 0 < r)
    (hcop : Int.gcd b (r : ℤ) = 1) (happrox : |a - (b : ℝ) / (r : ℝ)| ≤ 1 / (r : ℝ) ^ 2)
    (hne : k ≠ l) (hkl : 2 * ((k : ℤ) - (l : ℤ)).natAbs ≤ r) :
    1 / (2 * (r : ℝ)) ≤ circleDist (a * (k : ℝ) - a * (l : ℝ)) := by
  have ordered (u v : ℕ) (hvu : v ≤ u) (hne' : u ≠ v) (hbound : 2 * (u - v) ≤ r) :
      1 / (2 * (r : ℝ)) ≤ circleDist (a * (u : ℝ) - a * (v : ℝ)) := by
    have hcast : ((u - v : ℕ) : ℝ) = (u : ℝ) - (v : ℝ) := Nat.cast_sub hvu
    have heq : a * (u : ℝ) - a * (v : ℝ) = a * ((u - v : ℕ) : ℝ) := by
      rw [hcast]
      ring
    rw [heq]
    exact circleDist_mul_ge_of_approx hr hcop happrox (by omega : 0 < u - v) hbound
  rcases le_total l k with hlk | hkl'
  · exact ordered k l hlk hne (by omega)
  · rw [← circleDist_neg (a * (k : ℝ) - a * (l : ℝ)), neg_sub]
    exact ordered l k hkl' hne.symm (by omega)


theorem circleDist_sub_le_signed (x y : ℝ) :
    circleDist (x - y) ≤ |(x - (round x : ℝ)) - (y - (round y : ℝ))| := by
  calc
    circleDist (x - y) ≤ |(x - y) - ((round x - round y : ℤ) : ℝ)| :=
      circleDist_le_abs_sub_int _ _
    _ = |(x - (round x : ℝ)) - (y - (round y : ℝ))| := by
      rw [Int.cast_sub]
      congr 1 <;> ring

private theorem card_real_packing {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {L H δ : ℝ} (hLH : L ≤ H) (hδ : 0 < δ)
    (hf : ∀ i ∈ s, L ≤ f i ∧ f i ≤ H)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ |f i - f j|) :
    (s.card : ℝ) ≤ 1 + (H - L) / δ := by
  let bin (i : ι) : ℕ := ⌊(f i - L) / δ⌋₊
  have hmaps : ∀ i ∈ s, bin i ∈ Finset.range (⌊(H - L) / δ⌋₊ + 1) := by
    intro i hi
    rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right (hf i hi).2 L) hδ.le)
  have hinj : Set.InjOn bin ↑s := by
    intro i hi j hj heq
    by_contra hne
    have hi₀ : 0 ≤ (f i - L) / δ := div_nonneg (sub_nonneg.mpr (hf i hi).1) hδ.le
    have hj₀ : 0 ≤ (f j - L) / δ := div_nonneg (sub_nonneg.mpr (hf j hj).1) hδ.le
    have hile := Nat.floor_le hi₀
    have hjle := Nat.floor_le hj₀
    have hilt := Nat.lt_floor_add_one ((f i - L) / δ)
    have hjlt := Nat.lt_floor_add_one ((f j - L) / δ)
    dsimp only [bin] at heq
    rw [heq] at hile hilt
    have hab : |(f i - L) / δ - (f j - L) / δ| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    have hrewrite : (f i - L) / δ - (f j - L) / δ = (f i - f j) / δ := by ring
    rw [hrewrite, abs_div, abs_of_pos hδ, div_lt_one hδ] at hab
    exact (not_lt_of_ge (hsep i hi j hj hne)) hab
  have hcard : s.card ≤ ⌊(H - L) / δ⌋₊ + 1 := by
    calc
      s.card = (s.image bin).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (⌊(H - L) / δ⌋₊ + 1)).card :=
        Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = ⌊(H - L) / δ⌋₊ + 1 := Finset.card_range _
  have hcast : (s.card : ℝ) ≤ (⌊(H - L) / δ⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  have hfloor := Nat.floor_le (div_nonneg (sub_nonneg.mpr hLH) hδ.le)
  linarith only [hcast, hfloor]


theorem circleDist_card_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {r : ℕ} {t : ℝ}
    (hr : 0 < r) (ht : 0 ≤ t)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 / (2 * (r : ℝ)) ≤ circleDist (f i - f j)) :
    ((s.filter (fun i => circleDist (f i) ≤ t)).card : ℝ) ≤ 1 + 4 * (r : ℝ) * t := by
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  let S := s.filter (fun i => circleDist (f i) ≤ t)
  let g (i : ι) : ℝ := f i - (round (f i) : ℝ)
  have hball : ∀ i ∈ S, -t ≤ g i ∧ g i ≤ t :=
    fun i hi => abs_le.mp (Finset.mem_filter.mp hi).2
  have hg : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 1 / (2 * (r : ℝ)) ≤ |g i - g j| := by
    intro i hi j hj hne
    exact (hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hne).trans
      (circleDist_sub_le_signed (f i) (f j))
  calc
    (S.card : ℝ) ≤ 1 + (t - -t) / (1 / (2 * (r : ℝ))) :=
      card_real_packing S g (by linarith : -t ≤ t) (by positivity) hball hg
    _ = 1 + 4 * (r : ℝ) * t := by
      field_simp [hrpos.ne'] <;> ring

end SmoothPred

end


section
namespace SmoothPred

open scoped BigOperators Classical


noncomputable def truncatedCircleInv (U x : ℝ) : ℝ :=
  if circleDist x = 0 then U else min U (1 / circleDist x)

theorem truncatedCircleInv_of_zero (U : ℝ) {x : ℝ} (hx : circleDist x = 0) :
    truncatedCircleInv U x = U := by
  simp [truncatedCircleInv, hx]

theorem truncatedCircleInv_nonneg {U : ℝ} (hU : 0 ≤ U) (x : ℝ) :
    0 ≤ truncatedCircleInv U x := by
  unfold truncatedCircleInv
  split_ifs
  · exact hU
  · exact le_min hU (div_nonneg zero_le_one (circleDist_nonneg x))

theorem truncatedCircleInv_le (U x : ℝ) : truncatedCircleInv U x ≤ U := by
  unfold truncatedCircleInv
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

private theorem truncatedCircleInv_le_smooth {U : ℝ} (hU : 0 < U) (x : ℝ) :
    truncatedCircleInv U x ≤ 2 / (circleDist x + 1 / U) := by
  have hrecip : 0 < 1 / U := one_div_pos.mpr hU
  have hd : 0 < circleDist x + 1 / U := by linarith only [circleDist_nonneg x, hrecip]
  have hleft : truncatedCircleInv U x * circleDist x ≤ 1 := by
    by_cases hx : circleDist x = 0
    · simp [hx]
    · simp only [truncatedCircleInv, hx, ↓reduceIte]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (circleDist_nonneg x)).trans_eq
        (div_mul_cancel₀ _ hx)
  have hright : truncatedCircleInv U x * (1 / U) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (truncatedCircleInv_le U x) hrecip.le).trans_eq
      (mul_one_div_cancel hU.ne')
  rw [le_div_iff₀ hd, mul_add]
  linarith only [hleft, hright]


private noncomputable def spacingPotential (U D : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => U ^ 2 + (2 * D) ^ 2 * (1 / (D / U) - 1 / (D / U + (n : ℝ)))

private theorem spacingPotential_step {U D x : ℝ} {n : ℕ} (hU : 0 < U) (hD : 0 < D)
    (hn : (n : ℝ) ≤ D * circleDist x) :
    spacingPotential U D n + truncatedCircleInv U x ^ 2 ≤ spacingPotential U D (n + 1) := by
  cases n with
  | zero =>
      simpa [spacingPotential] using
        pow_le_pow_left₀ (truncatedCircleInv_nonneg hU.le x) (truncatedCircleInv_le U x) 2
  | succ n =>
      let z := D / U + (n : ℝ)
      have hz : 0 < z := by dsimp only [z]; positivity
      have hz' : 0 < z + 1 := by linarith only [hz]
      have hd : 0 < circleDist x + 1 / U := by
        linarith only [circleDist_nonneg x, one_div_pos.mpr hU]
      have hscale : z + 1 ≤ D * (circleDist x + 1 / U) := by
        calc
          z + 1 = ((n + 1 : ℕ) : ℝ) + D / U := by dsimp [z]; push_cast; ring
          _ ≤ D * circleDist x + D / U := add_le_add hn le_rfl
          _ = D * (circleDist x + 1 / U) := by rw [mul_add, mul_one_div]
      have hfrac : truncatedCircleInv U x ≤ (2 * D) / (z + 1) := by
        calc
          _ ≤ 2 / (circleDist x + 1 / U) := truncatedCircleInv_le_smooth hU x
          _ = (2 * D) / (D * (circleDist x + 1 / U)) := by
            field_simp [hD.ne', hd.ne'] <;> ring
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hz' hscale
      have hinv : 1 / (z + 1) ^ 2 ≤ 1 / z - 1 / (z + 1) := by
        calc
          _ ≤ 1 / (z * (z + 1)) := one_div_le_one_div_of_le (mul_pos hz hz')
            (by nlinarith only [hz])
          _ = _ := by field_simp [hz.ne', hz'.ne'] <;> ring
      have hterm : truncatedCircleInv U x ^ 2 ≤ (2 * D) ^ 2 * (1 / z - 1 / (z + 1)) := by
        calc
          _ ≤ ((2 * D) / (z + 1)) ^ 2 :=
            pow_le_pow_left₀ (truncatedCircleInv_nonneg hU.le x) hfrac 2
          _ = (2 * D) ^ 2 * (1 / (z + 1) ^ 2) := by rw [div_pow, mul_one_div]
          _ ≤ _ := mul_le_mul_of_nonneg_left hinv (sq_nonneg _)
      have hstep : spacingPotential U D (n + 1 + 1) =
          spacingPotential U D (n + 1) + (2 * D) ^ 2 * (1 / z - 1 / (z + 1)) := by
        simp only [spacingPotential, Nat.cast_succ, z]
        rw [← add_assoc (D / U) (n : ℝ) 1]
        ring
      rw [hstep]
      exact add_le_add le_rfl hterm


theorem sum_truncatedCircleInv_sq_of_separated {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    {r : ℕ} {U : ℝ} (hr : 0 < r) (hU : 1 ≤ U)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 / (2 * (r : ℝ)) ≤ circleDist (f i - f j)) :
    ∑ i ∈ s, truncatedCircleInv U (f i) ^ 2 ≤ U ^ 2 + 16 * (r : ℝ) * U := by
  classical
  let D : ℝ := 4 * (r : ℝ)
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hD : 0 < D := by dsimp [D]; positivity
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hsum : ∑ i ∈ s, truncatedCircleInv U (f i) ^ 2 ≤ spacingPotential U D s.card := by
    revert hsep
    refine s.strongInductionOn ?_
    intro s ih hsep
    by_cases hs : s.Nonempty
    · obtain ⟨i, hi, hmax⟩ := s.exists_max_image (fun j => circleDist (f j)) hs
      have hfilter : s.filter (fun j => circleDist (f j) ≤ circleDist (f i)) = s :=
        Finset.filter_eq_self.mpr hmax
      have hcard := circleDist_card_le s f hr (circleDist_nonneg (f i)) hsep
      rw [hfilter] at hcard
      have hsucc : (s.erase i).card + 1 = s.card := Finset.card_erase_add_one hi
      have hsuccR : ((s.erase i).card : ℝ) + 1 = (s.card : ℝ) := by exact_mod_cast hsucc
      have hrank : ((s.erase i).card : ℝ) ≤ D * circleDist (f i) := by
        dsimp only [D]
        linarith only [hcard, hsuccR]
      have hprev := ih (s.erase i) (Finset.erase_ssubset hi) (fun j hj k hk hjk =>
        hsep j (Finset.mem_of_mem_erase hj) k (Finset.mem_of_mem_erase hk) hjk)
      calc
        (∑ j ∈ s, truncatedCircleInv U (f j) ^ 2) =
            (∑ j ∈ s.erase i, truncatedCircleInv U (f j) ^ 2) + truncatedCircleInv U (f i) ^ 2 :=
          (Finset.sum_erase_add s (fun j => truncatedCircleInv U (f j) ^ 2) hi).symm
        _ ≤ spacingPotential U D (s.erase i).card + truncatedCircleInv U (f i) ^ 2 :=
          by linarith only [hprev]
        _ ≤ spacingPotential U D ((s.erase i).card + 1) :=
          spacingPotential_step hUpos hD hrank
        _ = spacingPotential U D s.card := by rw [hsucc]
    · have hempty : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simp [hempty, spacingPotential]
  have hcap (n : ℕ) : spacingPotential U D n ≤ U ^ 2 + 4 * D * U := by
    cases n with
    | zero =>
        simp only [spacingPotential]
        positivity
    | succ n =>
        have hid : (2 * D) ^ 2 * (1 / (D / U)) = 4 * D * U := by
          field_simp [hD.ne', hUpos.ne'] <;> ring
        have htail : 0 ≤ (2 * D) ^ 2 * (1 / (D / U + (n : ℝ))) := by positivity
        simp only [spacingPotential, mul_sub, hid]
        linarith only [htail]
  calc
    _ ≤ spacingPotential U D s.card := hsum
    _ ≤ U ^ 2 + 4 * D * U := hcap _
    _ = U ^ 2 + 16 * (r : ℝ) * U := by dsimp [D]; ring


theorem sum_Icc_truncatedCircleInv_sq_le {a : ℝ} {b : ℤ} {r : ℕ} (hr : 0 < r)
    (hcop : Int.gcd b (r : ℤ) = 1) (happrox : |a - (b : ℝ) / (r : ℝ)| ≤ 1 / (r : ℝ) ^ 2)
    (Z : ℕ) {U : ℝ} (hU : 1 ≤ U) :
    ∑ k ∈ Finset.Icc 1 Z, truncatedCircleInv U (a * (k : ℝ)) ^ 2 ≤
      32 * ((Z : ℝ) / (r : ℝ) + 1) * (U ^ 2 + (r : ℝ) * U) := by
  let L := r / 2 + 1
  let S := Finset.Icc 1 Z
  let N := Z / L + 1
  let B := U ^ 2 + 16 * (r : ℝ) * U
  have hL : 0 < L := by dsimp [L]; omega
  have hrpos : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hLpos : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hUpos : 0 < U := zero_lt_one.trans_le hU
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hmaps : ∀ k ∈ S, k / L ∈ Finset.range N := by
    intro k hk
    have hkZ : k ≤ Z := (Finset.mem_Icc.mp hk).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hkZ))
  have hblock (j : ℕ) :
      ∑ k ∈ S.filter (fun k => k / L = j), truncatedCircleInv U (a * (k : ℝ)) ^ 2 ≤ B := by
    apply sum_truncatedCircleInv_sq_of_separated _ _ hr hU
    intro k hk l hl hne
    have hkq : k / L = j := (Finset.mem_filter.mp hk).2
    have hlq : l / L = j := (Finset.mem_filter.mp hl).2
    have hklo : j * L ≤ k := hkq ▸ Nat.div_mul_le_self k L
    have hllo : j * L ≤ l := hlq ▸ Nat.div_mul_le_self l L
    have hkhi : k < (j + 1) * L := hkq ▸
      (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self (k / L))
    have hlhi : l < (j + 1) * L := hlq ▸
      (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self (l / L))
    simp only [Nat.add_mul, one_mul] at hkhi hlhi
    have hdiff : ((k : ℤ) - (l : ℤ)).natAbs < L := by omega
    have hnear : 2 * ((k : ℤ) - (l : ℤ)).natAbs ≤ r := by
      dsimp only [L] at hdiff
      omega
    exact circleDist_sub_mul_ge_of_approx hr hcop happrox hne hnear
  have hsize : r ≤ 2 * L := by dsimp [L]; omega
  have hsizeR : (r : ℝ) ≤ 2 * (L : ℝ) := by exact_mod_cast hsize
  have hratio : (Z : ℝ) / (L : ℝ) ≤ 2 * ((Z : ℝ) / (r : ℝ)) := by
    calc
      _ ≤ (Z : ℝ) / ((r : ℝ) / 2) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg Z) (by positivity) (by linarith only [hsizeR])
      _ = _ := by field_simp [hrpos.ne']
  have hN : (N : ℝ) ≤ 2 * ((Z : ℝ) / (r : ℝ) + 1) := by
    dsimp only [N]
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hratio, (Nat.cast_div_le : ((Z / L : ℕ) : ℝ) ≤ (Z : ℝ) / (L : ℝ))]
  calc
    (∑ k ∈ S, truncatedCircleInv U (a * (k : ℝ)) ^ 2) =
        ∑ j ∈ Finset.range N, ∑ k ∈ S.filter (fun k => k / L = j),
          truncatedCircleInv U (a * (k : ℝ)) ^ 2 :=
      (Finset.sum_fiberwise_of_maps_to hmaps (fun k => truncatedCircleInv U (a * (k : ℝ)) ^ 2)).symm
    _ ≤ ∑ _j ∈ Finset.range N, B := Finset.sum_le_sum (fun j _ => hblock j)
    _ = (N : ℝ) * B := by simp
    _ ≤ 2 * ((Z : ℝ) / (r : ℝ) + 1) * B := mul_le_mul_of_nonneg_right hN hB
    _ ≤ 32 * ((Z : ℝ) / (r : ℝ) + 1) * (U ^ 2 + (r : ℝ) * U) := by
      have hBC : B ≤ 16 * (U ^ 2 + (r : ℝ) * U) := by
        dsimp [B]
        nlinarith only [sq_nonneg U]
      calc
        _ ≤ 2 * ((Z : ℝ) / (r : ℝ) + 1) * (16 * (U ^ 2 + (r : ℝ) * U)) :=
          mul_le_mul_of_nonneg_left hBC (by positivity)
        _ = _ := by ring

end SmoothPred

end


section
namespace SmoothPred

open scoped BigOperators


noncomputable def addPhase (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

theorem addPhase_add (x y : ℝ) : addPhase (x + y) = addPhase x * addPhase y := by
  unfold addPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem addPhase_zero : addPhase 0 = 1 := by simp [addPhase]

@[simp] theorem norm_addPhase (x : ℝ) : ‖addPhase x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem addPhase_neg (x : ℝ) : addPhase (-x) = (addPhase x)⁻¹ := by
  unfold addPhase
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

@[simp] theorem addPhase_intCast (n : ℤ) : addPhase (n : ℝ) = 1 := by
  unfold addPhase
  have heq : (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [heq]
  exact Complex.exp_int_mul_two_pi_mul_I n

@[simp] theorem addPhase_add_int (x : ℝ) (n : ℤ) :
    addPhase (x + (n : ℝ)) = addPhase x := by
  rw [addPhase_add, addPhase_intCast, mul_one]

theorem addPhase_mul_nat (x : ℝ) (n : ℕ) :
    addPhase (x * (n : ℝ)) = addPhase x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, addPhase_add, ih, pow_succ]

theorem addPhase_eq_one_of_circleDist_zero {x : ℝ} (hx : circleDist x = 0) :
    addPhase x = 1 := by
  have heq : x = (round x : ℝ) := sub_eq_zero.mp (abs_eq_zero.mp hx)
  rw [heq, addPhase_intCast]


theorem four_mul_circleDist_le_norm_addPhase_sub_one (x : ℝ) :
    4 * circleDist x ≤ ‖addPhase x - 1‖ := by
  let y := x - (round x : ℝ)
  have hy : |y| = circleDist x := rfl
  have hhalf : |y| ≤ 1 / 2 := abs_sub_round x
  have hshift : addPhase x = addPhase y := by
    simpa only [y, sub_add_cancel] using addPhase_add_int y (round x)
  have hpi : |Real.pi * y| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hhalf Real.pi_pos.le
  have hsin := Real.mul_abs_le_abs_sin hpi
  have hnorm : ‖addPhase y - 1‖ = 2 * |Real.sin (Real.pi * y)| := by
    calc
      _ = ‖(2 : ℝ) * Real.sin ((2 * Real.pi * y) / 2)‖ := by
        unfold addPhase
        rw [mul_comm _ Complex.I]
        exact Complex.norm_exp_I_mul_ofReal_sub_one _
      _ = _ := by
        rw [show (2 * Real.pi * y) / 2 = Real.pi * y by ring,
          Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have heq : 2 / Real.pi * |Real.pi * y| = 2 * |y| := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    field_simp [Real.pi_ne_zero]
  rw [hshift, hnorm, ← hy]
  linarith only [hsin, heq]

theorem norm_sum_Ioc_addPhase_le_length (a : ℝ) (u v : ℕ) :
    ‖∑ n ∈ Finset.Ioc u v, addPhase (a * (n : ℝ))‖ ≤ ((v - u : ℕ) : ℝ) := by
  calc
    ‖∑ n ∈ Finset.Ioc u v, addPhase (a * (n : ℝ))‖ ≤
        ∑ n ∈ Finset.Ioc u v, ‖addPhase (a * (n : ℝ))‖ := norm_sum_le _ _
    _ = ((v - u : ℕ) : ℝ) := by simp

private theorem sum_Ioc_addPhase_mul_sub_one (a : ℝ) {u v : ℕ} (huv : u ≤ v) :
    (∑ n ∈ Finset.Ioc u v, addPhase (a * (n : ℝ))) * (addPhase a - 1) =
      addPhase (a * ((v + 1 : ℕ) : ℝ)) - addPhase (a * ((u + 1 : ℕ) : ℝ)) := by
  have hIoc : Finset.Ioc u v = Finset.Ico (u + 1) (v + 1) := by
    ext n
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  simpa only [hIoc, addPhase_mul_nat] using
    geom_sum_Ico_mul (addPhase a) (m := u + 1) (n := v + 1) (by omega)

theorem norm_sum_Ioc_addPhase_le_inv_two_circleDist (a : ℝ) (u v : ℕ)
    (ha : 0 < circleDist a) :
    ‖∑ n ∈ Finset.Ioc u v, addPhase (a * (n : ℝ))‖ ≤ 1 / (2 * circleDist a) := by
  by_cases huv : u ≤ v
  · let S := ∑ n ∈ Finset.Ioc u v, addPhase (a * (n : ℝ))
    have htel : S * (addPhase a - 1) =
        addPhase (a * ((v + 1 : ℕ) : ℝ)) - addPhase (a * ((u + 1 : ℕ) : ℝ)) :=
      sum_Ioc_addPhase_mul_sub_one a huv
    have hnum : ‖S‖ * ‖addPhase a - 1‖ ≤ 2 := by
      rw [← norm_mul, htel]
      refine (norm_sub_le _ _).trans_eq ?_
      rw [norm_addPhase, norm_addPhase]
      norm_num
    have hbound : ‖S‖ * (4 * circleDist a) ≤ 2 :=
      (mul_le_mul_of_nonneg_left (four_mul_circleDist_le_norm_addPhase_sub_one a)
        (norm_nonneg S)).trans hnum
    change ‖S‖ ≤ 1 / (2 * circleDist a)
    calc
      _ ≤ 2 / (4 * circleDist a) := (le_div_iff₀ (by positivity)).mpr hbound
      _ = _ := by field_simp [ha.ne'] <;> ring
  · have hzero : ((v - u : ℕ) : ℝ) = 0 := by rw [Nat.sub_eq_zero_of_le (by omega)]; simp
    exact (norm_sum_Ioc_addPhase_le_length a u v).trans (by rw [hzero]; positivity)


theorem norm_sum_Ioc_addPhase_le_truncated (a : ℝ) (u v : ℕ) {U : ℝ}
    (hlen : ((v - u : ℕ) : ℝ) ≤ U) :
    ‖∑ n ∈ Finset.Ioc u v, addPhase (a * (n : ℝ))‖ ≤ truncatedCircleInv U a := by
  have hlength := (norm_sum_Ioc_addPhase_le_length a u v).trans hlen
  by_cases ha : circleDist a = 0
  · simpa only [truncatedCircleInv_of_zero U ha] using hlength
  · have hpos : 0 < circleDist a := lt_of_le_of_ne (circleDist_nonneg a) (fun h => ha h.symm)
    simp only [truncatedCircleInv, ha, ↓reduceIte]
    refine le_min hlength ((norm_sum_Ioc_addPhase_le_inv_two_circleDist a u v hpos).trans ?_)
    exact one_div_le_one_div_of_le hpos (by linarith only [hpos])

theorem norm_sum_Ioc_addPhase_affine_le_truncated (c a : ℝ) (u v : ℕ) {U : ℝ}
    (hlen : ((v - u : ℕ) : ℝ) ≤ U) :
    ‖∑ n ∈ Finset.Ioc u v, addPhase (c + a * (n : ℝ))‖ ≤ truncatedCircleInv U a := by
  simpa only [addPhase_add, ← Finset.mul_sum, norm_mul, norm_addPhase, one_mul] using
    norm_sum_Ioc_addPhase_le_truncated a u v hlen

theorem norm_sum_Ioc_addPhase_progression_le_truncated (a b d : ℝ) (u v : ℕ) {U : ℝ}
    (hlen : ((v - u : ℕ) : ℝ) ≤ U) :
    ‖∑ n ∈ Finset.Ioc u v, addPhase (a * (b + d * (n : ℝ)))‖ ≤
      truncatedCircleInv U (a * d) := by
  simpa only [mul_add, mul_assoc] using
    norm_sum_Ioc_addPhase_affine_le_truncated (a * b) (a * d) u v hlen


theorem sum_Icc_norm_sum_Ioc_addPhase_affine_sq_le {a : ℝ} {b : ℤ} {r : ℕ} (hr : 0 < r)
    (hcop : Int.gcd b (r : ℤ) = 1) (happrox : |a - (b : ℝ) / (r : ℝ)| ≤ 1 / (r : ℝ) ^ 2)
    (Z : ℕ) (c : ℕ → ℝ) (u v : ℕ → ℕ) {U : ℝ} (hU : 1 ≤ U)
    (hlen : ∀ k ∈ Finset.Icc 1 Z, ((v k - u k : ℕ) : ℝ) ≤ U) :
    ∑ k ∈ Finset.Icc 1 Z, ‖∑ n ∈ Finset.Ioc (u k) (v k),
      addPhase (c k + (a * (k : ℝ)) * (n : ℝ))‖ ^ 2 ≤
      32 * ((Z : ℝ) / (r : ℝ) + 1) * (U ^ 2 + (r : ℝ) * U) := by
  refine le_trans (Finset.sum_le_sum ?_) (sum_Icc_truncatedCircleInv_sq_le hr hcop happrox Z hU)
  intro k hk
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_sum_Ioc_addPhase_affine_le_truncated (c k) (a * (k : ℝ)) (u k) (v k) (hlen k hk)) 2

theorem sum_Icc_norm_sum_Ioc_addPhase_sq_le {a : ℝ} {b : ℤ} {r : ℕ} (hr : 0 < r)
    (hcop : Int.gcd b (r : ℤ) = 1) (happrox : |a - (b : ℝ) / (r : ℝ)| ≤ 1 / (r : ℝ) ^ 2)
    (Z : ℕ) (u v : ℕ → ℕ) {U : ℝ} (hU : 1 ≤ U)
    (hlen : ∀ k ∈ Finset.Icc 1 Z, ((v k - u k : ℕ) : ℝ) ≤ U) :
    ∑ k ∈ Finset.Icc 1 Z, ‖∑ n ∈ Finset.Ioc (u k) (v k),
      addPhase ((a * (k : ℝ)) * (n : ℝ))‖ ^ 2 ≤
      32 * ((Z : ℝ) / (r : ℝ) + 1) * (U ^ 2 + (r : ℝ) * U) := by
  simpa only [zero_add] using
    sum_Icc_norm_sum_Ioc_addPhase_affine_sq_le hr hcop happrox Z (fun _ => 0) u v hU hlen

end SmoothPred

end


section
namespace SmoothPred

open Finset
open scoped BigOperators


theorem norm_cyclicFourierCoeff_cyclicIntegerInterval_le
    (Q : ℕ) [NeZero Q] (l u : ℤ) (k : ZMod Q) :
    ‖cyclicFourierCoeff Q (cyclicIntegerInterval Q l u) k‖ ≤
      if k = 0 then (1 : ℝ) else 1 / (2 * min (k.val : ℝ) ((Q : ℝ) - k.val)) := by
  classical
  let A := l.toNat
  let B := min Q (u + 1).toNat
  let a : ℝ := -((k.val : ℝ) / (Q : ℝ))
  have hmem (n : ℕ) :
      n + 1 ∈ Ioc A B ↔ n < Q ∧ (l ≤ (n : ℤ) ∧ (n : ℤ) ≤ u) := by
    simp only [A, B, mem_Ioc, le_min_iff]
    omega
  have hchar (z : ZMod Q) : ZMod.stdAddChar (-(z * k)) = addPhase (a * (z.val : ℝ)) := by
    have hcast : ((-((z.val : ℤ) * (k.val : ℤ)) : ℤ) : ZMod Q) = -(z * k) := by
      simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [← hcast, ZMod.stdAddChar_coe, addPhase]
    congr 1
    dsimp only [a]
    push_cast
    ring
  let residues := (univ : Finset (ZMod Q)).filter
    (fun z => l ≤ (z.val : ℤ) ∧ (z.val : ℤ) ≤ u)
  have hdft : ZMod.dft (cyclicIntegerInterval Q l u) k =
      ∑ z ∈ residues, addPhase (a * (z.val : ℝ)) := by
    rw [ZMod.dft_apply]
    dsimp only [residues]
    rw [sum_filter]
    refine sum_congr rfl ?_
    intro z _
    by_cases hz : l ≤ (z.val : ℤ) ∧ (z.val : ℤ) ≤ u
    · simp only [cyclicIntegerInterval, hz, and_self, ite_true, smul_eq_mul, mul_one, hchar]
    · simp only [cyclicIntegerInterval, hz, if_false, smul_eq_mul, mul_zero]
  have hsum : ZMod.dft (cyclicIntegerInterval Q l u) k =
      (∑ n ∈ Ioc A B, addPhase (a * (n : ℝ))) * addPhase (-a) := by
    rw [hdft, Finset.sum_mul]
    refine sum_bij (fun z _ => z.val + 1) ?_ ?_ ?_ ?_
    · intro z hz
      exact (hmem z.val).2 ⟨z.val_lt, (mem_filter.mp hz).2⟩
    · intro z _ z' _ hz
      apply ZMod.val_injective Q
      omega
    · intro n hn
      have hnpos : 0 < n := (Nat.zero_le A).trans_lt (mem_Ioc.mp hn).1
      have hsucc : n - 1 + 1 = n := by omega
      have hn' := (hmem (n - 1)).1 (by rwa [hsucc])
      have hval : ((n - 1 : ℕ) : ZMod Q).val = n - 1 :=
        ZMod.val_natCast_of_lt hn'.1
      refine ⟨((n - 1 : ℕ) : ZMod Q), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
      · rw [hval]
        exact hn'.2
      · rw [hval, hsucc]
    · intro z _
      rw [← addPhase_add]
      congr 1
      push_cast
      ring
  have hQ : 0 < (Q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  have hInv : 0 ≤ (Q : ℝ)⁻¹ := inv_nonneg.mpr hQ.le
  rw [cyclicFourierCoeff, hsum, norm_mul, norm_inv, Complex.norm_natCast,
    norm_mul, norm_addPhase, mul_one]
  by_cases hk : k = 0
  · rw [if_pos hk]
    have hlen : B - A ≤ Q := (Nat.sub_le B A).trans (min_le_left _ _)
    calc
      _ ≤ (Q : ℝ)⁻¹ * ((B - A : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (norm_sum_Ioc_addPhase_le_length a A B) hInv
      _ ≤ (Q : ℝ)⁻¹ * (Q : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hlen) hInv
      _ = 1 := inv_mul_cancel₀ hQ.ne'
  · rw [if_neg hk]
    let d := min (k.val : ℝ) ((Q : ℝ) - k.val)
    have hval : k.val < Q := k.val_lt
    have hvalpos : 0 < k.val :=
      Nat.pos_of_ne_zero (fun h => hk ((ZMod.val_eq_zero k).mp h))
    have hd : 0 < d :=
      lt_min (Nat.cast_pos.mpr hvalpos) (sub_pos.mpr (Nat.cast_lt.mpr hval))
    have hdist : circleDist a = d / (Q : ℝ) := by
      dsimp only [a, d]
      rw [circleDist_neg]
      unfold circleDist
      rw [abs_sub_round_div_natCast_eq, Nat.mod_eq_of_lt hval, Nat.cast_min, Nat.cast_sub hval.le]
    have ha : 0 < circleDist a := by
      rw [hdist]
      exact div_pos hd hQ
    change _ ≤ 1 / (2 * d)
    calc
      _ ≤ (Q : ℝ)⁻¹ * (1 / (2 * circleDist a)) :=
        mul_le_mul_of_nonneg_left (norm_sum_Ioc_addPhase_le_inv_two_circleDist a A B ha) hInv
      _ = _ := by
        rw [hdist]
        field_simp [hQ.ne', hd.ne'] <;> ring

end SmoothPred

end


section
namespace SmoothPred
open Finset
open scoped BigOperators

private lemma sum_le_sum_of_maps_inj {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ} (e : α → β)
    (hmaps : ∀ a ∈ s, e a ∈ t) (hinj : Set.InjOn e (s : Set α))
    (hg_nn : ∀ b ∈ t, 0 ≤ g b) (hle : ∀ a ∈ s, f a ≤ g (e a)) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc ∑ a ∈ s, f a
      ≤ ∑ a ∈ s, g (e a) := Finset.sum_le_sum hle
    _ = ∑ b ∈ s.image e, g b := (Finset.sum_image hinj).symm
    _ ≤ ∑ b ∈ t, g b :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
          (fun b hb _ => hg_nn b hb)

theorem totient_cast_eq_mul_prod_primeFactors {n : ℕ} (hn : n ≠ 0) :
    (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
  have hfac := Nat.totient_eq_prod_factorization hn
  have hself := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization] at hfac hself
  have hcast_tot : (n.totient : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p - 1) * ((p : ℝ) - 1)) := by
    rw [hfac, Nat.cast_prod]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp1, Nat.cast_one]
  have hcast_n : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
    conv_lhs => rw [← hself]
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ => by rw [Nat.cast_pow]
  rw [hcast_tot, hcast_n, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hpP.ne_zero
  have hk1 : 1 ≤ n.factorization p := by
    have hmem : p ∈ n.factorization.support := (Nat.support_factorization n).symm ▸ hp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
  have hpow : (p : ℝ) ^ (n.factorization p) = (p : ℝ) ^ (n.factorization p - 1) * (p : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
  rw [hpow]
  field_simp

theorem sum_inv_nat_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 1 k := by simp only [mem_Icc, not_and, not_le]; omega
    rw [hIcc, Finset.sum_insert hnot]
    have hk_pos : (0 : ℝ) < k := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hlog_step : (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by field_simp; ring
      linarith
    push_cast
    linarith

private lemma prod_dvd_of_subset_primeFactors {q : ℕ} {S : Finset ℕ}
    (hS : S ⊆ q.primeFactors) : (∏ p ∈ S, p) ∣ q := by
  have h1 : (∏ p ∈ S, p) ∣ ∏ p ∈ q.primeFactors, p :=
    Finset.prod_dvd_prod_of_subset S q.primeFactors id hS
  exact h1.trans (Nat.prod_primeFactors_dvd q)

private lemma telescope_inv_mul_pred (M : ℕ) (hM : 1 ≤ M) :
    ∑ n ∈ Icc 2 M, (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) = 1 - 1 / (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hIcc : Icc 2 (k + 1) = insert (k + 1) (Icc 2 k) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    have hnot : k + 1 ∉ Icc 2 k := by simp only [mem_Icc, not_and, not_le]; omega
    rw [hIcc, Finset.sum_insert hnot, ih]
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [show (k : ℝ) + 1 - 1 = (k : ℝ) by ring]
    field_simp
    ring

private lemma prod_totient_of_prime_finset {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, p).totient = ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hps ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hqp : q.Prime := hs q hq
      have hne : p ≠ q := fun h => hps (h ▸ hq)
      exact (Nat.coprime_primes hp hqp).mpr hne
    rw [Finset.prod_insert hps, Finset.prod_insert hps, Nat.totient_mul hcop,
      Nat.totient_prime hp, ih hs]

theorem sum_inv_totient_le (Y : ℕ) (hY : 1 ≤ Y) :
    ∑ q ∈ Icc 1 Y, (1 : ℝ) / (q.totient : ℝ) ≤ Real.exp 1 * (1 + Real.log (Y : ℝ)) := by
  let P : Finset ℕ := (Icc 2 Y).filter Nat.Prime
  have hterm : ∀ q ∈ Icc 1 Y,
      (1 : ℝ) / (q.totient : ℝ) =
        ∑ S ∈ q.primeFactors.powerset,
          (1 : ℝ) / ((q : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ)) := by
    intro q hq
    have hq0 : q ≠ 0 := by have := (Finset.mem_Icc.mp hq).1; omega
    have hq_pos : (0 : ℝ) < q := by positivity
    have htot := totient_cast_eq_mul_prod_primeFactors hq0
    have hratio : (q : ℝ) / (q.totient : ℝ) =
        ∏ p ∈ q.primeFactors, (1 + 1 / ((p : ℝ) - 1)) := by
      rw [htot, div_mul_eq_div_div, div_self hq_pos.ne', one_div, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hp0 : (p : ℝ) ≠ 0 := by linarith
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    have hdiv : (1 : ℝ) / (q.totient : ℝ) =
        (1 / (q : ℝ)) * ∑ S ∈ q.primeFactors.powerset, ∏ p ∈ S, (1 / ((p : ℝ) - 1)) := by
      rw [← Finset.prod_one_add, ← hratio]
      field_simp
    rw [hdiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSp : ∀ p ∈ S, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hS hp)
    have hpt : (((∏ p ∈ S, p).totient : ℕ) : ℝ) = ∏ p ∈ S, ((p : ℝ) - 1) := by
      rw [prod_totient_of_prime_finset hSp, Nat.cast_prod]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (hSp p hp).one_le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [hpt, Finset.prod_div_distrib, Finset.prod_const_one]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hsig :
      (∑ q ∈ Icc 1 Y, ∑ S ∈ q.primeFactors.powerset,
          (1 : ℝ) / ((q : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ))) =
      ∑ x ∈ (Icc 1 Y).sigma (fun q => q.primeFactors.powerset),
          (1 : ℝ) / ((x.1 : ℝ) * (((∏ p ∈ x.2, p).totient : ℕ) : ℝ)) :=
    Finset.sum_sigma' (Icc 1 Y) (fun q => q.primeFactors.powerset)
      (fun q S => (1 : ℝ) / ((q : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ)))
  rw [hsig]
  let T := P.powerset.product (Icc 1 Y)
  have hle_prod :
      ∑ x ∈ (Icc 1 Y).sigma (fun q => q.primeFactors.powerset),
          (1 : ℝ) / ((x.1 : ℝ) * (((∏ p ∈ x.2, p).totient : ℕ) : ℝ)) ≤
        ∑ y ∈ T, (1 : ℝ) / ((((∏ p ∈ y.1, p : ℕ) : ℝ) * (((∏ p ∈ y.1, p).totient : ℕ) : ℝ)) * (y.2 : ℝ)) := by
    refine sum_le_sum_of_maps_inj (fun x => (x.2, x.1 / ∏ p ∈ x.2, p)) ?_ ?_ ?_ ?_
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨hq, hS⟩
      have hq1 : 1 ≤ x.1 := (Finset.mem_Icc.mp hq).1
      have hqY : x.1 ≤ Y := (Finset.mem_Icc.mp hq).2
      have hsub : x.2 ⊆ x.1.primeFactors := Finset.mem_powerset.mp hS
      have hSP : x.2 ⊆ P := by
        intro p hp
        have hpP := Nat.prime_of_mem_primeFactors (hsub hp)
        have hple : p ≤ Y := le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors (hsub hp))) hqY
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpP.two_le, hple⟩, hpP⟩
      have hdvd := prod_dvd_of_subset_primeFactors hsub
      have hdpos : 0 < ∏ p ∈ x.2, p := Finset.prod_pos fun p hp =>
        (Nat.prime_of_mem_primeFactors (hsub hp)).pos
      have hmpos : 0 < x.1 / ∏ p ∈ x.2, p := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
      have hmY : x.1 / ∏ p ∈ x.2, p ≤ Y := le_trans (Nat.div_le_self _ _) hqY
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hSP, Finset.mem_Icc.mpr ⟨hmpos, hmY⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rcases Finset.mem_sigma.mp hx₁ with ⟨_, hS₁⟩
      rcases Finset.mem_sigma.mp hx₂ with ⟨_, hS₂⟩
      have h2 : x₁.2 = x₂.2 := congrArg Prod.fst heq
      have hm : x₁.1 / ∏ p ∈ x₁.2, p = x₂.1 / ∏ p ∈ x₂.2, p := congrArg Prod.snd heq
      have hd₁ := prod_dvd_of_subset_primeFactors (Finset.mem_powerset.mp hS₁)
      have hd₂ := prod_dvd_of_subset_primeFactors (Finset.mem_powerset.mp hS₂)
      have h1 : x₁.1 = x₂.1 := by
        rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, hm, h2]
      cases x₁; cases x₂
      dsimp at h1 h2
      subst h1; subst h2; rfl
    · intro y _; positivity
    · intro x hx
      rcases Finset.mem_sigma.mp hx with ⟨_, hS⟩
      have hdvd := prod_dvd_of_subset_primeFactors (Finset.mem_powerset.mp hS)
      have hmul : ((∏ p ∈ x.2, p : ℕ) : ℝ) * ((x.1 / ∏ p ∈ x.2, p : ℕ) : ℝ) = (x.1 : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      apply le_of_eq
      rw [← hmul]
      ring
  refine hle_prod.trans ?_
  have hfactor :
      ∑ y ∈ T, (1 : ℝ) / ((((∏ p ∈ y.1, p : ℕ) : ℝ) * (((∏ p ∈ y.1, p).totient : ℕ) : ℝ)) * (y.2 : ℝ)) =
      (∑ S ∈ P.powerset, (1 : ℝ) / (((∏ p ∈ S, p : ℕ) : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ))) *
      (∑ m ∈ Icc 1 Y, (1 : ℝ) / (m : ℝ)) := by
    dsimp only [T]
    have hsp := Finset.sum_product' P.powerset (Icc 1 Y)
      (fun S m => (1 : ℝ) / ((((∏ p ∈ S, p : ℕ) : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ)) * (m : ℝ)))
    rw [show P.powerset.product (Icc 1 Y) = P.powerset ×ˢ Icc 1 Y from rfl, hsp]
    calc ∑ S ∈ P.powerset, ∑ m ∈ Icc 1 Y,
            (1 : ℝ) / ((((∏ p ∈ S, p : ℕ) : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ)) * (m : ℝ))
        = ∑ S ∈ P.powerset,
            ((1 : ℝ) / (((∏ p ∈ S, p : ℕ) : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ))) *
              ∑ m ∈ Icc 1 Y, (1 : ℝ) / (m : ℝ) := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => by ring
      _ = _ := (Finset.sum_mul _ _ _).symm
  rw [hfactor]
  have hP_sum : ∑ S ∈ P.powerset,
      (1 : ℝ) / (((∏ p ∈ S, p : ℕ) : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ)) ≤ Real.exp 1 := by
    have hprod_eq : ∑ S ∈ P.powerset,
        (1 : ℝ) / (((∏ p ∈ S, p : ℕ) : ℝ) * (((∏ p ∈ S, p).totient : ℕ) : ℝ)) =
        ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      rw [Finset.prod_one_add]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hSp : ∀ p ∈ S, p.Prime := fun p hp =>
        (Finset.mem_filter.mp (Finset.mem_powerset.mp hS hp)).2
      rw [prod_totient_of_prime_finset hSp, Nat.cast_prod, Nat.cast_prod,
        ← Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const_one]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (hSp p hp).one_le
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [hprod_eq]
    have hle_exp : ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤
        ∏ p ∈ P, Real.exp ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p _ => ?_)
      · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
        have : (0 : ℝ) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
          positivity
        linarith
      · linarith [Real.add_one_le_exp ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))]
    refine hle_exp.trans ?_
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hsub : P ⊆ Icc 2 (max 2 Y) := by
      intro p hp
      have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
      exact Finset.mem_Icc.mpr ⟨hIcc.1, le_trans hIcc.2 (le_max_right 2 Y)⟩
    have hsum_sub : ∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        ∑ n ∈ Icc 2 (max 2 Y), (1 : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun n hn _ => ?_
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      have : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      positivity
    refine hsum_sub.trans ?_
    rw [telescope_inv_mul_pred (max 2 Y) (le_trans (by decide : 1 ≤ 2) (le_max_left 2 Y))]
    have : (0 : ℝ) ≤ 1 / ((max 2 Y : ℕ) : ℝ) := by positivity
    linarith
  have hm_nn : 0 ≤ ∑ m ∈ Icc 1 Y, (1 : ℝ) / (m : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  exact mul_le_mul hP_sum (sum_inv_nat_le_one_add_log Y hY) hm_nn (Real.exp_pos 1).le

end SmoothPred

end


section
namespace SmoothPred
open Finset

theorem cyclic_cost {Q : ℕ} [NeZero Q] (c : ZMod Q → ℂ)
    (hc : ∀ k, ‖c k‖ ≤ if k = 0 then (1 : ℝ) else
      1 / (2 * min (k.val : ℝ) ((Q : ℝ) - k.val))) :
    ∑ k, ‖c k‖ ≤ 2 + Real.log Q := by
  let w := fun k : ZMod Q => (1 : ℝ) / k.val
  have hw : ∑ k, w k ≤ 1 + Real.log Q := by
    have hs : (univ.erase (0 : ZMod Q)).image ZMod.val ⊆ Icc 1 Q := by
      intro a ha
      obtain ⟨k, hk, rfl⟩ := mem_image.mp ha
      exact mem_Icc.mpr ⟨ZMod.val_pos.mpr (mem_erase.mp hk).1, (ZMod.val_lt k).le⟩
    have h := sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => (1 : ℝ) / n)
      hs (by intros; positivity)
    rw [sum_image (ZMod.val_injective Q).injOn] at h
    rw [← add_sum_erase _ w (mem_univ (0 : ZMod Q))]
    have hz : w 0 = 0 := by simp [w]
    rw [hz, zero_add]
    exact h.trans (sum_inv_nat_le_one_add_log Q (NeZero.pos Q))
  have hn : ∑ k, w (-k) = ∑ k, w k := Equiv.sum_comp (Equiv.neg _) w
  have hp : ∀ k, ‖c k‖ ≤ (if k = 0 then (1 : ℝ) else 0) + (w k + w (-k)) / 2 := by
    intro k
    apply (hc k).trans
    by_cases hk : k = 0
    · simp [hk, w]
    rw [if_neg hk, if_neg hk, zero_add]
    letI : NeZero k := ⟨hk⟩
    unfold w
    rw [ZMod.val_neg_of_ne_zero k, Nat.cast_sub (ZMod.val_lt k).le]
    have hq : (k.val : ℝ) < Q := by exact_mod_cast ZMod.val_lt k
    have ha : 0 ≤ 1 / (k.val : ℝ) := by positivity
    have hb : 0 ≤ 1 / ((Q : ℝ) - k.val) := by positivity
    rcases le_total (k.val : ℝ) ((Q : ℝ) - k.val) with h | h
    · rw [min_eq_left h, mul_comm (2 : ℝ), ← div_div] <;> linarith
    · rw [min_eq_right h, mul_comm (2 : ℝ), ← div_div] <;> linarith
  refine (sum_le_sum (s := univ) (fun k _ => hp k)).trans ?_
  rw [sum_add_distrib, ← sum_div, sum_add_distrib, hn]
  simp only [sum_ite_eq', mem_univ, if_true]
  linarith

end SmoothPred

end


section
namespace SmoothPred
open Finset

theorem cyclic_interval_cost (Q : ℕ) [NeZero Q] (l u : ℤ) :
    ∑ k, ‖cyclicFourierCoeff Q (cyclicIntegerInterval Q l u) k‖ ≤ 2 + Real.log Q :=
  cyclic_cost _ (norm_cyclicFourierCoeff_cyclicIntegerInterval_le Q l u)

theorem norm_box_cut {Q l u : ℕ} [NeZero Q] {C x B : ℝ}
    (hC : 1 ≤ C) (hx : 8 * (C + 1) ≤ x)
    (hl : 1 ≤ l) (hlu : l ≤ u) (hu : (u : ℝ) ≤ C * x)
    (hQ : (⌈x ^ 2⌉ : ℝ) * Real.log (C * x) < (Q : ℝ))
    (S : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℂ)
    (hs : ∀ p ∈ S, 0 < p.1 ∧ 0 < p.2 ∧ ((p.1 * p.2 : ℕ) : ℝ) ≤ C * x)
    (hB : 0 ≤ B)
    (hr : ∀ a b : ℕ → ℂ, (∀ m, ‖a m‖ = 1) → (∀ n, ‖b n‖ = 1) →
      ‖∑ p ∈ S, a p.1 * b p.2 * F p‖ ≤ B) :
    ‖∑ p ∈ S, if l ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ u then F p else 0‖ ≤
      (2 + Real.log Q) * B := by
  let R := (⌈x ^ 2⌉ : ℝ)
  let L := ⌊R * Real.log ((l : ℝ) - 1 / 2)⌋ + 1
  let U := ⌈R * Real.log ((u : ℝ) + 1 / 2)⌉ - 1
  let c := cyclicFourierCoeff Q (cyclicIntegerInterval Q L U)
  let a := fun (k : ZMod Q) (m : ℕ) => ZMod.stdAddChar ((logFloor R m : ZMod Q) * k)
  have ha : ∀ k m, ‖a k m‖ = 1 := by
    intro k m
    let z := ((logFloor R m : ZMod Q) * k)
    change ‖ZMod.stdAddChar z‖ = 1
    exact Circle.norm_coe (ZMod.toCircle z)
  have he : ∀ p ∈ S, (if l ≤ p.1 * p.2 ∧ p.1 * p.2 ≤ u then F p else 0) =
      ∑ k, c k * (a k p.1 * a k p.2 * F p) := by
    intro p hp
    obtain ⟨hm,hn,ht⟩ := hs p hp
    have h := congrArg (fun z : ℂ => z * F p) (box_fourier hC hx hm hn hl hlu ht hu hQ)
    simpa only [ite_mul, one_mul, zero_mul, sum_mul, mul_assoc, c, a, L, U, R] using h
  rw [sum_congr rfl he, sum_comm]
  simp_rw [← mul_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cyclic_interval_cost Q L U) hB)
  rw [sum_mul]
  apply sum_le_sum
  intro k _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hr _ _ (ha k) (ha k)) (norm_nonneg _)

end SmoothPred

end


section
namespace SmoothPred
open Finset


theorem norm_order_cut {Q X : ℕ} [NeZero Q] (hq : 2 * X < Q)
    (S : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℂ) (f g : ℕ → ℕ)
    (hs : ∀ p ∈ S, f p.1 ≤ X ∧ g p.2 ≤ X)
    {B : ℝ} (hB : 0 ≤ B)
    (hr : ∀ a b : ℕ → ℂ, (∀ m, ‖a m‖ = 1) → (∀ n, ‖b n‖ = 1) →
      ‖∑ p ∈ S, a p.1 * b p.2 * F p‖ ≤ B) :
    ‖∑ p ∈ S, if f p.1 < g p.2 then F p else 0‖ ≤ (2 + Real.log Q) * B := by
  let L := (X : ℤ) + 1
  let U := 2 * (X : ℤ)
  let c := cyclicFourierCoeff Q (cyclicIntegerInterval Q L U)
  let e := fun (k : ZMod Q) (n : ℕ) => ZMod.stdAddChar ((n : ZMod Q) * k)
  have he : ∀ k n, ‖e k n‖ = 1 := fun k n => Circle.norm_coe (ZMod.toCircle ((n : ZMod Q) * k))
  let a := fun k m => e k (X - f m)
  let b := fun k n => e k (g n)
  have hcut : ∀ p ∈ S, (if f p.1 < g p.2 then F p else 0) =
      ∑ k, c k * (a k p.1 * b k p.2 * F p) := by
    intro p hp
    obtain ⟨hf,hg⟩ := hs p hp
    have hv : X - f p.1 + g p.2 < Q := by omega
    have h : cyclicIntegerInterval Q L U (((X - f p.1 : ℕ) : ZMod Q) + (g p.2 : ZMod Q)) =
        if f p.1 < g p.2 then 1 else 0 := by
      unfold cyclicIntegerInterval
      rw [← Nat.cast_add, ZMod.val_natCast_of_lt hv]
      apply if_congr _ rfl rfl
      dsimp [L,U]
      omega
    rw [cyclicFourier_product Q (cyclicIntegerInterval Q L U)] at h
    simpa only [ite_mul, one_mul, zero_mul, sum_mul, mul_assoc, a, b, e, c] using
      congrArg (fun z : ℂ => z * F p) h.symm
  rw [sum_congr rfl hcut, sum_comm]
  simp_rw [← mul_sum]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (cyclic_interval_cost Q L U) hB)
  rw [sum_mul]
  apply sum_le_sum
  intro k _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hr (a k) (b k) (fun m => he k _) (fun n => he k _))
    (norm_nonneg _)

end SmoothPred

end


section
namespace SmoothPred.Mertens

noncomputable section

open Nat hiding log
open Finset MeasureTheory Set Filter Asymptotics
open scoped Topology Nat.Prime ArithmeticFunction.vonMangoldt

section ContinuousAbel

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma sum_Icc_zero_ite_eq {c : ℕ → 𝕜} (n : ℕ) :
    ∑ k ∈ Finset.Icc 0 n, (if k = 0 then (0 : 𝕜) else c k) = ∑ k ∈ Finset.Icc 1 n, c k := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le n), Finset.sum_cons, ← Finset.Icc_add_one_left_eq_Ioc,
    zero_add]
  simp only [↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : k ≠ 0 := by
    have := (Finset.mem_Icc.mp hk).1
    omega
  split_ifs with h
  · exact absurd h hk0
  · rfl

theorem abel_summation_Ioc (c : ℕ → 𝕜) {f : ℝ → 𝕜} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_cont : ContinuousOn (deriv f) (Set.Icc a b)) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, c k * f k =
      (∑ k ∈ Finset.Icc 0 ⌊b⌋₊, c k) * f b - (∑ k ∈ Finset.Icc 0 ⌊a⌋₊, c k) * f a -
        ∫ t in a..b, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) * deriv f t := by
  have h := sum_mul_eq_sub_sub_integral_mul c ha hab hf_diff hf_cont.integrableOn_Icc
  rw [← intervalIntegral.integral_of_le hab] at h
  have hsum : ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, c k * f k =
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k * c k :=
    Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hsum, h, mul_comm (f b), mul_comm (f a)]
  congr 1
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [mul_comm]

theorem abel_summation_Ioc_one (c : ℕ → 𝕜) {f : ℝ → 𝕜} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hf_cont : ContinuousOn (deriv f) (Set.Icc a b)) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, c k * f k =
      (∑ k ∈ Finset.Icc 1 ⌊b⌋₊, c k) * f b - (∑ k ∈ Finset.Icc 1 ⌊a⌋₊, c k) * f a -
        ∫ t in a..b, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k) * deriv f t := by
  let c₀ : ℕ → 𝕜 := fun k => if k = 0 then 0 else c k
  have h := abel_summation_Ioc c₀ ha hab hf_diff hf_cont
  have hLHS : ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, c₀ k * f k =
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, c k * f k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by
      have := (Finset.mem_Ioc.mp hk).1
      omega
    simp [c₀, hk0]
  rw [hLHS] at h
  simp_rw [c₀, sum_Icc_zero_ite_eq] at h
  exact h

theorem abel_summation_Icc_one (c : ℕ → 𝕜) {f : ℝ → 𝕜} {x : ℝ}
    (hx : 1 ≤ x)
    (hf_diff : ∀ t ∈ Set.Icc (1 : ℝ) x, DifferentiableAt ℝ f t)
    (hf_cont : ContinuousOn (deriv f) (Set.Icc (1 : ℝ) x)) :
    ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, c k * f k =
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, c k) * f x -
        ∫ t in (1 : ℝ)..x, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k) * deriv f t := by
  have hIoc := abel_summation_Ioc_one c zero_le_one hx hf_diff hf_cont
  have hfloor1 : ⌊(1 : ℝ)⌋₊ = 1 := Nat.floor_one
  have hle : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
  have hsplit : ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, c k * f k =
      c 1 * f 1 + ∑ k ∈ Finset.Ioc 1 ⌊x⌋₊, c k * f k := by
    rw [Finset.Icc_eq_cons_Ioc hle, Finset.sum_cons, Nat.cast_one]
  rw [hfloor1, Finset.Icc_self, Finset.sum_singleton] at hIoc
  rw [hsplit, hIoc]
  ring

theorem abel_summation_Icc_one_hasDerivAt (c : ℕ → 𝕜) {f f' : ℝ → 𝕜} {x : ℝ}
    (hx : 1 ≤ x)
    (hf_deriv : ∀ t ∈ Set.Icc (1 : ℝ) x, HasDerivAt f (f' t) t)
    (hf'_cont : ContinuousOn f' (Set.Icc (1 : ℝ) x)) :
    ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, c k * f k =
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, c k) * f x -
        ∫ t in (1 : ℝ)..x, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k) * f' t := by
  have hdiff : ∀ t ∈ Set.Icc (1 : ℝ) x, DifferentiableAt ℝ f t := fun t ht =>
    (hf_deriv t ht).differentiableAt
  have hEq : Set.EqOn (deriv f) f' (Set.Icc (1 : ℝ) x) := fun t ht =>
    (hf_deriv t ht).deriv
  have hcont : ContinuousOn (deriv f) (Set.Icc (1 : ℝ) x) := hf'_cont.congr hEq
  rw [abel_summation_Icc_one c hx hdiff hcont]
  congr 1
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le hx] at ht
  rw [hEq ht]

end ContinuousAbel

theorem psi_eq_sum_Icc (x : ℝ) : Chebyshev.psi x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n := by
  rw [Chebyshev.psi, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]

private theorem intervalIntegrable_log_div_mul_log_sq (x : ℝ) (hx : 2 ≤ x) :
    IntervalIntegrable (fun t : ℝ => Real.log t / (t * Real.log t ^ 2)) volume 2 x := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hx]
  have hlog : ContinuousOn Real.log (Set.Icc (2 : ℝ) x) :=
    Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le zero_lt_two ht.1).ne'
  refine hlog.div (continuousOn_id.mul (hlog.pow 2)) fun t ht =>
    mul_ne_zero (lt_of_lt_of_le zero_lt_two ht.1).ne'
      (pow_ne_zero 2 (Real.log_pos (lt_of_lt_of_le one_lt_two ht.1)).ne')

theorem abs_psi_sub_theta_le_mul_sqrt (x : ℝ) :
    |Chebyshev.psi x - Chebyshev.theta x| ≤ (Real.log 4 + 4) * 3 * Real.sqrt x := by
  rw [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))]
  rcases le_total x 1 with hx | hx
  · rw [Chebyshev.theta_eq_zero_of_le_one hx, Chebyshev.psi_eq_zero_of_le_one hx, sub_self]
    positivity
  · have hpow (n : ℕ) (hn : 2 ≤ n) :
        Chebyshev.psi (x ^ (n : ℝ)⁻¹) ≤ (Real.log 4 + 4) * Real.sqrt x := by
      have hr : 0 ≤ x ^ (n : ℝ)⁻¹ := Real.rpow_nonneg (zero_le_one.trans hx) _
      refine (Chebyshev.psi_le_const_mul_self hr).trans ?_
      rw [Real.sqrt_eq_rpow, one_div]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx
          (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hn : (2 : ℝ) ≤ n)))
        (by positivity)
    have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
    have h2 : Chebyshev.psi (x ^ (2 : ℝ)⁻¹) ≤ (Real.log 4 + 4) * Real.sqrt x := by
      simpa using hpow 2 le_rfl
    have h3 : Chebyshev.psi (x ^ (3 : ℝ)⁻¹) ≤ (Real.log 4 + 4) * Real.sqrt x := by
      simpa using hpow 3 (by omega)
    have h5 : Chebyshev.psi (x ^ (5 : ℝ)⁻¹) ≤ (Real.log 4 + 4) * Real.sqrt x := by
      simpa using hpow 5 (by omega)
    linarith


private theorem sum_log_eq_log_factorial (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) = Real.log (N ! : ℝ) := by
  simpa only [← Finset.Icc_add_one_left_eq_Ioc, zero_add] using Real.sum_log_eq_log_factorial N

private theorem abs_sum_log_sub_le {N : ℕ} (hN : 1 ≤ N) :
    |∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) - ((N : ℝ) * Real.log N - N)| ≤ Real.log N + 1 := by
  have h : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hl := Real.le_sum_log_nat N
  have hu := Real.sum_log_le h
  rw [Nat.floor_natCast] at hu
  rw [← Finset.Icc_add_one_left_eq_Ioc, zero_add] at hl hu
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  linarith only [hu]

theorem sum_vonMangoldt_mul_floor_div (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, Λ n * ((N / n : ℕ) : ℝ) = Real.log (N ! : ℝ) := by
  rw [← sum_log_eq_log_factorial N]
  have hlog : ∀ m ∈ Finset.Icc 1 N, Real.log (m : ℝ) = ∑ d ∈ m.divisors, Λ d :=
    fun m _ => (ArithmeticFunction.vonMangoldt_sum (n := m)).symm
  rw [Finset.sum_congr rfl hlog]
  have hdiv : ∀ m ∈ Finset.Icc 1 N,
      ∑ d ∈ m.divisors, Λ d = ∑ d ∈ Finset.Icc 1 N, (if d ∣ m then Λ d else 0) := by
    intro m hm
    have hm0 : m ≠ 0 := by
      have := (Finset.mem_Icc.mp hm).1
      omega
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, ne_eq, hm0, not_false_eq_true,
      and_true]
    constructor
    · intro hd
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hm0),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd).trans (Finset.mem_Icc.mp hm).2⟩, hd⟩
    · exact fun hd => hd.2
  rw [Finset.sum_congr rfl hdiv, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_mem := Finset.mem_Icc.mp hd
  have hd_pos : 0 < d := hd_mem.1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hcard : #{m ∈ Finset.Icc 1 N | d ∣ m} = N / d := by
    have hbij : Finset.image (fun k : ℕ => d * k) (Finset.Icc 1 (N / d)) =
        (Finset.Icc 1 N).filter (fun m => d ∣ m) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_filter]
      constructor
      · rintro ⟨k, ⟨hk1, hkd⟩, rfl⟩
        exact ⟨⟨Nat.succ_le_of_lt (Nat.mul_pos hd_pos hk1),
            (Nat.mul_le_mul_left d hkd).trans (Nat.mul_div_le N d)⟩,
          dvd_mul_right d k⟩
      · rintro ⟨⟨hm1, hmN⟩, k, rfl⟩
        refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le hd_pos).mpr (by simpa [mul_comm] using hmN)⟩, rfl⟩
        by_contra hk0
        have hk : k = 0 := by omega
        subst hk
        omega
    rw [← hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hd_pos.ne')]
    simp
  rw [hcard]

theorem abs_sum_vonMangoldt_div_sub_log_le {x : ℝ} (hx : 1 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n - Real.log x| ≤ Real.log 4 + 8 := by
  set N : ℕ := ⌊x⌋₊
  have hN1 : 1 ≤ N := (Nat.one_le_floor_iff x).mpr hx
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN1
  have h1N : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN1
  have hfac := sum_vonMangoldt_mul_floor_div N
  rw [← sum_log_eq_log_factorial N] at hfac
  have hstirl := abs_sum_log_sub_le hN1
  have hlogN_le : Real.log (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
    have hle : Real.log (N : ℝ) ≤ (N : ℝ) - 1 := Real.log_le_sub_one_of_pos hN_pos
    linarith
  have hdiff_nn :
      0 ≤ (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, Λ n / n -
        ∑ n ∈ Finset.Icc 1 N, Λ n * ((N / n : ℕ) : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun n hn => ?_
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hdiv_le : ((N / n : ℕ) : ℝ) ≤ (N : ℝ) / n := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hn_pos)]
      exact_mod_cast Nat.div_mul_le_self N n
    have hmul_eq : (N : ℝ) * (Λ n / n) = Λ n * ((N : ℝ) / n) := by ring
    rw [hmul_eq, ← mul_sub]
    exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sub_nonneg.mpr hdiv_le)
  have hdiff_le :
      (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, Λ n / n -
          ∑ n ∈ Finset.Icc 1 N, Λ n * ((N / n : ℕ) : ℝ) ≤
        Chebyshev.psi N := by
    rw [psi_eq_sum_Icc, Nat.floor_natCast, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hlt : (N : ℝ) / n < ((N / n : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hn_pos)]
      have : N < (N / n + 1) * n := by
        have hlt_nat := Nat.lt_div_mul_add hn_pos (a := N)
        linarith [show (N / n + 1) * n = N / n * n + n by ring]
      exact_mod_cast this
    have hmul_eq : (N : ℝ) * (Λ n / n) = Λ n * ((N : ℝ) / n) := by ring
    rw [hmul_eq, ← mul_sub]
    exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (by linarith)
  have hpsiN : Chebyshev.psi (N : ℝ) ≤ (Real.log 4 + 4) * (N : ℝ) :=
    Chebyshev.psi_le_const_mul_self hN_pos.le
  have hN_bound : |∑ n ∈ Finset.Icc 1 N, Λ n / n - Real.log N| ≤ Real.log 4 + 7 := by
    have hmain : |((N : ℝ) * ∑ n ∈ Finset.Icc 1 N, Λ n / n) - ((N : ℝ) * Real.log N - N)| ≤
        (Real.log 4 + 6) * (N : ℝ) := by
      have h1 : |(∑ n ∈ Finset.Icc 1 N, Λ n * ((N / n : ℕ) : ℝ)) - ((N : ℝ) * Real.log N - N)| ≤
          2 * (N : ℝ) := by
        rw [hfac]
        exact hstirl.trans hlogN_le
      have h2 : |(N : ℝ) * ∑ n ∈ Finset.Icc 1 N, Λ n / n -
          ∑ n ∈ Finset.Icc 1 N, Λ n * ((N / n : ℕ) : ℝ)| ≤ (Real.log 4 + 4) * (N : ℝ) := by
        rw [abs_of_nonneg hdiff_nn]
        exact hdiff_le.trans hpsiN
      calc |(N : ℝ) * ∑ n ∈ Finset.Icc 1 N, Λ n / n - ((N : ℝ) * Real.log N - N)|
          ≤ |(N : ℝ) * ∑ n ∈ Finset.Icc 1 N, Λ n / n -
              ∑ n ∈ Finset.Icc 1 N, Λ n * ((N / n : ℕ) : ℝ)| +
            |∑ n ∈ Finset.Icc 1 N, Λ n * ((N / n : ℕ) : ℝ) - ((N : ℝ) * Real.log N - N)| :=
            abs_sub_le _ _ _
        _ ≤ (Real.log 4 + 4) * (N : ℝ) + 2 * (N : ℝ) := add_le_add h2 h1
        _ = (Real.log 4 + 6) * (N : ℝ) := by ring
    have hdivN : |∑ n ∈ Finset.Icc 1 N, Λ n / n - Real.log N + 1| ≤ Real.log 4 + 6 := by
      have hmul_abs : |(N : ℝ) * (∑ n ∈ Finset.Icc 1 N, Λ n / n - Real.log N + 1)| ≤
          (N : ℝ) * (Real.log 4 + 6) := by
        have heq : (N : ℝ) * (∑ n ∈ Finset.Icc 1 N, Λ n / n - Real.log N + 1) =
            (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, Λ n / n - ((N : ℝ) * Real.log N - N) := by ring
        rw [heq]
        exact hmain.trans_eq (by ring)
      rw [abs_mul, abs_of_pos hN_pos] at hmul_abs
      exact (mul_le_mul_iff_right₀ hN_pos).mp hmul_abs
    calc |∑ n ∈ Finset.Icc 1 N, Λ n / n - Real.log N|
        ≤ |∑ n ∈ Finset.Icc 1 N, Λ n / n - Real.log N + 1| + 1 := by
          have := abs_sub (∑ n ∈ Finset.Icc 1 N, Λ n / n - Real.log N + 1) 1
          simpa using this
      _ ≤ (Real.log 4 + 6) + 1 := add_le_add hdivN le_rfl
      _ = Real.log 4 + 7 := by ring
  have hlog_diff : |Real.log x - Real.log N| ≤ 1 := by
    have hx_le : x ≤ (N : ℝ) + 1 := (Nat.lt_floor_add_one x).le
    have hNx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
    have h0 : 0 ≤ Real.log x - Real.log N := sub_nonneg.mpr (Real.log_le_log hN_pos hNx)
    have hle : Real.log x - Real.log N ≤ 1 := by
      rw [← Real.log_div (by linarith) hN_pos.ne']
      calc Real.log (x / N) ≤ x / N - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) hN_pos)
        _ ≤ (N + 1) / N - 1 := by gcongr
        _ = (N : ℝ)⁻¹ := by field_simp [hN_pos.ne']; ring
        _ ≤ 1 := inv_le_one_of_one_le₀ h1N
    rwa [abs_of_nonneg h0]
  calc |∑ n ∈ Finset.Icc 1 N, Λ n / n - Real.log x|
      ≤ |∑ n ∈ Finset.Icc 1 N, Λ n / n - Real.log N| + |Real.log x - Real.log N| := by
        rw [abs_sub_comm (Real.log x)]
        exact abs_sub_le _ _ _
    _ ≤ (Real.log 4 + 7) + 1 := add_le_add hN_bound hlog_diff
    _ = Real.log 4 + 8 := by ring

theorem sum_not_prime_vonMangoldt_div_le (x : ℝ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with ¬n.Prime, Λ n / n ≤ 2 * ((Real.log 4 + 4) * 3) := by
  let C₀ : ℝ := (Real.log 4 + 4) * 3
  rcases lt_or_ge x 1 with hx | hx
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
    simp [hfl]
    positivity
  · let c : ℕ → ℝ := fun n => if n.Prime then 0 else Λ n
    have hsum_eq : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with ¬n.Prime, Λ n / n =
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n * (n : ℝ)⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hp : n.Prime <;> simp [c, hp, div_eq_mul_inv]
    have hc_running : ∀ t : ℝ, ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k = Chebyshev.psi t - Chebyshev.theta t := by
      intro t
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Finset.sum_filter,
        ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hp : k.Prime <;> simp [c, hp]
    have hderiv : ∀ t ∈ Set.Icc (1 : ℝ) x, HasDerivAt (fun u : ℝ => u⁻¹) (-t ^ (-2 : ℝ)) t := by
      intro t ht
      have ht0 : t ≠ 0 := (lt_of_lt_of_le zero_lt_one ht.1).ne'
      convert hasDerivAt_inv ht0 using 1
      rw [Real.rpow_neg (lt_of_lt_of_le zero_lt_one ht.1).le, Real.rpow_two]
    have hcont : ContinuousOn (fun t : ℝ => -t ^ (-2 : ℝ)) (Set.Icc (1 : ℝ) x) := by
      refine ContinuousOn.neg (continuousOn_of_forall_continuousAt fun t ht => ?_)
      exact Real.continuousAt_rpow_const t (-2) (Or.inl (lt_of_lt_of_le zero_lt_one ht.1).ne')
    have hAbel := abel_summation_Icc_one_hasDerivAt c hx hderiv hcont
    rw [hsum_eq, hAbel, hc_running x]
    have hcongr_int : ∫ t in (1 : ℝ)..x, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k) * (-t ^ (-2 : ℝ)) =
        -∫ t in (1 : ℝ)..x, (Chebyshev.psi t - Chebyshev.theta t) * t ^ (-2 : ℝ) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hx] at ht
      rw [hc_running t]
      ring
    rw [hcongr_int, sub_neg_eq_add]
    have hR_bound : ∀ t : ℝ, Chebyshev.psi t - Chebyshev.theta t ≤ C₀ * Real.sqrt t := by
      intro t
      have h := abs_psi_sub_theta_le_mul_sqrt t
      rwa [abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi t))] at h
    have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
    have hterm1 : (Chebyshev.psi x - Chebyshev.theta x) * x⁻¹ ≤ C₀ * x ^ (-1 / 2 : ℝ) := by
      calc (Chebyshev.psi x - Chebyshev.theta x) * x⁻¹
          ≤ (C₀ * Real.sqrt x) * x⁻¹ := by
            exact mul_le_mul_of_nonneg_right (hR_bound x) (inv_nonneg.mpr hx0.le)
        _ = C₀ * (x ^ (1 / 2 : ℝ) * x ^ (-1 : ℝ)) := by
            rw [Real.sqrt_eq_rpow, Real.rpow_neg_one]
            ring
        _ = C₀ * x ^ (-1 / 2 : ℝ) := by
            rw [← Real.rpow_add hx0]
            norm_num
    have hrpow_cont : ContinuousOn (fun t : ℝ => t ^ (-3 / 2 : ℝ)) (Set.Icc (1 : ℝ) x) :=
      continuousOn_of_forall_continuousAt fun t ht =>
        Real.continuousAt_rpow_const t (-3 / 2 : ℝ) (Or.inl (lt_of_lt_of_le zero_lt_one ht.1).ne')
    have hbound : IntegrableOn (fun t : ℝ => C₀ * t ^ (-3 / 2 : ℝ)) (Set.Icc 1 x) :=
      hrpow_cont.integrableOn_Icc.const_mul C₀
    have h_psi_int : IntervalIntegrable
        (fun t : ℝ => (Chebyshev.psi t - Chebyshev.theta t) * t ^ (-2 : ℝ)) volume 1 x := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
      have hmono : Monotone fun t : ℝ => Chebyshev.psi t - Chebyshev.theta t := by
        intro a b hab
        dsimp only
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Chebyshev.psi_sub_theta_eq_sum_not_prime]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hab)))
          fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have hmeas : Measurable fun t : ℝ => (Chebyshev.psi t - Chebyshev.theta t) * t ^ (-2 : ℝ) :=
        hmono.measurable.mul (measurable_id.pow_const (-2 : ℝ))
      refine Integrable.mono' hbound hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have hR_nn : 0 ≤ Chebyshev.psi t - Chebyshev.theta t :=
        sub_nonneg.mpr (Chebyshev.theta_le_psi t)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hR_nn (Real.rpow_nonneg ht0.le _))]
      calc (Chebyshev.psi t - Chebyshev.theta t) * t ^ (-2 : ℝ)
          ≤ (C₀ * Real.sqrt t) * t ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_right (hR_bound t) (Real.rpow_nonneg ht0.le _)
        _ = C₀ * (t ^ (1 / 2 : ℝ) * t ^ (-2 : ℝ)) := by rw [Real.sqrt_eq_rpow]; ring
        _ = C₀ * t ^ (-3 / 2 : ℝ) := by rw [← Real.rpow_add ht0]; norm_num
    have hrhs_int : IntervalIntegrable (fun t : ℝ => C₀ * t ^ (-3 / 2 : ℝ)) volume 1 x :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr hbound
    have hmono_int : ∫ t in (1 : ℝ)..x, (Chebyshev.psi t - Chebyshev.theta t) * t ^ (-2 : ℝ) ≤
        ∫ t in (1 : ℝ)..x, C₀ * t ^ (-3 / 2 : ℝ) := by
      refine intervalIntegral.integral_mono_on hx h_psi_int hrhs_int fun t ht => ?_
      have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
      have hle : (Chebyshev.psi t - Chebyshev.theta t) * t ^ (-2 : ℝ) ≤
          (C₀ * Real.sqrt t) * t ^ (-2 : ℝ) :=
        mul_le_mul_of_nonneg_right (hR_bound t) (Real.rpow_nonneg ht0.le _)
      refine hle.trans_eq ?_
      rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add ht0]
      norm_num
    have heval_int : ∫ t in (1 : ℝ)..x, C₀ * t ^ (-3 / 2 : ℝ) =
        2 * C₀ * (1 - x ^ (-1 / 2 : ℝ)) := by
      have h0 : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) x := by
        rw [Set.uIcc_of_le hx]
        exact fun h => lt_irrefl (0 : ℝ) (lt_of_lt_of_le zero_lt_one h.1)
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
      have hexp : (-3 / 2 : ℝ) + 1 = (-1 / 2 : ℝ) := by norm_num
      rw [hexp, Real.one_rpow]
      ring
    have hx_neg_half_nn : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx0.le _
    have hC₀_nn : 0 ≤ C₀ := by positivity
    linarith [hterm1, hmono_int, heval_int, mul_nonneg hC₀_nn hx_neg_half_nn]

def mertensOneBound : ℝ := (Real.log 4 + 8) + 2 * ((Real.log 4 + 4) * 3)

theorem mertensOneBound_pos : 0 < mertensOneBound := by
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  unfold mertensOneBound
  linarith

theorem abs_mertens_one_sub_log_le {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x| ≤ mertensOneBound := by
  have hsplit : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n -
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with ¬n.Prime, Λ n / n := by
    have hprime : ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p =
        ∑ p ∈ Finset.Icc 1 ⌊x⌋₊ with p.Prime, Λ p / p := by
      rw [Nat.primesLE_eq_filter_Icc_one]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2]
    rw [hprime, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 ⌊x⌋₊) Nat.Prime]
    ring
  have h1 := abs_sum_vonMangoldt_div_sub_log_le hx
  have h2 := sum_not_prime_vonMangoldt_div_le x
  have h2_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊ with ¬n.Prime, Λ n / n :=
    Finset.sum_nonneg fun _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have h2_abs : |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n - ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p| ≤
      2 * ((Real.log 4 + 4) * 3) := by
    rw [hsplit, abs_of_nonneg h2_nn]
    exact h2
  calc |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - Real.log x|
      ≤ |∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n| +
          |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n - Real.log x| := abs_sub_le _ _ _
    _ = |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n - ∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log p / p| +
          |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / n - Real.log x| := by rw [abs_sub_comm]
    _ ≤ 2 * ((Real.log 4 + 4) * 3) + (Real.log 4 + 8) := add_le_add h2_abs h1
    _ = mertensOneBound := by rw [mertensOneBound]; ring

private def mertensOneSum (t : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log p / p

def mertensOneRem (t : ℝ) : ℝ :=
  (∑ p ∈ Nat.primesLE ⌊t⌋₊, Real.log p / p) - Real.log t

private lemma mertensOneSum_mono : Monotone mertensOneSum := by
  intro a b hab
  exact Finset.sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono (Nat.floor_mono hab))
    fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)

private lemma measurable_mertensOneRem : Measurable mertensOneRem :=
  mertensOneSum_mono.measurable.sub Real.measurable_log

theorem abs_mertensOneRem_le {t : ℝ} (ht : 1 ≤ t) : |mertensOneRem t| ≤ mertensOneBound :=
  abs_mertens_one_sub_log_le ht

private lemma integrableOn_inv_mul_log_sq_Ioi {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn (fun t : ℝ => (t * Real.log t ^ 2)⁻¹) (Set.Ioi x) ∧
      ∫ t in Set.Ioi x, (t * Real.log t ^ 2)⁻¹ = (Real.log x)⁻¹ := by
  have hderiv : ∀ t ∈ Set.Ici x,
      HasDerivAt (fun u : ℝ => -(Real.log u)⁻¹) ((t * Real.log t ^ 2)⁻¹) t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le one_lt_two (hx.trans ht)
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht1).ne'
    have hlog : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    convert ((Real.hasDerivAt_log ht0).inv hlog).neg using 1
    field_simp [ht0, hlog]
  have hpos : ∀ t ∈ Set.Ioi x, 0 ≤ (t * Real.log t ^ 2)⁻¹ := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_two (hx.trans ht.le)
    positivity
  have hlim : Tendsto (fun t : ℝ => -(Real.log t)⁻¹) atTop (𝓝 0) := by
    have hinv : Tendsto (fun t : ℝ => (Real.log t)⁻¹) atTop (𝓝 0) :=
      Real.tendsto_log_atTop.inv_tendsto_atTop
    simpa only [neg_zero] using hinv.neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim, ?_⟩
  simpa using integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim

theorem integrableOn_mertensOneRem_div :
    IntegrableOn (fun t : ℝ => mertensOneRem t / (t * Real.log t ^ 2)) (Set.Ioi (2 : ℝ)) := by
  have hbase := (integrableOn_inv_mul_log_sq_Ioi (le_rfl : (2 : ℝ) ≤ 2)).1.const_mul mertensOneBound
  refine Integrable.mono' hbase ?_ ?_
  · exact (measurable_mertensOneRem.div
      (measurable_id.mul (Real.measurable_log.pow_const 2))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := one_lt_two.trans ht
    have ht0 : 0 < t := zero_lt_one.trans ht1
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have hden_pos : 0 < t * Real.log t ^ 2 := mul_pos ht0 (sq_pos_of_pos hlog_pos)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (abs_mertensOneRem_le (by linarith))
      (inv_nonneg.mpr hden_pos.le)

def meisselMertensConstant : ℝ :=
  1 - Real.log (Real.log 2) + ∫ t in Set.Ioi (2 : ℝ), mertensOneRem t / (t * Real.log t ^ 2)

theorem sum_inv_primes_eq_abel {x : ℝ} (hx : 2 ≤ x) :
    ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ =
      Real.log (Real.log x) + meisselMertensConstant + mertensOneRem x / Real.log x -
        ∫ t in Set.Ioi x, mertensOneRem t / (t * Real.log t ^ 2) := by
  have hx1 : 1 < x := lt_of_lt_of_le one_lt_two hx
  have hx0 : 0 < x := zero_lt_one.trans hx1
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  let c : ℕ → ℝ := fun p => if p.Prime then Real.log p / p else 0
  have hderiv : ∀ t ∈ Set.Icc (2 : ℝ) x,
      HasDerivAt (fun u : ℝ => (Real.log u)⁻¹) (-(t * Real.log t ^ 2)⁻¹) t := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le one_lt_two ht.1
    have ht0 : t ≠ 0 := (zero_lt_one.trans ht1).ne'
    have hlogt : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    convert (Real.hasDerivAt_log ht0).inv hlogt using 1
    field_simp [ht0, hlogt]
  have hdiff : ∀ t ∈ Set.Icc (2 : ℝ) x, DifferentiableAt ℝ (fun u : ℝ => (Real.log u)⁻¹) t :=
    fun t ht => (hderiv t ht).differentiableAt
  have hcont : ContinuousOn (deriv (fun u : ℝ => (Real.log u)⁻¹)) (Set.Icc (2 : ℝ) x) := by
    have hEq : Set.EqOn (deriv (fun u : ℝ => (Real.log u)⁻¹))
        (fun t : ℝ => -(t * Real.log t ^ 2)⁻¹) (Set.Icc (2 : ℝ) x) :=
      fun t ht => (hderiv t ht).deriv
    refine ContinuousOn.congr ?_ hEq
    have hlog_cc : ContinuousOn Real.log (Set.Icc (2 : ℝ) x) :=
      Real.continuousOn_log.mono fun t ht => (lt_of_lt_of_le zero_lt_two ht.1).ne'
    refine (continuousOn_id.mul (hlog_cc.pow 2)).inv₀ (fun t ht => ?_) |>.neg
    exact mul_ne_zero (lt_of_lt_of_le zero_lt_two ht.1).ne'
      (pow_ne_zero 2 (Real.log_pos (lt_of_lt_of_le one_lt_two ht.1)).ne')
  have hAbel := abel_summation_Ioc_one c zero_le_two hx hdiff hcont
  have hc_sum : ∀ t : ℝ, ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k = mertensOneSum t := by
    intro t
    unfold mertensOneSum
    rw [Nat.primesLE_eq_filter_Icc_one, Finset.sum_filter]
  have hLHS : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ =
      (2 : ℝ)⁻¹ + ∑ k ∈ Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊x⌋₊, c k * (Real.log k)⁻¹ := by
    have hfl2 : ⌊(2 : ℝ)⌋₊ = 2 := Nat.floor_natCast 2
    have hfl_x : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0.le).mpr hx
    have hIcc : Finset.Icc 2 ⌊x⌋₊ = insert 2 (Finset.Ioc 2 ⌊x⌋₊) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
      omega
    have hprime_sum : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ =
        ∑ k ∈ Finset.Icc 2 ⌊x⌋₊, c k * (Real.log k)⁻¹ := by
      rw [Nat.primesLE_eq_filter_Icc_two, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k hk => ?_
      by_cases hp : k.Prime
      · have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
        have hlogk : Real.log k ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
        simp only [c, hp, ↓reduceIte]
        field_simp [hlogk]
      · simp [c, hp]
    rw [hfl2, hprime_sum, hIcc, Finset.sum_insert (by simp)]
    have h2val : c 2 * (Real.log ((2 : ℕ) : ℝ))⁻¹ = (2 : ℝ)⁻¹ := by
      simp only [c, Nat.prime_two, ↓reduceIte, Nat.cast_ofNat]
      field_simp [hlog2.ne']
    rw [h2val]
  have h2_term : mertensOneSum 2 * (Real.log 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [mertensOneSum, Nat.floor_ofNat]
    have hpl : Nat.primesLE 2 = {2} := by decide
    rw [hpl, Finset.sum_singleton]
    push_cast
    field_simp [hlog2.ne']
  have hAbel' : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ =
      mertensOneSum x / Real.log x +
        ∫ t in (2 : ℝ)..x, mertensOneSum t / (t * Real.log t ^ 2) := by
    rw [hLHS, hAbel, hc_sum, hc_sum, h2_term]
    have hint_congr :
        ∫ t in (2 : ℝ)..x, (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, c k) *
            deriv (fun u : ℝ => (Real.log u)⁻¹) t =
          -∫ t in (2 : ℝ)..x, mertensOneSum t / (t * Real.log t ^ 2) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hx] at ht
      rw [hc_sum, (hderiv t ht).deriv]
      ring
    rw [hint_congr]
    ring
  have hint_log : ∫ t in (2 : ℝ)..x, Real.log t / (t * Real.log t ^ 2) =
      Real.log (Real.log x) - Real.log (Real.log 2) := by
    have hd : ∀ t ∈ Set.uIcc (2 : ℝ) x,
        HasDerivAt (fun u : ℝ => Real.log (Real.log u)) (Real.log t / (t * Real.log t ^ 2)) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht1 : 1 < t := lt_of_lt_of_le one_lt_two ht.1
      have ht0 : t ≠ 0 := (zero_lt_one.trans ht1).ne'
      have hlogt : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
      have hc := (Real.hasDerivAt_log hlogt).comp t (Real.hasDerivAt_log ht0)
      refine hc.congr_deriv ?_
      field_simp [ht0, hlogt]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd (intervalIntegrable_log_div_mul_log_sq x hx)
  have hint_rem : IntervalIntegrable (fun t : ℝ => mertensOneRem t / (t * Real.log t ^ 2))
      volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
    exact integrableOn_mertensOneRem_div.mono_set Set.Ioc_subset_Ioi_self
  have hint_log_int := intervalIntegrable_log_div_mul_log_sq x hx
  have hsum_split : ∫ t in (2 : ℝ)..x, mertensOneSum t / (t * Real.log t ^ 2) =
      (∫ t in (2 : ℝ)..x, Real.log t / (t * Real.log t ^ 2)) +
        ∫ t in (2 : ℝ)..x, mertensOneRem t / (t * Real.log t ^ 2) := by
    rw [← intervalIntegral.integral_add hint_log_int hint_rem]
    refine intervalIntegral.integral_congr fun t _ => ?_
    dsimp only [mertensOneRem, mertensOneSum]
    ring
  have hIoi_split : ∫ t in Set.Ioi (2 : ℝ), mertensOneRem t / (t * Real.log t ^ 2) =
      (∫ t in (2 : ℝ)..x, mertensOneRem t / (t * Real.log t ^ 2)) +
        ∫ t in Set.Ioi x, mertensOneRem t / (t * Real.log t ^ 2) := by
    have h1 : IntegrableOn (fun t : ℝ => mertensOneRem t / (t * Real.log t ^ 2)) (Set.Ioc 2 x) :=
      integrableOn_mertensOneRem_div.mono_set Set.Ioc_subset_Ioi_self
    have h2 : IntegrableOn (fun t : ℝ => mertensOneRem t / (t * Real.log t ^ 2)) (Set.Ioi x) :=
      integrableOn_mertensOneRem_div.mono_set (Set.Ioi_subset_Ioi hx)
    rw [← Set.Ioc_union_Ioi_eq_Ioi hx,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi h1 h2,
      intervalIntegral.integral_of_le hx]
  have hx_split : mertensOneSum x / Real.log x = 1 + mertensOneRem x / Real.log x := by
    dsimp only [mertensOneRem, mertensOneSum]
    field_simp [hlogx.ne']
    ring
  rw [hAbel', hx_split, hsum_split, hint_log, meisselMertensConstant, hIoi_split]
  ring

theorem abs_mertens_two_sub_le {x : ℝ} (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ - (Real.log (Real.log x) + meisselMertensConstant)| ≤
      (2 * mertensOneBound) / Real.log x := by
  have hx1 : 1 < x := lt_of_lt_of_le one_lt_two hx
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hdiff : ∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹ -
        (Real.log (Real.log x) + meisselMertensConstant) =
      mertensOneRem x / Real.log x - ∫ t in Set.Ioi x, mertensOneRem t / (t * Real.log t ^ 2) := by
    rw [sum_inv_primes_eq_abel hx]
    ring
  have h1 : |mertensOneRem x / Real.log x| ≤ mertensOneBound / Real.log x := by
    rw [abs_div, abs_of_pos hlogx]
    exact div_le_div_of_nonneg_right (abs_mertensOneRem_le (by linarith)) hlogx.le
  have htail := integrableOn_inv_mul_log_sq_Ioi hx
  have h_int : IntegrableOn (fun t : ℝ => mertensOneRem t / (t * Real.log t ^ 2)) (Set.Ioi x) :=
    integrableOn_mertensOneRem_div.mono_set (Set.Ioi_subset_Ioi hx)
  have h2 : |∫ t in Set.Ioi x, mertensOneRem t / (t * Real.log t ^ 2)| ≤
      mertensOneBound / Real.log x := by
    have hnorm : ‖∫ t in Set.Ioi x, mertensOneRem t / (t * Real.log t ^ 2)‖ ≤
        ∫ t in Set.Ioi x, ‖mertensOneRem t / (t * Real.log t ^ 2)‖ :=
      norm_integral_le_integral_norm _
    have hmono : ∫ t in Set.Ioi x, ‖mertensOneRem t / (t * Real.log t ^ 2)‖ ≤
        ∫ t in Set.Ioi x, mertensOneBound * (t * Real.log t ^ 2)⁻¹ := by
      refine setIntegral_mono_on h_int.norm (htail.1.const_mul mertensOneBound) measurableSet_Ioi
        fun t ht => ?_
      have ht1 : 1 < t := hx1.trans ht
      have hden_pos : 0 < t * Real.log t ^ 2 :=
        mul_pos (zero_lt_one.trans ht1) (sq_pos_of_pos (Real.log_pos ht1))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (abs_mertensOneRem_le (by linarith))
        (inv_nonneg.mpr hden_pos.le)
    have heval : ∫ t in Set.Ioi x, mertensOneBound * (t * Real.log t ^ 2)⁻¹ =
        mertensOneBound / Real.log x := by
      rw [integral_const_mul, htail.2, div_eq_mul_inv]
    rw [← Real.norm_eq_abs]
    exact hnorm.trans (hmono.trans_eq heval)
  rw [hdiff]
  calc |mertensOneRem x / Real.log x - ∫ t in Set.Ioi x, mertensOneRem t / (t * Real.log t ^ 2)|
      ≤ |mertensOneRem x / Real.log x| +
          |∫ t in Set.Ioi x, mertensOneRem t / (t * Real.log t ^ 2)| := abs_sub _ _
    _ ≤ mertensOneBound / Real.log x + mertensOneBound / Real.log x := add_le_add h1 h2
    _ = (2 * mertensOneBound) / Real.log x := by ring


theorem mertensEstimate :
    ∃ M C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ Nat.primesLE ⌊x⌋₊, (p : ℝ)⁻¹) - (Real.log (Real.log x) + M)| ≤ C / Real.log x :=
  ⟨meisselMertensConstant, 2 * mertensOneBound, mul_pos zero_lt_two mertensOneBound_pos,
    fun _ hx => abs_mertens_two_sub_le hx⟩

end

end SmoothPred.Mertens

end


section
namespace SmoothPred

noncomputable section

open scoped BigOperators Classical

def term (p : ℕ) (a : ℝ) : ℂ :=
  (Real.log (p : ℝ) : ℂ) * Complex.exp (((2 * Real.pi * a * (p : ℝ) : ℝ) : ℂ) * Complex.I)

def primesUpTo (Y : ℕ) : Finset ℕ :=
  (Finset.Icc 3 Y).filter Nat.Prime

def smoothUpTo (Y : ℕ) : Finset ℕ :=
  (primesUpTo Y).filter (fun p : ℕ => ∀ q ∈ (p - 1).primeFactors, q ^ (2 : ℕ) ≤ Y)

def P (Y : ℕ) (a : ℝ) : ℂ :=
  ∑ p ∈ primesUpTo Y, term p a

def D (Y : ℕ) (a : ℝ) : ℂ :=
  (∑ p ∈ smoothUpTo Y, term p a) - ((1 - Real.log 2 : ℝ) : ℂ) * P Y a

def logMass (Y : ℕ) : ℝ :=
  ∑ p ∈ primesUpTo Y, Real.log (p : ℝ)

theorem norm_term {p : ℕ} (hp : 1 ≤ p) (a : ℝ) : ‖term p a‖ = Real.log (p : ℝ) := by
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp)
  rw [term, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hlog]

theorem norm_P_le (Y : ℕ) (a : ℝ) : ‖P Y a‖ ≤ logMass Y := by
  calc
    ‖P Y a‖ ≤ ∑ p ∈ primesUpTo Y, ‖term p a‖ := norm_sum_le _ _
    _ = logMass Y := by
      unfold logMass
      apply Finset.sum_congr rfl
      intro p hp
      have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
      exact norm_term (le_trans (by decide : 1 ≤ 2) hprime.two_le) a

theorem logMass_le (Y : ℕ) : logMass Y ≤ Real.log 4 * (Y : ℝ) := by
  calc
    logMass Y ≤ Chebyshev.theta (Y : ℝ) := by
      rw [logMass, Chebyshev.theta_eq_sum_Icc, Nat.floor_natCast]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hp, hprime⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le p, (Finset.mem_Icc.mp hp).2⟩,
          hprime⟩
      · intro p hp _
        have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
        have hp : 1 ≤ p := le_trans (by decide : 1 ≤ 2) hprime.two_le
        exact Real.log_nonneg (by exact_mod_cast hp)
    _ ≤ Real.log 4 * (Y : ℝ) := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg Y)

end

end SmoothPred

end


section
namespace SmoothPred

def large (Y n : ℕ) : Finset ℕ :=
  n.primeFactors.filter fun q => Y < q ^ (2 : ℕ)

noncomputable def innerFactors (Y n : ℕ) (U : ℝ) : Finset ℕ :=
  (large Y n).filter fun q => (q : ℝ) ≤ U

noncomputable def tailFactors (Y n : ℕ) (U : ℝ) : Finset ℕ :=
  (large Y n).filter fun q => U < (q : ℝ)

theorem card_large_le_one {Y n : ℕ} (hn : 0 < n) (hy : n ≤ Y) :
    (large Y n).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro p hp q hq
  change p ∈ n.primeFactors.filter (fun r => Y < r ^ (2 : ℕ)) at hp
  change q ∈ n.primeFactors.filter (fun r => Y < r ^ (2 : ℕ)) at hq
  rcases Finset.mem_filter.mp hp with ⟨hp, hpY⟩
  rcases Finset.mem_filter.mp hq with ⟨hq, hqY⟩
  by_contra hne
  have hdvd : p * q ∣ n :=
    Nat.Prime.dvd_mul_of_dvd_ne hne
      (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hq)
  have hprod : p * q ≤ Y := (Nat.le_of_dvd hn hdvd).trans hy
  have hlarge : Y < p * q := by
    rcases le_total p q with hpq | hqp
    · exact hpY.trans_le (by simpa only [pow_two] using Nat.mul_le_mul_left p hpq)
    · exact hqY.trans_le (by simpa only [pow_two] using Nat.mul_le_mul_right q hqp)
  exact (not_lt_of_ge hprod) hlarge

theorem card_split (Y n : ℕ) (U : ℝ) :
    (innerFactors Y n U).card + (tailFactors Y n U).card = (large Y n).card := by
  have htail : tailFactors Y n U = (large Y n).filter (fun q : ℕ => ¬ (q : ℝ) ≤ U) := by
    ext q
    simp only [tailFactors, Finset.mem_filter, not_le]
  rw [innerFactors, htail]
  exact Finset.card_filter_add_card_filter_not (s := large Y n) (fun q : ℕ => (q : ℝ) ≤ U)

theorem smooth_iff (Y n : ℕ) :
    (∀ q ∈ n.primeFactors, q ^ (2 : ℕ) ≤ Y) ↔ (large Y n).card = 0 := by
  simp only [large, Finset.card_eq_zero, Finset.filter_eq_empty_iff, not_lt]

end SmoothPred

end


section
namespace SmoothPred

noncomputable section

open scoped BigOperators Classical

def cut (Y : ℕ) (η : ℝ) : ℝ :=
  (Y : ℝ) ^ (1 - η)

def interior (Y : ℕ) (η : ℝ) : Finset ℕ :=
  (Nat.primesLE Y).filter (fun q : ℕ => Y < q ^ (2 : ℕ) ∧ (q : ℝ) ≤ cut Y η)

def F (Y : ℕ) (η : ℝ) (n : ℕ) : ℝ :=
  ((interior Y η).filter (fun q => q ∣ n)).card

def CI (Y : ℕ) (η : ℝ) : ℝ :=
  ∑ q ∈ interior Y η, (q : ℝ)⁻¹

def E (Y : ℕ) (η a : ℝ) : ℂ :=
  ∑ p ∈ primesUpTo Y, term p a * ((F Y η (p - 1) - CI Y η : ℝ) : ℂ)

def tail (Y : ℕ) (η a : ℝ) : ℂ :=
  ∑ p ∈ primesUpTo Y,
    (((tailFactors Y (p - 1) (cut Y η)).card : ℝ) : ℂ) * term p a

def tailMass (Y : ℕ) (η : ℝ) : ℝ :=
  ∑ p ∈ primesUpTo Y, ((tailFactors Y (p - 1) (cut Y η)).card : ℝ) * Real.log (p : ℝ)

private theorem interior_filter_eq_inner {Y n : ℕ} (η : ℝ) (hn : 0 < n) (hY : n ≤ Y) :
    (interior Y η).filter (fun q => q ∣ n) = innerFactors Y n (cut Y η) := by
  ext q
  simp only [interior, innerFactors, large, Finset.mem_filter, Nat.mem_primesLE]
  constructor
  · rintro ⟨hmem, hdvd⟩
    have hprime : q.Prime := by tauto
    have hfac : q ∈ n.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨hprime, hdvd, Nat.ne_of_gt hn⟩
    tauto
  · rintro ⟨⟨hfac, hsquare⟩, hcut⟩
    have hprime := Nat.prime_of_mem_primeFactors hfac
    have hdvd := Nat.dvd_of_mem_primeFactors hfac
    have hle : q ≤ Y := (Nat.le_of_dvd hn hdvd).trans hY
    tauto

private theorem smooth_term_split {Y p : ℕ} (η a : ℝ) (hp : p ∈ primesUpTo Y) :
    (if ∀ q ∈ (p - 1).primeFactors, q ^ (2 : ℕ) ≤ Y then term p a else 0) =
      term p a - term p a * (F Y η (p - 1) : ℂ) -
        (((tailFactors Y (p - 1) (cut Y η)).card : ℝ) : ℂ) * term p a := by
  have hpBounds := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
  have hn : 0 < p - 1 := by omega
  have hY : p - 1 ≤ Y := (Nat.sub_le p 1).trans hpBounds.2
  have hsumReal : F Y η (p - 1) + ((tailFactors Y (p - 1) (cut Y η)).card : ℝ) =
      ((large Y (p - 1)).card : ℝ) := by
    rw [F, interior_filter_eq_inner η hn hY]
    exact_mod_cast (card_split Y (p - 1) (cut Y η))
  have hsum : (F Y η (p - 1) : ℂ) +
      (((tailFactors Y (p - 1) (cut Y η)).card : ℝ) : ℂ) =
      (((large Y (p - 1)).card : ℝ) : ℂ) := by
    simpa only [Complex.ofReal_add] using congrArg Complex.ofReal hsumReal
  have hcard := card_large_le_one hn hY
  calc
    (if ∀ q ∈ (p - 1).primeFactors, q ^ (2 : ℕ) ≤ Y then term p a else 0) =
        term p a - term p a * (((large Y (p - 1)).card : ℝ) : ℂ) := by
      rw [smooth_iff]
      by_cases hzero : (large Y (p - 1)).card = 0
      · simp [hzero]
      · have hone : (large Y (p - 1)).card = 1 := by omega
        simp [hone]
    _ = _ := by
      rw [← hsum]
      ring

theorem decompose (Y : ℕ) (η a : ℝ) :
    D Y a = -E Y η a + ((Real.log 2 - CI Y η : ℝ) : ℂ) * P Y a - tail Y η a := by
  have hsmooth : (∑ p ∈ smoothUpTo Y, term p a) =
      P Y a - (∑ p ∈ primesUpTo Y, term p a * (F Y η (p - 1) : ℂ)) - tail Y η a := by
    rw [smoothUpTo, Finset.sum_filter]
    unfold P tail
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun p hp => smooth_term_split η a hp)
  have hE : E Y η a =
      (∑ p ∈ primesUpTo Y, term p a * (F Y η (p - 1) : ℂ)) - (CI Y η : ℂ) * P Y a := by
    unfold E P
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Complex.ofReal_sub]
    ring
  rw [D, hsmooth, hE]
  simp only [Complex.ofReal_sub, Complex.ofReal_one]
  ring

theorem norm_tail_le (Y : ℕ) (η a : ℝ) : ‖tail Y η a‖ ≤ tailMass Y η := by
  calc
    ‖tail Y η a‖ ≤ ∑ p ∈ primesUpTo Y,
        ‖(((tailFactors Y (p - 1) (cut Y η)).card : ℝ) : ℂ) * term p a‖ := norm_sum_le _ _
    _ = tailMass Y η := by
      unfold tailMass
      apply Finset.sum_congr rfl
      intro p hp
      have hprime : p.Prime := (Finset.mem_filter.mp hp).2
      have hpOne : 1 ≤ p := le_trans (by decide : 1 ≤ 2) hprime.two_le
      have hcard : 0 ≤ ((tailFactors Y (p - 1) (cut Y η)).card : ℝ) := Nat.cast_nonneg _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcard, norm_term hpOne a]

end

end SmoothPred

end


section
namespace SmoothPred

def Small (f : ℕ → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ Y : ℕ, N ≤ Y → ∀ a : ℝ, f Y a ≤ ε * (Y : ℝ)

def LinearError (r : ℝ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Set.Ioo (0 : ℝ) (1 / 4),
    ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ Y : ℕ, N ≤ Y →
      r η Y ≤ (C * η + δ) * (Y : ℝ)

theorem combineBudget (d : ℕ → ℝ → ℝ) (e : ℝ → ℕ → ℝ → ℝ)
    (r t : ℝ → ℕ → ℝ)
    (hd : ∀ η ∈ Set.Ioo (0 : ℝ) (1 / 4),
      ∀ Y a, d Y a ≤ e η Y a + r η Y + t η Y)
    (he : ∀ η ∈ Set.Ioo (0 : ℝ) (1 / 4), Small (e η))
    (hr : LinearError r) (ht : LinearError t) : Small d := by
  intro ε hε
  obtain ⟨Cr, hCr, hr⟩ := hr
  obtain ⟨Ct, hCt, ht⟩ := ht
  have hden : 0 < 4 * (Cr + Ct + 1) := by positivity
  let η : ℝ := min (1 / 8) (ε / (4 * (Cr + Ct + 1)))
  have hη0 : 0 < η := lt_min (by norm_num) (div_pos hε hden)
  have hη8 : η ≤ 1 / 8 := min_le_left _ _
  have hη : η ∈ Set.Ioo (0 : ℝ) (1 / 4) := ⟨hη0, by linarith⟩
  have hηdiv : η ≤ ε / (4 * (Cr + Ct + 1)) := min_le_right _ _
  have hηmul : η * (4 * (Cr + Ct + 1)) ≤ ε := (le_div_iff₀ hden).mp hηdiv
  have hcoef : ε / 4 + (Cr * η + ε / 4) + (Ct * η + ε / 4) ≤ ε := by
    nlinarith only [hηmul, hη0]
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨Ne, he⟩ := he η hη (ε / 4) hδ
  obtain ⟨Nr, hr⟩ := hr η hη (ε / 4) hδ
  obtain ⟨Nt, ht⟩ := ht η hη (ε / 4) hδ
  refine ⟨max Ne (max Nr Nt), ?_⟩
  intro Y hY a
  have heY : Ne ≤ Y := (le_max_left Ne (max Nr Nt)).trans hY
  have hrtY : max Nr Nt ≤ Y := (le_max_right Ne (max Nr Nt)).trans hY
  have hrY : Nr ≤ Y := (le_max_left Nr Nt).trans hrtY
  have htY : Nt ≤ Y := (le_max_right Nr Nt).trans hrtY
  calc
    d Y a ≤ e η Y a + r η Y + t η Y := hd η hη Y a
    _ ≤ (ε / 4) * (Y : ℝ) + (Cr * η + ε / 4) * (Y : ℝ) +
        (Ct * η + ε / 4) * (Y : ℝ) :=
      by exact add_le_add (add_le_add (he Y heY a) (hr Y hrY)) (ht Y htY)
    _ = (ε / 4 + (Cr * η + ε / 4) + (Ct * η + ε / 4)) * (Y : ℝ) := by ring
    _ ≤ ε * (Y : ℝ) := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg Y)

end SmoothPred

end
