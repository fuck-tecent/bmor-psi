import Mathlib

namespace GoldbachAppendixC

open Finset

theorem affine_line_unique {F : Type*} [Field F] (u v x y c : F)
    (hna : u * y - v * x ≠ 0)
    (hdet : u * (c * y) - v * (c * x) = u * y - v * x) :
    c * x = x ∧ c * y = y := by
  have h : (c - 1) * (u * y - v * x) = 0 := by linear_combination hdet
  have hc := (mul_eq_zero.mp h).resolve_right hna
  simp [sub_eq_zero.mp hc]

theorem unique_basis_coords {R : Type*} [CommRing R] (a b c d x y x' y' : R)
    (hunit : IsUnit (a * d - b * c))
    (h1 : a*x + b*y = a*x' + b*y') (h2 : c*x + d*y = c*x' + d*y') :
    x = x' ∧ y = y' := by
  constructor
  · apply hunit.mul_right_cancel
    linear_combination d * h1 - b * h2
  · apply hunit.mul_right_cancel
    linear_combination a * h2 - c * h1

theorem returns_mod_product (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (x y : ℤ)
    (h : ∀ p ∈ T, x ≡ y [ZMOD (p : ℤ)]) :
    x ≡ y [ZMOD (∏ p ∈ T, (p : ℤ))] := by
  apply Int.modEq_iff_dvd.mpr
  refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_)
    (fun p hp => Int.modEq_iff_dvd.mp (h p hp))
  exact ((Nat.coprime_primes (hT p hp) (hT q hq)).2 hpq).isCoprime

theorem residue_slice_card (S : Finset ℤ) (A : ℝ) (r z : ℤ)
    (hA : 0 ≤ A) (hz : 0 < z)
    (hS : ∀ x ∈ S, |(x : ℝ)| ≤ A ∧ x ≡ r [ZMOD z]) :
    (S.card : ℝ) ≤ 2 * A / z + 1 := by
  let lo : ℝ := (-A - r) / z
  let hi : ℝ := (A - r) / z
  let K : Finset ℤ := Icc ⌈lo⌉ ⌊hi⌋
  have hzr : (0 : ℝ) < z := by exact_mod_cast hz
  have sub : S ⊆ K.image (fun n : ℤ => r + z * n) := by
    intro x hx
    obtain ⟨habs, hmod⟩ := hS x hx
    obtain ⟨n, hn⟩ := Int.modEq_iff_dvd.mp hmod.symm
    have he : x = r + z * n := by omega
    have her : (x : ℝ) = r + (z : ℝ) * n := by exact_mod_cast he
    refine mem_image.mpr ⟨n, mem_Icc.mpr ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩, he.symm⟩
    · apply (div_le_iff₀ hzr).2
      linarith [(abs_le.mp habs).1]
    · apply (le_div_iff₀ hzr).2
      linarith [(abs_le.mp habs).2]
  have hcard : S.card ≤ K.card := (card_le_card sub).trans card_image_le
  apply le_trans (show (S.card : ℝ) ≤ K.card by exact_mod_cast hcard)
  by_cases hlo : ⌈lo⌉ ≤ ⌊hi⌋
  · have hnonneg : 0 ≤ ⌊hi⌋ + 1 - ⌈lo⌉ := by omega
    have hk : (K.card : ℝ) = (⌊hi⌋ : ℤ) + 1 - (⌈lo⌉ : ℤ) := by
      dsimp [K]
      rw [Int.card_Icc]
      exact_mod_cast Int.toNat_of_nonneg hnonneg
    rw [hk]
    have hdiff : hi - lo = 2 * A / z := by dsimp [hi, lo]; ring
    linarith [Int.floor_le hi, Int.le_ceil lo]
  · have hk : K = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hk]
    simp only [card_empty, Nat.cast_zero]
    positivity

theorem rectangle_card (S : Finset (ℤ × ℤ)) (A B : ℝ) (r s z : ℤ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hz : 0 < z)
    (hS : ∀ p ∈ S, (|(p.1 : ℝ)| ≤ A ∧ p.1 ≡ r [ZMOD z]) ∧
      (|(p.2 : ℝ)| ≤ B ∧ p.2 ≡ s [ZMOD z])) :
    (S.card : ℝ) ≤ (2 * A / z + 1) * (2 * B / z + 1) := by
  have sub : S ⊆ (S.image Prod.fst).product (S.image Prod.snd) := by
    intro p hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hp, mem_image_of_mem _ hp⟩
  have hcard := card_le_card sub
  have hprod : ((S.image Prod.fst).product (S.image Prod.snd)).card =
      (S.image Prod.fst).card * (S.image Prod.snd).card := Finset.card_product _ _
  rw [hprod] at hcard
  apply le_trans (show (S.card : ℝ) ≤ ((S.image Prod.fst).card : ℝ) *
    ((S.image Prod.snd).card : ℝ) by exact_mod_cast hcard)
  have ha := residue_slice_card (S.image Prod.fst) A r z hA hz (by
    intro x hx; obtain ⟨p, hp, rfl⟩ := mem_image.mp hx; exact (hS p hp).1)
  have hb := residue_slice_card (S.image Prod.snd) B s z hB hz (by
    intro x hx; obtain ⟨p, hp, rfl⟩ := mem_image.mp hx; exact (hS p hp).2)
  exact mul_le_mul ha hb (by positivity) (by positivity)

theorem mixed_row_class (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → ℂ)
    (A B Y lam K : ℝ) (r s z : ℤ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hY : 0 < Y) (hK : 0 ≤ K) (hz : 0 < z)
    (harea : A * B ≤ 2 ^ 44 * Y)
    (hsideA : A ≤ 2 ^ 22 * Y ^ (4 / 5 : ℝ))
    (hsideB : B ≤ 2 ^ 22 * Y ^ (4 / 5 : ℝ))
    (hret : 1 / (z : ℝ) ≤ Real.exp (-lam))
    (hborn : (z : ℝ) / Y ≤ 4 * Real.exp (-lam))
    (hS : ∀ p ∈ S, (|(p.1 : ℝ)| ≤ A ∧ p.1 ≡ r [ZMOD z]) ∧
      (|(p.2 : ℝ)| ≤ B ∧ p.2 ≡ s [ZMOD z]))
    (hw : ∀ p ∈ S, ‖w p‖ ≤ K * ((z : ℝ) / Y)) :
    ∑ p ∈ S, ‖w p‖ ≤ K * (((2 : ℝ)^46 + 4) * Real.exp (-lam) +
      2^24 * Y ^ (-(1 / 5 : ℝ))) := by
  have hzr : (0 : ℝ) < z := by exact_mod_cast hz
  have hcard := rectangle_card S A B r s z hA hB hz hS
  have hpow : Y ^ (4 / 5 : ℝ) / Y = Y ^ (-(1 / 5 : ℝ)) := by
    rw [← Real.rpow_sub_one hY.ne']
    norm_num
  have harea' : (A * B) / Y ≤ (2 : ℝ)^44 := (div_le_iff₀ hY).2 harea
  have hsides : (A + B) / Y ≤ (2 : ℝ)^23 * Y ^ (-(1 / 5 : ℝ)) := by
    rw [← hpow, ← mul_div_assoc]
    apply (div_le_div_iff_of_pos_right hY).2 (show A + B ≤ (2 : ℝ)^23 * Y ^ (4 / 5 : ℝ) by
      linarith)
  have head : (4 * ((A * B) / Y)) * (1 / (z : ℝ)) ≤ (2 : ℝ)^46 * Real.exp (-lam) := by
    apply mul_le_mul _ hret (by positivity) (by positivity)
    linarith
  have he : (2 * A / z + 1) * (2 * B / z + 1) * ((z : ℝ) / Y) =
      4 * ((A * B) / Y) * (1 / (z : ℝ)) + 2 * ((A + B) / Y) + (z : ℝ) / Y := by
    field_simp; ring
  calc
    ∑ p ∈ S, ‖w p‖ ≤ ∑ _p ∈ S, K * ((z : ℝ) / Y) := sum_le_sum hw
    _ = K * ((S.card : ℝ) * ((z : ℝ) / Y)) := by simp; ring
    _ ≤ K * (((2 : ℝ)^46 + 4) * Real.exp (-lam) + 2^24 * Y ^ (-(1 / 5 : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ hK
      apply le_trans (mul_le_mul_of_nonneg_right hcard (by positivity))
      rw [he]
      linarith

end GoldbachAppendixC
