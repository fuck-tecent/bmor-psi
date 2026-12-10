import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.Defs

open scoped BigOperators

noncomputable section

namespace TernaryFootprint

lemma weighted_good_bad_bound (s bad : Finset ℕ) (w e : ℕ → ℝ)
    (H X u t B D : ℝ)
    (hH : 0 ≤ H) (hX : 0 ≤ X) (hu : 0 ≤ u) (ht : 0 ≤ t)
    (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hcard : (s.card : ℝ) ≤ H)
    (hbad : (bad.card : ℝ) ≤ B * H ^ ((3 : ℝ) / 4) * u ^ 9)
    (hw : ∀ p ∈ s, 0 ≤ w p ∧ w p ≤ u)
    (hall : ∀ p ∈ s, |e p| ≤ D * X * u ^ 2)
    (hgood : ∀ p ∈ s, p ∉ bad → |e p| ≤ D * X * u * t)
    (hscaleGood : u ^ 3 * t ^ 2 ≤ t)
    (hscaleBad : H ^ ((3 : ℝ) / 4) * u ^ 14 ≤ H * t) :
    (∑ p ∈ s, w p * (e p) ^ 2) ≤ D ^ 2 * (1 + B) * H * X ^ 2 * t := by
  let G : ℝ := u * (D * X * u * t) ^ 2
  let Q : ℝ := u * (D * X * u ^ 2) ^ 2
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hpoint : ∀ p ∈ s, w p * (e p) ^ 2 ≤ G + if p ∈ bad then Q else 0 := by
    intro p hp
    obtain ⟨hwp, hwpu⟩ := hw p hp
    by_cases hpb : p ∈ bad
    · have hsquare : (e p) ^ 2 ≤ (D * X * u ^ 2) ^ 2 := by
        calc
          (e p) ^ 2 = |e p| ^ 2 := (sq_abs _).symm
          _ ≤ (D * X * u ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hall p hp) 2
      have hv : w p * (e p) ^ 2 ≤ Q :=
        mul_le_mul hwpu hsquare (sq_nonneg _) hu
      simpa only [if_pos hpb] using hv.trans (le_add_of_nonneg_left hG)
    · have hsquare : (e p) ^ 2 ≤ (D * X * u * t) ^ 2 := by
        calc
          (e p) ^ 2 = |e p| ^ 2 := (sq_abs _).symm
          _ ≤ (D * X * u * t) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hgood p hp hpb) 2
      have hv : w p * (e p) ^ 2 ≤ G :=
        mul_le_mul hwpu hsquare (sq_nonneg _) hu
      simpa only [if_neg hpb, add_zero] using hv
  have hfilter : ((s.filter (fun p => p ∈ bad)).card : ℝ) ≤ (bad.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (show s.filter (fun p => p ∈ bad) ⊆ bad from
      fun p hp => (Finset.mem_filter.mp hp).2)
  have hsum : (∑ p ∈ s, w p * (e p) ^ 2) ≤ H * G + (bad.card : ℝ) * Q := by
    calc
      (∑ p ∈ s, w p * (e p) ^ 2) ≤
          ∑ p ∈ s, (G + if p ∈ bad then Q else 0) := Finset.sum_le_sum hpoint
      _ = (s.card : ℝ) * G + ((s.filter (fun p => p ∈ bad)).card : ℝ) * Q := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ H * G + (bad.card : ℝ) * Q  := by
        exact add_le_add (mul_le_mul_of_nonneg_right hcard hG)
          (mul_le_mul_of_nonneg_right hfilter hQ)
  have hgoodTotal : H * G ≤ D ^ 2 * X ^ 2 * H * t := by
    calc
      H * G = D ^ 2 * X ^ 2 * H * (u ^ 3 * t ^ 2) := by dsimp [G]; ring
      _ ≤ D ^ 2 * X ^ 2 * H * t :=
        mul_le_mul_of_nonneg_left hscaleGood (by positivity)
  have hbadTotal : (bad.card : ℝ) * Q ≤ B * D ^ 2 * X ^ 2 * H * t := by
    calc
      (bad.card : ℝ) * Q ≤ (B * H ^ ((3 : ℝ) / 4) * u ^ 9) * Q :=
        mul_le_mul_of_nonneg_right hbad hQ
      _ = B * D ^ 2 * X ^ 2 * (H ^ ((3 : ℝ) / 4) * u ^ 14) := by dsimp [Q]; ring
      _ ≤ B * D ^ 2 * X ^ 2 * (H * t) :=
        mul_le_mul_of_nonneg_left hscaleBad (by positivity)
      _ = B * D ^ 2 * X ^ 2 * H * t := by ring
  calc
    (∑ p ∈ s, w p * (e p) ^ 2) ≤ H * G + (bad.card : ℝ) * Q := hsum
    _ ≤ D ^ 2 * X ^ 2 * H * t + B * D ^ 2 * X ^ 2 * H * t  := by
      exact add_le_add hgoodTotal hbadTotal
    _ = D ^ 2 * (1 + B) * H * X ^ 2 * t := by ring

end TernaryFootprint
