import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions.Goldbach.DoubleSieve5Defs
import Conjectures.EmberEdisonNumberTheory.FrontierWeakGoldbachSemiprimeWindow.Goldbach.SieveRangePiecesAuxBasic

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve5PiecesWall (Migrated snapshot after v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach
open Finset
open scoped Classical
noncomputable section

namespace DS5Pieces

private theorem card_subset_nat_Icc_le (S : Finset ℕ) {a b : ℕ}
    (hab : a ≤ b) (hsub : S ⊆ Icc a b) : (S.card : ℝ) ≤ (b : ℝ) + 1 - (a : ℝ) := by
  have hcard : S.card ≤ b + 1 - a := (card_le_card hsub).trans_eq (Nat.card_Icc a b)
  have hcast : (S.card : ℝ) ≤ ((b + 1 - a : ℕ) : ℝ) := Nat.cast_le.mpr hcard
  have hab' : a ≤ b + 1 := hab.trans (Nat.le_succ b)
  rw [Nat.cast_sub hab', Nat.cast_add, Nat.cast_one] at hcast
  exact hcast

theorem card_nat_interval_le (S : Finset ℕ) {lo hi : ℝ} (hle : lo ≤ hi)
    (hS : ∀ n ∈ S, lo ≤ (n : ℝ) ∧ (n : ℝ) ≤ hi) :
    (S.card : ℝ) ≤ hi - lo + 1 := by
  by_cases h : S.Nonempty
  · let a := S.min' h
    let b := S.max' h
    have ha : lo ≤ (a : ℝ) := (hS _ (min'_mem S h)).1
    have hb : (b : ℝ) ≤ hi := (hS _ (max'_mem S h)).2
    have hab : a ≤ b := min'_le _ _ (max'_mem S h)
    have hsub : S ⊆ Icc a b :=
      fun n hn => mem_Icc.mpr ⟨min'_le _ _ hn, le_max' _ _ hn⟩
    calc
      (S.card : ℝ) ≤ (b : ℝ) + 1 - (a : ℝ) := card_subset_nat_Icc_le S hab hsub
      _ ≤ hi + 1 - lo := sub_le_sub (add_le_add_left hb 1) ha
      _ = hi - lo + 1 := add_sub_right_comm hi 1 lo
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
    exact add_nonneg (sub_nonneg.mpr hle) zero_le_one

private theorem quotient_mem_interval {n d : ℕ} {y w : ℝ} (hd : 0 < (d : ℝ))
    (hdvd : d ∣ n) (hnear : |(n : ℝ) - y| ≤ w) :
    (y - w) / d ≤ ((n / d : ℕ) : ℝ) ∧ ((n / d : ℕ) : ℝ) ≤ (y + w) / d := by
  have hmul : ((n / d : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
  obtain ⟨hl, hu⟩ := abs_le.mp hnear
  constructor
  · apply (div_le_iff₀ hd).mpr
    rw [hmul, sub_eq_add_neg, add_comm y (-w)]
    exact le_sub_iff_add_le.mp hl
  · apply (le_div_iff₀ hd).mpr
    rw [hmul, add_comm y w]
    exact sub_le_iff_le_add.mp hu

private theorem quotient_interval_length (d y w : ℝ) :
    (y + w) / d - (y - w) / d + 1 = 1 + 2 * w / d := by
  have hwidth : (y + w) - (y - w) = 2 * w := by ring
  rw [← sub_div, hwidth, add_comm]

theorem card_multiples_near_le (S : Finset ℕ) {d : ℕ} (hd : 0 < d)
    {y w : ℝ} (hw : 0 ≤ w)
    (hS : ∀ n ∈ S, d ∣ n ∧ |(n : ℝ) - y| ≤ w) :
    (S.card : ℝ) ≤ 1 + 2 * w / d := by
  have hinj : Set.InjOn (fun n : ℕ => n / d) S := by
    intro n hn m hm he
    change n / d = m / d at he
    calc
      n = n / d * d := (Nat.div_mul_cancel (hS n hn).1).symm
      _ = m / d * d := by rw [he]
      _ = m := Nat.div_mul_cancel (hS m hm).1
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hends : y - w ≤ y + w := (sub_le_self _ hw).trans (le_add_of_nonneg_right hw)
  have hcount := card_nat_interval_le (S.image fun n => n / d)
    (lo := (y - w) / d) (hi := (y + w) / d) (div_le_div_of_nonneg_right hends hd'.le) (by
      intro j hj
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hj
      obtain ⟨hdvd, hnear⟩ := hS n hn
      exact quotient_mem_interval hd' hdvd hnear)
  rw [card_image_of_injOn hinj, quotient_interval_length] at hcount
  exact hcount

def wall (X : ℕ) (γ ξ K : ℝ) : Finset ℕ :=
  (Icc 1 (Y X)).filter fun n : ℕ => ∃ d ∈ n.divisors,
    x X / 16 ≤ (d : ℝ) ^ (1 / γ) ∧ (d : ℝ) ^ (1 / γ) ≤ 4 * x X ∧
    |(n : ℝ) - (d : ℝ) ^ (1 / γ)| ≤ K * x X ^ (1 - ξ)

private def wallDivisors (a b : ℝ) : Finset ℕ :=
  (Icc 1 ⌊b⌋₊).filter fun d : ℕ => a ≤ (d : ℝ)

private def wallMultiples (X d : ℕ) (γ w : ℝ) : Finset ℕ :=
  (Icc 1 (Y X)).filter fun n : ℕ =>
    d ∣ n ∧ |(n : ℝ) - (d : ℝ) ^ (1 / γ)| ≤ w

private theorem card_wallDivisors_le (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    ((wallDivisors a b).card : ℝ) ≤ b := calc
  _ ≤ ((Icc 1 ⌊b⌋₊).card : ℝ) := Nat.cast_le.mpr (card_filter_le _ _)
  _ = (⌊b⌋₊ : ℕ) := by simp [Nat.card_Icc]
  _ ≤ b := Nat.floor_le hb

private theorem rpow_divisor_bounds {lo hi d γ : ℝ} (hlo : 0 ≤ lo) (hd : 0 ≤ d)
    (hγ : 0 < γ) (hleft : lo ≤ d ^ (1 / γ)) (hright : d ^ (1 / γ) ≤ hi) :
    lo ^ γ ≤ d ∧ d ≤ hi ^ γ := by
  have he : (d ^ (1 / γ)) ^ γ = d := by
    rw [← Real.rpow_mul hd, div_mul_cancel₀ _ hγ.ne', Real.rpow_one]
  exact ⟨(Real.rpow_le_rpow hlo hleft hγ.le).trans_eq he,
    he ▸ Real.rpow_le_rpow (Real.rpow_nonneg hd _) hright hγ.le⟩

private theorem wall_subset_biUnion {X : ℕ} {γ ξ K : ℝ} (hx : 0 < x X) (hγ : 0 < γ) :
    wall X γ ξ K ⊆ (wallDivisors ((x X / 16) ^ γ) ((4 * x X) ^ γ)).biUnion
      (fun d => wallMultiples X d γ (K * x X ^ (1 - ξ))) := by
  intro n hn
  obtain ⟨hnI, d, hd, hdl, hdu, hwall⟩ := mem_filter.mp hn
  have hdvd := Nat.dvd_of_mem_divisors hd
  have hdpos := Nat.pos_of_dvd_of_pos hdvd (mem_Icc.mp hnI).1
  have hlo : 0 ≤ x X / 16 := div_nonneg hx.le (by norm_num)
  obtain ⟨hda, hdb⟩ := rpow_divisor_bounds hlo (Nat.cast_nonneg d) hγ hdl hdu
  exact mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨mem_Icc.mpr ⟨hdpos, Nat.le_floor hdb⟩, hda⟩,
    mem_filter.mpr ⟨hnI, hdvd, hwall⟩⟩

private theorem card_wallMultiples_le {X d : ℕ} {γ w a b : ℝ}
    (ha : 0 < a) (hw : 0 ≤ w) (hd : d ∈ wallDivisors a b) :
    ((wallMultiples X d γ w).card : ℝ) ≤ 1 + 2 * w / a := by
  obtain ⟨hdI, hda⟩ := mem_filter.mp hd
  refine (card_multiples_near_le (wallMultiples X d γ w) (mem_Icc.mp hdI).1 hw
    (fun n hn => (mem_filter.mp hn).2)).trans ?_
  have hnum : 0 ≤ 2 * w := mul_nonneg (by norm_num) hw
  have hdiv : 2 * w / (d : ℝ) ≤ 2 * w / a := div_le_div_of_nonneg_left hnum ha hda
  exact add_le_add_right hdiv 1

private theorem cast_card_le_sum_of_subset_biUnion {S D : Finset ℕ} {V : ℕ → Finset ℕ}
    (hsub : S ⊆ D.biUnion V) : (S.card : ℝ) ≤ ∑ d ∈ D, ((V d).card : ℝ) := by
  have hcount : S.card ≤ ∑ d ∈ D, (V d).card :=
    (card_le_card hsub).trans card_biUnion_le
  exact_mod_cast hcount

private theorem mul_one_add_div_div (A P Q K T : ℝ) (hP : P ≠ 0) :
    (A * P) * (1 + 2 * (K * T) / (P / Q)) = A * P + A * (2 * K * Q) * T := by
  rw [mul_add, mul_one, div_div_eq_mul_div]
  apply congrArg (fun r : ℝ => A * P + r)
  calc
    (A * P) * (2 * (K * T) * Q / P) = A * ((2 * (K * T) * Q / P) * P) := by
      rw [mul_assoc, mul_comm P]
    _ = A * (2 * (K * T) * Q) :=
      congrArg (fun r : ℝ => A * r) (div_mul_cancel₀ _ hP)
    _ = _ := by
      rw [← mul_assoc 2 K T, mul_right_comm (2 * K) T Q, ← mul_assoc A (2 * K * Q) T]

private theorem wall_bound_expansion {u : ℝ} (hu : 0 < u) (γ ξ K : ℝ) :
    (4 * u) ^ γ * (1 + 2 * (K * u ^ (1 - ξ)) / (u / 16) ^ γ) =
      (4 : ℝ) ^ γ * u ^ γ + (4 : ℝ) ^ γ * (2 * K * (16 : ℝ) ^ γ) * u ^ (1 - ξ) := by
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hu.le,
    Real.div_rpow hu.le (by norm_num : (0 : ℝ) ≤ 16)]
  exact mul_one_add_div_div _ _ _ _ _ (Real.rpow_pos_of_pos hu γ).ne'

theorem wall_card_le {X : ℕ} (hX : 3 ≤ X) {γ ξ K : ℝ} (hγ : 0 < γ) (hK : 1 ≤ K) :
    ((wall X γ ξ K).card : ℝ) ≤
      (4 : ℝ) ^ γ * x X ^ γ + (4 : ℝ) ^ γ * (2 * K * (16 : ℝ) ^ γ) * x X ^ (1 - ξ) := by
  have hx : 0 < x X := zero_lt_one.trans (SieveRangePieces.one_lt_x hX)
  let a := (x X / 16) ^ γ
  let b := (4 * x X) ^ γ
  let w := K * x X ^ (1 - ξ)
  let D := wallDivisors a b
  let V := fun d => wallMultiples X d γ w
  have ha : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hb : 0 ≤ b := Real.rpow_nonneg (by positivity) _
  have hw : 0 ≤ w := mul_nonneg (zero_le_one.trans hK) (Real.rpow_nonneg hx.le _)
  have hsub : wall X γ ξ K ⊆ D.biUnion V := wall_subset_biUnion hx hγ
  have hV (d : ℕ) (hd : d ∈ D) : ((V d).card : ℝ) ≤ 1 + 2 * w / a :=
    card_wallMultiples_le ha hw hd
  calc
    _ ≤ ∑ d ∈ D, ((V d).card : ℝ) := cast_card_le_sum_of_subset_biUnion hsub
    _ ≤ ∑ _d ∈ D, (1 + 2 * w / a) := sum_le_sum hV
    _ = (D.card : ℝ) * (1 + 2 * w / a) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ b * (1 + 2 * w / a) :=
      mul_le_mul_of_nonneg_right (card_wallDivisors_le a hb) (by positivity)
    _ = _ := wall_bound_expansion hx γ ξ K

end DS5Pieces

private theorem weighted_add_le {A B u v : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : A * v + B * u ≤ (A + B) * (u + v) := by
  rw [add_comm u v, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) hv)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) hu)

theorem ds5_wall_count : DS5Plan.wallCount := by
  intro γ ξ K hγ _ _ hK
  let A := (4 : ℝ) ^ γ
  let B := A * (2 * K * (16 : ℝ) ^ γ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by
    dsimp [B]
    have : 0 < K := zero_lt_one.trans_le hK
    positivity
  refine ⟨A + B, add_pos hA hB, 3, le_rfl, fun X hX => ?_⟩
  change ((DS5Pieces.wall X γ ξ K).card : ℝ) ≤
    (A + B) * (x X ^ (1 - ξ) + x X ^ γ)
  refine (DS5Pieces.wall_card_le hX hγ hK).trans ?_
  have hx : 0 < x X := zero_lt_one.trans (SieveRangePieces.one_lt_x hX)
  exact weighted_add_le hA.le hB.le (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hx.le _)

end
end Goldbach
