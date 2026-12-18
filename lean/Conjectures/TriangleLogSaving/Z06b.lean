import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Finset
open scoped BigOperators

theorem Conjectures.TriangleLogSaving.Z06b : (∀ (h cG : ℝ) (K : ℕ) (B : ℝ → ℝ),
  2 ≤ h → 0 ≤ cG →
  (∀ H : ℝ, 0 < H → 0 ≤ B H) →
  let Hk : ℤ → ℝ := fun k => h / (2 : ℝ) ^ (k + 2)
  let centralBand : ℝ :=
    (h / 2) * (cG / (h / 2) ^ 2) * ((h / 2) * B (h / 2))
  let shellBand : ℕ → ℝ := fun k =>
    if 1 ≤ Hk (k : ℤ) then
      (h / (8 * (4 : ℝ) ^ k)) * (cG / (Hk (k : ℤ)) ^ 2) * (Hk (k : ℤ) * B (Hk (k : ℤ)))
    else 0
  let Eh : ℝ :=
    ∑ k ∈ (Finset.Icc (-1 : ℤ) (K : ℤ)).filter (fun k : ℤ => 1 ≤ Hk k),
      (2 : ℝ) ^ (-k) * B (Hk k)
  centralBand + ∑ k ∈ Finset.range (K + 1), shellBand k = (cG / 2) * Eh) := by
  intro h cG K B hh _hcG _hB Hk centralBand shellBand Eh
  have hh_pos : 0 < h := by linarith
  -- Evaluate Hk (-1) = h / 2 ≥ 1
  have hHm1 : Hk (-1 : ℤ) = h / 2 := by
    dsimp only [Hk]
    norm_num
  have hHm1_ge1 : 1 ≤ Hk (-1 : ℤ) := by rw [hHm1]; linarith
  -- Rewrite Eh as term at (-1) plus sum over k ∈ range (K + 1)
  have hIcc_split : Finset.Icc (-1 : ℤ) (K : ℤ) =
      insert (-1 : ℤ) ((Finset.range (K + 1)).image (fun k : ℕ => (k : ℤ))) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hx : x = -1
      · exact Or.inl hx
      · right
        have hx0 : 0 ≤ x := by omega
        refine ⟨x.toNat, ?_, Int.toNat_of_nonneg hx0⟩
        omega
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · omega
      · omega
  have hnot_m1 : (-1 : ℤ) ∉ (Finset.range (K + 1)).image (fun k : ℕ => (k : ℤ)) := by
    simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro k _ hk; omega
  have hEh_eq : Eh = (2 : ℝ) * B (h / 2) +
      ∑ k ∈ Finset.range (K + 1),
        if 1 ≤ Hk (k : ℤ) then (2 : ℝ) ^ (-(k : ℤ)) * B (Hk (k : ℤ)) else 0 := by
    dsimp only [Eh]
    rw [Finset.sum_filter, hIcc_split, Finset.sum_insert hnot_m1]
    simp only [hHm1, show (1 : ℝ) ≤ h / 2 by linarith, ↓reduceIte, neg_neg, zpow_one]
    congr 1
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact Int.ofNat.inj hab
  rw [hEh_eq, mul_add, Finset.mul_sum]
  have hcentral : centralBand = (cG / 2) * ((2 : ℝ) * B (h / 2)) := by
    dsimp only [centralBand]
    field_simp [hh_pos.ne']
  rw [hcentral]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [shellBand]
  split_ifs with hk
  · have hHk_pos : 0 < Hk (k : ℤ) := by linarith
    have hHk_eq : Hk (k : ℤ) = h / ((2 : ℝ) ^ (k + 2)) := by
      dsimp only [Hk]
      rw [show ((k : ℤ) + 2 : ℤ) = ((k + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    have h4k : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
    have h2neg : (2 : ℝ) ^ (-(k : ℤ)) = 1 / (2 : ℝ) ^ k := by
      rw [zpow_neg, zpow_natCast, one_div]
    rw [h2neg, hHk_eq, h4k, show (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k by ring]
    field_simp [hh_pos.ne', h2k_ne]
    ring
  · rw [mul_zero]
