import Conjectures.Erdos.SmoothTriplesOverlapOrdinaryBound.Basic
import Conjectures.Erdos.SmoothTriplesOverlapPenalty

namespace Ordinary
open Finset

theorem finite_est (X : ℝ) (hx : 4 ≤ X)
    (hb : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ X →
      |Z X n| ≤ 1/2 ∧ 0 ≤ gap X n ∧ 1/2 - 2 * gap X n ≤ Z X n) :
    (4:ℝ)/7 * |∑ n ∈ Finset.Icc 2 (N X - 1), triple X n| ≤
      (∑ n ∈ Finset.Icc 2 (N X - 1), pair X n) -
      (∑ n ∈ Finset.Icc 2 (N X - 1), pen X n) + 1/14 := by
  have hf : 4 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hx)
  let z := fun i : ℕ => Z X (min (i+1) ⌊X⌋₊)
  let x := fun i : ℕ => gap X (min (i+1) ⌊X⌋₊)
  have hall (i : ℕ) : |z i| ≤ 1/2 ∧ 0 ≤ x i ∧ 1/2 - 2*x i ≤ z i :=
    hb _ (by omega) ((Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by linarith)))
  have h := Conjectures.Erdos.SmoothTriplesOverlapPenalty (N X - 2) z x
    (fun i => (hall i).1) (fun i => (hall i).2.1) (fun i => (hall i).2.2)
  dsimp only at h
  have he : Icc 2 (N X - 1) = (range (N X - 2)).image (fun i => i + 2) := by
    ext n
    simp only [mem_Icc, mem_image, mem_range]
    constructor
    · intro h
      exact ⟨n-2, by omega, by omega⟩
    · rintro ⟨i,hi,rfl⟩
      omega
  have hi : Set.InjOn (fun i : ℕ => i+2) ↑(range (N X-2)) :=
    fun _ _ _ _ e => Nat.add_right_cancel e
  have hz (i : ℕ) (hi : i ∈ range (N X - 2)) :
      min (i+1) ⌊X⌋₊ = i+1 ∧ min (i+2) ⌊X⌋₊ = i+2 ∧
      min (i+3) ⌊X⌋₊ = i+3 ∧ min (i+4) ⌊X⌋₊ = i+4 := by
    rw [mem_range, N] at hi
    omega
  rw [he, sum_image hi, sum_image hi, sum_image hi, ← sum_sub_distrib]
  have hl : (∑ i ∈ range (N X - 2), triple X (i+2)) =
      ∑ i ∈ range (N X - 2), z i * (z (i+1) * z (i+2)) := by
    refine sum_congr rfl fun i hmem => ?_
    obtain ⟨h1,h2,h3,_⟩ := hz i hmem
    unfold triple z
    rw [h1, show i+1+1 = i+2 by rfl, h2, show i+2+1 = i+3 by rfl, h3,
      show i+2-1 = i+1 by omega, mul_assoc]
  rw [hl]
  refine h.trans (add_le_add_left (le_of_eq ?_) _)
  refine sum_congr rfl fun i hmem => ?_
  obtain ⟨h1,h2,h3,h4⟩ := hz i hmem
  unfold pair pen z x
  rw [h1, show i+1+1 = i+2 by rfl, h2, show i+2+1 = i+3 by rfl, h3,
    show i+3+1 = i+4 by rfl, h4, show i+2-1 = i+1 by omega]

end Ordinary
