import Mathlib

open Finset MeasureTheory Set

namespace KcSqrtLogArcs

noncomputable def arc (H G : ℝ) (q a : ℕ) : Set ℝ :=
  Icc (0 : ℝ) 1 ∩ Icc ((a : ℝ) / q - 4*G/(q*H)) ((a : ℝ) / q + 4*G/(q*H))

noncomputable def major (H G : ℝ) : Set ℝ :=
  ⋃ q ∈ Finset.Icc 1 ⌊4*G⌋₊, ⋃ a ∈ Finset.range (q+1), arc H G q a

theorem major_measurable (H G : ℝ) : MeasurableSet (major H G) := by
  apply MeasurableSet.biUnion (Finset.Icc _ _).countable_toSet
  intro q _
  apply MeasurableSet.biUnion (Finset.range (q+1)).countable_toSet
  intro a _
  exact measurableSet_Icc.inter measurableSet_Icc

theorem major_subset (H G : ℝ) : major H G ⊆ Icc 0 1 := by
  intro x hx
  simp only [major, mem_iUnion, exists_prop] at hx
  obtain ⟨q, _, a, _, ha⟩ := hx
  exact ha.1

theorem mem_major {H G x : ℝ} {a q : ℕ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hq : 1 ≤ q) (hqG : (q : ℝ) ≤ 4*G)
    (ha : a ≤ q) (hclose : |x - (a : ℝ)/q| ≤ 4*G/(q*H)) :
    x ∈ major H G := by
  simp only [major, mem_iUnion, exists_prop]
  refine ⟨q, Finset.mem_Icc.mpr ⟨hq, Nat.le_floor hqG⟩, a,
    mem_range.mpr (by omega), hx, ?_⟩
  obtain ⟨hl, hu⟩ := abs_le.mp hclose
  exact ⟨by linarith, by linarith⟩

theorem volume_major {H G : ℝ} (hH : 0 < H) (hG : 0 ≤ G) :
    volume.real (major H G) ≤ 64*G^2/H := by
  have row (q : ℕ) (hq : q ∈ Finset.Icc 1 ⌊4*G⌋₊) :
      volume.real (⋃ a ∈ Finset.range (q+1), arc H G q a) ≤ 16*G/H := by
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (Finset.mem_Icc.mp hq).1
    have hqp : (0 : ℝ) < q := by linarith
    have hrad : 0 ≤ 4*G/(q*H) := by positivity
    have hlen (a : ℕ) : volume.real (arc H G q a) ≤ 8*G/(q*H) := by
      refine (measureReal_mono Set.inter_subset_right (measure_Icc_lt_top.ne)).trans ?_
      rw [Real.volume_real_Icc_of_le (by linarith : (a : ℝ)/q - 4*G/(q*H) ≤ a/q + 4*G/(q*H))]
      ring_nf
      rfl
    calc
      _ ≤ ∑ a ∈ Finset.range (q+1), volume.real (arc H G q a) := measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _a ∈ Finset.range (q+1), 8*G/(q*H) := sum_le_sum fun a _ => hlen a
      _ = ((q : ℝ)+1)*(8*G/(q*H)) := by simp
      _ ≤ (2*(q : ℝ))*(8*G/(q*H)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 16*G/H := by field_simp; ring
  calc
    _ ≤ ∑ q ∈ Finset.Icc 1 ⌊4*G⌋₊, volume.real (⋃ a ∈ Finset.range (q+1), arc H G q a) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _q ∈ Finset.Icc 1 ⌊4*G⌋₊, 16*G/H := sum_le_sum row
    _ = (⌊4*G⌋₊ : ℝ)*(16*G/H) := by simp
    _ ≤ (4*G)*(16*G/H) := mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
    _ = _ := by ring

end KcSqrtLogArcs
