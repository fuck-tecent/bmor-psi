import Mathlib

namespace GBDiag
open Finset
open scoped BigOperators

private theorem sum_shift_eq {T : ℕ} {a : ℤ} (ha0 : 0 ≤ a) (haT : a ≤ (T : ℤ))
    (h : ℤ → ℝ) (hh : ∀ u ∉ Icc (T : ℤ) (3 * (T : ℤ)), h u = 0) :
    ∑ t ∈ Icc (0 : ℤ) (3 * (T : ℤ)), h (t + a) =
      ∑ u ∈ Icc (T : ℤ) (3 * (T : ℤ)), h u := by
  let J : Finset ℤ := Icc (T : ℤ) (3 * (T : ℤ))
  let K : Finset ℤ := Icc (0 : ℤ) (3 * (T : ℤ))
  let e : ℤ ≃ ℤ := Equiv.addRight (-a)
  have hsub : J.map e.toEmbedding ⊆ K := by
    intro t ht
    rcases mem_map.mp ht with ⟨u, hu, rfl⟩
    rw [mem_Icc] at hu ⊢
    change 0 ≤ u + -a ∧ u + -a ≤ 3 * (T : ℤ)
    omega
  have hzero : ∀ t ∈ K, t ∉ J.map e.toEmbedding → h (t + a) = 0 := by
    intro t _ hnot
    apply hh
    intro hmem
    apply hnot
    exact mem_map.mpr ⟨t + a, hmem, by change t + a + -a = t; abel⟩
  rw [← sum_subset hsub hzero, sum_map]
  refine sum_congr rfl fun u _ => ?_
  change h (u + -a + a) = h u
  rw [neg_add_cancel_right]

theorem shift_vdc {T : ℕ} (S : Finset ℤ) (hS : S.Nonempty) (z : ℤ → ℤ)
    (hz : ∀ i ∈ S, 0 ≤ z i ∧ z i ≤ (T : ℤ))
    (f : ℤ → ℝ) (hf : ∀ t ∉ Icc (T : ℤ) (3 * (T : ℤ)), f t = 0) :
    (𝔼 t ∈ Icc (T : ℤ) (3 * (T : ℤ)), f t)^2 ≤
      2 * (𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 t ∈ Icc (T : ℤ) (3 * (T : ℤ)),
        f t * f (t + (z j - z i))) := by
  let J : Finset ℤ := Icc (T : ℤ) (3 * (T : ℤ))
  let K : Finset ℤ := Icc (0 : ℤ) (3 * (T : ℤ))
  let g : ℤ → ℝ := fun t => 𝔼 i ∈ S, f (t + z i)
  have hJcard : J.card = 2 * T + 1 := by
    change (Icc (T : ℤ) (3 * (T : ℤ))).card = 2 * T + 1
    rw [Int.card_Icc]
    omega
  have hKcard : K.card = 3 * T + 1 := by
    change (Icc (0 : ℤ) (3 * (T : ℤ))).card = 3 * T + 1
    rw [Int.card_Icc]
    omega
  have hJne : (J.card : ℝ) ≠ 0 := by
    rw [hJcard]
    positivity
  have hKJ : (K.card : ℝ) ≤ 2 * (J.card : ℝ) := by
    rw [hKcard, hJcard]
    push_cast
    linarith
  have hsum_eq : ∑ u ∈ J, f u = ∑ t ∈ K, g t := by
    calc
      ∑ u ∈ J, f u = 𝔼 i ∈ S, ∑ u ∈ J, f u := (expect_const hS _).symm
      _ = 𝔼 i ∈ S, ∑ t ∈ K, f (t + z i) :=
        expect_congr rfl fun i hi => (sum_shift_eq (hz i hi).1 (hz i hi).2 f hf).symm
      _ = ∑ t ∈ K, g t := expect_sum_comm S K (fun i t => f (t + z i))
  have hcs : (∑ t ∈ K, g t) ^ 2 ≤ (K.card : ℝ) * ∑ t ∈ K, (g t) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := K) (f := g)
  have hexpand :
      ∑ t ∈ K, (g t) ^ 2 =
        𝔼 i ∈ S, 𝔼 j ∈ S, ∑ t ∈ J, f t * f (t + (z j - z i)) := by
    have hsq : ∀ t, (g t) ^ 2 = 𝔼 i ∈ S, 𝔼 j ∈ S, f (t + z i) * f (t + z j) := by
      intro t
      rw [sq, expect_mul_expect]
    simp_rw [hsq]
    rw [← expect_sum_comm]
    refine expect_congr rfl fun i hi => ?_
    rw [← expect_sum_comm]
    refine expect_congr rfl fun j _ => ?_
    have hsupp : ∀ u ∉ J, f u * f (u + (z j - z i)) = 0 := by
      intro u hu
      rw [hf u hu, zero_mul]
    have hshift := sum_shift_eq (hz i hi).1 (hz i hi).2
      (fun u => f u * f (u + (z j - z i))) hsupp
    have harg : ∀ t : ℤ, t + z i + (z j - z i) = t + z j := fun t => by abel
    simpa only [harg] using hshift
  have hstep :
      (∑ u ∈ J, f u) ^ 2 ≤
        2 * (J.card : ℝ) * (𝔼 i ∈ S, 𝔼 j ∈ S, ∑ t ∈ J, f t * f (t + (z j - z i))) := by
    rw [← hexpand, hsum_eq]
    exact hcs.trans (mul_le_mul_of_nonneg_right hKJ (sum_nonneg fun _ _ => sq_nonneg _))
  change (𝔼 t ∈ J, f t) ^ 2 ≤ 2 * (𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 t ∈ J, f t * f (t + (z j - z i)))
  simp_rw [expect_eq_sum_div_card (s := J)]
  simp_rw [← expect_div]
  rw [div_pow]
  have hrhs :
      2 * ((𝔼 i ∈ S, 𝔼 j ∈ S, ∑ t ∈ J, f t * f (t + (z j - z i))) / (J.card : ℝ)) =
        (2 * (J.card : ℝ) * (𝔼 i ∈ S, 𝔼 j ∈ S, ∑ t ∈ J, f t * f (t + (z j - z i)))) /
          (J.card : ℝ) ^ 2 := by
    field_simp [hJne]
  rw [hrhs]
  exact div_le_div_of_nonneg_right hstep (sq_nonneg _)

end GBDiag
