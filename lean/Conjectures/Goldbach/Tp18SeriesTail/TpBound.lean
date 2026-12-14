import Mathlib

namespace TpT

theorem bound (G : ℕ → Bool → ℤ → ℚ)
    (hper : ∀ m : ℕ, 0 < m → ∀ j N, G m j N = G m j (N % (m:ℤ))) (B : ℕ) :
    ∃ L : ℝ, 0 < L ∧ ∀ m : ℕ, 0 < m → m ≤ B → ∀ j N, ‖(G m j N:ℂ)‖ ≤ L := by
  let f := fun m j (r : ℕ) => ‖(G m j r : ℂ)‖
  let S := ∑ m ∈ Finset.range (B+1), ∑ j, ∑ r ∈ Finset.range m, f m j r
  have hS : 0 ≤ S := by unfold S f; positivity
  refine ⟨S + 1, by linarith, ?_⟩
  intro m hm hB j N
  have hm' : (0:ℤ) < m := by exact_mod_cast hm
  have h₀ := Int.emod_nonneg N hm'.ne'
  have h₁ := Int.emod_lt_of_pos N hm'
  let r := (N % (m:ℤ)).toNat
  have hr : (r : ℤ) = N % (m:ℤ) := Int.toNat_of_nonneg h₀
  have hrm : r ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  rw [hper m hm j N, ← hr]
  calc
    f m j r ≤ ∑ t ∈ Finset.range m, f m j t :=
      Finset.single_le_sum (fun _ _ => norm_nonneg _) hrm
    _ ≤ ∑ k, ∑ t ∈ Finset.range m, f m k t :=
      Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ j)
    _ ≤ S := Finset.single_le_sum
      (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (show m < B+1 by omega))
    _ ≤ S + 1 := by linarith

end TpT
