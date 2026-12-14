import Mathlib

namespace TFace
open Submodule.IsPrincipal

theorem unitBez (s : Fin 10 → ℤ)
    (hs : ∀ i, 0 < (s i).natAbs ∧ (s i).natAbs ≤ 60) :
    ∃ R z : Fin 10 → ℤ, (∀ i, 0 < (R i).natAbs ∧ (R i).natAbs ≤ 60) ∧
      (∑ i, z i * R i) = 1 ∧ (∀ i j, s i * R j = s j * R i) := by
  let J : Ideal ℤ := Ideal.span (Set.range s)
  let g := generator J
  have hg (i) : g ∣ s i :=
    (mem_iff_generator_dvd J).mp (Ideal.subset_span (Set.mem_range_self i))
  choose R hR using hg
  have hn : g ≠ 0 := by
    intro e
    have := (hs 0).1
    rw [hR, e, zero_mul] at this
    contradiction
  have hm : g ∈ Submodule.span ℤ (Set.range s) := generator_mem J
  obtain ⟨z,hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hm
  refine ⟨R,z,?_,?_,?_⟩
  · intro i
    have hp := hs i
    rw [hR, Int.natAbs_mul] at hp
    exact ⟨Nat.pos_of_mul_pos_left hp.1, (Nat.le_mul_of_pos_left _
      (Int.natAbs_pos.mpr hn)).trans hp.2⟩
  · apply mul_left_cancel₀ hn
    rw [Finset.mul_sum, mul_one]
    refine Eq.trans (Finset.sum_congr rfl ?_) hz
    intro i _
    rw [hR i, smul_eq_mul]
    ring
  · intro i j
    rw [hR i, hR j]
    ring

end TFace
