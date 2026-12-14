import Mathlib

namespace TFace
open Submodule.IsPrincipal

theorem primitiveLine (a b N : ℕ) (p q m : ℤ)
    (hp : 0 < p.natAbs ∧ p.natAbs ≤ 29)
    (hq : 0 < q.natAbs ∧ q.natAbs ≤ 29)
    (he : p * (a:ℤ) + q * (b:ℤ) = m * (N:ℤ)) :
    ∃ p' q' m' U V J : ℤ, (0 < p'.natAbs ∧ p'.natAbs ≤ 29) ∧
      (0 < q'.natAbs ∧ q'.natAbs ≤ 29) ∧ p' * (a:ℤ) + q' * (b:ℤ) = m' * (N:ℤ) ∧
      p'*U + q'*V + m'*J = 1 := by
  let s : Fin 3 → ℤ := ![p,q,m]
  let I : Ideal ℤ := Ideal.span (Set.range s)
  let g := generator I
  have hg (i) : g ∣ s i :=
    (mem_iff_generator_dvd I).mp (Ideal.subset_span (Set.mem_range_self i))
  choose R hR using hg
  have ep : p = g * R 0 := hR 0
  have eq : q = g * R 1 := hR 1
  have em : m = g * R 2 := hR 2
  have hn : g ≠ 0 := by
    intro e
    rw [ep, e, zero_mul] at hp
    exact (lt_irrefl 0 hp.1)
  have hm : g ∈ Submodule.span ℤ (Set.range s) := generator_mem I
  obtain ⟨z,hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hm
  have bd (x : ℤ) (h : 0 < (g*x).natAbs ∧ (g*x).natAbs ≤ 29) :
      0 < x.natAbs ∧ x.natAbs ≤ 29 := by
    rw [Int.natAbs_mul] at h
    exact ⟨Nat.pos_of_mul_pos_left h.1, (Nat.le_mul_of_pos_left _
      (Int.natAbs_pos.mpr hn)).trans h.2⟩
  refine ⟨R 0,R 1,R 2,z 0,z 1,z 2,bd _ (ep ▸ hp),bd _ (eq ▸ hq),?_,?_⟩
  · apply mul_left_cancel₀ hn
    rw [ep, eq, em] at he
    rw [mul_add, ← mul_assoc, ← mul_assoc g (R 1), ← mul_assoc g (R 2)]
    exact he
  · apply mul_left_cancel₀ hn
    rw [mul_one]
    rw [Fin.sum_univ_three, hR 0, hR 1, hR 2, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hz
    linear_combination hz

end TFace
