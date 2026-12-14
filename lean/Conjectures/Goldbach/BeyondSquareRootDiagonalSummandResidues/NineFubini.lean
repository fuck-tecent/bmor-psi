import Mathlib

/-!
Iterated expectation uncurrying over nine-dimensional integer boxes `Fintype.piFinset I`,
without any nonemptiness assumption on the coordinate finsets.
-/

namespace GBDiag

open Finset
open scoped BigOperators

private theorem expect_piFinset_zero (I : Fin 0 → Finset ℤ) (F : (Fin 0 → ℤ) → ℝ) :
    (𝔼 z ∈ Fintype.piFinset I, F z) = F ![] := by
  have h : Fintype.piFinset I = ({![]} : Finset (Fin 0 → ℤ)) := by
    ext z
    exact ⟨fun _ => mem_singleton.mpr (Subsingleton.elim z ![]),
      fun _ => Fintype.mem_piFinset.mpr fun i => Fin.elim0 i⟩
  rw [h, expect_singleton]

private theorem expect_piFinset_succ {n : ℕ} (I : Fin (n + 1) → Finset ℤ)
    (F : (Fin (n + 1) → ℤ) → ℝ) :
    (𝔼 z ∈ Fintype.piFinset I, F z) =
      𝔼 x ∈ I 0, 𝔼 y ∈ Fintype.piFinset (Fin.tail I), F (Fin.cons x y) := by
  refine (expect_equiv (Fin.consEquiv fun _ : Fin (n + 1) => ℤ) (fun p => ?_)
    (fun _ _ => rfl)).symm.trans (expect_product' (I 0) (Fintype.piFinset (Fin.tail I))
      (fun x y => F (Fin.cons x y)))
  rw [mem_product, Fin.consEquiv_apply, Fin.mem_piFinset_iff_zero_tail,
    Fin.cons_zero, Fin.tail_cons]

theorem nineFubini (I : Fin 9 → Finset ℤ) (F : (Fin 9 → ℤ) → ℝ) :
    (𝔼 z ∈ Fintype.piFinset I, F z) =
      𝔼 n₁ ∈ I 0, 𝔼 n₁' ∈ I 1, 𝔼 n₂ ∈ I 2, 𝔼 n₂' ∈ I 3,
      𝔼 n₃ ∈ I 4, 𝔼 n₃' ∈ I 5, 𝔼 x ∈ I 6, 𝔼 t ∈ I 7, 𝔼 t' ∈ I 8,
        F ![n₁,n₁',n₂,n₂',n₃,n₃',x,t,t'] := by
  simp_rw [expect_piFinset_succ, expect_piFinset_zero]
  rfl

end GBDiag
