import Mathlib.Algebra.Quaternion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

theorem Conjectures.Goldbach.AgfQuatIndefiniteSplitNormSurjectiveAndZeroDivisors : (by
  classical
  exact
    let nmSplit : QuaternionAlgebra ℤ 1 0 (-1) → ℤ :=
      fun q => q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2
    (∀ p q : QuaternionAlgebra ℤ 1 0 (-1), nmSplit (p * q) = nmSplit p * nmSplit q) ∧
    ((⟨1, 1, 0, 0⟩ : QuaternionAlgebra ℤ 1 0 (-1)) ≠ 0 ∧
      (⟨1, -1, 0, 0⟩ : QuaternionAlgebra ℤ 1 0 (-1)) ≠ 0 ∧
      (⟨1, 1, 0, 0⟩ : QuaternionAlgebra ℤ 1 0 (-1)) * ⟨1, -1, 0, 0⟩ = 0) ∧
    (∀ n : ℤ, ∃ q : QuaternionAlgebra ℤ 1 0 (-1), nmSplit q = n)) := by
  intro nmSplit
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨a,b,c,d⟩ ⟨e,f,g,h⟩
    norm_num [nmSplit, QuaternionAlgebra.mk_mul_mk]
    ring
  · intro h
    have h0 : (1 : ℤ) = 0 := congrArg QuaternionAlgebra.re h
    omega
  · intro h
    have h0 : (1 : ℤ) = 0 := congrArg QuaternionAlgebra.re h
    omega
  · ext <;> norm_num [QuaternionAlgebra.mk_mul_mk]
  · intro n
    let k := n / 2
    have hn : n = 2*k + n % 2 := by dsimp [k]; omega
    by_cases he : n % 2 = 0
    · refine ⟨⟨k+1,k,0,1⟩, ?_⟩
      dsimp [nmSplit]
      rw [hn, he]
      ring
    · have ho : n % 2 = 1 := by omega
      refine ⟨⟨k+1,k,0,0⟩, ?_⟩
      dsimp [nmSplit]
      rw [hn, ho]
      ring
