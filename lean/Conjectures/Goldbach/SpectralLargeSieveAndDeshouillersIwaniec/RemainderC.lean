import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.RemainderB
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.KernelMellinK3

/-!
# The remainder R(s), part 4: Theorem C.1 without the (K3) hypothesis

(K3) is proved as `DISoft.kernelMellinK3`. The two kernels `DISoft.SR.Dker` (Remainder.lean)
and `DISoft.Dker` (KernelMellinK3.lean) are the same function; full names are used here.
-/

theorem DISoft.SR.Dker_eq_Dker : DISoft.SR.Dker = DISoft.Dker := rfl

/-- Theorem C.1 (bilinear_norms.md), unconditional apart from the large sieve. -/
theorem DISoft.SR.norm_Rem_le' (hLS : DISoft.LargeSieveStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ η t : ℝ) (M N : ℕ) (a b : ℕ → ℂ),
      0 < δ → δ ≤ 1 → 0 < η → η ≤ 1/4 → 1 ≤ M → 1 ≤ N →
      ‖DISoft.SR.Rem M N a b (1/2 + δ + t * Complex.I)‖ ≤
        C * η ^ (-2 : ℝ) * ((M * N : ℕ) : ℝ) ^ (1/2 + δ + η) *
          DISoft.SR.l2n M a * DISoft.SR.l2n N b :=
  DISoft.SR.norm_Rem_le hLS DISoft.kernelMellinK3

/-- The same with the large sieve in the form `LS1` of SoftDefs. -/
theorem DISoft.SR.norm_Rem_le_LS1' (hLS : DISoft.SR.LS1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (δ η t : ℝ) (M N : ℕ) (a b : ℕ → ℂ),
      0 < δ → δ ≤ 1 → 0 < η → η ≤ 1/4 → 1 ≤ M → 1 ≤ N →
      ‖DISoft.SR.Rem M N a b (1/2 + δ + t * Complex.I)‖ ≤
        C * η ^ (-2 : ℝ) * ((M * N : ℕ) : ℝ) ^ (1/2 + δ + η) *
          DISoft.SR.l2n M a * DISoft.SR.l2n N b :=
  DISoft.SR.norm_Rem_le hLS DISoft.kernelMellinK3
