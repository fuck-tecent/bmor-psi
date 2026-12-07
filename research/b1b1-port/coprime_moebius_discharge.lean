import Mathlib
import Main
import GRH
import TernaryGoldbach.Prelim.LiouvilleBound
import RSBounds.Moebius003.Complete

/-!
# Discharge of `CoprimeMoebiusLogBound` from the proven GRH, via the Ramaré certificate.

Chain: `Main` (proven GRH) → `finiteRH_rs75` (FiniteRH 1894438.5122)
→ `ramareMoebius_of_finiteRH` (Ramaré bound, MoebiusCert kernel-checked tables)
→ `Fact RamareMoebius` → `abs_sum_moebius_div_coprime_le_log` (exactly the target).

This is a *local* Lean proof: the Ramaré chain is not in the platform trusted snapshot,
so it is not yet importable in a proof PR. It establishes the mathematics in Lean.
-/

open Real Finset ArithmeticFunction

namespace CoprimeMoebiusDischarge

/-- The target, stated exactly as the dossier's `CoprimeMoebiusLogBound`. -/
theorem coprimeMoebiusLogBound :
    ∀ {x : ℝ} {q : ℕ} (_hq : 1 ≤ q) (_hqx : (q : ℝ) < x),
      |∑ n ∈ Icc 1 ⌊x⌋₊, (if Nat.Coprime n q then (μ n : ℝ) / n else 0)| ≤
        2.8 * (q / Nat.totient q) / Real.log (x / q) := by
  -- Finite RH at the certificate height, from the unconditional GRH of `Main`.
  have hRH : TernaryGoldbach.RSBounds.Goals.FiniteRH 1894438.5122 :=
    TernaryGoldbach.finiteRH_rs75
  -- Ramaré's bound, from finite RH + the kernel-checked MoebiusCert tables.
  have hRam : TernaryGoldbach.RSBounds.Moebius003.RamareMoebius :=
    TernaryGoldbach.RSBounds.Moebius003.ramareMoebius_of_finiteRH hRH
  -- `Moebius003.RamareMoebius` is verbatim `TernaryGoldbach.RamareMoebius`.
  letI : Fact TernaryGoldbach.RamareMoebius := ⟨by
    simpa [TernaryGoldbach.RamareMoebius,
      TernaryGoldbach.RSBounds.Moebius003.RamareMoebius] using hRam⟩
  intro x q hq hqx
  exact TernaryGoldbach.Prelim.abs_sum_moebius_div_coprime_le_log hq hqx

end CoprimeMoebiusDischarge
