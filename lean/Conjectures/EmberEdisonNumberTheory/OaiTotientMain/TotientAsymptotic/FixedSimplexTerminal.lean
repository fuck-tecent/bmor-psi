import Conjectures.EmberEdisonNumberTheory.OaiTotientMain.TotientAsymptotic.FordTruncatedRows
import Conjectures.EmberEdisonNumberTheory.OaiTotientMain.TotientAsymptotic.TerminalPrimeGap

/-
SPDX-License-Identifier: Apache-2.0
Adapted from openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
https://github.com/openai/math
Source OAI.NumberTheory.TotientAsymptotic.FixedSimplexTerminal

-/

namespace OAI

noncomputable section
namespace TotientAsymptotic

lemma fixed_simplex_terminal_data {x : ℝ} {H n : ℕ}
    (hs : fordSimplexCondition x H n) (hL : 3 ≤ m x-H) :
    ∃ j : ℕ, (j=m x-H ∨ j=m x-H-1) ∧
      j ≤ n.primeFactorsList.length ∧
      fordPrime n j < fordPrime n (j-1) ∧
      2 < fordPrimeCoordinate n j ∧
      ∀ i < j,fordRowSum j (fordPrimeCoordinate n) i ≤
        xi x i*(if i=0 then B x else fordPrimeCoordinate n i) := by
  have hrows := ford_simplex_truncated_rows hs
  have hrow : fordRowSum (m x-H) (fordPrimeCoordinate n) (m x-H-2) ≤
      xi x (m x-H-2)*fordPrimeCoordinate n (m x-H-2) := by
    simpa only [ite_eq_right (show m x-H-2≠0 by omega)] using
      hrows (m x-H-2) (by omega)
  obtain ⟨j,hlo,hhi,hgap,he⟩ := terminal_strict_prime_gap hL
    (by linarith only [hs.1]) hrow
  have hj : j=m x-H ∨ j=m x-H-1 := by omega
  have hlarge : 2 < fordPrimeCoordinate n j := by rw [he]; exact hs.1
  have hlen : j < n.primeFactorsList.length := by
    apply fordPrime_index_of_doubleLog_pos
    rw [←fordPrimeCoordinate_eq_raw_of_pos (by linarith only [hlarge])]
    linarith only [hlarge]
  refine ⟨j,hj,hlen.le,hgap,hlarge,?_⟩
  intro i hi
  exact (fordRowSum_truncate hhi _ (fun _=>le_max_left _ _)).trans (hrows i (by omega))

end TotientAsymptotic

end

end OAI
