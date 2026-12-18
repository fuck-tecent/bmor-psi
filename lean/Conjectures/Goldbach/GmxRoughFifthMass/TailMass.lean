import Conjectures.Goldbach.GmxRoughFifthMass.TailDiagonal
import Conjectures.Goldbach.GmxRoughFifthMass.TailOffDiagonal
import Conjectures.Goldbach.GmxRoughFifthMass.SieveVectors

/-!
The large logarithm range of the weighted sieve. Use the same truncated
set for both charges. Its reciprocal sum is large by the distribution
bound, and each term of the row obeys the logarithmic cost bound.
-/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.TailMass
open Real Finset Products Atoms Tail Sieve

/-- The normalized reciprocal row at a single sieve prime. -/
theorem row_vector {L : ℝ} {q : ℕ} (hl : 0 ≤ L) (h3 : 3 ≤ q) (hp : q.Prime)
    (ht : t q ≤ A L) :
    ∃ u : Finset ℕ → ℝ, (∀ s ∈ truncated q (rowCut L q), 0 ≤ u s) ∧
      (∑ s ∈ truncated q (rowCut L q), u s) = 1 ∧
      vectorCost L q (truncated q (rowCut L q)) u ≤ diagonal L q + offRow L q := by
  refine vector_of_reciprocals L h3 (truncated_subset q (rowCut L q))
    (denominator_pos ht) (denominator_le L q) (M := exp (rowCut L q)) ?_
    (logBudget_nonneg hl) ?_
  · intro s hs
    obtain ⟨hs,hk⟩ := mem_truncated.mp hs
    exact (Real.log_le_iff_le_exp (Rows.c_pos hs)).mp hk
  · intro s hs
    obtain ⟨hs,hk⟩ := mem_truncated.mp hs
    exact log_row_le hl h3 hp hs hk

/-- The asymptotic input to the mass transfer, including log n = 800. -/
theorem asymptotic : Asymptotic := by
  intro n hn he hl
  have hn0 : 0 < n := by omega
  refine le_trans ?_ (ratio_of_vectors hn he
    (fun q => diagonal (log n) q + offRow (log n) q) ?_)
  · rw [sum_add_distrib, Tail.residual]
    linarith only [retained_main hn0 hl, off_sum hn0 hl]
  · intro q hq
    obtain ⟨h3,hp,_⟩ := Products.mem_moduli.mp hq
    obtain ⟨ht,hend,ha⟩ := tail_cells hn0 hl hq
    obtain ⟨u,hu,hu1,hcost⟩ := row_vector (Real.log_natCast_nonneg n) h3 hp
      (ht.le.trans (hend.trans ha))
    exact ⟨_, u, truncated_subset _ _, hu, hu1, hcost⟩

end Conjectures.Goldbach.GmxRoughFifthMass.TailMass
