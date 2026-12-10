import Mathlib
import Conjectures.Goldbach.R32B2gPliegoForm.Dens

/-!
Small glue lemmas for the finite-horizon step: an event of probability `< 1` fails for some
outcome, and a positive triple count gives a representation.
-/

namespace PliegoGood

open Finset PliegoProb PliegoTriples

theorem exists_not_of_prob_lt_one {U : Finset ℕ} {p : ℕ → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    (E : Finset ℕ → Prop) (h : prob U p E < 1) : ∃ S, S ⊆ U ∧ ¬ E S := by
  classical
  by_contra hcon
  push Not at hcon
  have htot : ∑ S ∈ U.powerset, wt U p S = 1 := by
    have := sum_wt_superset (U := U) (p := p) ∅ (Finset.empty_subset _)
    simpa using this
  have : prob U p E = 1 := by
    unfold prob
    rw [← htot]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    rw [Finset.filter_true_of_mem]
    intro S hS
    exact hcon S (Finset.mem_powerset.mp hS)
  linarith

theorem rep_of_cnt_pos {u v n : ℕ} {B : Finset ℕ} (h : 0 < cnt (tri u v n) B) :
    ∃ a₁ a₂ a₃ : ℕ, a₁ ∈ B ∧ a₂ ∈ B ∧ a₃ ∈ B ∧ n = a₁ + a₂ + a₃ ∧ a₃ ≤ v := by
  classical
  have h' := lt_of_lt_of_le h (PliegoDens.cnt_tri_le u v n B)
  have hne : ((par u v n).filter (fun q => tset n q ⊆ B)).Nonempty := by
    rw [← Finset.card_pos]; exact_mod_cast h'
  obtain ⟨q, hq⟩ := hne
  rw [Finset.mem_filter] at hq
  have hq' := (mem_par).mp hq.1
  unfold tset at hq
  refine ⟨q.2, n - q.1 - q.2, q.1, hq.2 (by simp), hq.2 (by simp), hq.2 (by simp), by omega,
    hq'.1.2⟩

end PliegoGood
