import Conjectures.Goldbach.KcTargetThm12Existence.V26MinorContrP3

open scoped BigOperators

namespace KcThm26.CM.MomentParams

noncomputable section

open ChowlaRUON ChowlaRMC Classical

variable (P : MomentParams)

local instance (q : P.primes) : Fact q.val.Prime := P.primeFact q

def bothReturning (G : P.states → Prop) (x y : P.Space) : Prop :=
  (G x.1 ∧ G y.1) ∧ P.rowFlag Finset.Nonempty x y ∧ P.rowFlag Finset.Nonempty y x

def rawBothReturning (G : P.states → Prop) (m : ℕ) (x y : P.Space) : ℂ :=
  if P.bothReturning G x y then P.kernelMatrix (rawKernel P.ψ P.Y) m x y else 0

/-- A nonempty return set in both directions gives the small raw row bound on
both sides of Schur's inequality. -/
theorem rawBothReturning_bound (G : P.states → Prop) (m : ℕ) (hH : 4 ≤ P.H)
    (sc : ScaleConditions P.lam P.H P.k P.Jp P.M P.N₀ P.Y P.D P.s P.t P.r)
    (hη : ∀ t, 0 ≤ P.η t ∧ P.η t ≤ 1) (hψ : ∀ t, 0 ≤ P.ψ t ∧ P.ψ t ≤ 1)
    (hψsymm : ∀ t, P.ψ (-t) = P.ψ t) (hYH : 4 * P.Y ≤ P.H)
    (h40 : 40 ≤ P.firstScale) (hv : ∀ j ∈ P.Jp, (1 : ℝ) / 30 ≤ Vj P.lam P.H j) :
    weightedBound P.weight (P.rawBothReturning G m) ((180 : ℝ) ^ P.k * P.rawSaving m) := by
  have hS : 0 ≤ P.rawSaving m := by unfold rawSaving; positivity
  let C : ℝ := (180 : ℝ) ^ P.k * P.rawSaving m
  have hC : 0 ≤ C := by unfold C; positivity
  have hrow (x : P.Space) :
      ∑ y, (if P.bothReturning G x y then ‖P.kernelMatrix (rawKernel P.ψ P.Y) m x y‖ else 0) ≤ C := by
    refine (Finset.sum_le_sum (fun y _ => ?_)).trans
      (P.raw_rows m x hH sc hη hψ hYH h40 hv Finset.Nonempty _ hS
        (fun h => (Finset.not_nonempty_empty h).elim) le_rfl)
    by_cases h : P.bothReturning G x y
    · simp only [h, h.2.1, ite_true, le_refl]
    · simp only [h, ite_false]
      split <;> positivity
  have hcol (y : P.Space) :
      ∑ x, (if P.bothReturning G x y then ‖P.kernelMatrix (rawKernel P.ψ P.Y) m y x‖ else 0) ≤ C := by
    refine (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)).trans (hrow y)
    have he : P.bothReturning G x y ↔ P.bothReturning G y x :=
      ⟨fun h => ⟨⟨h.1.2, h.1.1⟩, h.2.2, h.2.1⟩, fun h => ⟨⟨h.1.2, h.1.1⟩, h.2.2, h.2.1⟩⟩
    exact ite_congr (propext he) (fun _ => rfl) (fun _ => rfl)
  have hb := symmetric_schur P.weight_nonneg (P.kernelMatrix (rawKernel P.ψ P.Y) m)
    (P.kernel_balance (raw_symmetry hψsymm P.Y) m) (P.bothReturning G) hC hC hrow hcol
  rw [Real.mul_self_sqrt hC] at hb
  exact hb

end

end KcThm26.CM.MomentParams
