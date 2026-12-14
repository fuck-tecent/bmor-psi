import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxUpperDefs
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxSortFrame

/- BrickAuxSortLabels -/
section

/-!
Adapted from Goldbach-Proofs contributors, WeakChenLi2026S2SieveLower.CutLabels,
and logtrusoul's Rosser construction in Dyadic2kLitRiNarrowStripSieve
(Apache-2.0). The upper sieve here tests each odd initial segment.
-/

open Finset Dyadic2k.RI
open scoped Classical
noncomputable section
namespace EXBrick.Sort

def allow (k : ℕ) (test : Multiset ℝ → Prop) (F : Finset ℕ) : Prop :=
  test (F.val.map (Wang2.Sort.bin k))

def passed (test : Multiset ℝ → Prop) (k : ℕ) {r : ℕ} (j : Fin r → ℕ) : Prop :=
  ∀ i : Fin r, Odd (i.val + 1) →
    test ((Iic i).val.map (fun m => Wang2.Sort.tagWeight k (j m)))

def outer (test : Multiset ℝ → Prop) (k D : ℕ) (P : Finset ℕ) : ArithmeticFunction ℝ :=
  Cut.weight (allow k test) P D

def boxes (test : Multiset ℝ → Prop) (k D r : ℕ) (P : Finset ℕ) :=
  (boxProfiles P (2^k) r D true).filter (passed test k)

def selected (test : Multiset ℝ → Prop) (k D r : ℕ) (P : Finset ℕ) (d : ℕ) :=
  ∑ j ∈ boxes test k D r P, rosserBoxCount P j D true d

variable {test : Multiset ℝ → Prop} {θ : ℝ} {k D : ℕ} {P : Finset ℕ}

theorem outer_bound (_f : Frame θ k D P) (n : ℕ) :
    |outer test k D P n| ≤ 1 :=
  Cut.weight_abs_le_one _ _ _ _

theorem outer_support (_f : Frame θ k D P) {n : ℕ}
    (hne : outer test k D P n ≠ 0) : n ≠ 0 ∧ n < D := by
  have h := (Cut.weight_ne hne).2
  change mainRosser P D true n ≠ 0 at h
  rw [rosser_signed_indicator] at h
  have hp : rosserPermitted P D true n := by
    by_contra h'
    exact h (ite_eq_right h')
  exact ⟨(Nat.pos_of_mem_divisors hp.1).ne', hp.2.1⟩

end EXBrick.Sort
end

end
