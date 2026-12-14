import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.WordMatrix

namespace FixedCluster.Square
open Finset
noncomputable section

variable {D R K p : ℕ} {s d : Finset ℕ}

def core (s d : Finset ℕ) (u v : SlotWord K) : ℝ :=
  ∏ p ∈ s \ d, pair p (u p) (v p)

def total (s d : Finset ℕ) (F : SlotWord K → ℝ) : ℝ :=
  ∑ u ∈ words K s, ∑ v ∈ words K s, |F u * F v * core s d u v|

def energy (s : Finset ℕ) (F : SlotWord K → ℝ) : ℝ :=
  ∑ u ∈ words K s, (F u)^2 / ((wordProd s u).totient : ℝ)

theorem core_symm (s d : Finset ℕ) (u v : SlotWord K) :
    core s d u v = core s d v u :=
  prod_congr rfl fun p _ => pair_symm p (u p) (v p)

theorem core_diag (hs : ∀ p ∈ s, Nat.Prime p) (u : SlotWord K) :
    core s ∅ u u = 1 / ((wordProd s u).totient : ℝ) := by
  simpa only [core, sdiff_empty] using pair_prod_diag hs u

theorem energy_nonneg (s : Finset ℕ) (F : SlotWord K → ℝ) : 0 ≤ energy s F :=
  sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)

theorem total_nonneg (s d : Finset ℕ) (F : SlotWord K → ℝ) : 0 ≤ total s d F :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

end
end FixedCluster.Square
