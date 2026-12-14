import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutDefs
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.RosserAllocation

/-!
Adapted from goldbach-proofs, RoughSemiprimeJointTenth/{RosserAllocation,
WeightedDistribution}.lean and Dyadic2kLitRiNarrowStripSieve/RI/RosserDegree.lean
at 535756d182695a46dcc52db63def774131db933d, Apache-2.0.
The event controlling an even initial segment is measurable in the dyadic prime labels.
-/

open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (term acc acc_succ acc_fin term_out term_fin initial mem_initial mass
  Rows support_iff Grid fourier_tuple)
open scoped Classical
noncomputable section
namespace Wang2.Sort

def allow (k : ℕ) (test : Multiset ℝ → Prop) (F : Finset ℕ) : Prop :=
  test (F.val.map (bin k))

def passed (test : Multiset ℝ → Prop) (k : ℕ) {r : ℕ} (j : Fin r → ℕ) : Prop :=
  ∀ i : Fin r, Even (i.val + 1) →
    test ((Iic i).val.map (fun m => tagWeight k (j m)))

def outer (test : Multiset ℝ → Prop) (u : Bool) (k D : ℕ) (P : Finset ℕ) :
    ArithmeticFunction ℝ :=
  if u then rosserArithmeticWeight P D true else Cut.weight (allow k test) P D

def boxes (test : Multiset ℝ → Prop) (u : Bool) (k D r : ℕ) (P : Finset ℕ) :=
  (boxProfiles P (2^k) r D u).filter fun j => u = true ∨ passed test k j

def selected (test : Multiset ℝ → Prop) (u : Bool) (k D r : ℕ) (P : Finset ℕ) (d : ℕ) :=
  ∑ j ∈ boxes test u k D r P, rosserBoxCount P j D u d

end Wang2.Sort
end
