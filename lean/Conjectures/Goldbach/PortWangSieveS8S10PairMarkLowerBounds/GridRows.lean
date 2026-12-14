import Conjectures.Goldbach.PortWangSieveS8S10PairMarkLowerBounds.Meshes

/-! Plain recursion allows kernel reduction of each group of rows.
The finite sums in the statement are recovered by induction. -/

namespace PM.Grid
open Finset

def accum (f : ℕ → ℕ) : ℕ → ℕ := Nat.rec 0 fun i v => v + f i

def rows (r : Mesh) (start n : ℕ) :=
  accum (fun i => accum (fun j => (r.box (i+start) j).score) r.n) n

theorem accum_eq (f : ℕ → ℕ) (n : ℕ) : accum f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [sum_range_succ, ← ih]; rfl

theorem total_rows (r : Mesh) : r.total = rows r 0 r.n := by
  simp only [Mesh.total, rows, accum_eq, add_zero]

private theorem accum_split (f : ℕ → ℕ) (s n m : ℕ) :
    accum (fun i => f (i+s)) (n+m) =
    accum (fun i => f (i+s)) n + accum (fun i => f (i+(s+n))) m := by
  simp only [accum_eq, sum_range_add]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => by rw [show n+i+s = i+(s+n) by omega])

theorem rows_split (r : Mesh) (s n m : ℕ) :
    rows r s (n+m) = rows r s n + rows r (s+n) m := by
  exact accum_split (fun i => accum (fun j => (r.box i j).score) r.n) s n m

end PM.Grid
