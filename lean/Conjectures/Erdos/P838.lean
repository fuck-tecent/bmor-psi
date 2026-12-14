import Mathlib
import Conjectures.Erdos.P838.Reduce
import Conjectures.Erdos.P838.DenseParams

/- The Erdős–Hammer limit for planar convex subsets.

This is an independent formalization of the mathematical argument
of Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer,
The minimum number of convex subsets of a planar point set, sections 1–6.
https://github.com/Ghuffy1/erdos-838/tree/8021edaff518f9d24e28f163fb4a5e6ed8c9c44e

The comparison of convex counts with products of cup and cap counts
was also obtained by C. Davis. The growth bound uses the recursive
separation of point sets studied by N. Savova.
https://github.com/1337isnot1337/solved-conjectures/blob/2ced98d1201999cb23bfea6cda4767d712fa2ce2/research/erdos-hammer-838/LOWER.md
https://doi.org/10.5281/zenodo.22943888

We work with natural logarithms. We fix a tolerance before iterating the
two-grid comparison. In the restriction step the chain assembly uses a
finite maximum over possible sets of surviving labels. Conditional
averages then select one path, with the cumulative error controlled by
second moments of threshold bits and by heights of cliques. -/

theorem Conjectures.Erdos.P838 : ((
letI := Classical.propDecidable;
let ConvexPos (S : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ a ∈ S, a ∉ convexHull ℝ ((S : Set (EuclideanSpace ℝ (Fin 2))) \ {a});
let numConvex (P : Finset (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  (P.powerset.filter (fun S => ConvexPos S)).card;
let NonTrilinear (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ T : Finset (EuclideanSpace ℝ (Fin 2)), T ⊆ P → T.card = 3 →
    ¬ Collinear ℝ (T : Set (EuclideanSpace ℝ (Fin 2)));
let f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = n ∧ NonTrilinear P ∧
    numConvex P = m};
∃ c : ℝ, Filter.Tendsto (fun n : ℕ ↦ Real.log (f n : ℝ) / Real.log (n : ℝ) ^ 2) Filter.atTop (nhds c)
)) := by
  exact Erdos838.reduce_to_restriction Erdos838.restriction
