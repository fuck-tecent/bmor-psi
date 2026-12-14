import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Full

/-!
# Two point correlations on Gaussian disks

The file names below refer to modules under Ogp05DiskAll.
The mathematical reference is OurGoldbachProofs, Two-point Elliott
correlations and local limits in the Gaussian integers, sections 2 to 8.

* Disk and Outer handle disk boundaries, the range of large moduli and
  the bounded values of L. Reduction separates amplitude loss from the
  case of large mass. No primitivity is needed for the residue class.
* Reserve and Columns select disjoint bands of primary primes. Truncation
  controls the retained mass. Collision and Drop bound the contribution
  of bins with excessive density under the tilted law.
* Actual sums a trace over closed walks. DiskWord and Moment pass from
  residue coordinates to a disk average. Directed transfers the resulting
  estimate to the retained operator. Rare treats a single forbidden walk.
  Deletion controls the cost of removing either endpoint of an edge.
* RoughPairs, Kernel and IntegralCost give the local fourth moment and
  the passage from windows to the full sum. Progression uses the Gaussian
  short sum estimate and additive characters for the residue restriction.
* Expand splits the centered weights by subsets of the columns. Gather
  bounds failures of coprimality. SliceTotal handles nonempty subsets,
  and Leading recovers the original correlation from the empty subset.
  Full sums all the errors and divides by the lower mass bound.

The walk estimates adapt OpenAI math Family 007 at 231fff3d under
Apache-2.0, via DyadicChowlaOai007H1BaseBridge, EpsOai007WordwiseTrace
and Ogp00ElliottAll in the Goldbach-Proofs project.
-/

theorem Conjectures.Goldbach.Ogp05DiskAll : (by
  classical
  exact
    let N := fun z : GaussianInt => (Zsqrtd.norm z : ℝ)
    let ι := GaussianInt.toComplex
    let B := fun f : GaussianInt → ℂ => f 0 = 0 ∧ (∀ z, ‖f z‖ ≤ 1) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → IsCoprime x y → f (x*y) = f x*f y
    let J := fun (f : GaussianInt → ℂ) (j : ℕ) => (f = 0 ∧ j = 0) ∨ (j < 4 ∧ ∀ u, IsUnit u → f u = ι u ^ j)
    let D := fun (X Q M T : ℝ) (f : GaussianInt → ℂ) (j : ℕ) =>
     sInf {s : ℝ | ∃ (q : GaussianInt) (χ : GaussianInt → ℂ) (m : ℤ) (t : ℝ),
      1 ≤ N q ∧ N q ≤ Q ∧ (|m| : ℝ) ≤ M ∧ |t| ≤ T ∧
      (∀ a b, q ∣ a-b → χ a = χ b) ∧ (∀ a b, χ (a*b) = χ a * χ b) ∧
      (∀ a, ¬ IsCoprime a q → χ a = 0) ∧ (∀ u, IsUnit u → χ u * ι u ^ m = 1) ∧
      s = (∑' z : GaussianInt, if Prime z ∧ N z ≤ X then
       (1-(f z * star (χ z) * Complex.exp (-Complex.I * (((j : ℝ)+m)*Complex.arg (ι z) + t*Real.log (N z)))).re)/N z else 0)/4}
    ∃ C : ℝ, 0 < C ∧ ∀ (X Q M T : ℝ) (f g : GaussianInt → ℂ) (j : ℕ) (β : GaussianInt),
    3 ≤ X → B f → B g → J f j →
    let l := Real.log X
    let b := 1/(200*1000*Real.exp 1000)
    let d := D X Q M T f j
    let L := min (l^(1/200000 : ℝ)) (Real.exp (d/40))
    l^(4/200000 : ℝ) ≤ Q → 4*l^(30/200000 : ℝ)*Real.sqrt X + 20*l ≤ min M T →
    ∀ η q : GaussianInt, 1 ≤ N η → N η ≤ L^(1/100 : ℝ) → q ≠ 0 → 
    let R := ‖∑' z : GaussianInt, if N z ≤ X ∧ q ∣ z-β then f z*g (z+η) else 0‖/(Real.pi*X)
    R ≤ C*L^(-b)) := by
  exact GaussDisk.reduce_disk GaussTrace.disk_bound
