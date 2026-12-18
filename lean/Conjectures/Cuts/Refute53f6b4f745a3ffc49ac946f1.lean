import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.FinalStep
import Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1.FirstCover

/-!
# The Erdős maximum-term constant

We prove B ≤ 0.5851. The argument uses the tied radii and the
eventual arithmetic progression strategy of Will Howe, Grant Huffman,
Jensen Kohlmeyer and Liam Kruer, The sharp constant in the Erdős
maximum-term problem, Hexagon 2611.00583, 17 November 2026.

The weaker threshold here permits finite separating inequalities for
three consecutive radii. Extrema and Sampling transfer the proposed
bound to these radii. Triples and Gaps prove stabilization of the
gaps between maximizing indices. Progression and FinalStep exclude
the case of a constant gap by examining pairs of complex ratios.

Points and Cells contain the certificates for varying gaps. Checks
and the tilings contain those for a constant gap. All data, including
rounding and interpolation estimates, are checked over the integers.
The derivations of the inequalities are in Duality, Interpolation,
Boxes, Disks and Cover.
-/

theorem Conjectures.Cuts.Refute53f6b4f745a3ffc49ac946f1 : ¬ ((
letI := Classical.propDecidable;
let ratio (r : ℝ) (f : ℂ → ℂ) : ℝ :=
  (⨆ n : ℕ, ‖iteratedDeriv n f 0 * (Nat.factorial n : ℝ)⁻¹ * r ^ n‖) /
    (⨆ z : {z : ℂ // ‖z‖ = r}, ‖f z‖);
let B : ℝ := ⨆ f : {f : ℂ → ℂ // Differentiable ℂ f ∧ ∀ p : Polynomial ℂ, f ≠ fun z : ℂ => Polynomial.eval z p},
    Filter.liminf (fun r : ℝ => ratio r f) Filter.atTop;
0.5851 < B
)) := by
  have h := MaxTerm513.bound_of_no_profile (MaxTerm513.no_profile MaxTerm513.tiling0)
  unfold MaxTerm513.ratio MaxTerm513.cf MaxTerm513.modulus at h
  simpa only [Complex.ofReal_inv, Complex.ofReal_natCast] using h
