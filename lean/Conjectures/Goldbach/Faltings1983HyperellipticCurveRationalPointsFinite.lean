import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk050

/- Source acknowledgments
The proof of finite generation of number-field units adapts the work of Xavier Roblot,
Copyright (c) 2023 Xavier Roblot. Released under Apache License, Version 2.0.
The nested power-series equivalence adapts Mathlib work by Bingyu Xia and Wenrong Zou.
Copyright (c) 2026 Bingyu Xia. All rights reserved. Apache License, Version 2.0.
RothWitness fragments are adapted from Axiom Math Mordell (Apache License, Version 2.0):
https://github.com/AxiomMath/Mordell/tree/5678849972bbad0fb58362c61b553f413a33c86a
Modifications: specialize the auxiliary polynomial and Roth estimates, port to the pinned
Mathlib, and consolidate the fragments into a standalone proof of the stated curve theorem.
The original source copyright notices and license are available in that repository.
Apache License, Version 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/
theorem Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite : (letI := Classical.propDecidable;
∀ (d : ℕ) (c : ℚ), 5 ≤ d → Odd d → c ≠ 0 →
  Set.Finite {P : ℚ × ℚ | P.2 ^ 2 = P.1 ^ d + c}) := by
  intro d c hd ho hc
  exact DotFaltMumford.hyperelliptic_curve_rational_points_finite d c hd ho hc
