import Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachS3RosserUpper.MathlibNt.SieveTheory.LiLiuGoldbachBuchstab

/-
SPDX-License-Identifier: Apache-2.0
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source MathlibNt.SieveTheory.LiLiuGoldbachIntermediateSums (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

open scoped BigOperators
namespace MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

noncomputable def goldbachV (A : Finset ℕ) (N : ℕ) (z y : ℝ) : ℤ :=
  ∑ s ∈ goldbachHalfOpenPrimes N z y,
    ∑ r ∈ (goldbachHalfOpenPrimes N z y).filter (fun r => r ≤ s),
      literalH A (N * r) (r * s) s

noncomputable def goldbachQ (A : Finset ℕ) (N : ℕ) (z y : ℝ) : ℤ :=
  ∑ r ∈ goldbachHalfOpenPrimes N z y, literalH A N (r ^ 2) r

noncomputable def goldbachWStrict (A : Finset ℕ) (N : ℕ) (z y : ℝ) : ℤ :=
  ∑ t ∈ goldbachHalfOpenPrimes N z y,
    ∑ r ∈ goldbachHalfOpenPrimes N z (t : ℝ),
      ∑ s ∈ (goldbachHalfOpenPrimes N (r : ℝ) (t : ℝ)).filter (fun s => r < s),
        literalH A (N * r) (r * s * t) s

noncomputable def goldbachS5HalfOpen (A : Finset ℕ) (N : ℕ) (z y : ℝ) : ℤ :=
  ∑ rs ∈ (goldbachS4Pairs N z).filter
      (fun rs => (rs.1 : ℝ) < y ∧ y ≤ (rs.2 : ℝ)),
    literalH A (N * rs.1) (rs.1 * rs.2) rs.2

end MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig
