import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedW

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/FixedRows.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# The two row sums and their variance

Adapted from logtrusoul's Dyadic2kLitHighModulusGhClosure Parts 011–012
(Apache-2.0). The first terms in the two inner sums both detect residue
one. Their difference is independent of that residue.
-/

noncomputable section
namespace HBFixedSieve
open Finset Filter Goldbach.Dyadic2k.HighModulus

def artinOuter (H M N Q D : ℕ) :=
  ((r4Aux H N).sigma (fun e => range e)) ×ˢ r4MS M ×ˢ artinBand Q ×ˢ artinDs H D

theorem artin_outer_sub (H M N Q D : ℕ) : artinOuter H M N Q D ⊆ r4Outer H M N Q D :=
  product_subset_product (Subset.refl _) (product_subset_product (Subset.refl _)
    (product_subset_product (filter_subset _ _) (filter_subset _ _)))

def artinInner (H N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (e u m q d : ℕ) : ℂ :=
  ∑ n ∈ Ioc N (2*N), ∑ r ∈ r4Rs H R,
    if n % e = u then
      if n.Coprime e ∧ (q*d*r).Coprime e then
        (A n:ℂ) * ell d r * ablDispersionRowDiscrepancy 1 (m*n) (q*d*r)
      else 0
    else 0

def artinInner5 (H N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (e u m q d : ℕ) : ℂ :=
  ∑ n ∈ Ioc N (2*N), ∑ r ∈ r4Rs H R,
    if n % e = u then
      if n.Coprime e ∧ (q*d*r).Coprime e then
        (A n:ℂ) * ell d r * r5Kernel 1 (q*d) m n r
      else 0
    else 0

def artinRight (H N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (w : R4Row) :=
  artinInner H N R A ell w.1.1 w.1.2 w.2.1 w.2.2.1 w.2.2.2

def artinRight5 (H N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (w : R4Row) :=
  artinInner5 H N R A ell w.1.1 w.1.2 w.2.1 w.2.2.1 w.2.2.2

def artinVariance (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) : ℝ :=
  ∑ w ∈ artinOuter H M N Q D, ‖artinRight H N R A ell w‖^2

def artinVariance5 (H M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) : ℝ :=
  ∑ w ∈ artinOuter H M N Q D, ‖artinRight5 H N R A ell w‖^2

def artinAverage (H M N Q D R : ℕ) (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ) : ℂ :=
  ((r4Aux H N).card:ℂ)⁻¹ * ∑ w ∈ artinOuter H M N Q D,
    r4Left B γ w * artinRight H N R A ell w

end HBFixedSieve
