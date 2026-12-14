import Conjectures.Goldbach.OaildGoldRough.FI.MoveCosts

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/MoveRows.lean, Apache-2.0. -/

/-!
# Row sums in one reduced residue

Adapted from logtrusoul, Dyadic2kLitHighModulusGhClosure Parts 011-012
(Apache-2.0). The restricted rows retain both the shift and the dyadic size.
-/

noncomputable section
namespace FIGold
open Finset Filter Goldbach.Dyadic2k.HighModulus

def moveOuter (H L M N Q D : ℕ) :=
  ((r4Aux H N).sigma (fun e => range e)) ×ˢ r4MS M ×ˢ qBand L Q ×ˢ dBand H L D

theorem move_outer_sub (H L M N Q D : ℕ) : moveOuter H L M N Q D ⊆ r4Outer H M N Q D :=
  product_subset_product (Subset.refl _) (product_subset_product (Subset.refl _)
    (product_subset_product (filter_subset _ _) (filter_subset _ _)))

def moveInner (H L N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (e u m q d : ℕ) : ℂ :=
  ∑ n ∈ Ioc N (2*N), ∑ r ∈ r4Rs H R,
    if n % e = u then
      if n.Coprime e ∧ (q*d*r).Coprime e then
        (A n:ℂ) * ell d r * ablDispersionRowDiscrepancy L (m*n) (q*d*r)
      else 0
    else 0

def moveInner5 (H L N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (e u m q d : ℕ) : ℂ :=
  ∑ n ∈ Ioc N (2*N), ∑ r ∈ r4Rs H R,
    if n % e = u then
      if n.Coprime e ∧ (q*d*r).Coprime e then
        (A n:ℂ) * ell d r * r5Kernel L (q*d) m n r
      else 0
    else 0

def moveRight (H L N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (w : R4Row) :=
  moveInner H L N R A ell w.1.1 w.1.2 w.2.1 w.2.2.1 w.2.2.2

def moveRight5 (H L N R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (w : R4Row) :=
  moveInner5 H L N R A ell w.1.1 w.1.2 w.2.1 w.2.2.1 w.2.2.2

def moveVariance (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) : ℝ :=
  ∑ w ∈ moveOuter H L M N Q D, ‖moveRight H L N R A ell w‖^2

def moveVariance5 (H L M N Q D R : ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) : ℝ :=
  ∑ w ∈ moveOuter H L M N Q D, ‖moveRight5 H L N R A ell w‖^2

def moveAverage (H L M N Q D R : ℕ) (B A : ℕ → ℝ) (γ ell : ℕ → ℕ → ℂ) : ℂ :=
  ((r4Aux H N).card:ℂ)⁻¹ * ∑ w ∈ moveOuter H L M N Q D,
    r4Left B γ w * moveRight H L N R A ell w

end FIGold
